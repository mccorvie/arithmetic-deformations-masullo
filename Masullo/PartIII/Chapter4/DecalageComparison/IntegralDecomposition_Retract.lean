module

public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Contraction
public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Tower

/-! Complete Theorem III.4.5.2.1, p. 346. The one-digit contraction preserves
restricted coefficients. Its projection splits off the Tate complex on the
remaining indices, already before passing to the derived category. The
last section uses the same restricted coefficient maps to construct the
tower of finite-level Tate complexes of (III.4.5.2.3), p. 345. -/

public section

noncomputable section

namespace Masullo.ADIII.IntegralTate

open CategoryTheory Limits

section Retract

universe v

variable {V A B : Type 1} [CommRing V] [AddCommGroup A] [Module V A]
  [AddCommGroup B] [Module V B] {l : ℕ}
local notation "Idx" => (Fin l × ℕ)
local notation "Ext" => Finset Idx
local notation "Mult" => (Idx →₀ ℕ)
local notation "Mon" => (Ext × Mult)
local notation "RF[" t ";" n ";" C "]" =>
  restrictedFamilies t (fun _ : {z : Mon // tateDegree z = n} => C)

private def finiteMod (t : V) (f : Mon → A) :=
  ∀ r : ℕ, {z | ¬ ∃ a, f z = t^r • a}.Finite

private def pureDegree (n : ℤ) (f : Mon → A) :=
  ∀ z, tateDegree z ≠ n → f z = 0

variable {t : V} {n m : ℤ}

private theorem coeff_finite (x : RF[t;n;A]) : finiteMod t (tateCoeff x) := by
  intro r
  apply ((x.property r).image Subtype.val).subset
  intro z hz
  by_cases h : tateDegree z = n
  · exact ⟨⟨z,h⟩,fun ⟨a,ha⟩ => hz ⟨a, by rw [tateCoeff, dite_eq_left h]; exact ha⟩,rfl⟩
  exact (hz ⟨0,by rw [tateCoeff, dite_eq_right h, smul_zero]⟩).elim

private theorem coeff_degree (x : RF[t;n;A]) : pureDegree n (tateCoeff x) :=
  fun _ h => dite_eq_right h

private theorem coeff_inj : Function.Injective (tateCoeff (l := l) (n := n) (A := A) (t := t)) := by
  intro x y h
  apply Subtype.ext
  funext z
  have he := congrFun h z.val
  rwa [tateCoeff, tateCoeff, dite_eq_left z.property, dite_eq_left z.property] at he

private def rows (t : V) (n m : ℤ) (F : (Mon → A) → (Mon → B))
    (ha : ∀ x y, F (x+y) = F x + F y) (hs : ∀ a : V, ∀ x, F (a • x) = a • F x)
    (hf : ∀ x, finiteMod t x → finiteMod t (F x)) :
    RF[t;n;A] →ₗ[V] RF[t;m;B] where
  toFun x := ⟨fun z => F (tateCoeff x) z.val,
    fun r => (hf _ (coeff_finite x) r).preimage Subtype.val_injective.injOn⟩
  map_add' x y := by
    have hx : tateCoeff (x+y) = tateCoeff x + tateCoeff y := by
      funext z
      simp only [tateCoeff, Pi.add_apply]
      split_ifs
      · rfl
      · rw [add_zero]
    apply Subtype.ext
    funext z
    exact congrFun ((congrArg F hx).trans (ha _ _)) z.val
  map_smul' a x := by
    have hx : tateCoeff (a • x) = a • tateCoeff x := by
      funext z
      simp only [tateCoeff, Pi.smul_apply]
      split_ifs
      · rfl
      · rw [smul_zero]
    apply Subtype.ext
    funext z
    exact congrFun ((congrArg F hx).trans (hs _ _)) z.val

private theorem coeff_rows {F : (Mon → A) → (Mon → B)} {ha hs hf}
    (hd : ∀ x, pureDegree n x → pureDegree m (F x)) (x : RF[t;n;A]) :
    tateCoeff (rows t n m F ha hs hf x) = F (tateCoeff x) := by
  funext z
  by_cases h : tateDegree z = m
  · rw [tateCoeff, dite_eq_left h]
    rfl
  exact (coeff_degree _ z h).trans (hd _ (coeff_degree x) z h).symm

private theorem sum_inc (d : Mult) (j : Idx) :
    (d + Finsupp.single j 1).sum (fun _ a => (a : ℤ)) =
      d.sum (fun _ a => (a : ℤ)) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => Nat.cast_zero) (fun _ _ _ => Nat.cast_add _ _),
    Finsupp.sum_single_index (by rfl), Nat.cast_one]

private theorem sum_dec (d : Mult) (j : Idx) (hj : j ∈ d.support) :
    (d.update j (d j - 1)).sum (fun _ a => (a : ℤ)) + 1 = d.sum (fun _ a => (a : ℤ)) := by
  rw [← sum_inc _ j]
  congr 1
  ext k
  by_cases h : k = j
  · subst k
    rw [Finsupp.add_apply, Finsupp.update_apply, ite_eq_left rfl, Finsupp.single_eq_same,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))]
  simp only [Finsupp.add_apply, Finsupp.update_apply, Finsupp.single_apply, h, Ne.symm h,
    ite_false, add_zero]

private theorem diff_degree (p : ℕ) (X : Idx → Module.End V A) (lam : ℕ → V)
    (x : Mon → A) (hx : pureDegree n x) : pureDegree (n+1) (tateDiffCoeff p X lam x) := by
  intro z hz
  rw [tateDiffCoeff, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro j hj
    have he (k : Idx) (hk : k ∉ z.1) :
        x (insert k z.1, z.2.update j (z.2 j-1)) = 0 := by
      apply hx
      simp only [tateDegree, Finset.card_insert_of_notMem hk]
      rw [tateDegree] at hz
      have := sum_dec _ _ hj
      omega
    dsimp only
    split_ifs <;> simp (disch := assumption) only [he, map_zero, smul_zero, sub_zero]
  intro j hj
  rw [hx, map_zero, smul_zero]
  simp only [tateDegree] at hz ⊢
  have := Finset.card_erase_add_one hj
  omega

variable {p : ℕ} {b : V} {X : Fin l × ℕ → Module.End V A} {Z : Fin l × ℕ → Module.End V B}
    (u : DigitReduction p b X Z)

private theorem project_finite (c : V) (i : Fin l) (x : Mon → A) (hx : finiteMod t x) :
    finiteMod t (directionProject u c i x) := by
  intro r
  apply ((hx r).union ((hx r).image fun z => (insert (i,0) (z.1.erase (i,1)),z.2))).subset
  intro z hz
  change ¬ ∃ a, directionProject u c i x z = t^r • a at hz
  rw [directionProject] at hz
  split_ifs at hz with hm he hk
  · exact (hz ⟨0,(smul_zero _).symm⟩).elim
  · refine Or.inr ⟨(insert (i,1) (z.1.erase (i,0)),z.2),?_,?_⟩
    · rintro ⟨a,ha⟩
      exact hz ⟨c • u.inverses.W i a,by rw [ha, map_smul, smul_comm]⟩
    · dsimp only
      rw [Finset.erase_insert (fun h => hk (Finset.mem_of_mem_erase h)), Finset.insert_erase he]
  · refine Or.inl ?_
    rintro ⟨a,ha⟩
    exact hz ⟨u.Q i a,by rw [ha, map_smul]⟩
  exact (hz ⟨0,(smul_zero _).symm⟩).elim

private theorem project_degree (c : V) (i : Fin l) (x : Mon → A) (hx : pureDegree n x) :
    pureDegree n (directionProject u c i x) := by
  intro z hz
  rw [directionProject]
  split_ifs with hm he hk
  · rfl
  · rw [hx, map_zero, smul_zero]
    rw [tateDegree] at hz ⊢
    rw [Finset.card_insert_of_notMem (fun h => hk (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one he]
    exact hz
  · rw [hx _ hz, map_zero]
  rfl

private theorem H_finite (i : Fin l) (x : Mon → A) (hx : finiteMod t x) :
    finiteMod t (directionH u i x) := by
  intro r
  apply (((hx r).image fun z => (insert (i,0) z.1,z.2 - Finsupp.single (i,0) 1)).union
    ((hx r).image fun z => (z.1.erase (i,0),z.2))).subset
  intro z hz
  change ¬ ∃ a, directionH u i x z = t^r • a at hz
  rw [directionH] at hz
  split_ifs at hz with he
  · refine Or.inl ⟨(z.1.erase (i,0),z.2 + Finsupp.single (i,0) 1),?_,?_⟩
    · rintro ⟨a,ha⟩
      exact hz ⟨tateSign z.1 (i,0) • u.inverses.W i a,by rw [ha, map_smul, smul_comm]⟩
    · dsimp only
      rw [Finset.insert_erase he, add_tsub_cancel_right]
  · refine Or.inr ⟨(insert (i,0) z.1,z.2),?_,?_⟩
    · rintro ⟨a,ha⟩
      exact hz ⟨tateSign z.1 (i,0) • u.inverses.U i a,by rw [ha, map_smul, smul_comm]⟩
    · dsimp only
      rw [Finset.erase_insert he]

private theorem H_degree (i : Fin l) (h : m+1 = n) (x : Mon → A) (hx : pureDegree n x) :
    pureDegree m (directionH u i x) := by
  intro z hz
  rw [tateDegree] at hz
  rw [directionH]
  split_ifs with he
  · rw [hx, map_zero, smul_zero]
    simp only [tateDegree, sum_inc]
    have := Finset.card_erase_add_one he
    omega
  rw [hx, map_zero, smul_zero]
  simp only [tateDegree, Finset.card_insert_of_notMem he]
  omega

private def projRows (c t : V) (i : Fin l) (n : ℤ) : RF[t;n;A] →ₗ[V] RF[t;n;A] :=
  rows t n n (directionProject u c i) (by
    intro x y
    funext z
    simp only [directionProject, Pi.add_apply, map_add, smul_add]
    split_ifs <;> simp only [add_zero]) (by
    intro a x
    funext z
    simp only [directionProject, Pi.smul_apply, map_smul]
    split_ifs <;> first | rfl | rw [smul_zero] | exact smul_comm _ _ _)
    (project_finite u c i)

private def HRows (t : V) (i : Fin l) (n m : ℤ) : RF[t;n;A] →ₗ[V] RF[t;m;A] :=
  rows t n m (directionH u i) (by
    intro x y
    funext z
    simp only [directionH, Pi.add_apply, map_add, smul_add]
    split_ifs <;> rfl) (by
    intro a x
    funext z
    simp only [directionH, Pi.smul_apply, map_smul]
    split_ifs <;> exact smul_comm _ _ _) (H_finite u i)

private theorem drop_finite (x : Mon → A) (hx : finiteMod t x) :
    finiteMod t (dropInitial u x) := by
  intro r
  apply ((hx r).preimage shiftMon.injective.injOn).subset
  intro z hz
  rintro ⟨a,ha⟩
  exact hz ⟨u.P a,by rw [dropInitial, ha, map_smul]⟩

private theorem put_finite (x : Mon → B) (hx : finiteMod t x) :
    finiteMod t (putInitial u x) := by
  intro r
  apply ((hx r).image shiftMon).subset
  intro z hz
  by_cases h : z ∈ Set.range shiftMon
  · obtain ⟨w,rfl⟩ := h
    refine ⟨w,?_,rfl⟩
    rintro ⟨a,ha⟩
    exact hz ⟨u.I a,by rw [putInitial_shift, ha, map_smul]⟩
  exact (hz ⟨0,by rw [putInitial_zero _ _ _ h, smul_zero]⟩).elim

private theorem drop_degree (x : Mon → A) (hx : pureDegree n x) :
    pureDegree n (dropInitial u x) := by
  intro z hz
  rw [dropInitial, hx _ (by rwa [shiftMon_degree]), map_zero]

private theorem put_degree (x : Mon → B) (hx : pureDegree n x) :
    pureDegree n (putInitial u x) := by
  intro z hz
  by_cases h : z ∈ Set.range shiftMon
  · obtain ⟨w,rfl⟩ := h
    rw [shiftMon_degree] at hz
    rw [putInitial_shift, hx _ hz, map_zero]
  exact putInitial_zero u x z h

private def dropRows (t : V) (n : ℤ) : RF[t;n;A] →ₗ[V] RF[t;n;B] :=
  rows t n n (dropInitial u) (fun _ _ => funext fun _ => map_add _ _ _)
    (fun _ _ => funext fun _ => map_smul _ _ _) (drop_finite u)

private def putRows (t : V) (n : ℤ) : RF[t;n;B] →ₗ[V] RF[t;n;A] :=
  rows t n n (putInitial u) (by
    intro x y
    funext z
    by_cases h : z ∈ Set.range shiftMon
    · obtain ⟨w,rfl⟩ := h
      rw [Pi.add_apply, putInitial_shift, putInitial_shift, putInitial_shift, Pi.add_apply, map_add]
    simp only [Pi.add_apply, putInitial_zero _ _ _ h, add_zero]) (by
    intro a x
    funext z
    by_cases h : z ∈ Set.range shiftMon
    · obtain ⟨w,rfl⟩ := h
      rw [Pi.smul_apply, putInitial_shift, putInitial_shift, Pi.smul_apply, map_smul]
    simp only [Pi.smul_apply, putInitial_zero _ _ _ h, smul_zero]) (put_finite u)

variable {K : CochainComplex (ModuleCat.{v} V) ℤ} {lam : ℕ → V}
  (e : TateCoordinates t p X lam K)

private def coords (n : ℤ) : K.X n →ₗ[V] (Mon → A) where
  toFun x := tateCoeff (e.equiv n x)
  map_add' x y := by
    funext z
    rw [map_add]
    simp only [tateCoeff, Pi.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' a x := by
    funext z
    rw [map_smul]
    simp only [tateCoeff, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rfl
    · rw [smul_zero]

private theorem coords_inj (n : ℤ) : Function.Injective (coords e n) :=
  fun _ _ h => (e.equiv n).injective (coeff_inj h)

private theorem coords_d (n m : ℤ) (h : n+1 = m) (x : K.X n) :
    coords e m (K.d n m x) = tateDiffCoeff p X lam (coords e n x) := by
  subst m
  funext z
  change tateCoeff (e.equiv _ _) z = tateDiffCoeff p X lam (tateCoeff (e.equiv _ _)) z
  by_cases hz : tateDegree z = n+1
  · rw [tateCoeff, dite_eq_left hz]
    exact e.differential n x ⟨z,hz⟩
  exact (coeff_degree _ z hz).trans (diff_degree p X lam _ (coeff_degree _) z hz).symm

private def projMap (c : V) (i : Fin l) (n : ℤ) : K.X n ⟶ K.X n :=
  ModuleCat.ofHom ((e.equiv n).symm.toLinearMap.comp
    ((projRows u c t i n).comp (e.equiv n).toLinearMap))

private def HMap (i : Fin l) (n m : ℤ) (_ : (ComplexShape.up ℤ).Rel m n) :
    K.X n ⟶ K.X m :=
  ModuleCat.ofHom ((e.equiv m).symm.toLinearMap.comp
    ((HRows u t i n m).comp (e.equiv n).toLinearMap))

private theorem coords_proj (c : V) (i : Fin l) (n : ℤ) (x : K.X n) :
    coords e n (projMap u e c i n x) = directionProject u c i (coords e n x) := by
  change tateCoeff (e.equiv n ((e.equiv n).symm (projRows u c t i n (e.equiv n x)))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact coeff_rows (project_degree u c i) _

private theorem coords_H (i : Fin l) (n m : ℤ) (h : (ComplexShape.up ℤ).Rel m n) (x : K.X n) :
    coords e m (HMap u e i n m h x) = directionH u i (coords e n x) := by
  change tateCoeff (e.equiv m ((e.equiv m).symm (HRows u t i n m (e.equiv n x)))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact coeff_rows (H_degree u i h) _

private theorem proj_formula (c : V) (hc : lam 0 = b*c) (i : Fin l) (n : ℤ) :
    b • (𝟙 (K.X n) - projMap u e c i n) =
      (Homotopy.nullHomotopicMap' (C := K) (D := K) (HMap u e i)).f n := by
  have hm : (ComplexShape.up ℤ).Rel (n-1) n := sub_add_cancel _ _
  rw [Homotopy.nullHomotopicMap'_f hm (show (ComplexShape.up ℤ).Rel n (n+1) from rfl)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply coords_inj e n
  change coords e n (b • (x - projMap u e c i n x)) =
    coords e n (HMap u e i _ _ rfl (K.d n (n+1) x) + K.d (n-1) n (HMap u e i _ _ hm x))
  rw [map_smul, map_sub, coords_proj, map_add, coords_H, coords_d _ _ _ hm, coords_H,
    coords_d _ _ _ rfl, add_comm]
  exact funext fun z => (directionH_identity u lam c hc i (coords e n x) z).symm

private theorem proj_chain (c : V) (hc : lam 0 = b*c) (i : Fin l) (n m : ℤ) :
    projMap u e c i n ≫ K.d n m = K.d n m ≫ projMap u e c i m := by
  have h := (Homotopy.nullHomotopicMap' (C := K) (D := K) (HMap u e i)).comm n m
  rw [← proj_formula u e c hc, ← proj_formula u e c hc, Linear.smul_comp, Linear.comp_smul,
    Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    smul_sub, smul_sub, sub_right_inj] at h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply coords_inj e m
  funext z
  apply u.regular
  have he := congrArg (fun g : K.X n ⟶ K.X m => coords e m (g x) z) h
  change coords e m (b • K.d n m (projMap u e c i n x)) z =
    coords e m (b • projMap u e c i m (K.d n m x)) z at he
  rw [map_smul, map_smul] at he
  exact he

private theorem project_exists (c : V) (hc : lam 0 = b*c) (s : List (Fin l)) :
    ∃ F : K ⟶ K, (∀ n (x : K.X n), coords e n (F.f n x) = projectMany u c s (coords e n x)) ∧
      Nonempty (Homotopy (b • (𝟙 K - F)) 0) := by
  induction s with
  | nil =>
    refine ⟨𝟙 _,fun _ _ => rfl,?_⟩
    rw [sub_self, smul_zero]
    exact ⟨Homotopy.refl _⟩
  | cons i s ih =>
    obtain ⟨G,hG,⟨hg⟩⟩ := ih
    let D : K ⟶ K := ⟨projMap u e c i, fun n m _ => proj_chain u e c hc i n m⟩
    have hd : b • (𝟙 K - D) = Homotopy.nullHomotopicMap' (HMap u e i) :=
      HomologicalComplex.hom_ext _ _ (proj_formula u e c hc i)
    refine ⟨G ≫ D,?_,?_⟩
    · intro n x
      change coords e n (projMap u e c i n (G.f n x)) = _
      rw [coords_proj, hG]
      rfl
    have H : Homotopy (b • (𝟙 K - D)) 0 := hd.symm ▸ Homotopy.nullHomotopy' (HMap u e i)
    have h := hg.add (H.compLeft G)
    simp only [Linear.comp_smul, Preadditive.comp_sub, Category.comp_id, ← smul_add,
      sub_add_sub_cancel, comp_zero, add_zero] at h
    exact ⟨h⟩

/-- Split a cochain projector given a graded splitting. The projected differential
can be calculated using the uncorrected graded section. -/
private theorem gradedSplit (F : K ⟶ K) (Y : ℤ → ModuleCat.{v} V)
    (P : ∀ n, K.X n ⟶ Y n) (I : ∀ n, Y n ⟶ K.X n)
    (hI : ∀ n, I n ≫ P n = 𝟙 _)
    (hp : ∀ n, F.f n ≫ P n = P n)
    (hs : ∀ n, P n ≫ I n ≫ F.f n = F.f n) :
    ∃ (L : CochainComplex (ModuleCat.{v} V) ℤ) (q : K ⟶ L) (s : L ⟶ K) (e : ∀ n, L.X n ≅ Y n),
      s ≫ q = 𝟙 L ∧ q ≫ s = F ∧
      ∀ i j, L.d i j ≫ (e j).hom = (e i).hom ≫ I i ≫ K.d i j ≫ P j := by
  let D (i j : ℤ) := I i ≫ K.d i j ≫ P j
  have hq (i j : ℤ) : P i ≫ D i j = K.d i j ≫ P j := by
    unfold D
    calc
      _ = P i ≫ I i ≫ (F.f i ≫ K.d i j) ≫ P j := by
        rw [F.comm, Category.assoc, hp]
      _ = _ := by rw [Category.assoc (F.f i), ← Category.assoc (I i),
        ← Category.assoc (P i), hs, ← Category.assoc, F.comm, Category.assoc, hp]
  let L : CochainComplex (ModuleCat.{v} V) ℤ := {
    X := Y
    d := D
    shape := fun i j hij => by unfold D; rw [K.shape i j hij, zero_comp, comp_zero]
    d_comp_d' := fun i j k _ _ => by
      change (I i ≫ K.d i j ≫ P j) ≫ D j k = 0
      rw [Category.assoc, Category.assoc, hq, K.d_comp_d_assoc, zero_comp, comp_zero] }
  let q : K ⟶ L := ⟨P,fun i j _ => hq i j⟩
  let s : L ⟶ K := ⟨fun i => I i ≫ F.f i,fun i j _ => by
    change (I i ≫ F.f i) ≫ K.d i j = (I i ≫ K.d i j ≫ P j) ≫ I j ≫ F.f j
    rw [Category.assoc, F.comm, Category.assoc, Category.assoc, hs]⟩
  refine ⟨L,q,s,fun n => Iso.refl _,?_,?_,?_⟩
  · apply HomologicalComplex.hom_ext
    intro i
    change (I i ≫ F.f i) ≫ P i = 𝟙 _
    rw [Category.assoc, hp, hI]
  · exact HomologicalComplex.hom_ext _ _ hs
  intro i j
  change D i j ≫ 𝟙 _ = 𝟙 _ ≫ _
  rw [Category.id_comp, Category.comp_id]

include u e in
private theorem sizeRows (n : ℤ) :
    ∃ Y : ModuleCat.{v} V, Nonempty (Y ≃ₗ[V] RF[t;n;B]) := by
  let f := (e.equiv n).symm.toLinearMap.comp (putRows u t n)
  have hi : Function.Injective f := by
    intro x y h
    have hh : putRows u t n x = putRows u t n y := (e.equiv n).symm.injective h
    have he := congrArg tateCoeff hh
    rw [show tateCoeff (putRows u t n x) = _ from coeff_rows (put_degree u) x,
      show tateCoeff (putRows u t n y) = _ from coeff_rows (put_degree u) y] at he
    apply coeff_inj
    funext z
    have hz := congrArg u.P (congrFun he (shiftMon z))
    rwa [putInitial_shift, putInitial_shift, u.pi, u.pi] at hz
  exact ⟨ModuleCat.of V (LinearMap.range f), ⟨(LinearEquiv.ofInjective f hi).symm⟩⟩

variable {Y : ℤ → ModuleCat.{v} V}
  (w : ∀ n, Y n ≃ₗ[V] restrictedFamilies t (fun _ :
    {z : Finset (Fin l × ℕ) × (Fin l × ℕ →₀ ℕ) // tateDegree z = n} => B))

private def PMap (n : ℤ) : K.X n ⟶ Y n :=
  ModuleCat.ofHom ((w n).symm.toLinearMap.comp
    ((dropRows u t n).comp (e.equiv n).toLinearMap))

private def IMap (n : ℤ) : Y n ⟶ K.X n :=
  ModuleCat.ofHom ((e.equiv n).symm.toLinearMap.comp
    ((putRows u t n).comp (w n).toLinearMap))

private theorem coeff_P (n : ℤ) (x : K.X n) :
    tateCoeff (w n (PMap u e w n x)) = dropInitial u (coords e n x) := by
  change tateCoeff (w n ((w n).symm (dropRows u t n (e.equiv n x)))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact coeff_rows (drop_degree u) (e.equiv n x)

private theorem coeff_I (n : ℤ) (x : Y n) :
    coords e n (IMap u e w n x) = putInitial u (tateCoeff (w n x)) := by
  change tateCoeff (e.equiv n ((e.equiv n).symm (putRows u t n (w n x)))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact coeff_rows (put_degree u) _

private theorem IP (n : ℤ) : IMap u e w n ≫ PMap u e w n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change PMap u e w n (IMap u e w n x) = x
  apply (w n).injective
  apply coeff_inj
  rw [coeff_P, coeff_I]
  funext z
  rw [dropInitial, putInitial_shift, u.pi]

private theorem onImage (L : CochainComplex (ModuleCat.{v} V) ℤ) (g : ∀ n, L.X n ≅ Y n)
    (hg : ∀ i j, L.d i j ≫ (g j).hom = (g i).hom ≫ IMap u e w i ≫ K.d i j ≫ PMap u e w j) :
    Nonempty (TateCoordinates t p Z (fun n => lam (n+1)) L) := by
  refine ⟨⟨fun n => (g n).toLinearEquiv.trans (w n),fun n x z => ?_⟩⟩
  have hd : (g (n+1)).hom (L.d n (n+1) x) =
      PMap u e w (n+1) (K.d n (n+1) (IMap u e w n ((g n).hom x))) :=
    congrArg (fun f => f x) (hg n (n+1))
  have h := congrArg (fun y : Y (n+1) => tateCoeff (w _ y) z.val) hd
  dsimp only at h
  rw [coeff_P, coords_d e _ _ rfl, coeff_I, dropInitial_diff, tateCoeff, dite_eq_left z.property] at h
  exact h

/-- Paper: Complete Theorem III.4.5.2.1, p. 346. Simultaneous removal of
the initial digits. The homotopy is multiplied by a single common scalar b,
independently of the number of directions. -/
theorem initialPairRetract (t b : V) (p : ℕ) (lam : ℕ → V) (hl : b ∣ lam 0)
    (X : Idx → Module.End V A) (Z : Idx → Module.End V B)
    (u : DigitReduction p b X Z) (K : CochainComplex (ModuleCat.{v} V) ℤ)
    (e : TateCoordinates t p X lam K) :
    ∃ L, Nonempty (TateCoordinates t p Z (fun n => lam (n+1)) L) ∧
      ∃ (q : K ⟶ L) (s : L ⟶ K), s ≫ q = 𝟙 L ∧ Nonempty (Homotopy (b • (𝟙 K - q ≫ s)) 0) := by
  obtain ⟨c,hc⟩ := hl
  obtain ⟨F,hF,h⟩ := project_exists u e c hc (List.finRange l)
  choose Y hY using sizeRows u e
  let w := fun n => (hY n).some
  have hp (n : ℤ) : F.f n ≫ PMap u e w n = PMap u e w n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change PMap u e w n (F.f n x) = PMap u e w n x
    apply (w n).injective
    apply coeff_inj
    rw [coeff_P, coeff_P, hF, dropInitial_projectMany]
  have hs (n : ℤ) : PMap u e w n ≫ IMap u e w n ≫ F.f n = F.f n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply coords_inj e n
    change coords e n (F.f n (IMap u e w n (PMap u e w n x))) = coords e n (F.f n x)
    rw [hF, hF, coeff_I, coeff_P, projectMany_put]
  obtain ⟨L,q,s,g,hq,hs,hg⟩ := gradedSplit F _ (PMap u e w) (IMap u e w) (IP u e w) hp hs
  exact ⟨L,onImage u e w L g hg,q,s,hq,hs.symm ▸ h⟩

section Stages

open Opposite

private theorem div_sum (a : V) (s : Ext) (f : Idx → A)
    (h : ∀ i ∈ s, ∃ b, f i = a • b) : ∃ b, ∑ i ∈ s, f i = a • b := by
  choose! b hb using h
  exact ⟨∑ i ∈ s, b i, by rw [Finset.smul_sum]; exact Finset.sum_congr rfl hb⟩

private theorem diff_div_at (p : ℕ) (X : Idx → Module.End V A) (lam : ℕ → V)
    (a : V) (f : Mon → A) (z : Mon)
    (he : ∀ i ∈ z.1, ∃ b, X i (f (z.1.erase i,z.2)) = a • b)
    (hp : ∀ i ∈ z.2.support, ∀ k, (k = i ∨ k = tateNext i) → k ∉ z.1 →
      ∃ b, f (insert k z.1,z.2.update i (z.2 i-1)) = a • b) :
    ∃ b, tateDiffCoeff p X lam f z = a • b := by
  have h₁ : ∃ b, (∑ i ∈ z.1, tateSign z.1 i • X i (f (z.1.erase i,z.2))) = a • b := by
    apply div_sum
    intro i hi
    obtain ⟨b,hb⟩ := he i hi
    exact ⟨tateSign z.1 i • b,by rw [hb,smul_comm]⟩
  obtain ⟨b,hb⟩ := h₁
  rw [tateDiffCoeff,hb]
  suffices ∀ c : A, (∃ d, c = a • d) → ∃ w, a • b + c = a • w from
    this _ (div_sum a _ _ (by
      intro i hi
      dsimp only
      have h₁ (L : Module.End V A) (k : Idx) (hk : k = i ∨ k = tateNext i) :
          ∃ w, (if k ∈ z.1 then 0 else tateSign z.1 k •
            L (f (insert k z.1,z.2.update i (z.2 i-1)))) = a • w := by
        split_ifs with hk'
        · exact ⟨0,(smul_zero _).symm⟩
        obtain ⟨d,hd⟩ := hp i hi k hk hk'
        exact ⟨tateSign z.1 k • L d,by rw [hd,map_smul,smul_comm]⟩
      obtain ⟨d,hd⟩ := h₁ (X i ^ (p-1)) i (Or.inl rfl)
      obtain ⟨e,he'⟩ := h₁ (lam i.2 • LinearMap.id) (tateNext i) (Or.inr rfl)
      exact ⟨d-e,(congrArg₂ (· - ·) hd he').trans (smul_sub _ _ _).symm⟩))
  rintro _ ⟨d,rfl⟩
  exact ⟨b+d,(smul_add _ _ _).symm⟩

private theorem dec_add_one (d : Mult) (i : Idx) (hi : i ∈ d.support) :
    d.update i (d i - 1) + Finsupp.single i 1 = d := by
  ext k
  by_cases h : k = i
  · subst k
    rw [Finsupp.add_apply, Finsupp.update_apply, ite_eq_left rfl, Finsupp.single_eq_same,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))]
  simp only [Finsupp.add_apply,Finsupp.update_apply,Finsupp.single_apply,h,Ne.symm h,
    ite_false,add_zero]

private theorem diff_finite (p : ℕ) (X : Idx → Module.End V A) (lam : ℕ → V)
    (hx : ∀ r : ℕ, ∃ N : ℕ, ∀ i : Idx, N ≤ i.2 → ∀ a, ∃ b, X i a = t^r • b)
    (f : Mon → A) (hf : finiteMod t f) : finiteMod t (tateDiffCoeff p X lam f) := by
  intro r
  obtain ⟨N,hN⟩ := hx r
  let S : Set Idx := Set.univ ×ˢ {j : ℕ | j < N}
  have hs : S.Finite := Set.finite_univ.prod (Set.finite_Iio N)
  let P (w : Mon) (k : Idx) (i : Idx) := (w.1.erase k,w.2 + Finsupp.single i 1)
  let prev (k : Idx) := (k.1,k.2-1)
  apply ((hf r).biUnion (fun w _ => (hs.image (fun i => (insert i w.1,w.2))).union
    (((w.1.finite_toSet).image (fun k => P w k k)).union
      ((w.1.finite_toSet).image fun k => P w k (prev k))))).subset
  intro z hz
  by_contra h
  apply hz
  refine diff_div_at p X lam _ f z ?_ ?_
  · intro i hi
    by_cases hn : N ≤ i.2
    · exact hN i hn _
    by_cases hd : ∃ b, f (z.1.erase i,z.2) = t^r • b
    · obtain ⟨b,hb⟩ := hd
      exact ⟨X i b,by rw [hb,map_smul]⟩
    exact (h (Set.mem_biUnion hd (Or.inl ⟨i,⟨Set.mem_univ _,lt_of_not_ge hn⟩,
      Prod.ext (Finset.insert_erase hi) rfl⟩))).elim
  intro i hi k hk hk'
  by_contra hd
  let w := (insert k z.1,z.2.update i (z.2 i-1))
  have hw : P w k i = z := Prod.ext (Finset.erase_insert hk') (dec_add_one _ _ hi)
  apply h
  apply Set.mem_biUnion hd
  right
  rcases hk with rfl | rfl
  · exact Or.inl ⟨_,Finset.mem_insert_self _ _,hw⟩
  · exact Or.inr ⟨_,Finset.mem_insert_self _ _,hw⟩

private def tateRows (t : V) (p : ℕ) (X : Idx → Module.End V A) (lam : ℕ → V)
    (hx : ∀ r : ℕ, ∃ N : ℕ, ∀ i : Idx, N ≤ i.2 → ∀ a, ∃ b, X i a = t^r • b)
    (n : ℤ) : RF[t;n;A] →ₗ[V] RF[t;n+1;A] :=
  rows t n (n+1) (tateDiffCoeff p X lam) (by
    intro x y
    funext z
    simp only [tateDiffCoeff,Pi.add_apply,map_add,smul_add]
    conv_rhs => rw [add_add_add_comm,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> abel) (by
    intro a x
    funext z
    simp only [tateDiffCoeff,Pi.smul_apply,map_smul,smul_add,Finset.smul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    exact Finset.sum_congr rfl fun i _ => by
      split_ifs <;> simp only [smul_sub,smul_zero,smul_comm a])
    (diff_finite p X lam hx)

private def levelKernel (t : V) (A : Type 1) [AddCommGroup A] [Module V A] (r : ℕ) (n : ℤ) :
    Submodule V RF[t;n;A] where
  carrier := {x | ∀ i, ∃ b, x.val i = t^(r+1) • b}
  zero_mem' _ := ⟨0,(smul_zero _).symm⟩
  add_mem' {x y} hx hy i := by
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := hy i
    exact ⟨a+b,(congrArg₂ (· + ·) ha hb).trans (smul_add _ _ _).symm⟩
  smul_mem' c x hx i := by
    obtain ⟨a,ha⟩ := hx i
    exact ⟨c • a,(congrArg (c • ·) ha).trans (smul_comm _ _ _)⟩

local notation "N[" r ";" n "]" => levelKernel (l := l) t A r n
local notation "Q[" r ";" n "]" => (RF[t;n;A] ⧸ N[r;n])

private theorem level_compat (D : ∀ n : ℤ, RF[t;n;A] →ₗ[V] RF[t;n+1;A])
    (hd : ∀ n x, tateCoeff (D n x) = tateDiffCoeff p X lam (tateCoeff x))
    (r : ℕ) (n : ℤ) :
    N[r;n] ≤ (N[r;n+1]).comap (D n) := by
  intro x hx
  have hx' (z : Mon) : ∃ a, tateCoeff x z = t^(r+1) • a := by
    by_cases h : tateDegree z = n
    · rw [tateCoeff,dite_eq_left h]; exact hx ⟨z,h⟩
    exact ⟨0,by rw [coeff_degree x _ h,smul_zero]⟩
  intro z
  change ∃ a, (D n x).val z = _
  have he := congrFun (hd n x) z.val
  rw [tateCoeff,dite_eq_left z.property] at he
  rw [he]
  refine diff_div_at p X lam _ _ _ ?_ (fun _ _ _ _ _ => hx' _)
  intro i hi
  obtain ⟨a,ha⟩ := hx' (z.val.1.erase i,z.val.2)
  exact ⟨X i a,by rw [ha,map_smul]⟩

private def stepRows (r : ℕ) (n : ℤ) : Q[r+1;n] →ₗ[V] Q[r;n] :=
  (N[r+1;n]).mapQ (N[r;n]) LinearMap.id (by
    intro x hx i
    obtain ⟨a,ha⟩ := hx i
    exact ⟨t • a,ha.trans (by rw [pow_succ,mul_smul])⟩)

private theorem level_square (D : ∀ n : ℤ, RF[t;n;A] →ₗ[V] RF[t;n+1;A])
    (hd : ∀ n x, tateCoeff (D n x) = tateDiffCoeff p X lam (tateCoeff x))
    (hc : ∀ i j, Commute (X i) (X j))
    (hr : ∀ i, X i ^ p = lam i.2 • X (tateNext i)) (hp : 1 < p)
    (n : ℤ) (x : RF[t;n;A]) : D (n+1) (D n x) = 0 := by
  apply coeff_inj
  rw [hd,hd]
  funext z
  rw [tateDiffCoeff_square lam hc hr hp, tateCoeff]
  split_ifs <;> rfl

private theorem levels_of_rows (D : ∀ n : ℤ, RF[t;n;A] →ₗ[V] RF[t;n+1;A])
    (hd : ∀ n x, tateCoeff (D n x) = tateDiffCoeff p X lam (tateCoeff x))
    (hs : ∀ n x, D (n+1) (D n x) = 0) :
    ∃ P, Nonempty (TateReductions t p X lam P) := by
  let Y (r : ℕ) (n : ℤ) := ModuleCat.of V Q[r;n]
  let d (r : ℕ) (n : ℤ) : Y r n ⟶ Y r (n+1) :=
    ModuleCat.ofHom ((N[r;n]).mapQ (N[r;n+1]) (D n) (level_compat D hd r n))
  have hsq (r : ℕ) (n : ℤ) : d r n ≫ d r (n+1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := (N[r;n]).mkQ_surjective x
    change (N[r;n+1+1]).mkQ (D (n+1) (D n a)) = 0
    rw [hs,map_zero]
  let C (r : ℕ) := CochainComplex.of (Y r) (d r) (hsq r)
  let step (r : ℕ) : C (r+1) ⟶ C r := {
    f n := ModuleCat.ofHom (stepRows r n)
    comm' := by
      intro i j hij
      change i+1 = j at hij
      subst j
      dsimp only [C,CochainComplex.of]
      rw [CochainComplex.of_d,CochainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨a,rfl⟩ := (N[r+1;i]).mkQ_surjective x
      rfl }
  let P := Functor.ofOpSequence step
  refine ⟨P,⟨⟨fun r n => (N[r;n]).mkQ,fun r n => (N[r;n]).mkQ_surjective,?_,?_,?_⟩⟩⟩
  · intro r n x y
    exact Submodule.Quotient.eq (N[r;n])
  · intro r s h n x
    induction h with
    | refl =>
      rw [show (homOfLE (show r ≤ r from le_rfl)).op = 𝟙 (op r) from Subsingleton.elim _ _,
        P.map_id]
      rfl
    | @step s h ih =>
      rw [show (homOfLE (show r ≤ s+1 from Nat.le_succ_of_le h)).op =
        (homOfLE (Nat.le_succ s)).op ≫ (homOfLE h).op from Subsingleton.elim _ _,
        P.map_comp, HomologicalComplex.comp_f,Functor.ofOpSequence_map_homOfLE_succ]
      exact ih
  intro r n x y h z
  change CochainComplex.of.d (Y r) (d r) n (n+1) _ = _ at h
  rw [CochainComplex.of_d] at h
  have hh : (N[r;n+1]).mkQ y = (N[r;n+1]).mkQ (D n x) := h.symm
  have hv := congrFun (hd n x) z.val
  rw [tateCoeff,dite_eq_left z.property] at hv
  rw [← hv]
  exact (Submodule.Quotient.eq (N[r;n+1])).mp hh z

/-- Paper: Complete (III.4.5.2.3), p. 345. The commuting Tate operators
and their decay define the complexes at all finite levels, with reduction
on each coefficient. -/
theorem tateReductions_exist (t : V) (p : ℕ) (X : Idx → Module.End V A) (lam : ℕ → V)
    (hp : 1 < p) (hc : ∀ i j, Commute (X i) (X j))
    (hr : ∀ i, X i ^ p = lam i.2 • X (tateNext i))
    (hx : ∀ r : ℕ, ∃ N : ℕ, ∀ i : Idx, N ≤ i.2 → ∀ a, ∃ b, X i a = t^r • b) :
    ∃ P, Nonempty (TateReductions t p X lam P) := by
  let D := tateRows t p X lam hx
  have hd (n : ℤ) (x : RF[t;n;A]) : tateCoeff (D n x) = tateDiffCoeff p X lam (tateCoeff x) := by
    unfold D tateRows
    exact coeff_rows (diff_degree p X lam) x
  exact levels_of_rows D hd (level_square D hd hc hr hp)

end Stages

end Retract

end Masullo.ADIII.IntegralTate
