module

public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalage_Maps
public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalage_Fractions

/-!
# Termwise localization of regular Barratt–Eccles algebras
-/

noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage

open CategoryTheory HomologicalComplex BarrattEccles Equiv External
open Masullo.ADI.Scholze BEOperations

variable {R : CommRingCat.{0}} {r n : ℕ}
local notation "Op" r => Homogeneous (DGOperad.obj (BE R) r)
local notation "El" K => (Σ i : ℤ, ModuleCat.carrier (HomologicalComplex.X K i))

open LocalizedModule

section Transport

variable {A : BEAlgebra R} {B : BEOperations R} {S : Submonoid R}

/-- An action on localized cochains extending the given operations. -/
private structure Extension (S : Submonoid R) (A : BEAlgebra R) (B : BEOperations R) where
  f : A.X ⟶ B.X
  loc (i : ℤ) : IsLocalizedModule S (f.f i).hom
  act {r n : ℕ} (p : Fin r → ℤ) (a : ((BE R).obj r).X n) (x : ∀ i, A.X.X (p i)) :
    f.f _ (A.act p a x) = B.act p a (fun i ↦ f.f _ (x i))
  one : f.f 0 A.one = B.one
  mul (p q : ℤ) (x : A.X.X p) (y : A.X.X q) :
    f.f (p+q) (A.mul p q x y) = B.mul p q (f.f p x) (f.f q y)

namespace Extension

variable (e : Extension S A B)

private def up (x : El A.X) : El B.X := ⟨x.1, e.f.f _ x.2⟩

include e in
private theorem cancel (c : R) (hc : c ∈ S) (i : ℤ) : IsSMulRegular (B.X.X i) c := by
  have := e.loc i
  exact IsLocalizedModule.smul_injective (e.f.f i).hom (⟨c,hc⟩ : S)

include e in
private theorem cancelEl (c : R) (hc : c ∈ S) : Function.Injective (scale (K := B.X) c) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  obtain ⟨rfl,hv⟩ := Sigma.mk.inj h
  exact congrArg (Sigma.mk i) (e.cancel c hc i (eq_of_heq hv))

private theorem clear (x : El B.X) : ∃ s : R, s ∈ S ∧ ∃ u : El A.X, scale s x = e.up u := by
  have := e.loc x.1
  obtain ⟨⟨u,s⟩,hs⟩ := IsLocalizedModule.surj S (e.f.f x.1).hom x.2
  exact ⟨s, s.property, ⟨x.1,u⟩, congrArg (Sigma.mk x.1) hs⟩

private theorem up_scale (c : R) (u : El A.X) : e.up (scale c u) = scale c (e.up u) :=
  congrArg (Sigma.mk u.1) (map_smul (e.f.f u.1).hom _ _)

private theorem run {x : Fin r → El B.X} {s : Fin r → R} {u : Fin r → El A.X}
    (a : Op r) (h : ∀ i, scale (s i) (x i) = e.up (u i)) :
    scale (∏ i, s i) (B.run a x) = e.up (A.run a u) := by
  rw [← run_scale, funext h]
  exact congrArg (Sigma.mk (A.run a u).1)
    (e.act (fun i ↦ (u i).1) a.val (fun i ↦ (u i).2)).symm

private theorem term (j : ℤ) (u : El A.X) :
    B.term j (e.up u) = e.f.f j (A.term j u) := by
  obtain ⟨i,u⟩ := u
  unfold BEOperations.term up
  by_cases h : i = j
  · subst j
    rw [dite_eq_left rfl, dite_eq_left rfl]
    rfl
  · rw [dite_eq_right h, dite_eq_right h, map_zero]

private theorem term_run {x : Fin r → El B.X} {s : Fin r → R} {u : Fin r → El A.X}
    (j : ℤ) (a : Op r) (h : ∀ i, scale (s i) (x i) = e.up (u i)) :
    (∏ i, s i) • B.term j (B.run a x) = e.f.f j (A.term j (A.run a u)) := by
  rw [← term_scale, e.run a h, e.term]

private theorem boundary {x : Fin r → El B.X} {s : Fin r → R} {u : Fin r → El A.X}
    (j : ℤ) (a : Op r) (h : ∀ i, scale (s i) (x i) = e.up (u i)) :
    (∏ i, s i) • B.firstTerm j a x = e.f.f j (A.firstTerm j a u) := by
  unfold firstTerm
  split
  · rw [smul_zero, map_zero]
  · exact e.term_run j _ h

private theorem diff {x : El B.X} {s : R} {u : El A.X} (h : scale s x = e.up u) :
    scale s (delta B.X x) = e.up (delta A.X u) := by
  have hd : delta B.X (scale s x) = scale s (delta B.X x) :=
    congrArg (Sigma.mk (x.1+1)) (map_smul (B.X.d _ _).hom _ _)
  rw [← hd, h]
  exact congrArg (Sigma.mk (u.1+1)) (ConcreteCategory.congr_hom (e.f.comm u.1 (u.1+1)) u.2)

private theorem input {x : Fin r → El B.X} {s : Fin r → R} {u : Fin r → El A.X}
    (j : ℤ) (a : Op r) (h : ∀ i, scale (s i) (x i) = e.up (u i)) (i : Fin r) :
    (∏ i, s i) • B.inputTerm j a x i = e.f.f j (A.inputTerm j a u i) := by
  have hu (k : Fin r) :
      scale (s k) (Function.update x i (delta B.X (x i)) k) =
        e.up (Function.update u i (delta A.X (u i)) k) := by
    by_cases hk : k = i
    · subst k
      rw [Function.update_self, Function.update_self]
      exact e.diff (h i)
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
      exact h k
  have hd (k : Fin r) : (x k).1 = (u k).1 := congrArg Sigma.fst (h k)
  let sign := ((∑ k, if k < i then (u k).1 else 0) - a.deg).negOnePow
  dsimp only [inputTerm]
  simp only [hd]
  erw [← sign_comm, e.term_run j a hu]
  exact (map_zsmul (e.f.f j).hom (sign : ℤ) _).symm

private theorem d_at (a : Op r) (u : Fin r → El A.X) (j : ℤ) (hj : (A.run a u).1 = j) :
    A.X.d j (j+1) (A.term j (A.run a u)) =
      A.firstTerm (j+1) a u + ∑ i, A.inputTerm (j+1) a u i := by
  subst j
  rw [BEOperations.term, dite_eq_left rfl]
  exact A.laws.differential a u

include e in
private theorem differential (a : Op r) (x : Fin r → El B.X) :
    let z := B.run a x
    B.X.d z.1 (z.1+1) z.2 =
      B.firstTerm (z.1+1) a x + ∑ i, B.inputTerm (z.1+1) a x i := by
  intro z
  choose s hs u h using fun i ↦ e.clear (x i)
  have hj : (A.run a u).1 = z.1 := (congrArg Sigma.fst (e.run a h)).symm
  have hz : (∏ i, s i) • z.2 = e.f.f z.1 (A.term z.1 (A.run a u)) := by
    have he := e.term_run z.1 a h
    rw [BEOperations.term, dite_eq_left rfl] at he
    exact he
  apply e.cancel (∏ i, s i) (S.prod_mem (fun i _ ↦ hs i)) _
  dsimp only
  rw [← map_smul, hz, smul_add, Finset.smul_sum, e.boundary _ a h]
  simp only [e.input _ a h, ← map_sum, ← map_add, ← d_at a u z.1 hj]
  exact ConcreteCategory.congr_hom (e.f.comm z.1 (z.1+1)) _

include e in
private theorem laws : B.Laws where
  unit x := by
    obtain ⟨s,hs,u,h⟩ := e.clear x
    apply e.cancelEl s hs
    have he := e.run (r := 1) (x := fun _ ↦ x) (s := fun _ ↦ s) (u := fun _ ↦ u)
      ⟨0,(BE R).unit.f 0 (1 : R)⟩ (fun _ ↦ h)
    rw [Fin.prod_univ_one, A.laws.unit, ← h] at he
    exact he
  equivariant g a x := by
    choose s hs u h using fun i ↦ e.clear (x i)
    apply e.cancelEl (∏ i, s i) (S.prod_mem (fun i _ ↦ hs i))
    have hd (i : _) : (x i).1 = (u i).1 := congrArg Sigma.fst (h i)
    let t := (-1 : R) ^ inversions g.symm (fun i ↦ (x i).1.natAbs)
    change scale _ _ = scale _ (scale t (B.run a (x ∘ g.symm)))
    have hv := e.run (x := x ∘ g.symm) (u := u ∘ g.symm) (s := s ∘ g.symm)
      a (fun i ↦ h (g.symm i))
    rw [show ∏ i, (s ∘ g.symm) i = ∏ i, s i from g.symm.prod_comp s] at hv
    rw [e.run _ h, scale_comm _ t, hv, ← e.up_scale, A.laws.equivariant]
    simp only [t, hd, scale]
  substitute b a d x := by
    choose s hs u h using fun i ↦ e.clear (x i)
    apply e.cancelEl (∏ i, s i) (S.prod_mem (fun i _ ↦ hs i))
    have hd (i : _) : (x i).1 = (u i).1 := congrArg Sigma.fst (h i)
    let t := (-1 : R) ^ crossings b (fun i ↦ (d i).deg) (fun j ↦ (x j).1.natAbs)
    change scale _ _ = scale _ (scale t (B.run a (fun i ↦ B.run (d i) (fun j ↦ x (b ⟨i,j⟩)))))
    have hv := e.run (x := fun i ↦ B.run (d i) (fun j ↦ x (b ⟨i,j⟩)))
      (u := fun i ↦ A.run (d i) (fun j ↦ u (b ⟨i,j⟩)))
      (s := fun i ↦ ∏ j, s (b ⟨i,j⟩)) a
      (fun i ↦ e.run (d i) (x := fun j ↦ x (b ⟨i,j⟩)) (s := fun j ↦ s (b ⟨i,j⟩))
        (u := fun j ↦ u (b ⟨i,j⟩)) (fun j ↦ h (b ⟨i,j⟩)))
    rw [← Fintype.prod_sigma (fun z ↦ s (b z)), b.prod_comp s] at hv
    rw [e.run _ h, scale_comm _ t, hv, ← e.up_scale, A.laws.substitute]
    simp only [t, hd, scale]
  differential := e.differential
  nullary := by
    have he := e.run (x := Fin.elim0) (u := Fin.elim0) (s := Fin.elim0)
      (identityVertex R 0) (fun i ↦ Fin.elim0 i)
    rw [Fin.prod_univ_zero, scale_one, A.laws.nullary] at he
    exact he.trans (congrArg (Sigma.mk 0) e.one)
  binary p q x y := by
    have := e.loc p
    have := e.loc q
    obtain ⟨⟨u,s⟩,hu⟩ := IsLocalizedModule.surj S (e.f.f p).hom x
    obtain ⟨⟨v,t⟩,hv⟩ := IsLocalizedModule.surj S (e.f.f q).hom y
    have h (i : Fin 2) : scale (![s.val,t.val] i) (![⟨p,x⟩,⟨q,y⟩] i) =
        e.up (![⟨p,u⟩,⟨q,v⟩] i) := by
      fin_cases i
      · exact congrArg (Sigma.mk p) hu
      · exact congrArg (Sigma.mk q) hv
    have he := e.run (identityVertex R 2) h
    rw [Fin.prod_univ_two, A.laws.binary] at he
    apply e.cancelEl (s.val*t.val) (S.mul_mem s.property t.property)
    refine he.trans (congrArg (Sigma.mk (p+q)) ?_)
    change e.f.f _ (A.mul p q u v) = (s.val*t.val) • B.mul p q x y
    have hs : e.f.f p u = s.val • x := hu.symm
    have ht : e.f.f q v = t.val • y := hv.symm
    rw [e.mul, hs, ht, map_smul (B.mul p q), LinearMap.smul_apply, map_smul, mul_smul]

end Extension
end Transport

public section

section Objects

variable (μ : R)
local notation "T" => Submonoid.powers μ

/-- Localization followed by restriction to the original scalar ring. -/
@[expose] def fractions : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (LocalizedModule T M)
  map {M N} f := ModuleCat.ofHom (IsLocalizedModule.map T (mkLinearMap T M) (mkLinearMap T N) f.hom)
  map_id M := ModuleCat.hom_ext (IsLocalizedModule.map_id T (mkLinearMap T M))
  map_comp {M N P} f g := ModuleCat.hom_ext (IsLocalizedModule.map_comp' T (mkLinearMap T M)
    (mkLinearMap T N) (mkLinearMap T P) f.hom g.hom)

instance fractionsAdditive : (fractions μ).Additive where
  map_add {M N} f g := ModuleCat.hom_ext
    (map_add (IsLocalizedModule.map T (mkLinearMap T M) (mkLinearMap T N)) f.hom g.hom)


variable (A : BEAlgebra R)

theorem incl_inj (h : Regular μ A) (i : ℤ) :
    Function.Injective (mkLinearMap T (A.X.X i)) := by
  apply (IsLocalizedModule.injective_iff_isRegular T _).mpr
  rintro ⟨_, n, rfl⟩
  exact (h i).pow n

/-- The original bilinear operation extended once in each variable. -/
@[expose] def fractionMul (p q : ℤ) :
    LocalizedModule T (A.X.X p) →ₗ[R] LocalizedModule T (A.X.X q) →ₗ[R]
      LocalizedModule T (A.X.X (p+q)) :=
  let g := mkLinearMap T (A.X.X (p+q))
  let e := IsLocalizedModule.map T (mkLinearMap T (A.X.X q)) g
  have : IsLocalizedModule T (LinearMap.id (R := R) (M := LocalizedModule T (A.X.X (p+q)))) :=
    isLocalizedModule_id T _ (Localization T)
  let d := IsLocalizedModule.map T (mkLinearMap T (A.X.X p))
    (LinearMap.id (R := R) (M := LocalizedModule T (A.X.X (p+q))))
  (d.comp (e.comp (A.mul p q)).flip).flip

/-- Extension of all the operations to fractions. -/
@[expose] def fractionOps (h : Regular μ A) : BEOperations R where
  X := ((fractions μ).mapHomologicalComplex (.up ℤ)).obj A.X
  act p := (localizeMultilinear T (fun i ↦ incl_inj μ A h (p i))).comp (A.act p)
  mul := fractionMul μ A
  one := mkLinearMap T (A.X.X 0) A.one

/-- The canonical cochain map to fractions. -/
@[expose] def fractionMap : A.X ⟶ ((fractions μ).mapHomologicalComplex (.up ℤ)).obj A.X where
  f i := ModuleCat.ofHom (mkLinearMap T (A.X.X i))
  comm' i j _ := ModuleCat.hom_ext (IsLocalizedModule.map_comp T
    (mkLinearMap T (A.X.X i)) (mkLinearMap T (A.X.X j)) (A.X.d i j).hom)

private def extensionData (h : Regular μ A) : Extension T A (fractionOps μ A h) where
  f := fractionMap μ A
  loc i := inferInstanceAs (IsLocalizedModule T (mkLinearMap T (A.X.X i)))
  act p a x := (localizeMultilinear_apply T (A.act p a)
    (fun i ↦ incl_inj μ A h (p i)) x).symm
  one := rfl
  mul p q x y := by
    change mkLinearMap T _ (A.mul p q x y) =
      fractionMul μ A p q (mkLinearMap T _ x) (mkLinearMap T _ y)
    simp only [fractionMul, LinearMap.flip_apply, LinearMap.comp_apply, IsLocalizedModule.map_apply, LinearMap.id_apply]

/-- The localized algebra A[1/μ] as a strict algebra over R. -/
@[expose] def localized (h : Regular μ A) : BEAlgebra R :=
  ⟨fractionOps μ A h, by exact (extensionData μ A h).laws⟩

theorem localized_X (h : Regular μ A) : (localized μ A h).X = ((fractions μ).mapHomologicalComplex (.up ℤ)).obj A.X := by rfl

/-- Canonical strict morphism from A to its localization. -/
def localize (h : Regular μ A) : A ⟶ localized μ A h where
  map := fractionMap μ A
  action := (extensionData μ A h).act

theorem localize_isLocalizedModule (h : Regular μ A) (i : ℤ) :
    IsLocalizedModule T ((localize μ A h).map.f i).hom :=
  (extensionData μ A h).loc i

end Objects

section Weights

variable {μ : R} {A B : BEAlgebra R}
local notation "T" => Submonoid.powers μ
local notation "E" => etaObj μ A.X

private theorem regularPower (h : Regular μ A) (i : ℤ) (m : ℕ) :
    IsSMulRegular ((localized μ A h).X.X i) (μ^m) := by
  have := localize_isLocalizedModule μ A h i
  exact IsLocalizedModule.smul_injective ((localize μ A h).map.f i).hom
    (⟨μ^m,m,rfl⟩ : T)

private theorem weightExists (h : Regular μ A) (i : ℤ) (x : (E).X i) :
    ∃ y : (localized μ A h).X.X i, μ^(-i).toNat • y =
      μ^i.toNat • (localize μ A h).map.f i (first μ A.X i x) := by
  have := localize_isLocalizedModule μ A h i
  let f := ((localize μ A h).map.f i).hom
  let s : T := ⟨μ^(-i).toNat,_,rfl⟩
  refine ⟨IsLocalizedModule.mk' f (μ^i.toNat • first μ A.X i x) s, ?_⟩
  exact (IsLocalizedModule.mk'_cancel' f _ s).trans (map_smul f _ _)

private def weight (h : Regular μ A) (i : ℤ) : (E).X i →ₗ[R] (localized μ A h).X.X i where
  toFun x := (weightExists h i x).choose
  map_add' x y := by
    apply regularPower h i (-i).toNat
    dsimp only
    rw [(weightExists h i (x+y)).choose_spec, smul_add, (weightExists h i x).choose_spec,
      (weightExists h i y).choose_spec, map_add, map_add, smul_add]
  map_smul' c x := by
    apply regularPower h i (-i).toNat
    dsimp only [RingHom.id_apply]
    rw [(weightExists h i (c • x)).choose_spec, smul_comm _ c, (weightExists h i x).choose_spec,
      map_smul, map_smul, smul_comm]

private theorem weight_eq (h : Regular μ A) (i : ℤ) (x : (E).X i)
    (m l : ℕ) (he : i + m = l) :
    μ^m • weight h i x = μ^l • (localize μ A h).map.f i (first μ A.X i x) := by
  have hw : μ^(-i).toNat • weight h i x =
      μ^i.toNat • (localize μ A h).map.f i (first μ A.X i x) :=
    (weightExists h i x).choose_spec
  apply regularPower h i (-i).toNat
  dsimp only
  rw [smul_comm _ (μ^m), hw, ← mul_smul, ← mul_smul, ← pow_add, ← pow_add,
    show m + i.toNat = (-i).toNat + l by omega]

private theorem weight_d (h : Regular μ A) (i : ℤ) (x : (E).X i) :
    (localized μ A h).X.d i (i+1) (weight h i x) =
      weight h (i+1) ((E).d i (i+1) x) := by
  apply regularPower h (i+1) (-i).toNat
  dsimp only
  rw [← map_smul, weight_eq h i x _ i.toNat (by omega),
    weight_eq h (i+1) _ _ (i.toNat+1) (by omega), map_smul]
  refine (congrArg (μ^i.toNat • ·) (ConcreteCategory.congr_hom
    ((localize μ A h).map.comm i (i+1)) (first μ A.X i x))).trans ?_
  change μ^i.toNat • (localize μ A h).map.f _ (A.X.d i (i+1) (first μ A.X i x)) = _
  rw [d_first, map_smul, pow_succ, mul_smul]

private theorem weight_act (h : Regular μ A) (p : Fin r → ℤ) (a : ((BE R).obj r).X n)
    (x : ∀ i, (E).X (p i)) :
    weight h _ ((etaBE μ A h).act p a x) =
      (localized μ A h).act p a (fun i ↦ weight h _ (x i)) := by
  let l := ∑ i, (p i).toNat
  let m := ∑ i, (-(p i)).toNat
  have he : (∑ i, p i) - (n : ℤ) + ↑(m+n) = (l : ℤ) := by
    have hs : (∑ i, p i) + m = (l : ℤ) := by
      unfold l m
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by omega
    omega
  have hs : μ^m • (localized μ A h).act p a (fun i ↦ weight h _ (x i)) =
      μ^l • (localized μ A h).act p a
        (fun i ↦ (localize μ A h).map.f _ (first μ A.X _ (x i))) := by
    have eu (i : Fin r) := weight_eq h _ (x i) (-(p i)).toNat (p i).toNat (by omega)
    have hv := congrArg ((localized μ A h).act p a) (funext eu)
    simp only [MultilinearMap.map_smul_univ, RingHom.id_apply, Finset.prod_pow_eq_pow_sum] at hv
    exact hv
  apply regularPower h _ (m+n)
  dsimp only
  erw [weight_eq h _ _ _ l he, first_act, map_smul, (localize μ A h).action,
    pow_add, mul_smul, smul_comm (μ^m), hs, smul_comm]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The all-degree strict morphism
to localized cochains, with negative powers interpreted in the localization. -/
def toLocalized (h : Regular μ A) : etaBE μ A h ⟶ localized μ A h where
  map :=
    { f := fun i ↦ ModuleCat.ofHom (weight h i)
      comm' := by
        rintro i _ rfl
        exact ModuleCat.hom_ext (LinearMap.ext (weight_d h i)) }
  action := weight_act h

theorem toLocalized_apply (h : Regular μ A) (i : ℤ) (x : (E).X i)
    (m l : ℕ) (he : i + m = l) :
    μ^m • (toLocalized h).map.f i x =
      μ^l • (localize μ A h).map.f i (first μ A.X i x) :=
  weight_eq h i x m l he

theorem toOriginal_localize (h : Regular μ A) (b : Nonnegative A) :
    toOriginal h b ≫ localize μ A h = toLocalized h := by
  apply BEAlgebra.Hom.ext
  apply HomologicalComplex.Hom.ext
  funext i
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  change (localize μ A h).map.f i (μ^i.toNat • first μ A.X i x) = weight h i x
  by_cases hi : 0 ≤ i
  · have he := weight_eq h i x 0 i.toNat (by omega)
    rw [pow_zero, one_smul] at he
    rw [map_smul, he]
  · have := b i (by omega)
    have hx : x = 0 := first_injective μ A.X h i (Subsingleton.elim _ _)
    subst x
    erw [map_zero, smul_zero, map_zero, map_zero]

end Weights

section Naturality
variable {μ : R} {A B : BEAlgebra R}

private theorem strict_of_localized (h : Regular μ A) (k : Regular μ B) (f : A ⟶ B)
    (g : (localized μ A h).X ⟶ (localized μ B k).X)
    (hg : ∀ i (x : A.X.X i), g.f i ((localize μ A h).map.f i x) =
      (localize μ B k).map.f i (f.map.f i x)) (p : Fin r → ℤ) (a : ((BE R).obj r).X n)
    (x : ∀ i, (localized μ A h).X.X (p i)) :
    g.f _ ((localized μ A h).act p a x) =
      (localized μ B k).act p a (fun i ↦ g.f _ (x i)) := by
  have clear (i : Fin r) : ∃ (m : ℕ) (u : A.X.X (p i)),
      μ^m • x i = (localize μ A h).map.f _ u := by
    have := localize_isLocalizedModule μ A h (p i)
    obtain ⟨⟨u,_,m,rfl⟩,hu⟩ := IsLocalizedModule.surj (Submonoid.powers μ)
      ((localize μ A h).map.f (p i)).hom (x i)
    exact ⟨m,u,hu⟩
  choose m u hu using clear
  have hv (i : Fin r) : μ^(m i) • g.f _ (x i) =
      (localize μ B k).map.f _ (f.map.f _ (u i)) := by rw [← map_smul, hu, hg]
  have hx := congrArg ((localized μ A h).act p a) (funext hu)
  have hy := congrArg ((localized μ B k).act p a) (funext hv)
  simp only [MultilinearMap.map_smul_univ, RingHom.id_apply, Finset.prod_pow_eq_pow_sum] at hx hy
  apply regularPower k _ (∑ i, m i)
  dsimp only
  rw [← map_smul, hx, hy, ← (localize μ A h).action, hg, f.action, (localize μ B k).action]

/-- Localizing a strict map. -/
def localizedHom (h : Regular μ A) (k : Regular μ B) (f : A ⟶ B) :
    localized μ A h ⟶ localized μ B k where
  map := ((fractions μ).mapHomologicalComplex (.up ℤ)).map f.map
  action := strict_of_localized h k f (((fractions μ).mapHomologicalComplex (.up ℤ)).map f.map)
    (fun i x ↦ IsLocalizedModule.map_apply
    (Submonoid.powers μ) (mkLinearMap _ (A.X.X i)) (mkLinearMap _ (B.X.X i)) (f.map.f i).hom x)

theorem localize_natural (h : Regular μ A) (k : Regular μ B) (f : A ⟶ B) :
    localize μ A h ≫ localizedHom h k f = f ≫ localize μ B k := by
  apply BEAlgebra.Hom.ext
  apply HomologicalComplex.Hom.ext
  funext i
  exact ModuleCat.hom_ext (IsLocalizedModule.map_comp (Submonoid.powers μ)
    (mkLinearMap _ (A.X.X i)) (mkLinearMap _ (B.X.X i)) (f.map.f i).hom)

theorem toLocalized_natural (h : Regular μ A) (k : Regular μ B) (f : A ⟶ B) :
    etaHom h k f ≫ toLocalized k = toLocalized h ≫ localizedHom h k f := by
  apply BEAlgebra.Hom.ext
  apply HomologicalComplex.Hom.ext
  funext i
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  change weight k i (((etaComplex μ).map f.map).f i x) =
    (localizedHom h k f).map.f i (weight h i x)
  apply regularPower k i (-i).toNat
  dsimp only
  let g := ((localizedHom h k f).map.f i).hom
  refine (weight_eq k i _ (-i).toNat i.toNat (by omega)).trans
    (Eq.trans ?_ (map_smul g (μ^(-i).toNat) (weight h i x)))
  refine Eq.trans ?_ (congrArg g (weight_eq h i x (-i).toNat i.toNat (by omega))).symm
  rw [map_smul g]
  exact congrArg (μ^i.toNat • ·) (IsLocalizedModule.map_apply (Submonoid.powers μ)
    (mkLinearMap _ (A.X.X i)) (mkLinearMap _ (B.X.X i)) (f.map.f i).hom (first μ A.X i x)).symm

end Naturality
end
end Masullo.Complete.EInfinity.BEDecalage
