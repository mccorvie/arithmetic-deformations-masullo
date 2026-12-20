module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.Algebra.Homology.Homotopy
import Masullo.PartIII.Chapter4.SmallerLocalComplex_Imports

/-! Complete, Part III, Chapter 4, §III.4.2.3.6 ("A smaller complex at a place", PDF pp. 320–321;
TeX lines 28833–28925) and Proposition III.4.2.3.3 (`3lt:tatecomp`).

At a fixed place `w ∣ v` with localized base `V_0 = B_{(w)}` and uniformizer `ϖ ∈ V_0`:
* Structure scalars `λ_j = ((p^{j+1})! / ((p^j)!)^p) ϖ^{p w_Q(p^j) - w_Q(p^{j+1})} ∈ V_0`
  (characterized without `ℕ`-subtraction) and unit ratios `u_{w,n} = ϖ^{w_Q(n)} / c_n ∈ V_0ˣ`.
* The distribution algebra `U = V_0[X_0, X_1, …]/(X_j^p - λ_j X_{j+1})` `(III.4.2.3.11)`
  (`3lt:dist`), its multi-variable tensor product `U^{(l)}`, its graded-dual identification,
  and its action on a framed crystal module `(N, conn)`.
* The free Tate divided power resolution `P_• = U ⊗ ⋀(e_0, e_1, …) ⊗ Γ_pd(b'_0, b'_1, …)`
  `(III.4.2.3.12)` (`3lt:tate`) with `d e_j = X_j`,
  `d (b'_j)^{[m]} = (X_j^{p-1} e_j - λ_j e_{j+1})(b'_j)^{[m-1]}`.
* The restricted Hom complex `Hom_U^{res}(P_•, M)` `(III.4.2.3.13)` (`3lt:smallcomplex`),
  its explicit low-degree differentials in one variable, and the framed de Rham complex with
  connection for `e = f_v = 1`.
* Proposition III.4.2.3.3 (`3lt:tatecomp`, p. 320): homotopy equivalence between
  `Hom_U^{res}(P_•, M)` and the normalized divided-difference complex of Theorem III.4.2.3.2
  for the identity embedding, and replacement by the ordinary de Rham complex when `e = f_v = 1`.

All standing hypotheses (`g : Ground F H`, `c : CoherentGenerators g`, `M : IntegralModel c`,
`hw : w.asIdeal.LiesOver v.asIdeal`, `hϖ : Irreducible ϖ`, the localized Taylor frame, etc.) are passed
explicitly rather than via proposition-typed `variable` binders. -/

/- Homogeneous comparison of free resolutions and their restricted duals,
followed by the normalized bar resolution used in Proposition III.4.2.3.3. -/
noncomputable section
namespace Masullo.ADIII
open CategoryTheory
section WeightedComparison

universe u₃
variable {U : Type} [CommRing U]

-- A splitting by weight, with no U-linearity required of the projections.
private structure slc303_Res (U : Type) [CommRing U] where
  I : ℕ → Type
  wt : ∀ k, I k → ℕ
  piece : ∀ k, ℕ → AddSubgroup (I k →₀ U)
  basic : ∀ k i, Finsupp.single i 1 ∈ piece k (wt k i)
  d : ∀ k, (I (k + 1) →₀ U) →ₗ[U] (I k →₀ U)
  graded : ∀ k n x, x ∈ piece (k + 1) n → d k x ∈ piece k n
  sq : ∀ k x, d k (d (k + 1) x) = 0
  exact : ∀ k x, d k x = 0 → x ∈ LinearMap.range (d (k + 1))
  proj : ∀ k, ℕ → (I k →₀ U) → (I k →₀ U)
  mem : ∀ k n x, proj k n x ∈ piece k n
  fix : ∀ k n x, x ∈ piece k n → proj k n x = x
  comm : ∀ k n x, d k (proj (k + 1) n x) = proj k n (d k x)

variable {P Q : slc303_Res U}
local notation "Ch" P:max k:max => (slc303_Res.I P k →₀ U)

private def slc303_G (P Q : slc303_Res U) (i j : ℕ) (f : Ch P i →ₗ[U] Ch Q j) : Prop :=
  ∀ n x, x ∈ P.piece i n → f x ∈ Q.piece j n

-- To check homogeneity of a U-linear map, check its values on the basis.
private def slc303_Ext (P Q : slc303_Res U) : Prop :=
  ∀ i j (f : P.I i → Ch Q j), (∀ a, f a ∈ Q.piece j (P.wt i a)) →
    slc303_G P Q i j (Finsupp.linearCombination U f)

private theorem slc303_lift (ext : slc303_Ext P Q) {i j : ℕ} (f : Ch P i →ₗ[U] Ch Q j)
    (hf : slc303_G P Q i j f) (hr : ∀ x, f x ∈ LinearMap.range (Q.d j)) :
    ∃ g : Ch P i →ₗ[U] Ch Q (j + 1), slc303_G P Q i (j + 1) g ∧ ∀ x, Q.d j (g x) = f x := by
  choose y hy using fun a ↦ LinearMap.mem_range.mp (hr (Finsupp.single a 1))
  let z (a : P.I i) := Q.proj (j + 1) (P.wt i a) (y a)
  refine ⟨Finsupp.linearCombination U z, ext _ _ _ (fun a ↦ Q.mem _ _ _), ?_⟩
  have h : (Q.d j).comp (Finsupp.linearCombination U z) = f := by
    apply Finsupp.lhom_ext
    intro a b
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul]
    dsimp only [z]
    rw [Q.comm, hy, Q.fix _ _ _ (hf _ _ (P.basic i a)), ← map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  exact LinearMap.congr_fun h

private structure slc303_Map (P Q : slc303_Res U) where
  f : ∀ k, Ch P k →ₗ[U] Ch Q k
  gr : ∀ k, slc303_G P Q k k (f k)
  comm : ∀ k x, Q.d k (f (k + 1) x) = f k (P.d k x)

private theorem slc303_compare (ext : slc303_Ext P Q) (a : Ch P 0 →ₗ[U] Ch Q 0)
    (ha : slc303_G P Q 0 0 a) (h0 : ∀ x, a (P.d 0 x) ∈ LinearMap.range (Q.d 0)) :
    ∃ F : slc303_Map P Q, F.f 0 = a := by
  let S (k : ℕ) := {f : Ch P k →ₗ[U] Ch Q k // slc303_G P Q k k f ∧
    ∀ x, f (P.d k x) ∈ LinearMap.range (Q.d k)}
  have step (k : ℕ) (f : S k) : ∃ g : S (k + 1), ∀ x, Q.d k (g.val x) = f.val (P.d k x) := by
    obtain ⟨g, hg, he⟩ := slc303_lift ext (f.val.comp (P.d k))
      (fun n x hx ↦ f.property.1 n _ (P.graded k n x hx)) f.property.2
    refine ⟨⟨g, hg, fun x ↦ Q.exact k _ ?_⟩, he⟩
    rw [he, LinearMap.comp_apply, P.sq, map_zero]
  let F : ∀ k, S k := Nat.rec (motive := S) ⟨a, ha, h0⟩ (fun k f ↦ (step k f).choose)
  exact ⟨⟨fun k ↦ (F k).val, fun k ↦ (F k).property.1,
    fun k ↦ (step k (F k)).choose_spec⟩, rfl⟩

private theorem slc303_homotopy (ext : slc303_Ext P P) (F : slc303_Map P Q)
    (G : slc303_Map Q P) (h0 : ∀ x, G.f 0 (F.f 0 x) = x) :
    ∃ h : ∀ k, Ch P k →ₗ[U] Ch P (k + 1), (∀ k, slc303_G P P k (k + 1) (h k)) ∧
      (∀ x, P.d 0 (h 0 x) = G.f 0 (F.f 0 x) - x) ∧
      ∀ k x, P.d (k + 1) (h (k + 1) x) + h k (P.d k x) = G.f (k + 1) (F.f (k + 1) x) - x := by
  let D (k : ℕ) := (G.f k).comp (F.f k) - LinearMap.id
  have hd (k x) : P.d k (D (k + 1) x) = D k (P.d k x) := by
    simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub,
      G.comm, F.comm]
  let S (k : ℕ) := {h : Ch P k →ₗ[U] Ch P (k + 1) // slc303_G P P k (k + 1) h ∧
    ∀ x, P.d k (h (P.d k x)) = D k (P.d k x)}
  have hz (x) : D 0 x = 0 := sub_eq_zero.mpr (h0 x)
  let z : S 0 := ⟨0, fun _ _ _ ↦ (P.piece _ _).zero_mem,
    fun x ↦ by rw [hz, LinearMap.zero_apply, map_zero]⟩
  have step (k : ℕ) (h : S k) : ∃ g : S (k + 1),
      ∀ x, P.d (k + 1) (g.val x) + h.val (P.d k x) = D (k + 1) x := by
    let d := D (k + 1) - h.val.comp (P.d k)
    have hg : slc303_G P P (k + 1) (k + 1) d := by
      intro n x hx
      exact (P.piece _ _).sub_mem ((P.piece _ _).sub_mem
        (G.gr _ _ _ (F.gr _ _ _ hx)) hx) (h.property.1 _ _ (P.graded _ _ _ hx))
    have hr (x) : d x ∈ LinearMap.range (P.d (k + 1)) := by
      apply P.exact
      rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hd, h.property.2, sub_self]
    obtain ⟨g, hgr, he⟩ := slc303_lift ext d hg hr
    refine ⟨⟨g, hgr, fun x ↦ ?_⟩, fun x ↦ ?_⟩
    · rw [he, LinearMap.sub_apply, LinearMap.comp_apply, P.sq, map_zero, sub_zero]
    · exact (eq_sub_iff_add_eq.mp (he x))
  let H : ∀ k, S k := Nat.rec (motive := S) z (fun k h ↦ (step k h).choose)
  refine ⟨fun k ↦ (H k).val, fun k ↦ (H k).property.1, ?_, fun k ↦ (step k (H k)).choose_spec⟩
  intro x
  exact (map_zero (P.d 0)).trans (hz x).symm

variable {A : Type} [CommRing A] {N : Type u₃} [AddCommGroup N]
  [Module A N] [Module U N] [SMulCommClass U A N] [SMulCommClass A U N]
  {B : ℕ → Set N} {C D : CochainComplex (ModuleCat.{u₃} A) ℕ}

-- Decay on an entire weight space simultaneously makes precomposition automatic.
private def slc303_Decay (P : slc303_Res U) (B : ℕ → Set N) (k : ℕ) (f : Ch P k →ₗ[U] N) :=
  ∀ r, ∃ W : ℕ, ∀ n, W ≤ n → ∀ x, x ∈ P.piece k n → f x ∈ B r

private structure slc303_Dual (P : slc303_Res U) (B : ℕ → Set N)
    (C : CochainComplex (ModuleCat.{u₃} A) ℕ) where
  ev : ∀ k, C.X k →ₗ[A] (Ch P k →ₗ[U] N)
  inj : ∀ k, Function.Injective (ev k)
  image : ∀ k f, f ∈ LinearMap.range (ev k) ↔ slc303_Decay P B k f
  delta : ∀ k x y, ev (k + 1) (C.d k (k + 1) x) y = ev k x (P.d k y)

private theorem slc303_pull (E : slc303_Dual P B C) (L : slc303_Dual Q B D)
    {i j : ℕ} (f : Ch P i →ₗ[U] Ch Q j) (hf : slc303_G P Q i j f) :
    ∃ t : D.X j ⟶ C.X i, ∀ x y, E.ev i (t x) y = L.ev j x (f y) := by
  have hex (x : D.X j) : ∃ z, E.ev i z = (L.ev j x).comp f := by
    apply LinearMap.mem_range.mp
    apply (E.image _ _).mpr
    intro r
    obtain ⟨W, hW⟩ := (L.image j _).mp (LinearMap.mem_range_self (L.ev j) x) r
    exact ⟨W, fun n hn y hy ↦ hW n hn _ (hf n y hy)⟩
  choose t ht using hex
  let g : D.X j →ₗ[A] C.X i :=
    { toFun := t
      map_add' := fun x y ↦ E.inj _ (by
        rw [map_add, ht, ht, ht, map_add]
        rfl)
      map_smul' := fun a x ↦ E.inj _ (by
        rw [RingHom.id_apply, map_smul, ht, ht, map_smul]
        rfl) }
  exact ⟨ModuleCat.ofHom g, fun x ↦ LinearMap.congr_fun (ht x)⟩

private theorem slc303_pullMap (E : slc303_Dual P B C) (L : slc303_Dual Q B D)
    (F : slc303_Map P Q) :
    ∃ t : D ⟶ C, ∀ k x y, E.ev k (t.f k x) y = L.ev k x (F.f k y) := by
  choose t ht using fun k ↦ slc303_pull E L (F.f k) (F.gr k)
  refine ⟨⟨t, ?_⟩, ht⟩
  intro i j h
  have he : i + 1 = j := h
  subst j
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ E.inj _ (LinearMap.ext fun y ↦ ?_))
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, E.delta, ht, ht, L.delta, F.comm]

private theorem slc303_pullHomotopy (E : slc303_Dual P B C)
    (ext : slc303_Ext P P) (F : slc303_Map P Q) (G : slc303_Map Q P)
    (h0 : ∀ x, G.f 0 (F.f 0 x) = x)
    (T : C ⟶ C) (ht : ∀ k x y, E.ev k (T.f k x) y = E.ev k x (G.f k (F.f k y))) :
    Nonempty (Homotopy T (𝟙 C)) := by
  obtain ⟨h, hg, hz, hs⟩ := slc303_homotopy ext F G h0
  choose t he using fun k ↦ slc303_pull E E (h k) (hg k)
  let H (i j : ℕ) (hij : (ComplexShape.up ℕ).Rel j i) : C.X i ⟶ C.X j := by
    have e : j + 1 = i := hij
    subst i
    exact t j
  let K := Homotopy.nullHomotopicMap' (C := C) (D := C) H
  have eq : T - 𝟙 C = K := by
    apply HomologicalComplex.hom_ext
    intro k
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ E.inj _ (LinearMap.ext fun y ↦ ?_))
    have lhs : (T - 𝟙 C).f k x = T.f k x - x := rfl
    rw [lhs, map_sub, LinearMap.sub_apply, ht, ← map_sub]
    cases k with
    | zero =>
      have e : K.f 0 = C.d 0 1 ≫ t 0 :=
        Homotopy.nullHomotopicMap'_f_of_not_rel_right (C := C) (D := C)
          (k₁ := 0) (k₀ := 1) rfl (fun i ↦ Nat.succ_ne_zero i) H
      rw [e, ModuleCat.comp_apply, he, E.delta, hz]
    | succ k =>
      have e : K.f (k + 1) x =
          t (k + 1) (C.d (k + 1) (k + 2) x) + C.d k (k + 1) (t k x) := by
        rw [show K.f (k + 1) = _ from Homotopy.nullHomotopicMap'_f
          (C := C) (D := C) (k₂ := k) (k₁ := k + 1) (k₀ := k + 2) rfl rfl H]
        rfl
      rw [e, map_add, LinearMap.add_apply, he, E.delta, E.delta, he, ← map_add, hs]
  refine ⟨Homotopy.equivSubZero.invFun ?_⟩
  rw [eq]
  exact Homotopy.nullHomotopy' H

private theorem slc303_equiv (E : slc303_Dual P B C) (L : slc303_Dual Q B D)
    (pp : slc303_Ext P P) (pq : slc303_Ext P Q) (qp : slc303_Ext Q P) (qq : slc303_Ext Q Q)
    (e : Ch P 0 ≃ₗ[U] Ch Q 0)
    (he : slc303_G P Q 0 0 e.toLinearMap) (hi : slc303_G Q P 0 0 e.symm.toLinearMap)
    (hr : ∀ x, e x ∈ LinearMap.range (Q.d 0) ↔ x ∈ LinearMap.range (P.d 0)) :
    Nonempty (HomotopyEquiv C D) := by
  obtain ⟨F, hf⟩ := slc303_compare pq e.toLinearMap he
    (fun x ↦ (hr _).mpr (LinearMap.mem_range_self _ x))
  obtain ⟨G, hg⟩ := slc303_compare qp e.symm.toLinearMap hi (fun x ↦
    (hr _).mp (by rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
                  exact LinearMap.mem_range_self _ x))
  obtain ⟨t, ht⟩ := slc303_pullMap E L F
  obtain ⟨s, hs⟩ := slc303_pullMap L E G
  have hc := slc303_pullHomotopy E pp F G (fun x ↦ by rw [hf, hg]; exact e.symm_apply_apply x)
    (s ≫ t) (fun k x y ↦ (ht k (s.f k x) y).trans (hs k x _))
  have hd := slc303_pullHomotopy L qq G F (fun x ↦ by rw [hf, hg]; exact e.apply_symm_apply x)
    (t ≫ s) (fun k x y ↦ (hs k (t.f k x) y).trans (ht k x _))
  exact ⟨s, t, hc.some, hd.some⟩

section Weights

variable {V J I K : Type} [CommRing V] [Algebra V U]

private structure slc303_Table (V U J : Type) [CommRing V] [CommRing U] [Algebra V U] where
  b : Module.Basis J V U
  deg : J → ℕ
  unit : ∃ j, deg j = 0 ∧ b j = 1
  mul : ∀ i j, ∃ k a, deg k = deg i + deg j ∧ b i * b j = (a : V) • b k

variable (T : slc303_Table V U J)

private def slc303_piece (w : I → ℕ) (n : ℕ) : Submodule V (I →₀ U) :=
  Submodule.span V {x | ∃ i j, w i + T.deg j = n ∧ x = Finsupp.single i (T.b j)}

private theorem slc303_one (w : I → ℕ) (i : I) :
    Finsupp.single i 1 ∈ slc303_piece T w (w i) := by
  obtain ⟨j, hj, he⟩ := T.unit
  exact Submodule.subset_span ⟨i, j, by rw [hj, add_zero], by rw [he]⟩

private theorem slc303_mul (w : I → ℕ) (j : J) {n : ℕ} {x : I →₀ U}
    (hx : x ∈ slc303_piece T w n) :
    T.b j • x ∈ slc303_piece T w (n + T.deg j) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, k, hk, rfl⟩ := h
    obtain ⟨l, a, hl, ha⟩ := T.mul j k
    rw [Finsupp.smul_single, smul_eq_mul, ha, ← Finsupp.smul_single]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨i, l, by omega, rfl⟩)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ h g => rw [smul_add]; exact Submodule.add_mem _ h g
  | smul a x _ h => rw [smul_comm]; exact Submodule.smul_mem _ a h

private theorem slc303_graded (w : I → ℕ) (v : K → ℕ) (f : (I →₀ U) →ₗ[U] (K →₀ U))
    (hf : ∀ i, f (Finsupp.single i 1) ∈ slc303_piece T v (w i))
    (n : ℕ) (x : I →₀ U) (hx : x ∈ slc303_piece T w n) :
    f x ∈ slc303_piece T v n := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, j, rfl, rfl⟩ := h
    have h := slc303_mul T v j (hf i)
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at h
    exact h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul a x _ h =>
    rw [← IsScalarTower.algebraMap_smul U a x, map_smul, IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ a h

private def slc303_proj (w : I → ℕ) (n : ℕ) : (I →₀ U) →ₗ[V] (I →₀ U) :=
  (Finsupp.basis (fun _ : I ↦ T.b)).constr V fun a ↦
    if w a.1 + T.deg a.2 = n then Finsupp.single a.1 (T.b a.2) else 0

private theorem slc303_proj_single (w : I → ℕ) (n : ℕ) (i : I) (j : J) :
    slc303_proj T w n (Finsupp.single i (T.b j)) =
      if w i + T.deg j = n then Finsupp.single i (T.b j) else 0 := by
  let b := Finsupp.basis (fun _ : I ↦ T.b)
  have e : b ⟨i, j⟩ = Finsupp.single i (T.b j) := by simp only [b, Finsupp.coe_basis]
  rw [slc303_proj, ← e, Module.Basis.constr_basis]
  simp only [e]

private theorem slc303_proj_piece (w : I → ℕ) (m n : ℕ) (x : I →₀ U)
    (hx : x ∈ slc303_piece T w m) :
    slc303_proj T w n x = if m = n then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, j, rfl, rfl⟩ := h
    exact slc303_proj_single T w n i j
  | zero => rw [map_zero, ite_self]
  | add x y _ _ h g => rw [map_add, h, g]; split <;> simp only [add_zero]
  | smul a x _ h => rw [map_smul, h]; split <;> simp only [smul_zero]

private theorem slc303_proj_mem (w : I → ℕ) (n : ℕ) (x : I →₀ U) :
    slc303_proj T w n x ∈ slc303_piece T w n := by
  let b := Finsupp.basis (fun _ : I ↦ T.b)
  have hx : x ∈ Submodule.span V (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨⟨i, j⟩, rfl⟩ := h
    simp only [b, Finsupp.coe_basis, slc303_proj_single]
    split
    · rename_i h
      exact Submodule.subset_span ⟨i, j, h, rfl⟩
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul a x _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

private theorem slc303_comm (w : I → ℕ) (v : K → ℕ) (f : (I →₀ U) →ₗ[U] (K →₀ U))
    (hf : ∀ i, f (Finsupp.single i 1) ∈ slc303_piece T v (w i)) (n : ℕ) (x : I →₀ U) :
    f (slc303_proj T w n x) = slc303_proj T v n (f x) := by
  suffices (f.restrictScalars V).comp (slc303_proj T w n) =
      (slc303_proj T v n).comp (f.restrictScalars V) from LinearMap.congr_fun this x
  apply (Finsupp.basis (fun _ : I ↦ T.b)).ext
  rintro ⟨i, j⟩
  have h : Finsupp.single i (T.b j) ∈ slc303_piece T w (w i + T.deg j) :=
    Submodule.subset_span ⟨i, j, rfl, rfl⟩
  simp only [Finsupp.coe_basis, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    slc303_proj_single, slc303_proj_piece T v _ n _ (slc303_graded T w v f hf _ _ h)]
  split <;> simp only [map_zero]

private structure slc303_Data (T : slc303_Table V U J) where
  idx : ℕ → Type
  w : ∀ k, idx k → ℕ
  finite : ∀ k W, {i | w k i < W}.Finite
  d : ∀ k, (idx (k + 1) →₀ U) →ₗ[U] (idx k →₀ U)
  grade : ∀ k i, d k (Finsupp.single i 1) ∈ slc303_piece T (w k) (w (k + 1) i)
  sq : ∀ k x, d k (d (k + 1) x) = 0
  exact : ∀ k x, d k x = 0 → x ∈ LinearMap.range (d (k + 1))

variable {T}

private def slc303_res (p : slc303_Data T) : slc303_Res U where
  I := p.idx
  wt := p.w
  piece k n := (slc303_piece T (p.w k) n).toAddSubgroup
  basic k := slc303_one T (p.w k)
  d := p.d
  graded k := slc303_graded T _ _ _ (p.grade k)
  sq := p.sq
  exact := p.exact
  proj k n := slc303_proj T (p.w k) n
  mem k := slc303_proj_mem T (p.w k)
  fix k n x hx := (slc303_proj_piece T (p.w k) n n x hx).trans (ite_eq_left rfl)
  comm k := slc303_comm T _ _ _ (p.grade k)

private theorem slc303_ext (p q : slc303_Data T) : slc303_Ext (slc303_res p) (slc303_res q) := by
  dsimp only [slc303_Ext, slc303_G, slc303_res]
  intro i j f hf
  apply slc303_graded T (p.w i) (q.w j)
  intro a
  rw [Finsupp.linearCombination_single, one_smul]
  exact hf a

variable [Module V N] [IsScalarTower V U N]

private theorem slc303_decay_iff (p : slc303_Data T) (S : ℕ → Submodule U N)
    (hn : ∀ y : N, ∀ r, ∃ W, ∀ j, W ≤ T.deg j → T.b j • y ∈ S r)
    (k : ℕ) (f : (p.idx k →₀ U) →ₗ[U] N) :
    slc303_Decay (slc303_res p) (fun r ↦ (S r : Set N)) k f ↔
      ∀ r, ∃ W, ∀ i, W ≤ p.w k i → f (Finsupp.single i 1) ∈ S r := by
  dsimp only [slc303_Decay, slc303_res]
  constructor
  · intro hf r
    obtain ⟨W, hW⟩ := hf r
    exact ⟨W, fun i hi ↦ hW _ hi _ (slc303_one T (p.w k) i)⟩
  intro hf r
  obtain ⟨W, hW⟩ := hf r
  choose t ht using fun i ↦ hn (f (Finsupp.single i 1)) r
  obtain ⟨L, hL⟩ := ((p.finite k W).image t).bddAbove
  refine ⟨W + L, fun n hn x hx ↦ ?_⟩
  have hx' : x ∈ slc303_piece T (p.w k) n := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, j, he, rfl⟩ := h
    have h : T.b j • f (Finsupp.single i 1) ∈ S r := by
      by_cases hi : W ≤ p.w k i
      · exact (S r).smul_mem _ (hW i hi)
      have hle : t i ≤ L := hL ⟨i, lt_of_not_ge hi, rfl⟩
      exact ht i j (by omega)
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at h
    exact h
  | zero => rw [map_zero]; exact (S r).zero_mem
  | add x y _ _ h g => rw [map_add]; exact (S r).add_mem h g
  | smul a x _ h =>
    rw [← IsScalarTower.algebraMap_smul U a, map_smul]
    exact (S r).smul_mem _ h

private theorem slc303_by_single {f g : (I →₀ U) →ₗ[U] N}
    (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro i b
  have e := congrArg (b • ·) (h i)
  rw [← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at e
  exact e

private def slc303_eval (p : slc303_Data T) (k : ℕ) (c : C.X k →ₗ[A] (p.idx k → N)) :
    C.X k →ₗ[A] ((p.idx k →₀ U) →ₗ[U] N) where
  toFun x := Finsupp.linearCombination U (c x)
  map_add' x y := by
    apply slc303_by_single
    intro i
    simp only [map_add, Finsupp.linearCombination_single, one_smul, LinearMap.add_apply, Pi.add_apply]
  map_smul' a x := by
    apply slc303_by_single
    intro i
    simp only [RingHom.id_apply, map_smul, Finsupp.linearCombination_single, one_smul,
      LinearMap.smul_apply, Pi.smul_apply]

private structure slc303_Coeff (p : slc303_Data T) (S : ℕ → Submodule U N)
    (C : CochainComplex (ModuleCat.{u₃} A) ℕ) where
  c : ∀ k, C.X k →ₗ[A] (p.idx k → N)
  inj : ∀ k, Function.Injective (c k)
  image : ∀ k f, f ∈ LinearMap.range (c k) ↔
    ∀ r, ∃ W, ∀ i, W ≤ p.w k i → f i ∈ S r
  diff : ∀ k x i, c (k + 1) (C.d k (k + 1) x) i =
    Finsupp.linearCombination U (c k x) (p.d k (Finsupp.single i 1))

variable {S : ℕ → Submodule U N} {p q : slc303_Data T}

private def slc303_dual (hn : ∀ y : N, ∀ r, ∃ W, ∀ j, W ≤ T.deg j → T.b j • y ∈ S r)
    (E : slc303_Coeff p S C) :
    slc303_Dual (slc303_res p) (fun r ↦ (S r : Set N)) C where
  ev k := slc303_eval (C := C) p k (E.c k)
  inj k := by
    intro x y h
    apply E.inj k
    funext i
    have e : Finsupp.linearCombination U (E.c k x) = Finsupp.linearCombination U (E.c k y) := h
    simpa only [Finsupp.linearCombination_single, one_smul] using
      LinearMap.congr_fun e (Finsupp.single i 1)
  image k := by
    let ev := slc303_eval (C := C) p k (E.c k)
    have hs (x) (i) : ev x (Finsupp.single i 1) = E.c k x i :=
      (Finsupp.linearCombination_single U 1 i).trans (one_smul U _)
    suffices ∀ f : (p.idx k →₀ U) →ₗ[U] N, f ∈ LinearMap.range ev ↔
        slc303_Decay (slc303_res p) (fun r ↦ (S r : Set N)) k f from this
    intro f
    rw [slc303_decay_iff p S hn k f, ← E.image k (fun i ↦ f (Finsupp.single i 1))]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, funext fun i ↦ (hs x i).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, slc303_by_single fun i ↦ (hs x i).trans (congrFun hx i)⟩
  delta k x := by
    have e : Finsupp.linearCombination U (E.c (k + 1) (C.d k (k + 1) x)) =
        (Finsupp.linearCombination U (E.c k x)).comp (p.d k) := by
      apply slc303_by_single
      intro i
      rw [Finsupp.linearCombination_single, one_smul, E.diff, LinearMap.comp_apply]
    exact LinearMap.congr_fun e

private theorem slc303_main (hn : ∀ y : N, ∀ r, ∃ W, ∀ j, W ≤ T.deg j → T.b j • y ∈ S r)
    (E : slc303_Coeff p S C) (L : slc303_Coeff q S D)
    (e : (p.idx 0 →₀ U) ≃ₗ[U] (q.idx 0 →₀ U))
    (he : ∀ i, e (Finsupp.single i 1) ∈ slc303_piece T (q.w 0) (p.w 0 i))
    (hi : ∀ i, e.symm (Finsupp.single i 1) ∈ slc303_piece T (p.w 0) (q.w 0 i))
    (hr : ∀ x, e x ∈ LinearMap.range (q.d 0) ↔ x ∈ LinearMap.range (p.d 0)) :
    Nonempty (HomotopyEquiv C D) :=
  slc303_equiv (slc303_dual hn E) (slc303_dual hn L)
    (slc303_ext p p) (slc303_ext p q) (slc303_ext q p) (slc303_ext q q)
    e (slc303_graded T _ _ e.toLinearMap he) (slc303_graded T _ _ e.symm.toLinearMap hi) hr

end Weights
end WeightedComparison

section NormalizedBar

variable {V U : Type} [CommRing V] [CommRing U] [Algebra V U] {l k : ℕ}
local notation "Bar" l:max k:max => (Fin k → NonzeroMultiIndex l)

private structure slc303_Basis (V U : Type) [CommRing V] [CommRing U] [Algebra V U] (l : ℕ) where
  b : Module.Basis (Fin l → ℕ) V U
  c : (Fin l → ℕ) → (Fin l → ℕ) → V
  one : b 0 = 1
  mul : ∀ i j, b i * b j = c i j • b (i + j)

variable (B : slc303_Basis V U l)

private def slc303_table : slc303_Table V U (Fin l → ℕ) where
  b := B.b
  deg ν := ∑ i, ν i
  unit := ⟨0, by simp, B.one⟩
  mul i j := ⟨i + j, B.c i j, by simp only [Pi.add_apply, Finset.sum_add_distrib], B.mul i j⟩

private def slc303_wt (xs : Bar l k) := ∑ j, ∑ i, (xs j).1 i

private theorem slc303_finite (l k W : ℕ) : {xs : Bar l k | slc303_wt xs < W}.Finite := by
  let S := {ν : Fin l → ℕ | ∀ i, ν i ∈ {n | n < W}}
  have hS : S.Finite := Set.Finite.pi' (fun _ ↦ Set.finite_lt_nat W)
  refine (Set.Finite.pi' (fun _ : Fin k ↦ hS.preimage Subtype.val_injective.injOn)).subset ?_
  intro xs hx j i
  have hi := Finset.single_le_sum (f := fun i ↦ (xs j).1 i) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)
  have hj := Finset.single_le_sum (f := fun j ↦ ∑ i, (xs j).1 i) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)
  exact lt_of_le_of_lt (hi.trans hj) hx

private def slc303_merge (j : Fin k) (xs : Bar l (k + 1)) : Bar l k :=
  fun i ↦ if _ : i.val < j.val then xs i.castSucc
    else if _ : i.val = j.val then
      ⟨(xs j.castSucc).1 + (xs j.succ).1, fun h ↦
        (xs j.castSucc).2 (funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun h i)).1)⟩
    else xs i.succ

private def slc303_cons (a : NonzeroMultiIndex l) (xs : Bar l k) : Bar l (k + 1) :=
  Fin.cons a xs

private def slc303_plus (a b : NonzeroMultiIndex l) : NonzeroMultiIndex l :=
  ⟨a.1 + b.1, fun h ↦ a.2 (funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun h i)).1)⟩

private theorem slc303_merge_zero (a : NonzeroMultiIndex l) (xs : Bar l (k + 1)) :
    slc303_merge 0 (slc303_cons a xs) =
      slc303_cons (slc303_plus a (xs 0)) (fun i ↦ xs i.succ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [slc303_merge, slc303_cons, Fin.val_zero, Fin.val_succ, Nat.not_lt_zero,
      dite_false, Fin.cons_succ]
    exact dite_eq_right (by omega : ¬ i.val + 1 = 0)

private theorem slc303_merge_succ (a : NonzeroMultiIndex l) (xs : Bar l (k + 1)) (j : Fin k) :
    slc303_merge j.succ (slc303_cons a xs) = slc303_cons a (slc303_merge j xs) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [slc303_merge, slc303_cons, Fin.val_zero, Fin.val_succ, Nat.succ_pos,
      dite_true, Fin.castSucc_zero, Fin.cons_zero]
  | succ i =>
    simp only [slc303_merge, slc303_cons, Fin.val_succ, Nat.succ_lt_succ_iff,
      Fin.cons_succ, Fin.castSucc_succ]
    by_cases h : i.val < j.val
    · erw [dite_eq_left h, dite_eq_left h]
    erw [dite_eq_right h, dite_eq_right h]
    by_cases e : i.val = j.val
    · erw [dite_eq_left (congrArg (· + 1) e), dite_eq_left e]
    · erw [dite_eq_right (by omega : ¬ i.val + 1 = j.val + 1), dite_eq_right e]

private theorem slc303_cons_wt (a : NonzeroMultiIndex l) (xs : Bar l k) :
    slc303_wt (slc303_cons a xs) = (∑ i, a.1 i) + slc303_wt xs := by
  rw [slc303_wt, Fin.sum_univ_succ]
  simp only [slc303_cons, Fin.cons_zero, Fin.cons_succ, slc303_wt]

private theorem slc303_merge_wt (xs : Bar l (k + 1)) (j : Fin k) :
    slc303_wt (slc303_merge j xs) = slc303_wt xs := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    obtain ⟨a, ys, rfl⟩ : ∃ a ys, slc303_cons a ys = xs := ⟨_, _, Fin.cons_self_tail xs⟩
    cases j using Fin.cases with
    | zero =>
      rw [slc303_merge_zero, slc303_cons_wt, slc303_cons_wt]
      simp only [slc303_plus, Pi.add_apply, Finset.sum_add_distrib, add_assoc]
      exact congrArg (_ + ·) (Fin.sum_univ_succ (fun j ↦ ∑ i, (ys j).1 i)).symm
    | succ j => rw [slc303_merge_succ, slc303_cons_wt, slc303_cons_wt, ih]

local notation "BC" k:max => (Bar l k →₀ U)

private def slc303_barRow (xs : Bar l (k + 1)) : BC k :=
  Finsupp.single (fun i ↦ xs i.succ) (B.b (xs 0).1) +
    ∑ j : Fin k, ((-1 : ℤ) ^ (j.val + 1)) •
      B.c (xs j.castSucc).1 (xs j.succ).1 • Finsupp.single (slc303_merge j xs) 1

private def slc303_d (k : ℕ) : BC (k + 1) →ₗ[U] BC k :=
  Finsupp.linearCombination U (slc303_barRow B)

private theorem slc303_d_single (xs : Bar l (k + 1)) (u : U) :
    slc303_d B k (Finsupp.single xs u) = u • slc303_barRow B xs :=
  Finsupp.linearCombination_single _ _ _

private theorem slc303_grade (xs : Bar l (k + 1)) :
    slc303_d B k (Finsupp.single xs 1) ∈
      slc303_piece (slc303_table B) slc303_wt (slc303_wt xs) := by
  rw [slc303_d_single, one_smul, slc303_barRow]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨_, (xs 0).1, ?_, rfl⟩)
    (Submodule.sum_mem _ fun j _ ↦ ?_)
  · dsimp only [slc303_table, slc303_wt]
    rw [add_comm, Fin.sum_univ_succ (fun j ↦ ∑ i, (xs j).1 i)]
  · refine (slc303_piece (slc303_table B) slc303_wt (slc303_wt xs)).toAddSubgroup.zsmul_mem ?_ _
    apply Submodule.smul_mem
    rw [← slc303_merge_wt xs j]
    exact slc303_one _ _ _

-- The extra degeneracy moves the positive part of the coefficient into the tuple.
private def slc303_s (k : ℕ) : BC k →ₗ[V] BC (k + 1) := by
  classical
  exact (Finsupp.basis (fun _ : Bar l k ↦ B.b)).constr V fun p ↦
    if h : p.2 = 0 then 0 else Finsupp.single (slc303_cons ⟨p.2, h⟩ p.1) 1

private theorem slc303_s_single (xs : Bar l k) (a : NonzeroMultiIndex l) :
    slc303_s B k (Finsupp.single xs (B.b a.1)) = Finsupp.single (slc303_cons a xs) 1 := by
  let b := Finsupp.basis (fun _ : Bar l k ↦ B.b)
  have e : b ⟨xs, a.1⟩ = Finsupp.single xs (B.b a.1) := by simp only [b, Finsupp.coe_basis]
  rw [slc303_s, ← e, Module.Basis.constr_basis, dite_eq_right a.2]
  rfl

private theorem slc303_s_one (xs : Bar l k) :
    slc303_s B k (Finsupp.single xs 1) = 0 := by
  let b := Finsupp.basis (fun _ : Bar l k ↦ B.b)
  have e : b ⟨xs, 0⟩ = Finsupp.single xs 1 := by simp only [b, Finsupp.coe_basis, B.one]
  rw [slc303_s, ← e, Module.Basis.constr_basis, dite_eq_left rfl]

private theorem slc303_contract_pos (xs : Bar l (k + 1)) (a : NonzeroMultiIndex l) :
    slc303_d B (k + 1) (Finsupp.single (slc303_cons a xs) 1) =
      Finsupp.single xs (B.b a.1) - slc303_s B k (B.b a.1 • slc303_barRow B xs) := by
  rw [slc303_d_single, one_smul, slc303_barRow, slc303_barRow,
    Fin.sum_univ_succ, slc303_merge_zero, smul_add, Finset.smul_sum, map_add, map_sum,
    Finsupp.smul_single (B.b a.1), smul_eq_mul, B.mul, ← Finsupp.smul_single, map_smul]
  have ep : B.b (a.1 + (xs 0).1) = B.b (slc303_plus a (xs 0)).1 := rfl
  rw [ep, slc303_s_single, sub_eq_add_neg, neg_add, ← Finset.sum_neg_distrib]
  simp only [slc303_merge_succ]
  simp only [slc303_cons, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, Fin.val_zero,
    zero_add, pow_one, neg_one_smul, Fin.castSucc_succ, Fin.val_succ]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm (B.b _), smul_comm (B.b _), Finsupp.smul_single (B.b a.1), smul_eq_mul, mul_one,
    map_zsmul, map_smul, slc303_s_single, pow_succ, mul_neg_one, neg_smul]
  rfl

private theorem slc303_contract_unit (xs : Bar l (k + 1)) :
    slc303_s B k (slc303_barRow B xs) = Finsupp.single xs 1 := by
  rw [slc303_barRow, map_add, map_sum, slc303_s_single]
  simp only [map_zsmul, map_smul, slc303_s_one, smul_zero, Finset.sum_const_zero, add_zero]
  exact congrArg (fun t ↦ Finsupp.single t (1 : U)) (Fin.cons_self_tail xs)

private theorem slc303_contract (k : ℕ) (x : BC (k + 1)) :
    slc303_d B (k + 1) (slc303_s B (k + 1) x) = x - slc303_s B k (slc303_d B k x) := by
  let D (n : ℕ) := (slc303_d B n).restrictScalars V
  suffices (D (k + 1)).comp (slc303_s B (k + 1)) =
      LinearMap.id - (slc303_s B k).comp (D k) from LinearMap.congr_fun this x
  apply (Finsupp.basis (fun _ : Bar l (k + 1) ↦ B.b)).ext
  rintro ⟨xs, ν⟩
  simp only [Finsupp.coe_basis, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    D, LinearMap.restrictScalars_apply, slc303_d_single]
  by_cases h : ν = 0
  · rw [h, B.one, slc303_s_one, map_zero, one_smul, slc303_contract_unit, sub_self]
  · rw [slc303_s_single B xs ⟨ν, h⟩]
    exact slc303_contract_pos B xs ⟨ν, h⟩

private theorem slc303_d_zero (xs : Bar l 1) (u : U) :
    slc303_d B 0 (Finsupp.single xs u) =
      Finsupp.single (fun i ↦ xs i.succ) (u * B.b (xs 0).1) := by
  rw [slc303_d_single, slc303_barRow, Fintype.sum_empty, add_zero,
    Finsupp.smul_single, smul_eq_mul]

-- Each generator is in the image of s. The contraction identity gives d²s = sd²
-- in higher degrees, leaving just multiplication in degree two.
private theorem slc303_sq (k : ℕ) (x : BC (k + 2)) :
    slc303_d B k (slc303_d B (k + 1) x) = 0 := by
  induction k with
  | zero =>
    suffices (slc303_d B 0).comp (slc303_d B 1) = 0 from LinearMap.congr_fun this x
    apply slc303_by_single
    intro xs
    rw [LinearMap.comp_apply, slc303_d_single, one_smul, slc303_barRow, Fin.sum_univ_one,
      Fin.val_zero, pow_one, neg_one_smul, map_add, map_neg, slc303_d_zero,
      ← IsScalarTower.algebraMap_smul U (B.c _ _), map_smul, IsScalarTower.algebraMap_smul,
      slc303_d_zero, one_mul, B.mul, Finsupp.smul_single, LinearMap.zero_apply]
    rw [← sub_eq_add_neg, sub_eq_zero]
    exact congrArg₂ Finsupp.single (Subsingleton.elim _ _) rfl
  | succ k ih =>
    suffices (slc303_d B (k + 1)).comp (slc303_d B (k + 2)) = 0 from LinearMap.congr_fun this x
    apply slc303_by_single
    intro xs
    obtain ⟨a, ys, rfl⟩ : ∃ a ys, slc303_cons a ys = xs := ⟨_, _, Fin.cons_self_tail xs⟩
    rw [LinearMap.comp_apply, ← slc303_s_single B ys a, slc303_contract, map_sub,
      slc303_contract, ih, map_zero, sub_zero, sub_self, LinearMap.zero_apply]

private def slc303_bar : slc303_Data (slc303_table B) where
  idx k := Bar l k
  w _ := slc303_wt
  finite := slc303_finite l
  d := slc303_d B
  grade _ := slc303_grade B
  sq := slc303_sq B
  exact k x hx := ⟨slc303_s B _ x, by rw [slc303_contract, hx, map_zero, sub_zero]⟩

end NormalizedBar

end Masullo.ADIII
end

public section

noncomputable section

namespace Masullo.ADIII

universe u

open NumberField IsDedekindDomain CategoryTheory Limits
open scoped DirectSum TensorProduct

/-! ### Structure scalars `λ_j` and the distribution algebra `U` `(III.4.2.3.11)` -/

section DistributionAlgebra

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

section FactorialValuation

private theorem qFactorialVal_primePow {p f : ℕ} (hp : 1 < p) (hf : 0 < f) (j : ℕ) :
    qFactorialVal (p ^ f) (p ^ j) = ∑ i ∈ Finset.Icc 1 (j / f), p ^ (j - f * i) := by
  rw [qFactorialVal]
  have hle : j / f ≤ p ^ j := (Nat.div_le_self _ _).trans (Nat.lt_pow_self hp).le
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hle)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← pow_mul, Nat.pow_div _ (by omega : 0 < p)]
    rw [mul_comm f]
    exact (Nat.le_div_iff_mul_le hf).mp (Finset.mem_Icc.mp hi).2
  · intro i hi h
    rw [← pow_mul, Nat.div_eq_of_lt]
    apply (Nat.pow_lt_pow_iff_right hp).mpr
    have hlt : j / f < i := by
      by_contra! hle'
      exact h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hle'⟩)
    rw [mul_comm f]
    exact (Nat.div_lt_iff_lt_mul hf).mp hlt

private theorem qFactorialVal_primePow_succ {p f : ℕ} (hp : 1 < p) (hf : 0 < f) (j : ℕ) :
    qFactorialVal (p ^ f) (p ^ (j + 1)) =
      p * qFactorialVal (p ^ f) (p ^ j) + if f ∣ j + 1 then 1 else 0 := by
  have hsum : (∑ i ∈ Finset.Icc 1 (j / f), p ^ (j + 1 - f * i)) =
      p * ∑ i ∈ Finset.Icc 1 (j / f), p ^ (j - f * i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h := (Nat.le_div_iff_mul_le hf).mp (Finset.mem_Icc.mp hi).2
    rw [mul_comm i f] at h
    rw [show j + 1 - f * i = (j - f * i) + 1 by omega, pow_succ']
  rw [qFactorialVal_primePow hp hf, qFactorialVal_primePow hp hf, Nat.succ_div]
  split_ifs with h
  · rw [Finset.sum_Icc_succ_top (Nat.succ_pos _) _, hsum]
    have hdiv := Nat.div_mul_cancel h
    rw [Nat.succ_div_of_dvd h, mul_comm] at hdiv
    rw [hdiv, Nat.sub_self, pow_zero]
  · rw [add_zero, add_zero, hsum]

private theorem tateUniformizer_valuation {w : HeightOneSpectrum (𝓞 H)}
    {ϖ : Localization.AtPrime w.asIdeal} (hϖ : Irreducible ϖ) :
    w.valuation H (algebraMap (Localization.AtPrime w.asIdeal) H ϖ) = WithZero.exp (-1 : ℤ) := by
  rw [← w.valuation_maximalIdeal_localizationAtPrime, HeightOneSpectrum.valuation_of_algebraMap]
  exact (IsDiscreteValuationRing.maximalIdeal _).intValuation_singleton hϖ.ne_zero
    hϖ.maximalIdeal_eq

private theorem natFactorial_valuation_of_liesOver {w : HeightOneSpectrum (𝓞 H)} {p : ℕ}
    (hp : p.Prime) (hw : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) (n : ℕ) :
    w.valuation H (n.factorial : H) =
      WithZero.exp (-((w.asIdeal.ramificationIdx ℤ * qFactorialVal p n : ℕ) : ℤ)) := by
  let : Fact p.Prime := ⟨hp⟩
  let := hw
  let J : Ideal ℤ := Ideal.span {(n.factorial : ℤ)}
  have hmap : J.map (algebraMap ℤ (𝓞 H)) = Ideal.span {(n.factorial : 𝓞 H)} := by
    dsimp only [J]
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hm : multiplicity p n.factorial = qFactorialVal p n := by
    rw [qFactorialVal, ← Finset.Ico_succ_right_eq_Icc,
      multiplicity_factorial (Nat.lt_succ_of_le (Nat.log_le_self p n))]
    rfl
  have hn : (n.factorial : 𝓞 H) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← map_natCast (algebraMap (𝓞 H) H), w.valuation_of_algebraMap,
    w.intValuation_eq_exp_neg_multiplicity hn, ← hmap,
    Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul
      (Ideal.span {(p : ℤ)}) w.asIdeal w.ne_bot]
  simp only [J, Ideal.multiplicity_span_eq_multiplicity, Int.natCast_multiplicity, hm]

end FactorialValuation

/-- Paper: Complete III.4.2.3.6, p. 320. Existence and uniqueness in `V_0 = B_{(w)}` of the
structure scalar `λ_j = ((p^{j+1})! / ((p^j)!)^p) ϖ^{p w_Q(p^j) - w_Q(p^{j+1})}` (stated without
`ℕ`-subtraction since `p w_Q(p^j) - w_Q(p^{j+1}) = -1_{f_v ∣ j + 1}` may be `-1`). -/
theorem exists_tateLambda {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (j : ℕ) :
    let V₀ := Localization.AtPrime w.asIdeal
    let p := residueChar v
    let Q := v.asIdeal.absNorm
    ∃! l : V₀,
      l * ((p ^ j).factorial ^ p : V₀) * ϖ ^ qFactorialVal Q (p ^ (j + 1)) =
        ((p ^ (j + 1)).factorial : V₀) * ϖ ^ (p * qFactorialVal Q (p ^ j)) := by
  dsimp only
  let p := residueChar v
  let Q := v.asIdeal.absNorm
  let e := w.asIdeal.ramificationIdx ℤ
  let V₀ := Localization.AtPrime w.asIdeal
  let := hw
  have hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    constructor
    ext a
    rw [Ideal.mem_span_singleton, Ideal.under, Ideal.mem_comap, eq_intCast,
      ← Ideal.Quotient.eq_zero_iff_mem, map_intCast, CharP.intCast_eq_zero_iff]
    rfl
  let := hv
  have hw' := Ideal.LiesOver.trans w.asIdeal v.asIdeal (Ideal.span {(p : ℤ)})
  have hp : p.Prime := residueChar_prime v
  have he : 0 < e := w.asIdeal.ramificationIdx_pos ℤ
  have hQ : qFactorialVal Q (p ^ (j + 1)) ≤ p * qFactorialVal Q (p ^ j) + 1 := by
    rw [show Q = p ^ v.asIdeal.inertiaDeg ℤ from absNorm_eq_residueChar_pow_inertiaDeg v,
      qFactorialVal_primePow_succ hp.one_lt (v.asIdeal.inertiaDeg_pos ℤ)]
    split_ifs <;> omega
  have hp' : qFactorialVal p (p ^ (j + 1)) = p * qFactorialVal p (p ^ j) + 1 := by
    simpa only [pow_one, one_dvd, ite_true] using
      qFactorialVal_primePow_succ hp.one_lt (Nat.one_pos) j
  have hval := w.integers_valuation_of_isLocalizationAtPrime V₀ (K := H)
  have hϖval : w.valuation H (algebraMap V₀ H ϖ) = WithZero.exp (-1 : ℤ) :=
    tateUniformizer_valuation (w := w) hϖ
  let a : V₀ := ((p ^ j).factorial : V₀) ^ p * ϖ ^ qFactorialVal Q (p ^ (j + 1))
  let b : V₀ := ((p ^ (j + 1)).factorial : V₀) * ϖ ^ (p * qFactorialVal Q (p ^ j))
  have hab : a ∣ b := by
    rw [hval.dvd_iff_le]
    simp only [a, b, map_mul, map_pow, map_natCast, natFactorial_valuation_of_liesOver hp hw',
      hϖval, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one,
      ← WithZero.exp_add, ← neg_add, WithZero.exp_le_exp, neg_le_neg_iff]
    exact_mod_cast (show p * (e * qFactorialVal p (p ^ j)) + qFactorialVal Q (p ^ (j + 1)) ≤
        e * qFactorialVal p (p ^ (j + 1)) + p * qFactorialVal Q (p ^ j) by
      rw [hp', Nat.mul_add, Nat.mul_one, mul_left_comm e p]
      omega)
  have hfactorial : ((p ^ j).factorial : V₀) ≠ 0 := by
    intro hz
    have hm := congrArg (algebraMap V₀ H) hz
    rw [map_natCast, map_zero] at hm
    exact (Nat.factorial_ne_zero _) (Nat.cast_eq_zero.mp hm)
  have ha : a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hfactorial) (pow_ne_zero _ hϖ.ne_zero)
  obtain ⟨s, hs⟩ := hab
  have hsa : s * a = b := (mul_comm _ _).trans hs.symm
  refine ⟨s, ?_, ?_⟩
  · simpa only [a, b, ← mul_assoc] using hsa
  · intro μ hμ
    apply mul_right_cancel₀ ha
    rw [hsa]
    simpa only [a, b, mul_assoc] using hμ

/-- Paper: Complete III.4.2.3.6, p. 320. The structure scalar `λ_j ∈ V_0 = B_{(w)}`. -/
def tateLambda {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (j : ℕ) : Localization.AtPrime w.asIdeal :=
  (exists_tateLambda hw ϖ hϖ j).exists.choose

/-- Paper: Complete III.4.2.3.6, p. 320. Characterizing equation for `tateLambda`. -/
theorem tateLambda_spec {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (j : ℕ) :
    let V₀ := Localization.AtPrime w.asIdeal
    let p := residueChar v
    let Q := v.asIdeal.absNorm
    tateLambda hw ϖ hϖ j * ((p ^ j).factorial ^ p : V₀) * ϖ ^ qFactorialVal Q (p ^ (j + 1)) =
      ((p ^ (j + 1)).factorial : V₀) * ϖ ^ (p * qFactorialVal Q (p ^ j)) :=
  (exists_tateLambda hw ϖ hϖ j).exists.choose_spec

/-- Paper: Complete III.4.2.3.6, p. 321. When `e_v = f_v = 1`, every `λ_j` is a unit of `V_0`. -/
theorem tateLambda_isUnit_of_unramified (_g : Ground F H) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 1) (j : ℕ) :
    IsUnit (tateLambda hw ϖ hϖ j) := by
  let V₀ := Localization.AtPrime w.asIdeal
  let p := residueChar v
  let val := (w.valuation H).toMonoidHom.comp (algebraMap V₀ H).toMonoidHom
  let s := qFactorialVal p (p ^ j)
  let t := qFactorialVal p (p ^ (j + 1))
  have hQ : v.asIdeal.absNorm = p := by
    rw [absNorm_eq_residueChar_pow_inertiaDeg v, hf, pow_one]
  have hfact (n : ℕ) : val (n.factorial : V₀) = WithZero.exp (-(qFactorialVal p n : ℤ)) := by
    have h := natFactorial_valuation _g hw n
    rw [he, one_mul, map_natCast] at h
    change w.valuation H (algebraMap V₀ H (n.factorial : V₀)) = _
    rw [map_natCast]
    exact h
  have huniform : val ϖ = WithZero.exp (-1 : ℤ) := tateUniformizer_valuation (w := w) hϖ
  have hspec := tateLambda_spec hw ϖ hϖ j
  dsimp only at hspec
  rw [hQ] at hspec
  have h := congrArg val hspec
  have hpos : WithZero.exp (-(p * (s : ℤ) + t)) ≠ 0 := WithZero.exp_ne_zero
  have h' : val (tateLambda hw ϖ hϖ j) * WithZero.exp (-(p * (s : ℤ) + t)) =
      1 * WithZero.exp (-(p * (s : ℤ) + t)) := by
    simpa only [map_mul, map_pow, hfact, huniform, s, t, p, ← WithZero.exp_nsmul, nsmul_eq_mul,
      mul_neg, mul_one, mul_assoc, ← WithZero.exp_add, ← neg_add, Nat.cast_mul, one_mul,
      add_comm (qFactorialVal (residueChar v) (residueChar v ^ (j + 1)) : ℤ)] using h
  exact (w.integers_valuation_of_isLocalizationAtPrime V₀ (K := H)).isUnit_iff_valuation_eq_one.mpr
    (mul_right_cancel₀ hpos h')

/-- Paper: Complete III.4.2.3.1 & III.4.2.3.6, pp. 315, 320. At `w ∣ v`, `c_n` differs from
`ϖ^{w_Q(n)}` by a unique unit `u_{w,n} ∈ V_0ˣ`. -/
theorem exists_localFactorialUnit {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (n : ℕ) :
    let V₀ := Localization.AtPrime w.asIdeal
    ∃! u : V₀ˣ, (u : V₀) * algebraMap (𝓞 H) V₀ (scalarFactorial M n) =
      ϖ ^ qFactorialVal v.asIdeal.absNorm n := by
  dsimp only
  let V₀ := Localization.AtPrime w.asIdeal
  let a := algebraMap (𝓞 H) V₀ (scalarFactorial M n)
  let b := ϖ ^ qFactorialVal v.asIdeal.absNorm n
  let val := w.valuation H
  have ha : val (algebraMap V₀ H a) = WithZero.exp (-(qFactorialVal v.asIdeal.absNorm n : ℤ)) := by
    dsimp only [a, val]
    rw [← IsScalarTower.algebraMap_apply]
    exact (scalarFactorial_valuation M hw n).2
  have hb : val (algebraMap V₀ H b) = val (algebraMap V₀ H a) := by
    dsimp only [b]
    rw [map_pow, map_pow, ha, show val (algebraMap V₀ H ϖ) = WithZero.exp (-1 : ℤ) from
      tateUniformizer_valuation (w := w) hϖ]
    simp only [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
  have hval := w.integers_valuation_of_isLocalizationAtPrime V₀ (K := H)
  have hab : Associated a b := dvd_dvd_iff_associated.mp
    ⟨hval.dvd_iff_le.mpr hb.le, hval.dvd_iff_le.mpr hb.ge⟩
  obtain ⟨u, hu⟩ := hab
  have hane : a ≠ 0 := hval.valuation_pos_iff_ne_zero.mp (by rw [ha]; exact WithZero.exp_pos)
  have hmul : (u : V₀) * a = b := (mul_comm _ _).trans hu
  refine ⟨u, hmul, fun x hx ↦ Units.ext ?_⟩
  exact mul_right_cancel₀ hane (hx.trans hmul.symm)

/-- Paper: Complete III.4.2.3.6, p. 320. The rescaling unit `u_{w,n} = ϖ^{w_Q(n)} / c_n ∈ V_0ˣ`. -/
def localFactorialUnit {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (n : ℕ) : (Localization.AtPrime w.asIdeal)ˣ :=
  (exists_localFactorialUnit M hw ϖ hϖ n).exists.choose

/-- Paper: Complete III.4.2.3.6, p. 320. Characterizing equation for `localFactorialUnit`. -/
theorem localFactorialUnit_spec {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (n : ℕ) :
    (localFactorialUnit M hw ϖ hϖ n : Localization.AtPrime w.asIdeal) *
        algebraMap (𝓞 H) (Localization.AtPrime w.asIdeal) (scalarFactorial M n) =
      ϖ ^ qFactorialVal v.asIdeal.absNorm n :=
  (exists_localFactorialUnit M hw ϖ hϖ n).exists.choose_spec

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.11), p. 320. Ideal of relations
`(X_j^p - λ_j X_{j+1} : j ≥ 0)` in `V_0[X_0, X_1, …]`. -/
@[expose] def distAlgOneVarIdeal {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) : Ideal (MvPolynomial ℕ (Localization.AtPrime w.asIdeal)) :=
  Ideal.span (Set.range fun j : ℕ ↦
    MvPolynomial.X j ^ residueChar v -
      MvPolynomial.C (tateLambda hw ϖ hϖ j) * MvPolynomial.X (j + 1))

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.11), p. 320. One-variable distribution algebra
`U = V_0[X_0, X_1, …]/(X_j^p - λ_j X_{j+1} : j ≥ 0)`. Structured type with `inferInstanceAs`. -/
def distAlgOneVar {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) : Type :=
  MvPolynomial ℕ (Localization.AtPrime w.asIdeal) ⧸ distAlgOneVarIdeal hw ϖ hϖ

instance instCommRingDistAlgOneVar {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) : CommRing (distAlgOneVar hw ϖ hϖ) :=
  inferInstanceAs (CommRing
    (MvPolynomial ℕ (Localization.AtPrime w.asIdeal) ⧸ distAlgOneVarIdeal hw ϖ hϖ))

instance instAlgebraV0DistAlgOneVar {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) : Algebra (Localization.AtPrime w.asIdeal) (distAlgOneVar hw ϖ hϖ) :=
  inferInstanceAs (Algebra (Localization.AtPrime w.asIdeal)
    (MvPolynomial ℕ (Localization.AtPrime w.asIdeal) ⧸ distAlgOneVarIdeal hw ϖ hϖ))

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.11), p. 320. Generator `X_j` in `U`. -/
def distAlgOneVarGen {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (j : ℕ) : distAlgOneVar hw ϖ hϖ :=
  Ideal.Quotient.mk (distAlgOneVarIdeal hw ϖ hϖ) (MvPolynomial.X j)

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.11), p. 320. Defining relation `X_j^p = λ_j X_{j+1}`
in `U`. -/
theorem distAlgOneVarGen_pow_p {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (j : ℕ) :
    distAlgOneVarGen hw ϖ hϖ j ^ residueChar v =
      tateLambda hw ϖ hϖ j • distAlgOneVarGen hw ϖ hϖ (j + 1) := by
  let I := distAlgOneVarIdeal hw ϖ hϖ
  have h : MvPolynomial.X j ^ residueChar v -
      MvPolynomial.C (tateLambda hw ϖ hϖ j) * MvPolynomial.X (j + 1) ∈ I :=
    Ideal.subset_span ⟨j, rfl⟩
  have hzero := (Ideal.Quotient.eq_zero_iff_mem).mpr h
  rw [map_sub, map_mul, map_pow, sub_eq_zero] at hzero
  rw [Algebra.smul_def]
  exact hzero

section RestrictedMonomials

private theorem sum_baseDigits {p : ℕ} (hp : 0 < p) (k n : ℕ) (hn : n < p ^ k) :
    (∑ i ∈ Finset.range k, (n / p ^ i % p) * p ^ i) = n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    simp only [Finset.range_zero, Finset.sum_empty, hn]
  | succ k ih =>
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
    have hshift : (∑ i ∈ Finset.range k, (n / p ^ (i + 1) % p) * p ^ (i + 1)) =
        p * ∑ i ∈ Finset.range k, ((n / p) / p ^ i % p) * p ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      ac_rfl
    rw [hshift, ih (n / p) ((Nat.div_lt_iff_lt_mul hp).mpr (by simpa only [pow_succ] using hn))]
    exact Nat.div_add_mod n p

private theorem div_pow_mod_sum_digits {p : ℕ} (hp : 0 < p) (k : ℕ) (d : ℕ → ℕ)
    (hd : ∀ j, d j < p) (i : ℕ) (hi : i < k) :
    (∑ j ∈ Finset.range k, d j * p ^ j) / p ^ i % p = d i := by
  induction k generalizing d i with
  | zero => omega
  | succ k ih =>
    have hsum : ∑ j ∈ Finset.range (k + 1), d j * p ^ j =
        d 0 + p * ∑ j ∈ Finset.range k, d (j + 1) * p ^ j := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum, add_comm]
      exact congrArg (d 0 + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ac_rfl)
    rw [hsum]
    cases i with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0)]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt (hd 0), zero_add]
      exact ih (fun j ↦ d (j + 1)) (fun j ↦ hd (j + 1)) i (by omega)

private theorem restrictedMonomial_mem {A U : Type*} [CommRing A] [CommRing U] [Algebra A U]
    {p : ℕ} (hp : 1 < p) (X : ℕ → U) (a : ℕ →₀ ℕ) (hd : ∀ j, a j < p) :
    (a.prod fun j r ↦ X j ^ r) ∈ Submodule.span A
      (Set.range fun n : ℕ ↦ ∏ j ∈ Finset.range (n + 1), X j ^ (n / p ^ j % p)) := by
  let n := a.sum fun j r ↦ r * p ^ j
  have hsub : a.support ⊆ Finset.range (n + 1) := by
    intro j hj
    have hterm : a j * p ^ j ≤ n := Finset.single_le_sum
      (f := fun j ↦ a j * p ^ j) (fun _ _ ↦ Nat.zero_le _) hj
    have hpos : 1 ≤ a j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    have hw : j < p ^ j := Nat.lt_pow_self hp
    have hk := (Nat.mul_le_mul_right (p ^ j) hpos).trans hterm
    rw [one_mul] at hk
    exact Finset.mem_range.mpr (by omega)
  have hn : n = ∑ j ∈ Finset.range (n + 1), a j * p ^ j :=
    Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ zero_mul _)
  apply Submodule.subset_span
  refine ⟨n, ?_⟩
  rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ ↦ pow_zero _)]
  refine Finset.prod_congr rfl fun j hj ↦ congrArg (X j ^ ·) ?_
  have h := div_pow_mod_sum_digits (by omega : 0 < p) (n + 1) a hd j
    (Finset.mem_range.mp hj)
  rwa [← hn] at h

private theorem span_restrictedMonomials {A U : Type*} [CommRing A] [CommRing U] [Algebra A U]
    {p : ℕ} (hp : 1 < p) (X : ℕ → U) (c : ℕ → A)
    (hX : ∀ i, X i ^ p = c i • X (i + 1))
    (d : ℕ →₀ ℕ) :
    (d.prod fun j r ↦ X j ^ r) ∈ Submodule.span A
      (Set.range fun n : ℕ ↦ ∏ j ∈ Finset.range (n + 1), X j ^ (n / p ^ j % p)) := by
  let S := Submodule.span A
    (Set.range fun n : ℕ ↦ ∏ j ∈ Finset.range (n + 1), X j ^ (n / p ^ j % p))
  let size : (ℕ →₀ ℕ) →+ ℕ := Finsupp.weight (fun _ : ℕ ↦ (1 : ℕ))
  suffices ∀ m (a : ℕ →₀ ℕ), size a = m → (a.prod fun j r ↦ X j ^ r) ∈ S from
    this (size d) d rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a ha
    by_cases hd : ∀ j, a j < p
    · exact restrictedMonomial_mem hp X a hd
    · push Not at hd
      obtain ⟨j, hj⟩ := hd
      let rest := a - Finsupp.single j p
      let carried := rest + Finsupp.single (j + 1) 1
      have hrest : rest + Finsupp.single j p = a :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj)
      have hm : size rest + p = m := by
        dsimp only [size] at ha ⊢
        rw [← hrest, map_add, Finsupp.weight_single] at ha
        simpa only [smul_eq_mul, mul_one] using ha
      have hc : size carried < m := by
        dsimp only [carried, size]
        rw [map_add, Finsupp.weight_single]
        change size rest + 1 < m
        omega
      have hprod : (a.prod fun j r ↦ X j ^ r) =
          c j • (carried.prod fun j r ↦ X j ^ r) := by
        have hstep (i m : ℕ) :
            ((rest + Finsupp.single i m).prod fun j r ↦ X j ^ r) =
              (rest.prod fun j r ↦ X j ^ r) * X i ^ m := by
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add ..),
            Finsupp.prod_single_index (h := fun j (r : ℕ) ↦ X j ^ r) (pow_zero _)]
        dsimp only [carried]
        rw [← hrest, hstep, hstep, hX, pow_one, mul_smul_comm]
      exact hprod.symm ▸ S.smul_mem (c j) (ih _ hc _ rfl)

private theorem exists_tatePolynomialModel {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) :
    let V₀ := Localization.AtPrime w.asIdeal
    let K := FractionRing V₀
    let p := residueChar v
    let s (j : ℕ) : K := algebraMap V₀ K ϖ ^ qFactorialVal v.asIdeal.absNorm (p ^ j) /
      ((p ^ j).factorial : K)
    ∃ φ : distAlgOneVar hw ϖ hϖ →ₐ[V₀] Polynomial K,
      ∀ j, φ (distAlgOneVarGen hw ϖ hϖ j) = Polynomial.monomial (p ^ j) (s j) := by
  dsimp only
  let V₀ := Localization.AtPrime w.asIdeal
  let K := FractionRing V₀
  let p := residueChar v
  let Q := v.asIdeal.absNorm
  let f := algebraMap V₀ K
  let : CharZero V₀ := charZero_of_injective_algebraMap
    (IsLocalization.injective V₀ w.asIdeal.primeCompl_le_nonZeroDivisors)
  let : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective V₀ K)
  let s (j : ℕ) : K := f ϖ ^ qFactorialVal Q (p ^ j) / ((p ^ j).factorial : K)
  have hf (j : ℕ) : ((p ^ j).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hr (j : ℕ) : s j ^ p = f (tateLambda hw ϖ hϖ j) * s (j + 1) := by
    dsimp only [s]
    rw [div_pow, ← mul_div_assoc, div_eq_div_iff (pow_ne_zero _ (hf j)) (hf (j + 1)),
      ← pow_mul, mul_comm (qFactorialVal Q (p ^ j)) p]
    have h := congrArg f (tateLambda_spec hw ϖ hϖ j)
    simp only [map_mul, map_pow, map_natCast] at h
    exact (mul_comm _ _).trans (h.symm.trans (by ac_rfl))
  let X (j : ℕ) : Polynomial K := Polynomial.monomial (p ^ j) (s j)
  have hX (j : ℕ) : X j = Polynomial.monomial (p ^ j) (s j) := rfl
  let eval : MvPolynomial ℕ V₀ →ₐ[V₀] Polynomial K := MvPolynomial.aeval X
  let I := distAlgOneVarIdeal hw ϖ hϖ
  have hzero : I ≤ RingHom.ker eval.toRingHom := by
    dsimp only [I, distAlgOneVarIdeal]
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change MvPolynomial.aeval X _ = 0
    simp only [map_sub, map_mul, map_pow,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero, ← Algebra.smul_def]
    change X j ^ p = tateLambda hw ϖ hϖ j • X (j + 1)
    rw [hX, hX, Polynomial.monomial_pow, Polynomial.smul_monomial, ← pow_succ, hr,
      Algebra.smul_def]
  let φ : distAlgOneVar hw ϖ hϖ →ₐ[V₀] Polynomial K :=
    Ideal.Quotient.liftₐ I eval (fun _ h ↦ hzero h)
  have hgen (j : ℕ) : φ (distAlgOneVarGen hw ϖ hϖ j) = X j := MvPolynomial.aeval_X X j
  exact ⟨φ, hgen⟩

private theorem tatePolynomialModel_prod {A U K : Type*} [CommRing A] [CommRing U] [Field K]
    [Algebra A U] [Algebra A K] {p : ℕ} (hp : 1 < p) (Y : ℕ → U) (s : ℕ → K)
    (φ : U →ₐ[A] Polynomial K)
    (hgen : ∀ j, φ (Y j) = Polynomial.monomial (p ^ j) (s j)) (n : ℕ) :
    φ (∏ j ∈ Finset.range (n + 1), Y j ^ (n / p ^ j % p)) =
      Polynomial.monomial n (∏ j ∈ Finset.range (n + 1), s j ^ (n / p ^ j % p)) := by
  let X (j : ℕ) : Polynomial K := Polynomial.monomial (p ^ j) (s j)
  have hX (j : ℕ) : X j = Polynomial.monomial (p ^ j) (s j) := rfl
  have hprod (n k : ℕ) :
      ∏ j ∈ Finset.range k, X j ^ (n / p ^ j % p) =
      Polynomial.monomial (∑ j ∈ Finset.range k, (n / p ^ j % p) * p ^ j)
        (∏ j ∈ Finset.range k, s j ^ (n / p ^ j % p)) := by
    induction k with
    | zero => simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_empty,
        Polynomial.monomial_zero_left, Polynomial.C_1]
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ, ih,
        hX, Polynomial.monomial_pow, Polynomial.monomial_mul_monomial,
        mul_comm (p ^ k) (n / p ^ k % p)]
  have hg (j : ℕ) : φ (Y j) = X j := hgen j
  simp only [map_prod, map_pow, hg]
  rw [hprod, sum_baseDigits (by omega : 0 < p) (n + 1) n
    ((Nat.lt_succ_self n).trans (Nat.lt_pow_self hp))]

private theorem tateMonomials_linearIndependent {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) :
    let p := residueChar v
    LinearIndependent (Localization.AtPrime w.asIdeal) (fun n : ℕ ↦
      ∏ i ∈ Finset.range (n + 1), distAlgOneVarGen hw ϖ hϖ i ^ (n / p ^ i % p)) := by
  dsimp only
  let V₀ := Localization.AtPrime w.asIdeal
  let K := FractionRing V₀
  let p := residueChar v
  let Q := v.asIdeal.absNorm
  let f := algebraMap V₀ K
  let : CharZero V₀ := charZero_of_injective_algebraMap
    (IsLocalization.injective V₀ w.asIdeal.primeCompl_le_nonZeroDivisors)
  let : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective V₀ K)
  let s (j : ℕ) : K := f ϖ ^ qFactorialVal Q (p ^ j) / ((p ^ j).factorial : K)
  have hp := (residueChar_prime v).one_lt
  have hf (j : ℕ) : ((p ^ j).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hs (j : ℕ) : s j ≠ 0 := div_ne_zero
    (pow_ne_zero _ ((map_ne_zero_iff f (IsFractionRing.injective V₀ K)).mpr hϖ.ne_zero)) (hf j)
  obtain ⟨φ, hgen⟩ := exists_tatePolynomialModel hw ϖ hϖ
  have hmon := tatePolynomialModel_prod hp (distAlgOneVarGen hw ϖ hϖ) s φ hgen
  rw [linearIndependent_iff']
  intro T a ha i hi
  have h := congrArg (fun u ↦ (φ u).coeff i) ha
  simp only [map_sum, map_smul, hmon, map_zero, Polynomial.finsetSum_coeff,
    AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_zero] at h
  rw [Finset.sum_eq_single_of_mem i hi] at h
  · rw [Polynomial.coeff_monomial_same, Algebra.smul_def, mul_eq_zero] at h
    exact (map_eq_zero_iff _ (IsFractionRing.injective V₀ K)).mp
      (h.resolve_right (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hs j)))
  · intro j _ hji
    rw [Polynomial.coeff_monomial_of_ne _ hji.symm, smul_zero]

end RestrictedMonomials

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.11), p. 320. The base-`p` restricted monomials
(exponents `< p`) form a free `V_0`-basis of `U`, one of each weight `n : ℕ`. -/
theorem distAlgOneVar_free_basis {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) :
    let p := residueChar v
    let mon : ℕ → distAlgOneVar hw ϖ hϖ := fun n ↦
      ∏ j ∈ Finset.range (n + 1), distAlgOneVarGen hw ϖ hϖ j ^ ((n / p ^ j) % p)
    LinearIndependent (Localization.AtPrime w.asIdeal) mon ∧
      Submodule.span (Localization.AtPrime w.asIdeal) (Set.range mon) = ⊤ := by
  dsimp only
  refine ⟨tateMonomials_linearIndependent hw ϖ hϖ, top_unique fun u hu ↦ ?_⟩
  clear hu
  let V₀ := Localization.AtPrime w.asIdeal
  let quotient : MvPolynomial ℕ V₀ →ₐ[V₀] distAlgOneVar hw ϖ hϖ :=
    Ideal.Quotient.mkₐ V₀ (distAlgOneVarIdeal hw ϖ hϖ)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective V₀ (distAlgOneVarIdeal hw ϖ hϖ) u
  let S := Submodule.span V₀
    (Set.range fun n : ℕ ↦ ∏ j ∈ Finset.range (n + 1),
      distAlgOneVarGen hw ϖ hϖ j ^ (n / residueChar v ^ j % residueChar v))
  have hmon (d : ℕ →₀ ℕ) (r : V₀) : quotient (MvPolynomial.monomial d r) ∈ S := by
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      ← Algebra.smul_def, Finsupp.prod, map_prod]
    simp only [map_pow]
    exact S.smul_mem r (span_restrictedMonomials (residueChar_prime v).one_lt
      (distAlgOneVarGen hw ϖ hϖ) (tateLambda hw ϖ hϖ) (distAlgOneVarGen_pow_p hw ϖ hϖ) d)
  induction a using MvPolynomial.monomial_add_induction_on with
  | C r => exact hmon 0 r
  | monomial_add d r a _ _ ha =>
    rw [map_add]
    exact S.add_mem (hmon d r) ha

/-- Paper: Complete III.4.2.3.6, p. 320. The homogeneous component of weight `n`
of the localized divided polynomial algebra, spanned by `Z^n/ϖ^{w_Q(n)}`. -/
def localDividedPolynomialPiece {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (ϖ : Localization.AtPrime w.asIdeal) (n : ℕ) :
    Submodule (Localization.AtPrime w.asIdeal) (Polynomial (FractionRing (Localization.AtPrime w.asIdeal))) :=
  Submodule.span _ (Set.singleton (Polynomial.monomial n
    ((algebraMap (Localization.AtPrime w.asIdeal) (FractionRing (Localization.AtPrime w.asIdeal))
      (ϖ ^ qFactorialVal v.asIdeal.absNorm n))⁻¹)))

/-- Paper: Complete III.4.2.3.6, p. 320. The normalized divided monomial of weight `n`. -/
def localDividedPolynomialGen {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (ϖ : Localization.AtPrime w.asIdeal) (n : ℕ) : localDividedPolynomialPiece (v := v) ϖ n :=
  ⟨_, Submodule.subset_span (Set.mem_singleton _)⟩

/-- Paper: Complete III.4.2.3.6, p. 320. The coefficient of the convolution
product in the graded dual, computed in the fraction field. -/
def localDividedConvolutionCoeff {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (ϖ : Localization.AtPrime w.asIdeal) (m n : ℕ) :
    FractionRing (Localization.AtPrime w.asIdeal) :=
  let V₀ := Localization.AtPrime w.asIdeal
  let Q := v.asIdeal.absNorm
  ((m + n).choose m : FractionRing V₀) *
    algebraMap V₀ (FractionRing V₀) ϖ ^
      ((qFactorialVal Q m : ℤ) + qFactorialVal Q n - qFactorialVal Q (m + n))

section GradedDual

/- The polynomial model sends the restricted monomial of weight n to a unit times
ϖ^w_Q(n) T^n / n!. Compute that unit using the base-p digits, then use the dual
of each rank-one homogeneous component to read off the normalized coordinates. -/

-- Dropping the lowest m digits commutes with the positional expansion.
private theorem sum_baseDigits_div {p : ℕ} (hp : 1 < p) (k n m : ℕ) (hn : n < p ^ k) :
    (∑ j ∈ Finset.range k, n / p ^ j % p * (p ^ j / p ^ m)) = n / p ^ m := by
  have hp₀ : 0 < p := by omega
  induction k generalizing n m with
  | zero =>
    have hn' : n = 0 := Nat.lt_one_iff.mp (by simpa only [pow_zero] using hn)
    rw [Finset.range_zero, Finset.sum_empty, hn', Nat.zero_div]
  | succ k ih =>
    cases m with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      exact sum_baseDigits hp₀ _ _ hn
    | succ m =>
      have hlt : 1 < p ^ (m + 1) := one_lt_pow₀ hp (Nat.succ_ne_zero m)
      rw [Finset.sum_range_succ', pow_zero, Nat.div_eq_of_lt hlt, mul_zero, add_zero]
      have hn' : n / p < p ^ k := (Nat.div_lt_iff_lt_mul hp₀).mpr
        (by simpa only [pow_succ] using hn)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← ih (n / p) m hn']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', Nat.mul_div_mul_left _ _ hp₀, Nat.div_div_eq_div_mul]

private theorem tate_digitValuation {p f : ℕ} (hp : 1 < p) (hf : 0 < f) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), n / p ^ j % p * qFactorialVal (p ^ f) (p ^ j)) =
      qFactorialVal (p ^ f) n := by
  have h (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      qFactorialVal (p ^ f) (p ^ j) = ∑ i ∈ Finset.Icc 1 n, p ^ j / p ^ (f * i) := by
    rw [qFactorialVal_primePow hp hf]
    have hle : j / f ≤ n := (Nat.div_le_self _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hle)
      (f := fun i ↦ p ^ j / p ^ (f * i))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Nat.pow_div _ (by omega : 0 < p)]
      rw [mul_comm f]
      exact (Nat.le_div_iff_mul_le hf).mp (Finset.mem_Icc.mp hi).2
    · intro i hi hnot
      have hlt : j / f < i := lt_of_not_ge fun hge ↦
        hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hge⟩)
      exact Nat.div_eq_of_lt ((Nat.pow_lt_pow_iff_right hp).mpr
        (by rw [mul_comm f]; exact (Nat.div_lt_iff_lt_mul hf).mp hlt))
  calc
    _ = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 n,
        n / p ^ j % p * (p ^ j / p ^ (f * i)) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [h j hj, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm, qFactorialVal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul]
      exact sum_baseDigits_div hp _ _ _ ((Nat.lt_succ_self n).trans (Nat.lt_pow_self hp))

private theorem tate_factorialUnit {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (n : ℕ) :
    let A := Localization.AtPrime w.asIdeal
    let p := residueChar v
    ∃ u : Aˣ, (∏ j ∈ Finset.range (n + 1), ((p ^ j).factorial : A) ^ (n / p ^ j % p)) *
      (u : A) = (n.factorial : A) := by
  let A := Localization.AtPrime w.asIdeal
  let p := residueChar v
  let e := w.asIdeal.ramificationIdx ℤ
  let := hw
  have hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    constructor
    ext a
    rw [Ideal.mem_span_singleton, Ideal.under, Ideal.mem_comap, eq_intCast,
      ← Ideal.Quotient.eq_zero_iff_mem, map_intCast, CharP.intCast_eq_zero_iff]
    rfl
  let := hv
  have hw' := Ideal.LiesOver.trans w.asIdeal v.asIdeal (Ideal.span {(p : ℤ)})
  have hp : p.Prime := residueChar_prime v
  let d (j : ℕ) := n / p ^ j % p
  have hprod (s : Finset ℕ) :
      w.valuation H (algebraMap A H (∏ j ∈ s, ((p ^ j).factorial : A) ^ d j)) =
        WithZero.exp (-((e * ∑ j ∈ s, d j * qFactorialVal p (p ^ j) : ℕ) : ℤ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, map_mul, map_mul, ih, map_pow, map_natCast, map_pow,
        natFactorial_valuation_of_liesOver hp hw', ← WithZero.exp_nsmul, ← WithZero.exp_add,
        Finset.sum_insert hi, Nat.mul_add, mul_left_comm e (d i), Nat.cast_add, neg_add,
        Nat.cast_mul (d i), nsmul_eq_mul, mul_neg]
  have hval := w.integers_valuation_of_isLocalizationAtPrime A (K := H)
  have hd : (∑ j ∈ Finset.range (n + 1), d j * qFactorialVal p (p ^ j)) =
      qFactorialVal p n := by
    simpa only [pow_one] using tate_digitValuation hp.one_lt Nat.one_pos n
  apply dvd_dvd_iff_associated.mp
  rw [hval.dvd_iff_le, hval.dvd_iff_le, hprod, hd, map_natCast, natFactorial_valuation_of_liesOver hp hw']
  exact ⟨le_rfl, le_rfl⟩

private def tateScale {K : Type*} [Field K] (x : K) (Q n : ℕ) : K :=
  x ^ qFactorialVal Q n / (n.factorial : K)

private theorem tateScale_digits {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (n : ℕ) :
    let A := Localization.AtPrime w.asIdeal
    let K := FractionRing A
    let p := residueChar v
    let s := tateScale (algebraMap A K ϖ) v.asIdeal.absNorm
    ∃ u : Aˣ, (∏ j ∈ Finset.range (n + 1), s (p ^ j) ^ (n / p ^ j % p)) =
      algebraMap A K (u : A) * s n := by
  let A := Localization.AtPrime w.asIdeal
  let K := FractionRing A
  let p := residueChar v
  let Q := v.asIdeal.absNorm
  let : CharZero A := charZero_of_injective_algebraMap
    (IsLocalization.injective A w.asIdeal.primeCompl_le_nonZeroDivisors)
  let : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  obtain ⟨u, hu⟩ := tate_factorialUnit hw n
  have h := congrArg (algebraMap A K) hu
  simp only [map_mul, map_prod, map_pow, map_natCast] at h
  have hd : (∑ j ∈ Finset.range (n + 1), n / p ^ j % p * qFactorialVal Q (p ^ j)) =
      qFactorialVal Q n := by
    rw [show Q = p ^ v.asIdeal.inertiaDeg ℤ from absNorm_eq_residueChar_pow_inertiaDeg v]
    exact tate_digitValuation (residueChar_prime v).one_lt (v.asIdeal.inertiaDeg_pos ℤ) n
  refine ⟨u, ?_⟩
  dsimp only [tateScale]
  simp only [div_pow, ← pow_mul, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ j ∈ Finset.range (n + 1), qFactorialVal Q (p ^ j) * (n / p ^ j % p)) =
      qFactorialVal Q n := by simpa only [mul_comm] using hd
  rw [hsum, ← mul_div_assoc, div_eq_div_iff _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), ← h]
  · ac_rfl
  · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr
      (Nat.factorial_ne_zero _))

private theorem tateScale_mul {K : Type*} [Field K] [CharZero K] {x : K} (hx : x ≠ 0)
    (Q m n : ℕ) :
    tateScale x Q m * tateScale x Q n =
      ((m + n).choose m : K) *
        x ^ ((qFactorialVal Q m : ℤ) + qFactorialVal Q n - qFactorialVal Q (m + n)) *
        tateScale x Q (m + n) := by
  have h (i : ℕ) : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  rw [Nat.cast_choose K (Nat.le_add_right _ _), Nat.add_sub_cancel_left, zpow_sub₀ hx,
    zpow_add₀ hx, zpow_natCast, zpow_natCast, zpow_natCast]
  dsimp only [tateScale]
  field_simp

private theorem tateDual_eval {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) (n : ℕ) :
    let A := Localization.AtPrime w.asIdeal
    ∃ L : Module.Dual A (localDividedPolynomialPiece (v := v) ϖ n) ≃ₗ[A] A,
      ∀ f, L f = f (localDividedPolynomialGen (v := v) ϖ n) := by
  let A := Localization.AtPrime w.asIdeal
  let K := FractionRing A
  let x := Polynomial.monomial n ((algebraMap A K (ϖ ^ qFactorialVal v.asIdeal.absNorm n))⁻¹)
  have hx : x ≠ 0 := by
    dsimp only [x]
    rw [ne_eq, Polynomial.monomial_eq_zero_iff]
    exact inv_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
      (pow_ne_zero _ hϖ.ne_zero))
  let e : A ≃ₗ[A] localDividedPolynomialPiece (v := v) ϖ n :=
    LinearEquiv.toSpanNonzeroSingleton A (Polynomial K) x hx
  have he : e 1 = localDividedPolynomialGen (v := v) ϖ n :=
    LinearEquiv.toSpanNonzeroSingleton_one A _ x hx
  refine ⟨e.dualMap.trans (LinearMap.ringLmapEquivSelf A A A), fun f ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearMap.ringLmapEquivSelf_apply, LinearEquiv.dualMap_apply, he]

private theorem tateDual_coeff {A U K : Type*} [CommRing A] [CommRing U] [Field K]
    [Algebra A U] [Algebra A K] (D : ℕ → Type*) [∀ n, AddCommGroup (D n)] [∀ n, Module A (D n)]
    (L : ∀ n, D n ≃ₗ[A] A) (b : Module.Basis ℕ A U) (φ : U →ₐ[A] Polynomial K)
    (s : ℕ → K) (u : ℕ → Aˣ)
    (h : ∀ i, φ (b i) = Polynomial.monomial i (algebraMap A K (u i : A) * s i)) :
    ∃ e : U ≃ₗ[A] ⨁ n, D n, ∀ a n, (φ a).coeff n = algebraMap A K (L n (e a n)) * s n := by
  let c (n : ℕ) : A ≃ₗ[A] D n := (LinearEquiv.smulOfUnit (u n)).trans (L n).symm
  let e := b.repr.trans ((finsuppLEquivDirectSum A A ℕ).trans (DirectSum.congrLinearEquiv c))
  have he (a : U) (n : ℕ) : L n (e a n) = (u n : A) * b.repr a n := by
    have he' : e a n = (L n).symm ((u n : A) * b.repr a n) := rfl
    rw [he', LinearEquiv.apply_symm_apply]
  refine ⟨e, fun a n ↦ ?_⟩
  rw [he]
  have ha : a ∈ Submodule.span A (Set.range b) := by
    rw [b.span_eq]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [h, b.repr_self, Polynomial.coeff_monomial, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with hi
    · subst i
      rw [mul_one]
    · rw [mul_zero, map_zero, zero_mul]
  | zero => simp only [map_zero, Polynomial.coeff_zero, Finsupp.zero_apply, mul_zero, zero_mul]
  | add a a' _ _ ha ha' =>
    rw [map_add, Polynomial.coeff_add, ha, ha', map_add, Finsupp.add_apply, mul_add,
      map_add, add_mul]
  | smul r a _ ha =>
    rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, ha, Algebra.smul_def, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_left_comm (u n : A), map_mul (algebraMap A K) r,
      mul_assoc]

private theorem tateDual_mul {A U K : Type*} [CommRing A] [CommRing U] [Field K]
    [Algebra A U] [Algebra A K] (φ : U →ₐ[A] Polynomial K)
    (s : ℕ → K) (hs : ∀ n, s n ≠ 0) (C : ℕ → ℕ → K)
    (hm : ∀ i j, s i * s j = C i j * s (i + j))
    (f : U → ℕ → A) (hf : ∀ a n, (φ a).coeff n = algebraMap A K (f a n) * s n) (a b : U) (n : ℕ) :
    algebraMap A K (f (a * b) n) = ∑ ij ∈ Finset.antidiagonal n,
      C ij.1 ij.2 * algebraMap A K (f a ij.1 * f b ij.2) := by
  apply mul_right_cancel₀ (hs n)
  rw [← hf, map_mul, Polynomial.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [hf, hf, map_mul, mul_mul_mul_comm, hm, Finset.mem_antidiagonal.mp hij]
  ac_rfl

private theorem tateDual_unique {A U K : Type*} [CommRing A] [CommRing U] [Field K]
    [Algebra A U] [Algebra A K] (hinj : Function.Injective (algebraMap A K))
    (D : ℕ → Type*) [∀ n, AddCommGroup (D n)] [∀ n, Module A (D n)]
    (L : ∀ n, D n ≃ₗ[A] A) (q : MvPolynomial ℕ A →ₐ[A] U) (hq : Function.Surjective q)
    (e g : U ≃ₗ[A] ⨁ n, D n)
    (h₁ : ∀ n, L n (e 1 n) = L n (g 1 n))
    (hX : ∀ j n, L n (e (q (MvPolynomial.X j)) n) = L n (g (q (MvPolynomial.X j)) n))
    (C : ℕ → ℕ → K)
    (he : ∀ a b n, algebraMap A K (L n (e (a * b) n)) = ∑ ij ∈ Finset.antidiagonal n,
      C ij.1 ij.2 * algebraMap A K (L ij.1 (e a ij.1) * L ij.2 (e b ij.2)))
    (hg : ∀ a b n, algebraMap A K (L n (g (a * b) n)) = ∑ ij ∈ Finset.antidiagonal n,
      C ij.1 ij.2 * algebraMap A K (L ij.1 (g a ij.1) * L ij.2 (g b ij.2))) : e = g := by
  have h1 : e 1 = g 1 := DirectSum.ext fun n ↦ (L n).injective (h₁ n)
  apply LinearEquiv.ext
  intro a
  obtain ⟨r, rfl⟩ := hq a
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      map_smul, map_smul, h1]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul]
    refine DirectSum.ext fun n ↦ (L n).injective (hinj ?_)
    rw [he, hg, ha]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [hX]

private theorem tateDual_of_model {A U K : Type*} [CommRing A] [CommRing U] [Field K]
    [Algebra A U] [Algebra A K] (hinj : Function.Injective (algebraMap A K))
    (D : ℕ → Type*) [∀ n, AddCommGroup (D n)] [∀ n, Module A (D n)]
    (L : ∀ n, D n ≃ₗ[A] A) (q : MvPolynomial ℕ A →ₐ[A] U) (hq : Function.Surjective q)
    (p : ℕ) (φ : U →ₐ[A] Polynomial K) (s : ℕ → K) (hs : ∀ n, s n ≠ 0) (hs₀ : s 0 = 1)
    (hgen : ∀ j, φ (q (MvPolynomial.X j)) = Polynomial.monomial (p ^ j) (s (p ^ j)))
    (C : ℕ → ℕ → K) (hm : ∀ i j, s i * s j = C i j * s (i + j))
    (ec : ∃ e : U ≃ₗ[A] ⨁ n, D n, ∀ a n, (φ a).coeff n = algebraMap A K (L n (e a n)) * s n) :
    ∃! e : U ≃ₗ[A] ⨁ n, D n,
      (∀ n, L n (e 1 n) = if n = 0 then 1 else 0) ∧
      (∀ j n, L n (e (q (MvPolynomial.X j)) n) = if n = p ^ j then 1 else 0) ∧
      ∀ a b n, algebraMap A K (L n (e (a * b) n)) = ∑ ij ∈ Finset.antidiagonal n,
        C ij.1 ij.2 * algebraMap A K (L ij.1 (e a ij.1) * L ij.2 (e b ij.2)) := by
  obtain ⟨e, he⟩ := ec
  have h₁ (n : ℕ) : L n (e 1 n) = if n = 0 then 1 else 0 := by
    apply hinj
    apply mul_right_cancel₀ (hs n)
    rw [← he, map_one, Polynomial.coeff_one]
    split_ifs with hn
    · subst n
      rw [map_one, hs₀, one_mul]
    · rw [map_zero, zero_mul]
  have hX (j n : ℕ) : L n (e (q (MvPolynomial.X j)) n) = if n = p ^ j then 1 else 0 := by
    apply hinj
    apply mul_right_cancel₀ (hs n)
    rw [← he, hgen]
    split_ifs with hn
    · subst n
      rw [Polynomial.coeff_monomial_same, map_one, one_mul]
    · rw [Polynomial.coeff_monomial_of_ne _ hn, map_zero, zero_mul]
  have hmul := tateDual_mul φ s hs C hm (fun a n ↦ L n (e a n)) he
  refine ⟨e, ⟨h₁, hX, hmul⟩, ?_⟩
  rintro g ⟨g₁, gX, gmul⟩
  exact tateDual_unique hinj D L q hq g e (fun n ↦ (g₁ n).trans (h₁ n).symm)
    (fun j n ↦ (gX j n).trans (hX j n).symm) C gmul hmul

end GradedDual

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.11), p. 320. The graded dual realization,
characterized by convolution and by the evaluation of the generators. -/
theorem exists_distAlgOneVar_gradedDual {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) :
    let V₀ := Localization.AtPrime w.asIdeal
    let z := localDividedPolynomialGen (v := v) ϖ
    ∃! e : distAlgOneVar hw ϖ hϖ ≃ₗ[V₀] (⨁ n : ℕ, Module.Dual V₀ (localDividedPolynomialPiece (v := v) ϖ n)),
      (∀ n, e 1 n (z n) = if n = 0 then 1 else 0) ∧
      (∀ j n, e (distAlgOneVarGen hw ϖ hϖ j) n (z n) = if n = residueChar v ^ j then 1 else 0) ∧
      ∀ a b n, algebraMap V₀ (FractionRing V₀) (e (a * b) n (z n)) =
        ∑ ij ∈ Finset.antidiagonal n,
          localDividedConvolutionCoeff (v := v) ϖ ij.1 ij.2 *
            algebraMap V₀ (FractionRing V₀) (e a ij.1 (z ij.1) * e b ij.2 (z ij.2)) := by
  dsimp only
  let A := Localization.AtPrime w.asIdeal
  let K := FractionRing A
  let : CharZero A := charZero_of_injective_algebraMap
    (IsLocalization.injective A w.asIdeal.primeCompl_le_nonZeroDivisors)
  let : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  let x := algebraMap A K ϖ
  have hx : x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hϖ.ne_zero
  let Q := v.asIdeal.absNorm
  let p := residueChar v
  let s := tateScale x Q
  let D (n : ℕ) := Module.Dual A (localDividedPolynomialPiece (v := v) ϖ n)
  let q : MvPolynomial ℕ A →ₐ[A] distAlgOneVar hw ϖ hϖ :=
    Ideal.Quotient.mkₐ A (distAlgOneVarIdeal hw ϖ hϖ)
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective A _
  have hs (n : ℕ) : s n ≠ 0 := div_ne_zero (pow_ne_zero _ hx)
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hs₀ : s 0 = 1 := by simp [s, tateScale, qFactorialVal]
  obtain ⟨φ, hgen⟩ := exists_tatePolynomialModel hw ϖ hϖ
  choose L hL using tateDual_eval (v := v) ϖ hϖ
  have h := distAlgOneVar_free_basis hw ϖ hϖ
  let b := Module.Basis.mk h.1 h.2.ge
  choose u hu using tateScale_digits hw ϖ
  have hb (i : ℕ) : φ (b i) = Polynomial.monomial i (algebraMap A K (u i : A) * s i) := by
    dsimp only [b]
    rw [Module.Basis.mk_apply]
    exact (tatePolynomialModel_prod (residueChar_prime v).one_lt
      (distAlgOneVarGen hw ϖ hϖ) (fun j ↦ s (p ^ j)) φ hgen i).trans
      (congrArg (Polynomial.monomial i) (hu i))
  have ec := tateDual_coeff D L b φ s u hb
  have he := tateDual_of_model (IsFractionRing.injective A K) D L q hq p φ s hs hs₀
    hgen (localDividedConvolutionCoeff (v := v) ϖ) (tateScale_mul hx Q) ec
  simp only [hL] at he
  exact he

/-- Paper: Complete III.4.2.3.6, p. 320. The map to the direct sum of the homogeneous duals. -/
def distAlgOneVar_gradedDual {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) :
    let V₀ := Localization.AtPrime w.asIdeal
    distAlgOneVar hw ϖ hϖ ≃ₗ[V₀] (⨁ n : ℕ, Module.Dual V₀ (localDividedPolynomialPiece (v := v) ϖ n)) :=
  (exists_distAlgOneVar_gradedDual hw ϖ hϖ).exists.choose

/-- Paper: Complete III.4.2.3.6, p. 320. The generator `X_j` evaluates to one in
weight `p^j` and zero on every other divided monomial. -/
theorem distAlgOneVar_gradedDual_gen {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) (j n : ℕ) :
    distAlgOneVar_gradedDual hw ϖ hϖ (distAlgOneVarGen hw ϖ hϖ j) n
      (localDividedPolynomialGen (v := v) ϖ n) = if n = residueChar v ^ j then 1 else 0 :=
  (exists_distAlgOneVar_gradedDual hw ϖ hϖ).exists.choose_spec.2.1 j n

/-- Paper: Complete III.4.2.3.6, p. 320. Multi-variable relation ideal
`(X_{i,j}^p - λ_j X_{i,j+1} : i ∈ Fin l, j ≥ 0)`. -/
@[expose] def distAlgMultiVarIdeal {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (l : ℕ) :
    Ideal (MvPolynomial (Fin l × ℕ) (Localization.AtPrime w.asIdeal)) :=
  Ideal.span (Set.range fun q : Fin l × ℕ ↦
    MvPolynomial.X q ^ residueChar v -
      MvPolynomial.C (tateLambda hw ϖ hϖ q.2) * MvPolynomial.X (q.1, q.2 + 1))

/-- Paper: Complete III.4.2.3.6, p. 320. Multi-variable distribution algebra `U^{(l)} = U^{⊗ l}`
over `V_0 = B_{(w)}`. Structured type with `inferInstanceAs`. -/
def distAlgMultiVar {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (l : ℕ) : Type :=
  MvPolynomial (Fin l × ℕ) (Localization.AtPrime w.asIdeal) ⧸ distAlgMultiVarIdeal hw ϖ hϖ l

instance instCommRingDistAlgMultiVar {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (l : ℕ) : CommRing (distAlgMultiVar hw ϖ hϖ l) :=
  inferInstanceAs (CommRing
    (MvPolynomial (Fin l × ℕ) (Localization.AtPrime w.asIdeal) ⧸ distAlgMultiVarIdeal hw ϖ hϖ l))

instance instAlgebraV0DistAlgMultiVar {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (l : ℕ) :
    Algebra (Localization.AtPrime w.asIdeal) (distAlgMultiVar hw ϖ hϖ l) :=
  inferInstanceAs (Algebra (Localization.AtPrime w.asIdeal)
    (MvPolynomial (Fin l × ℕ) (Localization.AtPrime w.asIdeal) ⧸ distAlgMultiVarIdeal hw ϖ hϖ l))

/-- Paper: Complete III.4.2.3.6, p. 320. Generator `X_{i,j}` in `U^{(l)}`. -/
def distAlgMultiVarGen {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) {l : ℕ} (i : Fin l) (j : ℕ) : distAlgMultiVar hw ϖ hϖ l :=
  Ideal.Quotient.mk (distAlgMultiVarIdeal hw ϖ hϖ l) (MvPolynomial.X (i, j))

section DistributionAlgebraMaps

private theorem distAlgMultiVarGen_pow_p {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) {l : ℕ} (i : Fin l) (j : ℕ) :
    distAlgMultiVarGen hw ϖ hϖ i j ^ residueChar v =
      tateLambda hw ϖ hϖ j • distAlgMultiVarGen hw ϖ hϖ i (j + 1) := by
  let I := distAlgMultiVarIdeal hw ϖ hϖ l
  have h : MvPolynomial.X (i, j) ^ residueChar v -
      MvPolynomial.C (tateLambda hw ϖ hϖ j) * MvPolynomial.X (i, j + 1) ∈ I :=
    Ideal.subset_span ⟨(i, j), rfl⟩
  have hzero := (Ideal.Quotient.eq_zero_iff_mem).mpr h
  rw [map_sub, map_mul, map_pow, sub_eq_zero] at hzero
  rw [Algebra.smul_def]
  exact hzero

private theorem polynomialQuotient_hom_ext {A B σ : Type*} [CommRing A] [Semiring B] [Algebra A B]
    {I : Ideal (MvPolynomial σ A)} {f g : (MvPolynomial σ A ⧸ I) →ₐ[A] B}
    (h : ∀ i, f (Ideal.Quotient.mk I (MvPolynomial.X i)) =
      g (Ideal.Quotient.mk I (MvPolynomial.X i))) : f = g := by
  apply Ideal.Quotient.algHom_ext
  exact MvPolynomial.algHom_ext h

private def distPresentationLift {A B σ : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : ℕ) (next : σ → σ) (c : σ → A) (x : σ → B)
    (h : ∀ j, x j ^ p = c j • x (next j)) :
    (MvPolynomial σ A ⧸ Ideal.span (Set.range fun j ↦
      MvPolynomial.X j ^ p - MvPolynomial.C (c j) * MvPolynomial.X (next j))) →ₐ[A] B := by
  refine Ideal.Quotient.liftₐ _ (MvPolynomial.aeval x) fun r hr ↦ ?_
  have hker : Ideal.span (Set.range fun j ↦
      MvPolynomial.X j ^ p - MvPolynomial.C (c j) * MvPolynomial.X (next j)) ≤
      RingHom.ker (MvPolynomial.aeval x).toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    change MvPolynomial.aeval x _ = 0
    simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      sub_eq_zero, ← Algebra.smul_def, h j]
  exact hker hr

private theorem distPresentationLift_gen {A B σ : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : ℕ) (next : σ → σ) (c : σ → A) (x : σ → B)
    (h : ∀ j, x j ^ p = c j • x (next j)) (j : σ) :
    distPresentationLift p next c x h (Ideal.Quotient.mk _ (MvPolynomial.X j)) = x j :=
  MvPolynomial.aeval_X x j

end DistributionAlgebraMaps

/-- Paper: Complete III.4.2.3.6, p. 320. `U^{(l)}` is canonically isomorphic as a `V_0`-algebra to
the `l`-fold tensor product `⨂_{i ∈ Fin l} U` over `V_0`. -/
theorem distAlgMultiVar_equiv_piTensor {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) (l : ℕ) :
    Nonempty (distAlgMultiVar hw ϖ hϖ l ≃ₐ[Localization.AtPrime w.asIdeal]
      PiTensorProduct (Localization.AtPrime w.asIdeal)
        (fun _ : Fin l ↦ distAlgOneVar hw ϖ hϖ)) := by
  let V₀ := Localization.AtPrime w.asIdeal
  let U := distAlgOneVar hw ϖ hϖ
  let A := distAlgMultiVar hw ϖ hϖ l
  let T := PiTensorProduct V₀ (fun _ : Fin l ↦ U)
  let p := residueChar v
  let c := tateLambda hw ϖ hϖ
  let X := distAlgMultiVarGen hw ϖ hϖ (l := l)
  let x := distAlgOneVarGen hw ϖ hϖ
  let ι (i : Fin l) : U →ₐ[V₀] T :=
    PiTensorProduct.singleAlgHom (R := V₀) (A := fun _ : Fin l ↦ U) i
  have hto (q : Fin l × ℕ) : (ι q.1 (x q.2)) ^ p = c q.2 • ι q.1 (x (q.2 + 1)) := by
    rw [← map_pow, ← map_smul]
    exact congrArg (ι q.1) (distAlgOneVarGen_pow_p hw ϖ hϖ q.2)
  let toTensor : A →ₐ[V₀] T :=
    distPresentationLift p (fun q ↦ (q.1, q.2 + 1)) (fun q ↦ c q.2) (fun q ↦ ι q.1 (x q.2)) hto
  have hTo (i : Fin l) (j : ℕ) : toTensor (X i j) = ι i (x j) :=
    distPresentationLift_gen _ _ _ _ hto (i, j)
  let fromFactor (i : Fin l) : U →ₐ[V₀] A :=
    distPresentationLift p (· + 1) c (X i) (distAlgMultiVarGen_pow_p hw ϖ hϖ i)
  have hFrom (i : Fin l) (j : ℕ) : fromFactor i (x j) = X i j :=
    distPresentationLift_gen _ _ _ _ (distAlgMultiVarGen_pow_p hw ϖ hϖ i) j
  let m := (MultilinearMap.mkPiAlgebra V₀ (Fin l) A).compLinearMap (fun i ↦ (fromFactor i).toLinearMap)
  have hm (a : Fin l → U) : m a = ∏ i, fromFactor i (a i) := rfl
  let back : T →ₐ[V₀] A := PiTensorProduct.liftAlgHom m
    (by simp only [hm, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun a b ↦ by simp only [hm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  have hBack (i : Fin l) (a : U) : back (ι i a) = fromFactor i a := by
    change PiTensorProduct.lift m (PiTensorProduct.tprod V₀ (Pi.mulSingle i a)) = _
    rw [PiTensorProduct.lift.tprod, hm, Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, map_one]
  refine ⟨AlgEquiv.ofAlgHom toTensor back ?_ ?_⟩
  · apply PiTensorProduct.algHom_ext
    intro i
    apply polynomialQuotient_hom_ext
    intro j
    change toTensor (back (ι i (x j))) = ι i (x j)
    rw [hBack, hFrom, hTo]
  · apply polynomialQuotient_hom_ext
    rintro ⟨i, j⟩
    change back (toTensor (X i j)) = X i j
    rw [hTo, hBack, hFrom]

section DistributionActionHelpers

private theorem tateAddCoeff_comm {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (a b : ℕ) : ramifiedAddCoeff M a b = ramifiedAddCoeff M b a := by
  apply mul_right_cancel₀ (scalarFactorial_ne_zero M (a + b))
  calc
    _ = ((a + b).choose a : 𝓞 H) * scalarFactorial M a * scalarFactorial M b := by
      rw [ramifiedAddCoeff_spec, mul_assoc]
    _ = ((b + a).choose b : 𝓞 H) * scalarFactorial M b * scalarFactorial M a := by
      rw [Nat.choose_symm_add, Nat.add_comm a b, mul_assoc, mul_comm (scalarFactorial M a),
        ← mul_assoc]
    _ = _ := by rw [Nat.add_comm a b, ramifiedAddCoeff_spec]

private theorem tateAddCoeff_zero {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (a : ℕ) : ramifiedAddCoeff M a 0 = 1 := by
  apply mul_right_cancel₀ (scalarFactorial_ne_zero M a)
  simpa only [Nat.add_zero, Nat.choose_self, Nat.cast_one, scalarFactorial_zero M, mul_one,
    one_mul] using ramifiedAddCoeff_spec M a 0

private theorem dividedOperator_pow {A E : Type*} [CommRing A] [CharZero A] [IsDomain A]
    [Semiring E] [Algebra A E] (C : ℕ → A) (B : ℕ → ℕ → A) (D : ℕ → E)
    (hC : C 0 = 1)
    (hB : ∀ m n, B m n * C (m + n) = ((m + n).choose m : A) * (C m * C n))
    (hD₀ : D 0 = 1) (hD : ∀ m n, D m * D n = B m n • D (m + n))
    (n k : ℕ) :
    ∃ a : A, D n ^ k = a • D (k * n) ∧
      a * ((n.factorial : A) ^ k * C (k * n)) = ((k * n).factorial : A) * C n ^ k := by
  induction k with
  | zero => exact ⟨1, by simp only [pow_zero, zero_mul, hD₀, one_smul],
      by simp only [pow_zero, zero_mul, Nat.factorial_zero, Nat.cast_one, hC, mul_one]⟩
  | succ k ih =>
    obtain ⟨a, ha, ha'⟩ := ih
    let b := B (k * n) n
    refine ⟨a * b, ?_, ?_⟩
    · rw [pow_succ, ha, smul_mul_assoc, hD, smul_smul, Nat.succ_mul]
    · rw [Nat.succ_mul]
      let f : A := (k * n).factorial
      let fₙ : A := n.factorial
      let fₛ : A := (k * n + n).factorial
      let z : A := (k * n + n).choose (k * n)
      have hf : f ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hz : z * f * fₙ = fₛ := by
        dsimp only [z, f, fₙ, fₛ]
        rw [Nat.choose_symm_add]
        exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (k * n) n
      apply mul_left_cancel₀ hf
      calc
        _ = (a * fₙ ^ k) * (b * C (k * n + n)) * (f * fₙ) := by
          simp only [pow_succ, fₙ]
          ring
        _ = fₛ * (a * (fₙ ^ k * C (k * n))) * C n := by
          rw [show b * C (k * n + n) = z * (C (k * n) * C n) from hB _ _, ← hz]
          ring
        _ = _ := by rw [ha', pow_succ]; ring

end DistributionActionHelpers

open scoped IsMulCommutative in
/-- Paper: Complete III.4.2.3.6, p. 320. Existence and uniqueness of the `U^{(l)}`-algebra action
on a crystal module `(N, conn)` over a framed `V_0`-algebra `R`, sending `X_{i,j}` to the
rescaled stratification operator `a_{i, p^j} = (ϖ^{w_Q(p^j)} / c_{p^j}) ∇_{p^j e_i}`. -/
theorem existsUnique_distAlgAction {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N) :
    ∃! ρ : distAlgMultiVar hw ϖ hϖ l →ₐ[Localization.AtPrime w.asIdeal]
        Module.End (Localization.AtPrime w.asIdeal) N,
      ∀ (i : Fin l) (j : ℕ) (m : N),
        ρ (distAlgMultiVarGen hw ϖ hϖ i j) m =
          (localFactorialUnit M hw ϖ hϖ (residueChar v ^ j) : Localization.AtPrime w.asIdeal) •
            conn.op (Pi.single i (residueChar v ^ j)) m := by
  let V₀ := Localization.AtPrime w.asIdeal
  let E := Module.End V₀ N
  let f := algebraMap (𝓞 H) V₀
  let p := residueChar v
  let : CharZero V₀ := charZero_of_injective_algebraMap
    (IsLocalization.injective V₀ w.asIdeal.primeCompl_le_nonZeroDivisors)
  let C (n : ℕ) : V₀ := f (scalarFactorial M n)
  let B (m n : ℕ) : V₀ := f (ramifiedAddCoeff M m n)
  let D (ν : Fin l → ℕ) : E := (conn.op ν).extendScalarsOfIsLocalization w.asIdeal.primeCompl V₀
  let u (n : ℕ) : V₀ := localFactorialUnit M hw ϖ hϖ n
  let x (q : Fin l × ℕ) : E := u (p ^ q.2) • D (Pi.single q.1 (p ^ q.2))
  have hD (α β : Fin l → ℕ) :
      D α * D β = (∏ i, B (α i) (β i)) • D (α + β) := by
    apply LinearMap.ext
    intro m
    rw [mul_apply_eq_comp, LinearMap.smul_apply]
    change conn.op α (conn.op β m) =
      (∏ i, f (ramifiedAddCoeff M (α i) (β i))) • conn.op (α + β) m
    rw [← map_prod, algebraMap_smul]
    exact conn.comp α β m
  have hzero (i : Fin l) : D (Pi.single i 0) = 1 := by
    ext m
    simp only [Pi.single_zero, D, LinearMap.extendScalarsOfIsLocalization_apply',
      conn.op_zero, LinearMap.id_apply, one_apply_eq_self]
  have hone (i : Fin l) (a b : ℕ) :
      D (Pi.single i a) * D (Pi.single i b) = B a b • D (Pi.single i (a + b)) := by
    rw [hD, ← Pi.single_add, Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp only [Pi.single_eq_same]
    · intro j _ hj
      simp only [Pi.single_eq_of_ne hj, B, tateAddCoeff_zero, map_one]
  have hr (i : Fin l) (j : ℕ) : x (i, j) ^ p = tateLambda hw ϖ hϖ j • x (i, j + 1) := by
    let n := p ^ j
    have hn : p * n = p ^ (j + 1) := (pow_succ' p j).symm
    obtain ⟨a, ha, heq⟩ := dividedOperator_pow C B (fun m ↦ D (Pi.single i m))
      (by dsimp only [C]; rw [scalarFactorial_zero, map_one])
      (fun m n ↦ by
        have h := congrArg f (ramifiedAddCoeff_spec M m n)
        simpa only [map_mul, map_natCast, B, C, mul_assoc] using h)
      (hzero i) (hone i) n p
    change (u n • D (Pi.single i n)) ^ p =
      tateLambda hw ϖ hϖ j • (u (p ^ (j + 1)) • D (Pi.single i (p ^ (j + 1))))
    rw [smul_pow, ha, ← hn, smul_smul, smul_smul]
    congr 1
    let Fₙ : V₀ := n.factorial
    let Fₚ : V₀ := (p * n).factorial
    let relation := tateLambda hw ϖ hϖ j
    have heq' : a * (Fₙ ^ p * C (p * n)) = Fₚ * C n ^ p := heq
    have hCne : C (p * n) ≠ 0 :=
      (map_ne_zero_iff f (IsLocalization.injective V₀ w.asIdeal.primeCompl_le_nonZeroDivisors)).mpr
        (scalarFactorial_ne_zero M _)
    have hFac : Fₙ ^ p ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    have hu (m : ℕ) : u m * C m = ϖ ^ qFactorialVal v.asIdeal.absNorm m :=
      localFactorialUnit_spec M hw ϖ hϖ m
    have hRelation : relation * Fₙ ^ p * ϖ ^ qFactorialVal v.asIdeal.absNorm (p * n) =
        Fₚ * ϖ ^ (p * qFactorialVal v.asIdeal.absNorm n) := by
      dsimp only [relation, Fₙ, Fₚ]
      rw [hn]
      exact tateLambda_spec hw ϖ hϖ j
    apply mul_right_cancel₀ (mul_ne_zero hFac hCne)
    calc
      _ = u n ^ p * (a * (Fₙ ^ p * C (p * n))) := by ring
      _ = Fₚ * (u n * C n) ^ p := by rw [heq', mul_pow]; ring
      _ = relation * Fₙ ^ p * (u (p * n) * C (p * n)) := by
        rw [hu, hu, ← pow_mul, mul_comm (qFactorialVal v.asIdeal.absNorm n) p, hRelation]
      _ = _ := by ring
  have hDcomm (α β : Fin l → ℕ) : Commute (D α) (D β) := by
    show D α * D β = D β * D α
    rw [hD, hD, add_comm β α]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ congrArg f (tateAddCoeff_comm M (α i) (β i))
  have hcomm (q r : Fin l × ℕ) : Commute (x q) (x r) :=
    ((hDcomm _ _).smul_left (u (p ^ q.2))).smul_right (u (p ^ r.2))
  let S := Algebra.adjoin V₀ (Set.range x)
  let : IsMulCommutative S := Algebra.isMulCommutative_adjoin V₀ (s := Set.range x)
    (by rintro _ ⟨q, rfl⟩ _ ⟨r, rfl⟩ _; exact hcomm q r)
  let X (q : Fin l × ℕ) : S := ⟨x q, Algebra.subset_adjoin (Set.mem_range_self q)⟩
  have hX (q : Fin l × ℕ) : X q ^ p = tateLambda hw ϖ hϖ q.2 • X (q.1, q.2 + 1) :=
    Subtype.ext (hr q.1 q.2)
  let ρ₀ : distAlgMultiVar hw ϖ hϖ l →ₐ[V₀] S :=
    distPresentationLift p (fun q ↦ (q.1, q.2 + 1)) (fun q ↦ tateLambda hw ϖ hϖ q.2) X hX
  let ρ := S.val.comp ρ₀
  have hρ (i : Fin l) (j : ℕ) : ρ (distAlgMultiVarGen hw ϖ hϖ i j) = x (i, j) :=
    congrArg S.val (distPresentationLift_gen _ _ _ _ hX (i, j))
  refine ⟨ρ, fun i j m ↦ ?_, fun ρ' hρ' ↦ ?_⟩
  · rw [hρ]
    rfl
  · apply polynomialQuotient_hom_ext
    rintro ⟨i, j⟩
    change ρ' (distAlgMultiVarGen hw ϖ hϖ i j) = ρ (distAlgMultiVarGen hw ϖ hϖ i j)
    rw [hρ]
    exact LinearMap.ext (hρ' i j)

/-- Paper: Complete III.4.2.3.6, p. 320. The canonical `U^{(l)}`-action homomorphism
`U^{(l)} →ₐ[V_0] End_{V_0}(N)` on a framed crystal module `(N, conn)`. -/
def distAlgAction {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N) :
    distAlgMultiVar hw ϖ hϖ l →ₐ[Localization.AtPrime w.asIdeal]
      Module.End (Localization.AtPrime w.asIdeal) N :=
  (existsUnique_distAlgAction M hw ϖ hϖ conn).exists.choose

/-- Paper: Complete III.4.2.3.6, p. 320. Action of the generator `X_{i,j}` under `distAlgAction`. -/
theorem distAlgAction_gen {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N) (i : Fin l) (j : ℕ) (m : N) :
    distAlgAction M hw ϖ hϖ conn (distAlgMultiVarGen hw ϖ hϖ i j) m =
      (localFactorialUnit M hw ϖ hϖ (residueChar v ^ j) : Localization.AtPrime w.asIdeal) •
        conn.op (Pi.single i (residueChar v ^ j)) m :=
  (existsUnique_distAlgAction M hw ϖ hϖ conn).exists.choose_spec i j m

end DistributionAlgebra

/-! ### The Tate divided power resolution `P_•` `(III.4.2.3.12)` and restricted Hom `(III.4.2.3.13)` -/

section TateResolution

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.12), p. 320. Free basis in homological degree `k` of
the one-variable Tate resolution `P_• = U ⊗ ⋀(e_0, e_1, …) ⊗ Γ_pd(b'_0, b'_1, …)`: a pair
`(E, B)` of exterior generators `E : Finset ℕ` (degree `1` each) and divided-power exponents
`B : ℕ →₀ ℕ` (degree `2` each) with `|E| + 2 ∑ B(j) = k`. -/
@[expose] def TateBasis (k : ℕ) : Type :=
  {q : Finset ℕ × (ℕ →₀ ℕ) // q.1.card + 2 * q.2.sum (fun _ m ↦ m) = k}

/-- Paper: Complete III.4.2.3.6, p. 320. Weight of a one-variable Tate basis element:
`wt(e_j) = p^j`, `wt(b'_j) = p^{j+1}`. -/
@[expose] def tateBasisWeight (p : ℕ) {k : ℕ} (b : TateBasis k) : ℕ :=
  (∑ j ∈ b.1.1, p ^ j) + b.1.2.sum (fun j m ↦ m * p ^ (j + 1))

/-- Paper: Complete III.4.2.3.6, p. 320. Free basis in homological degree `k` of the `l`-variable
tensor-product Tate resolution `P_•^{⊗ l}`. -/
@[expose] def TateMultiBasis (l k : ℕ) : Type :=
  {f : Fin l → Σ d : ℕ, TateBasis d // ∑ i : Fin l, (f i).1 = k}

/-- Paper: Complete III.4.2.3.6, p. 320. Total weight of an `l`-variable Tate basis element. -/
@[expose] def tateMultiBasisWeight (p : ℕ) {l k : ℕ} (b : TateMultiBasis l k) : ℕ :=
  ∑ i : Fin l, tateBasisWeight p (b.1 i).2

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.12), p. 320. Degree-`k` free `U^{(l)}`-module of the
Tate resolution `P_•`. Structured type with `inferInstanceAs`. -/
def tateResModule {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (l k : ℕ) : Type :=
  TateMultiBasis l k →₀ distAlgMultiVar hw ϖ hϖ l

instance instAddCommGroupTateResModule {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) (l k : ℕ) :
    AddCommGroup (tateResModule hw ϖ hϖ l k) :=
  inferInstanceAs (AddCommGroup (TateMultiBasis l k →₀ distAlgMultiVar hw ϖ hϖ l))

instance instModuleUTateResModule {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (l k : ℕ) :
    Module (distAlgMultiVar hw ϖ hϖ l) (tateResModule hw ϖ hϖ l k) :=
  inferInstanceAs (Module (distAlgMultiVar hw ϖ hϖ l)
    (TateMultiBasis l k →₀ distAlgMultiVar hw ϖ hϖ l))

section TateDiffHelpers

/-- Number of elements of `E` strictly smaller than `j` (exterior Koszul sign exponent). -/
private def ltCount (E : Finset ℕ) (j : ℕ) : ℕ := (E.filter (· < j)).card

/-- Decrement the divided-power exponent at `j ∈ B.support` by `1`. -/
private def decFinsupp (B : ℕ →₀ ℕ) (j : ℕ) : ℕ →₀ ℕ :=
  B.update j (B j - 1)

private theorem decFinsupp_sum (B : ℕ →₀ ℕ) {j : ℕ} (hj : j ∈ B.support) :
    (decFinsupp B j).sum (fun _ m ↦ m) + 1 = B.sum (fun _ m ↦ m) := by
  have h := B.sum_update_add j (B j - 1) (fun _ (m : ℕ) ↦ m)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hj' := Finsupp.mem_support_iff.mp hj
  dsimp only [decFinsupp]
  omega

/-- One-variable Tate differential on a basis element `b : TateBasis (k + 1)` valued in
`TateBasis k →₀ distAlgMultiVar hw ϖ hϖ l` (using the `i`-th variable's generators `X_{i,j}`). -/
private def tateOneVarDiffBasis {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) {l k : ℕ} (i : Fin l) (b : TateBasis (k + 1)) :
    TateBasis k →₀ distAlgMultiVar hw ϖ hϖ l :=
  let U := distAlgMultiVar hw ϖ hϖ l
  let p := residueChar v
  let extSum : TateBasis k →₀ U :=
    b.1.1.attach.sum fun ⟨j, hj⟩ ↦
      let b' : TateBasis k :=
        ⟨(b.1.1.erase j, b.1.2), by
          have hcard : (b.1.1.erase j).card + 1 = b.1.1.card := Finset.card_erase_add_one hj
          have hdeg := b.2
          dsimp only at hdeg ⊢
          omega⟩
      Finsupp.single b' (((-1 : ℤ) ^ ltCount b.1.1 j) • distAlgMultiVarGen hw ϖ hϖ i j)
  let dpSum : TateBasis k →₀ U :=
    b.1.2.support.attach.sum fun ⟨j, hj⟩ ↦
      let B' := decFinsupp b.1.2 j
      let term1 : TateBasis k →₀ U :=
        if hjE : j ∈ b.1.1 then 0
        else
          let b₁ : TateBasis k :=
            ⟨(insert j b.1.1, B'), by
              have hc : (insert j b.1.1).card = b.1.1.card + 1 := Finset.card_insert_of_notMem hjE
              have hs := decFinsupp_sum b.1.2 hj
              have hdeg := b.2
              dsimp only [B'] at hdeg ⊢
              omega⟩
          Finsupp.single b₁
            (((-1 : ℤ) ^ ltCount b.1.1 j) • (distAlgMultiVarGen hw ϖ hϖ i j ^ (p - 1)))
      let term2 : TateBasis k →₀ U :=
        if hj1E : j + 1 ∈ b.1.1 then 0
        else
          let b₂ : TateBasis k :=
            ⟨(insert (j + 1) b.1.1, B'), by
              have hc : (insert (j + 1) b.1.1).card = b.1.1.card + 1 :=
                Finset.card_insert_of_notMem hj1E
              have hs := decFinsupp_sum b.1.2 hj
              have hdeg := b.2
              dsimp only [B'] at hdeg ⊢
              omega⟩
          Finsupp.single b₂
            (-(((-1 : ℤ) ^ ltCount b.1.1 (j + 1)) •
              (tateLambda hw ϖ hϖ j • distAlgMultiVarGen hw ϖ hϖ i (j + 1) ^ 0)))
      term1 + term2
  extSum + dpSum

/-- Update component `i` of a multi-variable Tate basis element when its degree drops by `1`. -/
private def updateMultiBasis {l k : ℕ} (b : TateMultiBasis l (k + 1)) (i : Fin l)
    {d : ℕ} (hd : (b.1 i).1 = d + 1) (c : TateBasis d) : TateMultiBasis l k :=
  ⟨Function.update b.1 i ⟨d, c⟩, by
    classical
    have hsum := b.2
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum ⊢
    rw [Function.update_self]
    have hcongr : ∑ j ∈ Finset.univ.erase i, (Function.update b.1 i ⟨d, c⟩ j).1 =
        ∑ j ∈ Finset.univ.erase i, (b.1 j).1 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hcongr]
    dsimp only at hsum ⊢
    rw [hd] at hsum
    omega⟩

/-- Koszul-signed `l`-variable Tate differential on a basis element `b : TateMultiBasis l (k + 1)`. -/
private def tateDiffOnBasis {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) {l k : ℕ} (b : TateMultiBasis l (k + 1)) :
    tateResModule hw ϖ hϖ l k :=
  ∑ i : Fin l,
    match hdi : (b.1 i).1 with
    | 0 => 0
    | d + 1 =>
      let prevDeg : ℕ := ∑ j ∈ Finset.univ.filter (· < i), (b.1 j).1
      let bᵢ : TateBasis (d + 1) := ⟨(b.1 i).2.1, (b.1 i).2.2.trans hdi⟩
      let oneVar := tateOneVarDiffBasis hw ϖ hϖ i bᵢ
      ((-1 : ℤ) ^ prevDeg) •
        oneVar.mapDomain (fun c ↦ updateMultiBasis b i hdi c)

section TateOperators

private theorem tateComponent_ext {x y : Σ d, TateBasis d} (h : x.2.1 = y.2.1) : x = y := by
  obtain ⟨d, a, ha⟩ := x
  obtain ⟨e, b, hb⟩ := y
  dsimp only at h
  subst b
  subst d e
  rfl

/- Test the boundary against functions of the exterior sets and the divided exponents.
The sign counts earlier exterior indices in lexicographic order. Divided exponents
contribute even degree, so their lowering operators commute with both exterior operations.
The finite index sets used below need only cover a basis element and its first boundary. -/

variable {l : ℕ} {U : Type} [CommRing U]

local notation "Ix" => Fin l × ℕ
local notation "Exts" => Fin l → Finset ℕ
local notation "DPs" => Fin l → (ℕ →₀ ℕ)
local notation "Op" => Module.End U ((Fin l → Finset ℕ) → (Fin l → (ℕ →₀ ℕ)) → U)

private def tateFlip (E : Exts) (a : Ix) : Exts :=
  Function.update E a.1 (if a.2 ∈ E a.1 then (E a.1).erase a.2 else insert a.2 (E a.1))

private theorem tateFlip_mem (E : Exts) (a b : Ix) :
    b.2 ∈ tateFlip E a b.1 ↔ (if b = a then b.2 ∉ E b.1 else b.2 ∈ E b.1) := by
  by_cases h : b.1 = a.1
  · simp only [tateFlip, h, Function.update_self, Prod.ext_iff, true_and]
    split_ifs <;> simp only [Finset.mem_insert, Finset.mem_erase] <;> grind
  · have hne : b ≠ a := fun he ↦ h (congrArg Prod.fst he)
    rw [tateFlip, Function.update_of_ne h, ite_eq_right hne]

private theorem tateFlip_twice (E : Exts) (a : Ix) : tateFlip (tateFlip E a) a = E := by
  funext i
  ext j
  have h := tateFlip_mem (tateFlip E a) a (i, j)
  refine h.trans ?_
  rw [tateFlip_mem E a (i, j)]
  split_ifs <;> simp

private theorem tateFlip_comm (E : Exts) (a b : Ix) :
    tateFlip (tateFlip E a) b = tateFlip (tateFlip E b) a := by
  funext i
  ext j
  have h (x y : Ix) := tateFlip_mem (tateFlip E x) y (i, j)
  exact (h a b).trans (by rw [tateFlip_mem, h, tateFlip_mem]; split_ifs <;> rfl)

private def tateSign (U : Type) [CommRing U] (E : Exts) (a : Ix) : U :=
  (-1) ^ (∑ i ∈ Finset.univ.filter (· < a.1), (E i).card) * (-1) ^ ltCount (E a.1) a.2

private theorem tateSign_flip (E : Exts) (a b : Ix) :
    tateSign U (tateFlip E a) b =
      if a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2 then -tateSign U E b else tateSign U E b := by
  let S := Finset.univ.filter (· < b.1)
  have he (h : ¬ a.1 < b.1) :
      ∑ i ∈ S, (tateFlip E a i).card = ∑ i ∈ S, (E i).card :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [tateFlip, Function.update_of_ne (show i ≠ a.1 from fun e ↦
        h (e ▸ (Finset.mem_filter.mp hi).2))]
  by_cases h : a.1 < b.1
  · have ha : a.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have ht : ∑ i ∈ S.erase a.1, (tateFlip E a i).card = ∑ i ∈ S.erase a.1, (E i).card :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [tateFlip, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [ite_eq_left (Or.inl h), tateSign, tateSign, ← Finset.add_sum_erase S _ ha,
      ← Finset.add_sum_erase S (fun i ↦ (E i).card) ha, ht, tateFlip, Function.update_self,
      Function.update_of_ne h.ne', pow_add, pow_add]
    split_ifs with hmem
    · have hc := Finset.card_erase_add_one hmem
      rw [← hc, pow_succ, mul_neg_one, neg_mul, neg_mul, neg_neg]
    · rw [Finset.card_insert_of_notMem hmem, pow_succ, mul_neg_one, neg_mul, neg_mul]
  rw [tateSign, tateSign, he h]
  by_cases heq : a.1 = b.1
  · dsimp only [S]
    rw [← heq, tateFlip, Function.update_self]
    simp only [lt_irrefl, true_and, false_or, ltCount]
    by_cases hm : a.2 ∈ E a.1
    · rw [ite_eq_left hm, Finset.filter_erase]
      split_ifs with hlt
      · have hj : a.2 ∈ (E a.1).filter (· < b.2) := Finset.mem_filter.mpr ⟨hm, hlt⟩
        have hc := Finset.card_erase_add_one hj
        rw [← hc, pow_succ, mul_neg_one, mul_neg, neg_neg]
      · have hn : a.2 ∉ (E a.1).filter (· < b.2) := fun hx ↦ hlt (Finset.mem_filter.mp hx).2
        rw [Finset.erase_eq_of_notMem hn]
    · rw [ite_eq_right hm, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (fun hx ↦ hm (Finset.mem_filter.mp hx).1),
          pow_succ, mul_neg_one, mul_neg]
      · rfl
  · rw [tateFlip, Function.update_of_ne (Ne.symm heq), ite_eq_right (by tauto)]

-- The two choices of ε give removal (True) and insertion (False), with the same sign.
private def tateExteriorOp (U : Type) [CommRing U] (a : Ix) (ε : Prop) [Decidable ε] :
    Module.End U ((Fin l → Finset ℕ) → (Fin l → (ℕ →₀ ℕ)) → U) where
  toFun f E B := if (a.2 ∈ E a.1 ↔ ε) then tateSign U E a * f (tateFlip E a) B else 0
  map_add' f g := by funext E B; simp only [Pi.add_apply]; split <;> simp [mul_add]
  map_smul' r f := by
    funext E B
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split
    · exact mul_left_comm ..
    · rw [mul_zero]

private theorem tateExterior_diag (a : Ix) (ε : Prop) [Decidable ε] :
    tateExteriorOp U a ε * tateExteriorOp U a ε = 0 := by
  apply LinearMap.ext
  intro f
  funext E B
  simp only [mul_apply_eq_comp, tateExteriorOp, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.zero_apply, Pi.zero_apply, tateFlip_mem, ite_true]
  split_ifs <;> first | rfl | rw [mul_zero] | tauto

private theorem tateExterior_mixed (a : Ix) :
    tateExteriorOp U a True * tateExteriorOp U a False +
      tateExteriorOp U a False * tateExteriorOp U a True = 1 := by
  apply LinearMap.ext
  intro f
  funext E B
  have hs : tateSign U E a * tateSign U E a = 1 := by
    rw [tateSign, ← pow_add, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  simp only [LinearMap.add_apply, Pi.add_apply, mul_apply_eq_comp, tateExteriorOp, LinearMap.coe_mk,
    AddHom.coe_mk, tateFlip_mem, ite_true, tateFlip_twice, tateSign_flip, lt_irrefl, and_false,
    or_self, ite_false, iff_true, iff_false, not_not, one_apply_eq_self]
  by_cases h : a.2 ∈ E a.1 <;> simp [h, ← mul_assoc, hs]

private theorem tateExterior_anti {a b : Ix} (hne : a ≠ b)
    (ε δ : Prop) [Decidable ε] [Decidable δ] :
    tateExteriorOp U a ε * tateExteriorOp U b δ +
      tateExteriorOp U b δ * tateExteriorOp U a ε = 0 := by
  apply LinearMap.ext
  intro f
  funext E B
  have hlt : (b.1 < a.1 ∨ b.1 = a.1 ∧ b.2 < a.2) ↔
      ¬ (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2) := by
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · simp [h, h.ne, h.ne', not_lt.mpr h.le]
    · have h' : a.2 ≠ b.2 := fun e ↦ hne (Prod.ext h e)
      simp only [h, lt_irrefl, true_and, false_or]
      omega
    · simp [h, h.ne, h.ne', not_lt.mpr h.le]
  simp only [LinearMap.add_apply, Pi.add_apply, mul_apply_eq_comp, tateExteriorOp, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply, tateFlip_mem, ite_eq_right hne, ite_eq_right hne.symm,
    tateSign_flip, hlt, tateFlip_comm E b a]
  split_ifs <;> ring

private def tateLower (B : DPs) (a : Ix) : DPs :=
  Function.update B a.1 (decFinsupp (B a.1) a.2)

private theorem tateLower_apply (B : DPs) (a b : Ix) :
    tateLower B a b.1 b.2 = if b = a then B b.1 b.2 - 1 else B b.1 b.2 := by
  by_cases h : b.1 = a.1
  · simp only [tateLower, h, Function.update_self, decFinsupp, Finsupp.update_apply, Prod.ext_iff,
      true_and]
    split_ifs with e
    · rw [e]
    · rfl
  · rw [tateLower, Function.update_of_ne h, ite_eq_right (fun e ↦ h (congrArg Prod.fst e))]

private def tateLowerOp (U : Type) [CommRing U] (a : Ix) :
    Module.End U ((Fin l → Finset ℕ) → (Fin l → (ℕ →₀ ℕ)) → U) where
  toFun f E B := if B a.1 a.2 = 0 then 0 else f E (tateLower B a)
  map_add' f g := by funext E B; simp only [Pi.add_apply]; split <;> simp
  map_smul' r f := by funext E B; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

private theorem tateLower_comm (a b : Ix) :
    tateLowerOp U a * tateLowerOp U b = tateLowerOp U b * tateLowerOp U a := by
  by_cases h : a = b
  · rw [h]
  have he (B : DPs) : tateLower (tateLower B a) b = tateLower (tateLower B b) a := by
    funext i
    ext j
    have ht (x y : Ix) := tateLower_apply (tateLower B x) y (i, j)
    exact (ht a b).trans (by rw [tateLower_apply, ht, tateLower_apply]; split_ifs <;> rfl)
  apply LinearMap.ext
  intro f
  funext E B
  simp only [mul_apply_eq_comp, tateLowerOp, LinearMap.coe_mk, AddHom.coe_mk, tateLower_apply,
    ite_eq_right h, ite_eq_right (Ne.symm h), he]
  split_ifs <;> rfl

private theorem tateLower_exterior (a b : Ix) (ε : Prop) [Decidable ε] :
    tateLowerOp U a * tateExteriorOp U b ε = tateExteriorOp U b ε * tateLowerOp U a := by
  apply LinearMap.ext
  intro f
  funext E B
  simp only [mul_apply_eq_comp, tateLowerOp, tateExteriorOp, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> simp only [mul_zero]

private theorem tateSum_square {A ι : Type} [Ring A] (s : Finset ι) (x : ι → A)
    (h : ∀ i, x i * x i = 0) (hc : ∀ i j, x i * x j + x j * x i = 0) :
    (∑ i ∈ s, x i) * (∑ i ∈ s, x i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_mul, mul_add, mul_add, h, ih, zero_add, add_zero,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ hc i j

private theorem tateExterior_same (a b : Ix) (ε : Prop) [Decidable ε] :
    tateExteriorOp U a ε * tateExteriorOp U b ε +
      tateExteriorOp U b ε * tateExteriorOp U a ε = 0 := by
  by_cases h : a = b
  · rw [h, tateExterior_diag, add_zero]
  exact tateExterior_anti h _ _

private def tateNext (a : Ix) : Ix := (a.1, a.2 + 1)

private def tateCycle (X Y : Ix → U) (a : Ix) : Op :=
  X a • tateExteriorOp U a False - Y a • tateExteriorOp U (tateNext a) False

private theorem tateCycle_anti (X Y : Ix → U) (a b : Ix) :
    tateCycle X Y a * tateCycle X Y b + tateCycle X Y b * tateCycle X Y a = 0 := by
  have hc (x y : Ix) := tateExterior_same (U := U) x y False
  have hs (x y : Ix) (r s : U) :
      (r • tateExteriorOp U x False) * (s • tateExteriorOp U y False) +
      (s • tateExteriorOp U y False) * (r • tateExteriorOp U x False) = 0 := by
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_comm s r,
      ← smul_add, ← smul_add, hc, smul_zero, smul_zero]
  simp only [tateCycle, sub_mul, mul_sub]
  rw [eq_neg_of_add_eq_zero_left (hs a b (X a) (X b)),
    eq_neg_of_add_eq_zero_left (hs a (tateNext b) (X a) (Y b)),
    eq_neg_of_add_eq_zero_left (hs (tateNext a) b (Y a) (X b)),
    eq_neg_of_add_eq_zero_left (hs (tateNext a) (tateNext b) (Y a) (Y b))]
  abel

private theorem tateCycle_sq (X Y : Ix → U) (a : Ix) :
    tateCycle X Y a * tateCycle X Y a = 0 := by
  let c := tateExteriorOp U a False
  let d := tateExteriorOp U (tateNext a) False
  have h : c * d + d * c = 0 := tateExterior_same _ _ _
  have hc : c * c = 0 := tateExterior_diag _ _
  have hd : d * d = 0 := tateExterior_diag _ _
  change (X a • c - Y a • d) * (X a • c - Y a • d) = 0
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hc, hd, smul_zero]
  rw [sub_zero, zero_sub, smul_neg, smul_comm (Y a) (X a), eq_neg_of_add_eq_zero_left h, smul_neg, smul_neg, sub_self]

private theorem tateLower_cycle (X Y : Ix → U) (a b : Ix) :
    tateLowerOp U a * tateCycle X Y b = tateCycle X Y b * tateLowerOp U a := by
  simp only [tateCycle, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, tateLower_exterior]

private def tateDPPart (X Y : Ix → U) (a : Ix) : Op :=
  tateCycle X Y a * tateLowerOp U a

private theorem tateDPPart_mul (X Y : Ix → U) (a b : Ix) :
    tateDPPart X Y a * tateDPPart X Y b =
      tateCycle X Y a * tateCycle X Y b * (tateLowerOp U a * tateLowerOp U b) := by
  rw [tateDPPart, tateDPPart, ← mul_assoc, mul_assoc (tateCycle X Y a), tateLower_cycle,
    ← mul_assoc, mul_assoc]

private def tateContraction (Z : Ix → U) (S : Finset Ix) : Op :=
  ∑ a ∈ S, Z a • tateExteriorOp U a True

private theorem tateContraction_sq (Z : Ix → U) (S : Finset Ix) :
    tateContraction Z S * tateContraction Z S = 0 := by
  apply tateSum_square
  · intro a
    rw [smul_mul_assoc, mul_smul_comm, tateExterior_diag, smul_zero, smul_zero]
  · intro a b
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_comm (Z b) (Z a),
      ← smul_add, ← smul_add, tateExterior_same, smul_zero, smul_zero]

private theorem tateContraction_insert (Z : Ix → U) (S : Finset Ix) (b : Ix) (hb : b ∈ S) :
    tateContraction Z S * tateExteriorOp U b False +
      tateExteriorOp U b False * tateContraction Z S = Z b • (1 : Op) := by
  rw [tateContraction, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_eq_single_of_mem b hb]
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_add, tateExterior_mixed]
  · intro a _ hne
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, tateExterior_anti hne, smul_zero]

-- The mixed term vanishes by the single relation X b * Z b = Y b * Z (tateNext b).
private theorem tateContraction_dp (Z X Y : Ix → U) (S : Finset Ix) (b : Ix)
    (hb : b ∈ S) (hb' : tateNext b ∈ S) (hr : X b * Z b = Y b * Z (tateNext b)) :
    tateContraction Z S * tateDPPart X Y b + tateDPPart X Y b * tateContraction Z S = 0 := by
  let A := tateContraction Z S
  have hL : tateLowerOp U b * A = A * tateLowerOp U b := by
    simp only [A, tateContraction, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      tateLower_exterior]
  have h (a : Ix) (ha : a ∈ S) (r : U) :
      A * (r • tateExteriorOp U a False) + (r • tateExteriorOp U a False) * A =
        (r * Z a) • (1 : Op) := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, tateContraction_insert Z S a ha, smul_smul]
  have hc : A * tateCycle X Y b + tateCycle X Y b * A = 0 := by
    rw [tateCycle, mul_sub, sub_mul, sub_add_sub_comm, h b hb, h _ hb', hr, sub_self]
  rw [tateDPPart, ← mul_assoc, mul_assoc (tateCycle X Y b), hL, ← mul_assoc,
    ← add_mul, hc, zero_mul]

private def tateOperator (Z X Y : Ix → U) (S T : Finset ℕ) : Op :=
  tateContraction Z (Finset.univ ×ˢ S) +
    ∑ b ∈ Finset.univ ×ˢ T, tateDPPart X Y b

private theorem tateOperator_sq (Z X Y : Ix → U) (S T : Finset ℕ) (h : T ⊆ S)
    (h' : ∀ j ∈ T, j + 1 ∈ S) (hr : ∀ b, X b * Z b = Y b * Z (tateNext b)) :
    tateOperator Z X Y S T * tateOperator Z X Y S T = 0 := by
  have hd : (∑ b ∈ Finset.univ ×ˢ T, tateDPPart X Y b) *
      (∑ b ∈ Finset.univ ×ˢ T, tateDPPart X Y b) = 0 := by
    apply tateSum_square
    · intro a
      rw [tateDPPart_mul, tateCycle_sq, zero_mul]
    · intro a b
      rw [tateDPPart_mul, tateDPPart_mul, tateLower_comm b a, ← add_mul, tateCycle_anti, zero_mul]
  rw [tateOperator, add_mul, mul_add, mul_add, hd, tateContraction_sq, zero_add, add_zero,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b hb ↦ tateContraction_dp Z X Y _ b ?_ ?_ (hr b)
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, h (Finset.mem_product.mp hb).2⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, h' _ (Finset.mem_product.mp hb).2⟩

private def tateE {k : ℕ} (b : TateMultiBasis l k) (i : Fin l) : Finset ℕ := (b.1 i).2.1.1
private def tateB {k : ℕ} (b : TateMultiBasis l k) (i : Fin l) : ℕ →₀ ℕ := (b.1 i).2.1.2

private theorem tateE_update {k : ℕ} (b : TateMultiBasis l (k + 1)) (i : Fin l)
    {d : ℕ} (h : (b.1 i).1 = d + 1) (c : TateBasis d) :
    tateE (updateMultiBasis b i h c) = Function.update (tateE b) i c.1.1 ∧
    tateB (updateMultiBasis b i h c) = Function.update (tateB b) i c.1.2 := by
  have he (g : (Σ d, TateBasis d) → Finset ℕ × (ℕ →₀ ℕ)) (j : Fin l) :
      g ((updateMultiBasis b i h c).1 j) =
        Function.update (fun j ↦ g (b.1 j)) i (g ⟨d,c⟩) j := by
    dsimp only [updateMultiBasis]
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  constructor <;> funext j
  · have hj := congrArg Prod.fst (he (fun x ↦ x.2.1) j)
    dsimp only at hj
    refine hj.trans ?_
    by_cases hji : j = i
    · subst j; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]; rfl
  · have hj := congrArg Prod.snd (he (fun x ↦ x.2.1) j)
    dsimp only at hj
    refine hj.trans ?_
    by_cases hji : j = i
    · subst j; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]; rfl

private def tatePrev {k : ℕ} (b : TateMultiBasis l k) (i : Fin l) :=
  ∑ j ∈ Finset.univ.filter (· < i), (b.1 j).1

private theorem tateSign_eq {k : ℕ} (b : TateMultiBasis l k) (i : Fin l) (j : ℕ) :
    tateSign U (tateE b) (i, j) =
      (-1 : U) ^ tatePrev b i * (-1) ^ ltCount (tateE b i) j := by
  dsimp only [tateSign, tatePrev]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← (b.1 a).2.2, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rfl

private theorem tateDPPart_eval (X Y : Ix → U) (a : Ix)
    (f : Exts → DPs → U) (E : Exts) (B : DPs) :
    tateDPPart X Y a f E B = if B a.1 a.2 = 0 then 0 else
      (if a.2 ∈ E a.1 then 0 else X a * (tateSign U E a * f (tateFlip E a) (tateLower B a))) -
      (if (tateNext a).2 ∈ E a.1 then 0 else Y a * (tateSign U E (tateNext a) *
        f (tateFlip E (tateNext a)) (tateLower B a))) := by
  simp only [tateDPPart, mul_apply_eq_comp, tateCycle, LinearMap.sub_apply, LinearMap.smul_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tateExteriorOp, tateLowerOp, LinearMap.coe_mk,
    AddHom.coe_mk, iff_false, tateNext]
  split_ifs <;> simp_all only [ite_true, ite_false, mul_zero, sub_zero, sub_self]

private theorem tateOp_eval (Z X Y : Ix → U) (S T : Finset ℕ) (f : Exts → DPs → U)
    (E : Exts) (B : DPs) (hS : ∀ i, E i ⊆ S) (hT : ∀ i, (B i).support ⊆ T) :
    tateOperator Z X Y S T f E B = ∑ i : Fin l,
      (((E i).attach.sum fun j ↦ Z (i, j.val) * (tateSign U E (i, j.val) *
        f (tateFlip E (i, j.val)) B)) +
      ((B i).support.attach.sum fun j ↦ tateDPPart X Y (i, j.val) f E B)) := by
  simp only [tateOperator, tateContraction, Finset.sum_product, LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.add_apply, Pi.add_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· + ·) ?_ ?_
  · rw [← Finset.sum_subset (hS i)]
    · rw [← Finset.sum_attach (E i)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [tateExteriorOp, LinearMap.coe_mk, AddHom.coe_mk, iff_true, j.property, ite_true]
    · intro j _ hj
      simp only [tateExteriorOp, LinearMap.coe_mk, AddHom.coe_mk, iff_true, ite_eq_right hj, mul_zero]
  · rw [← Finset.sum_subset (hT i)]
    · exact (Finset.sum_attach _ (fun j ↦ tateDPPart X Y (i, j) f E B)).symm
    · intro j _ hj
      rw [tateDPPart_eval, ite_eq_left (not_not.mp (mt Finsupp.mem_support_iff.mpr hj))]

end TateOperators

section TateEvaluation

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    {l k : ℕ}

private theorem tateOp_dp_bridge (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    (b : TateMultiBasis l (k + 1)) (i : Fin l)
    (f : ((Fin l → Finset ℕ) → (Fin l → (ℕ →₀ ℕ)) → distAlgMultiVar hw ϖ hϖ l)) (j : ℕ) (hj : j ∈ (tateB b i).support) :
    tateDPPart
        (fun a : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ a.1 a.2 ^ (residueChar v - 1))
        (fun a : Fin l × ℕ ↦ algebraMap (Localization.AtPrime w.asIdeal)
          (distAlgMultiVar hw ϖ hϖ l) (tateLambda hw ϖ hϖ a.2))
        (i, j) f (tateE b) (tateB b) =
    (-1 : ℤ) ^ tatePrev b i •
      ((if j ∈ tateE b i then 0 else
          (((-1 : ℤ) ^ ltCount (tateE b i) j) • (distAlgMultiVarGen hw ϖ hϖ i j ^ (residueChar v - 1))) *
            f (Function.update (tateE b) i (insert j (tateE b i))) (tateLower (tateB b) (i, j))) +
       (if j + 1 ∈ tateE b i then 0 else
          (-(((-1 : ℤ) ^ ltCount (tateE b i) (j + 1)) • (algebraMap (Localization.AtPrime w.asIdeal)
            (distAlgMultiVar hw ϖ hϖ l) (tateLambda hw ϖ hϖ j)))) *
            f (Function.update (tateE b) i (insert (j + 1) (tateE b i))) (tateLower (tateB b) (i, j)))) := by
  rw [tateDPPart_eval, ite_eq_right (Finsupp.mem_support_iff.mp hj)]
  simp only [tateNext, tateFlip, tateSign_eq, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  by_cases h : j ∈ tateE b i <;> by_cases h' : j + 1 ∈ tateE b i <;>
    simp only [h, h', ite_true, ite_false] <;> ring

private theorem tateOp_one_bridge (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    (b : TateMultiBasis l (k + 1)) (i : Fin l)
    {d : ℕ} (h : (b.1 i).1 = d + 1) (f : ((Fin l → Finset ℕ) → (Fin l → (ℕ →₀ ℕ)) → distAlgMultiVar hw ϖ hϖ l)) :
    let bi : TateBasis (d + 1) := ⟨(b.1 i).2.1, (b.1 i).2.2.trans h⟩
    let ev (c : TateMultiBasis l k) := f (tateE c) (tateB c)
    (-1 : ℤ) ^ tatePrev b i •
      Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (ev ∘ updateMultiBasis b i h)
        (tateOneVarDiffBasis hw ϖ hϖ i bi) =
      ((tateE b i).attach.sum fun j ↦
        distAlgMultiVarGen hw ϖ hϖ i j.val * (tateSign (distAlgMultiVar hw ϖ hϖ l) (tateE b) (i, j.val) *
        f (tateFlip (tateE b) (i, j.val)) (tateB b))) +
      ((tateB b i).support.attach.sum fun j ↦ tateDPPart
        (fun a : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ a.1 a.2 ^ (residueChar v - 1))
        (fun a : Fin l × ℕ ↦ algebraMap (Localization.AtPrime w.asIdeal)
          (distAlgMultiVar hw ϖ hϖ l) (tateLambda hw ϖ hϖ a.2))
        (i, j.val) f (tateE b) (tateB b)) := by
  let U := distAlgMultiVar hw ϖ hϖ l
  let ev (c : TateMultiBasis l k) := f (tateE c) (tateB c)
  have hev (c : TateBasis d) (a : U) :
      Finsupp.linearCombination U (ev ∘ updateMultiBasis b i h) (Finsupp.single c a) =
      a * f (Function.update (tateE b) i c.1.1) (Function.update (tateB b) i c.1.2) := by
    rw [Finsupp.linearCombination_single, smul_eq_mul, Function.comp_apply]
    dsimp only [ev]
    rw [(tateE_update b i h c).1, (tateE_update b i h c).2]
  dsimp only [tateOneVarDiffBasis]
  rw [map_add, smul_add, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl ?_
    rintro ⟨j, hj⟩ _
    dsimp only
    erw [hev, tateSign_eq]
    have hm : j ∈ tateE b i := hj
    have hu : Function.update (tateB b) i (b.1 i).2.1.2 = tateB b := Function.update_eq_self i (tateB b)
    rw [hu, tateFlip, ite_eq_left hm]
    simp only [tateE, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring
  · refine Finset.sum_congr rfl ?_
    rintro ⟨j, hj⟩ _
    rw [tateOp_dp_bridge hw ϖ hϖ b i f j hj, map_add]
    dsimp only [tateE, tateB, tateLower]
    split_ifs <;> (try erw [hev]) <;> (try erw [hev]) <;>
      simp only [map_zero, pow_zero, Algebra.smul_def, mul_one]
    all_goals
      rename_i h₁ h₂
      simp only [h₁, h₂, ite_true, ite_false]

private theorem tateOp_bridge (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    (b : TateMultiBasis l (k + 1)) (S T : Finset ℕ)
    (hS : ∀ i, tateE b i ⊆ S) (hT : ∀ i, (tateB b i).support ⊆ T)
    (f : (Fin l → Finset ℕ) → (Fin l → (ℕ →₀ ℕ)) → distAlgMultiVar hw ϖ hϖ l) :
    Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (fun c ↦ f (tateE c) (tateB c)) (tateDiffOnBasis hw ϖ hϖ b) =
      tateOperator
        (fun a : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ a.1 a.2)
        (fun a : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ a.1 a.2 ^ (residueChar v - 1))
        (fun a : Fin l × ℕ ↦ algebraMap (Localization.AtPrime w.asIdeal)
          (distAlgMultiVar hw ϖ hϖ l) (tateLambda hw ϖ hϖ a.2)) S T f (tateE b) (tateB b) := by
  let L : tateResModule hw ϖ hϖ l k →ₗ[(distAlgMultiVar hw ϖ hϖ l)] (distAlgMultiVar hw ϖ hϖ l) :=
    Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (fun c ↦ f (tateE c) (tateB c))
  suffices L (tateDiffOnBasis hw ϖ hϖ b) = tateOperator
        (fun a : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ a.1 a.2)
        (fun a : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ a.1 a.2 ^ (residueChar v - 1))
        (fun a : Fin l × ℕ ↦ algebraMap (Localization.AtPrime w.asIdeal)
          (distAlgMultiVar hw ϖ hϖ l) (tateLambda hw ϖ hϖ a.2)) S T f (tateE b) (tateB b) from this
  rw [tateOp_eval _ _ _ S T f _ _ hS hT]
  dsimp only [tateDiffOnBasis]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split
  · rename_i hd
    have hb := (b.1 i).2.2.trans hd
    have hE : tateE b i = ∅ := Finset.card_eq_zero.mp (by dsimp only [tateE]; omega)
    have hB : (tateB b i).support = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have ha := decFinsupp_sum _ hj
      dsimp only [tateB] at ha
      omega
    rw [map_zero, hE, hB]
    simp only [Finset.attach_empty, Finset.sum_empty, add_zero]
  · rename_i d hd
    erw [map_zsmul]
    exact (congrArg (((-1 : ℤ) ^ tatePrev b i) • ·)
      (Finsupp.linearCombination_mapDomain (distAlgMultiVar hw ϖ hϖ l) (v' := fun c ↦ f (tateE c) (tateB c))
        (updateMultiBasis b i hd) (tateOneVarDiffBasis hw ϖ hϖ i
          (⟨(b.1 i).2.1, (b.1 i).2.2.trans hd⟩ : TateBasis (d + 1))))).trans
            (tateOp_one_bridge hw ϖ hϖ b i hd f)

open scoped Classical in
private theorem tateOp_test (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    (c : TateMultiBasis l k) :
    ∃ f : (Fin l → Finset ℕ) → (Fin l → (ℕ →₀ ℕ)) → distAlgMultiVar hw ϖ hϖ l,
      ∀ b : TateMultiBasis l k, f (tateE b) (tateB b) = if b = c then 1 else 0 := by
  classical
  refine ⟨fun E B ↦ if E = tateE c ∧ B = tateB c then 1 else 0, fun b ↦ ?_⟩
  have he : tateE b = tateE c ∧ tateB b = tateB c ↔ b = c := by
    refine ⟨fun h ↦ ?_, by rintro rfl; exact ⟨rfl, rfl⟩⟩
    apply Subtype.ext
    funext i
    have hp : (b.1 i).2.1 = (c.1 i).2.1 := Prod.ext (congrFun h.1 i) (congrFun h.2 i)
    exact tateComponent_ext hp
  simp only [he]

private theorem tateLinearCombination_congr {R M ι : Type} [CommRing R] [AddCommGroup M]
    [Module R M] {x : ι →₀ R} {f g : ι → M} (h : ∀ i ∈ x.support, f i = g i) :
    Finsupp.linearCombination R f x = Finsupp.linearCombination R g x := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun a ha ↦ congrArg (x a • ·) (h a ha)

-- One common pair of finite cutoffs suffices for both evaluations, including every
-- successor needed for the cancellation in tateContraction_dp.
private theorem tateOp_double (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    (b : TateMultiBasis l (k + 2)) (f : ((Fin l → Finset ℕ) → (Fin l → (ℕ →₀ ℕ)) → distAlgMultiVar hw ϖ hϖ l)) :
    let d := tateDiffOnBasis hw ϖ hϖ (k := k) (l := l)
    let x := tateDiffOnBasis hw ϖ hϖ b
    Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (fun c ↦ f (tateE c) (tateB c))
      (Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) d x) = 0 := by
  let d := tateDiffOnBasis hw ϖ hϖ (k := k) (l := l)
  let x := tateDiffOnBasis hw ϖ hϖ b
  let R (a : TateMultiBasis l (k + 1)) :=
    Finset.univ.biUnion fun i ↦ tateE a i ∪ (tateB a i).support
  let T := (Finset.univ.biUnion fun i ↦ tateE b i ∪ (tateB b i).support) ∪ x.support.biUnion R
  let S := T ∪ T.image (· + 1)
  have h : T ⊆ S := Finset.subset_union_left
  let D := tateOperator
        (fun a : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ a.1 a.2)
        (fun a : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ a.1 a.2 ^ (residueChar v - 1))
        (fun a : Fin l × ℕ ↦ algebraMap (Localization.AtPrime w.asIdeal)
          (distAlgMultiVar hw ϖ hϖ l) (tateLambda hw ϖ hϖ a.2)) S T
  have hs : D * D = 0 := by
    apply tateOperator_sq _ _ _ _ _ h
    · exact fun j hj ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
    · intro a
      dsimp only [tateNext]
      rw [← pow_succ, Nat.sub_add_cancel (residueChar_prime v).one_lt.le,
        distAlgMultiVarGen_pow_p, Algebra.smul_def]
  have he (a : TateMultiBasis l (k + 1)) (ha : a ∈ x.support) :
      Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (fun c ↦ f (tateE c) (tateB c)) (d a) =
        D f (tateE a) (tateB a) := by
    have hR (i : Fin l) : tateE a i ∪ (tateB a i).support ⊆ T :=
      fun _ hj ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩⟩)
    exact tateOp_bridge hw ϖ hϖ a S T
      (fun i ↦ Finset.subset_union_left.trans ((hR i).trans h))
      (fun i ↦ Finset.subset_union_right.trans (hR i)) f
  have hR (i : Fin l) : tateE b i ∪ (tateB b i).support ⊆ T :=
    fun _ hj ↦ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)
  refine (Finsupp.linearCombination_linearCombination (distAlgMultiVar hw ϖ hϖ l)
    (fun c : TateMultiBasis l k ↦ f (tateE c) (tateB c)) d x).trans ?_
  calc
    _ = Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (fun c ↦ D f (tateE c) (tateB c)) x :=
      tateLinearCombination_congr (ι := TateMultiBasis l (k + 1))
        (R := distAlgMultiVar hw ϖ hϖ l) (x := x) he
    _ = D (D f) (tateE b) (tateB b) := tateOp_bridge hw ϖ hϖ b S T
      (fun i ↦ Finset.subset_union_left.trans ((hR i).trans h))
      (fun i ↦ Finset.subset_union_right.trans (hR i)) (D f)
    _ = 0 := by rw [← mul_apply_eq_comp, hs]; rfl

private theorem tateOp_basis_zero (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    (b : TateMultiBasis l (k + 2)) :
    Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (tateDiffOnBasis hw ϖ hϖ)
      (tateDiffOnBasis hw ϖ hϖ b) = 0 := by
  classical
  let y : TateMultiBasis l k →₀ (distAlgMultiVar hw ϖ hϖ l) :=
    Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (tateDiffOnBasis hw ϖ hϖ) (tateDiffOnBasis hw ϖ hϖ b)
  apply Finsupp.ext
  intro c
  obtain ⟨f, hf⟩ := tateOp_test hw ϖ hϖ c
  have he : Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (fun a ↦ f (tateE a) (tateB a)) y = y c := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single c]
    · rw [hf, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro a _ hne
      rw [hf, ite_eq_right hne, smul_zero]
    · intro h
      rw [Finsupp.notMem_support_iff.mp h, zero_smul]
  exact he.symm.trans (tateOp_double hw ϖ hϖ b f)

end TateEvaluation

private theorem tateResDiff_sq {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (l k : ℕ) (x : tateResModule hw ϖ hϖ l (k + 2)) :
    Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (tateDiffOnBasis hw ϖ hϖ)
      (Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (tateDiffOnBasis hw ϖ hϖ) x) = 0 := by
  let U := distAlgMultiVar hw ϖ hϖ l
  refine (Finsupp.linearCombination_linearCombination U
    (tateDiffOnBasis hw ϖ hϖ (k := k) (l := l)) (tateDiffOnBasis hw ϖ hϖ) x).trans ?_
  let d (b : TateMultiBasis l (k + 2)) : tateResModule hw ϖ hϖ l k :=
    Finsupp.linearCombination U (tateDiffOnBasis hw ϖ hϖ) (tateDiffOnBasis hw ϖ hϖ b)
  have hd : d = 0 := funext fun b ↦ tateOp_basis_zero hw ϖ hϖ b
  exact (congrArg (fun g : TateMultiBasis l (k + 2) → tateResModule hw ϖ hϖ l k ↦
    Finsupp.linearCombination U g x) hd).trans (Finsupp.linearCombination_zero_apply U x)

end TateDiffHelpers

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.12), p. 320. The `U^{(l)}`-linear differential
`d : P_{k+1} → P_k` of the Tate divided power resolution. -/
def tateResDiff {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (l k : ℕ) :
    tateResModule hw ϖ hϖ l (k + 1) →ₗ[distAlgMultiVar hw ϖ hϖ l] tateResModule hw ϖ hϖ l k :=
  Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (tateDiffOnBasis hw ϖ hϖ)

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.12), p. 320. The free Tate divided power chain
complex `P_•` of `U^{(l)}`-modules. -/
def tateResolution {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (l : ℕ) :
    ChainComplex (ModuleCat.{0} (distAlgMultiVar hw ϖ hϖ l)) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of (distAlgMultiVar hw ϖ hϖ l) (tateResModule hw ϖ hϖ l k))
    (fun k ↦ ModuleCat.ofHom (tateResDiff hw ϖ hϖ l k))
    (fun k ↦ by ext x; exact tateResDiff_sq hw ϖ hϖ l k x)

/- For exactness, work over the ground ring with the restricted monomial basis of U.
The first active coordinate pairs the basis vectors in adjacent degrees. Replacing
the lower vector of each pair with the boundary of its signed lift gives a triangular
basis change. This proves exactness in positive degrees. The augmentation calculation
in TateExactReduction handles degree zero. -/
section TateDigits

variable {l p : ℕ}

local notation "Exps" => Fin l → ℕ →₀ ℕ
local notation "Place" => Fin l × ℕ

private def tateDigits (hp : 1 < p) (n : ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range (n + 1)) (fun j ↦ n / p ^ j % p) fun j hj ↦ by
    apply Finset.mem_range.mpr
    by_contra! h
    rw [Nat.div_eq_of_lt ((Nat.lt_succ_of_le (le_refl n)).trans
      (h.trans_lt (Nat.lt_pow_self hp))), Nat.zero_mod] at hj
    exact hj rfl

private theorem tateDigits_inverse (hp : 1 < p) (d : ℕ →₀ ℕ) (hd : ∀ j, d j < p) :
    tateDigits hp (d.sum fun j r ↦ r * p ^ j) = d := by
  ext i
  let k := d.support.sup id + i + 1
  have hsub : d.support ⊆ Finset.range k := by
    intro j hj
    have hj' : j ≤ d.support.sup id := Finset.le_sup (f := id) hj
    apply Finset.mem_range.mpr
    dsimp only [k]
    omega
  rw [Finsupp.sum_of_support_subset _ hsub (fun j r ↦ r * p ^ j) (fun _ _ ↦ zero_mul _),
    tateDigits, Finsupp.onFinset_apply]
  exact div_pow_mod_sum_digits (by omega) k d hd i (by dsimp only [k]; omega)

private def tateDigitsEquiv (hp : 1 < p) (l : ℕ) :
    (Fin l → ℕ) ≃ {d : Fin l → ℕ →₀ ℕ // ∀ i j, d i j < p} where
  toFun n := ⟨fun i ↦ tateDigits hp (n i), fun _ _ ↦ Nat.mod_lt _ (by omega)⟩
  invFun d i := (d.1 i).sum fun j r ↦ r * p ^ j
  left_inv n := by
    funext i
    dsimp only [tateDigits]
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ zero_mul _)]
    exact sum_baseDigits (by omega) (n i + 1) (n i)
      ((Nat.lt_succ_self _).trans (Nat.lt_pow_self hp))
  right_inv d := Subtype.ext (funext fun i ↦ tateDigits_inverse hp (d.1 i) (d.2 i))

private def tateMonomial {U : Type} [CommRing U] (X : Fin l → ℕ → U) (d : Exps) : U :=
  ∏ i, (d i).prod fun j r ↦ X i j ^ r

private theorem tateTensor_explicit {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) (l : ℕ) :
    ∃ e : PiTensorProduct (Localization.AtPrime w.asIdeal)
        (fun _ : Fin l ↦ distAlgOneVar hw ϖ hϖ) ≃ₐ[Localization.AtPrime w.asIdeal]
          distAlgMultiVar hw ϖ hϖ l,
      ∀ d : Fin l → ℕ →₀ ℕ,
        e (PiTensorProduct.tprod (Localization.AtPrime w.asIdeal) fun i ↦
          (d i).prod fun j r ↦ distAlgOneVarGen hw ϖ hϖ j ^ r) =
            tateMonomial (distAlgMultiVarGen hw ϖ hϖ) d := by
  let V₀ := Localization.AtPrime w.asIdeal
  let U := distAlgOneVar hw ϖ hϖ
  let A := distAlgMultiVar hw ϖ hϖ l
  let T := PiTensorProduct V₀ (fun _ : Fin l ↦ U)
  let p := residueChar v
  let c := tateLambda hw ϖ hϖ
  let X := distAlgMultiVarGen hw ϖ hϖ (l := l)
  let x := distAlgOneVarGen hw ϖ hϖ
  let ι (i : Fin l) : U →ₐ[V₀] T :=
    PiTensorProduct.singleAlgHom (R := V₀) (A := fun _ : Fin l ↦ U) i
  have hto (q : Fin l × ℕ) : (ι q.1 (x q.2)) ^ p = c q.2 • ι q.1 (x (q.2 + 1)) := by
    rw [← map_pow, ← map_smul]
    exact congrArg (ι q.1) (distAlgOneVarGen_pow_p hw ϖ hϖ q.2)
  let toTensor : A →ₐ[V₀] T :=
    distPresentationLift p (fun q ↦ (q.1, q.2 + 1)) (fun q ↦ c q.2) (fun q ↦ ι q.1 (x q.2)) hto
  have hTo (i : Fin l) (j : ℕ) : toTensor (X i j) = ι i (x j) :=
    distPresentationLift_gen _ _ _ _ hto (i, j)
  let fromFactor (i : Fin l) : U →ₐ[V₀] A :=
    distPresentationLift p (· + 1) c (X i) (distAlgMultiVarGen_pow_p hw ϖ hϖ i)
  have hFrom (i : Fin l) (j : ℕ) : fromFactor i (x j) = X i j :=
    distPresentationLift_gen _ _ _ _ (distAlgMultiVarGen_pow_p hw ϖ hϖ i) j
  let m := (MultilinearMap.mkPiAlgebra V₀ (Fin l) A).compLinearMap (fun i ↦ (fromFactor i).toLinearMap)
  have hm (a : Fin l → U) : m a = ∏ i, fromFactor i (a i) := rfl
  let back : T →ₐ[V₀] A := PiTensorProduct.liftAlgHom m
    (by simp only [hm, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun a b ↦ by simp only [hm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  have hBack (i : Fin l) (a : U) : back (ι i a) = fromFactor i a := by
    change PiTensorProduct.lift m (PiTensorProduct.tprod V₀ (Pi.mulSingle i a)) = _
    rw [PiTensorProduct.lift.tprod, hm, Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, map_one]
  refine ⟨(AlgEquiv.ofAlgHom toTensor back ?_ ?_).symm, ?_⟩
  · apply PiTensorProduct.algHom_ext
    intro i
    apply polynomialQuotient_hom_ext
    intro j
    change toTensor (back (ι i (x j))) = ι i (x j)
    rw [hBack, hFrom, hTo]
  · apply polynomialQuotient_hom_ext
    rintro ⟨i, j⟩
    change back (toTensor (X i j)) = X i j
    rw [hTo, hBack, hFrom]
  · intro d
    change PiTensorProduct.lift m (PiTensorProduct.tprod V₀ _) = tateMonomial X d
    rw [PiTensorProduct.lift.tprod, hm, tateMonomial]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Finsupp.prod, map_prod, map_pow, hFrom, x]

private theorem tateDigitBasis {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) (l : ℕ) :
    ∃ b : Module.Basis {d : Fin l → ℕ →₀ ℕ // ∀ i j, d i j < residueChar v}
        (Localization.AtPrime w.asIdeal) (distAlgMultiVar hw ϖ hϖ l),
      ∀ d, b d = tateMonomial (distAlgMultiVarGen hw ϖ hϖ) d.1 := by
  let hp := (residueChar_prime v).one_lt
  obtain ⟨e, he⟩ := tateTensor_explicit hw ϖ hϖ l
  obtain ⟨hi, hs⟩ := distAlgOneVar_free_basis hw ϖ hϖ
  let b := Module.Basis.mk hi hs.ge
  let f := tateDigitsEquiv hp l
  refine ⟨((Basis.piTensorProduct (fun _ : Fin l ↦ b)).map e.toLinearEquiv).reindex f, ?_⟩
  intro d
  obtain ⟨n, rfl⟩ := f.surjective d
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
    Basis.piTensorProduct_apply, ← he]
  apply congrArg e
  apply congrArg (PiTensorProduct.tprod (Localization.AtPrime w.asIdeal))
  funext i
  have hsup (m : ℕ) : (tateDigits hp m).support ⊆ Finset.range (m + 1) := by
    rw [tateDigits]
    exact Finsupp.support_onFinset_subset
  have hsub : ((f n).1 i).support ⊆ Finset.range (n i + 1) := hsup _
  rw [Finsupp.prod_of_support_subset _ hsub (fun j r ↦ distAlgOneVarGen hw ϖ hϖ j ^ r) (fun _ _ ↦ pow_zero _)]
  exact congrFun (Module.Basis.coe_mk hi hs.ge) (n i)

private theorem tateChainBasis {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) (l k : ℕ) :
    ∃ b : Module.Basis (Σ _ : TateMultiBasis l k,
        {d : Fin l → ℕ →₀ ℕ // ∀ i j, d i j < residueChar v})
        (Localization.AtPrime w.asIdeal) (TateMultiBasis l k →₀ distAlgMultiVar hw ϖ hϖ l),
      ∀ a, b a = Finsupp.single a.1 (tateMonomial (distAlgMultiVarGen hw ϖ hϖ) a.2.1) := by
  obtain ⟨b, hb⟩ := tateDigitBasis hw ϖ hϖ l
  refine ⟨Finsupp.basis (fun _ ↦ b), fun a ↦ ?_⟩
  simp only [Finsupp.coe_basis, hb]

private def tateAtom (a : Place) (r : ℕ) : Exps :=
  Pi.single a.1 (Finsupp.single a.2 r)

private def tateLength (d : Exps) : ℕ := ∑ i, (d i).sum fun _ m ↦ m

private theorem tateAtom_length (d : Exps) (a : Place) (r : ℕ) :
    tateLength (d + tateAtom a r) = tateLength d + r := by
  simp only [tateLength, Pi.add_apply, Finsupp.sum_add_index' (h := fun _ (m : ℕ) ↦ m)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem a.1 (Finset.mem_univ _)]
  · rw [tateAtom, Pi.single_eq_same, Finsupp.sum_single_index (h := fun _ (m : ℕ) ↦ m) rfl]
  · intro i _ hi
    rw [tateAtom, Pi.single_eq_of_ne hi, Finsupp.sum_zero_index]

private theorem tateAtom_mul {U : Type} [CommRing U] (X : Fin l → ℕ → U)
    (d : Exps) (a : Place) (r : ℕ) :
    tateMonomial X (d + tateAtom a r) = tateMonomial X d * X a.1 a.2 ^ r := by
  simp only [tateMonomial, Pi.add_apply, Finsupp.prod_add_index'
    (h := fun j (r : ℕ) ↦ X _ j ^ r) (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add ..),
    Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single_of_mem a.1 (Finset.mem_univ _)]
  · rw [tateAtom, Pi.single_eq_same, Finsupp.prod_single_index
      (h := fun j (m : ℕ) ↦ X a.1 j ^ m) (pow_zero _)]
  · intro i _ hi
    rw [tateAtom, Pi.single_eq_of_ne hi, Finsupp.prod_zero_index]

private theorem tateCarry {A U : Type} [CommRing A] [CommRing U] [Algebra A U]
    (hp : 1 < p) (X : Fin l → ℕ → U) (c : ℕ → A)
    (hX : ∀ i j, X i j ^ p = c j • X i (j + 1)) (d : Exps) :
    ∃ (e : Exps) (r : A), (∀ i j, e i j < p) ∧
      tateMonomial X d = r • tateMonomial X e ∧ (d = e ∨ tateLength e < tateLength d) := by
  induction d using WellFounded.induction (measure (tateLength (l := l))).wf with
  | h d ih =>
    by_cases hd : ∀ i j, d i j < p
    · exact ⟨d, 1, hd, (one_smul _ _).symm, Or.inl rfl⟩
    push Not at hd
    obtain ⟨i, j, hij⟩ := hd
    let a : Place := (i, j)
    let rest := d - tateAtom a p
    have hrest : rest + tateAtom a p = d := by
      funext b
      rw [Pi.add_apply, show rest b = d b - tateAtom a p b from rfl]
      apply tsub_add_cancel_of_le
      by_cases h : b = i
      · subst b
        rw [tateAtom, show a.1 = i from rfl, Pi.single_eq_same]
        exact Finsupp.single_le_iff.mpr hij
      · rw [tateAtom, Pi.single_eq_of_ne h]
        exact bot_le
    let e := rest + tateAtom (i, j + 1) 1
    have hlt : tateLength e < tateLength d := by
      have hn := tateAtom_length rest a p
      rw [hrest] at hn
      dsimp only [e]
      rw [tateAtom_length]
      omega
    obtain ⟨f, r, hf, hr, he⟩ := ih e hlt
    refine ⟨f, c j * r, hf, ?_, Or.inr (lt_of_le_of_lt ?_ hlt)⟩
    · rw [mul_smul, ← hr, ← hrest]
      dsimp only [e]
      rw [tateAtom_mul, tateAtom_mul, pow_one, hX, mul_smul_comm]
    · exact he.elim (fun h ↦ h ▸ le_rfl) LT.lt.le

end TateDigits

section TateTriangular

variable {A M N P I J : Type} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

private theorem tateTriangular_basis (b : Module.Basis I A M) (r : I → ℕ) (v : I → M)
    (hv : ∀ i, v i - b i ∈ Submodule.span A (b '' {j | r j < r i})) :
    ∃ e : Module.Basis I A M, ∀ i, e i = v i := by
  classical
  have hcoord (i j : I) (h : r i ≤ r j) : b.coord j (v i) = if i = j then 1 else 0 := by
    have hker : Submodule.span A (b '' {k | r k < r i}) ≤ LinearMap.ker (b.coord j) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      have hne : k ≠ j := fun e ↦ (not_lt_of_ge h) (e ▸ (show r k < r i from hk))
      apply LinearMap.mem_ker.mpr
      rw [Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_right hne]
    have he := LinearMap.mem_ker.mp (hker (hv i))
    rw [map_sub, sub_eq_zero] at he
    rw [he, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hl : LinearIndependent A v := by
    rw [linearIndependent_iff']
    intro s f hf j hj
    by_contra hn
    let t := s.filter fun i ↦ f i ≠ 0
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image t r ⟨j, Finset.mem_filter.mpr ⟨hj, hn⟩⟩
    obtain ⟨hks, hkn⟩ := Finset.mem_filter.mp hk
    have hh := congrArg (b.coord k) hf
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem k hks] at hh
    · rw [map_smul, hcoord k k le_rfl, ite_eq_left rfl, smul_eq_mul, mul_one] at hh
      exact hkn hh
    · intro i hi hi'
      by_cases hfi : f i = 0
      · rw [hfi, zero_smul, map_zero]
      rw [map_smul, hcoord i k (hmax i (Finset.mem_filter.mpr ⟨hi, hfi⟩)), ite_eq_right hi', smul_zero]
  have hs : ⊤ ≤ Submodule.span A (Set.range v) := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    induction i using WellFounded.induction (measure r).wf with
    | h i ih =>
      have hle : Submodule.span A (b '' {j | r j < r i}) ≤ Submodule.span A (Set.range v) :=
        Submodule.span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact ih j hj)
      exact (Submodule.sub_mem_iff_right _ (Submodule.subset_span (Set.mem_range_self i))).mp
        (hle (hv i))
  exact ⟨Module.Basis.mk hl hs, fun i ↦ congrFun (Module.Basis.coe_mk hl hs) i⟩

-- u is the proposed lift of each lower vertex, and vanishes on upper vertices.
-- Replacing the lower vertices by actual boundaries is a unitriangular operation.
private theorem tateTriangular_exact (d : M →ₗ[A] N) (δ : P →ₗ[A] M)
    (hd : ∀ z, d (δ z) = 0)
    (b : Module.Basis I A N) (c : Module.Basis J A M)
    (r : I → ℕ) (s : J → ℕ) (u : I → M) (w : J → P)
    (hu : ∀ i, u i ≠ 0 → d (u i) - b i ∈ Submodule.span A (b '' {j | r j < r i}))
    (hw : ∀ j, w j ≠ 0 → δ (w j) - c j ∈ Submodule.span A (c '' {k | s k < s j}))
    (cover : ∀ j, w j = 0 → c j ∈ Submodule.span A (Set.range u)) :
    ∀ x, d x = 0 → ∃ y, δ y = x := by
  classical
  obtain ⟨e, he⟩ := tateTriangular_basis b r (fun i ↦ if u i = 0 then b i else d (u i))
    (fun i ↦ by
      split
      · rw [sub_self]; exact Submodule.zero_mem _
      · exact hu i ‹_›)
  obtain ⟨f, hf⟩ := tateTriangular_basis c s (fun j ↦ if w j = 0 then c j else δ (w j))
    (fun j ↦ by
      split
      · rw [sub_self]; exact Submodule.zero_mem _
      · exact hw j ‹_›)
  let h := e.constr A u
  have hfix : Submodule.span A (Set.range u) ≤ LinearMap.ker (h.comp d - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, sub_eq_zero]
    by_cases hi : u i = 0
    · rw [hi, map_zero, map_zero]
    rw [← (he i).trans (ite_eq_right hi), Module.Basis.constr_basis]
  have heq : δ.comp (f.constr A w) + h.comp d = LinearMap.id := by
    apply f.ext
    intro j
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
      Module.Basis.constr_basis, hf]
    split
    · rename_i hj
      rw [hj, map_zero, zero_add]
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hfix (cover j hj)))
    · rw [hd, map_zero, add_zero]
  intro x hx
  refine ⟨f.constr A w x, ?_⟩
  have hval := DFunLike.congr_fun heq x
  rwa [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero,
    add_zero, LinearMap.id_apply] at hval

end TateTriangular

section TateExactReduction

private theorem tateSmall_B {l k : ℕ} (b : TateMultiBasis l k) (hk : k ≤ 1) (i : Fin l) :
    tateB b i = 0 := by
  have h : (b.1 i).1 ≤ k := (Finset.single_le_sum
    (f := fun j ↦ (b.1 j).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans b.2.le
  have hdeg := (b.1 i).2.2
  ext j
  rw [Finsupp.zero_apply]
  by_contra hj
  have he := decFinsupp_sum _ (Finsupp.mem_support_iff.mpr hj)
  dsimp only [tateB] at he
  omega

private theorem tateZero_unique (l : ℕ) : Nonempty (Unique (TateMultiBasis l 0)) := by
  let z : TateMultiBasis l 0 := ⟨fun _ ↦ ⟨0, ⟨(∅, 0), by simp⟩⟩, by simp⟩
  refine ⟨⟨⟨z⟩, fun b ↦ ?_⟩⟩
  apply Subtype.ext
  funext i
  apply tateComponent_ext
  have h : (b.1 i).1 ≤ 0 := (Finset.single_le_sum (f := fun j ↦ (b.1 j).1)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans b.2.le
  have hd := (b.1 i).2.2
  exact Prod.ext (Finset.card_eq_zero.mp (by omega)) (tateSmall_B b (by omega) i)

private def tateUnitIndex {l : ℕ} (i : Fin l) (j : ℕ) : TateMultiBasis l 1 :=
  ⟨fun a ↦ if a = i then ⟨1, ⟨({j}, 0), by simp⟩⟩ else ⟨0, ⟨(∅, 0), by simp⟩⟩, by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro a _ ha
      simp only [ite_eq_right ha]⟩

private theorem tateAugment_eval {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l : ℕ} (b : TateMultiBasis l 1) :
    Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (fun _ : TateMultiBasis l 0 ↦ 1)
      (tateDiffOnBasis hw ϖ hϖ b) =
    ∑ i, ∑ j ∈ tateE b i, distAlgMultiVarGen hw ϖ hϖ i j *
      tateSign (distAlgMultiVar hw ϖ hϖ l) (tateE b) (i, j) := by
  let S := Finset.univ.biUnion (tateE b)
  have hS (i : Fin l) : tateE b i ⊆ S :=
    fun j hj ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩
  have hT (i : Fin l) : (tateB b i).support ⊆ ∅ := by rw [tateSmall_B b le_rfl, Finsupp.support_zero]
  refine (tateOp_bridge hw ϖ hϖ (k := 0) b S ∅ hS hT (fun _ _ ↦ 1)).trans ?_
  rw [tateOp_eval _ _ _ S ∅ _ (tateE b) (tateB b) hS hT]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hz : (tateB b i).support = ∅ := by
    rw [tateSmall_B b le_rfl i, Finsupp.support_zero]
  rw [hz]
  simp only [Finset.attach_empty, Finset.sum_empty, add_zero, mul_one]
  exact Finset.sum_attach (tateE b i) (fun j ↦ distAlgMultiVarGen hw ϖ hϖ i j *
    tateSign (distAlgMultiVar hw ϖ hϖ l) (tateE b) (i, j))

private theorem tateAugment_gen {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l : ℕ} (i : Fin l) (j : ℕ) :
    Finsupp.linearCombination (distAlgMultiVar hw ϖ hϖ l) (fun _ : TateMultiBasis l 0 ↦ 1)
      (tateDiffOnBasis hw ϖ hϖ (tateUnitIndex i j)) = distAlgMultiVarGen hw ϖ hϖ i j := by
  have hi : tateE (tateUnitIndex i j) i = {j} := by
    dsimp only [tateE, tateUnitIndex]
    erw [ite_eq_left (rfl : i = i)]
  have he (a : Fin l) (h : a ≠ i) : tateE (tateUnitIndex i j) a = ∅ := by
    dsimp only [tateE, tateUnitIndex]
    erw [ite_eq_right h]
  rw [tateAugment_eval, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [hi, Finset.sum_singleton, tateSign]
    have hsum : (∑ a ∈ Finset.univ.filter (· < i), (tateE (tateUnitIndex i j) a).card) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by rw [he _ (Finset.mem_filter.mp ha).2.ne, Finset.card_empty]
    have hf : ({j} : Finset ℕ).filter (· < j) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun a ha ↦ (Finset.mem_singleton.mp ha) ▸ lt_irrefl j
    simp [hsum, hi, ltCount, hf]
  · intro a _ h
    rw [he a h, Finset.sum_empty]

private theorem tateRange_zero {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    (l : ℕ) :
    let U := distAlgMultiVar hw ϖ hϖ l
    ∃ e : tateResModule hw ϖ hϖ l 0 ≃ₗ[U] U,
      (tateResDiff hw ϖ hϖ l 0).range.map e.toLinearMap =
        Ideal.span (Set.range fun q : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ q.1 q.2) := by
  let U := distAlgMultiVar hw ϖ hϖ l
  let := (tateZero_unique l).some
  let e : tateResModule hw ϖ hϖ l 0 ≃ₗ[U] U :=
    Finsupp.uniqueLinearEquiv U U (default : TateMultiBasis l 0)
  let d := tateDiffOnBasis hw ϖ hϖ (l := l) (k := 0)
  have he (x : TateMultiBasis l 0 →₀ U) :
      e.toLinearMap x = Finsupp.linearCombination U (fun _ ↦ 1) x := by
    rw [Finsupp.linearCombination_unique, smul_eq_mul, mul_one]
    rfl
  have hd : (tateResDiff hw ϖ hϖ l 0).range = Submodule.span U (Set.range d) :=
    Finsupp.range_linearCombination U
  refine ⟨e, ?_⟩
  rw [hd, Submodule.map_span]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    have h := (he (d b)).trans (tateAugment_eval hw ϖ hϖ b)
    rw [h]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(i, j), rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨tateUnitIndex i j, rfl⟩,
      (he _).trans (tateAugment_gen hw ϖ hϖ i j)⟩

private theorem tateResolution_exact_of_fillings {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) (l : ℕ)
    (fill : ∀ n (x : tateResModule hw ϖ hϖ l (n + 1)), tateResDiff hw ϖ hϖ l n x = 0 →
      ∃ y, tateResDiff hw ϖ hϖ l (n + 1) y = x) :
    (∀ k : ℕ, 1 ≤ k → IsZero ((tateResolution hw ϖ hϖ l).homology k)) ∧
    Nonempty ((tateResolution hw ϖ hϖ l).homology 0 ≅
      ModuleCat.of (distAlgMultiVar hw ϖ hϖ l)
        (distAlgMultiVar hw ϖ hϖ l ⧸
          Ideal.span (Set.range fun q : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ q.1 q.2))) := by
  let C := tateResolution hw ϖ hϖ l
  have hd (n : ℕ) : C.d (n + 1) n = ModuleCat.ofHom (tateResDiff hw ϖ hϖ l n) :=
    ChainComplex.of_d (fun k ↦ ModuleCat.of (distAlgMultiVar hw ϖ hϖ l)
      (tateResModule hw ϖ hϖ l k)) (fun k ↦ ModuleCat.ofHom (tateResDiff hw ϖ hϖ l k)) n
  constructor
  · rintro (_|n) hn
    · omega
    apply (C.exactAt_iff_isZero_homology (n + 1)).mp
    apply (C.exactAt_iff' (n + 2) (n + 1) n (ChainComplex.prev ℕ _) (ChainComplex.next_nat_succ _)).mpr
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    have hh : C.d (n + 1) n x = 0 := hx
    rw [hd] at hh
    obtain ⟨y, hy⟩ := fill n x hh
    refine ⟨y, ?_⟩
    suffices C.d (n + 2) (n + 1) y = x from this
    rw [hd]
    exact hy
  · obtain ⟨e, he⟩ := tateRange_zero hw ϖ hϖ l
    have hd₀ : (C.sc' 1 0 0).f.hom = tateResDiff hw ϖ hϖ l 0 :=
      congrArg ModuleCat.Hom.hom (hd 0)
    refine ⟨C.isoHomologyι₀ ≪≫ C.opcyclesIsoSc' 1 0 0 (ChainComplex.prev ℕ _) ChainComplex.next_nat_zero ≪≫
      (C.sc' 1 0 0).moduleCatOpcyclesIso ≪≫ ?_⟩
    rw [hd₀]
    exact (Submodule.Quotient.equiv _ _ e he).toModuleIso

end TateExactReduction

/- A cell packages the exterior sets and divided exponents as a basis vector in a
specified degree, giving zero outside that degree. The boundary splits at each
position into the term involving a power of X and the term involving λ. Both the
resolution and the restricted cochain calculation use this same signed formula. -/
section TateCells

variable {l k : ℕ} {U : Type} [CommRing U]
local notation "Posn" => Fin l × ℕ
local notation "Es" => Fin l → Finset ℕ
local notation "Bs" => Fin l → (ℕ →₀ ℕ)

private def tateCard (E : Es) := ∑ i, (E i).card

private def tateDeg (E : Es) (B : Bs) := tateCard E + 2 * tateLength B

private theorem tateDeg_eq (b : TateMultiBasis l k) : tateDeg (tateE b) (tateB b) = k := by
  rw [tateDeg, tateCard, tateLength, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun i _ ↦ (b.1 i).2.2).trans b.2

private def tatePack (E : Es) (B : Bs) (h : tateDeg E B = k) : TateMultiBasis l k :=
  ⟨fun i ↦ ⟨_, ⟨(E i, B i), rfl⟩⟩, by
    simpa only [tateDeg, tateCard, tateLength, Finset.sum_add_distrib, ← Finset.mul_sum] using h⟩

private theorem tatePack_eta (b : TateMultiBasis l k) :
    tatePack (tateE b) (tateB b) (tateDeg_eq b) = b :=
  Subtype.ext (funext fun _ ↦ tateComponent_ext rfl)

private theorem tateCard_flip (E : Es) (a : Posn) :
    tateCard (tateFlip E a) + (if a.2 ∈ E a.1 then 2 else 0) = tateCard E + 1 := by
  dsimp only [tateCard]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a.1),
    ← Finset.add_sum_erase _ (fun i ↦ (E i).card) (Finset.mem_univ a.1)]
  have he : ∑ i ∈ Finset.univ.erase a.1, (tateFlip E a i).card =
      ∑ i ∈ Finset.univ.erase a.1, (E i).card := by
    exact Finset.sum_congr rfl fun i hi ↦ by rw [tateFlip, Function.update_of_ne
      (Finset.ne_of_mem_erase hi)]
  rw [he, tateFlip, Function.update_self]
  split
  · have := Finset.card_erase_add_one ‹a.2 ∈ E a.1›
    omega
  · rw [Finset.card_insert_of_notMem ‹_›]
    omega

private theorem tateAtom_apply (B : Bs) (a b : Posn) (r : ℕ) :
    (B + tateAtom a r) b.1 b.2 = B b.1 b.2 + if b = a then r else 0 := by
  by_cases h : b.1 = a.1
  · simp only [Pi.add_apply, Finsupp.add_apply, tateAtom, h, Pi.single_eq_same,
      Finsupp.single_apply, Prod.ext_iff, true_and, eq_comm (a := a.2)]
  · rw [Pi.add_apply, Finsupp.add_apply, tateAtom, Pi.single_eq_of_ne h, Finsupp.zero_apply,
      ite_eq_right (fun e ↦ h (congrArg Prod.fst e))]

private theorem tateLower_add (B : Bs) (a : Posn) (h : B a.1 a.2 ≠ 0) :
    tateLower B a + tateAtom a 1 = B := by
  funext i
  ext j
  rw [tateAtom_apply _ _ (i, j), tateLower_apply _ _ (i, j)]
  split
  · rename_i he
    subst a
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)
  · exact Nat.add_zero _

private theorem tateLower_up (B : Bs) (a : Posn) :
    tateLower (B + tateAtom a 1) a = B :=
  add_right_cancel (tateLower_add _ _ (by rw [tateAtom_apply, ite_eq_left rfl]; omega))

private def tateCell (k : ℕ) (E : Es) (B : Bs) (x : U) : TateMultiBasis l k →₀ U :=
  if h : tateDeg E B = k then Finsupp.single (tatePack E B h) x else 0

private theorem tateCell_pack (b : TateMultiBasis l k) (x : U) :
    tateCell k (tateE b) (tateB b) x = Finsupp.single b x := by
  rw [tateCell, dite_eq_left (tateDeg_eq b), tatePack_eta]

private theorem tateCell_apply (E : Es) (B : Bs) (x : U) (c : TateMultiBasis l k) :
    tateCell k E B x c = x * tateCell k E B (1 : U) c := by
  classical
  rw [tateCell, tateCell]
  split
  · simp only [Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  · rw [Finsupp.zero_apply, mul_zero]

private def tateMain (p k : ℕ) (X : Fin l → ℕ → U) (E : Es) (B : Bs) (a : Posn) :
    TateMultiBasis l k →₀ U :=
  if a.2 ∈ E a.1 then tateCell k (tateFlip E a) B (X a.1 a.2)
  else if B a.1 a.2 = 0 then 0
  else tateCell k (tateFlip E a) (tateLower B a) (X a.1 a.2 ^ (p - 1))

private def tateTail (k : ℕ) (Y : Posn → U) (E : Es) (B : Bs) (a : Posn) :
    TateMultiBasis l k →₀ U :=
  if B a.1 a.2 = 0 then 0 else if a.2 + 1 ∈ E a.1 then 0
  else tateCell k (tateFlip E (tateNext a)) (tateLower B a) (Y a)

private def tateSites (E : Es) (B : Bs) :=
  Finset.univ.biUnion fun i ↦ E i ∪ (B i).support

private theorem tateBoundary {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (b : TateMultiBasis l (k + 1)) :
    let X := distAlgMultiVarGen hw ϖ hϖ (l := l)
    let Y := fun a : Posn ↦ algebraMap (Localization.AtPrime w.asIdeal)
      (distAlgMultiVar hw ϖ hϖ l) (tateLambda hw ϖ hϖ a.2)
    let E := tateE b
    let B := tateB b
    (tateDiffOnBasis hw ϖ hϖ b : TateMultiBasis l k →₀ distAlgMultiVar hw ϖ hϖ l) =
      ∑ a ∈ Finset.univ ×ˢ tateSites E B,
        (tateSign ℤ E a • tateMain (residueChar v) k X E B a -
         tateSign ℤ E (tateNext a) • tateTail k Y E B a) := by
  classical
  let U := distAlgMultiVar hw ϖ hϖ l
  let S := tateSites (tateE b) (tateB b)
  have hs (i) : tateE b i ∪ (tateB b i).support ⊆ S :=
    fun _ hj ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩
  apply Finsupp.ext
  intro c
  let f := fun E B ↦ tateCell k E B (1 : U) c
  have he (y : TateMultiBasis l k →₀ U) :
      Finsupp.linearCombination U (fun a ↦ f (tateE a) (tateB a)) y = y c := by
    simp only [f, tateCell_pack, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.single_apply]
    rw [Finset.sum_eq_single c]
    · simp
    · intro a _ h
      rw [ite_eq_right h, smul_zero]
    · intro h
      rw [Finsupp.notMem_support_iff.mp h, zero_smul]
  refine (he _).symm.trans ((tateOp_bridge hw ϖ hϖ b S S
    (fun i ↦ Finset.subset_union_left.trans (hs i))
    (fun i ↦ Finset.subset_union_right.trans (hs i)) f).trans ?_)
  simp only [tateOperator, tateContraction, LinearMap.add_apply, Pi.add_apply,
    LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, tateExteriorOp,
    LinearMap.coe_mk, AddHom.coe_mk, iff_true, tateDPPart_eval, tateMain, tateTail,
    tateNext, f, Finsupp.sub_apply, Finsupp.smul_apply, zsmul_eq_mul, tateSign,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  by_cases ht : a.2 + 1 ∈ tateE b a.1 <;> simp only [ht, ite_true, ite_false] <;>
    split_ifs <;> simp only [Finsupp.zero_apply, tateCell_apply _ _ (distAlgMultiVarGen ..),
    tateCell_apply _ _ (_ ^ _), tateCell_apply _ _ (algebraMap _ _ _)] <;> ring

end TateCells

section DigitMatching

variable {l p k : ℕ}
local notation "Ptn" => Fin l × ℕ
local notation "Es" => Fin l → Finset ℕ
local notation "Bs" => Fin l → (ℕ →₀ ℕ)
private def tateBound (p : ℕ) (d : Bs) := ∀ i j, d i j < p
local notation "Idx" k => (Σ _ : TateMultiBasis l k, Subtype (tateBound (l := l) p))

private def tateCode (a : Ptn) := Nat.pair a.1.val a.2

private theorem tateCode_inj : Function.Injective (tateCode (l := l)) := by
  intro a b h
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext (Fin.ext h₁) h₂

private def tateBefore (E : Es) (B d : Bs) (a : Ptn) :=
  ∀ b : Ptn, tateCode b < tateCode a → b.2 ∉ E b.1 ∧ B b.1 b.2 = 0 ∧ d b.1 b.2 = 0

private def tateUpper (p : ℕ) (E : Es) (B d : Bs) (a : Ptn) :=
  tateBefore E B d a ∧
  ((a.2 ∈ E a.1 ∧ d a.1 a.2 + 1 < p) ∨
   (a.2 ∉ E a.1 ∧ B a.1 a.2 ≠ 0 ∧ d a.1 a.2 = 0))

private def tateBottom (p : ℕ) (E : Es) (B d : Bs) (a : Ptn) :=
  tateBefore E B d a ∧
  ((a.2 ∉ E a.1 ∧ d a.1 a.2 ≠ 0) ∨ (a.2 ∈ E a.1 ∧ d a.1 a.2 + 1 = p))

private theorem tateBottom_unique {E : Es} {B d : Bs} {a b : Ptn}
    (h : tateBottom p E B d a) (g : tateBottom p E B d b) : a = b := by
  rcases lt_trichotomy (tateCode a) (tateCode b) with e|e|e
  · obtain ⟨he, _, hd⟩ := g.1 a e
    exact (h.2.elim (fun u ↦ u.2 hd) (fun u ↦ he u.1)).elim
  · exact tateCode_inj e
  · obtain ⟨he, _, hd⟩ := h.1 b e
    exact (g.2.elim (fun u ↦ u.2 hd) (fun u ↦ he u.1)).elim

private theorem tateUpper_excludes {E : Es} {B d : Bs} {a b : Ptn}
    (h : tateUpper p E B d a) (g : tateBottom p E B d b) : False := by
  rcases lt_trichotomy (tateCode a) (tateCode b) with e|e|e
  · obtain ⟨he, hb, _⟩ := g.1 a e
    exact h.2.elim (fun u ↦ he u.1) (fun u ↦ u.2.1 hb)
  · obtain rfl := tateCode_inj e
    rcases h.2 with ⟨he, hd⟩|⟨he, _, hd⟩ <;> rcases g.2 with ⟨hg, hg'⟩|⟨hg, hg'⟩ <;>
      first | exact he hg | exact hg he | omega
  · obtain ⟨he, _, hd⟩ := h.1 b e
    exact g.2.elim (fun u ↦ u.2 hd) (fun u ↦ he u.1)

private theorem tateActive (E : Es) (B d : Bs) (hk : tateDeg E B ≠ 0)
    (hd : ∀ i j, d i j < p) (h : ¬∃ a, tateBottom p E B d a) :
    ∃ a, tateUpper p E B d a := by
  let S := {a : Ptn | ¬ (a.2 ∉ E a.1 ∧ B a.1 a.2 = 0 ∧ d a.1 a.2 = 0)}
  have hn : S.Nonempty := by
    by_contra hem
    have he (i : Fin l) (j : ℕ) : j ∉ E i ∧ B i j = 0 ∧ d i j = 0 :=
      not_not.mp (fun H ↦ hem ⟨(i, j), H⟩)
    have hE (i : Fin l) : E i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j ↦ (he i j).1
    have hB (i : Fin l) : B i = 0 := Finsupp.ext fun j ↦ (he i j).2.1
    exact hk (by simp only [tateDeg, tateCard, tateLength, hE, hB, Finset.card_empty,
      Finsupp.sum_zero_index, Finset.sum_const_zero, mul_zero, add_zero])
  obtain ⟨a, ha, hm⟩ := (measure tateCode).wf.has_min S hn
  have hb : tateBefore E B d a := fun b hl ↦ not_not.mp (fun u ↦ hm b u hl)
  refine ⟨a, hb, ?_⟩
  by_cases he : a.2 ∈ E a.1
  · have hn : d a.1 a.2 + 1 ≠ p := fun e ↦ h ⟨a, hb, Or.inr ⟨he, e⟩⟩
    have := hd a.1 a.2
    exact Or.inl ⟨he, by omega⟩
  · have hz := not_not.mp (fun e ↦ h ⟨a, hb, Or.inl ⟨he, e⟩⟩)
    exact Or.inr ⟨he, fun e ↦ ha ⟨he, e, hz⟩, hz⟩

-- A carry or a λ term lowers this length by p − 1. At equal length the
-- extra bit in tateRank puts all upper vectors before the lower ones.
private def tateCost (p : ℕ) (E : Es) (B d : Bs) :=
  tateCard E + p * tateLength B + tateLength d

private def tateRank (i : Idx k) : ℕ := by
  classical
  exact 2 * tateCost p (tateE i.1) (tateB i.1) i.2.1 +
    if ∃ a, tateBottom p (tateE i.1) (tateB i.1) i.2.1 a then 1 else 0

private theorem tateLower_len (B : Bs) (a : Ptn) (h : B a.1 a.2 ≠ 0) :
    tateLength (tateLower B a) + 1 = tateLength B :=
  (tateAtom_length _ a 1).symm.trans (congrArg tateLength (tateLower_add B a h))

private theorem tateBefore_step (E : Es) (B d : Bs) (a b : Ptn) (r : ℕ)
    (h : tateBefore E B d a) (hab : tateCode a ≤ tateCode b) :
    tateBefore (tateFlip E b) B (d + tateAtom b r) a ∧
    tateBefore (tateFlip E b) (tateLower B b) (d + tateAtom b r) a := by
  constructor <;> intro c hc <;>
    have hn : c ≠ b := fun e ↦ (hc.trans_le hab).ne (congrArg tateCode e)
  · rw [tateFlip_mem, tateAtom_apply, ite_eq_right hn, ite_eq_right hn, add_zero]
    exact h c hc
  · rw [tateFlip_mem, tateLower_apply, tateAtom_apply, ite_eq_right hn, ite_eq_right hn,
      ite_eq_right hn, add_zero]
    exact h c hc

private theorem tateOther (E : Es) (B d : Bs) (a b : Ptn) (r : ℕ)
    (h : tateUpper p E B d a) (hne : b ≠ a) (hb : b.2 ∈ E b.1 ∨ B b.1 b.2 ≠ 0) :
    tateUpper p (tateFlip E b) B (d + tateAtom b r) a ∧
    tateUpper p (tateFlip E b) (tateLower B b) (d + tateAtom b r) a := by
  have hab : tateCode a ≤ tateCode b := le_of_not_gt fun hl ↦ by
    obtain ⟨he, hB, _⟩ := h.1 b hl
    exact hb.elim he (fun e ↦ e hB)
  obtain ⟨h₁, h₂⟩ := tateBefore_step E B d a b r h.1 hab
  refine ⟨⟨h₁, ?_⟩, ⟨h₂, ?_⟩⟩ <;>
    simp only [tateFlip_mem, tateLower_apply, tateAtom_apply, ite_eq_right hne.symm, add_zero] <;>
    exact h.2

-- At the first occupied position, the two kinds of edges are exterior removal
-- and divided-power lowering. Only their endpoints have to be restricted digits.
private def tateEdge (p : ℕ) (E : Es) (B d : Bs) (a : Ptn) (C e : Bs) :=
  (a.2 ∈ E a.1 ∧ C = B ∧ e = d + tateAtom a 1) ∨
  (a.2 ∉ E a.1 ∧ B a.1 a.2 ≠ 0 ∧ C = tateLower B a ∧ e = d + tateAtom a (p - 1))

private theorem tateStep (hp : 1 < p) (E : Es) (B d : Bs) (a : Ptn)
    (h : tateUpper p E B d a) (hd : ∀ i j, d i j < p) :
    ∃ C e, tateEdge p E B d a C e ∧ (∀ i j, e i j < p) ∧
      tateBottom p (tateFlip E a) C e a := by
  rcases h.2 with ⟨he, hr⟩|⟨he, hb, hr⟩
  · refine ⟨B, d + tateAtom a 1, Or.inl ⟨he, rfl, rfl⟩, ?_,
      (tateBefore_step E B d a a 1 h.1 le_rfl).1, Or.inl ?_⟩
    · intro i j
      rw [tateAtom_apply _ _ (i, j)]
      split
      · subst a; exact hr
      · rw [add_zero]; exact hd _ _
    · simp only [tateFlip_mem, tateAtom_apply, ite_true, he, not_true_eq_false, not_false_eq_true,
        true_and]
      omega
  · refine ⟨tateLower B a, d + tateAtom a (p - 1), Or.inr ⟨he, hb, rfl, rfl⟩, ?_,
      (tateBefore_step E B d a a (p - 1) h.1 le_rfl).2, Or.inr ?_⟩
    · intro i j
      rw [tateAtom_apply _ _ (i, j)]
      split
      · subst a; rw [hr, zero_add]; omega
      · rw [add_zero]; exact hd _ _
    · rw [tateFlip_mem, tateAtom_apply, ite_eq_left rfl, ite_eq_left rfl, hr]
      exact ⟨he, by omega⟩

private theorem tateEdge_size (hp : 1 < p) {E : Es} {B d C e : Bs} {a : Ptn}
    (h : tateEdge p E B d a C e) :
    tateDeg (tateFlip E a) C + 1 = tateDeg E B ∧
    tateCost p (tateFlip E a) C e = tateCost p E B d := by
  have hc := tateCard_flip E a
  dsimp only [tateDeg, tateCost]
  rcases h with ⟨he, rfl, rfl⟩|⟨he, hb, rfl, rfl⟩
  · rw [ite_eq_left he] at hc
    rw [tateAtom_length]
    omega
  · rw [ite_eq_right he] at hc
    rw [tateAtom_length, ← tateLower_len B a hb, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
    omega

private def tateLift {U : Type} [CommRing U] (p k : ℕ) (X : Fin l → ℕ → U)
    (E : Es) (C e : Bs) : TateMultiBasis l (k + 1) →₀ U := by
  classical
  exact if h : ∃ a, tateBottom p E C e a then
    let a := h.choose
    let B := if a.2 ∈ E a.1 then C + tateAtom a 1 else C
    let d := if a.2 ∈ E a.1 then e - tateAtom a (p - 1) else tateLower e a
    tateSign ℤ (tateFlip E a) a • tateCell (k + 1) (tateFlip E a) B (tateMonomial X d)
  else 0

private theorem tateLift_edge {U : Type} [CommRing U] (X : Fin l → ℕ → U)
    {E : Es} {B d C e : Bs} {a : Ptn}
    (h : tateEdge p E B d a C e) (hb : tateBottom p (tateFlip E a) C e a) :
    tateLift p k X (tateFlip E a) C e =
      tateSign ℤ E a • tateCell (k + 1) E B (tateMonomial X d) := by
  classical
  have hex : ∃ b, tateBottom p (tateFlip E a) C e b := ⟨a, hb⟩
  rw [tateLift, dite_eq_left hex]
  dsimp only
  rw [tateBottom_unique hex.choose_spec hb, tateFlip_twice]
  have hf : a.2 ∈ tateFlip E a a.1 ↔ a.2 ∉ E a.1 := by rw [tateFlip_mem, ite_eq_left rfl]
  rcases h with ⟨he, rfl, rfl⟩|⟨he, hB, rfl, rfl⟩
  · rw [ite_eq_right (mt hf.mp (not_not.mpr he)), ite_eq_right (mt hf.mp (not_not.mpr he)), tateLower_up]
  · rw [ite_eq_left (hf.mpr he), ite_eq_left (hf.mpr he), tateLower_add _ _ hB,
      show (d + tateAtom a (p - 1)) - tateAtom a (p - 1) = d from
        funext fun i ↦ add_tsub_cancel_right (d i) _]

private theorem tateBack (hp : 1 < p) (F : Es) (C e : Bs) (a : Ptn)
    (h : tateBottom p F C e a) (hd : ∀ i j, e i j < p) :
    ∃ B d, tateEdge p (tateFlip F a) B d a C e ∧ (∀ i j, d i j < p) ∧
      tateUpper p (tateFlip F a) B d a := by
  rcases h.2 with ⟨he, hr⟩|⟨he, hr⟩
  · have hm : a.2 ∈ tateFlip F a a.1 := by rw [tateFlip_mem, ite_eq_left rfl]; exact he
    refine ⟨C, tateLower e a, Or.inl ⟨hm, rfl, (tateLower_add e a hr).symm⟩, ?_, ?_, Or.inl ⟨hm, ?_⟩⟩
    · intro i j
      rw [tateLower_apply _ _ (i, j)]
      have := hd i j
      dsimp only
      split <;> omega
    · intro b hb
      have hn : b ≠ a := fun u ↦ hb.ne (congrArg tateCode u)
      rw [tateFlip_mem, tateLower_apply, ite_eq_right hn, ite_eq_right hn]
      exact h.1 b hb
    · rw [tateLower_apply, ite_eq_left rfl]
      have := hd a.1 a.2
      omega
  · let d := e - tateAtom a (p - 1)
    have heq : d + tateAtom a (p - 1) = e := by
      funext i
      apply tsub_add_cancel_of_le
      by_cases hi : i = a.1
      · rw [hi, tateAtom, Pi.single_eq_same]
        exact Finsupp.single_le_iff.mpr (by omega)
      · rw [tateAtom, Pi.single_eq_of_ne hi]
        exact bot_le
    have hv (b : Ptn) : d b.1 b.2 + (if b = a then p - 1 else 0) = e b.1 b.2 := by
      rw [← tateAtom_apply, heq]
    have hn : a.2 ∉ tateFlip F a a.1 := by
      rw [tateFlip_mem, ite_eq_left rfl]
      exact not_not.mpr he
    have hb : (C + tateAtom a 1) a.1 a.2 ≠ 0 := by rw [tateAtom_apply, ite_eq_left rfl]; omega
    refine ⟨C + tateAtom a 1, d, Or.inr ⟨hn, hb, (tateLower_up C a).symm, heq.symm⟩, ?_, ?_,
      Or.inr ⟨hn, hb, ?_⟩⟩
    · intro i j
      have hu := hv (i, j)
      dsimp only at hu
      have := hd i j
      omega
    · intro b hl
      have hu : b ≠ a := fun u ↦ hl.ne (congrArg tateCode u)
      have hh := hv b
      rw [ite_eq_right hu, add_zero] at hh
      rw [tateFlip_mem, tateAtom_apply, ite_eq_right hu, ite_eq_right hu, add_zero, hh]
      exact h.1 b hl
    · have hu := hv a
      rw [ite_eq_left rfl] at hu
      omega

private theorem tateSign_sq (E : Es) (a : Ptn) : tateSign ℤ E a * tateSign ℤ E a = 1 := by
  rw [← sq, tateSign, ← pow_add, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

variable {A U : Type} [CommRing A] [CommRing U] [Algebra A U]

local notation "Chains" n => TateMultiBasis l n →₀ U

private def tateVector (X : Fin l → ℕ → U) (i : Idx k) : Chains k :=
  Finsupp.single i.1 (tateMonomial X i.2.1)

private def tateLifting (X : Fin l → ℕ → U) (i : Idx k) : Chains (k + 1) :=
  tateLift p k X (tateE i.1) (tateB i.1) i.2.1

private theorem tateCover (hp : 1 < p) (X : Fin l → ℕ → U)
    (hneX : ∀ e : Bs, (∀ i j, e i j < p) → tateMonomial X e ≠ 0)
    (b : Module.Basis (Idx (k + 1)) A (Chains (k + 1))) (hb : ∀ i, b i = tateVector X i)
    (i : Idx (k + 1)) (hi : tateLifting X i = 0) :
    b i ∈ Submodule.span A (Set.range (tateLifting (p := p) (k := k) X)) := by
  classical
  let E := tateE i.1
  let B := tateB i.1
  let d := i.2.1
  have hd : tateDeg E B = k + 1 := tateDeg_eq i.1
  have hn : ¬∃ a, tateBottom p E B d a := by
    intro H
    obtain ⟨a, ha⟩ := H
    obtain ⟨C, e, he, hr, hu⟩ := tateBack hp E B d a ha i.2.2
    have hdeg : tateDeg (tateFlip E a) C = k + 1 + 1 := (tateEdge_size hp he).1.symm.trans
      (congrArg (· + 1) ((congrArg (tateDeg · B) (tateFlip_twice E a)).trans hd))
    have hbot : tateBottom p (tateFlip (tateFlip E a) a) B d a := by rw [tateFlip_twice]; exact ha
    have hz := tateLift_edge (k := k + 1) X he hbot
    rw [tateFlip_twice] at hz
    have hzero := hz.symm.trans hi
    rw [tateCell, dite_eq_left hdeg] at hzero
    have hs := congrArg (tateSign ℤ (tateFlip E a) a • ·) hzero
    rw [smul_smul, tateSign_sq, one_smul, smul_zero] at hs
    exact hneX e hr (Finsupp.single_eq_zero.mp hs)
  obtain ⟨a, ha⟩ := tateActive E B d (by omega) i.2.2 hn
  obtain ⟨C, e, he, hr, hm⟩ := tateStep hp E B d a ha i.2.2
  have hdeg : tateDeg (tateFlip E a) C = k :=
    Nat.succ.inj ((tateEdge_size hp he).1.trans hd)
  let j : Idx k := ⟨tatePack _ _ hdeg, e, hr⟩
  have hj : tateLifting X j = tateSign ℤ E a • tateVector X i := by
    refine (tateLift_edge X he hm).trans ?_
    rw [tateCell_pack]
    rfl
  rw [hb]
  have hmem := Submodule.subset_span (R := A) (Set.mem_range_self (f := tateLifting X) j)
  have h := Submodule.smul_of_tower_mem
    (Submodule.span A (Set.range (tateLifting (p := p) (k := k) X))) (tateSign ℤ E a) hmem
  rwa [hj, smul_smul, tateSign_sq, one_smul] at h

private theorem tateCell_smul (E : Es) (B : Bs) (x y : U) :
    x • tateCell k E B y = tateCell k E B (x * y) := by
  rw [tateCell, tateCell]
  split
  · rw [Finsupp.smul_single, smul_eq_mul]
  · rw [smul_zero]

private theorem tateSpan (hp : 1 < p) (X : Fin l → ℕ → U) (c : ℕ → A)
    (hX : ∀ i j, X i j ^ p = c j • X i (j + 1))
    (b : Module.Basis (Idx k) A (Chains k)) (hb : ∀ i, b i = tateVector X i)
    (n : ℕ) (E : Es) (B d : Bs)
    (h : tateCost p E B d < n ∨
      (tateCost p E B d = n ∧ ∃ a, tateUpper p E B d a)) :
    tateCell k E B (tateMonomial X d) ∈ Submodule.span A (b '' {i | tateRank i < 2 * n + 1}) := by
  classical
  rw [tateCell]
  split
  · rename_i hk
    obtain ⟨e, r, hr, he, hlt⟩ := tateCarry hp X c hX d
    let i : Idx k := ⟨tatePack _ _ hk, e, hr⟩
    have hi : tateRank i < 2 * n + 1 := by
      suffices 2 * tateCost p E B e +
          (if ∃ a, tateBottom p E B e a then 1 else 0) < 2 * n + 1 from this
      rcases hlt with rfl|hlt
      · rcases h with h|⟨h, a, ha⟩
        · split <;> omega
        · rw [ite_eq_right (by rintro ⟨b, hb'⟩; exact tateUpper_excludes ha hb')]
          omega
      · have hle := h.elim LT.lt.le (fun t ↦ t.1.le)
        dsimp only [tateCost] at hle ⊢
        split <;> omega
    rw [he, ← Finsupp.smul_single]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨i, hi, hb i⟩)
  · exact Submodule.zero_mem _

private theorem tateSpan_main (hp : 1 < p) (X : Fin l → ℕ → U) (c : ℕ → A)
    (hX : ∀ i j, X i j ^ p = c j • X i (j + 1))
    (b : Module.Basis (Idx k) A (Chains k)) (hb : ∀ i, b i = tateVector X i)
    (E : Es) (B d : Bs) (a z : Ptn) (hu : tateUpper p E B d a) (hz : z ≠ a) :
    tateMonomial X d • tateMain p k X E B z ∈
      Submodule.span A (b '' {i | tateRank i < 2 * tateCost p E B d + 1}) := by
  rw [tateMain]
  split
  · rename_i he
    rw [tateCell_smul, ← pow_one (X z.1 z.2), ← tateAtom_mul]
    have ht : tateEdge p E B d z B (d + tateAtom z 1) := Or.inl ⟨he, rfl, rfl⟩
    exact tateSpan hp X c hX b hb _ _ _ _ (Or.inr ⟨(tateEdge_size hp ht).2,
      a, (tateOther _ _ _ _ z 1 hu hz (Or.inl he)).1⟩)
  · rename_i he
    split
    · rw [smul_zero]; exact Submodule.zero_mem _
    · rename_i hB
      rw [tateCell_smul, ← tateAtom_mul]
      have ht : tateEdge p E B d z (tateLower B z) (d + tateAtom z (p - 1)) :=
        Or.inr ⟨he, hB, rfl, rfl⟩
      exact tateSpan hp X c hX b hb _ _ _ _ (Or.inr ⟨(tateEdge_size hp ht).2,
        a, (tateOther _ _ _ _ z (p - 1) hu hz (Or.inr hB)).2⟩)

private theorem tateSpan_tail (hp : 1 < p) (X : Fin l → ℕ → U) (c : ℕ → A)
    (hX : ∀ i j, X i j ^ p = c j • X i (j + 1))
    (b : Module.Basis (Idx k) A (Chains k)) (hb : ∀ i, b i = tateVector X i)
    (E : Es) (B d : Bs) (z : Ptn) :
    tateMonomial X d • tateTail k (fun a ↦ algebraMap A U (c a.2)) E B z ∈
      Submodule.span A (b '' {i | tateRank i < 2 * tateCost p E B d + 1}) := by
  rw [tateTail]
  split
  · rw [smul_zero]; exact Submodule.zero_mem _
  rename_i hz
  split
  · rw [smul_zero]; exact Submodule.zero_mem _
  rename_i he
  rw [tateCell_smul, mul_comm (tateMonomial X d), ← Algebra.smul_def]
  have hlt : tateCost p (tateFlip E (tateNext z)) (tateLower B z) d < tateCost p E B d := by
    have hc := tateCard_flip E (tateNext z)
    rw [ite_eq_right (show (tateNext z).2 ∉ E (tateNext z).1 from he), add_zero] at hc
    rw [tateCost, tateCost, hc, ← tateLower_len B z hz, Nat.mul_add, Nat.mul_one]
    omega
  have hm := tateSpan hp X c hX b hb _ _ _ _ (Or.inl hlt)
  have hcell (r : A) (x : U) : tateCell k (tateFlip E (tateNext z)) (tateLower B z) (r • x) =
      r • tateCell k (tateFlip E (tateNext z)) (tateLower B z) x := by
    rw [tateCell, tateCell]
    split
    · rw [Finsupp.smul_single]
    · rw [smul_zero]
  rw [hcell]
  exact Submodule.smul_mem _ _ hm

private theorem tatePivot (X : Fin l → ℕ → U) {E : Es} {B d C e : Bs} {a : Ptn}
    (h : tateEdge p E B d a C e) :
    tateMonomial X d • tateMain p k X E B a =
      tateCell k (tateFlip E a) C (tateMonomial X e) := by
  rcases h with ⟨he, rfl, rfl⟩|⟨he, hB, rfl, rfl⟩
  · rw [tateMain, ite_eq_left he, tateCell_smul, tateAtom_mul, pow_one]
  · rw [tateMain, ite_eq_right he, ite_eq_right hB, tateCell_smul, tateAtom_mul]

private theorem tateSum_pivot {I : Type} [DecidableEq I] {M : Type} [AddCommGroup M] [Module A M]
    (S : Submodule A M) (s : Finset I) (i : I) (hi : i ∈ s)
    (f g : I → M) (x : U) [Module U M] [SMulCommClass U ℤ M]
    (u v : I → ℤ) (hu : u i * u i = 1)
    (hf : ∀ j, j ≠ i → x • f j ∈ S) (hg : ∀ j, x • g j ∈ S) :
    u i • (x • ∑ j ∈ s, (u j • f j - v j • g j)) - x • f i ∈ S := by
  rw [Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hi, smul_sub, smul_add, smul_sub,
    smul_add, smul_comm x (u i), smul_smul, hu, one_smul, sub_right_comm, add_sub_cancel_left]
  apply S.sub_mem <;> apply S.smul_of_tower_mem <;> rw [Finset.smul_sum] <;> apply S.sum_mem <;>
    intro j hj <;> rw [smul_comm x] <;> apply S.smul_of_tower_mem
  · exact hf j (Finset.ne_of_mem_erase hj)
  · exact hg j

private theorem tateMatched_boundary (hp : 1 < p) (X : Fin l → ℕ → U) (c : ℕ → A)
    (hX : ∀ i j, X i j ^ p = c j • X i (j + 1))
    (b : Module.Basis (Idx k) A (Chains k)) (hb : ∀ i, b i = tateVector X i)
    (E : Es) (B d C e : Bs) (a : Ptn) (hu : tateUpper p E B d a)
    (he : tateEdge p E B d a C e) :
    tateSign ℤ E a • (tateMonomial X d •
      ∑ z ∈ Finset.univ ×ˢ tateSites E B,
        (tateSign ℤ E z • tateMain p k X E B z -
          tateSign ℤ E (tateNext z) • tateTail k (fun j ↦ algebraMap A U (c j.2)) E B z)) -
      tateCell k (tateFlip E a) C (tateMonomial X e) ∈
        Submodule.span A (b '' {i | tateRank i < 2 * tateCost p E B d + 1}) := by
  have ha : a ∈ Finset.univ ×ˢ tateSites E B := by
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨a.1, Finset.mem_univ _, Finset.mem_union.mpr ?_⟩⟩
    exact hu.2.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr (Finsupp.mem_support_iff.mpr h.2.1))
  rw [← tatePivot X he]
  exact tateSum_pivot _ _ a ha (tateMain p k X E B)
    (tateTail k (fun j ↦ algebraMap A U (c j.2)) E B) _ (tateSign ℤ E)
    (fun z ↦ tateSign ℤ E (tateNext z)) (tateSign_sq E a)
    (fun z hz ↦ tateSpan_main hp X c hX b hb E B d a z hu hz)
    (tateSpan_tail hp X c hX b hb E B d)

private theorem tateLift_triangular (hp : 1 < p) (X : Fin l → ℕ → U) (c : ℕ → A)
    (hX : ∀ i j, X i j ^ p = c j • X i (j + 1))
    (b : Module.Basis (Idx k) A (Chains k)) (hb : ∀ i, b i = tateVector X i)
    (D : (Chains (k + 1)) →ₗ[U] (Chains k))
    (hD : ∀ (E : Es) (B : Bs) (x : U), tateDeg E B = k + 1 →
      D (tateCell (k + 1) E B x) = x •
      ∑ z ∈ Finset.univ ×ˢ tateSites E B,
        (tateSign ℤ E z • tateMain p k X E B z -
          tateSign ℤ E (tateNext z) • tateTail k (fun j ↦ algebraMap A U (c j.2)) E B z))
    (i : Idx k) (hi : tateLifting X i ≠ 0) :
    D (tateLifting X i) - b i ∈ Submodule.span A (b '' {j | tateRank j < tateRank i}) := by
  classical
  have hex : ∃ a, tateBottom p (tateE i.1) (tateB i.1) i.2.1 a := by
    by_contra hn
    exact hi (by rw [tateLifting, tateLift, dite_eq_right hn])
  have hr : tateRank i = 2 * tateCost p (tateE i.1) (tateB i.1) i.2.1 + 1 := by
    rw [tateRank, ite_eq_left hex]
  obtain ⟨a, ha⟩ := hex
  obtain ⟨B, d, he, _, hu⟩ := tateBack hp _ _ _ a ha i.2.2
  have ht := tateEdge_size hp he
  rw [tateFlip_twice, tateDeg_eq] at ht
  have hm := tateMatched_boundary hp X c hX b hb _ _ _ _ _ _ hu he
  have hh := tateLift_edge (k := k) X he (by rw [tateFlip_twice]; exact ha)
  rw [tateFlip_twice] at hh
  rw [tateFlip_twice, tateCell_pack, ← ht.2] at hm
  rw [hr, tateLifting, hh, map_zsmul, hD _ _ _ ht.1.symm, hb]
  exact hm

end DigitMatching

section TateFillings

private theorem tateFill {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (l n : ℕ) :
    ∀ x : tateResModule hw ϖ hϖ l (n + 1), tateResDiff hw ϖ hϖ l n x = 0 →
      ∃ y, tateResDiff hw ϖ hϖ l (n + 1) y = x := by
  let A := Localization.AtPrime w.asIdeal
  let U := distAlgMultiVar hw ϖ hϖ l
  let X := distAlgMultiVarGen hw ϖ hϖ (l := l)
  let c := tateLambda hw ϖ hϖ
  let p := residueChar v
  have hp : 1 < p := (residueChar_prime v).one_lt
  let D (k : ℕ) : (TateMultiBasis l (k + 1) →₀ U) →ₗ[U] (TateMultiBasis l k →₀ U) :=
    Finsupp.linearCombination U (tateDiffOnBasis hw ϖ hϖ)
  have hD (k) (E : Fin l → Finset ℕ) (B : Fin l → ℕ →₀ ℕ) (x : U) (h : tateDeg E B = k + 1) :
      D k (tateCell (k + 1) E B x) = x •
      ∑ z ∈ Finset.univ ×ˢ tateSites E B,
        (tateSign ℤ E z • tateMain p k X E B z -
          tateSign ℤ E (tateNext z) • tateTail k (fun j ↦ algebraMap A U (c j.2)) E B z) := by
    rw [tateCell, dite_eq_left h]
    dsimp only [D]
    erw [Finsupp.linearCombination_single]
    exact congrArg (x • ·) (tateBoundary hw ϖ hϖ (tatePack E B h))
  have hx := distAlgMultiVarGen_pow_p hw ϖ hϖ (l := l)
  obtain ⟨b, hb⟩ := tateChainBasis hw ϖ hϖ l n
  obtain ⟨b', hb'⟩ := tateChainBasis hw ϖ hϖ l (n + 1)
  have hn (e : Fin l → ℕ →₀ ℕ) (he : ∀ i j, e i j < p) : tateMonomial X e ≠ 0 := by
    obtain ⟨u, hu⟩ := tateDigitBasis hw ϖ hϖ l
    exact (hu ⟨e, he⟩) ▸ u.ne_zero ⟨e, he⟩
  exact tateTriangular_exact ((D n).restrictScalars A) ((D (n + 1)).restrictScalars A)
    (tateResDiff_sq hw ϖ hϖ l n) b b' tateRank tateRank (tateLifting X) (tateLifting X)
    (tateLift_triangular hp X c hx b hb (D n) (hD n))
    (tateLift_triangular hp X c hx b' hb' (D (n + 1)) (hD (n + 1)))
    (tateCover hp X hn b' hb')

end TateFillings

/-- Paper: Complete III.4.2.3.6 (proof of Proposition III.4.2.3.3), pp. 320–321. The Tate
complex `P_•` is a free resolution of `V_0` (with trivial `X_{i,j} = 0` action) over `U^{(l)}`:
`H_k(P_•) = 0` for `k ≥ 1`, and `H_0(P_•) ≃ V_0`. -/
theorem tateResolution_exact {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (l : ℕ) :
    (∀ k : ℕ, 1 ≤ k → IsZero ((tateResolution hw ϖ hϖ l).homology k)) ∧
    Nonempty ((tateResolution hw ϖ hϖ l).homology 0 ≅
      ModuleCat.of (distAlgMultiVar hw ϖ hϖ l)
        (distAlgMultiVar hw ϖ hϖ l ⧸
          Ideal.span (Set.range fun q : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ q.1 q.2))) := by
  exact tateResolution_exact_of_fillings hw ϖ hϖ l (tateFill hw ϖ hϖ l)

/-! #### Restricted Hom complex `Hom_U^{res}(P_•, M)` `(III.4.2.3.13)` -/

/-- Submodule of restricted cochains `TateMultiBasis l k → N` tending to `0` modulo every `ϖ^r`
as the weight increases. -/
def tateRestrictedHomSubmodule {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (ϖ : Localization.AtPrime w.asIdeal) (l k : ℕ)
    (N : Type u) [AddCommGroup N] [Module (Localization.AtPrime w.asIdeal) N] :
    Submodule (Localization.AtPrime w.asIdeal) (TateMultiBasis l k → N) where
  carrier := {φ | ∀ r : ℕ, ∃ W : ℕ, ∀ b : TateMultiBasis l k,
    W ≤ tateMultiBasisWeight (residueChar v) b → ∃ n : N, φ b = (ϖ ^ r) • n}
  zero_mem' r := ⟨0, fun _ _ ↦ ⟨0, (smul_zero _).symm⟩⟩
  add_mem' {φ ψ} hφ hψ r := by
    obtain ⟨W₁, hW₁⟩ := hφ r
    obtain ⟨W₂, hW₂⟩ := hψ r
    refine ⟨max W₁ W₂, fun b hb ↦ ?_⟩
    obtain ⟨n₁, hn₁⟩ := hW₁ b (le_of_max_le_left hb)
    obtain ⟨n₂, hn₂⟩ := hW₂ b (le_of_max_le_right hb)
    exact ⟨n₁ + n₂, by rw [Pi.add_apply, hn₁, hn₂, smul_add]⟩
  smul_mem' a {φ} hφ r := by
    obtain ⟨W, hW⟩ := hφ r
    refine ⟨W, fun b hb ↦ ?_⟩
    obtain ⟨n, hn⟩ := hW b hb
    exact ⟨a • n, by rw [Pi.smul_apply, hn, smul_comm]⟩

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.13), p. 320. Degree-`k` restricted Hom module
`Hom_U^{res}(P_k, N)` over `V_0 = B_{(w)}`. Structured type with `inferInstanceAs`. -/
def tateRestrictedHom {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (ϖ : Localization.AtPrime w.asIdeal) (l k : ℕ)
    (N : Type u) [AddCommGroup N] [Module (Localization.AtPrime w.asIdeal) N] : Type u :=
  tateRestrictedHomSubmodule (v := v) (w := w) ϖ l k N

instance instAddCommGroupTateRestrictedHom {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (ϖ : Localization.AtPrime w.asIdeal) (l k : ℕ)
    (N : Type u) [AddCommGroup N] [Module (Localization.AtPrime w.asIdeal) N] :
    AddCommGroup (tateRestrictedHom (v := v) (w := w) ϖ l k N) :=
  inferInstanceAs (AddCommGroup (tateRestrictedHomSubmodule (v := v) (w := w) ϖ l k N))

instance instModuleV0TateRestrictedHom {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (ϖ : Localization.AtPrime w.asIdeal) (l k : ℕ)
    (N : Type u) [AddCommGroup N] [Module (Localization.AtPrime w.asIdeal) N] :
    Module (Localization.AtPrime w.asIdeal) (tateRestrictedHom (v := v) (w := w) ϖ l k N) :=
  inferInstanceAs (Module (Localization.AtPrime w.asIdeal)
    (tateRestrictedHomSubmodule (v := v) (w := w) ϖ l k N))

section RestrictedHomDiffHelpers

/-- Evaluate the dual of `tateResDiff` on a restricted cochain `φ : TateMultiBasis l k → N`. -/
private def tateRestrictedHomFormula {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l k : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N)
    (φ : TateMultiBasis l k → N) (b : TateMultiBasis l (k + 1)) : N :=
  (tateDiffOnBasis hw ϖ hϖ b).sum fun b' u ↦
    distAlgAction M hw ϖ hϖ conn u (φ b')

section TateRestrictionBounds

/- Below weight W both the indices and the exponents are bounded by W.
This gives a finite set of values to which quasi-nilpotence must be applied.
Each boundary term with coefficient a positive power of X_{i,j} loses at most
p^(j+1) in basis weight. The term with coefficient λ_j preserves it. -/

private theorem tateBasis_bounds {p W k : ℕ} (hp : 1 < p)
    (b : TateBasis k) (hb : tateBasisWeight p b < W) (j : ℕ) :
    b.1.2 j < W ∧ (W ≤ j → j ∉ b.1.1 ∧ b.1.2 j = 0) := by
  dsimp only [tateBasisWeight, Finsupp.sum] at hb
  have he (hj : j ∈ b.1.1) : j < W := by
    have h := Finset.single_le_sum (f := fun j ↦ p ^ j) (fun _ _ ↦ Nat.zero_le _) hj
    exact (Nat.lt_pow_self hp).trans_le (h.trans (by omega))
  by_cases hz : b.1.2 j = 0
  · exact ⟨by omega, fun hj ↦ ⟨fun h ↦ (he h).not_ge hj, hz⟩⟩
  have h := Finset.single_le_sum (f := fun i ↦ b.1.2 i * p ^ (i + 1))
    (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hz)
  have h₁ := Nat.le_mul_of_pos_left (p ^ (j + 1)) (Nat.pos_of_ne_zero hz)
  have h₂ := Nat.le_mul_of_pos_right (b.1.2 j) (pow_pos (by omega : 0 < p) (j + 1))
  have h₃ : j + 1 < p ^ (j + 1) := Nat.lt_pow_self hp
  exact ⟨by omega, fun hj ↦ by omega⟩

private theorem finite_tateWeight_lt {p : ℕ} (hp : 1 < p) (l k W : ℕ) :
    {b : TateMultiBasis l k | tateMultiBasisWeight p b < W}.Finite := by
  let S := {b : TateMultiBasis l k | tateMultiBasisWeight p b < W}
  have hb (b : S) (i : Fin l) : tateBasisWeight p (b.val.1 i).2 < W :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun j ↦ tateBasisWeight p (b.val.1 j).2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) b.property
  let code (b : S) (i : Fin l) (j : Fin W) : Prop × Fin W :=
    (j.val ∈ (b.val.1 i).2.1.1,
      ⟨(b.val.1 i).2.1.2 j.val, (tateBasis_bounds hp _ (hb b i) j.val).1⟩)
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective code ?_
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply tateComponent_ext
  apply Prod.ext
  · ext j
    by_cases hj : j < W
    · exact Iff.of_eq (congrArg Prod.fst (congrFun (congrFun h i) ⟨j, hj⟩))
    · exact iff_of_false ((tateBasis_bounds hp _ (hb a i) j).2 (le_of_not_gt hj)).1
        ((tateBasis_bounds hp _ (hb b i) j).2 (le_of_not_gt hj)).1
  · ext j
    by_cases hj : j < W
    · exact congrArg (fun z : Prop × Fin W ↦ z.2.val) (congrFun (congrFun h i) ⟨j, hj⟩)
    · exact ((tateBasis_bounds hp _ (hb a i) j).2 (le_of_not_gt hj)).2.trans
        ((tateBasis_bounds hp _ (hb b i) j).2 (le_of_not_gt hj)).2.symm

private theorem tateWeight_update (p : ℕ) {l k : ℕ} (b : TateMultiBasis l (k + 1)) (i : Fin l)
    {d : ℕ} (hd : (b.1 i).1 = d + 1) (c : TateBasis d) (a : ℕ)
    (h : tateBasisWeight p (b.1 i).2 ≤ tateBasisWeight p c + a) :
    tateMultiBasisWeight p b ≤ tateMultiBasisWeight p (updateMultiBasis b i hd c) + a := by
  dsimp only [tateMultiBasisWeight, updateMultiBasis]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ tateBasisWeight p
      (Function.update b.1 i (⟨d, c⟩ : Σ d, TateBasis d) j).2) (Finset.mem_univ i),
    Function.update_self]
  have he : (∑ j ∈ Finset.univ.erase i, tateBasisWeight p
        (Function.update b.1 i (⟨d, c⟩ : Σ d, TateBasis d) j).2) =
      ∑ j ∈ Finset.univ.erase i, tateBasisWeight p (b.1 j).2 :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he]
  dsimp only
  omega

private theorem decFinsupp_weight (p : ℕ) (B : ℕ →₀ ℕ) {j : ℕ} (hj : j ∈ B.support) :
    (decFinsupp B j).sum (fun i m ↦ m * p ^ (i + 1)) + p ^ (j + 1) =
      B.sum (fun i m ↦ m * p ^ (i + 1)) := by
  have h := B.sum_update_add j (B j - 1) (fun i m ↦ m * p ^ (i + 1))
    (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul ..)
  have he : B j * p ^ (j + 1) = (B j - 1) * p ^ (j + 1) + p ^ (j + 1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))]
  dsimp only [decFinsupp]
  omega

private theorem tateSignedSingle_mem {ι U N : Type*} [AddCommGroup U] [AddCommGroup N]
    (P : AddSubgroup N) (f : (ι →₀ U) →+ N) (c : ι) (z : ℤ) (a : U)
    (h : f (Finsupp.single c a) ∈ P) : f (Finsupp.single c (z • a)) ∈ P := by
  have he : Finsupp.single c (z • a) = z • Finsupp.single c a :=
    map_zsmul (Finsupp.singleAddHom c) z a
  rw [he, map_zsmul]
  exact P.zsmul_mem h z

private theorem tateOneVarDiffBasis_mem {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) {l d : ℕ} (i : Fin l)
    (b : TateBasis (d + 1)) {N : Type u} [AddCommGroup N] (P : AddSubgroup N)
    (f : (TateBasis d →₀ distAlgMultiVar hw ϖ hϖ l) →+ N)
    (h₀ : ∀ c a, tateBasisWeight (residueChar v) b ≤ tateBasisWeight (residueChar v) c →
      f (Finsupp.single c a) ∈ P)
    (hX : ∀ c j n, 0 < n → tateBasisWeight (residueChar v) b ≤
      tateBasisWeight (residueChar v) c + residueChar v ^ (j + 1) →
      f (Finsupp.single c (distAlgMultiVarGen hw ϖ hϖ i j ^ n)) ∈ P) :
    f (tateOneVarDiffBasis hw ϖ hϖ i b) ∈ P := by
  have hp := (residueChar_prime v).one_lt
  dsimp only [tateOneVarDiffBasis]
  rw [map_add, map_sum, map_sum]
  refine P.add_mem (P.sum_mem ?_) (P.sum_mem ?_)
  · rintro ⟨j, hj⟩ _
    dsimp only
    apply tateSignedSingle_mem
    have hx (c : TateBasis d) (h : tateBasisWeight (residueChar v) b ≤
        tateBasisWeight (residueChar v) c + residueChar v ^ (j + 1)) :
        f (Finsupp.single c (distAlgMultiVarGen hw ϖ hϖ i j)) ∈ P := by
      simpa only [pow_one] using hX c j 1 Nat.one_pos h
    apply hx
    dsimp only [tateBasisWeight]
    have he := Finset.add_sum_erase b.1.1 (fun j ↦ residueChar v ^ j) hj
    have hle : residueChar v ^ j ≤ residueChar v ^ (j + 1) :=
      Nat.pow_le_pow_right (by omega : 0 < residueChar v) (Nat.le_succ j)
    omega
  · rintro ⟨j, hj⟩ _
    have hdec := decFinsupp_weight (residueChar v) b.1.2 hj
    dsimp only
    rw [map_add]
    apply P.add_mem
    · split
      · rw [map_zero]; exact P.zero_mem
      · rename_i hjE
        apply tateSignedSingle_mem
        apply hX _ _ _ (by omega)
        dsimp only [tateBasisWeight]
        rw [Finset.sum_insert hjE]
        omega
    · split
      · rw [map_zero]; exact P.zero_mem
      · rename_i hjE
        apply h₀
        dsimp only [tateBasisWeight]
        rw [Finset.sum_insert hjE]
        omega

private theorem tateDiffOnBasis_mem {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) {l k : ℕ}
    (b : TateMultiBasis l (k + 1)) {N : Type u} [AddCommGroup N] (P : AddSubgroup N)
    (f : (TateMultiBasis l k →₀ distAlgMultiVar hw ϖ hϖ l) →+ N)
    (h₀ : ∀ c a, tateMultiBasisWeight (residueChar v) b ≤ tateMultiBasisWeight (residueChar v) c →
      f (Finsupp.single c a) ∈ P)
    (hX : ∀ c i j n, 0 < n → tateMultiBasisWeight (residueChar v) b ≤
      tateMultiBasisWeight (residueChar v) c + residueChar v ^ (j + 1) →
      f (Finsupp.single c (distAlgMultiVarGen hw ϖ hϖ i j ^ n)) ∈ P) :
    f (tateDiffOnBasis hw ϖ hϖ b) ∈ P := by
  let f' : tateResModule hw ϖ hϖ l k →+ N := f
  suffices f' (tateDiffOnBasis hw ϖ hϖ b) ∈ P from this
  dsimp only [tateDiffOnBasis]
  rw [map_sum]
  apply P.sum_mem
  intro i _
  split
  · rw [map_zero]; exact P.zero_mem
  · rename_i d hd
    erw [map_zsmul]
    refine P.zsmul_mem ?_ _
    let g := f.comp (Finsupp.mapDomain.addMonoidHom (updateMultiBasis b i hd))
    have hg (c : TateBasis d) (a : distAlgMultiVar hw ϖ hϖ l) :
        g (Finsupp.single c a) = f (Finsupp.single (updateMultiBasis b i hd c) a) :=
      congrArg f (Finsupp.mapDomain_single (f := updateMultiBasis b i hd) (a := c) (b := a))
    let bi : TateBasis (d + 1) := ⟨(b.1 i).2.1, (b.1 i).2.2.trans hd⟩
    refine tateOneVarDiffBasis_mem hw ϖ hϖ i bi P g ?_ ?_
    · intro c a hc
      rw [hg]
      apply h₀
      have h := tateWeight_update (residueChar v) b i hd c 0 (by rw [add_zero]; exact hc)
      rw [add_zero] at h
      exact h
    · intro c j n hn hc
      rw [hg]
      exact hX _ i j n hn (tateWeight_update (residueChar v) b i hd c (residueChar v ^ (j + 1)) hc)

private theorem tate_local_dvd_factorial {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    (r : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ ϖ ^ r ∣
      algebraMap (𝓞 H) (Localization.AtPrime w.asIdeal) (scalarFactorial M m) := by
  let Q := v.asIdeal.absNorm
  let m := (r + 1) * Q
  have hQ : 0 < Q := lt_trans Nat.one_pos (HeightOneSpectrum.one_lt_absNorm v)
  have hm : 1 ≤ m := Nat.mul_pos (Nat.succ_pos r) hQ
  refine ⟨m, hm, (localFactorialUnit M hw ϖ hϖ m).isUnit.dvd_mul_left.mp ?_⟩
  rw [localFactorialUnit_spec]
  apply pow_dvd_pow
  have h := Finset.single_le_sum (f := fun j ↦ m / Q ^ j) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
  have he : m / Q ^ 1 = r + 1 := by rw [pow_one]; exact Nat.mul_div_cancel _ hQ
  rw [he] at h
  exact (Nat.le_succ _).trans h

private theorem tate_exception_bound {l k p W : ℕ} (hp : 1 < p)
    (bad : TateMultiBasis l k → Set (Fin l → ℕ)) (hbad : ∀ c, (bad c).Finite) :
    ∃ T : ℕ, ∀ c, tateMultiBasisWeight p c < W → ∀ (i : Fin l) (j : ℕ),
      T ≤ p ^ j → Pi.single i (p ^ j) ∉ bad c := by
  let S := ⋃ c ∈ {c : TateMultiBasis l k | tateMultiBasisWeight p c < W}, bad c
  have hS : S.Finite := (finite_tateWeight_lt hp l k W).biUnion fun c _ ↦ hbad c
  obtain ⟨T, hT⟩ := (hS.image (fun ν ↦ ∑ i, ν i)).bddAbove
  refine ⟨T + 1, fun c hc i j hj hin ↦ ?_⟩
  have hmem : Pi.single i (p ^ j) ∈ S := Set.mem_biUnion hc hin
  have hle : ∑ a, (Pi.single i (p ^ j) : Fin l → ℕ) a ≤ T :=
    hT ⟨_, hmem, rfl⟩
  have h := Finset.single_le_sum (f := (Pi.single i (p ^ j) : Fin l → ℕ))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [Pi.single_eq_same] at h
  omega

private theorem tateDiff_decay {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l k : ℕ} {N : Type u} [AddCommGroup N] [Module (Localization.AtPrime w.asIdeal) N]
    (ρ : distAlgMultiVar hw ϖ hϖ l →ₐ[Localization.AtPrime w.asIdeal]
      Module.End (Localization.AtPrime w.asIdeal) N)
    (φ : TateMultiBasis l k → N) (r W T : ℕ)
    (hW : ∀ c, W ≤ tateMultiBasisWeight (residueChar v) c → ∃ n, φ c = ϖ ^ r • n)
    (hT : ∀ c, tateMultiBasisWeight (residueChar v) c < W → ∀ i j, T ≤ residueChar v ^ j →
      ∃ n, ρ (distAlgMultiVarGen hw ϖ hϖ i j) (φ c) = ϖ ^ r • n)
    (b : TateMultiBasis l (k + 1))
    (hb : W + T * residueChar v ≤ tateMultiBasisWeight (residueChar v) b) :
    ∃ n, (tateDiffOnBasis hw ϖ hϖ b).sum (fun c a ↦ ρ a (φ c)) = ϖ ^ r • n := by
  let U := distAlgMultiVar hw ϖ hϖ l
  let A := Localization.AtPrime w.asIdeal
  let P := (LinearMap.lsmul A N (ϖ ^ r)).range.toAddSubgroup
  let : Module U N := Module.compHom N ρ.toRingHom
  let f := (Finsupp.linearCombination U φ).toAddMonoidHom
  have he (c : TateMultiBasis l k) (a : U) : f (Finsupp.single c a) = ρ a (φ c) :=
    Finsupp.linearCombination_single U a c
  have hlarge (c : TateMultiBasis l k) (a : U) (hc : W ≤ tateMultiBasisWeight (residueChar v) c) :
      f (Finsupp.single c a) ∈ P := by
    obtain ⟨n, hn⟩ := hW c hc
    rw [he, hn, map_smul]
    exact ⟨ρ a n, rfl⟩
  suffices f (tateDiffOnBasis hw ϖ hϖ b) ∈ P by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, hn.symm⟩
  refine tateDiffOnBasis_mem hw ϖ hϖ b P f (fun c a h ↦ hlarge c a (by omega)) ?_
  intro c i j n hn hc
  by_cases h : W ≤ tateMultiBasisWeight (residueChar v) c
  · exact hlarge _ _ h
  have ht : T ≤ residueChar v ^ j := by
    rw [pow_succ] at hc
    by_contra! ht
    have := Nat.mul_le_mul_right (residueChar v) ht.le
    omega
  obtain ⟨z, hz⟩ := hT c (lt_of_not_ge h) i j ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [he, pow_succ, map_mul, mul_apply_eq_comp, hz, map_smul]
  exact ⟨_, rfl⟩

end TateRestrictionBounds

private theorem tateRestrictedHomFormula_mem {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l k : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N)
    (φ : tateRestrictedHom (v := v) (w := w) ϖ l k N) :
    tateRestrictedHomFormula M hw ϖ hϖ conn φ.val ∈
      tateRestrictedHomSubmodule (v := v) (w := w) ϖ l (k + 1) N := by
  intro r
  obtain ⟨W, hW⟩ := φ.property r
  obtain ⟨m, hm, hd⟩ := tate_local_dvd_factorial M hw ϖ hϖ r
  let bad (c : TateMultiBasis l k) :=
    {ν : Fin l → ℕ | ¬ ∃ n, conn.op ν (φ.val c) = scalarFactorial M m • n}
  obtain ⟨T, hT⟩ := tate_exception_bound (W := W) (residueChar_prime v).one_lt bad
    (fun c ↦ conn.quasiNilpotent (φ.val c) m hm)
  refine ⟨W + T * residueChar v, fun b hb ↦
    tateDiff_decay hw ϖ hϖ (distAlgAction M hw ϖ hϖ conn) φ.val r W T hW ?_ b hb⟩
  intro c hc i j hj
  obtain ⟨n, hn⟩ := not_not.mp (hT c hc i j hj)
  obtain ⟨a, ha⟩ := hd
  rw [distAlgAction_gen, hn, ← IsScalarTower.algebraMap_smul (Localization.AtPrime w.asIdeal)
    (scalarFactorial M m), ha, mul_smul, smul_comm _ (ϖ ^ r)]
  exact ⟨_, rfl⟩

private theorem tateRestrictedHomFormula_add {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l k : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N)
    (φ ψ : tateRestrictedHom (v := v) (w := w) ϖ l k N) :
    (⟨tateRestrictedHomFormula M hw ϖ hϖ conn (φ + ψ).val,
        tateRestrictedHomFormula_mem M hw ϖ hϖ conn (φ + ψ)⟩ :
        tateRestrictedHom (v := v) (w := w) ϖ l (k + 1) N) =
      ⟨tateRestrictedHomFormula M hw ϖ hϖ conn φ.val,
        tateRestrictedHomFormula_mem M hw ϖ hϖ conn φ⟩ +
      ⟨tateRestrictedHomFormula M hw ϖ hϖ conn ψ.val,
        tateRestrictedHomFormula_mem M hw ϖ hϖ conn ψ⟩ := by
  apply Subtype.ext
  funext b
  change tateRestrictedHomFormula M hw ϖ hϖ conn (fun x ↦ φ.val x + ψ.val x) b =
    tateRestrictedHomFormula M hw ϖ hϖ conn φ.val b +
      tateRestrictedHomFormula M hw ϖ hϖ conn ψ.val b
  simp only [tateRestrictedHomFormula, Finsupp.sum, map_add, Finset.sum_add_distrib]

private theorem tateRestrictedHomFormula_smul {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l k : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N) (a : Localization.AtPrime w.asIdeal)
    (φ : tateRestrictedHom (v := v) (w := w) ϖ l k N) :
    (⟨tateRestrictedHomFormula M hw ϖ hϖ conn (a • φ).val,
        tateRestrictedHomFormula_mem M hw ϖ hϖ conn (a • φ)⟩ :
        tateRestrictedHom (v := v) (w := w) ϖ l (k + 1) N) =
      (RingHom.id _ a) • ⟨tateRestrictedHomFormula M hw ϖ hϖ conn φ.val,
        tateRestrictedHomFormula_mem M hw ϖ hϖ conn φ⟩ := by
  apply Subtype.ext
  funext b
  change tateRestrictedHomFormula M hw ϖ hϖ conn (fun x ↦ a • φ.val x) b =
    a • tateRestrictedHomFormula M hw ϖ hϖ conn φ.val b
  simp only [tateRestrictedHomFormula, Finsupp.sum, map_smul, Finset.smul_sum]

private theorem tateRestrictedHomFormula_sq {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l k : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N)
    (φ : tateRestrictedHom (v := v) (w := w) ϖ l k N) (b : TateMultiBasis l (k + 2)) :
    tateRestrictedHomFormula M hw ϖ hϖ conn
      (tateRestrictedHomFormula M hw ϖ hϖ conn φ.val) b = 0 := by
  let U := distAlgMultiVar hw ϖ hϖ l
  let ρ := distAlgAction M hw ϖ hϖ conn
  let : Module U N := Module.compHom N ρ.toRingHom
  let d (m : ℕ) := tateDiffOnBasis hw ϖ hϖ (l := l) (k := m)
  have hzero : Finsupp.linearCombination U (d k) (d (k + 1) b) = 0 := by
    have h := tateResDiff_sq hw ϖ hϖ l k
      (Finsupp.single b (1 : U) : tateResModule hw ϖ hϖ l (k + 2))
    simpa only [Finsupp.linearCombination_single, one_smul] using h
  have h : Finsupp.linearCombination U φ.val (Finsupp.linearCombination U (d k) (d (k + 1) b)) =
      tateRestrictedHomFormula M hw ϖ hϖ conn
        (tateRestrictedHomFormula M hw ϖ hϖ conn φ.val) b :=
    Finsupp.linearCombination_linearCombination U φ.val (d k) (d (k + 1) b)
  rw [← h, hzero]
  exact (Finsupp.linearCombination U φ.val).map_zero

end RestrictedHomDiffHelpers

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.13), p. 320. Differential on the restricted Hom
complex `Hom_U^{res}(P_•, N)`. -/
def tateRestrictedHomDiff {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N) (k : ℕ) :
    tateRestrictedHom (v := v) (w := w) ϖ l k N →ₗ[Localization.AtPrime w.asIdeal]
      tateRestrictedHom (v := v) (w := w) ϖ l (k + 1) N where
  toFun φ := ⟨tateRestrictedHomFormula M hw ϖ hϖ conn φ.val,
    tateRestrictedHomFormula_mem M hw ϖ hϖ conn φ⟩
  map_add' := tateRestrictedHomFormula_add M hw ϖ hϖ conn
  map_smul' := tateRestrictedHomFormula_smul M hw ϖ hϖ conn

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.13), p. 320. The smaller restricted Hom cochain
complex `Hom_U^{res}(P_•, N)` over `V_0 = B_{(w)}`. -/
def tateRestrictedHomComplex {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N) :
    CochainComplex (ModuleCat.{u} (Localization.AtPrime w.asIdeal)) ℕ :=
  CochainComplex.of
    (fun k ↦ ModuleCat.of (Localization.AtPrime w.asIdeal)
      (tateRestrictedHom (v := v) (w := w) ϖ l k N))
    (fun k ↦ ModuleCat.ofHom (tateRestrictedHomDiff M hw ϖ hϖ conn k))
    (fun k ↦ by
      ext φ
      exact Subtype.ext (funext fun b ↦ tateRestrictedHomFormula_sq M hw ϖ hϖ conn φ b))

section OneVariableDifferentials

/-- Regard a basis element in one direction as a basis element of the one-fold tensor. -/
def TateBasis.inOneDirection {k : ℕ} (b : TateBasis k) : TateMultiBasis 1 k :=
  ⟨fun _ ↦ ⟨k, b⟩, Fin.sum_univ_one _⟩

/-- Evaluate a restricted cochain on a basis element. -/
def tateRestrictedHomCoeff {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    {ϖ : Localization.AtPrime w.asIdeal} {l k : ℕ} {N : Type u}
    [AddCommGroup N] [Module (Localization.AtPrime w.asIdeal) N]
    (φ : tateRestrictedHom (v := v) (w := w) ϖ l k N) (b : TateMultiBasis l k) : N :=
  φ.val b

variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (ϖ : Localization.AtPrime w.asIdeal)
variable {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
  [Algebra (Localization.AtPrime w.asIdeal) R]
  [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
  [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
  [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
  [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
variable {f₀ : MvPolynomial (Fin 1) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
  {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
  (conn : RamifiedConnectionOperators M t N)

local notation "ev" => tateRestrictedHomCoeff (v := v) (w := w) (ϖ := ϖ)
local notation "eGen" j => TateBasis.inOneDirection (k := 1) ⟨({j}, 0), by simp⟩

section OneDirectionBasis

private theorem tateDiffOnBasis_inOneDirection
    (hw : w.asIdeal.LiesOver v.asIdeal) (hϖ : Irreducible ϖ)
    {k : ℕ} (b : TateBasis (k + 1)) :
    tateDiffOnBasis hw ϖ hϖ b.inOneDirection =
      (tateOneVarDiffBasis hw ϖ hϖ (0 : Fin 1) b).mapDomain TateBasis.inOneDirection := by
  have hempty : (Finset.univ.filter fun i : Fin 1 ↦ i < 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ ↦ not_lt_of_ge (Fin.zero_le i)
  have hupdate (c : TateBasis k) :
      updateMultiBasis b.inOneDirection (0 : Fin 1) rfl c = c.inOneDirection := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact Function.update_self (β := fun _ : Fin 1 ↦ Σ d : ℕ, TateBasis d)
      (0 : Fin 1) ⟨k, c⟩ (fun _ ↦ ⟨k + 1, b⟩)
  simp only [tateDiffOnBasis, Fin.sum_univ_one]
  dsimp only [TateBasis.inOneDirection]
  simp only [hempty, Finset.sum_empty, pow_zero, one_smul]
  exact congrArg (fun f : TateBasis k → TateMultiBasis 1 k ↦
    (tateOneVarDiffBasis hw ϖ hϖ (0 : Fin 1) b).mapDomain f) (funext hupdate)

private theorem tateAttachSingleton {α : Type*} [DecidableEq α] (j : α) :
    ({j} : Finset α).attach = {⟨j, Finset.mem_singleton_self j⟩} := by
  ext ⟨i, hi⟩
  simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.ext_iff, true_iff]
  exact Finset.mem_singleton.mp hi

private theorem tateOneVarDiffBasis_exteriorSingleton
    (hw : w.asIdeal.LiesOver v.asIdeal) (hϖ : Irreducible ϖ) (j : ℕ) :
    tateOneVarDiffBasis hw ϖ hϖ (0 : Fin 1) (k := 0) ⟨({j}, 0), by simp⟩ =
      Finsupp.single (⟨(∅, 0), by simp⟩ : TateBasis 0) (distAlgMultiVarGen hw ϖ hϖ (0 : Fin 1) j) := by
  have hnone : (({j} : Finset ℕ).filter (· < j)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i hi ↦ (Finset.mem_singleton.mp hi) ▸ lt_irrefl j
  simp only [tateOneVarDiffBasis, tateAttachSingleton, Finset.sum_singleton, Finsupp.support_zero,
    Finset.attach_empty, Finset.sum_empty, add_zero, Finset.erase_singleton, ltCount, hnone,
    Finset.card_empty, pow_zero, one_smul]
  rfl

section ExteriorPair

private theorem tateOneVarDiffBasis_exteriorPair
    (hw : w.asIdeal.LiesOver v.asIdeal) (hϖ : Irreducible ϖ)
    (i j : ℕ) (hij : i < j) :
    let X := distAlgMultiVarGen hw ϖ hϖ (0 : Fin 1)
    let e (j : ℕ) : TateBasis 1 := ⟨({j}, 0), by simp⟩
    tateOneVarDiffBasis hw ϖ hϖ (0 : Fin 1) (k := 1) ⟨({i, j}, 0), by simp [hij.ne]⟩ =
      Finsupp.single (e j) (X i) + Finsupp.single (e i) (-X j) := by
  let X := distAlgMultiVarGen hw ϖ hϖ (0 : Fin 1)
  let e (j : ℕ) : TateBasis 1 := ⟨({j}, 0), by simp⟩
  let b : TateBasis 2 := ⟨({i, j}, 0), by simp [hij.ne]⟩
  let I : Finset ℕ := {i, j}
  let ii : {x // x ∈ I} := ⟨i, Finset.mem_insert_self i {j}⟩
  let jj : {x // x ∈ I} := ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  have hattach : I.attach = {ii, jj} := by
    ext ⟨x, hx⟩
    simp only [ii, jj, Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      true_iff]
    exact (Finset.mem_insert.mp hx).imp id Finset.mem_singleton.mp
  have hne : ii ∉ ({jj} : Finset {x // x ∈ I}) := by
    simpa only [ii, jj, Finset.mem_singleton, Subtype.ext_iff] using hij.ne
  have hi₀ : I.filter (· < i) = ∅ := by
    ext x
    simp only [I, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false]
    omega
  have hj₁ : I.filter (· < j) = {i} := by
    ext x
    simp only [I, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hiErase : I.erase i = {j} := by
    ext x
    simp only [I, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hjErase : I.erase j = {i} := by
    ext x
    simp only [I, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hOne : tateOneVarDiffBasis hw ϖ hϖ (0 : Fin 1) b =
      Finsupp.single (e j) (X i) + Finsupp.single (e i) (-X j) := by
    change tateOneVarDiffBasis hw ϖ hϖ (0 : Fin 1) (⟨(I, 0), b.2⟩ : TateBasis 2) = _
    simp only [tateOneVarDiffBasis, hattach, Finset.sum_insert hne, Finset.sum_singleton, ii, jj,
      Finsupp.support_zero, Finset.attach_empty, Finset.sum_empty, add_zero, ltCount, hi₀, hj₁,
      hiErase, hjErase, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one, one_smul,
      neg_one_zsmul]
    rfl
  exact hOne

end ExteriorPair

end OneDirectionBasis

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.13), p. 320. The first restricted Hom
differential has coefficient `X_j m` on the exterior generator `e_j`. -/
theorem tateRestrictedHomDiff_deg0
    (hw : w.asIdeal.LiesOver v.asIdeal) (hϖ : Irreducible ϖ)
    (u : tateRestrictedHom (v := v) (w := w) ϖ 1 0 N) (j : ℕ) :
    let A := distAlgAction M hw ϖ hϖ conn
    let X := distAlgMultiVarGen hw ϖ hϖ (0 : Fin 1)
    ev (tateRestrictedHomDiff M hw ϖ hϖ conn 0 u) (eGen j) =
      A (X j) (ev u (TateBasis.inOneDirection (k := 0) ⟨(∅, 0), by simp⟩)) := by
  let A := distAlgAction M hw ϖ hϖ conn
  let zeroBasis := TateBasis.inOneDirection (k := 0) ⟨(∅, 0), by simp⟩
  let b : TateBasis 1 := ⟨({j}, 0), by simp⟩
  let X := distAlgMultiVarGen hw ϖ hϖ (0 : Fin 1)
  change (tateDiffOnBasis hw ϖ hϖ b.inOneDirection).sum (fun c a ↦ A a (u.val c)) =
    A (X j) (u.val zeroBasis)
  have h := (tateDiffOnBasis_inOneDirection ϖ hw hϖ b).trans
    ((congrArg (Finsupp.mapDomain TateBasis.inOneDirection)
      (tateOneVarDiffBasis_exteriorSingleton ϖ hw hϖ j)).trans Finsupp.mapDomain_single)
  calc
    _ = (Finsupp.single zeroBasis (X j)).sum (fun c a ↦ A a (u.val c)) :=
      congrArg (fun z ↦ z.sum (fun c a ↦ A a (u.val c))) h
    _ = _ := Finsupp.sum_single_index (by simp only [map_zero, LinearMap.zero_apply])

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.13), p. 320. The exterior coefficients
of the next differential are `X_i m_j - X_j m_i` for `i < j`. -/
theorem tateRestrictedHomDiff_deg1_exterior
    (hw : w.asIdeal.LiesOver v.asIdeal) (hϖ : Irreducible ϖ)
    (u : tateRestrictedHom (v := v) (w := w) ϖ 1 1 N) (i j : ℕ) (hij : i < j) :
    let A := distAlgAction M hw ϖ hϖ conn
    let X := distAlgMultiVarGen hw ϖ hϖ (0 : Fin 1)
    ev (tateRestrictedHomDiff M hw ϖ hϖ conn 1 u)
        (TateBasis.inOneDirection (k := 2) ⟨({i, j}, 0), by simp [ne_of_lt hij]⟩) =
      A (X i) (ev u (eGen j)) - A (X j) (ev u (eGen i)) := by
  let A := distAlgAction M hw ϖ hϖ conn
  let X := distAlgMultiVarGen hw ϖ hϖ (0 : Fin 1)
  let e (j : ℕ) : TateBasis 1 := ⟨({j}, 0), by simp⟩
  let b : TateBasis 2 := ⟨({i, j}, 0), by simp [hij.ne]⟩
  have hOne := tateOneVarDiffBasis_exteriorPair ϖ hw hϖ i j hij
  change (tateDiffOnBasis hw ϖ hϖ b.inOneDirection).sum (fun c a ↦ A a (u.val c)) =
    A (X i) (u.val (e j).inOneDirection) - A (X j) (u.val (e i).inOneDirection)
  have h := (tateDiffOnBasis_inOneDirection ϖ hw hϖ b).trans
    (congrArg (Finsupp.mapDomain TateBasis.inOneDirection) hOne)
  have hMap : Finsupp.mapDomain TateBasis.inOneDirection
      (Finsupp.single (e j) (X i) + Finsupp.single (e i) (-X j)) =
      Finsupp.single (e j).inOneDirection (X i) + Finsupp.single (e i).inOneDirection (-X j) := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  calc
    _ = (Finsupp.single (e j).inOneDirection (X i) +
          Finsupp.single (e i).inOneDirection (-X j)).sum (fun c a ↦ A a (u.val c)) :=
      congrArg (fun z : tateResModule hw ϖ hϖ 1 1 ↦
        Finsupp.sum z (fun c a ↦ A a (u.val c))) (h.trans hMap)
    _ = _ := by
      have hA0 (c : TateMultiBasis 1 1) : A 0 (u.val c) = 0 := by
        simp only [map_zero, LinearMap.zero_apply]
      rw [Finsupp.sum_add_index' hA0
        (fun c a a' ↦ by simp only [map_add, LinearMap.add_apply])]
      simp only [Finsupp.sum_single_index (h := fun c a ↦ A a (u.val c)) (hA0 _),
        map_neg, LinearMap.neg_apply, sub_eq_add_neg]

/-- Paper: Complete III.4.2.3.6, (III.4.2.3.13), p. 320. The divided-generator
coefficients of the second differential are `X_j^(p-1) m_j - λ_j m_{j+1}`. -/
theorem tateRestrictedHomDiff_deg1_divided
    (hw : w.asIdeal.LiesOver v.asIdeal) (hϖ : Irreducible ϖ)
    (u : tateRestrictedHom (v := v) (w := w) ϖ 1 1 N) (j : ℕ) :
    let A := distAlgAction M hw ϖ hϖ conn
    let X := distAlgMultiVarGen hw ϖ hϖ (0 : Fin 1)
    ev (tateRestrictedHomDiff M hw ϖ hϖ conn 1 u)
        (TateBasis.inOneDirection (k := 2) ⟨(∅, Finsupp.single j 1), by simp⟩) =
      A (X j ^ (residueChar v - 1)) (ev u (eGen j)) -
        tateLambda hw ϖ hϖ j • ev u (eGen (j + 1)) := by
  let U := distAlgMultiVar hw ϖ hϖ 1
  let A := distAlgAction M hw ϖ hϖ conn
  let X := distAlgMultiVarGen hw ϖ hϖ (0 : Fin 1)
  let e (i : ℕ) : TateBasis 1 := ⟨({i}, 0), by simp⟩
  let B : ℕ →₀ ℕ := Finsupp.single j 1
  let b : TateBasis 2 := ⟨(∅, B), by simp [B]⟩
  let c := tateLambda hw ϖ hϖ j
  let a := X j ^ (residueChar v - 1)
  let z : U := -(c • 1)
  have hsupport : B.support = {j} := Finsupp.support_single j one_ne_zero
  have hj : j ∈ B.support := hsupport.symm ▸ Finset.mem_singleton_self j
  have hattach : B.support.attach = {⟨j, hj⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.ext_iff, true_iff]
    exact Finset.mem_singleton.mp (hsupport ▸ hi)
  have hdec : decFinsupp B j = 0 := by
    simp only [decFinsupp, B, Finsupp.single_eq_same, Nat.sub_self, ← Finsupp.erase_eq_update_zero,
      Finsupp.erase_single]
  have hOne : tateOneVarDiffBasis hw ϖ hϖ (0 : Fin 1) b =
      Finsupp.single (e j) a + Finsupp.single (e (j + 1)) z := by
    change tateOneVarDiffBasis hw ϖ hϖ (0 : Fin 1) (⟨(∅, B), b.2⟩ : TateBasis 2) = _
    simp only [tateOneVarDiffBasis, Finset.attach_empty, Finset.sum_empty, zero_add, hattach,
      Finset.sum_singleton, Finset.notMem_empty, dite_false, hdec, Finset.insert_empty,
      ltCount, Finset.filter_empty, Finset.card_empty, pow_zero, one_smul]
    rfl
  let eval (b : TateMultiBasis 1 1) (x : U) : N := A x (u.val b)
  have hevalZero (b : TateMultiBasis 1 1) : eval b 0 = 0 := by
    simp only [eval, map_zero, LinearMap.zero_apply]
  have hevalAdd (b : TateMultiBasis 1 1) (x y : U) : eval b (x + y) = eval b x + eval b y := by
    simp only [eval, map_add, LinearMap.add_apply]
  change (tateDiffOnBasis hw ϖ hϖ b.inOneDirection).sum eval =
    eval (e j).inOneDirection a - c • u.val (e (j + 1)).inOneDirection
  have h := (tateDiffOnBasis_inOneDirection ϖ hw hϖ b).trans
    (congrArg (Finsupp.mapDomain TateBasis.inOneDirection) hOne)
  have hMap : Finsupp.mapDomain TateBasis.inOneDirection
      (Finsupp.single (e j) a + Finsupp.single (e (j + 1)) z) =
      Finsupp.single (e j).inOneDirection a + Finsupp.single (e (j + 1)).inOneDirection z := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  calc
    _ = (Finsupp.single (e j).inOneDirection a + Finsupp.single (e (j + 1)).inOneDirection z).sum
        eval := congrArg (fun d : tateResModule hw ϖ hϖ 1 1 ↦ Finsupp.sum d eval) (h.trans hMap)
    _ = _ := by
      rw [Finsupp.sum_add_index' hevalZero hevalAdd,
        Finsupp.sum_single_index (hevalZero (e j).inOneDirection),
        Finsupp.sum_single_index (hevalZero (e (j + 1)).inOneDirection)]
      simp only [eval, z, map_neg, map_one, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
        one_apply_eq_self, sub_eq_add_neg]

end OneVariableDifferentials

/-! #### Framed de Rham complex with connection and Proposition III.4.2.3.3 -/

section FramedDeRhamHelpers

/-- Sign exponent `|{j ∈ I | j < i}|` for exterior differentiation in an étale frame. -/
private def frameLtCount {l : ℕ} (I : Finset (Fin l)) (i : Fin l) : ℕ :=
  (I.filter (· < i)).card

private theorem framedDeRhamDiff_v0_linear {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) {w : HeightOneSpectrum (𝓞 H)} {l : ℕ} {R : Type} {N : Type u} [CommRing R]
    [Algebra (𝓞 H) R] [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N) (i : Fin l)
    (a : Localization.AtPrime w.asIdeal) (m : N) :
    conn.op (Pi.single i 1) (a • m) = a • conn.op (Pi.single i 1) m := by
  let D := (conn.op (Pi.single i 1)).extendScalarsOfIsLocalization w.asIdeal.primeCompl
    (Localization.AtPrime w.asIdeal)
  exact D.map_smul a m

private def framedDeRhamDiff {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {w : HeightOneSpectrum (𝓞 H)} {l : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N) (k : ℕ) :
    ({I : Finset (Fin l) // I.card = k} → N) →ₗ[Localization.AtPrime w.asIdeal]
      ({I : Finset (Fin l) // I.card = k + 1} → N) where
  toFun ω I :=
    I.1.attach.sum fun ⟨i, hi⟩ ↦
      ((-1 : ℤ) ^ frameLtCount I.1 i) •
        conn.op (Pi.single i 1)
          (ω ⟨I.1.erase i, by have := Finset.card_erase_add_one hi; have := I.2; omega⟩)
  map_add' ω₁ ω₂ := funext fun I ↦ by
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a ω := funext fun I ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
    rw [framedDeRhamDiff_v0_linear M conn i a, smul_comm]

section FrameSigns

private theorem frameEraseSign_cancel {l : ℕ} (I : Finset (Fin l)) {i j : Fin l}
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    ((-1 : ℤ) ^ frameLtCount I i) * (-1) ^ frameLtCount (I.erase i) j +
      ((-1 : ℤ) ^ frameLtCount I j) * (-1) ^ frameLtCount (I.erase j) i = 0 := by
  have hlt {a b : Fin l} (ha : a ∈ I) (hab : a < b) :
      ((-1 : ℤ) ^ frameLtCount I a) * (-1) ^ frameLtCount (I.erase a) b +
        ((-1 : ℤ) ^ frameLtCount I b) * (-1) ^ frameLtCount (I.erase b) a = 0 := by
    have h₁ : frameLtCount (I.erase a) b + 1 = frameLtCount I b := by
      simp only [frameLtCount, Finset.filter_erase]
      exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨ha, hab⟩)
    have h₂ : frameLtCount (I.erase b) a = frameLtCount I a := by
      simp only [frameLtCount, Finset.filter_erase]
      have hb : b ∉ I.filter (· < a) := fun h ↦ (not_lt_of_ge hab.le) (Finset.mem_filter.mp h).2
      rw [Finset.erase_eq_of_notMem hb]
    rw [← pow_add, ← pow_add, h₂,
      show frameLtCount I b + frameLtCount I a =
        (frameLtCount I a + frameLtCount (I.erase a) b) + 1 by omega,
      pow_succ, mul_neg_one, add_neg_cancel]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt hi h
  · rw [add_comm]
    exact hlt hj h

end FrameSigns

private theorem framedDeRhamDiff_sq {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) {w : HeightOneSpectrum (𝓞 H)} {l : ℕ} {R : Type} {N : Type u} [CommRing R]
    [Algebra (𝓞 H) R] [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N) (k : ℕ)
    (ω : {I : Finset (Fin l) // I.card = k} → N) :
    framedDeRhamDiff M (w := w) conn (k + 1) (framedDeRhamDiff M (w := w) conn k ω) = 0 := by
  classical
  funext I
  let S := I.1
  let P := Σ i : {i // i ∈ S}, {j // j ∈ S.erase i.1}
  let swap (q : P) : P := ⟨⟨q.2.1, Finset.mem_of_mem_erase q.2.2⟩,
    ⟨q.1.1, Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase q.2.2).symm, q.1.2⟩⟩⟩
  let remaining (q : P) : {I : Finset (Fin l) // I.card = k} :=
    ⟨(S.erase q.1.1).erase q.2.1, by
      have h₁ := Finset.card_erase_add_one q.1.2
      have h₂ := Finset.card_erase_add_one q.2.2
      have hI : S.card = k + 2 := I.2
      omega⟩
  let sgn (q : P) : ℤ :=
    (-1) ^ frameLtCount S q.1.1 * (-1) ^ frameLtCount (S.erase q.1.1) q.2.1
  let D (i : Fin l) := conn.op (Pi.single i 1)
  let value (q : P) : N := sgn q • D q.1.1 (D q.2.1 (ω (remaining q)))
  have hcomm (i j : Fin l) (x : N) : D i (D j x) = D j (D i x) := by
    dsimp only [D]
    rw [conn.comp, conn.comp, add_comm (Pi.single j 1) (Pi.single i 1)]
    congr 1
    exact Finset.prod_congr rfl fun a _ ↦ tateAddCoeff_comm M _ _
  simp only [framedDeRhamDiff, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul,
    Finset.smul_sum, smul_smul, Pi.zero_apply]
  change (∑ i ∈ S.attach, ∑ j ∈ (S.erase i.1).attach, value ⟨i, j⟩) = 0
  rw [Finset.sum_sigma']
  refine Finset.sum_ninvolution swap (fun q ↦ ?_) (fun q _ h ↦ ?_) (fun q ↦ ?_) (fun q ↦ ?_)
  · have hr : remaining (swap q) = remaining q := Subtype.ext Finset.erase_right_comm
    rw [show value (swap q) = sgn (swap q) • D q.2.1 (D q.1.1 (ω (remaining q))) by
      dsimp only [value]
      rw [hr], hcomm q.2.1 q.1.1]
    change sgn q • D q.1.1 (D q.2.1 (ω (remaining q))) +
      sgn (swap q) • D q.1.1 (D q.2.1 (ω (remaining q))) = 0
    rw [← add_smul, show sgn q + sgn (swap q) = 0 from frameEraseSign_cancel S
      q.1.2 (Finset.mem_of_mem_erase q.2.2) (Finset.ne_of_mem_erase q.2.2).symm, zero_smul]
  · exact (Finset.ne_of_mem_erase q.2.2) (congrArg (fun q : P ↦ q.1.1) h)
  · simp only [Finset.mem_sigma, Finset.mem_attach, and_self]
  · rcases q with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rfl

end FramedDeRhamHelpers

/-- Paper: Complete Proposition III.4.2.3.3, p. 320. The ordinary algebraic de Rham complex with
connection `(Ω•_{R/V_0} ⊗_R N, ∇)` in the localized étale Taylor frame. -/
def framedDeRhamComplexWithConn {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {w : HeightOneSpectrum (𝓞 H)} {l : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N) :
    CochainComplex (ModuleCat.{u} (Localization.AtPrime w.asIdeal)) ℕ :=
  CochainComplex.of
    (fun k ↦ ModuleCat.of (Localization.AtPrime w.asIdeal)
      ({I : Finset (Fin l) // I.card = k} → N))
    (fun k ↦ ModuleCat.ofHom (framedDeRhamDiff M (w := w) conn k))
    (fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun ω ↦ framedDeRhamDiff_sq M (w := w) conn k ω))

section DistributionBasis

-- Rescale the digit basis before acting on N, where factorials need not be regular.

variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
local notation "Loc" => Localization.AtPrime w.asIdeal

-- In the polynomial model the globally normalized basis has coefficient c_n / n!.
private theorem slc303_scale_mul {K : Type} [Field K] [CharZero K] (f : 𝓞 H →+* K) (m n : ℕ) :
    f (scalarFactorial M m) / (m.factorial : K) * (f (scalarFactorial M n) / n.factorial) =
      f (ramifiedAddCoeff M m n) * (f (scalarFactorial M (m+n)) / (m+n).factorial) := by
  rw [← mul_div_assoc (f (ramifiedAddCoeff M m n)), ← map_mul, ramifiedAddCoeff_spec,
    map_mul, map_mul, map_natCast, Nat.cast_choose K (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have h (i : ℕ) : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  field_simp

private theorem slc303_model
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Loc) (hϖ : Irreducible ϖ) :
    let K := FractionRing Loc
    let f := (algebraMap Loc K).comp (algebraMap (𝓞 H) Loc)
    let s (i : ℕ) := f (scalarFactorial M i) / (i.factorial : K)
    ∃ (φ : distAlgOneVar hw ϖ hϖ →ₐ[Loc] Polynomial K)
      (b : Module.Basis ℕ Loc (distAlgOneVar hw ϖ hϖ)), Function.Injective φ ∧
      (∀ i, φ (b i) = Polynomial.monomial i (s i)) ∧
      ∀ j, φ (distAlgOneVarGen hw ϖ hϖ j) =
        (localFactorialUnit M hw ϖ hϖ (residueChar v ^ j) : Loc) •
          Polynomial.monomial (residueChar v ^ j) (s (residueChar v ^ j)) := by
  let A := Localization.AtPrime w.asIdeal
  let K := FractionRing A
  let : CharZero A := charZero_of_injective_algebraMap
    (IsLocalization.injective A w.asIdeal.primeCompl_le_nonZeroDivisors)
  let : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  let s := tateScale (algebraMap A K ϖ) v.asIdeal.absNorm
  let p := residueChar v
  let f := (algebraMap A K).comp (algebraMap (𝓞 H) A)
  let a (i : ℕ) := f (scalarFactorial M i) / (i.factorial : K)
  let t := localFactorialUnit M hw ϖ hϖ
  have ht (i) : s i = algebraMap A K (t i : A) * a i := by
    dsimp only [s, tateScale, a, f, RingHom.comp_apply, t]
    rw [← mul_div_assoc, ← map_mul, localFactorialUnit_spec, map_pow]
  obtain ⟨φ, hgen⟩ := exists_tatePolynomialModel hw ϖ hϖ
  obtain ⟨hi, hs⟩ := distAlgOneVar_free_basis hw ϖ hϖ
  let b := Module.Basis.mk hi hs.ge
  choose u hu using tateScale_digits hw ϖ
  have hb (i : ℕ) : φ (b i) = Polynomial.monomial i (algebraMap A K (u i : A) * s i) := by
    dsimp only [b]
    rw [Module.Basis.mk_apply]
    exact (tatePolynomialModel_prod (residueChar_prime v).one_lt
      (distAlgOneVarGen hw ϖ hϖ) (fun j ↦ s (p ^ j)) φ hgen i).trans
      (congrArg (Polynomial.monomial i) (hu i))
  refine ⟨φ, b.unitsSMul (fun i ↦ (u i * t i)⁻¹), ?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := tateDual_coeff (fun _ ↦ A) (fun _ ↦ LinearEquiv.refl A A) b φ s u hb
    intro x y h
    apply e.injective
    exact DirectSum.ext_component A fun i ↦ by
      apply IsFractionRing.injective A K
      have hx := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hϖ.ne_zero
      have hn : s i ≠ 0 := div_ne_zero (pow_ne_zero _ hx) (Nat.cast_ne_zero.mpr i.factorial_ne_zero)
      exact mul_right_cancel₀ hn ((he x i).symm.trans (by rw [h, he]; rfl))
  · intro i
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, hb, ht, Polynomial.smul_monomial,
      Algebra.smul_def, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc,
      ← Units.val_mul, Units.inv_mul, map_one, one_mul]
  · intro j
    rw [hgen, Polynomial.smul_monomial, Algebra.smul_def]
    exact congrArg (Polynomial.monomial _) (ht _)

private theorem slc303_one_basis (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Loc)
    (hϖ : Irreducible ϖ) :
    ∃ b : Module.Basis ℕ Loc (distAlgOneVar hw ϖ hϖ), b 0 = 1 ∧
      (∀ m n, b m * b n = algebraMap (𝓞 H) Loc (ramifiedAddCoeff M m n) • b (m + n)) ∧
      ∀ j, distAlgOneVarGen hw ϖ hϖ j =
        (localFactorialUnit M hw ϖ hϖ (residueChar v ^ j) : Loc) • b (residueChar v ^ j) := by
  let A := Localization.AtPrime w.asIdeal
  let K := FractionRing A
  let : CharZero A := charZero_of_injective_algebraMap
    (IsLocalization.injective A w.asIdeal.primeCompl_le_nonZeroDivisors)
  let : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  obtain ⟨φ, b, hi, hb, hg⟩ := slc303_model M hw ϖ hϖ
  refine ⟨b, hi ?_, fun m n ↦ hi ?_, fun j ↦ hi ?_⟩
  · simp only [hb, scalarFactorial_zero, map_one, Nat.factorial_zero, Nat.cast_one, div_one,
      Polynomial.monomial_zero_left]
  · rw [map_mul, hb, hb, Polynomial.monomial_mul_monomial, map_smul, hb,
      Polynomial.smul_monomial, Algebra.smul_def]
    exact congrArg (Polynomial.monomial _)
      (slc303_scale_mul M ((algebraMap A K).comp (algebraMap (𝓞 H) A)) m n)
  · rw [hg, map_smul, hb]

private theorem slc303_gen_tensor {l : ℕ} (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Loc)
    (hϖ : Irreducible ϖ) (b : Module.Basis ℕ Loc (distAlgOneVar hw ϖ hϖ)) (h₀ : b 0 = 1)
    (hg : ∀ j, distAlgOneVarGen hw ϖ hϖ j =
      (localFactorialUnit M hw ϖ hϖ (residueChar v ^ j) : Loc) • b (residueChar v ^ j))
    (i : Fin l) (j : ℕ) :
    (PiTensorProduct.tprod Loc fun a ↦ (tateAtom (i,j) 1 a).prod fun n r ↦
      distAlgOneVarGen hw ϖ hϖ n ^ r) =
    (localFactorialUnit M hw ϖ hϖ (residueChar v ^ j) : Loc) •
      PiTensorProduct.tprod Loc (fun a ↦ b ((Pi.single i (residueChar v ^ j) : Fin l → ℕ) a)) := by
  let u : Loc := localFactorialUnit M hw ϖ hϖ (residueChar v ^ j)
  let z (a) := b ((Pi.single i (residueChar v ^ j) : Fin l → ℕ) a)
  have e := (PiTensorProduct.tprod Loc).map_update_smul z i u (z i)
  rw [Function.update_eq_self] at e
  refine Eq.trans ?_ e
  apply congrArg (PiTensorProduct.tprod Loc)
  funext a
  by_cases ha : a = i
  · subst a
    simp only [tateAtom, z, Pi.single_eq_same, Finsupp.prod_single_index
      (h := fun n (m : ℕ) ↦ distAlgOneVarGen hw ϖ hϖ n ^ m) (pow_zero _), pow_one,
      Function.update_self, u]
    exact hg j
  · simp only [tateAtom, z, Pi.single_eq_of_ne ha, Finsupp.prod_zero_index,
      Function.update_of_ne ha, h₀]

private theorem slc303_basis (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Loc)
    (hϖ : Irreducible ϖ) (l : ℕ) :
    ∃ B : slc303_Basis Loc (distAlgMultiVar hw ϖ hϖ l) l,
      (∀ α β, B.c α β = algebraMap (𝓞 H) Loc (∏ i, ramifiedAddCoeff M (α i) (β i))) ∧
      ∀ i j, distAlgMultiVarGen hw ϖ hϖ i j =
        (localFactorialUnit M hw ϖ hϖ (residueChar v ^ j) : Loc) •
          B.b (Pi.single i (residueChar v ^ j)) := by
  obtain ⟨b, h₀, hmul, hg⟩ := slc303_one_basis M hw ϖ hϖ
  obtain ⟨e, he⟩ := tateTensor_explicit hw ϖ hϖ l
  let t := (Basis.piTensorProduct (fun _ : Fin l ↦ b)).map e.toLinearEquiv
  have ht (α : Fin l → ℕ) : t α = e (PiTensorProduct.tprod Loc fun i ↦ b (α i)) := by
    rw [Module.Basis.map_apply, Basis.piTensorProduct_apply]
    rfl
  refine ⟨⟨t, fun α β ↦ algebraMap (𝓞 H) Loc (∏ i, ramifiedAddCoeff M (α i) (β i)),
    ?_, ?_⟩, fun _ _ ↦ rfl, ?_⟩
  · rw [ht, ← map_one e, PiTensorProduct.one_def]
    simp only [Pi.zero_apply, h₀, Pi.one_def]
  · intro α β
    rw [ht, ht, ht, ← map_mul, PiTensorProduct.tprod_mul_tprod, ← map_smul, map_prod]
    simp only [Pi.mul_def, hmul, MultilinearMap.map_smul_univ, RingHom.id_apply, Pi.add_apply]
  · intro i j
    dsimp only
    rw [ht, ← map_smul, ← slc303_gen_tensor M hw ϖ hϖ b h₀ hg i j, he]
    have h := tateAtom_mul (distAlgMultiVarGen hw ϖ hϖ) 0 (i, j) 1
    rw [zero_add, pow_one] at h
    rw [h]
    simp only [tateMonomial, Pi.zero_apply, Finsupp.prod_zero_index, Finset.prod_const_one, one_mul]

end DistributionBasis

section BasisHom

variable {V U : Type} [CommRing V] [CommRing U] [Algebra V U] {l : ℕ}

-- Multiplicativity on the scalar basis suffices, even for a noncommutative target.
private theorem slc303_hom (B : slc303_Basis V U l) {E : Type u} [Ring E] [Algebra V E]
    (D : (Fin l → ℕ) → E) (h₀ : D 0 = 1)
    (hm : ∀ α β, D α * D β = B.c α β • D (α + β)) :
    ∃ f : U →ₐ[V] E, ∀ α, f (B.b α) = D α := by
  let f := B.b.constr V D
  have hf (α) : f (B.b α) = D α := B.b.constr_basis V D α
  have he : f 1 = 1 := by rw [← B.one, hf, h₀]
  have h (x y) : f (x * y) = f x * f y := by
    have hx : x ∈ Submodule.span V (Set.range B.b) := by rw [B.b.span_eq]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      suffices f.comp (LinearMap.mul V U (B.b i)) =
          (LinearMap.mul V E (f (B.b i))).comp f from LinearMap.congr_fun this y
      apply B.b.ext
      intro j
      simp only [LinearMap.comp_apply, LinearMap.mul_apply', B.mul, map_smul, hf, hm]
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add x y _ _ h g => rw [add_mul, map_add, h, g, map_add, add_mul]
    | smul r x _ h => rw [smul_mul_assoc, map_smul, h, map_smul, smul_mul_assoc]
  exact ⟨AlgHom.ofLinearMap f he h, hf⟩

end BasisHom

section BasisAction

variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
local notation "Loc" => Localization.AtPrime w.asIdeal

private theorem slc303_action (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Loc)
    (hϖ : Irreducible ϖ)
    {l : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N)
    (B : slc303_Basis Loc (distAlgMultiVar hw ϖ hϖ l) l)
    (hc : ∀ α β, B.c α β = algebraMap (𝓞 H) Loc (∏ i, ramifiedAddCoeff M (α i) (β i)))
    (hg : ∀ i j, distAlgMultiVarGen hw ϖ hϖ i j =
      (localFactorialUnit M hw ϖ hϖ (residueChar v ^ j) : Loc) •
        B.b (Pi.single i (residueChar v ^ j))) (α : Fin l → ℕ) (y : N) :
    distAlgAction M hw ϖ hϖ conn (B.b α) y = conn.op α y := by
  let D (ν : Fin l → ℕ) : Module.End Loc N :=
    (conn.op ν).extendScalarsOfIsLocalization w.asIdeal.primeCompl Loc
  have h₀ : D 0 = 1 := by
    ext m
    simp only [D, LinearMap.extendScalarsOfIsLocalization_apply', conn.op_zero, LinearMap.id_apply,
      one_apply_eq_self]
  have hm (i j) : D i * D j = B.c i j • D (i + j) := by
    ext m
    rw [mul_apply_eq_comp, LinearMap.smul_apply, hc, IsScalarTower.algebraMap_smul]
    exact conn.comp i j m
  obtain ⟨f, hf⟩ := slc303_hom B D h₀ hm
  have he : f = distAlgAction M hw ϖ hϖ conn := by
    apply (existsUnique_distAlgAction M hw ϖ hϖ conn).unique
    · intro i j m
      rw [hg, map_smul, hf]
      rfl
    · exact distAlgAction_gen M hw ϖ hϖ conn
  rw [← he, hf]
  rfl

end BasisAction

section TateGrading

-- Track exact weights in the exterior and divided power terms. The estimates
-- used for continuity of the Tate differential only give inequalities.

private theorem slc303_update (p : ℕ) {l k : ℕ} (b : TateMultiBasis l (k + 1)) (i : Fin l)
    {d : ℕ} (hd : (b.1 i).1 = d + 1) (c : TateBasis d) (a : ℕ)
    (h : tateBasisWeight p (b.1 i).2 = tateBasisWeight p c + a) :
    tateMultiBasisWeight p b = tateMultiBasisWeight p (updateMultiBasis b i hd c) + a := by
  dsimp only [tateMultiBasisWeight, updateMultiBasis]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ tateBasisWeight p
      (Function.update b.1 i (⟨d, c⟩ : Σ d, TateBasis d) j).2) (Finset.mem_univ i),
    Function.update_self]
  have he : (∑ j ∈ Finset.univ.erase i, tateBasisWeight p
        (Function.update b.1 i (⟨d, c⟩ : Σ d, TateBasis d) j).2) =
      ∑ j ∈ Finset.univ.erase i, tateBasisWeight p (b.1 j).2 :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he]
  dsimp only
  omega

private theorem slc303_single_grade {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) {l d : ℕ} (i : Fin l)
    (b : TateBasis (d + 1)) {N : Type u} [AddCommGroup N] (P : AddSubgroup N)
    (f : (TateBasis d →₀ distAlgMultiVar hw ϖ hϖ l) →+ N)
    (h₀ : ∀ c (a : Localization.AtPrime w.asIdeal),
      tateBasisWeight (residueChar v) b = tateBasisWeight (residueChar v) c →
      f (Finsupp.single c (a • (1 : distAlgMultiVar hw ϖ hϖ l))) ∈ P)
    (hX : ∀ c j n, 0 < n → tateBasisWeight (residueChar v) b =
      tateBasisWeight (residueChar v) c + n * residueChar v ^ j →
      f (Finsupp.single c (distAlgMultiVarGen hw ϖ hϖ i j ^ n)) ∈ P) :
    f (tateOneVarDiffBasis hw ϖ hϖ i b) ∈ P := by
  have hp := (residueChar_prime v).one_lt
  dsimp only [tateOneVarDiffBasis]
  rw [map_add, map_sum, map_sum]
  refine P.add_mem (P.sum_mem ?_) (P.sum_mem ?_)
  · rintro ⟨j, hj⟩ _
    dsimp only
    apply tateSignedSingle_mem
    have hx (c : TateBasis d) (h : tateBasisWeight (residueChar v) b =
        tateBasisWeight (residueChar v) c + 1 * residueChar v ^ j) :
        f (Finsupp.single c (distAlgMultiVarGen hw ϖ hϖ i j)) ∈ P := by
      simpa only [pow_one] using hX c j 1 Nat.one_pos h
    apply hx
    dsimp only [tateBasisWeight]
    have he := Finset.add_sum_erase b.1.1 (fun j ↦ residueChar v ^ j) hj
    rw [one_mul]
    omega
  · rintro ⟨j, hj⟩ _
    have hdec := decFinsupp_weight (residueChar v) b.1.2 hj
    dsimp only
    rw [map_add]
    apply P.add_mem
    · split
      · rw [map_zero]; exact P.zero_mem
      · rename_i hjE
        apply tateSignedSingle_mem
        apply hX _ _ _ (by omega)
        dsimp only [tateBasisWeight]
        rw [Finset.sum_insert hjE]
        have he : residueChar v ^ (j+1) = (residueChar v - 1) * residueChar v ^ j +
            residueChar v ^ j := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), pow_succ']
        omega
    · split
      · rw [map_zero]; exact P.zero_mem
      · rename_i hjE
        erw [Finsupp.single_neg, map_neg, pow_zero]
        apply P.neg_mem
        apply tateSignedSingle_mem
        apply h₀
        dsimp only [tateBasisWeight]
        rw [Finset.sum_insert hjE]
        omega

private theorem slc303_multi_grade {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) {l k : ℕ}
    (b : TateMultiBasis l (k + 1)) {N : Type u} [AddCommGroup N] (P : AddSubgroup N)
    (f : (TateMultiBasis l k →₀ distAlgMultiVar hw ϖ hϖ l) →+ N)
    (h₀ : ∀ c (a : Localization.AtPrime w.asIdeal),
      tateMultiBasisWeight (residueChar v) b = tateMultiBasisWeight (residueChar v) c →
      f (Finsupp.single c (a • (1 : distAlgMultiVar hw ϖ hϖ l))) ∈ P)
    (hX : ∀ c i j n, 0 < n → tateMultiBasisWeight (residueChar v) b =
      tateMultiBasisWeight (residueChar v) c + n * residueChar v ^ j →
      f (Finsupp.single c (distAlgMultiVarGen hw ϖ hϖ i j ^ n)) ∈ P) :
    f (tateDiffOnBasis hw ϖ hϖ b) ∈ P := by
  let f' : tateResModule hw ϖ hϖ l k →+ N := f
  suffices f' (tateDiffOnBasis hw ϖ hϖ b) ∈ P from this
  dsimp only [tateDiffOnBasis]
  rw [map_sum]
  apply P.sum_mem
  intro i _
  split
  · rw [map_zero]; exact P.zero_mem
  · rename_i d hd
    erw [map_zsmul]
    refine P.zsmul_mem ?_ _
    let g := f.comp (Finsupp.mapDomain.addMonoidHom (updateMultiBasis b i hd))
    have hg (c : TateBasis d) (a : distAlgMultiVar hw ϖ hϖ l) :
        g (Finsupp.single c a) = f (Finsupp.single (updateMultiBasis b i hd c) a) :=
      congrArg f (Finsupp.mapDomain_single (f := updateMultiBasis b i hd) (a := c) (b := a))
    let bi : TateBasis (d + 1) := ⟨(b.1 i).2.1, (b.1 i).2.2.trans hd⟩
    refine slc303_single_grade hw ϖ hϖ i bi P g ?_ ?_
    · intro c a hc
      rw [hg]
      apply h₀
      have h := slc303_update (residueChar v) b i hd c 0 (by rw [add_zero]; exact hc)
      rw [add_zero] at h
      exact h
    · intro c j n hn hc
      rw [hg]
      exact hX _ i j n hn (slc303_update (residueChar v) b i hd c (n * residueChar v ^ j) hc)

private theorem slc303_pow_grade {V U I J : Type} [CommRing V] [CommRing U] [Algebra V U]
    (T : slc303_Table V U J) (w : I → ℕ) (i : I) (j : J) (a : V) (n : ℕ) :
    Finsupp.single i ((a • T.b j) ^ n) ∈ slc303_piece T w (w i + n * T.deg j) := by
  induction n with
  | zero => rw [pow_zero, zero_mul, add_zero]; exact slc303_one T w i
  | succ n ih =>
    have h := Submodule.smul_mem _ a (slc303_mul T w j ih)
    rw [Finsupp.smul_single, smul_eq_mul, Finsupp.smul_single, ← smul_mul_assoc,
      ← pow_succ', add_assoc, ← Nat.succ_mul] at h
    exact h

private def slc303_tate {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l : ℕ} (B : slc303_Basis (Localization.AtPrime w.asIdeal) (distAlgMultiVar hw ϖ hϖ l) l)
    (hg : ∀ (i : Fin l) j, ∃ a : Localization.AtPrime w.asIdeal,
      distAlgMultiVarGen hw ϖ hϖ i j = a • B.b (Pi.single i (residueChar v ^ j))) :
    slc303_Data (slc303_table B) where
  idx := TateMultiBasis l
  w _ := tateMultiBasisWeight (residueChar v)
  finite := finite_tateWeight_lt (residueChar_prime v).one_lt l
  d _ := Finsupp.linearCombination _ (tateDiffOnBasis hw ϖ hϖ)
  sq := tateResDiff_sq hw ϖ hϖ l
  exact := tateFill hw ϖ hϖ l
  grade k b := by
    erw [Finsupp.linearCombination_single, one_smul]
    let wgt := tateMultiBasisWeight (l := l) (k := k) (residueChar v)
    let P := slc303_piece (slc303_table B) wgt (tateMultiBasisWeight (residueChar v) b)
    refine slc303_multi_grade hw ϖ hϖ b P.toAddSubgroup (AddMonoidHom.id _) ?_ ?_
    · intro c a hc
      dsimp only [AddMonoidHom.id_apply, Submodule.mem_toAddSubgroup, P]
      rw [hc, ← Finsupp.smul_single]
      exact Submodule.smul_mem _ a (slc303_one _ _ _)
    · intro c i j n _ hc
      obtain ⟨a, ha⟩ := hg i j
      have h := slc303_pow_grade (slc303_table B) wgt c (Pi.single i (residueChar v ^ j)) a n
      have he : (slc303_table B).deg (Pi.single i (residueChar v ^ j)) = residueChar v ^ j := by
        dsimp only [slc303_table]
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Pi.single_eq_same]
        exact fun t _ ht ↦ Pi.single_eq_of_ne ht _
      rw [he, ← hc] at h
      rw [ha]
      exact h

end TateGrading

section Augmentation

private theorem slc303_map_range {U X : Type} [CommRing U] [AddCommGroup X] [Module U X]
    (S : Submodule U X) (e f : X ≃ₗ[U] U) :
    S.map e.toLinearMap = S.map f.toLinearMap := by
  suffices ∀ a b : X ≃ₗ[U] U, S.map a.toLinearMap ≤ S.map b.toLinearMap from
    le_antisymm (this e f) (this f e)
  rintro a b _ ⟨x, hx, rfl⟩
  refine ⟨a (b.symm 1) • x, S.smul_mem _ hx, ?_⟩
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, map_smul, smul_eq_mul,
    mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one, b.symm_apply_apply]

private theorem slc303_bar_range {V U : Type} [CommRing V] [CommRing U] [Algebra V U]
    {l : ℕ} (B : slc303_Basis V U l) :
    ∃ f : ((Fin 0 → NonzeroMultiIndex l) →₀ U) ≃ₗ[U] U,
      (slc303_d B 0).range.map f.toLinearMap =
        Ideal.span (Set.range fun a : NonzeroMultiIndex l ↦ B.b a.1) := by
  let f := Finsupp.uniqueLinearEquiv U U (Fin.elim0 : Fin 0 → NonzeroMultiIndex l)
  refine ⟨f, ?_⟩
  rw [slc303_d, Finsupp.range_linearCombination, Submodule.map_span]
  apply congrArg (Submodule.span U)
  have hf (xs : Fin 1 → NonzeroMultiIndex l) : f.toLinearMap (slc303_barRow B xs) = B.b (xs 0).1 := by
    rw [slc303_barRow, Fintype.sum_empty, add_zero]
    rw [LinearEquiv.coe_toLinearMap, Finsupp.uniqueLinearEquiv_apply]
    simp only [Finsupp.single_apply, Subsingleton.elim (fun i : Fin 0 ↦ xs i.succ) Fin.elim0, ite_true]
  ext u
  constructor
  · rintro ⟨_, ⟨xs, rfl⟩, rfl⟩
    exact ⟨xs 0, (hf xs).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨fun _ ↦ a, rfl⟩, hf (fun _ ↦ a)⟩

-- Modulo the generators, evaluation in weight zero agrees with the quotient map:
-- the two algebra maps agree on every polynomial variable.
private theorem slc303_positive {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l : ℕ} (B : slc303_Basis (Localization.AtPrime w.asIdeal) (distAlgMultiVar hw ϖ hϖ l) l)
    (hg : ∀ (i : Fin l) j, ∃ a : Localization.AtPrime w.asIdeal,
      distAlgMultiVarGen hw ϖ hϖ i j = a • B.b (Pi.single i (residueChar v ^ j))) :
    Ideal.span (Set.range fun a : NonzeroMultiIndex l ↦ B.b a.1) =
      Ideal.span (Set.range fun q : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ q.1 q.2) := by
  let V := Localization.AtPrime w.asIdeal
  let U := distAlgMultiVar hw ϖ hϖ l
  let I : Ideal U := Ideal.span (Set.range fun q : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ q.1 q.2)
  have hn (i : Fin l) (j) : (Pi.single i (residueChar v ^ j) : Fin l → ℕ) ≠ 0 := by
    intro h
    have e := congrFun h i
    rw [Pi.single_eq_same, Pi.zero_apply] at e
    exact (pow_ne_zero j (residueChar_prime v).ne_zero) e
  apply le_antisymm
  · let Z (α : Fin l → ℕ) : U ⧸ I := if α = 0 then 1 else 0
    have hm (α β) : Z α * Z β = B.c α β • Z (α + β) := by
      by_cases h : α + β = 0
      · have ha : α = 0 := funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun h i)).1
        have hb : β = 0 := funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun h i)).2
        have e := B.mul 0 0
        rw [zero_add, B.one, one_mul] at e
        have eq := congrArg (Ideal.Quotient.mkₐ V I) e
        rw [map_smul, map_one] at eq
        simp only [ha, hb, zero_add, Z, ite_true, one_mul, ← eq]
      · simp only [Z, ite_eq_right h, smul_zero]
        split_ifs <;> first | exact zero_mul _ | exact mul_zero _ | simp_all
    obtain ⟨f, hf⟩ := slc303_hom B Z (by simp [Z]) hm
    have e : f = Ideal.Quotient.mkₐ V I := by
      apply polynomialQuotient_hom_ext (I := distAlgMultiVarIdeal hw ϖ hϖ l)
      rintro ⟨i, j⟩
      have he : f (distAlgMultiVarGen hw ϖ hϖ i j) = 0 := by
        obtain ⟨a, ha⟩ := hg i j
        rw [ha, map_smul, hf]
        simp only [Z, ite_eq_right (hn i j), smul_zero]
      have hmem : distAlgMultiVarGen hw ϖ hϖ i j ∈ I := Ideal.subset_span ⟨(i,j), rfl⟩
      exact he.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem).symm
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (congrArg (fun g : U →ₐ[V] U ⧸ I ↦ g (B.b a.1)) e.symm).trans
      ((hf _).trans (ite_eq_right a.2))
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨i,j⟩, rfl⟩
    obtain ⟨a, ha⟩ := hg i j
    dsimp only
    rw [ha, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨_, hn i j⟩, rfl⟩)

end Augmentation

section RestrictedCoefficients

private def slc303_powers {V : Type} [CommRing V] (U : Type) [CommRing U] [Algebra V U]
    (N : Type u) [AddCommGroup N] [Module V N] [Module U N] [IsScalarTower V U N]
    (ϖ : V) (r : ℕ) : Submodule U N where
  carrier := {x | ∃ y, x = ϖ ^ r • y}
  zero_mem' := ⟨0, (smul_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, (smul_add ..).symm⟩
  smul_mem' := by
    rintro a _ ⟨x, rfl⟩
    exact ⟨a • x, smul_comm ..⟩

variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
  {l k : ℕ} {N : Type u} [AddCommGroup N] [Module (𝓞 H) N]
local notation "Bar" l:max k:max => (Fin k → NonzeroMultiIndex l)
local notation "Loc" => Localization.AtPrime w.asIdeal

variable [Module (Localization.AtPrime w.asIdeal) N]
  [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]

private theorem slc303_barMem (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ) (f : Bar l k → N) :
    f ∈ dividedDiffSubmodule M N l k ↔
      ∀ r : ℕ, ∃ W, ∀ i, W ≤ slc303_wt i → ∃ y, f i = ϖ ^ r • y := by
  rw [mem_dividedDiffSubmodule_iff]
  let V := Localization.AtPrime w.asIdeal
  constructor
  · intro hf r
    obtain ⟨m, _, hd⟩ := tate_local_dvd_factorial M hw ϖ hϖ r
    obtain ⟨W, hW⟩ := ((hf m).image slc303_wt).bddAbove
    refine ⟨W + 1, fun i hi ↦ ?_⟩
    have he : ∃ y, f i = scalarFactorial M m • y := by
      by_contra h
      exact Nat.not_succ_le_self W (hi.trans (hW ⟨i, h, rfl⟩))
    obtain ⟨y, hy⟩ := he
    obtain ⟨a, ha⟩ := hd
    rw [hy, ← IsScalarTower.algebraMap_smul V (scalarFactorial M m), ha, mul_smul]
    exact ⟨_, rfl⟩
  · intro hf r
    obtain ⟨W, hW⟩ := hf (qFactorialVal v.asIdeal.absNorm r)
    refine (slc303_finite l k W).subset fun i hi ↦ ?_
    suffices slc303_wt i < W from this
    apply lt_of_not_ge
    intro h
    obtain ⟨y, hy⟩ := hW i h
    rw [← localFactorialUnit_spec M hw ϖ hϖ r, mul_comm, mul_smul,
      IsScalarTower.algebraMap_smul] at hy
    exact hi ⟨_, hy⟩

variable {R : Type} [CommRing R] [Algebra (𝓞 H) R]
  [Algebra (Localization.AtPrime w.asIdeal) R] [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
  [Module R N] [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
  {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[(Localization.AtPrime w.asIdeal)] R}
  {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
  (conn : RamifiedConnectionOperators M t N)

private theorem slc303_annihilate (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Loc)
    (hϖ : Irreducible ϖ) (y : N) (r : ℕ) :
    ∃ W, ∀ ν : Fin l → ℕ, W ≤ ∑ i, ν i → ∃ z, conn.op ν y = ϖ ^ r • z := by
  obtain ⟨m, hm, a, ha⟩ := tate_local_dvd_factorial M hw ϖ hϖ r
  obtain ⟨W, hW⟩ := ((conn.quasiNilpotent y m hm).image (fun ν ↦ ∑ i, ν i)).bddAbove
  refine ⟨W + 1, fun ν hν ↦ ?_⟩
  have he : ∃ z, conn.op ν y = scalarFactorial M m • z := by
    by_contra h
    exact Nat.not_succ_le_self W (hν.trans (hW ⟨ν, h, rfl⟩))
  obtain ⟨z, hz⟩ := he
  rw [hz, ← IsScalarTower.algebraMap_smul Loc (scalarFactorial M m), ha, mul_smul]
  exact ⟨_, rfl⟩

private theorem slc303_barDiff {U : Type} [CommRing U] [Algebra Loc U] [Module U N]
    [IsScalarTower Loc U N] (B : slc303_Basis Loc U l)
    (hc : ∀ α β, B.c α β = algebraMap (𝓞 H) Loc (∏ i, ramifiedAddCoeff M (α i) (β i)))
    (hb : ∀ ν y, B.b ν • y = conn.op ν y)
    (x : dividedDiffCochains M N l k) (xs : Bar l (k + 1)) :
    dividedDiffCochainsCoeff M (dividedDiffDifferential M conn k x) xs =
      Finsupp.linearCombination U (dividedDiffCochainsCoeff M x) (slc303_barRow B xs) := by
  rw [dividedDiffDifferential_coeff, slc303_barRow, map_add, map_sum,
    Finsupp.linearCombination_single, hb]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, ← IsScalarTower.algebraMap_smul U (B.c _ _), map_smul,
    IsScalarTower.algebraMap_smul, hc, IsScalarTower.algebraMap_smul,
    Finsupp.linearCombination_single, one_smul]
  rfl

private def slc303_barCoeff (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Loc) (hϖ : Irreducible ϖ)
    {U : Type} [CommRing U] [Algebra Loc U] [Module U N] [IsScalarTower Loc U N]
    (B : slc303_Basis Loc U l)
    (hc : ∀ α β, B.c α β = algebraMap (𝓞 H) Loc (∏ i, ramifiedAddCoeff M (α i) (β i)))
    (hb : ∀ ν y, B.b ν • y = conn.op ν y) :
    slc303_Coeff (slc303_bar B) (slc303_powers U N ϖ) (dividedDiffComplexWithConn M conn) := by
  choose e he using fun a ↦ dividedDiffCochainsCoeff_equiv M (N := N) (l := l) (a := a)
  let i (a) := eqToIso (dividedDiffComplexWithConn_X M conn a)
  let L (a) := (dividedDiffSubmodule M N l a).subtype.comp
    ((e a).toLinearMap.comp (i a).hom.hom)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro a x y h
    have h' := (e a).injective (Subtype.ext h)
    exact (ModuleCat.mono_iff_injective (i a).hom).mp inferInstance h'
  · intro a f
    refine Iff.trans ?_ (slc303_barMem M hw ϖ hϖ f)
    constructor
    · rintro ⟨x, rfl⟩
      exact (e a ((i a).hom x)).2
    · intro hf
      refine ⟨(i a).inv ((e a).symm ⟨f, hf⟩), ?_⟩
      suffices (e a ((i a).hom ((i a).inv ((e a).symm ⟨f, hf⟩)))).val = f from this
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply, LinearEquiv.apply_symm_apply]
  · intro a x xs
    have h (k) (x) : L k x = dividedDiffCochainsCoeff M
        (eqToHom (dividedDiffComplexWithConn_X M conn k) x) := he _ _
    suffices L (a+1) ((dividedDiffComplexWithConn M conn).d a (a+1) x) xs =
        Finsupp.linearCombination U (L a x) (slc303_d B a (Finsupp.single xs 1)) from this
    rw [h, h, dividedDiffComplexWithConn_d_apply]
    erw [slc303_d_single B xs, one_smul]
    exact slc303_barDiff M conn B hc hb _ _

private def slc303_tateCoeff (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Loc) (hϖ : Irreducible ϖ)
    (B : slc303_Basis Loc (distAlgMultiVar hw ϖ hϖ l) l)
    (hg : ∀ (i : Fin l) j, ∃ a : Loc,
      distAlgMultiVarGen hw ϖ hϖ i j = a • B.b (Pi.single i (residueChar v ^ j)))
    [Module (distAlgMultiVar hw ϖ hϖ l) N] [IsScalarTower Loc (distAlgMultiVar hw ϖ hϖ l) N]
    (hact : ∀ a y, distAlgAction M hw ϖ hϖ conn a y = a • y) :
    slc303_Coeff (slc303_tate hw ϖ hϖ B hg) (slc303_powers (distAlgMultiVar hw ϖ hϖ l) N ϖ)
      (((ModuleCat.restrictScalars.{u, 0, 0}
          (algebraMap (𝓞 H) Loc)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
            (tateRestrictedHomComplex M hw ϖ hϖ conn)) := by
  let C := ((ModuleCat.restrictScalars.{u, 0, 0}
    (algebraMap (𝓞 H) Loc)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (tateRestrictedHomComplex M hw ϖ hϖ conn)
  let L (k) : C.X k →ₗ[𝓞 H] (TateMultiBasis l k → N) :=
    { toFun := fun x ↦ (x : tateRestrictedHom (v := v) ϖ l k N).val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a x ↦ funext fun b ↦ IsScalarTower.algebraMap_smul Loc a
        ((x : tateRestrictedHom (v := v) ϖ l k N).val b) }
  refine ⟨L, fun _ _ _ h ↦ Subtype.ext h, ?_, ?_⟩
  · intro k f
    constructor
    · rintro ⟨x, rfl⟩
      exact (x : tateRestrictedHom (v := v) ϖ l k N).property
    · intro h
      exact ⟨(⟨f, h⟩ : tateRestrictedHom (v := v) ϖ l k N), rfl⟩
  · intro k x b
    have hd : (tateRestrictedHomComplex M hw ϖ hϖ conn).d k (k+1) =
        ModuleCat.ofHom (tateRestrictedHomDiff M hw ϖ hϖ conn k) :=
      CochainComplex.of_d (fun a ↦ ModuleCat.of Loc (tateRestrictedHom (v := v) ϖ l a N))
        (fun a ↦ ModuleCat.ofHom (tateRestrictedHomDiff M hw ϖ hϖ conn a)) k
    have he : L (k+1) (C.d k (k+1) x) b = tateRestrictedHomFormula M hw ϖ hϖ conn (L k x) b := by
      exact congrArg (fun d ↦ L (k+1) ((ModuleCat.restrictScalars
        (algebraMap (𝓞 H) Loc)).map d x) b) hd
    refine he.trans ?_
    dsimp only [slc303_tate]
    erw [Finsupp.linearCombination_single, one_smul]
    simp only [tateRestrictedHomFormula, hact]
    rfl

end RestrictedCoefficients

section CompareAugmentations

private theorem slc303_assemble {V U A : Type} [CommRing V] [CommRing U] [Algebra V U]
    [CommRing A] {N : Type u} [AddCommGroup N] [Module U N] [Module V N] [Module A N]
    [IsScalarTower V U N] [SMulCommClass U A N] [SMulCommClass A U N]
    {C D : CochainComplex (ModuleCat.{u} A) ℕ} {l : ℕ}
    (B : slc303_Basis V U l) (p : slc303_Data (slc303_table B)) (S : ℕ → Submodule U N)
    (hn : ∀ y : N, ∀ r, ∃ W, ∀ j : Fin l → ℕ, W ≤ ∑ i, j i → B.b j • y ∈ S r)
    (E : slc303_Coeff p S C) (L : slc303_Coeff (slc303_bar B) S D)
    (h : Nonempty (Unique (p.idx 0))) (hw : ∀ i, p.w 0 i = 0)
    (hr : ∃ e : (p.idx 0 →₀ U) ≃ₗ[U] U, (p.d 0).range.map e.toLinearMap =
      Ideal.span (Set.range fun a : NonzeroMultiIndex l ↦ B.b a.1)) :
    Nonempty (HomotopyEquiv C D) := by
  let := h.some
  let : Unique (Fin 0 → NonzeroMultiIndex l) :=
    ⟨⟨Fin.elim0⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let a := Equiv.ofUnique (p.idx 0) (Fin 0 → NonzeroMultiIndex l)
  let e : (p.idx 0 →₀ U) ≃ₗ[U] ((Fin 0 → NonzeroMultiIndex l) →₀ U) := Finsupp.domLCongr a
  have hz (i : Fin 0 → NonzeroMultiIndex l) : slc303_wt i = 0 := Fintype.sum_empty _
  refine slc303_main hn E L e ?_ ?_ ?_
  · intro i
    dsimp only [e, slc303_bar]
    erw [Finsupp.domLCongr_single, (hw i).trans (hz (a i)).symm]
    exact slc303_one _ _ _
  · intro i
    dsimp only [e, slc303_bar]
    erw [Finsupp.domLCongr_symm, Finsupp.domLCongr_single, (hz i).trans (hw (a.symm i)).symm]
    exact slc303_one _ _ _
  · intro x
    obtain ⟨f, hf⟩ := slc303_bar_range B
    obtain ⟨g, hg⟩ := hr
    rw [slc303_map_range _ g (e.trans f)] at hg
    have eq := SetLike.ext_iff.mp (hf.trans hg.symm) (f (e x))
    rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, f.symm_apply_apply,
      LinearEquiv.symm_trans_apply, f.symm_apply_apply, e.symm_apply_apply] at eq
    exact eq

private theorem slc303_weight_zero (l p : ℕ) (i : TateMultiBasis l 0) :
    tateMultiBasisWeight p i = 0 := by
  let := (tateZero_unique l).some
  let z : TateMultiBasis l 0 := ⟨fun _ ↦ ⟨0, ⟨(∅, 0), by simp⟩⟩, by simp⟩
  rw [Subsingleton.elim i z]
  simp [z, tateMultiBasisWeight, tateBasisWeight]

end CompareAugmentations

/-- Paper: Complete Proposition III.4.2.3.3 (A differential description of the comparison),
(III.4.2.3.13), p. 320. On a framed local chart over `V_0 = B_{(w)}` with crystal module
`(N, conn)`, the restricted Hom complex `Hom_U^{res}(P_•, N)` (restricted to `B`-modules) is
homotopy equivalent to the normalized complex of successive divided differences
`dividedDiffComplexWithConn M conn` of Theorem III.4.2.3.2 for the identity embedding. -/
theorem tateComplex_homotopyEquiv {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (_hf₀ : f₀.toRingHom.Etale)
    (conn : RamifiedConnectionOperators M t N) :
    Nonempty (HomotopyEquiv
      (((ModuleCat.restrictScalars.{u, 0, 0}
          (algebraMap (𝓞 H) (Localization.AtPrime w.asIdeal))).mapHomologicalComplex (ComplexShape.up ℕ)).obj (tateRestrictedHomComplex M hw ϖ hϖ conn))
      (dividedDiffComplexWithConn M conn)) := by
  let V := Localization.AtPrime w.asIdeal
  let U := distAlgMultiVar hw ϖ hϖ l
  let ρ := distAlgAction M hw ϖ hϖ conn
  let : Module U N := Module.compHom N ρ.toRingHom
  have : IsScalarTower V U N := IsScalarTower.of_algebraMap_smul fun a x ↦
    congrArg (fun f : Module.End V N ↦ f x) (ρ.commutes a)
  have : SMulCommClass U (𝓞 H) N :=
    ⟨fun a r x ↦ by
      rw [← IsScalarTower.algebraMap_smul V r, smul_comm a, IsScalarTower.algebraMap_smul]⟩
  have : SMulCommClass (𝓞 H) U N := SMulCommClass.symm _ _ _
  obtain ⟨B, hc, hg⟩ := slc303_basis M hw ϖ hϖ l
  have hgen (i : Fin l) (j : ℕ) : ∃ a : V,
      distAlgMultiVarGen hw ϖ hϖ i j = a • B.b (Pi.single i (residueChar v ^ j)) :=
    ⟨_, hg i j⟩
  have hb (ν) (y : N) : B.b ν • y = conn.op ν y :=
    slc303_action M hw ϖ hϖ conn B hc hg ν y
  refine slc303_assemble B (slc303_tate hw ϖ hϖ B hgen) (slc303_powers U N ϖ) ?_
    (slc303_tateCoeff M conn hw ϖ hϖ B hgen (fun _ _ ↦ rfl))
    (slc303_barCoeff M conn hw ϖ hϖ B hc hb)
    (tateZero_unique l) (slc303_weight_zero l (residueChar v)) ?_
  · intro y r
    obtain ⟨W, hW⟩ := slc303_annihilate M conn hw ϖ hϖ y r
    exact ⟨W, fun ν hν ↦ by rw [hb]; exact hW ν hν⟩
  · rw [slc303_positive hw ϖ hϖ B hgen]
    exact tateRange_zero hw ϖ hϖ l

/- Restriction to the e_{i,0} generators gives a surjective cochain map onto
framed forms. To contract its kernel, solve for x supported on lower vertices
such that y − dx vanishes on upper vertices. Uniqueness gives linearity and
the homotopy identity. The units λ are used only to solve the paired equations. -/
section FrameProjection

variable {l k : ℕ}

local notation "Frame" n => {I : Finset (Fin l) // I.card = n}

private def frameComponent (I : Finset (Fin l)) (i : Fin l) : Σ d, TateBasis d :=
  if i ∈ I then ⟨1, ⟨({0}, 0), by simp⟩⟩ else ⟨0, ⟨(∅, 0), by simp⟩⟩

private theorem frameDegree (I : Finset (Fin l)) (i : Fin l) :
    (frameComponent I i).1 = if i ∈ I then 1 else 0 := by
  rw [frameComponent]
  split <;> rfl

private def frameIndex (I : Frame k) : TateMultiBasis l k :=
  ⟨frameComponent I.1, by
    simp only [frameDegree, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, I.2, Nat.cast_id]⟩

private theorem frameIndex_injective : Function.Injective (frameIndex (l := l) (k := k)) := by
  intro I J h
  apply Subtype.ext
  ext i
  have hh : (frameComponent I.1 i).1 = (frameComponent J.1 i).1 :=
    congrArg (fun b : TateMultiBasis l k ↦ (b.1 i).1) h
  rw [frameDegree, frameDegree] at hh
  split_ifs at hh <;> tauto

private def frameErase (I : Frame (k + 1)) (i : {i // i ∈ I.1}) : Frame k :=
  ⟨I.1.erase i.1, by have := Finset.card_erase_add_one i.2; have := I.2; omega⟩

private theorem frameIndex_erase (I : Frame (k + 1)) (i : {i // i ∈ I.1})
    (hi : ((frameIndex I).1 i.1).1 = 0 + 1) :
    updateMultiBasis (frameIndex I) i.1 hi (⟨(∅, 0), by simp⟩ : TateBasis 0) =
      frameIndex (frameErase I i) := by
  apply Subtype.ext
  funext j
  by_cases h : j = i.1
  · subst j
    simp only [updateMultiBasis, frameIndex, Function.update_self, frameComponent,
      frameErase, Finset.notMem_erase, ite_false]
  · simp only [updateMultiBasis, frameIndex, Function.update_of_ne h, frameComponent,
      frameErase, Finset.mem_erase, h, ne_eq, not_false_eq_true, true_and]

private theorem frameSign (I : Frame (k + 1)) (i : Fin l) :
    (∑ j ∈ Finset.univ.filter (· < i), ((frameIndex I).1 j).1) = frameLtCount I.1 i := by
  simp only [frameIndex, frameDegree, Finset.sum_boole, frameLtCount, Nat.cast_id]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

private theorem frameBoundary {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal)
    (hϖ : Irreducible ϖ) (I : Frame (k + 1)) :
    tateDiffOnBasis hw ϖ hϖ (frameIndex I) =
      (∑ i ∈ I.1.attach, ((-1 : ℤ) ^ frameLtCount I.1 i.1) •
        Finsupp.single (frameIndex (frameErase I i)) (distAlgMultiVarGen hw ϖ hϖ i.1 0) :
          TateMultiBasis l k →₀ distAlgMultiVar hw ϖ hϖ l) := by
  have hs (i : Fin l) :
      tateOneVarDiffBasis hw ϖ hϖ i (k := 0) ⟨({0}, 0), by simp⟩ =
        Finsupp.single (⟨(∅, 0), by simp⟩ : TateBasis 0) (distAlgMultiVarGen hw ϖ hϖ i 0) := by
    have hn : (({0} : Finset ℕ).filter (· < 0)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ ↦ Nat.not_lt_zero _
    simp only [tateOneVarDiffBasis, tateAttachSingleton, Finset.sum_singleton, Finsupp.support_zero,
      Finset.attach_empty, Finset.sum_empty, add_zero, Finset.erase_singleton, ltCount, hn,
      Finset.card_empty, pow_zero, one_smul]
    rfl
  dsimp only [tateDiffOnBasis]
  rw [← Finset.sum_subset (Finset.subset_univ I.1)]
  · rw [← Finset.sum_attach I.1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (frameIndex I).1 i.1 = ⟨1, ⟨({0}, 0), by simp⟩⟩ := by
      simp only [frameIndex, frameComponent, i.property, ite_true]
    have hd : ((frameIndex I).1 i.1).1 = 1 := congrArg Sigma.fst hi
    split
    · omega
    · rename_i d hd'
      have he : d = 0 := by omega
      subst d
      have hb : (⟨((frameIndex I).1 i.1).2.1, (((frameIndex I).1 i.1).2.2.trans hd')⟩ :
          TateBasis (0 + 1)) = ⟨({0}, 0), by simp⟩ := by
        apply Subtype.ext
        exact congrArg (fun x : Σ d, TateBasis d ↦ x.2.1) hi
      rw [hb, hs, frameSign]
      have hm := Finsupp.mapDomain_single (f := updateMultiBasis (frameIndex I) i.1 hd')
        (a := (⟨(∅, 0), by simp⟩ : TateBasis 0)) (b := distAlgMultiVarGen hw ϖ hϖ i.1 0)
      rw [frameIndex_erase I i hd'] at hm
      exact congrArg (((-1 : ℤ) ^ frameLtCount I.1 i.1) • ·) hm
  · intro i _ hi
    have hd : ((frameIndex I).1 i).1 = 0 := (frameDegree I.1 i).trans (ite_eq_right hi)
    split
    · rfl
    · omega

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (ϖ : Localization.AtPrime w.asIdeal)

private def frameProjection (v : HeightOneSpectrum (𝓞 F)) (l k : ℕ) (N : Type u)
    [AddCommGroup N] [Module (Localization.AtPrime w.asIdeal) N] :
    tateRestrictedHom (v := v) (w := w) ϖ l k N →ₗ[Localization.AtPrime w.asIdeal]
      ({I : Finset (Fin l) // I.card = k} → N) where
  toFun φ I := φ.val (frameIndex I)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem frameProjection_surj (v : HeightOneSpectrum (𝓞 F)) (l k : ℕ) (N : Type u)
    [AddCommGroup N] [Module (Localization.AtPrime w.asIdeal) N] :
    Function.Surjective (frameProjection ϖ v l k N) := by
  classical
  intro φ
  let f : {I : Finset (Fin l) // I.card = k} → TateMultiBasis l k := frameIndex
  let ψ : TateMultiBasis l k → N := Function.extend f φ 0
  obtain ⟨W, hW⟩ := (Set.finite_range (fun I ↦ tateMultiBasisWeight (residueChar v) (f I))).bddAbove
  have hm : ψ ∈ tateRestrictedHomSubmodule (v := v) (w := w) ϖ l k N := by
    intro r
    refine ⟨W + 1, fun b hb ↦ ?_⟩
    have hn : ¬ ∃ I, f I = b := by
      rintro ⟨I, rfl⟩
      exact (not_le_of_gt hb) (hW (Set.mem_range_self I))
    exact ⟨0, (Function.extend_apply' (f := f) φ (0 : TateMultiBasis l k → N) b hn).trans (smul_zero _).symm⟩
  exact ⟨⟨ψ, hm⟩, funext fun I ↦ frameIndex_injective.extend_apply φ 0 I⟩

variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
  [Algebra (Localization.AtPrime w.asIdeal) R]
  [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
  [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
  [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
  [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
variable {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
  {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
  (conn : RamifiedConnectionOperators M t N)

private theorem frameProjection_diff (hw : w.asIdeal.LiesOver v.asIdeal)
    (hϖ : Irreducible ϖ) (φ : tateRestrictedHom (v := v) (w := w) ϖ l k N) (I : Frame (k + 1)) :
    frameProjection ϖ v l (k + 1) N (tateRestrictedHomDiff M hw ϖ hϖ conn k φ) I =
      framedDeRhamDiff M (w := w) conn k (frameProjection ϖ v l k N φ) I := by
  let U := distAlgMultiVar hw ϖ hϖ l
  let ρ := distAlgAction M hw ϖ hϖ conn
  let : Module U N := Module.compHom N ρ.toRingHom
  let L := Finsupp.linearCombination U φ.val
  have hQ : qFactorialVal v.asIdeal.absNorm 1 = 0 := by
    simp only [qFactorialVal, Finset.Icc_self, Finset.sum_singleton, pow_one,
      Nat.div_eq_of_lt (HeightOneSpectrum.one_lt_absNorm v)]
  have hu : (localFactorialUnit M hw ϖ hϖ 1 : Localization.AtPrime w.asIdeal) = 1 := by
    simpa only [hQ, pow_zero, scalarFactorial_one M, map_one, mul_one] using
      localFactorialUnit_spec M hw ϖ hϖ 1
  suffices L (tateDiffOnBasis hw ϖ hϖ (frameIndex I)) =
      framedDeRhamDiff M (w := w) conn k (frameProjection ϖ v l k N φ) I from this
  rw [frameBoundary, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, Finsupp.linearCombination_single]
  have ha (i : Fin l) (x : N) : (distAlgMultiVarGen hw ϖ hϖ i 0 : U) • x =
      conn.op (Pi.single i 1) x := by
    exact (distAlgAction_gen M hw ϖ hϖ conn i 0 x).trans (by rw [pow_zero, hu, one_smul])
  rw [ha]
  rfl

private def frameMap (hw : w.asIdeal.LiesOver v.asIdeal) (hϖ : Irreducible ϖ) :
    tateRestrictedHomComplex M hw ϖ hϖ conn ⟶ framedDeRhamComplexWithConn M (w := w) conn where
  f k := ModuleCat.ofHom (frameProjection ϖ v l k N)
  comm' k m h := by
    have hm : k + 1 = m := h
    subst m
    dsimp only [tateRestrictedHomComplex, framedDeRhamComplexWithConn]
    rw [CochainComplex.of_d, CochainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun φ ↦
      funext fun I ↦ (frameProjection_diff ϖ M conn hw hϖ φ I).symm)

end FrameProjection

section ContractKernel

private theorem tateSplitOfContract {A : Type} [CommRing A]
    {C D : CochainComplex (ModuleCat.{u} A) ℕ} (p : C ⟶ D)
    (hp : ∀ k, Function.Surjective (p.f k).hom)
    (K : C ⟶ C) (hK : Homotopy K 0)
    (hpK : K ≫ p = 0)
    (hfix : ∀ k (x : C.X k), p.f k x = 0 → K.f k x = x) :
    Nonempty (HomotopyEquiv C D) := by
  let L := 𝟙 C - K
  have hker (k : ℕ) : (p.f k).hom.ker ≤ (L.f k).hom.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    have he : L.f k x = x - K.f k x := rfl
    exact he.trans (sub_eq_zero.mpr (hfix k x (LinearMap.mem_ker.mp hx)).symm)
  let s (k : ℕ) : D.X k ⟶ C.X k :=
    ModuleCat.ofHom ((p.f k).hom.liftOfSurjective (hp k) ⟨(L.f k).hom, hker k⟩)
  have hs (k) : p.f k ≫ s k = L.f k := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    LinearMap.equivOfSurjective_apply (hp k) (hker k))
  have hepi (k : ℕ) : Epi (p.f k) := (ModuleCat.epi_iff_surjective _).mpr (hp k)
  let q : D ⟶ C :=
    { f := s
      comm' := by
        intro i j _
        apply (cancel_epi (p.f i)).mp
        rw [← Category.assoc, hs, L.comm, ← Category.assoc, p.comm, Category.assoc, hs] }
  have hpq : p ≫ q = L := HomologicalComplex.hom_ext _ _ (fun k ↦ hs k)
  have hqp : q ≫ p = 𝟙 D := by
    have hh : p ≫ q ≫ p = p := by
      rw [← Category.assoc, hpq]
      dsimp only [L]
      rw [Preadditive.sub_comp, hpK, sub_zero, Category.id_comp]
    apply HomologicalComplex.hom_ext
    intro k
    apply (cancel_epi (p.f k)).mp
    rw [HomologicalComplex.id_f, Category.comp_id]
    exact congrArg (fun f : C ⟶ D ↦ f.f k) hh
  refine ⟨p, q, Homotopy.symm (Homotopy.equivSubZero.invFun ?_), Homotopy.ofEq hqp⟩
  rw [hpq, show 𝟙 C - L = K from sub_sub_cancel _ _]
  exact hK

end ContractKernel

section Matching

variable {A : Type} [CommRing A] {C D : CochainComplex (ModuleCat.{u} A) ℕ}

private theorem matchedLinear {X Y Z : ModuleCat.{u} A} (d : X ⟶ Y) (p : X ⟶ Z)
    (S : Submodule A X) (T : Submodule A Y)
    (solve : ∀ y : Y, ∃! x : X, x ∈ S ∧ p x = 0 ∧ y - d x ∈ T) :
    ∃ h : Y ⟶ X, ∀ y : Y, h y ∈ S ∧ p (h y) = 0 ∧ y - d (h y) ∈ T := by
  choose f hf using fun y ↦ (solve y).exists
  let g : Y →ₗ[A] X :=
    { toFun := f
      map_add' := by
        intro y z
        apply (solve (y + z)).unique (hf _)
        refine ⟨S.add_mem (hf y).1 (hf z).1, ?_, ?_⟩
        · rw [map_add, (hf y).2.1, (hf z).2.1, zero_add]
        · rw [map_add, add_sub_add_comm]
          exact T.add_mem (hf y).2.2 (hf z).2.2
      map_smul' := by
        intro a y
        rw [RingHom.id_apply]
        apply (solve (a • y)).unique (hf _)
        refine ⟨S.smul_mem a (hf y).1, ?_, ?_⟩
        · rw [map_smul, (hf y).2.1, smul_zero]
        · rw [map_smul, ← smul_sub]
          exact T.smul_mem a (hf y).2.2 }
  exact ⟨ModuleCat.ofHom g, hf⟩

private theorem matchingHomotopy (p : C ⟶ D) (T : ∀ k, Submodule A (C.X k))
    (h₀ : ∀ x : C.X 0, x ∈ T 0)
    (h : ∀ k, C.X (k + 1) ⟶ C.X k)
    (hs : ∀ k (y : C.X (k + 1)),
      h k y ∈ T k ∧ p.f k (h k y) = 0 ∧ y - C.d k (k + 1) (h k y) ∈ T (k + 1)) :
    ∃ K : C ⟶ C, Nonempty (Homotopy K 0) ∧ K ≫ p = 0 ∧
      ∀ k (x : C.X k), x - K.f k x ∈ T k := by
  let H (i j : ℕ) (hij : (ComplexShape.up ℕ).Rel j i) : C.X i ⟶ C.X j := by
    have he : j + 1 = i := hij
    subst i
    exact h j
  let K := Homotopy.nullHomotopicMap' (C := C) (D := C) H
  have hk (k : ℕ) (x : C.X (k + 1)) :
      K.f (k + 1) x = h (k + 1) (C.d (k + 1) (k + 2) x) + C.d k (k + 1) (h k x) := by
    rw [show K.f (k + 1) = _ from Homotopy.nullHomotopicMap'_f
      (C := C) (D := C) (k₂ := k) (k₁ := k + 1) (k₀ := k + 2) rfl rfl H]
    rfl
  refine ⟨K, ⟨Homotopy.nullHomotopy' H⟩, ?_, ?_⟩
  · apply HomologicalComplex.hom_ext
    intro k
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    suffices p.f k (K.f k x) = 0 from this
    cases k with
    | zero =>
      have he : K.f 0 = C.d 0 1 ≫ h 0 :=
        Homotopy.nullHomotopicMap'_f_of_not_rel_right (C := C) (D := C)
          (k₁ := 0) (k₀ := 1) rfl (fun i ↦ Nat.succ_ne_zero i) H
      rw [he, ModuleCat.comp_apply]
      exact (hs 0 _).2.1
    | succ k =>
      rw [hk, map_add, (hs (k + 1) _).2.1, zero_add, ← ModuleCat.comp_apply,
        ← p.comm, ModuleCat.comp_apply, (hs k x).2.1, map_zero]
  · rintro (_|k) x
    · exact h₀ _
    rw [hk, add_comm (h (k + 1) _) _, ← sub_sub]
    exact (T (k + 1)).sub_mem (hs k x).2.2 (hs (k + 1) _).1

private theorem tateMatchingEquiv (p : C ⟶ D)
    (hp : ∀ k, Function.Surjective (p.f k).hom)
    (T : ∀ k, Submodule A (C.X k)) (h₀ : ∀ x : C.X 0, x ∈ T 0)
    (solve : ∀ k (y : C.X (k + 1)), ∃! x : C.X k,
      x ∈ T k ∧ p.f k x = 0 ∧ y - C.d k (k + 1) x ∈ T (k + 1)) :
    Nonempty (HomotopyEquiv C D) := by
  choose h hs using fun k ↦ matchedLinear (C.d k (k + 1)) (p.f k) (T k) (T (k + 1)) (solve k)
  obtain ⟨K, ⟨hK⟩, hKp, hT⟩ := matchingHomotopy p T h₀ h hs
  apply tateSplitOfContract p hp K hK hKp
  intro k x hx
  have hz : p.f k (K.f k x) = 0 :=
    congrArg (fun f : C ⟶ D ↦ f.f k x) hKp
  have he : C.d k (k + 1) (K.f k x) = K.f (k + 1) (C.d k (k + 1) x) :=
    congrArg (fun f : C.X k ⟶ C.X (k + 1) ↦ f x) (K.comm k (k + 1))
  apply Eq.symm
  apply sub_eq_zero.mp
  apply (solve k 0).unique
  · refine ⟨hT k x, by rw [map_sub, hx, hz, sub_zero], ?_⟩
    rw [map_sub, he, zero_sub]
    exact (T _).neg_mem (hT (k + 1) _)
  · exact ⟨(T k).zero_mem, map_zero _, by rw [map_zero, sub_zero]; exact (T _).zero_mem⟩

end Matching

section FrameWords

private theorem tateWord_action {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N)
    (m : N) (xs : List (Fin l × ℕ)) :
    let p := residueChar v
    let Z := fun a : Fin l × ℕ ↦ distAlgMultiVarGen hw ϖ hϖ a.1 a.2
    ∃ (ν : Fin l → ℕ) (a : Localization.AtPrime w.asIdeal),
      (∑ i, ν i) = (xs.map (fun b ↦ p ^ b.2)).sum ∧
      distAlgAction M hw ϖ hϖ conn (xs.map Z).prod m = a • conn.op ν m := by
  dsimp only
  induction xs with
  | nil =>
    refine ⟨0, 1, ?_, ?_⟩
    · simp
    · simp only [List.map_nil, List.prod_nil, map_one, one_apply_eq_self, conn.op_zero,
        LinearMap.id_apply, one_smul]
  | cons x xs ih =>
    obtain ⟨ν, a, hν, ha⟩ := ih
    let μ : Fin l → ℕ := Pi.single x.1 (residueChar v ^ x.2)
    let u : Localization.AtPrime w.asIdeal := localFactorialUnit M hw ϖ hϖ (residueChar v ^ x.2)
    let c := ∏ i, ramifiedAddCoeff M (μ i) (ν i)
    refine ⟨μ + ν, a * (u * algebraMap (𝓞 H) (Localization.AtPrime w.asIdeal) c), ?_, ?_⟩
    · have hμ : ∑ i, μ i = residueChar v ^ x.2 := by
        rw [Finset.sum_eq_single x.1]
        · exact Pi.single_eq_same _ _
        · exact fun i _ h ↦ Pi.single_eq_of_ne h _
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      simp only [Pi.add_apply, Finset.sum_add_distrib, hμ, hν, List.map_cons, List.sum_cons]
    · rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ha, map_smul,
        distAlgAction_gen, conn.comp, mul_smul, mul_smul, IsScalarTower.algebraMap_smul]

end FrameWords

section TriangularRecursion

-- A row for a lower vertex has a unit pivot at the corresponding upper vertex.
-- The only possible additional lower term has strictly smaller weight.
private theorem tateRecSolve {I J W A U : Type} {N : Type u} [CommRing A] [CommRing U]
    [Algebra A U] [AddCommGroup N] [Module A N]
    (ρ : U →ₐ[A] Module.End A N) (Z : W → U) (w : W → ℕ)
    (r : I → ℕ) (s : J → ℕ) (y : J → N) (F : I → (I → N) → N)
    (row : ∀ i, (∀ x, F i x = 0) ∨ ∃ (j : J) (a : A), s j = r i ∧
      ((∀ x, F i x = a • y j) ∨
        ∃ (b : A) (xs : List W) (k : I),
          r k < r i ∧ (xs.map w).sum + r k = r i ∧
          ∀ x, F i x = a • y j + b • ρ (xs.map Z).prod (x k))) :
    ∃! x, ∀ i, x i = F i x := by
  classical
  have hF (i : I) (x z : I → N) (h : ∀ k, r k < r i → x k = z k) : F i x = F i z := by
    rcases row i with h₀ | ⟨j, a, _, h₁ | ⟨b, xs, k, hk, _, h₂⟩⟩
    · rw [h₀, h₀]
    · rw [h₁, h₁]
    · rw [h₂, h₂, h _ hk]
  let step (i : I) (f : ∀ k, (measure r).rel k i → N) : N :=
    F i fun k ↦ if h : r k < r i then f k h else 0
  let x := (measure r).wf.fix (C := fun _ ↦ N) step
  have hx (i : I) : x i = F i x := by
    rw [show x i = _ from WellFounded.fix_eq (C := fun _ ↦ N) (measure r).wf step i]
    exact hF i _ _ fun k hk ↦ dite_eq_left hk
  refine ⟨x, hx, fun z hz ↦ ?_⟩
  funext i
  induction i using WellFounded.induction (measure r).wf with
  | h i ih => exact (hz i).trans ((hF i z x ih).trans (hx i).symm)

-- Carry a word of generators through the induction. Each recursive step
-- transfers weight from the argument to this word, preserving the total
-- used in the cutoff for divisibility by a power of the uniformizer.
private theorem tateRecDecay {I J W A U : Type} {N : Type u} [CommRing A] [CommRing U]
    [Algebra A U] [AddCommGroup N] [Module A N]
    (ρ : U →ₐ[A] Module.End A N) (Z : W → U) (w : W → ℕ)
    (r : I → ℕ) (s : J → ℕ) (y : J → N) (x : I → N) (P : Submodule A N)
    (row : ∀ i, x i = 0 ∨ ∃ (j : J) (a : A), s j = r i ∧
      (x i = a • y j ∨
        ∃ (b : A) (xs : List W) (k : I),
          r k < r i ∧ (xs.map w).sum + r k = r i ∧
          x i = a • y j + b • ρ (xs.map Z).prod (x k)))
    (T : ℕ) (ht : ∀ j (xs : List W), T ≤ (xs.map w).sum + s j → ρ (xs.map Z).prod (y j) ∈ P) :
    ∀ i, T ≤ r i → x i ∈ P := by
  have h (i : I) (xs : List W) (hi : T ≤ (xs.map w).sum + r i) : ρ (xs.map Z).prod (x i) ∈ P := by
    induction i using WellFounded.induction (measure r).wf generalizing xs with
    | h i ih =>
      rcases row i with hz | ⟨j, a, hj, ha | ⟨b, ys, k, hk, hy, hb⟩⟩
      · rw [hz, map_zero]
        exact P.zero_mem
      · rw [ha, map_smul]
        exact P.smul_mem a (ht j xs (by omega))
      · have hh := ih k hk (xs ++ ys) (by rw [List.map_append, List.sum_append]; omega)
        rw [List.map_append, List.prod_append, map_mul, mul_apply_eq_comp] at hh
        rw [hb, map_add, map_smul, map_smul]
        exact P.add_mem (P.smul_mem a (ht j xs (by omega))) (P.smul_mem b hh)
  intro i hi
  simpa only [List.map_nil, List.prod_nil, map_one, one_apply_eq_self] using
    h i [] (by simpa only [List.map_nil, List.sum_nil, zero_add] using hi)

private theorem tateRestrictedSolve {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    {l : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (conn : RamifiedConnectionOperators M t N)
    (k : ℕ) (y : tateRestrictedHom (v := v) (w := w) ϖ l (k + 1) N)
    (G : TateMultiBasis l k → (TateMultiBasis l k → N) → N)
    (row : ∀ i, (∀ x, G i x = 0) ∨ ∃ (j : TateMultiBasis l (k + 1)) (a : Localization.AtPrime w.asIdeal),
      tateMultiBasisWeight (residueChar v) j = tateMultiBasisWeight (residueChar v) i ∧
      ((∀ x, G i x = a • y.val j) ∨
        ∃ (b : Localization.AtPrime w.asIdeal) (xs : List (Fin l × ℕ)) (m : TateMultiBasis l k),
          tateMultiBasisWeight (residueChar v) m < tateMultiBasisWeight (residueChar v) i ∧
          (xs.map (fun z ↦ residueChar v ^ z.2)).sum + tateMultiBasisWeight (residueChar v) m =
            tateMultiBasisWeight (residueChar v) i ∧
          ∀ x, G i x = a • y.val j + b • distAlgAction M hw ϖ hϖ conn
            (xs.map (fun z ↦ distAlgMultiVarGen hw ϖ hϖ z.1 z.2)).prod (x m))) :
    ∃! x : tateRestrictedHom (v := v) (w := w) ϖ l k N, ∀ i, x.val i = G i x.val := by
  let A := Localization.AtPrime w.asIdeal
  let ρ := distAlgAction M hw ϖ hϖ conn
  let Z (z : Fin l × ℕ) := distAlgMultiVarGen hw ϖ hϖ z.1 z.2
  let wZ (z : Fin l × ℕ) := residueChar v ^ z.2
  let r := tateMultiBasisWeight (residueChar v) (l := l) (k := k)
  let s := tateMultiBasisWeight (residueChar v) (l := l) (k := k + 1)
  obtain ⟨x, hx, hu⟩ := tateRecSolve ρ Z wZ r s y.val G row
  have hm : x ∈ tateRestrictedHomSubmodule (v := v) (w := w) ϖ l k N := by
    intro q
    let P := (LinearMap.lsmul A N (ϖ ^ q)).range
    obtain ⟨W, hW⟩ := y.property q
    obtain ⟨m, hm, a, ha⟩ := tate_local_dvd_factorial M hw ϖ hϖ q
    have cut (j : TateMultiBasis l (k + 1)) : ∃ T, ∀ xs : List (Fin l × ℕ),
        T ≤ (xs.map wZ).sum → ρ (xs.map Z).prod (y.val j) ∈ P := by
      obtain ⟨T, hT⟩ := ((conn.quasiNilpotent (y.val j) m hm).image fun ν ↦ ∑ i, ν i).bddAbove
      refine ⟨T + 1, fun xs hxs ↦ ?_⟩
      obtain ⟨ν, c, hν, hc⟩ := tateWord_action M hw ϖ hϖ conn (y.val j) xs
      have hex : ∃ n, conn.op ν (y.val j) = scalarFactorial M m • n := by
        by_contra h
        have hle : (∑ i, ν i) ≤ T := hT ⟨ν, h, rfl⟩
        rw [hν] at hle
        exact Nat.not_succ_le_self T (hxs.trans hle)
      obtain ⟨n, hn⟩ := hex
      dsimp only [ρ, Z]
      rw [hc, hn, ← IsScalarTower.algebraMap_smul A (scalarFactorial M m),
        ha, mul_smul, smul_comm _ (ϖ ^ q)]
      exact ⟨_, rfl⟩
    choose t ht using cut
    obtain ⟨T, hT⟩ := ((finite_tateWeight_lt (residueChar_prime v).one_lt l (k + 1) W).image t).bddAbove
    refine ⟨W + T, fun i hi ↦ ?_⟩
    suffices x i ∈ P by
      obtain ⟨z, hz⟩ := this
      exact ⟨z, hz.symm⟩
    refine tateRecDecay ρ Z wZ r s y.val x P ?_ (W + T) ?_ i hi
    · intro b
      rw [hx b]
      rcases row b with hz | ⟨j, c, hj, hc | ⟨d, xs, n, hn, he, hh⟩⟩
      · exact Or.inl (hz x)
      · exact Or.inr ⟨j, c, hj, Or.inl (hc x)⟩
      · exact Or.inr ⟨j, c, hj, Or.inr ⟨d, xs, n, hn, he, hh x⟩⟩
    · intro j xs hxs
      by_cases hj : W ≤ s j
      · obtain ⟨n, hn⟩ := hW j hj
        rw [hn, map_smul]
        exact ⟨_, rfl⟩
      have hle : t j ≤ T := hT ⟨j, lt_of_not_ge hj, rfl⟩
      exact ht j xs (by omega)
  exact ⟨⟨x, hm⟩, hx, fun z hz ↦ Subtype.ext (hu z.val hz)⟩

end TriangularRecursion

section FramePairs

variable {l k : ℕ}
local notation "Posn" => Fin l × ℕ
local notation "Es" => Fin l → Finset ℕ
local notation "Bs" => Fin l → (ℕ →₀ ℕ)

-- Use the greatest active pair (e_{i, j + 1}, b_{i, j}). The unpaired
-- generators e_{i, 0} give exactly the ordinary differential forms.
private def frameLast (E : Es) (B : Bs) (a : Posn) :=
  ∀ b : Posn, tateCode a < tateCode b → b.2 + 1 ∉ E b.1 ∧ B b.1 b.2 = 0

private def frameTop (E : Es) (B : Bs) (a : Posn) :=
  frameLast E B a ∧ a.2 + 1 ∉ E a.1 ∧ B a.1 a.2 ≠ 0

private def frameLow (i : TateMultiBasis l k) :=
  ∃ a : Posn, frameLast (tateE i) (tateB i) a ∧ a.2 + 1 ∈ tateE i a.1

private def framePair (i : TateMultiBasis l k) (j : TateMultiBasis l (k + 1)) :=
  ∃ a, frameTop (tateE j) (tateB j) a ∧
    tateE i = tateFlip (tateE j) (tateNext a) ∧ tateB i = tateLower (tateB j) a

private theorem frameNext_eq (a b : Posn) : tateNext a = tateNext b ↔ a = b := by
  simp only [tateNext, Prod.ext_iff, Nat.add_right_cancel_iff]

private theorem frameNext_mem (E : Es) (a b : Posn) :
    b.2 + 1 ∈ tateFlip E (tateNext a) b.1 ↔
      if b = a then b.2 + 1 ∉ E b.1 else b.2 + 1 ∈ E b.1 := by
  simpa only [frameNext_eq] using! tateFlip_mem E (tateNext a) (tateNext b)

private theorem frameLast_flip {E : Es} {B : Bs} {a : Posn} (h : frameLast E B a) :
    frameLast (tateFlip E (tateNext a)) (tateLower B a) a ∧
    frameLast (tateFlip E (tateNext a)) (B + tateAtom a 1) a := by
  constructor <;> intro b hb <;>
    have hn : b ≠ a := fun e ↦ hb.ne (congrArg tateCode e.symm)
  · rw [frameNext_mem, tateLower_apply, ite_eq_right hn, ite_eq_right hn]
    exact h b hb
  · rw [frameNext_mem, tateAtom_apply, ite_eq_right hn, ite_eq_right hn, add_zero]
    exact h b hb

private theorem framePair_low {i : TateMultiBasis l k} {j : TateMultiBasis l (k + 1)}
    {a : Posn} (h : frameTop (tateE j) (tateB j) a)
    (he : tateE i = tateFlip (tateE j) (tateNext a)) (hb : tateB i = tateLower (tateB j) a) :
    frameLast (tateE i) (tateB i) a ∧ a.2 + 1 ∈ tateE i a.1 := by
  rw [he, hb, frameNext_mem, ite_eq_left rfl]
  exact ⟨(frameLast_flip h.1).1, h.2.1⟩

private theorem framePair_unique {i : TateMultiBasis l k} {j j' : TateMultiBasis l (k + 1)}
    (h : framePair i j) (h' : framePair i j') : j = j' := by
  obtain ⟨a, ha, he, hb⟩ := h
  obtain ⟨b, hb', he', hc⟩ := h'
  obtain ⟨hl, hm⟩ := framePair_low ha he hb
  obtain ⟨hl', hm'⟩ := framePair_low hb' he' hc
  have hab : a = b := tateCode_inj (le_antisymm
    (le_of_not_gt fun u ↦ (hl' a u).1 hm) (le_of_not_gt fun u ↦ (hl b u).1 hm'))
  subst b
  have hE : tateE j = tateE j' := by
    have hu := congrArg (tateFlip · (tateNext a)) (he.symm.trans he')
    rwa [tateFlip_twice, tateFlip_twice] at hu
  have hB : tateB j = tateB j' := by
    have hu := congrArg (· + tateAtom a 1) (hb.symm.trans hc)
    rwa [tateLower_add _ _ ha.2.2, tateLower_add _ _ hb'.2.2] at hu
  exact Subtype.ext (funext fun z ↦ tateComponent_ext (Prod.ext (congrFun hE z) (congrFun hB z)))

private theorem framePair_exists {i : TateMultiBasis l k} (hi : frameLow i) :
    ∃ j, framePair i j := by
  obtain ⟨a, hl, he⟩ := hi
  have hd : tateDeg (tateFlip (tateE i) (tateNext a)) (tateB i + tateAtom a 1) = k + 1 := by
    have hc := tateCard_flip (tateE i) (tateNext a)
    rw [ite_eq_left (show (tateNext a).2 ∈ tateE i (tateNext a).1 from he)] at hc
    have h := tateDeg_eq i
    rw [tateDeg] at h ⊢
    rw [tateAtom_length]
    omega
  refine ⟨tatePack _ _ hd, a, ⟨(frameLast_flip hl).2, ?_, ?_⟩,
    (tateFlip_twice _ _).symm, (tateLower_up _ _).symm⟩
  · suffices a.2 + 1 ∉ tateFlip (tateE i) (tateNext a) a.1 from this
    rw [frameNext_mem, ite_eq_left rfl]
    exact not_not.mpr he
  · suffices (tateB i + tateAtom a 1) a.1 a.2 ≠ 0 from this
    rw [tateAtom_apply, ite_eq_left rfl]
    omega

private theorem frameInsert_degree {E : Es} {B : Bs} {a z : Posn}
    (hd : tateDeg E B = k + 1) (hb : B a.1 a.2 ≠ 0) (he : z.2 ∉ E z.1) :
    tateDeg (tateFlip E z) (tateLower B a) = k := by
  have hc := tateCard_flip E z
  rw [ite_eq_right he] at hc
  have hl := tateLower_len B a hb
  rw [tateDeg] at hd ⊢
  omega

private theorem frameTop_pair {j : TateMultiBasis l (k + 1)} {a : Posn}
    (h : frameTop (tateE j) (tateB j) a) : ∃ i, framePair i j := by
  have hd := frameInsert_degree (z := tateNext a) (a := a) (tateDeg_eq j) h.2.2 h.2.1
  exact ⟨tatePack _ _ hd, a, h, rfl, rfl⟩

private theorem frameTop_notLow {i : TateMultiBasis l k} {a : Posn}
    (h : frameTop (tateE i) (tateB i) a) : ¬frameLow i := by
  rintro ⟨b, hl, he⟩
  rcases lt_trichotomy (tateCode a) (tateCode b) with e|e|e
  · exact (h.1 b e).1 he
  · obtain rfl := tateCode_inj e
    exact h.2.1 he
  · exact h.2.2 (hl a e).2

private theorem frameIndex_notLow (I : {I : Finset (Fin l) // I.card = k}) :
    ¬frameLow (frameIndex I) := by
  rintro ⟨a, _, h⟩
  have hm : a.2 + 1 ∈ (frameComponent I.1 a.1).2.1.1 := h
  rw [frameComponent] at hm
  by_cases hI : a.1 ∈ I.1
  · erw [ite_eq_left hI] at hm
    exact Nat.succ_ne_zero _ (Finset.mem_singleton.mp hm)
  · erw [ite_eq_right hI] at hm
    exact Finset.notMem_empty _ hm

private theorem frameClassify (i : TateMultiBasis l k) (hi : ¬frameLow i)
    (ht : ¬∃ a, frameTop (tateE i) (tateB i) a) :
    ∃ I, frameIndex I = i := by
  classical
  have hnone (b : Posn) : b.2 + 1 ∉ tateE i b.1 ∧ tateB i b.1 b.2 = 0 := by
    let s := (Finset.univ ×ˢ tateSites (tateE i) (tateB i)).image
      (fun z : Posn ↦ (z.1, z.2 - 1)) ∪ (Finset.univ ×ˢ tateSites (tateE i) (tateB i))
    let P := fun z : Posn ↦ z.2 + 1 ∈ tateE i z.1 ∨ tateB i z.1 z.2 ≠ 0
    have hs (z : Posn) (hz : P z) : z ∈ s.filter P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, hz⟩
      rcases hz with he|hb
      · exact Or.inl (Finset.mem_image.mpr ⟨tateNext z, Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_univ _,
          Finset.mem_union.mpr (Or.inl he)⟩⟩, rfl⟩)
      · exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨z.1, Finset.mem_univ _, Finset.mem_union.mpr (Or.inr (Finsupp.mem_support_iff.mpr hb))⟩⟩)
    by_contra hn
    obtain ⟨a, ha, hm⟩ := Finset.exists_max_image (s.filter P) tateCode
      ⟨b, hs b (by dsimp only [P]; tauto)⟩
    have hl : frameLast (tateE i) (tateB i) a := by
      intro z hz
      have hu : ¬P z := fun e ↦ hz.not_ge (hm z (hs z e))
      dsimp only [P] at hu
      tauto
    have he : a.2 + 1 ∉ tateE i a.1 := fun h ↦ hi ⟨a, hl, h⟩
    exact ht ⟨a, hl, he, ((Finset.mem_filter.mp ha).2 : P a).resolve_left he⟩
  let I := Finset.univ.filter fun z ↦ 0 ∈ tateE i z
  have hf : frameComponent I = i.1 := by
    funext z
    apply tateComponent_ext
    have hb : tateB i z = 0 := Finsupp.ext fun j ↦ (hnone (z, j)).2
    have he : (frameComponent I z).2.1.1 = tateE i z := by
      ext j
      cases j with
      | zero =>
        have hz : z ∈ I ↔ 0 ∈ tateE i z := by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [frameComponent, ← hz]
        by_cases h : z ∈ I
        · erw [ite_eq_left h]
          exact iff_of_true (Finset.mem_singleton_self _) h
        · erw [ite_eq_right h]
          exact iff_of_false (Finset.notMem_empty _) h
      | succ j =>
        have hn : j + 1 ∉ tateE i z := (hnone (z, j)).1
        rw [frameComponent]
        by_cases h : z ∈ I
        · erw [ite_eq_left h]
          exact iff_of_false (fun u ↦ Nat.succ_ne_zero _ (Finset.mem_singleton.mp u)) hn
        · erw [ite_eq_right h]
          exact iff_of_false (Finset.notMem_empty _) hn
    refine Prod.ext he ?_
    suffices (frameComponent I z).2.1.2 = tateB i z from this
    rw [hb, frameComponent]
    by_cases h : z ∈ I
    · erw [ite_eq_left h]
    · erw [ite_eq_right h]
  have hc := i.2
  rw [← hf] at hc
  simp only [frameDegree, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Nat.cast_id] at hc
  exact ⟨⟨I, hc⟩, Subtype.ext hf⟩

private def frameWeight (p : ℕ) (E : Es) (B : Bs) :=
  ∑ i, ((∑ j ∈ E i, p ^ j) + (B i).sum (fun j m ↦ m * p ^ (j + 1)))

private theorem frameWeight_insert (p : ℕ) (E : Es) (B : Bs) (a : Posn) (j : ℕ)
    (hb : B a.1 a.2 ≠ 0) (he : j ∉ E a.1) :
    frameWeight p (tateFlip E (a.1, j)) (tateLower B a) + p ^ (a.2 + 1) =
      frameWeight p E B + p ^ j := by
  let f (E : Es) (B : Bs) (i : Fin l) :=
    (∑ j ∈ E i, p ^ j) + (B i).sum (fun j m ↦ m * p ^ (j + 1))
  let s := Finset.univ.erase a.1
  have hs : ∑ i ∈ s, f (tateFlip E (a.1, j)) (tateLower B a) i = ∑ i ∈ s, f E B i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hn : i ≠ a.1 := Finset.ne_of_mem_erase hi
    simp only [f, tateFlip, tateLower, Function.update_of_ne hn]
  have ha : f (tateFlip E (a.1, j)) (tateLower B a) a.1 + p ^ (a.2 + 1) =
      f E B a.1 + p ^ j := by
    simp only [f, tateFlip, tateLower, Function.update_self, ite_eq_right he, Finset.sum_insert he]
    have := decFinsupp_weight p (B a.1) (Finsupp.mem_support_iff.mpr hb)
    omega
  dsimp only [s] at hs
  rw [frameWeight, frameWeight,
    ← Finset.add_sum_erase _ (f (tateFlip E (a.1, j)) (tateLower B a)) (Finset.mem_univ a.1),
    ← Finset.add_sum_erase _ (f E B) (Finset.mem_univ a.1), hs]
  omega

private theorem framePair_weight (p : ℕ) {i : TateMultiBasis l k} {j : TateMultiBasis l (k + 1)}
    (h : framePair i j) : tateMultiBasisWeight p j = tateMultiBasisWeight p i := by
  obtain ⟨a, ha, he, hb⟩ := h
  suffices frameWeight p (tateE j) (tateB j) = frameWeight p (tateE i) (tateB i) from this
  rw [he, hb]
  exact (Nat.add_right_cancel (frameWeight_insert p _ _ a _ ha.2.2 ha.2.1)).symm

private theorem frameOther_main {E : Es} {B : Bs} {a z : Posn}
    (h : frameTop E B a) (hz : z ≠ a) (he : z.2 ∈ E z.1 ∨ B z.1 z.2 ≠ 0) :
    frameTop (tateFlip E z) B a ∧ frameTop (tateFlip E z) (tateLower B z) a := by
  have hne (b : Posn) (hb : tateCode a ≤ tateCode b) : tateNext b ≠ z := by
    rintro rfl
    have ht : tateCode b < tateCode (tateNext b) :=
      Nat.pair_lt_pair_right _ (Nat.lt_succ_self _)
    rcases he with he|he
    · rcases hb.eq_or_lt with e|e
      · obtain rfl := tateCode_inj e
        exact h.2.1 he
      · exact (h.1 b e).1 he
    · exact he (h.1 _ (hb.trans_lt ht)).2
  have hf (b : Posn) (hb : tateCode a ≤ tateCode b) : b.2 + 1 ∉ tateFlip E z b.1 := by
    have hh := tateFlip_mem E z (tateNext b)
    rw [ite_eq_right (hne b hb)] at hh
    intro H
    rcases hb.eq_or_lt with e|e
    · obtain rfl := tateCode_inj e
      exact h.2.1 (hh.mp H)
    · exact (h.1 b e).1 (hh.mp H)
  refine ⟨⟨fun b hb ↦ ⟨hf b hb.le, (h.1 b hb).2⟩, hf a le_rfl, h.2.2⟩,
    ⟨?_, hf a le_rfl, ?_⟩⟩
  · intro b hb
    refine ⟨hf b hb.le, ?_⟩
    rw [tateLower_apply]
    have := (h.1 b hb).2
    split <;> omega
  · rw [tateLower_apply, ite_eq_right hz.symm]
    exact h.2.2

private theorem frameOther_tail {E : Es} {B : Bs} {a z : Posn}
    (h : frameTop E B a) (hz : z ≠ a) (hb : B z.1 z.2 ≠ 0) :
    frameTop (tateFlip E (tateNext z)) (tateLower B z) a := by
  have hle : tateCode z ≤ tateCode a := le_of_not_gt fun e ↦ hb (h.1 z e).2
  refine ⟨?_, ?_, ?_⟩
  · intro b hl
    have hn : b ≠ z := fun e ↦ (hle.trans_lt hl).ne (congrArg tateCode e.symm)
    rw [frameNext_mem, tateLower_apply, ite_eq_right hn, ite_eq_right hn]
    exact h.1 b hl
  · rw [frameNext_mem, ite_eq_right hz.symm]
    exact h.2.1
  · rw [tateLower_apply, ite_eq_right hz.symm]
    exact h.2.2

variable {U : Type} [CommRing U] {N : Type u} [AddCommGroup N] [Module U N]

private theorem frameCell_zero (x : TateMultiBasis l k → N)
    (hx : ∀ i, ¬frameLow i → x i = 0) {E : Es} {B : Bs} {a : Posn}
    (h : frameTop E B a) (r : U) :
    Finsupp.linearCombination U x (tateCell k E B r) = 0 := by
  rw [tateCell]
  split
  · rename_i hd
    have ht : frameTop (tateE (tatePack E B hd)) (tateB (tatePack E B hd)) a := h
    rw [Finsupp.linearCombination_single, hx _ (frameTop_notLow ht), smul_zero]
  · rw [map_zero]

private theorem frameBoundary_other (p : ℕ) (X : Fin l → ℕ → U) (Y : Posn → U)
    (x : TateMultiBasis l k → N) (hx : ∀ i, ¬frameLow i → x i = 0)
    {E : Es} {B : Bs} {a : Posn} (h : frameTop E B a) :
    Finsupp.linearCombination U x
      (∑ z ∈ Finset.univ ×ˢ tateSites E B,
        (tateSign ℤ E z • tateMain p k X E B z -
          tateSign ℤ E (tateNext z) • tateTail k Y E B z)) =
    tateSign ℤ E a • Finsupp.linearCombination U x (tateMain p k X E B a) -
      tateSign ℤ E (tateNext a) • Finsupp.linearCombination U x (tateTail k Y E B a) := by
  have ha : a ∈ Finset.univ ×ˢ tateSites E B := Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_univ _,
      Finset.mem_union.mpr (Or.inr (Finsupp.mem_support_iff.mpr h.2.2))⟩⟩
  rw [map_sum, Finset.sum_eq_single_of_mem a ha, map_sub, map_zsmul, map_zsmul]
  intro z _ hz
  have hm : Finsupp.linearCombination U x (tateMain p k X E B z) = 0 := by
    rw [tateMain]
    split
    · exact frameCell_zero x hx (frameOther_main h hz (Or.inl ‹_›)).1 _
    split
    · exact map_zero _
    exact frameCell_zero x hx (frameOther_main h hz (Or.inr ‹_›)).2 _
  have ht : Finsupp.linearCombination U x (tateTail k Y E B z) = 0 := by
    rw [tateTail]
    split
    · exact map_zero _
    split
    · exact map_zero _
    exact frameCell_zero x hx (frameOther_tail h hz ‹_›) _
  rw [map_sub, map_zsmul, map_zsmul, hm, ht, smul_zero, smul_zero, sub_zero]

end FramePairs

section FrameRows

private theorem frameSolve_unit {A : Type} [CommRing A] (N : Type u)
    [AddCommGroup N] [Module A N] (s t : ℤ) (ht : t * t = 1) (c : A) (hc : IsUnit c) :
    ∃ r q : A, ∀ x y z : N, y = s • z - t • (c • x) ↔ x = r • y + q • z := by
  obtain ⟨u, rfl⟩ := hc
  let d : A := (↑u⁻¹ : A) * t
  have hd : d * ((t : A) * (u : A)) = 1 := by
    rw [show d = (↑u⁻¹ : A) * t from rfl, ← mul_assoc, mul_assoc (↑u⁻¹ : A) (t : A) (t : A),
      ← Int.cast_mul, ht, Int.cast_one, mul_one, Units.inv_mul]
  refine ⟨-d, d * s, fun x y z ↦ ?_⟩
  rw [← Int.cast_smul_eq_zsmul A, ← Int.cast_smul_eq_zsmul A t, ← mul_smul,
    neg_smul, mul_smul d, add_comm, ← sub_eq_add_neg, ← smul_sub]
  constructor
  · intro h
    rw [h, sub_sub_cancel, ← mul_smul, hd, one_smul]
  · intro h
    rw [h, ← mul_smul, mul_comm _ d, hd, one_smul, sub_sub_cancel]

variable {l k p : ℕ} {A U : Type} [CommRing A] [CommRing U] [Algebra A U]
  {N : Type u} [AddCommGroup N] [Module A N]
local notation "Posn" => Fin l × ℕ
local notation "Chains" n => (TateMultiBasis l n →₀ U)

private def frameEval (ρ : U →ₐ[A] Module.End A N) (x : TateMultiBasis l k → N)
    (z : Chains k) : N := z.sum fun i r ↦ ρ r (x i)

private theorem frameMain_term (hp : 1 < p) (X : Fin l → ℕ → U)
    (ρ : U →ₐ[A] Module.End A N) (j : TateMultiBasis l (k + 1)) (a : Posn)
    (h : frameTop (tateE j) (tateB j) a) :
    let f := fun x ↦ frameEval ρ x (tateMain p k X (tateE j) (tateB j) a)
    (∀ x : TateMultiBasis l k → N, (∀ i, ¬frameLow i → x i = 0) → f x = 0) ∨
    ∃ (xs : List (Fin l × ℕ)) (m : TateMultiBasis l k),
      tateMultiBasisWeight p m < tateMultiBasisWeight p j ∧
      (xs.map (fun z ↦ p ^ z.2)).sum + tateMultiBasisWeight p m = tateMultiBasisWeight p j ∧
      ∀ x, f x = ρ (xs.map fun z ↦ X z.1 z.2).prod (x m) := by
  let : Module U N := Module.compHom N ρ.toRingHom
  let L (x : TateMultiBasis l k → N) := Finsupp.linearCombination U x
  have heval (x : TateMultiBasis l k → N) (z : Chains k) : frameEval ρ x z = L x z := rfl
  dsimp only
  by_cases he : a.2 ∈ tateE j a.1
  · left
    intro x hx
    rw [heval, tateMain, ite_eq_left he]
    have ht : frameTop (tateFlip (tateE j) a) (tateB j) a := by
      refine ⟨?_, ?_, h.2.2⟩
      · intro b hb
        have hn : tateNext b ≠ a := by
          have hh : tateCode b < tateCode (tateNext b) :=
            Nat.pair_lt_pair_right _ (Nat.lt_succ_self _)
          exact fun e ↦ (hb.trans hh).ne (congrArg tateCode e.symm)
        have hh := tateFlip_mem (tateE j) a (tateNext b)
        rw [ite_eq_right hn] at hh
        exact ⟨mt hh.mp (h.1 b hb).1, (h.1 b hb).2⟩
      · have hn : tateNext a ≠ a := fun e ↦ Nat.succ_ne_self _ (congrArg Prod.snd e)
        have hh := tateFlip_mem (tateE j) a (tateNext a)
        rw [ite_eq_right hn] at hh
        exact mt hh.mp h.2.1
    exact frameCell_zero x hx ht _
  · right
    have hd := frameInsert_degree (a := a) (z := a) (tateDeg_eq j) h.2.2 he
    let m := tatePack _ _ hd
    have hw : tateMultiBasisWeight p m + p ^ (a.2 + 1) =
        tateMultiBasisWeight p j + p ^ a.2 :=
      frameWeight_insert p (tateE j) (tateB j) a a.2 h.2.2 he
    have hw' : (p - 1) * p ^ a.2 + tateMultiBasisWeight p m = tateMultiBasisWeight p j := by
      rw [pow_succ'] at hw
      have ht : (p - 1) * p ^ a.2 + p ^ a.2 = p * p ^ a.2 := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      omega
    have hpos : 0 < (p - 1) * p ^ a.2 := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    refine ⟨List.replicate (p - 1) a, m, by omega, ?_, ?_⟩
    · simpa only [List.map_replicate, List.sum_replicate, smul_eq_mul] using hw'
    · intro x
      rw [heval, tateMain, ite_eq_right he, ite_eq_right h.2.2, tateCell, dite_eq_left hd,
        List.map_replicate, List.prod_replicate]
      exact Finsupp.linearCombination_single U (v := x) (X a.1 a.2 ^ (p - 1)) m

private theorem frameEval_pivot (p : ℕ) (X : Fin l → ℕ → U) (c : ℕ → A)
    (ρ : U →ₐ[A] Module.End A N) (i : TateMultiBasis l k) (j : TateMultiBasis l (k + 1))
    (a : Posn) (h : frameTop (tateE j) (tateB j) a)
    (he : tateE i = tateFlip (tateE j) (tateNext a)) (hb : tateB i = tateLower (tateB j) a)
    (x : TateMultiBasis l k → N) (hx : ∀ m, ¬frameLow m → x m = 0) :
    let E := tateE j
    let B := tateB j
    frameEval ρ x (∑ z ∈ Finset.univ ×ˢ tateSites E B,
        (tateSign ℤ E z • tateMain p k X E B z -
          tateSign ℤ E (tateNext z) • tateTail k (fun z ↦ algebraMap A U (c z.2)) E B z)) =
      tateSign ℤ E a • frameEval ρ x (tateMain p k X E B a) -
        tateSign ℤ E (tateNext a) • (c a.2 • x i) := by
  let : Module U N := Module.compHom N ρ.toRingHom
  dsimp only
  refine (frameBoundary_other p X (fun z ↦ algebraMap A U (c z.2)) x hx h).trans ?_
  rw [tateTail, ite_eq_right h.2.2, ite_eq_right h.2.1, ← he, ← hb, tateCell_pack,
    Finsupp.linearCombination_single]
  have hs : algebraMap A U (c a.2) • x i = c a.2 • x i := by
    suffices ρ (algebraMap A U (c a.2)) (x i) = c a.2 • x i from this
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  rw [hs]
  rfl

private def frameRule (p : ℕ) (X : Fin l → ℕ → U) (ρ : U →ₐ[A] Module.End A N)
    (y : TateMultiBasis l (k + 1) → N) (i : TateMultiBasis l k)
    (f : (TateMultiBasis l k → N) → N) :=
  (∀ x, f x = 0) ∨ ∃ (j : TateMultiBasis l (k + 1)) (r : A),
    tateMultiBasisWeight p j = tateMultiBasisWeight p i ∧
    ((∀ x, f x = r • y j) ∨
      ∃ (q : A) (xs : List (Fin l × ℕ)) (m : TateMultiBasis l k),
        tateMultiBasisWeight p m < tateMultiBasisWeight p i ∧
        (xs.map (fun z ↦ p ^ z.2)).sum + tateMultiBasisWeight p m = tateMultiBasisWeight p i ∧
        ∀ x, f x = r • y j + q • ρ (xs.map fun z ↦ X z.1 z.2).prod (x m))

private theorem frameRule_exists (hp : 1 < p) (X : Fin l → ℕ → U) (c : ℕ → A)
    (hc : ∀ j, IsUnit (c j)) (ρ : U →ₐ[A] Module.End A N)
    (D : (TateMultiBasis l k → N) → TateMultiBasis l (k + 1) → N)
    (hD : ∀ x j, D x j = frameEval ρ x (∑ z ∈ Finset.univ ×ˢ tateSites (tateE j) (tateB j),
        (tateSign ℤ (tateE j) z • tateMain p k X (tateE j) (tateB j) z -
          tateSign ℤ (tateE j) (tateNext z) •
            tateTail k (fun b ↦ algebraMap A U (c b.2)) (tateE j) (tateB j) z)))
    (y : TateMultiBasis l (k + 1) → N) (i : TateMultiBasis l k) :
    ∃ f, frameRule p X ρ y i f ∧
      (¬frameLow i → ∀ x, f x = 0) ∧
      ∀ j, framePair i j → ∀ x : TateMultiBasis l k → N, (∀ m, ¬frameLow m → x m = 0) →
        (y j = D x j ↔ x i = f x) := by
  by_cases hi : frameLow i
  · obtain ⟨j, hij⟩ := framePair_exists hi
    have hw := framePair_weight p hij
    obtain ⟨a, ha, he, hb⟩ := hij
    obtain ⟨r, q, hs⟩ := frameSolve_unit N (tateSign ℤ (tateE j) a)
      (tateSign ℤ (tateE j) (tateNext a)) (tateSign_sq _ _) _ (hc a.2)
    have heq (x : TateMultiBasis l k → N) (hx : ∀ m, ¬frameLow m → x m = 0) :
        y j = D x j ↔ x i = r • y j +
          q • frameEval ρ x (tateMain p k X (tateE j) (tateB j) a) := by
      rw [hD, frameEval_pivot p X c ρ i j a ha he hb x hx]
      exact hs _ _ _
    have hu (b) (h : framePair i b) : b = j := framePair_unique h ⟨a, ha, he, hb⟩
    rcases frameMain_term hp X ρ j a ha with hz|⟨xs, m, hm, hwt, ht⟩
    · refine ⟨fun _ ↦ r • y j, Or.inr ⟨j, r, hw, Or.inl (fun _ ↦ rfl)⟩,
        fun h ↦ (h hi).elim, fun b h x hx ↦ ?_⟩
      dsimp only at hz
      rw [hu b h, heq x hx, hz x hx, smul_zero, add_zero]
    · rw [hw] at hm hwt
      refine ⟨fun x ↦ r • y j + q • ρ (xs.map fun z ↦ X z.1 z.2).prod (x m),
        Or.inr ⟨j, r, hw, Or.inr ⟨q, xs, m, hm, hwt, fun _ ↦ rfl⟩⟩,
        fun h ↦ (h hi).elim, fun b h x hx ↦ ?_⟩
      dsimp only at ht
      rw [hu b h, heq x hx, ht x]
  · refine ⟨fun _ ↦ 0, Or.inl (fun _ ↦ rfl), fun _ _ ↦ rfl, ?_⟩
    rintro j ⟨a, ha, he, hb⟩
    exact (hi ⟨a, framePair_low ha he hb⟩).elim

end FrameRows

section FrameSolutions

variable {l k : ℕ} {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (ϖ : Localization.AtPrime w.asIdeal)

private def frameComplement (v : HeightOneSpectrum (𝓞 F)) (l k : ℕ) (N : Type u)
    [AddCommGroup N] [Module (Localization.AtPrime w.asIdeal) N] :
    Submodule (Localization.AtPrime w.asIdeal) (tateRestrictedHom (v := v) (w := w) ϖ l k N) where
  carrier := {x | ∀ j, (∃ a, frameTop (tateE j) (tateB j) a) → x.val j = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' {x y} hx hy j hj := by
    suffices x.val j + y.val j = 0 from this
    rw [hx j hj, hy j hj, add_zero]
  smul_mem' r x hx j hj := by
    suffices r • x.val j = 0 from this
    rw [hx j hj, smul_zero]

private theorem frameSupport {N : Type u} [AddCommGroup N] [Module (Localization.AtPrime w.asIdeal) N]
    (x : tateRestrictedHom (v := v) (w := w) ϖ l k N) :
    (x ∈ frameComplement ϖ v l k N ∧ frameProjection ϖ v l k N x = 0) ↔
      ∀ i, ¬frameLow i → x.val i = 0 := by
  constructor
  · rintro ⟨hx, hp⟩ i hi
    by_cases ht : ∃ a, frameTop (tateE i) (tateB i) a
    · exact hx i ht
    obtain ⟨I, rfl⟩ := frameClassify i hi ht
    exact congrFun hp I
  · intro hx
    refine ⟨?_, funext fun I ↦ hx _ (frameIndex_notLow I)⟩
    rintro i ⟨a, ha⟩
    exact hx i (frameTop_notLow ha)

private theorem frameComplement_zero {N : Type u} [AddCommGroup N] [Module (Localization.AtPrime w.asIdeal) N]
    (x : tateRestrictedHom (v := v) (w := w) ϖ l 0 N) :
    x ∈ frameComplement ϖ v l 0 N := by
  rintro i ⟨a, ha⟩
  exact (ha.2.2 (by rw [tateSmall_B i (by omega), Finsupp.zero_apply])).elim

private theorem frameFixed_iff {N : Type u} [AddCommGroup N] [Module (Localization.AtPrime w.asIdeal) N]
    (D : (TateMultiBasis l k → N) → TateMultiBasis l (k + 1) → N)
    (d : tateRestrictedHom (v := v) (w := w) ϖ l k N →
      tateRestrictedHom (v := v) (w := w) ϖ l (k + 1) N)
    (hd : ∀ x j, (d x).val j = D x.val j)
    (y : tateRestrictedHom (v := v) (w := w) ϖ l (k + 1) N)
    (G : TateMultiBasis l k → (TateMultiBasis l k → N) → N)
    (hz : ∀ i, ¬frameLow i → ∀ x, G i x = 0)
    (he : ∀ i j, framePair i j → ∀ x : TateMultiBasis l k → N, (∀ m, ¬frameLow m → x m = 0) →
      (y.val j = D x j ↔ x i = G i x))
    (x : tateRestrictedHom (v := v) (w := w) ϖ l k N) :
    (x ∈ frameComplement ϖ v l k N ∧ frameProjection ϖ v l k N x = 0 ∧
      y - d x ∈ frameComplement ϖ v l (k + 1) N) ↔ ∀ i, x.val i = G i x.val := by
  rw [← and_assoc, frameSupport]
  constructor
  · rintro ⟨hx, hy⟩ i
    by_cases hi : frameLow i
    · obtain ⟨j, hij⟩ := framePair_exists hi
      apply (he i j hij x.val hx).mp
      obtain ⟨a, ha, _⟩ := hij
      have hh : y.val j - (d x).val j = 0 := hy j ⟨a, ha⟩
      rwa [sub_eq_zero, hd] at hh
    · rw [hx _ hi, hz _ hi]
  · intro hx
    have hs (i) (hi : ¬frameLow i) : x.val i = 0 := (hx i).trans (hz i hi _)
    refine ⟨hs, ?_⟩
    rintro j ⟨a, ha⟩
    obtain ⟨i, hij⟩ := frameTop_pair ha
    suffices y.val j - (d x).val j = 0 from this
    rw [sub_eq_zero, hd]
    exact (he i j hij x.val hs).mpr (hx i)

variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
  [Algebra (Localization.AtPrime w.asIdeal) R]
  [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
  [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
  [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
  [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
variable {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
  {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
  (conn : RamifiedConnectionOperators M t N)

private theorem frameSolve (hw : w.asIdeal.LiesOver v.asIdeal) (hϖ : Irreducible ϖ)
    (hc : ∀ j, IsUnit (tateLambda hw ϖ hϖ j))
    (k : ℕ) (y : tateRestrictedHom (v := v) (w := w) ϖ l (k + 1) N) :
    ∃! x : tateRestrictedHom (v := v) (w := w) ϖ l k N,
      x ∈ frameComplement ϖ v l k N ∧ frameProjection ϖ v l k N x = 0 ∧
      y - tateRestrictedHomDiff M hw ϖ hϖ conn k x ∈ frameComplement ϖ v l (k + 1) N := by
  let A := Localization.AtPrime w.asIdeal
  let U := distAlgMultiVar hw ϖ hϖ l
  let X := distAlgMultiVarGen hw ϖ hϖ (l := l)
  let c := tateLambda hw ϖ hϖ
  let ρ := distAlgAction M hw ϖ hϖ conn
  let D := tateRestrictedHomFormula M hw ϖ hϖ (k := k) conn
  have hD (x : TateMultiBasis l k → N) (j : TateMultiBasis l (k + 1)) :
      D x j = frameEval ρ x (∑ z ∈ Finset.univ ×ˢ tateSites (tateE j) (tateB j),
        (tateSign ℤ (tateE j) z • tateMain (residueChar v) k X (tateE j) (tateB j) z -
          tateSign ℤ (tateE j) (tateNext z) •
            tateTail k (fun b ↦ algebraMap A U (c b.2)) (tateE j) (tateB j) z)) :=
    congrArg (frameEval ρ x) (tateBoundary hw ϖ hϖ j)
  choose G hr hz he using frameRule_exists (residueChar_prime v).one_lt X c hc ρ D hD y.val
  obtain ⟨x, hx, hu⟩ := tateRestrictedSolve M hw ϖ hϖ conn k y G hr
  have heq := frameFixed_iff ϖ D (tateRestrictedHomDiff M hw ϖ hϖ conn k)
    (fun _ _ ↦ rfl) y G hz he
  exact ⟨x, (heq x).mpr hx, fun z h ↦ hu z ((heq z).mp h)⟩

end FrameSolutions

/-- Paper: Complete Proposition III.4.2.3.3 (unramified prime degree-one case), p. 320. When
`e_v = f_v = 1`, `Hom_U^{res}(P_•, N)` is homotopy equivalent over `V_0 = B_{(w)}` to the
ordinary de Rham complex with connection `framedDeRhamComplexWithConn`. -/
theorem tateComplex_unramified_deRham {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ : Localization.AtPrime w.asIdeal) (hϖ : Irreducible ϖ)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 1)
    {l : ℕ} {R : Type} {N : Type u} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra (Localization.AtPrime w.asIdeal) R]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) R]
    [AddCommGroup N] [Module R N] [Module (𝓞 H) N] [Module (Localization.AtPrime w.asIdeal) N]
    [IsScalarTower (𝓞 H) R N] [IsScalarTower (Localization.AtPrime w.asIdeal) R N]
    [IsScalarTower (𝓞 H) (Localization.AtPrime w.asIdeal) N]
    {f₀ : MvPolynomial (Fin l) (Localization.AtPrime w.asIdeal) →ₐ[Localization.AtPrime w.asIdeal] R}
    {t : LocalFrameTaylor (localizedFrameMap (H := H) f₀)}
    (_hf₀ : f₀.toRingHom.Etale)
    (conn : RamifiedConnectionOperators M t N) :
    Nonempty (HomotopyEquiv
      (tateRestrictedHomComplex M hw ϖ hϖ conn)
      (framedDeRhamComplexWithConn M (w := w) conn)) := by
  let T := fun k ↦ frameComplement ϖ v l k N
  apply tateMatchingEquiv (frameMap ϖ M conn hw hϖ)
    (fun k ↦ frameProjection_surj ϖ v l k N) T (fun x ↦ frameComplement_zero ϖ x)
  intro k y
  have hd : (tateRestrictedHomComplex M hw ϖ hϖ conn).d k (k+1) =
      ModuleCat.ofHom (tateRestrictedHomDiff M hw ϖ hϖ conn k) :=
    CochainComplex.of_d
      (fun j ↦ ModuleCat.of (Localization.AtPrime w.asIdeal)
        (tateRestrictedHom (v := v) (w := w) ϖ l j N))
      (fun j ↦ ModuleCat.ofHom (tateRestrictedHomDiff M hw ϖ hϖ conn j)) k
  rw [hd]
  exact frameSolve ϖ M conn hw hϖ (tateLambda_isUnit_of_unramified g hw ϖ hϖ he hf) k y

end TateResolution

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

private theorem localizedLineFrame {H : Type} [Field H] [NumberField H]
    (w : HeightOneSpectrum (𝓞 H)) :
    let V₀ := Localization.AtPrime w.asIdeal
    let R := MvPolynomial (Fin 1) V₀
    let f₀ := AlgHom.id V₀ R
    ∃ t : LocalFrameTaylor (localizedFrameMap (H := H) f₀),
      frameTaylorDir t 0 1 (MvPolynomial.X 0) = 1 := by
  let V₀ := Localization.AtPrime w.asIdeal
  let R₀ := MvPolynomial (Fin 1) (𝓞 H)
  let R := MvPolynomial (Fin 1) V₀
  let f₀ := AlgHom.id V₀ R
  let f := localizedFrameMap (H := H) f₀
  let : Algebra R₀ R := MvPolynomial.algebraMvPolynomial
  have hmap : f = MvPolynomial.mapAlgHom (Algebra.ofId (𝓞 H) V₀) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [localizedFrameMap_X, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
    rfl
  have hetale : f.toRingHom.FormallyEtale := by
    have hf : f.toRingHom = algebraMap R₀ R :=
      (congrArg AlgHom.toRingHom hmap).trans MvPolynomial.algebraMap_def.symm
    rw [hf, RingHom.formallyEtale_algebraMap]
    exact Algebra.FormallyEtale.of_isLocalization (w.asIdeal.primeCompl.map MvPolynomial.C)
  let L : R →ₐ[V₀] PowerSeries R :=
    MvPolynomial.aeval (fun _ : Fin 1 ↦ PowerSeries.C (MvPolynomial.X 0) + PowerSeries.X)
  have hL (i : Fin 1) : L (MvPolynomial.X i) =
      PowerSeries.C (MvPolynomial.X 0) + PowerSeries.X := MvPolynomial.aeval_X _ i
  let origin : PowerSeries R →ₐ[V₀] R :=
    { PowerSeries.constantCoeff with
      commutes' := fun r ↦ by
        change PowerSeries.constantCoeff (algebraMap V₀ (PowerSeries R) r) = _
        rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C] }
  have hOrigin : origin.comp L = AlgHom.id V₀ R := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change PowerSeries.constantCoeff (L (MvPolynomial.X 0)) = MvPolynomial.X 0
    rw [hL, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
  refine ⟨{
    etale := hetale
    lift := fun _ ↦ L.restrictScalars (𝓞 H)
    origin := fun _ r ↦ AlgHom.congr_fun hOrigin r
    shift := ?_ }, ?_⟩
  · intro i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    have hf : f (MvPolynomial.X 0) = MvPolynomial.X 0 := localizedFrameMap_X f₀ 0
    change L (f (MvPolynomial.X 0)) = _
    rw [hf, hL, ite_eq_left rfl]
  · change PowerSeries.coeff 1 (L (MvPolynomial.X 0)) = 1
    rw [hL, map_add, PowerSeries.coeff_C, PowerSeries.coeff_one_X]
    simp

private theorem localizedLineTateDiff_ne_zero {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (v : HeightOneSpectrum (𝓞 ℚ)) (hw : v.asIdeal.LiesOver v.asIdeal)
    (ϖ : Localization.AtPrime v.asIdeal) (hϖ : Irreducible ϖ)
    (hQ : qFactorialVal v.asIdeal.absNorm 1 = 0)
    (t : LocalFrameTaylor (localizedFrameMap (H := ℚ)
      (AlgHom.id (Localization.AtPrime v.asIdeal) (MvPolynomial (Fin 1) (Localization.AtPrime v.asIdeal)))))
    (ht : frameTaylorDir t 0 1 (MvPolynomial.X 0) = 1) :
    (tateRestrictedHomComplex M hw ϖ hϖ (trivialConnectionOperators M t)).d 0 1 ≠ 0 := by
  classical
  let V₀ := Localization.AtPrime v.asIdeal
  let R := MvPolynomial (Fin 1) V₀
  let conn := trivialConnectionOperators M t
  let ν : Fin 1 → ℕ := Pi.single 0 1
  let b₀ : TateMultiBasis 1 0 := TateBasis.inOneDirection ⟨(∅, 0), by simp⟩
  let b₁ : TateMultiBasis 1 1 := TateBasis.inOneDirection ⟨({0}, 0), by simp⟩
  intro hd
  have hz : ModuleCat.ofHom (tateRestrictedHomDiff M hw ϖ hϖ conn 0) = 0 :=
    (CochainComplex.of_d
      (fun k ↦ ModuleCat.of V₀ (tateRestrictedHom (v := v) (w := v) ϖ 1 k R))
      (fun k ↦ ModuleCat.ofHom (tateRestrictedHomDiff M hw ϖ hϖ conn k)) (0 : ℕ)).symm.trans hd
  have hweight : tateMultiBasisWeight (residueChar v) b₀ = 0 := by
    simp only [b₀, TateBasis.inOneDirection, tateMultiBasisWeight, Fin.sum_univ_one,
      tateBasisWeight, Finset.sum_empty, Finsupp.sum_zero_index, add_zero]
  have hop (r : R) : conn.op ν r = 0 := by
    let u : tateRestrictedHom (v := v) (w := v) ϖ 1 0 R :=
      ⟨fun b ↦ if b = b₀ then r else 0, fun _ ↦ ⟨1, fun b hb ↦ ⟨0, by
        have hn : b ≠ b₀ := fun h ↦ by
          subst b
          rw [hweight] at hb
          omega
        simp only [ite_eq_right_iff.mpr (fun h ↦ (hn h).elim), smul_zero]⟩⟩⟩
    have heval := congrArg (fun f ↦ tateRestrictedHomCoeff (f u) b₁) hz
    have hd₀ := tateRestrictedHomDiff_deg0 M ϖ conn hw hϖ u 0
    have hact := distAlgAction_gen M hw ϖ hϖ conn 0 0 r
    have hu : tateRestrictedHomCoeff u b₀ = r := by
      simp only [tateRestrictedHomCoeff, u, ite_true]
    have hu₁ : (localFactorialUnit M hw ϖ hϖ 1 : V₀) = 1 := by
      have h := localFactorialUnit_spec M hw ϖ hϖ 1
      simpa only [hQ, pow_zero, scalarFactorial_one M, map_one, mul_one] using h
    change tateRestrictedHomCoeff (tateRestrictedHomDiff M hw ϖ hϖ conn 0 u) b₁ = 0 at heval
    change tateRestrictedHomCoeff (tateRestrictedHomDiff M hw ϖ hϖ conn 0 u) b₁ =
      distAlgAction M hw ϖ hϖ conn (distAlgMultiVarGen hw ϖ hϖ (0 : Fin 1) 0)
        (tateRestrictedHomCoeff u b₀) at hd₀
    rw [heval, hu, hact, pow_zero, hu₁, one_smul] at hd₀
    exact hd₀.symm
  let coordinate : R := MvPolynomial.X 0
  have hν : ν 0 = 1 := Pi.single_eq_same _ _
  let split : Fin 1 → ℕ × ℕ := fun _ ↦ (1, 0)
  let splits := Fintype.piFinset fun i : Fin 1 ↦ Finset.antidiagonal (ν i)
  have hsplit : split ∈ splits := by
    simp only [splits, Fintype.mem_piFinset, Fin.forall_fin_one, Finset.mem_antidiagonal, hν, split,
      add_zero]
  have hmul : ramifiedMulCoeff M 1 0 = 1 := by
    simpa only [Nat.add_zero, scalarFactorial_zero M, scalarFactorial_one M, mul_one] using
      ramifiedMulCoeff_spec M 1 0
  have hpartial : frameTaylorPartial t (fun _ : Fin 1 ↦ 1) coordinate = 1 := ht
  have hfactor : multiScalarFactorial M (fun _ : Fin 1 ↦ 1) = 1 := by
    simp only [multiScalarFactorial, Fin.prod_univ_one, scalarFactorial_one M]
  have h := conn.leibniz ν coordinate (1 : R)
  rw [hop, Finset.sum_eq_single_of_mem split hsplit] at h
  · have hzero : (fun i : Fin 1 ↦ (split i).2) = 0 := rfl
    simp only [hzero, conn.op_zero, LinearMap.id_apply, Fin.prod_univ_one, split, hmul,
      hfactor, hpartial, one_smul] at h
    exact one_ne_zero h.symm
  · intro a ha hne
    have ha₀ := Finset.mem_antidiagonal.mp (Fintype.mem_piFinset.mp ha 0)
    rw [hν] at ha₀
    have hright : (a 0).2 = 1 := by
      by_contra! hz
      have hpair : a 0 = (1, 0) := Prod.ext (by omega) (by omega)
      apply hne
      funext i
      rw [show i = 0 from Subsingleton.elim _ _, hpair]
    have hr : (fun i : Fin 1 ↦ (a i).2) = ν := by
      funext i
      rw [show i = 0 from Subsingleton.elim _ _, hright, hν]
    rw [hr, hop, smul_zero, smul_zero]

/-- Joint-hypothesis non-vacuity and non-triviality witness for §III.4.2.3.6: over `F = H = ℚ` at
any rational prime `p`, with `V_0 = ℤ_{(p)}` and uniformizer `ϖ`, we have `e_v = f_v = 1`,
`tateLambda hw ϖ hϖ 0` is a unit, `TateBasis` is inhabited in degrees `0, 1, 2` with distinct
positive weights, and the polynomial line over `V_0` has a nonzero first Taylor operator and
nonzero degree-zero Tate differential. -/
theorem smallerLocalComplex_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (hw : v.asIdeal.LiesOver v.asIdeal)
      (ϖ : Localization.AtPrime v.asIdeal) (hϖ : Irreducible ϖ),
      residueChar v = p ∧
      v.asIdeal.ramificationIdx ℤ = 1 ∧
      v.asIdeal.inertiaDeg ℤ = 1 ∧
      M.divisionFactor v 1 = ∑ k ∈ Finset.range p, (1 - PowerSeries.X) ^ k ∧
      IsUnit (tateLambda hw ϖ hϖ 0) ∧
      (∃ b₀ : TateBasis 0, tateBasisWeight p b₀ = 0) ∧
      (∃ b₁ : TateBasis 1, tateBasisWeight p b₁ = 1) ∧
      (∃ b₂ : TateBasis 2, tateBasisWeight p b₂ = p) ∧
      (let V₀ := Localization.AtPrime v.asIdeal
       let R := MvPolynomial (Fin 1) V₀
       let f₀ := AlgHom.id V₀ R
       ∃ t : LocalFrameTaylor (localizedFrameMap (H := ℚ) f₀),
         let conn := trivialConnectionOperators M t
         f₀.toRingHom.Etale ∧ (1 : R) ≠ 0 ∧
         localDividedOp (v := v) (w := v) (f₀ := f₀) t ϖ 1 (MvPolynomial.X 0) = 1 ∧
         (tateRestrictedHomComplex M hw ϖ hϖ conn).d 0 1 ≠ 0) := by
  obtain ⟨g, c, v, s, M, _, _, _, hchar, hnorm, he, _, hdivision, _, _, _⟩ :=
    multiplicativeGroup_divisionSeries_witness p hp
  have hw : v.asIdeal.LiesOver v.asIdeal := s.liesOver
  have hf : v.asIdeal.inertiaDeg ℤ = 1 := by
    have h := absNorm_eq_residueChar_pow_inertiaDeg v
    rw [hnorm, hchar] at h
    exact (Nat.pow_right_inj hp.one_lt).mp (h.symm.trans (pow_one p).symm)
  obtain ⟨a, ha⟩ := v.intValuation_exists_uniformizer
  let V₀ := Localization.AtPrime v.asIdeal
  let ϖ := algebraMap (𝓞 ℚ) V₀ a
  have hϖ : Irreducible ϖ := v.irreducible_algebraMap_localizationAtPrime ha
  refine ⟨g, c, M, v, hw, ϖ, hϖ, hchar, he, hf, hdivision,
    tateLambda_isUnit_of_unramified g hw ϖ hϖ he hf 0,
    ⟨⟨(∅, 0), by simp⟩, by simp [tateBasisWeight]⟩,
    ⟨⟨({0}, 0), by simp⟩, by simp [tateBasisWeight]⟩,
    ⟨⟨(∅, Finsupp.single 0 1), by simp⟩, by simp [tateBasisWeight, Finsupp.sum_single_index]⟩, ?_⟩
  obtain ⟨t, ht⟩ := localizedLineFrame v
  have hQ : qFactorialVal v.asIdeal.absNorm 1 = 0 := by
    rw [hnorm]
    simp only [qFactorialVal, Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.div_eq_of_lt hp.one_lt]
  refine ⟨t, RingHom.Etale.of_bijective Function.bijective_id, one_ne_zero, ?_,
    localizedLineTateDiff_ne_zero M v hw ϖ hϖ hQ t ht⟩
  simp only [localDividedOp, LinearMap.comp_apply, ht, hQ, pow_zero, map_one,
    LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]

end NonVacuityWitness

end Masullo.ADIII
