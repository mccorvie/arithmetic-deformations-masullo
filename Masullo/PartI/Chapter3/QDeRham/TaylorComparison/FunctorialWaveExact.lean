module

public import Masullo.PartI.Chapter3.QDeRham.HabiroAlgebraFunctor
public import StacksFrontier.Homology.DerivedComplete.NoetherianCompleteIdealPowers
import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.FunctorialWaveExact_Imports

/-! Complete, Proposition I.1.6.2.1, p. 42, clause c1
(`1:eq:cyclotomic-quotient`, TeX lines 2948–2954).
The unit is represented by the strict augmentation of the normalized cochains into the
Milnor completion. The projection equations identify the augmentation with the reduction
maps into the tower of derived tensor products. -/

noncomputable section

/-! ### Milnor lifts with prescribed projections

The scalar test in `TaylorComparison.Milnor` gives an existential reduction equivalence.
Here we need the lift for a specified Milnor triangle, together with its equation at
each stage. As there, we test on scalar-torsion objects so that long transitions
factor through the constant tower. -/

namespace Masullo.ADII.Hab.Milnor
open CategoryTheory Limits Pretriangulated NoetherianAdicCompletion
open Rlim.Hom (systemDelta systemProduct)

section ProjectionLift

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {R : Type*} [CommRing R] [Linear R D] [∀ n : ℤ, (shiftFunctor D n).Linear R]
  {F : ℕᵒᵖ ⥤ D} {X L : D} {a : ℕ → R}

namespace Quotients

variable {z : R} {Z : D}

private theorem torsion_smul_zero (hz : z • 𝟙 Z = 0) {b : R} (hb : z ∣ b)
    {Y : D} (f : Z ⟶ Y) : b • f = 0 := by
  obtain ⟨d, rfl⟩ := hb
  rw [mul_comm, mul_smul, ← Category.id_comp f, ← Linear.smul_comp, hz, zero_comp, smul_zero]

private theorem quotient_injective (Q : Quotients F X a)
    (hz : z • 𝟙 Z = 0) {n : ℕ} (hn : z ∣ a n) {f g : Z ⟶ X}
    (hfg : f ≫ Q.u n = g ≫ Q.u n) : f = g := by
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ (Q.dist n) (f - g)
    (by rw [Preadditive.sub_comp, sub_eq_zero]; exact hfg)
  apply sub_eq_zero.mp
  rw [hk, Triangle.mk_mor₁, Linear.comp_smul, torsion_smul_zero hz hn]

private theorem transition_factors (Q : Quotients F X a)
    (hz : z • 𝟙 Z = 0) {n m : ℕ} (h : n ≤ m)
    (hb : ∃ b, a m = a n * b ∧ z ∣ b) (f : Z ⟶ F.obj ⟨m⟩) :
    ∃ g : Z ⟶ X, f ≫ F.map (homOfLE h).op = g ≫ Q.u n := by
  obtain ⟨b, he, hd⟩ := hb
  apply Triangle.coyoneda_exact₃ _ (Q.dist n)
  rw [Triangle.mk_mor₃, Category.assoc, Q.boundary h b he, Linear.comp_smul, torsion_smul_zero hz hd]

variable [HasProductsOfShape ℕ D]

private theorem delta_component (y : Z ⟶ systemProduct F) (n : ℕ) :
    (y ≫ systemDelta F) ≫ Pi.π _ n =
      y ≫ Pi.π _ n - (y ≫ Pi.π _ (n+1)) ≫ F.map (homOfLE (Nat.le_succ n)).op := by
  rw [systemDelta, Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub, Category.assoc]

private theorem kernel_compatible {y : Z ⟶ systemProduct F} (hy : y ≫ systemDelta F = 0)
    {n m : ℕ} (h : n ≤ m) : (y ≫ Pi.π _ m) ≫ F.map (homOfLE h).op = y ≫ Pi.π _ n := by
  induction h with
  | refl => rw [show (homOfLE (le_refl n)).op = 𝟙 _ from rfl, F.map_id, Category.comp_id]
  | @step m h ih =>
    have H := delta_component y m
    rw [hy, zero_comp, eq_comm, sub_eq_zero] at H
    rw [show (homOfLE (Nat.le.step h)).op =
        (homOfLE (Nat.le_succ m)).op ≫ (homOfLE h).op from rfl,
      Functor.map_comp, ← Category.assoc, ← H, ih]

/-- After subtracting a difference, only the transition from distance c remains. -/
private theorem telescope_delta (y : Z ⟶ systemProduct F) (c : ℕ) :
    ∃ k : Z ⟶ systemProduct F, ∀ n : ℕ,
      (y - k ≫ systemDelta F) ≫ Pi.π _ n =
      (y ≫ Pi.π _ (n+c)) ≫ F.map (homOfLE (n.le_add_right c)).op := by
  induction c with
  | zero =>
    refine ⟨0, fun n => ?_⟩
    rw [zero_comp, sub_zero, show (homOfLE (n.le_add_right 0)).op = 𝟙 _ from rfl,
      F.map_id, Category.comp_id]
    rfl
  | succ c ih =>
    obtain ⟨k, hk⟩ := ih
    let d := y - k ≫ systemDelta F
    refine ⟨k + d, fun n => ?_⟩
    rw [Preadditive.add_comp, ← sub_sub, Preadditive.sub_comp, delta_component, sub_sub_cancel]
    rw [show d ≫ Pi.π _ (n+1) = _ from hk (n+1), Category.assoc (y ≫ _), ← Functor.map_comp]
    have aux (j l : ℕ) (e : j = l) (f : Opposite.op j ⟶ Opposite.op n)
        (g : Opposite.op l ⟶ Opposite.op n) :
        (y ≫ Pi.π _ j) ≫ F.map f = (y ≫ Pi.π _ l) ≫ F.map g := by
      subst l
      rw [Subsingleton.elim f g]
    exact aux _ _ (by omega) _ _

/-- The long transition factors through the constant tower. Partial sums there
solve the remaining difference equation, eliminating the derived-limit term. -/
private theorem solve_delta (Q : Quotients F X a)
    (hz : z • 𝟙 Z = 0) {c : ℕ}
    (hc : ∀ n, ∃ b, a (n+c) = a n * b ∧ z ∣ b)
    (y : Z ⟶ systemProduct F) :
    ∃ k, y = k ≫ systemDelta F := by
  obtain ⟨k, hk⟩ := telescope_delta y c
  choose g hg using fun n => Q.transition_factors hz (n.le_add_right c) (hc n) (y ≫ Pi.π _ (n+c))
  let s (n : ℕ) := -∑ j ∈ Finset.range n, g j
  let r : Z ⟶ systemProduct F := Pi.lift fun n => s n ≫ Q.u n
  refine ⟨r + k, ?_⟩
  rw [Preadditive.add_comp, ← sub_eq_iff_eq_add]
  apply Pi.hom_ext
  intro n
  rw [hk, hg, delta_component]
  dsimp only [r]
  rw [Pi.lift_comp_π, Pi.lift_comp_π, Category.assoc, Q.compat, ← Preadditive.sub_comp]
  simp only [s, Finset.sum_range_succ, neg_add_rev, sub_eq_add_neg, neg_neg, neg_add_cancel_left]

private theorem lift_kernel (Q : Quotients F X a)
    (hz : z • 𝟙 Z = 0) {c : ℕ}
    (hc : ∀ n, ∃ b, a (n+c) = a n * b ∧ z ∣ b)
    {y : Z ⟶ systemProduct F} (hy : y ≫ systemDelta F = 0) :
    ∃ g : Z ⟶ X, y = g ≫ Pi.lift Q.u := by
  choose g hg using fun n => Q.transition_factors hz (n.le_add_right c) (hc n) (y ≫ Pi.π _ (n+c))
  have h (n : ℕ) : y ≫ Pi.π _ n = g n ≫ Q.u n :=
    (kernel_compatible hy (n.le_add_right c)).symm.trans (hg n)
  have h' (i j : ℕ) (hij : i ≤ j) : g i ≫ Q.u i = g j ≫ Q.u i := by
    rw [← h, ← kernel_compatible hy hij, h, Category.assoc, Q.compat]
  obtain ⟨b, hb, hd⟩ := hc 0
  rw [zero_add] at hb
  have hzc : z ∣ a c := hb.symm ▸ dvd_mul_of_dvd_right hd _
  refine ⟨g c, ?_⟩
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, Pi.lift_comp_π, h, h' n (n+c) (n.le_add_right _),
    Q.quotient_injective hz hzc (h' c (n+c) (Nat.le_add_left _ _))]

private theorem shift_torsion (hz : z • 𝟙 Z = 0) :
    z • 𝟙 (Z⟦(1 : ℤ)⟧) = 0 := by
  simpa only [Functor.map_smul, (shiftFunctor D (1 : ℤ)).map_id, Functor.map_zero] using
    congrArg (shiftFunctor D (1 : ℤ)).map hz

private theorem projection_injective (Q : Quotients F X a)
    (hz : z • 𝟙 Z = 0) {c : ℕ}
    (hc : ∀ n, ∃ b, a (n+c) = a n * b ∧ z ∣ b)
    {p : L ⟶ systemProduct F} {δ : _ ⟶ L⟦(1 : ℤ)⟧}
    (hd : Triangle.mk p (systemDelta F) δ ∈ distTriang D)
    (f : Z ⟶ L) (hf : f ≫ p = 0) : f = 0 := by
  let S := shiftFunctor D (1 : ℤ)
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₁ _ hd (S.map f)
    (by rw [Triangle.mk_mor₁, ← S.map_comp, hf, Functor.map_zero])
  obtain ⟨k, hk⟩ := Q.solve_delta (shift_torsion hz) hc y
  apply S.map_injective
  rw [hy, hk, Triangle.mk_mor₃, Category.assoc, Functor.map_zero]
  have h : systemDelta F ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hd
  rw [h, comp_zero]

private theorem cone_orthogonal_of_lift (Q : Quotients F X a)
    (hz : z • 𝟙 Z = 0) {c : ℕ}
    (hc : ∀ n, ∃ b, a (n+c) = a n * b ∧ z ∣ b)
    {p : L ⟶ systemProduct F} {δ : _ ⟶ L⟦(1 : ℤ)⟧}
    (hd : Triangle.mk p (systemDelta F) δ ∈ distTriang D)
    {η : X ⟶ L} (he : η ≫ p = Pi.lift Q.u)
    {W : D} {v : L ⟶ W} {w : W ⟶ X⟦(1 : ℤ)⟧}
    (hw : Triangle.mk η v w ∈ distTriang D) (i : Z ⟶ W) : i = 0 := by
  have hi : i ≫ w = 0 := by
    obtain ⟨b, hb, hdv⟩ := hc 0
    rw [zero_add] at hb
    have hzc : z ∣ a c := hb.symm ▸ dvd_mul_of_dvd_right hdv _
    have h₁ : (i ≫ w) ≫ (Q.u c)⟦(1 : ℤ)⟧' = 0 := by
      have hu : Q.u c = η ≫ p ≫ Pi.π _ c := by
        rw [← Category.assoc, he, Pi.lift_comp_π]
      have h₀ : w ≫ η⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hw
      rw [hu, Functor.map_comp, Category.assoc, ← Category.assoc w, h₀, zero_comp, comp_zero]
    obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₁ _ (rot_of_distTriang _ (Q.dist c)) (i ≫ w) h₁
    rw [hk]
    change k ≫ (-(a c • 𝟙 X)⟦(1 : ℤ)⟧') = 0
    rw [Preadditive.comp_neg, Functor.map_smul, Linear.comp_smul, torsion_smul_zero hz hzc, neg_zero]
  obtain ⟨j, hj⟩ := Triangle.coyoneda_exact₃ _ hw i hi
  have hp : p ≫ systemDelta F = 0 := comp_distTriang_mor_zero₁₂ _ hd
  obtain ⟨g, hg⟩ := Q.lift_kernel hz hc (y := j ≫ p) (by rw [Category.assoc, hp, comp_zero])
  have hje : j = g ≫ η := sub_eq_zero.mp (Q.projection_injective hz hc hd _
    (by rw [Preadditive.sub_comp, hg, Category.assoc, he, sub_self]))
  have h₀ : η ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hw
  rw [hj, hje, Triangle.mk_mor₂, Category.assoc, h₀, comp_zero]

private theorem fibre_torsion {W : D} (i : Z ⟶ W) (δ : W ⟶ Z⟦(1 : ℤ)⟧)
    (hd : Triangle.mk i (z • 𝟙 W) δ ∈ distTriang D) : z ^ 2 • 𝟙 Z = 0 := by
  let S := shiftFunctor D (1 : ℤ)
  have h : z • i = 0 := by
    have h₀ : i ≫ (z • 𝟙 W) = 0 := comp_distTriang_mor_zero₁₂ _ hd
    rwa [Linear.comp_smul, Category.comp_id] at h₀
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₁ _ hd (S.map (z • 𝟙 Z))
    (by rw [Triangle.mk_mor₁, ← S.map_comp, Linear.smul_comp, Category.id_comp, h, Functor.map_zero])
  have hδ : z • δ = 0 := by
    have h₀ : (z • 𝟙 W) ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hd
    rwa [Linear.smul_comp, Category.id_comp] at h₀
  apply S.map_injective
  rw [pow_two, mul_smul, Functor.map_smul, hk, Triangle.mk_mor₃, ← Linear.comp_smul,
    hδ, comp_zero, Functor.map_zero]

/-- Keep the projection equation in the scalar test of `Milnor.Quotients.exists_map`.
The same lift works for all scalars with sufficiently divisible transition multipliers. -/
private theorem exists_projection_lift (Q : Quotients F X a)
    {π : ∀ n : ℕ, L ⟶ F.obj ⟨n⟩}
    (hπ : IsDerivedLimitWithProjections F L π) :
    ∃ η : X ⟶ L, (∀ n, η ≫ π n = Q.u n) ∧ ∀ {W : D} {v : L ⟶ W} {w : W ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk η v w ∈ distTriang D → ∀ (r : R) (c : ℕ),
        (∀ n, ∃ b, a (n+c) = a n * b ∧ r ^ 2 ∣ b) → IsIso (r • 𝟙 W) := by
  obtain ⟨δ, hδ⟩ := hπ
  have hd : Triangle.mk (Pi.lift π) (systemDelta F) δ ∈ distTriang D := hδ
  have hu : Pi.lift Q.u ≫ systemDelta F = 0 := by
    apply Pi.hom_ext
    intro n
    rw [delta_component, zero_comp, Pi.lift_comp_π, Pi.lift_comp_π, Q.compat, sub_self]
  obtain ⟨η, he⟩ := Triangle.coyoneda_exact₂ _ hd (Pi.lift Q.u) hu
  have he' : η ≫ Pi.lift π = Pi.lift Q.u := he.symm
  refine ⟨η, fun n => ?_, fun {W v w} hw r c hc => ?_⟩
  · rw [← Pi.lift_comp_π π n, ← Category.assoc]
    exact (congrArg (fun f : X ⟶ systemProduct F => f ≫ Pi.π _ n) he').trans
      (Pi.lift_comp_π Q.u n)
  · obtain ⟨Z, i, d, hi⟩ := distinguished_cocone_triangle₁ (r • 𝟙 W)
    have hzero := Q.cone_orthogonal_of_lift (fibre_torsion i d hi) hc hd he' hw i
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hi (𝟙 W) (by rw [Triangle.mk_mor₁, hzero, zero_comp])
    change 𝟙 W = (r • 𝟙 W) ≫ k at hk
    refine ⟨k, hk.symm, ?_⟩
    rw [Linear.comp_smul, Category.comp_id]
    rwa [Linear.smul_comp, Category.id_comp, eq_comm] at hk

end Quotients
end ProjectionLift
end Masullo.ADII.Hab.Milnor

public section

namespace Masullo.ADII.Hab

open CategoryTheory Limits NoetherianAdicCompletion Pretriangulated
open CochainComplex.DerivedTensor
open _root_.Masullo.ADII.Affine (smoothRings)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "ModH" => ModuleCat Habiro
local notation "Q" => DerivedCategory.Q
local notation "S" => Polynomial ℤ
local notation "ι" => algebraMap S Habiro
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor ModH
local notation "N" => habiroNormalized ⋙ extZ
local notation "L" => cyclotomicCompletionComplex
local notation "uN" => Functor.whiskerRight
  (Functor.whiskerLeft N cyclotomicCompletionComplexUnit) Q
local notation "norm" => Functor.whiskerRight habiroTotalToNormalized (extZ ⋙ Q)

/-- The projection from alternating cochains to the manuscript's normalized cochains is
an isomorphism after localization, naturally for the substitution maps on the common nerve. -/
theorem isIso_habiroTotalToNormalized_derived : IsIso (norm) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro A
  change IsIso ((Q).map ((extZ).map (habiroTotalToNormalized.app A)))
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (quasiIso_habiroTotalToNormalized A)

/-- The Milnor completion of the normalized cochains realizes the existing affine
completion, with its unit carried to the strict augmentation on normalized cochains. -/
theorem habiroNormalizedCompletion_comparison :
    ∃ e : habiroCohomology ≅ N ⋙ L ⋙ Q,
      Functor.whiskerLeft (derivedTotalFunctor habiroData) cyclotomicCompletionUnit ≫ e.hom =
        (norm) ≫ (uN) := by
  have hn := isIso_habiroTotalToNormalized_derived
  apply ExistsUnique.exists
  apply existsUnique_cyclotomicCompletionIso
  · intro A
    exact cyclotomicCompletionComplex_complete ((N).obj A)
  · intro A r
    let G := derivedReduction (ι (a r))
    change IsIso (G.map ((norm).app A ≫ (uN).app A))
    rw [Functor.map_comp]
    have hi : IsIso ((derivedReduction (ι (a r))).map ((uN).app A)) :=
      cyclotomicCompletionComplexUnit_reduction ((N).obj A) r
    change IsIso (G.map ((uN).app A)) at hi
    infer_instance

/-- The target computed from the normalized totalization is the derived inverse
limit of its tensors with the scalar quotients by `a_r`. -/
theorem habiroNormalizedCompletion_isCyclotomicCompletion (A : smoothRings.FullSubcategory) :
    IsCyclotomicCompletion ((N ⋙ Q).obj A) ((N ⋙ L ⋙ Q).obj A) :=
  cyclotomicCompletionComplex_isCyclotomicCompletion ((N).obj A)

local notation "T" => canonicalDerivedTensorProductFunctor Habiro
local notation "Q₀" => DerivedCategory.singleFunctor ModH 0
local notation "J[" r "]" => Ideal.span ({ι (a r)} : Set Habiro)
local notation "qmap[" K "," r "]" =>
  Iso.inv (derivedTensorProductRightUnitorIso K) ≫
    CategoryTheory.Functor.map (Functor.obj T K)
      (CategoryTheory.Functor.map Q₀ (ModuleCat.ofHom (Submodule.mkQ J[r])))

section QuotientProjections

local notation "D" => DerivedCategory ModH
local notation "H₀" => ModuleCat.of Habiro Habiro

private theorem tensor_smul_id (K Y : DerivedCategory (ModuleCat.{0} Habiro)) (c : Habiro) :
    ((canonicalDerivedTensorProductFunctor Habiro).obj K).map (c • 𝟙 Y) =
      c • 𝟙 (((canonicalDerivedTensorProductFunctor Habiro).obj K).obj Y) :=
  AdicKoszul.tensor_map_smul_id (canonicalDerivedTensorProduct Habiro).toGeneral K Y c

/-- The two-term free resolution of a quotient by a regular scalar. -/
private def principalSeq (r : Habiro) : ShortComplex (ModuleCat.{0} Habiro) :=
  ShortComplex.mk (r • 𝟙 H₀)
    (ModuleCat.ofHom (Ideal.Quotient.mkₐ Habiro (Ideal.span {r})).toLinearMap) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right r y)))

private theorem principal_exact {r : Habiro} (hr : IsLeftRegular r) :
    (principalSeq r).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ (fun (y : Habiro) => ?_) hr
    (@Ideal.Quotient.mk_surjective Habiro _ (Ideal.span {r}) _)
  change Ideal.Quotient.mk (Ideal.span {r}) y = 0 ↔ ∃ x : Habiro, r * x = y
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

private theorem quotient_compat {n m : ℕ} (hnm : n ≤ m) :
    (principalSeq (ι (a m))).g ≫ (quotientTower a a_dvd_succ).map (homOfLE hnm).op =
      (principalSeq (ι (a n))).g := by
  have le {i j : ℕ} (hij : i ≤ j) : J[j] ≤ J[i] :=
    Ideal.span_singleton_le_span_singleton.mpr (map_dvd ι
      (Ideal.span_singleton_le_span_singleton.mp (habiroSystem.anti hij)))
  have he : (quotientTower a a_dvd_succ).map (homOfLE hnm).op = quotientFactor (le hnm) :=
    ofOpSequence_map_eq (X := fun i => ModuleCat.of Habiro (Habiro ⧸ J[i]))
      (fun i => quotientFactor (le (Nat.le_succ i))) (fun _ _ h => quotientFactor (le h))
      (fun _ => quotientFactor_refl _) (fun _ _ _ => (quotientFactor_comp _ _).symm) m n hnm
  erw [he]
  exact mkQ_comp_quotientFactor (le hnm)

private def principalMap {n m : ℕ} (hnm : n ≤ m) (b : Habiro)
    (hb : ι (a m) = ι (a n) * b) :
    principalSeq (ι (a m)) ⟶ principalSeq (ι (a n)) :=
  ShortComplex.homMk (b • 𝟙 H₀) (𝟙 H₀) ((quotientTower a a_dvd_succ).map (homOfLE hnm).op) (by
    change (b • 𝟙 H₀) ≫ (ι (a n) • 𝟙 H₀) =
      (ι (a m) • 𝟙 H₀) ≫ 𝟙 H₀
    rw [hb, Linear.comp_smul, Category.comp_id, Category.comp_id, mul_smul])
    (by erw [Category.id_comp]; exact (quotient_compat hnm).symm)

private theorem principal_dist (K : D) {r : Habiro} (hr : IsLeftRegular r) :
    let tensor := canonicalDerivedTensorProduct Habiro
    letI := tensor.commShift_right K
    let G := tensor.tensor.obj K
    Triangle.mk (r • 𝟙 (G.obj ((Q₀).obj H₀))) (G.map ((Q₀).map (principalSeq r).g))
      (G.mapTriangle.obj (principal_exact hr).singleTriangle).mor₃ ∈ distTriang D := by
  let tensor := canonicalDerivedTensorProduct Habiro
  let := tensor.commShift_right K
  let := tensor.exact_right K
  let G := tensor.tensor.obj K
  have hd := G.map_distinguished _ (principal_exact hr).singleTriangle_distinguished
  have he : G.map ((Q₀).map (r • 𝟙 H₀)) = r • 𝟙 (G.obj ((Q₀).obj H₀)) := by
    rw [Functor.map_smul, (Q₀).map_id]
    exact tensor_smul_id K _ _
  dsimp only
  rw [← he]
  exact hd

/-- Tensor the short exact sequences with K. Naturality of the boundary
for the maps of short complexes gives the transition multiplier on every interval. -/
private def principalTriangles (K : D) :
    Milnor.Quotients (derivedQuotientTower K a a_dvd_succ) (((T).obj K).obj ((Q₀).obj H₀))
      (fun n => ι (a n)) := by
  let tensor := canonicalDerivedTensorProduct Habiro
  letI := tensor.commShift_right K
  let G := tensor.tensor.obj K
  refine ⟨fun n => G.map ((Q₀).map (principalSeq (ι (a n))).g),
    fun n => (G.mapTriangle.obj (principal_exact (a_isRegular n).left).singleTriangle).mor₃,
    fun n => principal_dist K (a_isRegular n).left, ?_, ?_⟩
  · intro n m hnm
    exact (G.map_comp _ _).symm.trans (congrArg G.map
      (((Q₀).map_comp _ _).symm.trans (congrArg (Q₀).map (quotient_compat hnm))))
  · intro n m hnm b hb
    let φ := ShortComplex.ShortExact.singleTriangle.map (principal_exact (a_isRegular m).left)
      (principal_exact (a_isRegular n).left) (principalMap hnm b hb)
    let ψ := G.mapTriangle.map φ
    have hψ : ψ.hom₁ = b • 𝟙 (G.obj ((Q₀).obj H₀)) := by
      change G.map ((Q₀).map (b • 𝟙 H₀)) = _
      rw [Functor.map_smul, (Q₀).map_id]
      exact tensor_smul_id K _ _
    refine ψ.comm₃.symm.trans ?_
    erw [hψ, Functor.map_smul, (shiftFunctor D (1 : ℤ)).map_id, Linear.comp_smul]
    exact congrArg (b • ·) (Category.comp_id _)

private theorem block_factor (k m : ℕ) (hm : 0 < m) :
    a k * (1 - Polynomial.X ^ m) ∣ a (k + m) := by
  have hmod := Nat.mod_lt k hm
  have he : k + (m - 1 - k % m) + 1 = m * (k / m + 1) := by
    have := Nat.div_add_mod k m
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hp : a (k + m) = a k * ∏ i ∈ Finset.range m, (1 - Polynomial.X ^ (k + i + 1)) :=
    Finset.prod_range_add (fun j => 1 - (Polynomial.X : S) ^ (j + 1)) k m
  rw [hp]
  refine mul_dvd_mul (dvd_refl _) (Dvd.dvd.trans ?_
    (Finset.dvd_prod_of_mem (fun i => 1 - (Polynomial.X : S) ^ (k + i + 1))
      (Finset.mem_range.mpr (show m - 1 - k % m < m by omega))))
  rw [he, pow_mul]
  exact one_sub_dvd_one_sub_pow _ _

/-- Allocate a block of length i to the factor `1 - X^i` of `a r`. Each such block
contains an index divisible by i, independently of where the block starts. -/
private theorem block_divisibility (r : ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, a n * a r ∣ a (n + c) := by
  induction r with
  | zero =>
    refine ⟨0, fun n => ?_⟩
    simp only [a, Finset.range_zero, Finset.prod_empty, mul_one, Nat.add_zero, dvd_refl]
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + (r + 1), fun n => ?_⟩
    rw [a_succ, ← mul_assoc, ← Nat.add_assoc]
    exact (mul_dvd_mul_right (hc n) _).trans (block_factor (n+c) (r+1) (Nat.succ_pos r))

/-- Two blocks give the square needed for a fibre of scalar multiplication. -/
private theorem square_divisibility (r : ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, ∃ b, ι (a (n+c)) = ι (a n) * b ∧ ι (a r) ^ 2 ∣ b := by
  obtain ⟨c, hc⟩ := block_divisibility r
  refine ⟨c + c, fun n => ?_⟩
  obtain ⟨b, hb⟩ := (mul_dvd_mul_right (hc n) (a r)).trans (hc (n+c))
  refine ⟨ι (a r) ^ 2 * ι b, ?_, dvd_mul_right _ _⟩
  rw [← Nat.add_assoc, hb]
  simp only [map_mul, sq, mul_assoc]

/-- Apply the scalar test to the actual tower of derived tensors. -/
private theorem quotient_lift {K C : D}
    {π : ∀ n : ℕ, C ⟶ (derivedQuotientTower K a a_dvd_succ).obj ⟨n⟩}
    (hπ : IsDerivedLimitWithProjections (derivedQuotientTower K a a_dvd_succ) C π) :
    ∃ η : K ⟶ C, (∀ n, η ≫ π n = qmap[K,n]) ∧
      ∀ r : ℕ, IsIso ((derivedReduction (ι (a r))).map η) := by
  obtain ⟨η, he, hη⟩ := (principalTriangles K).exists_projection_lift hπ
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle η
  refine ⟨(derivedTensorProductRightUnitorIso K).inv ≫ η, fun n => ?_, fun r => ?_⟩
  · rw [Category.assoc, he]
    rfl
  · obtain ⟨c, hc⟩ := square_divisibility r
    have hi := (isIso_derivedReduction_map_iff hd (a_isRegular r).left).mpr (hη hd _ c hc)
    rw [Functor.map_comp]
    infer_instance

end QuotientProjections

/-- The projections of the Milnor completion are projections of the tower of actual
derived tensors, and the augmentation followed by each projection is its quotient map. -/
private theorem sw344_10_normalizedCompletion_projections (A : smoothRings.FullSubcategory) :
    let K := (N ⋙ Q).obj A
    let F := derivedQuotientTower K a a_dvd_succ
    ∃ π : ∀ r : ℕ, (N ⋙ L ⋙ Q).obj A ⟶ F.obj ⟨r⟩,
      IsDerivedLimitWithProjections F ((N ⋙ L ⋙ Q).obj A) π ∧
        ∀ r : ℕ, (uN).app A ≫ π r = qmap[K,r] := by
  dsimp only
  let K := (N ⋙ Q).obj A
  let C := (N ⋙ L ⋙ Q).obj A
  let F := derivedQuotientTower K a a_dvd_succ
  obtain ⟨π, hπ⟩ := exists_isDerivedLimitWithProjections
    (F := F) (habiroNormalizedCompletion_isCyclotomicCompletion A)
  obtain ⟨η, hηp, hηa⟩ := quotient_lift (K := K) hπ
  let u : K ⟶ C := (uN).app A
  have hc : IsCyclotomicallyComplete C :=
    cyclotomicCompletionComplex_complete ((N).obj A)
  have hr n : IsIso ((derivedReduction (ι (a n))).map u) :=
    cyclotomicCompletionComplexUnit_reduction ((N).obj A) n
  -- Both augmentations are universal for maps into the complete object C.
  -- Transport the whole Milnor triangle along their unique comparison.
  obtain ⟨g, hg⟩ := (bijective_precomp_of_cyclotomic_reduction hr hc).surjective η
  obtain ⟨f, hf⟩ := (bijective_precomp_of_cyclotomic_reduction hηa hc).surjective u
  change u ≫ g = η at hg
  change η ≫ f = u at hf
  have hi : IsIso g := ⟨f,
    (bijective_precomp_of_cyclotomic_reduction hr hc).injective (by
      change u ≫ (g ≫ f) = u ≫ 𝟙 C
      rw [← Category.assoc, hg, hf]
      exact (Category.comp_id u).symm),
    (bijective_precomp_of_cyclotomic_reduction hηa hc).injective (by
      change η ≫ (f ≫ g) = η ≫ 𝟙 C
      rw [← Category.assoc, hf, hg, Category.comp_id])⟩
  refine ⟨fun n => g ≫ π n, hπ.ofIso (asIso g).symm, ?_⟩
  intro n
  rw [← Category.assoc, hg]
  exact hηp n

private theorem sw344_10_cyclotomic_pow_dvd (m s : ℕ) (hm : 1 ≤ m) :
    Polynomial.cyclotomic m ℤ ^ s ∣ a (m * s) := by
  induction s with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ s ih =>
    have hp : 0 < m * (s + 1) := Nat.mul_pos hm (Nat.succ_pos s)
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hle : m * s ≤ r := by
      rw [Nat.mul_succ] at hr
      omega
    have hd : a (m * s) ∣ a r := Ideal.span_singleton_le_span_singleton.mp (habiroSystem.anti hle)
    have hc : Polynomial.cyclotomic m ℤ ∣ 1 - Polynomial.X ^ (m * (s + 1)) := by
      rw [pow_mul, ← neg_sub, dvd_neg]
      exact (Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ).trans
        (sub_one_dvd_pow_sub_one _ _)
    rw [hr] at hc ⊢
    rw [a_succ, pow_succ]
    exact mul_dvd_mul (ih.trans hd) hc

/-- The strict augmentation on normalized cochains becomes invertible after
derived reduction by each positive power of a cyclotomic polynomial. -/
theorem isIso_habiroNormalizedCompletion_reduction (m s : ℕ) (hm : 1 ≤ m) (_hs : 1 ≤ s) :
    IsIso (Functor.whiskerRight (uN) (derivedReduction (ι (Polynomial.cyclotomic m ℤ ^ s)))) := by
  have ht : IsTaylorOrCyclotomic (Polynomial.cyclotomic m ℤ) := by
    rcases hm.eq_or_lt with hm | hm
    · exact Or.inl (hm.symm ▸ Polynomial.cyclotomic_one ℤ)
    · exact Or.inr ⟨m, hm, rfl⟩
  let r := ι (Polynomial.cyclotomic m ℤ ^ s)
  have hreg : IsLeftRegular r := by
    dsimp only [r]
    rw [map_pow]
    exact IsLeftRegular.pow s (isRegular_of_isTaylorOrCyclotomic ht).left
  obtain ⟨b, hb⟩ := map_dvd ι (sw344_10_cyclotomic_pow_dvd m s hm)
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro A
  obtain ⟨W, v, w, hW⟩ := distinguished_cocone_triangle ((uN).app A)
  have ha : IsIso (ι (a (m * s)) • 𝟙 W) :=
    (isIso_derivedReduction_map_iff hW (a_isRegular _).left).mp
      (cyclotomicCompletionComplexUnit_reduction ((N).obj A) (m * s))
  let x := End.of (r • 𝟙 W)
  let y := End.of (b • 𝟙 W)
  have hxy : x * y = End.of (ι (a (m * s)) • 𝟙 W) := by
    apply End.ext
    change (b • 𝟙 W) ≫ (r • 𝟙 W) = _
    rw [Linear.comp_smul, Category.comp_id, ← mul_smul, hb]
  have hcomm : Commute x y := by
    apply End.ext
    change (b • 𝟙 W) ≫ (r • 𝟙 W) = (r • 𝟙 W) ≫ (b • 𝟙 W)
    simp only [Linear.comp_smul, Category.comp_id, ← mul_smul, mul_comm b r]
  have hprod : IsUnit (x * y) := hxy.symm ▸ (isUnit_iff_isIso _).mpr ha
  have hx : IsUnit x := (hcomm.isUnit_mul_iff.mp hprod).1
  exact (isIso_derivedReduction_map_iff hW hreg).mpr ((isUnit_iff_isIso x).mp hx)

/-- Paper: Complete Proposition I.1.6.2.1, p. 42. Clause c1 of the proposition.
For every cyclotomic order and every positive exponent, derived reduction makes the
augmentation from the normalized totalization of the common Habiro nerve to its derived
completion an isomorphism. The Milnor projections to the derived quotients compose with
the augmentation to give the tensor products of the scalar quotient maps. -/
theorem isIso_habiroNormalizedCompletion_cyclotomicReduction :
    (∀ A : smoothRings.FullSubcategory,
      let K := (N ⋙ Q).obj A
      let F := derivedQuotientTower K a a_dvd_succ
      ∃ π : ∀ r : ℕ, (N ⋙ L ⋙ Q).obj A ⟶ F.obj ⟨r⟩,
        IsDerivedLimitWithProjections F ((N ⋙ L ⋙ Q).obj A) π ∧
          ∀ r : ℕ, (uN).app A ≫ π r = qmap[K,r]) ∧
    ∀ m s : ℕ, 1 ≤ m → 1 ≤ s →
      IsIso (Functor.whiskerRight (uN) (derivedReduction (ι (Polynomial.cyclotomic m ℤ ^ s)))) :=
  ⟨sw344_10_normalizedCompletion_projections, isIso_habiroNormalizedCompletion_reduction⟩

section Witness

open Masullo.Complete.UncompletedCrystalline (fibreAtOne fibreAtOne_def isIso_fibreAtOne_map
  line_witness strictIso)
open CochainComplex.DerivedExtensionScalars
open scoped ZeroObject

/-- On the integral affine line, reduction modulo the first cyclotomic polynomial
gives an isomorphism between nonzero objects. -/
theorem habiroNormalizedCompletion_cyclotomicReduction_line :
    ∃ (A : smoothRings.FullSubcategory) (_ : A.obj ≃+* Polynomial ℤ),
      let G := derivedReduction (ι (Polynomial.cyclotomic 1 ℤ ^ 1))
      IsIso (G.map ((uN).app A)) ∧
        ¬ IsZero (G.obj ((N ⋙ Q).obj A)) ∧ ¬ IsZero (G.obj ((N ⋙ L ⋙ Q).obj A)) := by
  obtain ⟨A, eA, hA⟩ := line_witness
  obtain ⟨e, -⟩ := habiroNormalizedCompletion_comparison
  let G := derivedReduction (ι h)
  have hcycl : Polynomial.cyclotomic 1 ℤ ^ (1 : ℕ) = h := by
    rw [pow_one, Polynomial.cyclotomic_one, h]
  have hi : IsIso (Functor.whiskerRight (uN) G) := by
    change IsIso (Functor.whiskerRight (uN) (derivedReduction (ι h)))
    rw [← hcycl]
    exact isIso_habiroNormalizedCompletion_reduction 1 1 le_rfl le_rfl
  have hu : IsIso (G.map ((uN).app A)) :=
    NatIso.isIso_app_of_isIso (Functor.whiskerRight (uN) G) A
  have htarget : ¬ IsZero (G.obj ((N ⋙ L ⋙ Q).obj A)) := by
    intro hz
    let K := (N ⋙ L ⋙ Q).obj A
    have hzero : IsIso (G.map (0 : K ⟶ K)) := hz.isIso hz _
    have hf := isIso_fibreAtOne_map (0 : K ⟶ K) hzero
    have : fibreAtOne.Additive := by
      rw [fibreAtOne_def]
      exact (totalDerivedExtensionScalars TaylorNerve.aug).additive
    rw [Functor.map_zero] at hf
    have hfzero := ((isIsoZero_iff_source_target_isZero _ _).mp hf).1
    let comparison := fibreAtOne.mapIso (e.symm.app A ≪≫ strictIso.app A)
    let H := DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) (1 : ℤ)
    exact hA ((H.map_isZero hfzero).of_iso (H.mapIso comparison).symm)
  refine ⟨A, eA, ?_⟩
  rw [hcycl]
  change IsIso (G.map ((uN).app A)) ∧
    ¬ IsZero (G.obj ((N ⋙ Q).obj A)) ∧ ¬ IsZero (G.obj ((N ⋙ L ⋙ Q).obj A))
  exact ⟨hu, fun hz => htarget (hz.of_iso (asIso (G.map ((uN).app A))).symm), htarget⟩

end Witness

end Masullo.ADII.Hab
