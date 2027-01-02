module

public import Masullo.GeneralBases.Sec5
public import Masullo.PartII.Chapter3.Relative.EtaleMixedHorizontalForms_BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.PolynomialFormsDecomposition
import StacksFrontier.AlgebraicGeometry.Crystalline.ModuleDifferentials.Universal

/-! # Positive-form coefficients for the Čech–Alexander calculation

We identify the sections chosen by `exists_tensorForms` with the exterior
power of the quotient of Kähler differentials by PD relations. The formula
on differential words determines every restriction, including non-open maps.
-/

public section
noncomputable section

namespace Masullo.AffineCris.HorizontalForms

open CategoryTheory Crystalline Opposite
open scoped TensorProduct

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}

/-- The structure crystal is cartesian on affine opens. -/
theorem structureQcoh (S : CrisBase A) : qcohaffine (structureModule S) :=
  fun _ _ f _ ↦ structure_isCrystal S f

/-- The canonical exterior power agrees on words with the exterior power
of any module representing PD derivations. -/
theorem wedgeEquiv (X : Cris S) (μ : ℕ) {M : Type u} [AddCommGroup M]
    [Module X.B M] (d : DividedPowerDerivation A X.B (algebraMap A X.B) M)
    (hd : ∀ {L : Type u} [AddCommGroup L] [Module X.B L]
      (D : DividedPowerDerivation A X.B (algebraMap A X.B) L),
      ∃! f : M →ₗ[X.B] L, ∀ b : X.B, f (d b) = D b) :
    ∃ e : dividedPowerDifferentialForms (A := A) X.B.dividedPowers μ ≃ₗ[X.B] (⋀[X.B]^μ M),
      ∀ b : Fin μ → X.B, e (exteriorPower.ιMulti X.B μ
        (fun i ↦ dividedPowerDifferential (A := A) X.B.dividedPowers (b i))) =
        exteriorPower.ιMulti X.B μ (fun i ↦ d (b i)) := by
  let D := universalDividedPowerDerivation (A := A) (B := X.B)
  obtain ⟨h, hh, _⟩ := hd D
  obtain ⟨g, hg, _⟩ := dividedPowerDifferentials_lift X.B d
  obtain ⟨_, _, hu⟩ := hd d
  obtain ⟨_, _, gu⟩ := dividedPowerDifferentials_lift X.B D
  let a : dividedPowerDifferentials (A := A) X.B.dividedPowers ≃ₗ[X.B] M :=
    LinearEquiv.ofLinearMap g h
    ((hu _ fun b ↦ (congrArg g (hh b)).trans (hg b)).trans (hu _ (fun _ ↦ rfl)).symm)
    ((gu _ fun b ↦ (congrArg h (hg b)).trans (hh b)).trans (gu _ (fun _ ↦ rfl)).symm)
  refine ⟨exteriorPowerCongr μ a, fun b ↦ ?_⟩
  exact (DividedPowerPolynomial.exteriorPowerCongr_ιMulti μ a _).trans
    (congrArg _ (funext fun i ↦ hg (b i)))

/-- Differential words generate the exterior power over the ambient ring. -/
theorem word_induction {B : Type*} [CommRing B] [Algebra A B] {J : Ideal B}
    (δ : DividedPowers J) (μ : ℕ)
    (p : dividedPowerDifferentialForms (A := A) δ μ → Prop)
    (word : ∀ b : Fin μ → B, p (exteriorPower.ιMulti B μ
      (fun i ↦ dividedPowerDifferential (A := A) δ (b i))))
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (r : B) x, p x → p (r • x)) (x) : p x := by
  let d := dividedPowerDifferential (A := A) δ
  have hx : x ∈ Submodule.span B (exteriorPower.ιMulti B μ ''
      {a : Fin μ → dividedPowerDifferentials (A := A) δ | Set.range a ⊆ Set.range d}) := by
    rw [exteriorPower.ιMulti_span_of_span B μ _ (dividedPowerDifferentials_span (A := A) δ)]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp hu
    exact word b
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul r x _ hx => exact smul r x hx

section

variable [Algebra.FiniteType A S.R]

attribute [local instance] open_finiteType
local notation "G" S:arg μ:arg => tensorForms (structureModule S) (structureQcoh S) μ

private def wordEquiv (μ : ℕ) (X : AffineCris S) :
    dividedPowerDifferentialForms (A := A) X.thickening.B.dividedPowers μ ≃ₗ[X.thickening.B]
      ((G S μ).sheaf.obj.obj (op X)) :=
  (wedgeEquiv X.thickening μ X.thickening.d X.thickening.d_universal).choose ≪≫ₗ
    (TensorProduct.lid X.thickening.B _).symm ≪≫ₗ
    TensorProduct.congr (ULift.moduleEquiv.symm :
      X.thickening.B ≃ₗ[X.thickening.B] ULift.{u+1} X.thickening.B) (LinearEquiv.refl _ _) ≪≫ₗ
    (exists_tensorForms (structureModule S) (structureQcoh S) μ).choose_spec.choose X

private theorem wordEquiv_word (μ : ℕ) (X : AffineCris S) (b : Fin μ → X.thickening.B) :
    wordEquiv μ X (exteriorPower.ιMulti X.thickening.B μ
      (fun i ↦ dividedPowerDifferential (A := A) X.thickening.B.dividedPowers (b i))) =
    (exists_tensorForms (structureModule S) (structureQcoh S) μ).choose_spec.choose X
      (ULift.up 1 ⊗ₜ exteriorPower.ιMulti X.thickening.B μ (fun i ↦ X.thickening.d (b i))) := by
  exact congrArg (fun v ↦ (exists_tensorForms (structureModule S) (structureQcoh S) μ).choose_spec.choose X
    (ULift.up 1 ⊗ₜ v)) ((wedgeEquiv X.thickening μ X.thickening.d X.thickening.d_universal).choose_spec b)

private theorem wordEquiv_natural (μ : ℕ) {X Y : AffineCris S} (f : X ⟶ Y)
    (x : dividedPowerDifferentialForms (A := A) Y.thickening.B.dividedPowers μ) :
    (G S μ).sheaf.obj.map f.op (wordEquiv μ Y x) =
    wordEquiv μ X (mapDifferentialFormsOfDPMorphism Y.thickening.B.ideal
      Y.thickening.B.dividedPowers X.thickening.B.dividedPowers f.ring f.pd μ x) := by
  induction x using word_induction (A := A) Y.thickening.B.dividedPowers μ with
  | word b =>
    rw [wordEquiv_word, mapDifferentialFormsOfDPMorphism_ιMulti_d, wordEquiv_word μ X (fun i ↦ f.ring (b i))]
    exact (exists_tensorForms (structureModule S) (structureQcoh S) μ).choose_spec.choose_spec
      f (ULift.up 1) b |>.trans (congrArg (fun z ↦
        (exists_tensorForms (structureModule S) (structureQcoh S) μ).choose_spec.choose X
          (ULift.up z ⊗ₜ exteriorPower.ιMulti X.thickening.B μ
            (fun i ↦ X.thickening.d (f.ring (b i))))) (map_one f.ring))
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, Coeff.restrict_smul, LinearMap.map_smulₛₗ, map_smul, hx]; rfl

/-- Paper: GB Corollary 5.2.2, p. 30. The structure coefficient tensored
with PD forms has the usual sections and the actual PD pullbacks on all arrows. -/
theorem sectionsEquiv (S : CrisBase A) [Algebra.FiniteType A S.R] (μ : ℕ) :
    ∃ e : ∀ X : AffineCris S, dividedPowerDifferentialForms (A := A)
        X.thickening.B.dividedPowers μ ≃ₗ[X.thickening.B] ((G S μ).sheaf.obj.obj (op X)),
      ∀ {X Y : AffineCris S} (f : X ⟶ Y) x, (G S μ).sheaf.obj.map f.op (e Y x) =
        e X (mapDifferentialFormsOfDPMorphism Y.thickening.B.ideal
          Y.thickening.B.dividedPowers X.thickening.B.dividedPowers f.ring f.pd μ x) :=
  ⟨wordEquiv μ, fun {_ _} f ↦ wordEquiv_natural μ f⟩

/-- Paper: GB Corollary 5.2.2, p. 30. The PD-form coefficient is
quasi-coherent on all affine open restrictions. -/
theorem qcoh (S : CrisBase A) [Algebra.FiniteType A S.R] (μ : ℕ) :
    qcohaffine (G S μ) := by
  intro X Y f hr
  let := f.ring.toRingHom.toAlgebra
  have := hr.1
  have het : RingHom.Etale f.ring.toRingHom :=
    (AlgebraicGeometry.HasRingHomProperty.Spec_iff
      (P := @AlgebraicGeometry.Etale) (φ := CommRingCat.ofHom f.ring.toRingHom)).mp inferInstance
  have : Algebra.Etale Y.thickening.B X.thickening.B := het
  obtain ⟨w, hw⟩ := formsBaseChange _ _ f.ring f.pd hr.2 (Algebra.Etale.formallyEtale) μ
  obtain ⟨e, he⟩ := sectionsEquiv S μ
  let t := TensorProduct.AlgebraTensorModule.congr
    (LinearEquiv.refl X.thickening.B X.thickening.B) (e Y).symm
  refine ⟨t ≪≫ₗ w ≪≫ₗ e X, fun x ↦ ?_⟩
  change e X (w (1 ⊗ₜ (e Y).symm x)) = _
  rw [hw, ← he, LinearEquiv.apply_symm_apply]

/-- Paper: GB Corollary 5.2.2, p. 30. Surjections lift both the coefficients
and every letter of a differential word. -/
theorem preservesSurjections (S : CrisBase A) [Algebra.FiniteType A S.R] (μ : ℕ) :
    PreservesSurjections (G S μ) := by
  intro X Y f hf y
  obtain ⟨e, he⟩ := sectionsEquiv S μ
  obtain ⟨y, rfl⟩ := (e X).surjective y
  induction y using word_induction (A := A) X.thickening.B.dividedPowers μ with
  | word b =>
    choose a ha using fun i ↦ hf (b i)
    refine ⟨e Y (exteriorPower.ιMulti Y.thickening.B μ
      (fun i ↦ dividedPowerDifferential (A := A) Y.thickening.B.dividedPowers (a i))), ?_⟩
    rw [he, mapDifferentialFormsOfDPMorphism_ιMulti_d]
    exact congrArg (e X) (congrArg _ (funext fun i ↦ congrArg
      (dividedPowerDifferential (A := A) X.thickening.B.dividedPowers) (ha i)))
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a+b, by rw [map_add, ha, hb, map_add]⟩
  | smul r x hx =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨s, rfl⟩ := hf r
    exact ⟨s • a, by rw [Coeff.restrict_smul, ha, map_smul]⟩

end

end Masullo.AffineCris.HorizontalForms
