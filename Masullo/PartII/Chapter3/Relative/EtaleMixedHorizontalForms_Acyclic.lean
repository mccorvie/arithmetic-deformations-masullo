module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedHorizontalForms_Coefficients
public import Masullo.PartII.Chapter3.Relative.EtaleMixedHorizontalForms_Tower
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! # Acyclicity of the horizontal positive-form rows

For each fixed base precision in Complete II.3.5.2.2, the relative smooth
presentation gives a Čech–Alexander complex. Apply GB Proposition 5.2.1
with PD-form coefficients and use crystalline vanishing in positive form
degree. The result includes cohomological degree zero.
-/

public section
noncomputable section

namespace Masullo.AffineCris.HorizontalForms

open CategoryTheory CategoryTheory.Limits

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}

attribute [local instance] ModuleCat.hasLimitsOfShape

section

private theorem acyclic_of_derived_iso {V : Type*} [Category* V] [Abelian V]
    [HasDerivedCategory V] (K L : CochainComplex V ℕ)
    (e : DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat) ≅
      DerivedCategory.Q.obj (L.extend ComplexShape.embeddingUpNat))
    (h : ∀ i, IsZero (K.homology i)) : L.Acyclic := by
  intro i
  let H := DerivedCategory.homologyFunctor V (i : ℤ)
  let a (C : CochainComplex V ℕ) :
      H.obj (DerivedCategory.Q.obj (C.extend ComplexShape.embeddingUpNat)) ≅ C.homology i :=
    (DerivedCategory.homologyFunctorFactors V (i : ℤ)).app
      (C.extend ComplexShape.embeddingUpNat) ≪≫
        C.extendHomologyIso ComplexShape.embeddingUpNat (j := i) rfl
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (h i).of_iso ((a L).symm ≪≫ H.mapIso e.symm ≪≫ a K)

end

/-- Paper: Complete II.3.5.2.2, p. 189, GB Proposition 5.2.1, p. 28 and
Corollary 5.2.2, p. 30. For every smooth presentation and every positive
form degree, the horizontal Čech–Alexander complex of PD forms is acyclic. -/
theorem tensorForms_acyclic [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (h : qcohaffine (structureModule S)) (μ : ℕ) (hμ : 0 < μ) :
    ((cechAlexander _).obj ((evaluate (nerve S π hπ)).obj
      (tensorForms (structureModule S) h μ).sheaf)).Acyclic := by
  let G := tensorForms (structureModule S) h μ
  let I := (resolutions_exist G (nerve S π hπ)).1.some
  have hl := vanishingLimOne_of_preservesSurjections π hπ G (preservesSurjections S μ)
  obtain ⟨e, -⟩ := (chaoticH π hπ G (qcoh S μ) hl I).exists
  let := HasDerivedCategory.standard (ModuleCat.{u+1} A)
  exact acyclic_of_derived_iso (derivedSections I) _ e
    (fun i ↦ HFOmega_ADI (structureModule S) h μ hμ i I)

end Masullo.AffineCris.HorizontalForms
