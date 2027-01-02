module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily
import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit

/-!
# Unconditional coherent functor of affine Habiro commutative algebras

Paper: Complete Theorem I.1.6.4.3, p. 46 (`1:thm:infty`, clauses c1–c2 objectwise).
Combines the cosimplicial normalization limit without flatness (`exists_isLimitCone_cochains`)
with the parameterized Habiro algebra family (`exists_habiroAlgebras`, `habiroAlgebras_line`)
to produce unconditionally, for all smooth `ℤ`-algebras and all their homomorphisms, a coherent
functor `nerve SmoothZ ⟶ (TotalLoc.derivedAlgebras ℋ).obj` whose value at every smooth algebra `A`
is the limit of the discrete commutative algebras `E^a(A)` over `[a] ∈ Δ` with underlying complex
`C_ℋ(A)`, and is nonzero on the affine line.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.HabiroFamily

open CategoryTheory Limits SSet SSet.HomotopyCategory TauCeti Opposite
open Masullo.ADII.Affine Masullo.ADII.Hab
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard uliftCategory

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "HH" => CommRingCat.of Habiro

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. Every cosimplicial commutative `R`-algebra (flat or
not) admits a `NormalizationCone` identifying the limit of its levels in the derived category with
its normalized cochains. -/
theorem normalizationCone_of_cosimplicial (R : CommRingCat.{0})
    (F : SimplexCategory ⥤ CommAlgCat.{0} R) :
    Nonempty (NormalizationCone F) := by
  have := TotalLoc.quasicategory_singleton R
  obtain ⟨e, he, hle, φ, hφ, _⟩ := exists_isLimitCone_cochains R F
  have hover : join.inr _ _ ≫ e = nerveMap (deltaIndex ⋙ F) ≫ discreteUnderlying R :=
    he.trans (Category.assoc _ _ _)
  have hapex : e.app (.op ⦋0⦌) (joinApex _) = apex e := rfl
  have htgt : (diagram (toSingleton R)).obj ((totalization R).obj F) =
      HomotopyCategory.mk ((toSingleton R).app (.op ⦋0⦌)
        (nerveEquiv.symm ((totalization R).obj F))) := rfl
  let φ' : HomotopyCategory.mk (apex e) ⟶
      HomotopyCategory.mk ((toSingleton R).app (.op ⦋0⦌)
        (nerveEquiv.symm ((totalization R).obj F))) :=
    eqToHom (congrArg HomotopyCategory.mk hapex.symm) ≫ φ ≫ eqToHom htgt
  have hφ' : IsIso φ' := inferInstance
  obtain ⟨pt, hpt⟩ := SSet.HomotopyCategory.homMk_surjective φ'
  refine ⟨⟨e, hover, hle, pt, ?_⟩⟩
  rw [SSet.Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, hpt]
  exact hφ'

/-- Paper: Complete Theorem I.1.6.4.3, p. 46 (clauses c1–c2, objectwise underlying identification).
Unconditional existence of the coherent functor of affine Habiro commutative algebras on all smooth
`ℤ`-algebras and all their homomorphisms, with zero flatness hypothesis and pure standard axioms. -/
theorem exists_habiroAlgebras_unconditional :
    ∃ T : TotalFamily commonFamily, ∀ A : SmoothZ,
      IsLimitCone (T.cone ≫ evalAt (nerveEquiv.symm A) (TotalLoc.derivedAlgebras HH).obj) ∧
        Nonempty ((algebraToDerived HH).obj ((diagram T.functor).obj A) ≅ habiroCohomology.obj A) :=
  exists_habiroAlgebras fun A ↦ normalizationCone_of_cosimplicial HH (commonFamily.obj A)

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The unconditional coherent Habiro algebra functor is
nonzero on the integral affine line. -/
theorem habiroAlgebras_line_unconditional :
    ∃ (T : TotalFamily commonFamily) (A : SmoothZ) (_ : A.obj ≃+* Polynomial ℤ),
      ¬ IsZero ((algebraToDerived HH).obj ((diagram T.functor).obj A)) := by
  have h := fun A : SmoothZ ↦ normalizationCone_of_cosimplicial HH (commonFamily.obj A)
  obtain ⟨T, _⟩ := exists_habiroAlgebras h
  obtain ⟨A, e, hne⟩ := habiroAlgebras_line T h
  exact ⟨T, A, e, hne⟩

end Masullo.Complete.EInfinity.HabiroFamily
