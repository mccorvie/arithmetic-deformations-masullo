module

public import Masullo.PartI.Chapter2.Globalisation.EnvelopeCompletionsExact
public import Masullo.PartI.Chapter3.QDeRham.HabiroNormalizedTieExact

/-! # Products under change of the prime-power envelope

Complete, Theorem I.2.3.5.1, pp. 68–69 (`1:thm:change-envelope`, TeX 5133–5200).
Multiplication acts on the common cosimplicial algebras before totalization.
To identify the resulting map of commutative ℐ-chain algebras with (I.2.3.5.2),
we compare their underlying complexes first with alternating cochains and then
with derived cyclotomic completion.
-/

public section
noncomputable section

namespace Masullo.Complete.Globalisation.PrimePower

open CategoryTheory Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmoothZ" => Affine.smoothRings.FullSubcategory
local notation "EvD" => ChainAlgebra.evaluation (CommRingCat.of Habiro) ⋙ DerivedCategory.Q
local notation "toAlt" => Functor.whiskerRight (RelativeAlgebra.toAlternating Habiro) DerivedCategory.Q

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Multiplicative totalization of the
common Čech–Alexander nerve built with the prime-power Adams algebra `F`. -/
@[expose] def algebraFunctorF : SmoothZ ⥤ ChainAlgebra (CommRingCat.of Habiro) :=
  commonFunctor dataF ⋙ RelativeAlgebra.functor Habiro

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Multiplication induces a natural
map of commutative ℐ-chain algebras over the Habiro ring. -/
@[expose] def algebraChange : habiroAlgebraFunctor ⟶ algebraFunctorF :=
  Functor.whiskerRight commonChange (RelativeAlgebra.functor Habiro)

/-- The change of envelope is an isomorphism already in commutative ℐ-chain algebras. -/
theorem isIso_algebraChange : IsIso algebraChange :=
  have := isIso_commonChange
  inferInstanceAs (IsIso (Functor.whiskerRight commonChange (RelativeAlgebra.functor Habiro)))

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The derived cyclotomic
completion unit on the alternating total complex for `F`. -/
@[expose] def cohomologyUnitF : derivedTotalFunctor dataF ⟶ envelopeCohomology dataF :=
  Functor.whiskerLeft (derivedTotalFunctor dataF) cyclotomicCompletionUnit

/-- The change of total complexes intertwines the two completion units. -/
theorem cohomologyUnitF_change (A : SmoothZ) :
    derivedTotalChange.app A ≫ cohomologyUnitF.app A =
      habiroCohomologyUnit.app A ≫ cohomologyChange.app A := by
  rw [habiroCohomologyUnit_app]
  exact cyclotomicCompletionUnit.naturality (derivedTotalChange.app A)

/-- The total complex for `F` is already complete since the unit for `B`
and the changes before and after completion are isomorphisms. -/
theorem isIso_cohomologyUnitF : IsIso cohomologyUnitF := by
  have := isIso_totalChange
  have : IsIso derivedTotalChange := inferInstanceAs (IsIso (Functor.whiskerRight totalChange _))
  have := isIso_habiroCohomologyUnit
  have := isIso_cohomologyChange
  exact IsIso.of_isIso_fac_left (f := derivedTotalChange)
    (h := habiroCohomologyUnit ≫ cohomologyChange) (NatTrans.ext (funext cohomologyUnitF_change))

section Alternating

private theorem isIso_toAlt : IsIso (toAlt) := by
  have (X : SimplexCategory ⥤ CommAlgCat.{0} Habiro) : IsIso ((toAlt).app X) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (RelativeAlgebra.quasiIso_toAlternating_app Habiro X)
  exact NatIso.isIso_of_isIso_app _

end Alternating

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. The underlying complex of the
algebra functor for `F` represents `C_ℋ(A;F)` naturally in `A`. -/
def realizesAffineF : algebraFunctorF ⋙ EvD ≅ envelopeCohomology dataF :=
  Functor.isoWhiskerLeft (commonFunctor dataF) (@asIso _ _ _ _ _ isIso_toAlt) ≪≫
    @asIso _ _ _ _ _ isIso_cohomologyUnitF

/-- The realization at a smooth finitely presented ℤ-algebra `A`. -/
@[expose] def realizeF (A : SmoothZ) :
    (EvD).obj (algebraFunctorF.obj A) ≅ (envelopeCohomology dataF).obj A :=
  realizesAffineF.app A

/-- The realization for `F` factors through its alternating cochains and completion unit. -/
theorem realizeF_hom (A : SmoothZ) :
    (realizeF A).hom = (toAlt).app ((commonFunctor dataF).obj A) ≫ cohomologyUnitF.app A := by
  rfl

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. The equivalence (I.2.3.5.2)
respects products. The underlying map of the strict algebra isomorphism
agrees with the change of completed complexes under the two realizations. -/
theorem algebraChange_realizes (A : SmoothZ) :
    (EvD).map (algebraChange.app A) ≫ (realizeF A).hom =
      realizesAffine.hom.app A ≫ cohomologyChange.app A := by
  erw [realizeF_hom, realizesAffine_hom, NatTrans.comp_app, Category.assoc, ← cohomologyUnitF_change]
  exact (toAlt).naturality_assoc (commonChange.app A) (cohomologyUnitF.app A)

end Masullo.Complete.Globalisation.PrimePower
