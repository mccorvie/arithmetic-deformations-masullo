module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ScalingComposite

/-!
# The resolution used to define décalage

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the very same replacement of a diagram as in the construction
of the derived functor. Its augmentation is a quasi-isomorphism
before applying any global sections functor.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power

open CategoryTheory CategoryTheory.Limits Masullo.ADI.Scholze

variable {A : Type 1} [CommRing A] (t : A)
local notation "M" => (ModuleCat A : Type 2)

variable {D : Type 1} [SmallCategory D]
local notation "C" => CochainComplex (D ⥤ M) ℤ
local notation "Ev" => HomologicalComplex.complexOfFunctorsToFunctorToComplex
variable (K : CochainComplex (D ⥤ ModuleCat.{1} A) ℤ)


open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

/-- Assemble the pointwise free resolutions, with all transition maps. -/
@[expose] def resolved : C :=
  (assembleComplex D).obj ((Ev).obj K ⋙ freeResolve)

/-- Augmentation to the original complex of diagrams. -/
@[expose] def augmentation : resolved K ⟶ K :=
  (assembleComplex D).map (Functor.whiskerLeft ((Ev).obj K) freeCounit)

theorem augmentation_quasiIso : QuasiIso (augmentation K) :=
  (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun d =>
    freeCounit_quasiIso (((Ev).obj K).obj d)

/-- The object obtained by décalage of the free diagram computes the
specified derived décalage. -/
def resolvedIso :
    Q.obj (raw t (resolved K)) ≅ (derivedEtaDiagram D t).obj (Q.obj K) :=
  let e : Q ⋙ derivedEtaDiagram D t ≅ etaDiagram D t ⋙ Q :=
    Localization.fac _ (etaDiagram_inverts D t) Q
  (e.app K).symm

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power
