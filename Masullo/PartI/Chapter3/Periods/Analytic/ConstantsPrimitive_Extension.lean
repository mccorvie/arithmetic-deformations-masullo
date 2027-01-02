module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Calculation
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Arrow
import StacksFrontier.Homology.Tor.DerivedExtensionLocalizationComp

/-!
# Flat scalar extension and reduction

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Apply the computation of the mate to the scalar adjunction used
to define the comparison of inverse limits.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
open CategoryTheory CategoryTheory.Limits DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed
local notation:max "Cpx" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

open CochainComplex.DerivedExtensionScalars RingTheory.TorIndependence
attribute [local instance] HasDerivedCategory.standard
variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
local notation "E" => ModuleCat.extendScalars f
local notation "U" => ModuleCat.restrictScalars f

/-- The comparison of derived reduction with the actual derived scalar
extension in the BMS arrow is invertible. -/
theorem extend_reduction_isIso (hf : f.Flat) (p : ℕ) (X : DerivedCategory (ModuleCat.{1} R)) :
    IsIso (reductionMate (ModuleCat.restrictScalars.{1} f) p (extendAdj f) X) := by
  let F := ModuleCat.extendScalars.{1,1,1} f
  have hL : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).isLeftAdjoint
  have hA : F.Additive := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).left_adjoint_additive
  have hF : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have hG : PreservesFiniteColimits F := inferInstance
  have hf' := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (ModuleCat.{1} R) (ComplexShape.up ℤ))
    F.mapDerivedCategory F.mapDerivedCategoryFactors
  let a := @derivedExtensionScalarsAdjunction.{1,1,1} R S _ _ f _ _
    F.mapDerivedCategory F.mapDerivedCategoryFactors.hom hf'
  let e := (extendAdj f).leftAdjointUniq a
  refine reductionMate_isIso_of_representatives _ _ _ F
    (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).unit
    (fun K => e.hom.app (Q.obj K) ≫ F.mapDerivedCategoryFactors.hom.app K)
    ?_ (fun K => by infer_instance) X
  intro K
  have hu := @derivedExtensionScalarsAdjunction_unit_app.{1,1,1} R S _ _ f _ _
    F.mapDerivedCategory F.mapDerivedCategoryFactors.hom hf' K
  have hv : (extendAdj f).unit.app (Q.obj K) ≫
      (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.map (e.hom.app (Q.obj K)) =
      a.unit.app (Q.obj K) :=
    Adjunction.unit_leftAdjointUniq_hom_app (extendAdj f) a _
  rw [Functor.map_comp, Category.assoc, ← Category.assoc, hv, ← Category.assoc]
  exact (congrArg (fun z => z ≫ (ModuleCat.restrictScalars.{1} f).mapDerivedCategoryFactors.hom.app
    ((Cpx F).obj K)) hu).trans (by
      rw [Category.assoc, Iso.inv_hom_id_app]
      exact Category.comp_id _)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
