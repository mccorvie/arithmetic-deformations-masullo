module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelPath_Recognition

/-!
# Algebra arrows and their underlying maps

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison is natural on the positive model. Invertibility is detected there by singleton evaluation.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.AlgebraRoof

open CategoryTheory HomologicalComplex Masullo.ADII.Higher SSet
open SSet.HomotopyCategory OperatorSingleton BEDecalage.Residue DerivedCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {R : CommRingCat.{0}} {P A B : ChainAlgebra R}

/-- The forgetful functor to the ordinary unbounded derived category. -/
@[expose] def forget (R : CommRingCat.{0}) :
    (TotalLoc.derivedAlgebras R).obj.HomotopyCategory ⥤
      DerivedCategory (ModuleCat.{0} R) :=
  CAlgEndpoint.forgetDerived R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2

theorem map_iso_iff (f : A ⟶ B) :
    IsIso ((realize R).map f) ↔ QuasiIso ((ChainAlgebra.evaluation R).map f) := by
  refine ⟨fun h => ?_,fun h => (inverts R f h).isIso_homotopyCategoryHomMk⟩
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  apply (NatIso.isIso_map_iff (forgetIso R) f).mp
  exact (forget R).map_isIso ((realize R).map f)

/-- Evaluate a morphism of the homotopy category of commutative derived
algebras, expressed with the original positive chain complexes at the two ends. -/
@[expose] def readMap (u : (realize R).obj A ⟶ (realize R).obj B) :
    Q.obj ((ChainAlgebra.evaluation R).obj A) ⟶ Q.obj ((ChainAlgebra.evaluation R).obj B) :=
  (forgetIso R).inv.app A ≫ (forget R).map u ≫ (forgetIso R).hom.app B

theorem read_map (f : A ⟶ B) :
    readMap ((realize R).map f) = Q.map ((ChainAlgebra.evaluation R).map f) := by
  have h := (forgetIso R).hom.naturality f
  unfold readMap
  erw [h, Iso.inv_hom_id_app_assoc]
  rfl

end Masullo.Complete.EInfinity.AlgebraRoof
