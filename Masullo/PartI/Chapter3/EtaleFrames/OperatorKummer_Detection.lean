module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Edge
import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarSite_Detection

/-!
# Detecting weak equivalences of the envelope algebras

Paper: Complete I.3.5.3.1, pp. 102–103. A map of cosimplicial algebras which is invertible on the full nerve total is a singleton quasi-isomorphism after the multiplicative realization.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorOrdinal

open CategoryTheory HomologicalComplex DerivedCategory
open Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Foundations.ChartSite
open NormalizedLimit BEDecalage.Residue
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] {X Y : SimplexCategory ⥤ CommAlgCat.{0} R}
local notation "RW" => CommRingCat.of R
local notation "Rel" => RelativeAlgebra.functor R
local notation "e" => ComplexShape.embeddingUpNat

theorem weak_of_total (f : X ⟶ Y) (h : IsIso (nerveTotalMap f)) :
    QuasiIso ((ChainAlgebra.evaluation RW).map ((Rel).map f)) := by
  have hi : IsIso (liftNormalizedMap f) := (NatIso.isIso_map_iff (normalizationLimitIso R) f).mpr h
  have hq := (liftDetects (extendMap (NormalizedLimit.normMap (nerveModulesMap f)) e)).mp hi
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  apply (NatIso.isIso_map_iff (OperatorSingleton.forgetIso RW) ((Rel).map f)).mp
  exact (NatIso.isIso_map_iff (cochainMark R) f).mp ((isIso_Q_map_iff_quasiIso _ _).mpr hq)

end Masullo.Complete.EInfinity.OperatorOrdinal
