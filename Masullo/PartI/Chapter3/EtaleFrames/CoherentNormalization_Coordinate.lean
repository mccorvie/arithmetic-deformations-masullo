module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Operator
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Discrete

/-!
# The discrete coordinates of the coherent normalization
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar OperatorDescent OperatorTuples Series OperatorSingleton
open CategoryOfOperators
open scoped CategoryTheory.Prod MonObj
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance high] CochainComplex.braidedCategory resolutionFlatBraided
variable {J : Type 1} [Category.{0} J]
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "M" p:max a:max => homMk (mapTransformation p a)

attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S]
local notation "ring" T:max => CommRingCat.of T
local notation "alg" T:max => toCAlg (ring T)
local notation "res" T:max => resolution (ring T)
local notation "und" T:max => DiscreteResolution.underlying (ring T) ⋙ degreeZero (ring T)
local notation "U" T:max => TotalLoc.underlying T
local notation "Q" T:max => CAlgEndpoint.toSingleton T
local notation "P" T:max => res T ⋙ forgetMon (Flat T)
local notation "aug" T:max => augmentation (ring T)

@[expose] def coordinate (T : Type) [CommRing T] :
    H(alg T ≫ U T) ≅ H(nerveMap (und T) ≫ Q T) :=
  (edgeIsoOf (toUnderlying T) (toUnderlying_equiv T)).symm ≪≫
    edgeIsoOf (toModule T) (toModule_equiv T)

theorem coordinate_eq (G : J ⥤ CommAlgCat.{0} S) :
    Arrow.mk (preArrow (nerveMap G) (coordinate S).hom) =
      Arrow.mk ((counit (G ⋙ P S)).inv ≫ M (Q S) (Functor.whiskerLeft G (aug S))) := by
  have := TotalLoc.quasicategory_singleton S
  change Arrow.mk (preArrow _ ((edgeIsoOf (toUnderlying S) (toUnderlying_equiv S)).inv ≫
    homMk (toModule S))) = _
  rw [preArrow_comp]
  refine comp_mk (inv_mk (preIso (nerveMap G)
    (edgeIsoOf (toUnderlying S) (toUnderlying_equiv S))) (counit (G ⋙ P S)) ?_) ?_
  · have h := pre_congr (nerveMap G) (arrow_of_edge (toUnderlying S)
      (mapTransformation (onSingleton S) (resolutionCounit (ring S))) rfl)
    rw [pre_stage] at h
    exact h
  · exact congrArg Arrow.mk (pre_stage (Q S) G (aug S))

variable {φ : R →+* S} {F : J ⥤ CommAlgCat.{0} R} {G : J ⥤ CommAlgCat.{0} S}
  (a : Ordinary (R := ring R) («S» := ring S) φ F G)
local notation "E" => Functor.mapHomologicalComplex (ModuleCat.extendScalars φ) (ComplexShape.up ℤ)

/-- Tensor comparison in degree zero for the whole diagram. -/
@[expose] def zeroMap : (F ⋙ und R) ⋙ E ⟶ G ⋙ und S where
  app j := (a.zero j).hom
  naturality _ _ f := a.zero_natural f

end Masullo.Complete.EInfinity.CoherentNormalization
