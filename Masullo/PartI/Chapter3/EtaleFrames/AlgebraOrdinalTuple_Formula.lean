module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTuple_Constants

/-!
# Normalized equivalences at every arity

Paper: Complete I.3.5.5.1, pp. 107–108. Pin each comparison to its leg at zero and the specific resolution maps on every constant diagram of algebras.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "preH" t:max => mapHomotopyCategory (NatTrans.app (pre t) Y)
local notation "atH" t:max => mapHomotopyCategory (evalAt t Y)

local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U
local notation "jbase" K:max => join.inr Δ[0] K

open CAlgEndpoint AlgebraTotalization RelativeTower
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R]
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Δ" => SimplexCategory
local notation "S" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "C₀" => (Functor.const SimplexCategory : Alg ⥤ S)
local notation "G₀" => AlgebraTotalization.levels (R := CommRingCat.of R) (inputs R)
local notation "p₀" => nerveMap (C₀)
local notation "k₀" => nerveEquiv.symm (ULift.up (⦋0⦌ : Δ) : J)

open Masullo.ADIV.PrimeComparison TauCeti Masullo.ADII.Higher Masullo.ADII.Hab.PrimePower.CosimplicialCup
open HomologicalComplex Masullo.Foundations.ChartSite DiscreteResolution
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex (FinPointed.mk 1)) : SSet)
local notation "T" => RelativeTower.universal R
local notation "U" => TotalLoc.underlying RS
local notation "A₀" => TotalFamily.functor (T) ≫ (U)
local notation "AC" => (affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1))
local notation "M₀" => nerveMap (AC) ≫ toSingleton R
local notation "res" => mapHomotopyCategory (NatTrans.app (pre (p₀)) (One))

local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "P" => derivedArity R
local notation "At" i:max => atArity (derivedArity R) i
local notation "Tot" => TotalFamily.functor (T)
local notation "Fn" i:max => (fiber (derivedArity R) (FinPointed.vertex i) : SSet)
variable (R) (n : FinPointed.{1})

local notation "H" w:max => hm (ℒ w)
local notation "D₁" => (Tot) ≫ At n
local notation "M₁" => tupleModel R n
local notation "R₀" => resolution (RS) ⋙ flatUnderlying (RS)
local notation "D₀" => (DiscreteResolution.underlying (RS) ⋙ degreeZero (RS))
local notation "d₀" => toCAlg (RS)
local notation "r₀" => nerveMap (resolution (RS))
local notation "Str" => strictToCAlg R (And.left (TotalLoc.endpoint R)) (And.right (TotalLoc.endpoint R))
local notation "Qt" => onTuples R n
local notation "Diag" => repeatFlat R n
local notation "Rq" => nerveMap ((R₀) ⋙ flatReplacement R ⋙ Diag) ≫ Qt
local notation "Zq" => nerveMap ((D₀) ⋙ flatReplacement R ⋙ Diag) ≫ Qt
attribute [local instance high] resolutionFlatBraided

@[expose] def constantTupleMarking : H (p₀ ≫ (D₁)) ≅ H (p₀ ≫ (M₁)) :=
  edgeIsoOf (arityLeg R n) (arityLeg_equiv R n) ≪≫
    (edgeIsoOf (arityCounit R n) (arityCounit_equiv R n)).symm ≪≫
    edgeIsoOf (arityAugmentation R n) (arityAugmentation_equiv R n) ≪≫
    edgeIsoOf (arityInclusion R n) (arityInclusion_equiv R n)

def markedTuple : H (D₁) ≅ H (M₁) :=
  (prescribe_tuple R n (constantTupleMarking R n)).choose

theorem markedTuple_restriction :
    preArrow (p₀) (markedTuple R n).hom = (constantTupleMarking R n).hom :=
  (prescribe_tuple R n (constantTupleMarking R n)).choose_spec

theorem markedTuple_square :
    homMk (arityCounit R n) ≫ (edgeIsoOf (arityLeg R n) (arityLeg_equiv R n)).inv ≫
        preArrow (p₀) (markedTuple R n).hom =
      homMk (arityAugmentation R n) ≫ homMk (arityInclusion R n) := by
  rw [markedTuple_restriction]
  exact marking_cancel (edgeIsoOf (arityLeg R n) (arityLeg_equiv R n))
    (edgeIsoOf (arityCounit R n) (arityCounit_equiv R n))
    (edgeIsoOf (arityAugmentation R n) (arityAugmentation_equiv R n))
    (edgeIsoOf (arityInclusion R n) (arityInclusion_equiv R n))

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
