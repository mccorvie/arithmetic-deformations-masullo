module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTuple_Resolution

/-!
# Comparisons on constants for tuples

Paper: Complete I.3.5.5.1, pp. 107–108. Use the augmentation and the degree-zero inclusion in every entry, keeping the specific maps.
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

@[expose] def arityAugmentation : Edge (ℒ (Rq)) (ℒ (Zq)) :=
  mapTransformation (Qt) (Functor.whiskerRight
    (Functor.whiskerRight (augmentation (RS)) (flatReplacement R)) (Diag))

theorem arityAugmentation_equiv : (arityAugmentation R n).IsEquivalence :=
  repeat_equiv R n (Functor.whiskerRight (augmentation (RS)) (flatReplacement R))
    (fun B => flatReplacement_quasiIso R _ (DiscreteResolution.augmentation_quasiIso (R := RS) B))

@[expose] def arityInclusion : Edge (ℒ (Zq)) (ℒ (p₀ ≫ (M₁))) :=
  mapTransformation (Qt) (Functor.whiskerRight
    (Functor.whiskerRight (insertConstants R) (flatReplacement R)) (Diag))

theorem arityInclusion_equiv : (arityInclusion R n).IsEquivalence :=
  repeat_equiv R n (Functor.whiskerRight (insertConstants R) (flatReplacement R))
    (fun B => flatReplacement_quasiIso R _ (insert_quasi B))

@[expose] def arityLeg : Edge (ℒ (p₀ ≫ (D₁))) (ℒ (d₀ ≫ At n)) :=
  ((constantLeg R).map ((ihom (nerve (Alg))).map (At n))).ofEq
    (post_vertex _ _) (post_vertex _ _)

theorem arityLeg_equiv : (arityLeg R n).IsEquivalence :=
  (Edge.isEquivalence_iff_of_edge_eq (by rfl)).mpr
    ((constantLeg_equiv R).map ((ihom (nerve (Alg))).map (At n)))

theorem arityLeg_hom :
    postArrow (At n) (homMk (constantLeg R)) = homMk (arityLeg R n) :=
  postArrow_edge (At n) _ _ rfl

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
