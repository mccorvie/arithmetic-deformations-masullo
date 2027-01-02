module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDiscrete_Leg

/-!
# The discrete marking through flat complexes

Paper: Complete I.3.5.5.1, pp. 107–108. The leg and the alternating comparison meet at the same commutative algebra resolution.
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

open Masullo.ADII.Hab.PrimePower
local notation "C" B:max => Functor.obj (C₀) B
local notation "V" B:max => Functor.obj (DiscreteResolution.underlying (RS)) B
local notation "D₀" => (DiscreteResolution.underlying (RS) ⋙ degreeZero (RS))
local notation "sn" B:max => singleObjXSelf (ComplexShape.up ℤ) 0 (V B)
local notation "upN" => ComplexShape.embeddingUpNat

local notation "d₀" => toCAlg (RS)
local notation "F₀" => TotalFamily.functor (T)
local notation "point" f:max => ConcreteCategory.hom (NatTrans.app (NatTrans.app (pre (p₀)) (One)) (op ⦋0⦌)) (ℒ f)

local notation "res₀" => resolution (RS) ⋙ flatUnderlying (RS)
local notation "P₀" => nerveMap (res₀) ≫ toSingleton R
local notation "Z₀" => nerveMap (D₀) ≫ toSingleton R
local notation "dU" => discreteUnderlying (RS)
local notation "endPt" f:max => ℒ (nerveMap f ≫ toSingleton R)
local notation "i₁" => onSingleton R

attribute [local instance high] resolutionFlatBraided
variable (R)

/-- From the complex of a resolution to the underlying object of the discrete algebra. -/
@[expose] def toUnderlying : Edge (ℒ (P₀)) (ℒ (dU)) :=
  (mapTransformation (onSingleton R) (resolutionCounit (RS))).ofEq rfl
    (congrArg (ihomObj₀Equiv _ _).symm (toCAlg_underlying (RS)).symm)

theorem toUnderlying_equiv : (toUnderlying R).IsEquivalence := by
  have := TotalLoc.quasicategory_singleton R
  have h := mapTransformation_equivalence (onSingleton R) (resolutionCounit (RS))
    fun B => by
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr
        (isEquivalence_flatCounit (RS) ((resolution (RS)).obj B).X)
      rfl
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr h
  rfl

/-- The map to the module in degree zero. -/
@[expose] def toModule : Edge (ℒ (P₀)) (ℒ (Z₀)) :=
  mapTransformation (toSingleton R) (augmentation (RS))

theorem toModule_equiv : (toModule R).IsEquivalence := by
  have := TotalLoc.quasicategory_singleton R
  refine mapTransformation_equivalence (toSingleton R) (augmentation (RS)) fun B => ?_
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr (isEquivalence_augmentation (RS) B)
  rfl

/-- Inclusion in the alternating cochains, evaluated on the constant functor. -/
@[expose] def toAlternating : Edge (ℒ (Z₀)) (point (M₀)) :=
  (mapTransformation (toSingleton R) (insertConstants R)).ofEq rfl
    (pre_app_app_ihomObj₀Equiv_symm (p₀) (M₀)).symm

theorem toAlternating_equiv : (toAlternating R).IsEquivalence := by
  have := TotalLoc.quasicategory_singleton R
  have h := mapTransformation_equivalence (toSingleton R) (insertConstants R) fun B => by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr
      ((isEquivalence_map_iff _).mp ((toSingleton_localizes R (TotalLoc.endpoint R).2).isEquivalence_map
        (ComposableArrows.mk₁ (insertAlgebra B))
        ⟨_, _, insertAlgebra B, (HomologicalComplex.mem_quasiIso_iff _).mpr (insert_quasi B), rfl⟩))
    rfl
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr h
  rfl

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
