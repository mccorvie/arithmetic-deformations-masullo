module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTuple_Marking

/-!
# The strict resolution at each arity

Paper: Complete I.3.5.5.1, pp. 107–108. Describe the algebra resolution by its actual tuple of complexes, and repeat quasi-isomorphisms in each coordinate.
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

theorem arity_strict :
    Str ≫ At n = nerveMap (strictTuple R n) ≫ Qt := by
  erw [← cancel_mono (fiber (derivedArity R) n.vertex).ι, Category.assoc, Category.assoc,
    atArity_eval, strictToCAlg_eval]
  rfl

theorem arity_discrete :
    d₀ ≫ At n = nerveMap (resolution (RS) ⋙ strictForget (RS) ⋙ Diag) ≫ Qt := by
  erw [toCAlg, Category.assoc]
  exact congrArg ((r₀) ≫ ·) (arity_strict R n)

theorem repeat_equiv {I : Type 1} [Category.{0} I] {F G : I ⥤ Flat} (τ : F ⟶ G)
    (hτ : ∀ i, QuasiIso (τ.app i).hom) :
    (mapTransformation (Qt) (Functor.whiskerRight τ (Diag))).IsEquivalence := by
  have := derivedArity_symmetricMonoidal R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2
  refine mapTransformation_equivalence _ _ fun c ↦ ?_
  let f := (Functor.whiskerRight τ (Diag)).app c
  have h : tupleQuasiIso R n f := fun _ => hτ c
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr ((isEquivalence_map_iff _).mp
    (((TotalLoc.endpoint R).2 n).isEquivalence_map (ComposableArrows.mk₁ f) ⟨_, _, f, h, rfl⟩))
  rfl

@[expose] def arityCounit : Edge (ℒ (Rq)) (ℒ (d₀ ≫ At n)) :=
  (mapTransformation (Qt) (Functor.whiskerRight (resolutionCounit (RS)) (Diag))).ofEq rfl
    (congrArg (ihomObj₀Equiv _ _).symm (arity_discrete R n).symm)

theorem arityCounit_equiv : (arityCounit R n).IsEquivalence := by
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr
    (repeat_equiv R n (resolutionCounit (RS)) (fun B =>
      flatAugmentation_quasiIso R ((resolution (RS)).obj B).X.obj))
  rfl

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
