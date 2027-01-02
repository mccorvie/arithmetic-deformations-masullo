module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTuple_Segal

/-!
# Singleton limits and all arities

Paper: Complete I.3.5.5.1, pp. 107–108. A coherent cone of algebras limiting in its singleton fibre is limiting at each arity, including zero.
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

theorem arity_limit (p : X ⟶ nerve FinPointed.{1}) [SSet.SymmetricMonoidal p]
    (c : join Δ[0] K ⟶ (inertSections p : SSet))
    (hc : IsLimitCone (c ≫ atArity p (FinPointed.mk 1))) (m : FinPointed.{1}) :
    IsLimitCone (c ≫ atArity p m) := by
  have : Quasicategory (fiber p (FinPointed.mk 1).vertex : SSet) := inferInstance
  obtain ⟨D, hD⟩ := (isSegal_iff p).mp (SSet.SymmetricMonoidal.isSegal (p := p)) m
  rw [← isLimitCone_comp_iff_of_isCategoricalEquivalence hD]
  refine isLimitCone_of_pi fun i ↦ ?_
  have h : ((c ≫ atArity p m) ≫ CoCartesianTransport.piFunctor D) ≫ Limits.Pi.π _ i =
      c ≫ atArity p m ≫ (D i).functor := by
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun g ↦ c ≫ atArity p m ≫ g) (CoCartesianTransport.piFunctor_π D i)
  exact (congrArg IsLimitCone h).mpr (((related_projection i (D i)).pre c).isLimitCone_iff.2 hc)

theorem tuple_limit (s : S) :
    IsLimitCone (((T).cone ≫ (ihom (nerve (S))).map (At n)) ≫
      evalAt (nerveEquiv.symm s) (Fn n)) := by
  have := derivedArity_symmetricMonoidal R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2
  erw [Category.assoc, CAlgEndpoint.evalAt_natural, ← Category.assoc]
  exact arity_limit (derivedArity R) _ ((T).underlying_at s) n

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
