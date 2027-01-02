module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTuple_Flat
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTuple_Cone
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTuple_Change

/-!
# Prescribed arity markings

Paper: Complete I.3.5.5.1, pp. 107–108. The comparison between the coherent algebra at arity n and the tuple of flat replacements can be pinned to any specified equivalence on the constant diagrams.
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
local notation "resN" => mapHomotopyCategory (NatTrans.app (pre (p₀)) (Fn n))
local notation "D₁" => (Tot) ≫ At n
local notation "M₁" => tupleModel R n

theorem tuple_restriction
    (β : (resN).obj (H (D₁)) ≅ (resN).obj (H (M₁))) :
    ∃ γ : H (D₁) ≅ H (M₁), (resN).map γ.hom = β.hom := by
  have := derivedArity_symmetricMonoidal R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2
  let c := (T).cone ≫ (ihom (nerve (S))).map (At n)
  have hc : join.inr _ _ ≫ c = families (G₀) (toCAlg (RS) ≫ At n) :=
    over_map (T).over (At n)
  refine mark_on_constants hc (tuple_limit R n) ?_ (tuple_alike R n) β
  have h : apexFunctor c = D₁ := apexFunctor_map _ _
  rw [← h, apexFunctor_symm]
  rfl

theorem prescribe_tuple
    (β : H (p₀ ≫ (D₁)) ≅ H (p₀ ≫ (M₁))) :
    ∃ γ : H (D₁) ≅ H (M₁), preArrow (p₀) γ.hom = β.hom := by
  have := derivedArity_symmetricMonoidal R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2
  exact lift_moved ((pre (p₀)).app (Fn n))
    (pre_app_app_ihomObj₀Equiv_symm _ _) (pre_app_app_ihomObj₀Equiv_symm _ _)
    (tuple_restriction R n) β

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
