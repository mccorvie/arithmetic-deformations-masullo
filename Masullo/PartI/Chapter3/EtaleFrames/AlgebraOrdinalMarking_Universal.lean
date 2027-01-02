module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalMarking_Comparison

/-!
# Marking the actual underlying cochains

Paper: Complete I.3.5.5.1, pp. 107–108. Specify the isomorphism on constants while keeping the chosen universal algebra.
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

variable (R) in
theorem alternating_alike : Alike (A₀) (M₀) := by
  have := TotalLoc.quasicategory_singleton R
  refine ((T).underlying_alike (normalizedFamily R)).trans (Alike.symm ?_)
  refine alike_of_transformation (alternatingProjection (R := R)) (toSingleton R) fun c => ?_
  refine (isEquivalence_map_iff _).mp ((toSingleton_localizes R (TotalLoc.endpoint R).2).isEquivalence_map _
    ⟨_, _, _, ?_, rfl⟩)
  exact (HomologicalComplex.mem_quasiIso_iff _).mpr (alternatingProjection_quasiIso c)

theorem prescribe_alternating (β : (res).obj (hm (ℒ (A₀))) ≅ (res).obj (hm (ℒ (M₀)))) :
    ∃ γ : hm (ℒ (A₀)) ≅ hm (ℒ (M₀)), (res).map γ.hom = β.hom := by
  have := TotalLoc.quasicategory_singleton R
  let c := (T).cone ≫ (ihom (nerve (S))).map (U)
  have hc : join.inr _ _ ≫ c = families (G₀) (discreteUnderlying (RS)) :=
    over_map (T).over _
  have hl (s : S) : IsLimitCone (c ≫ evalAt (nerveEquiv.symm s) (One)) := by
    unfold c
    erw [Category.assoc, CAlgEndpoint.evalAt_natural, ← Category.assoc]
    exact (T).underlying_at s
  refine mark_on_constants hc hl ?_ (alternating_alike R) β
  have h : apexFunctor c = A₀ := apexFunctor_map _ _
  rw [← h, apexFunctor_symm]
  rfl

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
