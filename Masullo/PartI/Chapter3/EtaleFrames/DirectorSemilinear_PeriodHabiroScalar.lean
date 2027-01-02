module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodScalarMaps
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource

/-!
# Ordinary scalar extension of the Habiro algebra
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open RelativeTotal CochainComplex.DerivedExtensionScalars
open Masullo.Complete.EInfinity AbsoluteTaylor
open Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
open ToricNerve
open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open DerivedCategory (Q)
open scoped Simplicial TensorProduct NormedField Valued ChangeOfRings

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "φ" => RingHom.comp (B) taylor
local notation "K" => tensorNerve (B)
local notation "HN" => SimplexCategory ⥤ (CommAlgCat Habiro : Type 1)
local notation "SN" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "res" t:max => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras t)
local notation "AH" => affineCochains Habiro
local notation "QH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ Q
local notation "D" => DerivedCategory (ModuleCat Habiro : Type 1)
open SSet SSet.HomotopyCategory OperatorSingleton
local notation "Sm" => smoothZ.FullSubcategory
local notation "Down" => ULiftHom.down
local notation "RW" => CommRingCat.of (Ainf c)
local notation "RH" => CommRingCat.of Habiro
local notation "Rel" T:max => RelativeAlgebra.functor T
local notation "Alt" => ((AH) ⋙ (QH))
local notation "Forget" => AlgebraRoof.forget (RW)
local notation "extended" A:max => paramAlgebra (R := RH)
  (((Down) ⋙ A) ⋙ Rel Habiro) ≫ extend (R := RH) (S := RW) (φ)
open Masullo.ADII.Hab.PrimePower.SiteProduct
local notation "HB" => Hab.commonFunctor habiroData
local notation "D₀" => TotalLoc.derivedAlgebras (RW)

/-- Extend the specific cosimplicial Habiro algebra in commutative
algebras along the composite period homomorphism. -/
@[expose] def extendedHabiro : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj :=
  extended (HB)

/-- The derived extension of the Habiro algebra realizes the given
module extension with the prescribed transpose for every Taylor target. -/
theorem habiro_scalars (h : MarkedRelative (R := RH) (S := RW) (φ) (Down ⋙ HB)) :
    ∃ m : habiroRaw c ≅ read (extendedHabiro c) ⋙ Forget, ScalarMaps c habiroMark m :=
  scalar_maps c habiroMark h

/-- At the actual Taylor diagram the coefficient map used in the
construction is the original composite unit. -/
theorem scalar_expand_eq : scalar_expand c expand = habiroUnit c := by
  refine NatTrans.ext (funext fun i => NatTrans.ext (funext fun n => ?_))
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
