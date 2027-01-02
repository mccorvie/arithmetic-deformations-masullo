module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodConcrete

/-!
# The ordinary marking through the alternating comparison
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
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1) ⋙ Q
local notation "QH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ Q
local notation "F" => ModuleCat.restrictScalars taylor
local notation "D" => DerivedCategory (ModuleCat Habiro : Type 1)
local notation "ι" => ComplexShape.embeddingUpNat
local notation "T₀" => (AH) ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1)
open RelativeAlgebra OperatorSingleton
local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "E" => ChainAlgebra.evaluation (RW)
local notation "W" => DerivedCategory (ModuleCat (Ainf c) : Type 1)
local notation "mid" X:max => Q.map (NatTrans.app (toAlternating (Ainf c)) (Functor.obj (K) X))

/-- The specified marking of the flat model reads the actual
alternating comparison after passage to arity one. -/
theorem ordinary_mark (Y : SN) :
    (ordinaryMark c).hom.app Y ≫ (mid Y) = (ordinaryIso c).hom.app Y := by
  exact ordinary_square ((ordinaryIso c).app Y)
    ((OperatorOrdinal.alternatingIso (Ainf c)).app ((K).obj Y))
    ((forgetIso (RW)).app ((Rel).obj ((K).obj Y))) _
    (OperatorOrdinal.alternatingIso_hom (Ainf c) ((K).obj Y))

/-- Removal of the alternating comparison uses precisely its known
quasi-isomorphism on these cosimplicial coefficients. -/
theorem ordinary_mark_iso (Y : SN) : IsIso (mid Y) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (RelativeAlgebra.quasiIso_toAlternating_app (Ainf c) ((K).obj Y))

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
