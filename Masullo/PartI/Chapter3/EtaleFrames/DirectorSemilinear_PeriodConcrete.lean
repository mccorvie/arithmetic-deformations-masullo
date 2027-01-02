module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodTaylorMate
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodMarkingSquare
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Marked
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Adjoint

/-!
# The period adjunction on the actual Taylor expansion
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

/-- For the indicated semilinear map on period coefficients, ordinary
flat extension has exactly the prescribed transpose through the two
successive scalar extensions. -/
theorem period_mate {X : HN} {Y : SN} {M : D}
    (d : Q.obj ((T₀).obj X) ⟶ M)
    (v : (totalDerivedExtensionScalars.{0,0,0} taylor).functor.obj M ⟶ (Qh).obj (Affine.normalize Y))
    (u : X ⟶ (res taylor).obj Y) (s : X ⟶ (res (φ)).obj ((K).obj Y))
    (hu : ∀ (n : ℕ) (x : X.obj ⦋n⦌), (s.app ⦋n⦌).hom x =
      (1 ⊗ₜ[Sh,B] (show Y.obj ⦋n⦌ from (u.app ⦋n⦌).hom x)))
    (hv : d ≫ (totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv _ _ v ≫
      (F).mapDerivedCategory.map ((Qh).map (Descent.normalizationInclusion.app Y)) ≫
      (restrictedDerivedIso Y).hom = (QH).map ((AH).map u)) :
    (derived (φ)).adjunction.homEquiv _ _
      ((derived (φ)).functor.map d ≫
        (totalDerivedExtensionScalarsComp.{0,0} taylor (B)).inv.app M ≫
          (derived (B)).functor.map v ≫ (ordinaryIso c).hom.app Y) =
      Q.map (alternating (φ) (moduleMap (φ) s)) ≫
        (ModuleCat.restrictScalars (φ)).mapDerivedCategoryFactors.inv.app _ := by
  erw [flat_comparison]
  refine taylor_mate u (B) d v (alternating (φ) (moduleMap (φ) s)) hv ?_
  intro n x
  exact (alternating_apply (φ) (moduleMap (φ) s) n x).trans (hu n _)

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
