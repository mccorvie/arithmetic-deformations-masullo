module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodRecognizePoint
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Scalar
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Semilinear

/-!
# The composite of semilinear maps on diagrams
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
open SSet SSet.HomotopyCategory OperatorSingleton
local notation "Sm" => smoothZ.FullSubcategory

/-- The tensor unit at an arbitrary Taylor coefficient diagram. -/
@[expose] def scalar_unit (G : Sm ⥤ SN) :
    G ⟶ (G ⋙ (K)) ⋙ res (B) where
  app A := Functor.whiskerLeft (G.obj A) (tensorUnit (B))
  naturality _ _ f := NatTrans.ext (funext fun n =>
    (tensorUnit (B)).naturality ((G.map f).app n))

variable {A : Sm ⥤ HN} {G : Sm ⥤ SN} (u : A ⟶ G ⋙ res taylor)

/-- Change of coefficients on the actual cosimplicial algebras. -/
@[expose] def scalar_expand : A ⟶ (G ⋙ (K)) ⋙ res (φ) where
  app i := u.app i ≫ (res taylor).map ((scalar_unit c G).app i)
  naturality _ _ f := by
    erw [← Category.assoc, u.naturality f, Category.assoc, ← (res taylor).map_comp,
      (scalar_unit c G).naturality f, (res taylor).map_comp]

theorem scalar_expand_apply (i : Sm) (n : ℕ) (x : (A.obj i).obj ⦋n⦌) :
    (((scalar_expand c u).app i).app ⦋n⦌).hom x =
      (1 ⊗ₜ[Sh,B] (show (G.obj i).obj ⦋n⦌ from ((u.app i).app ⦋n⦌).hom x)) := rfl

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
