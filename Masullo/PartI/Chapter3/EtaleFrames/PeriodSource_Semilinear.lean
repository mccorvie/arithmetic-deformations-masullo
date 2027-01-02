module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Bridge

/-!
# Both structure maps to the same ordinary period model

Paper: Complete I.3.5.3.1, p. 102. The structural maps are the unit
of extension of commutative algebras and its composite with the strict
Taylor expansion. In particular the Habiro coefficients act through
the printed composite on every simplex.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "B" => periodBase p.val c.C c.ε c.roots

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "Sm" => smoothZ.FullSubcategory
local notation "K" => tensorNerve B

local notation "N(" X ")" => Affine.normalize X
local notation "ι₀" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj B)

local notation "SB" => Affine.commonFunctor
local notation "HB" => Hab.commonFunctor habiroData
local notation "res(" f ")" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras f)
open scoped ChangeOfRings

/-- The ordinary tensed diagram before normalization. -/
@[expose] def periodNerves : Sm ⥤ SimplexCategory ⥤ CommAlgCat.{0} W := SB ⋙ K

@[expose] def absoluteUnit : SB ⟶ periodNerves c ⋙ res(B) where
  app A := Functor.whiskerLeft ((SB).obj A) (tensorUnit B)
  naturality _ _ f := NatTrans.ext (funext fun n =>
    (tensorUnit B).naturality (((SB).map f).app n))

@[expose] def habiroUnit : HB ⟶ periodNerves c ⋙ res((B).comp taylor) where
  app A := expand.app A ≫ (res(taylor)).map ((absoluteUnit c).app A)
  naturality _ _ f := by
    erw [← Category.assoc, expand.naturality f, Category.assoc, ← (res(taylor)).map_comp,
      (absoluteUnit c).naturality f, (res(taylor)).map_comp]

theorem absoluteUnit_apply (A : Sm) (n : SimplexCategory) (x : ((SB).obj A).obj n) :
    (((absoluteUnit c).app A).app n).hom x = (1 ⊗ₜ[Sh,B] x) := rfl

theorem habiroUnit_apply (A : Sm) (n : SimplexCategory) (x : ((HB).obj A).obj n) :
    (((habiroUnit c).app A).app n).hom x =
      (1 ⊗ₜ[Sh,B] (show ((SB).obj A).obj n from ((expand.app A).app n).hom x)) := rfl

/-- The normalized chains used in the flat comparison have precisely
these values on the generators. -/
theorem absolute_generator (A : Sm) (n : ℕ) (x : Affine.normalizedTerm ((SB).obj A) n) :
    ((((tensorInclusion B).app ((SB).obj A)).f n).hom
      (((ι₀).app ((N((SB).obj A)).X n)).hom x)) =
      (((absoluteUnit c).app A).app ⦋n⦌).hom x.val :=
  tensorInclusion_one B n x

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
