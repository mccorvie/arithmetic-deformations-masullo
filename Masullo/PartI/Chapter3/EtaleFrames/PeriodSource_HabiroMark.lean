module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Marking
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Semilinear

/-!
# Recognition on the actual Habiro unit

Paper: Complete I.3.5.3.1, pp. 102–103. Take the mate of the strict
expansion before completion. Precompose the geometric arrow with this
mate. The resulting arrow presents derived completion of the extension
along the composite, with the original Habiro marking.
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

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Forget" => AlgebraRoof.forget RW

local notation "L" => Functor.mapDerivedCategory (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))
local notation "η" => derivedCompletionUnit W J

open SSet SSet.HomotopyCategory OperatorSingleton OperatorDescent.Strings AlgebraRoof.Family
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Raw" => (ULiftHom.down ⋙ taylorCochains ⋙ extension c)
local notation "T" => (ULiftHom.down ⋙ taylorOverPeriod c)
local notation "readM" => Marked.readModules c

/-- Ordinary derived change of coefficients along the composite. -/
@[expose] def habiroRaw :=
  ULiftHom.down ⋙ habiroCohomology ⋙
    (totalDerivedExtensionScalars.{0,0,0} ((B).comp taylor)).functor

local notation "H" => (ULiftHom.down ⋙ habiroOverPeriod c)
local notation "α" => Functor.whiskerLeft ULiftHom.down (Iso.hom (firstComparison c))
local notation "U₀" => habiroRaw c

@[expose] def expanded : U₀ ⟶ Raw :=
  Functor.whiskerLeft ULiftHom.down (baseChangeMap B)

@[expose] def habiroCompletionUnit : (U₀) ⋙ L ⟶ H :=
  Functor.whiskerRight (Functor.whiskerLeft (U₀) (η)) (L)

theorem expansion_square :
    habiroCompletionUnit c ≫ α = Functor.whiskerRight (expanded c) (L) ≫ unitOver c := by
  rw [first_completed]
  refine NatTrans.ext (funext fun a => ?_)
  exact ((L).map_comp _ _).symm.trans
    ((congrArg (L).map ((η).naturality ((expanded c).app a)).symm).trans ((L).map_comp _ _))

/-- Derived mate of the Habiro structure map with values in a period algebra. -/
@[expose] def habiroMate {X : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (b : Edge pt(ordinarySmooth c) pt(X)) : U₀ ⟶ read X ⋙ Forget :=
  expanded c ≫ (flatSmall c).hom ≫ CechLimit.Rows.readOver b

@[expose] def OnHabiro {X : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (x : H ≅ read X ⋙ readM) (b : Edge pt(ordinarySmooth c) pt(X)) : Prop :=
  Functor.whiskerRight (habiroMate c b) (L) = habiroCompletionUnit c ≫ x.hom

theorem OnHabiro.presents {X : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    {x : H ≅ read X ⋙ readM} {b : Edge pt(ordinarySmooth c) pt(X)}
    (h : OnHabiro c x b) (A : ULiftHom.{1} smoothZ.FullSubcategory) :
    Presents J ((habiroMate c b).app A) :=
  presents_up J (x.app A) (NatTrans.congr_app (Eq.symm h) A)

theorem period_triangle {X Y Z : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (i : Edge pt(X) pt(Y)) (j : Edge pt(Y) pt(Z)) (k : Edge pt(X) pt(Z))
    (v : homMk i ≫ homMk j = homMk k) :
    periodModules c i ≫ periodModules c j = periodModules c k := by
  have := (D₀).property
  exact (Functor.whiskerRight_comp _ _ (readM)).symm.trans
    (congrArg (Functor.whiskerRight · (readM)) (CechLimit.Rows.read_triangle i j k v))

theorem habiro_mark {X Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (x : H ≅ read X ⋙ readM) (y : T ≅ read Y ⋙ readM)
    (i : Edge pt(X) pt(Y)) (hi : i.IsEquivalence)
    (a : Edge pt(ordinarySmooth c) pt(Y)) (b : Edge pt(ordinarySmooth c) pt(X))
    (ha : OnUnit c y a) (v : homMk b ≫ homMk i = homMk a)
    (hx : x.hom ≫ periodModules c i = α ≫ y.hom) :
    OnHabiro c x b := by
  have := periodModules_iso c i hi
  have hb : Functor.whiskerRight (habiroMate c b) (L) =
      Functor.whiskerRight (expanded c) (L) ≫ (flatMark c).hom ≫ periodModules c b := by
    erw [habiroMate, Functor.whiskerRight_comp, Functor.whiskerRight_comp]
    rfl
  unfold OnHabiro
  apply (cancel_mono (periodModules c i)).mp
  erw [hb, Category.assoc, Category.assoc, Category.assoc, period_triangle c b i a v, hx,
    ← Category.assoc (habiroCompletionUnit c), expansion_square, Category.assoc]
  exact congrArg (_ ≫ ·) ha

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
