module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_First

/-!
# The strict semilinear map and its derived transpose

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, p. 102.
The criterion for a transpose only mentions restriction, normalization
and the given map of diagrams of commutative algebras. It can be used
before constructing any period algebra.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

open Masullo.Complete.EInfinity AbsoluteTaylor
open CAlgEndpoint SectionLimit AlgebraTotalization Masullo.ADIV.PrimeComparison
attribute [local instance] nerveNonunit nerveComplete
open Masullo.Foundations.ChartSite Masullo.ADII.Higher
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.ADII.Hab.PrimePower.SiteProduct

local notation "Sm" => smoothRings.FullSubcategory
local notation "HB" => Hab.commonFunctor habiroData
local notation "SB" => Affine.commonFunctor
local notation "res" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _)
  (restrictAlgebras taylor)
local notation "Qℋ" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
  (ModuleCat Habiro : Type 1) ⋙ DerivedCategory.Q)
local notation "T" => TaylorBaseChange.restrictionIso
local notation "H" => habiroAlgebraCohomologyIso isIso_habiroCohomologyUnit

local notation "HN" => (SimplexCategory ⥤ (CommAlgCat Habiro : Type 1))
local notation "SN" => (SimplexCategory ⥤ (CommAlgCat Sh : Type 1))
local notation "Alt" => (affineCochains Habiro ⋙ Qℋ)
local notation "Qh" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
  (ModuleCat Sh : Type 1) ⋙ DerivedCategory.Q)
local notation "NT" => (Affine.normalization ⋙ Qh)
local notation "RT" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)

section

variable {A : Sm ⥤ HN} {F : Sm ⥤ SN}
variable {D : Sm ⥤ DerivedCategory (ModuleCat.{0} Habiro)}

/-- A derived transpose is read by restriction to the coefficient
algebras, on the alternating presentations of the two ends. -/
@[expose] def Linearizes (d : A ⋙ Alt ≅ D) (u : A ⟶ F ⋙ res)
    (v : D ⋙ (totalDerivedExtensionScalars.{0,0,0} taylor).functor ⟶ F ⋙ NT) : Prop :=
  ∀ i, d.hom.app i ≫
    ((totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv _ _) (v.app i) ≫
    (RT).map ((Qh).map (Descent.normalizationInclusion.app (F.obj i))) ≫
    (restrictedDerivedIso (F.obj i)).hom = (Alt).map (u.app i)

end

/-- The arity-one comparison of the actual Habiro chain algebra. -/
@[expose] def habiroMark : HB ⋙ Alt ≅ habiroCohomology :=
  @asIso _ _ _ _ habiroCohomologyUnit isIso_habiroCohomologyUnit

theorem habiroMark_algebra :
    habiroAlgebraToTotal.hom ≫ habiroMark.hom = (H).hom :=
  (habiroAlgebraCohomologyIso_hom _).symm

theorem alternating_formula (i : Sm) :
    (RT).map ((Qh).map (Descent.normalizationInclusion.app ((SB).obj i))) ≫
      (restrictedDerivedIso ((SB).obj i)).hom = alternating i := by
  apply (cancel_epi ((T).inv.app i)).mp
  erw [← Category.assoc, normalization_mark, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, alternating, Iso.inv_hom_id_app_assoc]
  rfl

theorem linearizes_expand : Linearizes habiroMark expand transpose := by
  intro i
  rw [alternating_formula]
  exact adjoint_expand i

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
