module

public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.GlobalPeriodComparison

/-!
# Formal pullbacks on integral models and comparison by descent

Paper: Complete I.3.5.3.1, p. 102. Cancellation only requires the
comparison to be epic on the source. The two descent presentations
are kept distinct, so that the comparison required on the covering
sieve is a morphism of coherent diagrams.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AlgebraicGeometry Analytification AnalyticSite Stacks.DerivedFunctor
open GlobalComparison PullbackClosure FixedAssembly Masullo.ADI.Scholze
open Masullo.Complete.BettiLattices Masullo.ADII
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
section Affine

local notation "Qb" => QBase.period c
local notation "Q" => qSections Qb
local notation "D" E:max => smoothModel c E
local notation "S" E:max => formalSections c (D E)

variable {E B R : smoothZ.FullSubcategory}

/-- The formal arrow on a smooth integral algebra morphism, before
using any comparison. -/
@[expose] def integralPullback (f : E ⟶ B) : S E ⟶ S B :=
  formalSections_pullback c (D B) (D E) (smoothModelMap c f) (smoothModelMap_over c f)

/-- Cancellation for the identity square. -/
theorem integralPullback_id (a : (Q).obj E ⟶ S E) [Epi a]
    (h : (Q).map (𝟙 E) ≫ a = a ≫ integralPullback c (𝟙 E)) :
    integralPullback c (𝟙 E) = 𝟙 _ := by
  apply (cancel_epi a).mp
  erw [ ← h, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Cancellation for the three squares of a composable pair. -/
theorem integralPullback_comp (f : E ⟶ B) (g : B ⟶ R)
    (a : (Q).obj E ⟶ S E) (b : (Q).obj B ⟶ S B) (d : (Q).obj R ⟶ S R) [Epi a]
    (hf : (Q).map f ≫ b = a ≫ integralPullback c f)
    (hg : (Q).map g ≫ d = b ≫ integralPullback c g)
    (hfg : (Q).map (f ≫ g) ≫ d = a ≫ integralPullback c (f ≫ g)) :
    integralPullback c (f ≫ g) = integralPullback c f ≫ integralPullback c g := by
  apply (cancel_epi a).mp
  erw [ ← hfg, ← Category.assoc a, ← hf, Functor.map_comp,
    Category.assoc, hg, Category.assoc]

/-- Any square landing in an empty model already commutes. -/
theorem integralPullback_zero (f : E ⟶ B)
    [Subsingleton ((qTarget (.period c)).obj B)] (a : (Q).obj E ⟶ S E) :
    (Q).map f ≫ (zeroComparison c B (D B)).hom = a ≫ integralPullback c f :=
  (zeroFormalSections c B (D B)).eq_of_tgt _ _

/-- The same applies when the source of the square is empty. -/
theorem integralPullback_from_zero (f : E ⟶ B)
    [Subsingleton ((qTarget (.period c)).obj E)] (b : (Q).obj B ⟶ S B) :
    (Q).map f ≫ b = (zeroComparison c E (D E)).hom ≫ integralPullback c f :=
  (zeroModel_qSections (.period c) E).eq_of_src _ _

end Affine
section Schemes

open Masullo.Complete.Crystals Masullo.Complete.Globalisation
  Masullo.Complete.CrystallineSite

/-- Structural map of the integral model obtained by base change from ℤ. -/
@[expose] def integralProjection (Y : Descent.smoothSchemes.FullSubcategory) :=
  pullback.snd (specZIsTerminal.from Y.obj) (specZIsTerminal.from (Spec (CommRingCat.of 𝒪[c.C])))

local notation "A" => Masullo.ADI.Scholze.LargeRing (Ainf c)

variable (Y : Descent.smoothSchemes.FullSubcategory) (U : FiniteAffines Y.obj)
  (D : ModelCover (integralProjection c Y)) [AlgebraicGeometry.IsSeparated (integralProjection c Y)]

local notation "I" D:max => (Presieve.category (Sieve.arrows (modelSieve c D)))ᵒᵖ

/-- Glue a comparison on the covering sieve once the coherent source
has been identified with the finite affine period presentation. -/
@[expose] def glue {K : DerivedCategory (I D ⥤ ModuleCat.{1} A)}
    (e : periodCover c Y U ≅ (modelLimit c D).obj K)
    (a : K ⟶ formalDiagram c D) : periodGlobal c Y ⟶ formalSections c D :=
  (periodDescent c Y U).hom ≫ e.hom ≫ glueFormalSections c D a

/-- On the two descent models this recovers the given map of diagrams. -/
theorem glue_fac {K : DerivedCategory (I D ⥤ ModuleCat.{1} A)}
    (e : periodCover c Y U ≅ (modelLimit c D).obj K)
    (a : K ⟶ formalDiagram c D) :
    glue c Y U D e a ≫ (formalSectionsDescent c D).hom =
      (periodDescent c Y U).hom ≫ e.hom ≫ (modelLimit c D).map a := by
  erw [glue, glueFormalSections, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The comparison of global sections is invertible if the coherent
comparison on the covering sieve is invertible on each open. -/
theorem glue_isIso {K : DerivedCategory (I D ⥤ ModuleCat.{1} A)}
    (e : periodCover c Y U ≅ (modelLimit c D).obj K)
    (a : K ⟶ formalDiagram c D)
    (h : ∀ i : I D, IsIso (((CategoryTheory.evaluation (I D) (ModuleCat.{1} A)).obj i).mapDerivedCategory.map a)) :
    IsIso (glue c Y U D e a) := by
  exact IsIso.comp_isIso' (periodDescent c Y U).isIso_hom
    (IsIso.comp_isIso' e.isIso_hom (glueFormalSections_isIso c D a h))

end Schemes
end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
