module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_LowerPoint

/-!
# Pullback of the terminal component

Paper: Complete I.3.5.3.2, pp. 103–104. The terminal formal open gives a terminal analytic
object. Compute the formal pullback of the comparison by naturality of the period morphism.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices Masullo.Complete.EInfinity
open IntegralQPeriod IntegralQPeriod.Principal Tuple Ambient
open AnalyticSite ProEtale Analytification PointwiseEta
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic pushModuleGrothendieck
attribute [local instance 10000] directSheafify

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {X Y : SmSch} {I J : Type} [SmallCategory I] [SmallCategory J]
  {s : I ⥤ Factor} {t : J ⥤ Factor}
  (A : Charts Y (s ⋙ Factor.rings)) (D : QIntegralModel c Y)
  (B : Charts X (t ⋙ Factor.rings)) (E : QIntegralModel c X)

local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "μ" => periodMu c
local notation "x" => Charts.opens A D
local notation "N" => ν_formal (QIntegralModel.atlas D)

open CoverRows DerivedCech FixedCech AtlasOpens
local notation "t" => (x ⋙ Functor.op N)
attribute [local instance] uliftCategory

variable (i : I)
local notation "L" => Factor.rings.obj (Functor.obj s i)
local notation "Fr" => Factor.frames (Functor.obj s i)
local notation "W" => PrincipalCech.wittModule c L

local notation "T₀" => (s ⋙ raisedFactors c)
local notation "h₀" => Marked.coverCriterion c

open Masullo.ADI.Scholze
local notation "ν" => moduleLEta μ

open BEDecalage CechLimit.Restriction GlobalComparison
local notation "N₀" => (ModuleCat (Ainf c) : Type 2)
local notation "Lower" => (ModuleCat.restrictScalars (largeUp (Ainf c)) : (ModuleCat (LargeRing (Ainf c)) : Type 2) ⥤ N₀)
local notation "low" => Functor.mapDerivedCategory Lower
local notation "τ" => largeModuleLEtaIso (Ainf c) μ

section

private theorem pastePull {C B : Type*} [Category* C] [Category* B] (G : C ⥤ B)
    (H : C ⥤ C) (T : B ⥤ B) (r : G ⋙ T ≅ H ⋙ G)
    {l m n b d : C} {q : B} (k : l ⟶ H.obj m) (a : m ⟶ n) (u : n ⟶ b)
    (f : H.obj n ⟶ d) (g : T.obj (G.obj b) ⟶ q) (j : G.obj d ⟶ q)
    (h : T.map (G.map u) ≫ g = (r.hom.app n ≫ G.map f) ≫ j) :
    G.map (k ≫ H.map a ≫ f) ≫ j = G.map (k ≫ H.map (a ≫ u)) ≫ r.inv.app b ≫ g := by
  have hv : G.map f ≫ j = G.map (H.map u) ≫ r.inv.app b ≫ g := by
    apply (cancel_epi (r.hom.app n)).mp
    have hu : T.map (G.map u) ≫ r.hom.app b = r.hom.app n ≫ G.map (H.map u) :=
      r.hom.naturality u
    erw [← Category.assoc (r.hom.app n) (G.map (H.map u)), ← hu,
      Category.assoc (T.map _), Iso.hom_inv_id_app_assoc, h, Category.assoc]
  simp only [Functor.map_comp, Category.assoc, hv]

end

local notation "W₀" => largeModuleLEta (Ainf c) (ULift.down μ)
local notation "J₁" => Chart.model (Charts.chart A i) D
local notation "hj" => Chart.model_over (Charts.chart A i) D
local notation "pull" => formalSections_pullback c (smoothModel c L) (QIntegralModel.atlas D) J₁ hj
local notation "leg" => Chart.periodChange (Charts.chart A i) D
local notation "P₁" => proEtaleToFormalSections c (smoothModel c L)

@[expose] def analytic_terminal {z : FormalOpens (formalSpace D.a)} (hs : IsTerminal z) :
    IsTerminal ((N).obj z) := by
  have hz : z = ⟨⊤⟩ := ULift.ext (le_antisymm le_top (leOfHom (hs.from ⟨⊤⟩)))
  subst z
  have ht : IsTerminal (openChart (rigid_analytic D.atlas) (specialization D.atlas) ⊤) :=
    IsTerminal.ofUniqueHom (fun V₁ =>
      ((intoOpen _ _ V₁ ⊤).2 (fun _ => trivial)).some) (fun _ _ => openUnique _ _ _ _)
  exact ht.isTerminalObj (ν_X _ (rigid_analytic D.atlas)) _

theorem pull_point (hs : IsTerminal ((x).obj i).unop) (ht : IsTerminal ((t).obj i).unop) :
    (low).map ((moduleLEtaFactors μ).inv.app ((T₀).obj i) ≫
      (ν).map (integralPoint A D i ht) ≫ topTransfer D hs) ≫ pull =
    (low).map ((moduleLEtaFactors μ).inv.app ((T₀).obj i) ≫
      (ν).map (integralPoint A D i ht ≫ leg)) ≫
      (τ).inv.app _ ≫ P₁ := by
  apply pastePull (Lower).mapDerivedCategory (ν) (W₀) (τ) _ _ leg _ P₁ pull
  erw [topTransfer_eq D hs]
  exact proEtaleToFormalSections_change c (smoothModel c L) D.atlas J₁ hj

theorem integral_point (ht : IsTerminal ((t).obj i).unop) :
    integralPoint A D i ht ≫ leg =
      Q.map ((raisedIso c h₀).hom.app (s.obj i)) ≫
        PeriodCech.cechToSections c Fr ⊥ R₀ W ≫ completeToModel c L := by
  rw [integralPoint, Category.assoc, Category.assoc]
  exact raised_point A D i ht

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
