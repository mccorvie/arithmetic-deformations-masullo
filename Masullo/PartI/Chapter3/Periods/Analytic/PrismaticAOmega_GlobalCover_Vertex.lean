module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Rows
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_FramePoint
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeReadTop
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeQPoint

/-!
# The comparison on a whole chart

Paper: Complete I.3.5.3.2, pp. 103–104. Evaluate the equality of the two descended maps at a
terminal tuple. The calculation retains both the formal restriction and the map of
q-sections.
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
open FiniteAffines GlobalComparison Masullo.ADI.Scholze
section

private theorem pasteVertex {C H L : Type*} [Category* C] [Category* H] [Category* L]
    (F : C ⥤ H) (E : H ⥤ L) (J : C ⥤ L) (r : F ⋙ E ≅ J)
    {q t : C} {b d : H} {w y z p u l h : L}
    (f : q ⟶ t) (j : b ⟶ d) (a : F.obj q ⟶ b) (m : F.obj t ⟶ d)
    (eq : F.map f ≫ m = a ≫ j)
    (e : E.obj b ≅ w) (x : J.obj q ⟶ y) (v : y ⟶ z) (s : z ⟶ w)
    (c : E.obj d ⟶ p) (n : p ⟶ u) (o : J.obj t ⟶ u) (l₁ : u ⟶ l)
    (g : z ⟶ h) (g₁ : h ⟶ l)
    (hq : E.map a ≫ e.hom = r.hom.app q ≫ x ≫ v ≫ s)
    (ht : E.map m ≫ c ≫ n = r.hom.app t ≫ o)
    (ha : s ≫ e.inv ≫ E.map j ≫ c ≫ n ≫ l₁ = g ≫ g₁) :
    J.map f ≫ o ≫ l₁ = x ≫ v ≫ g ≫ g₁ := by
  have hr : r.hom.app q ≫ J.map f = E.map (F.map f) ≫ r.hom.app t :=
    (r.hom.naturality f).symm
  apply (cancel_epi (r.hom.app q)).mp
  rw [← Category.assoc, hr, Category.assoc, ← Category.assoc (r.hom.app t), ← ht,
    Category.assoc, Category.assoc, ← E.map_comp_assoc, eq, E.map_comp, Category.assoc,
    ← ha, ← Category.assoc s, ← Category.assoc v, ← Category.assoc x]
  simp only [Category.assoc]
  rw [← reassoc_of% hq, Iso.hom_inv_id_assoc]

end

variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {Y : SmSch} {U : FiniteAffines Y.obj} (A : CoverDiagram (rings Y U)) (D : QIntegralModel c Y)
local notation "s" => CoverDiagram.atlas A
local notation "k" => outer s
local notation "W" => Ainf c
local notation "M" => (ModuleCat W : Type 2)
local notation "ψ" => RingEquiv.symm (ULift.ringEquiv (R := Ainf c))
local notation "ρ" => Functor.obj (Functor.whiskeringLeft _ _ M) k
local notation "T" => tupleCharts A
local notation "x" => formalCoverFun c Y U D
local notation "y" => Charts.opens T D
local notation "X" => AΩ_formal c (QIntegralModel.atlas D)
local notation "Z" => formalZariski (QIntegralModel.a D)
local notation "Qb" => QBase.period c
local notation "g" => diagramMap c Y U D
variable (i : (Functor.Elements (labels (CoverDiagram.atlas A)))ᵒᵖ)
local notation "v" => Functor.obj k i
local notation "n" => Functor.obj (incidence s) i
local notation "B" => Functor.obj Factor.rings n
local notation "Fr" => Factor.frames n
local notation "a" => NatTrans.app (tupleBase s) i
local notation "m" => Chart.model (Charts.chart T i) D
local notation "hm" => Chart.model_over (Charts.chart T i) D
local notation "pull" => formalSections_pullback c (smoothModel c B) (QIntegralModel.atlas D) m hm
local notation "ev" z:max => Functor.obj (CategoryTheory.evaluation _ M) z
local notation "der" F:max => Functor.mapDerivedCategory F
local notation "top" hs:max => topCover ψ Z x v hs X

theorem vertex_point (hy : k ⋙ x = y)
    (hs : IsTerminal ((x).obj v).unop) (ht : IsTerminal ((y).obj i).unop)
    [hX : Nontrivial ((qTarget (.period c)).obj (Factor.rings.obj ((incidence A.atlas).obj i)))] :
    (der (ev v)).map g ≫ (top hs).hom ≫ pull =
    (qDiagramAt Qb Y U v).hom ≫ (qSections Qb).map a ≫ IntegralLift.chartMap c Fr := by
  have heq : tupleAugment A D = eqToHom hy := by
    apply NatTrans.ext
    funext j
    exact Subsingleton.elim _ _
  have hf := subopen_top ψ Z k x y (tupleAugment A D) hy heq i hs ht X
  have hu := frame_point T D i ht
  have hn := (qLowerComplexIso Qb).hom.naturality a
  erw [qDiagramAt_hom, Category.assoc (collectQEval _ _).hom,
    ← Category.assoc ((qLowerComplexIso Qb).hom.app _) ((qSections Qb).map a),
    ← hn, Category.assoc ((qLowerComplex Qb ⋙ Q).map a)]
  exact pasteVertex (der ρ) (der (ev i)) (der (ev v)) (Functor.mapDerivedCategoryCompIso ρ (ev i))
    g (factorComparison T D).hom (qToRows c s) (formalToRows A D) (diagramMap_fac c A D)
    (collectQEval (incidence s ⋙ AtlasOpens.kummerOnFactors c) i)
    (collectQEval (rings Y U ⋙ qLowerComplex Qb) v).hom
    (Q.map ((qLowerComplex Qb).map a)) ((pointKummer c).hom.app n) _ _ (top hs).hom pull
    ((qLowerComplexIso Qb).hom.app B) (IntegralLift.chartMap c Fr)
    (qToRows_point c s i) hf hu

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
