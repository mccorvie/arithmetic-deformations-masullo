module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Charts
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Affinoids
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite
public import StacksFrontier.CategoryTheory.Sites.Cohomology.FilteredColimits.SectionsOnALocallySmallSite

/-!
# Filtered colimits and cohomology on the pro-étale site

Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; Sch1 Lemma 3.16, p. 27, and §3. On the pro-étale site there
are cofinal finite coverings of the objects presented by affinoid charts, such that the members and the
nonempty finite fibre products are again presented by affinoid charts.

* `goodFamily_intersections`: a `GoodFamily` satisfies `HasIntersectionsIn`.
* `basis_preservesColimit`: on the objects of a `Basis` the derived functors of the sections commute with
  filtered colimits of abelian sheaves. This is Stacks 0739.
* `charts_preservesColimit`: the same for the objects presented by affinoid charts on the pro-étale site of an
  analytic adic space.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticHigherVanishing
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
open Stacks.Cohomology (HasIntersectionsIn)

section Product
variable {C : Type*} [Category* C]

/-- A product of objects over `U` is a fibre product over `U`. -/
private theorem exists_widePullback {U : C} {ι : Type*} {X : ι → C} (f : ∀ i, X i ⟶ U)
    [HasProduct fun i ↦ Over.mk (f i)] : ∃ t : WidePullbackCone f, Nonempty (IsLimit t) ∧
      t.pt = (∏ᶜ fun i ↦ Over.mk (f i)).left := by
  let P := ∏ᶜ fun i ↦ Over.mk (f i)
  let q (i : ι) : P ⟶ Over.mk (f i) := Pi.π (fun i ↦ Over.mk (f i)) i
  let l (s : WidePullbackCone f) : Over.mk s.base ⟶ P :=
    Pi.lift fun i ↦ Over.homMk (s.π i) (s.condition i)
  have hl (s : WidePullbackCone f) (i : ι) : (l s).left ≫ (q i).left = s.π i := by
    have h : l s ≫ q i = Over.homMk (s.π i) (s.condition i) := limit.lift_π _ (Discrete.mk i)
    exact congrArg (fun k ↦ k.left) h
  refine ⟨WidePullbackCone.mk P.hom (fun i ↦ (q i).left) fun i ↦ Over.w (q i), ⟨?_⟩, rfl⟩
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ (l s).left) (fun s ↦ Over.w (l s)) hl ?_
  intro s m hb hm
  let m' : Over.mk s.base ⟶ P := Over.homMk m hb
  have h : m' = l s := Pi.hom_ext _ _ fun i ↦ Over.OverMorphism.ext ((hm i).trans (hl s i).symm)
  exact congrArg (fun k ↦ k.left) h

end Product

section Site
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)

/-- Paper: Sch1 Lemma 3.16, p. 27. A good family is finite, and its nonempty finite fibre products belong
to the collection. -/
theorem goodFamily_intersections (G : Geometry S) {B : Set (objects S).FullSubcategory}
    {U : (objects S).FullSubcategory} {E : PreZeroHypercover.{1} U} (h : GoodFamily S G B E) :
    HasIntersectionsIn B E := by
  refine ⟨h.finite, h.target, h.members, fun n a ↦ ?_⟩
  have := hasProducts S E G h.eligible
  obtain ⟨t, ht, e⟩ := exists_widePullback fun i ↦ E.f (a i)
  exact ⟨t, ht, e ▸ h.products n a⟩

/-- Paper: Sch1 Lemma 3.16, p. 27; Stacks 0739. **Cohomology over the objects of a basis commutes with
filtered colimits of abelian sheaves.** -/
theorem basis_preservesColimit (G : Geometry S) {B : Set (objects S).FullSubcategory} (hB : Basis S G B)
    (U : (objects S).FullSubcategory) (hU : U ∈ B) (n : ℕ)
    {I : Type 1} [SmallCategory I] [IsFiltered I] (F : I ⥤ Sheaf (ProEtaleSite S) AddCommGrpCat.{1}) :
    PreservesColimit F (objectCohomology (ProEtaleSite S) U n) := by
  let Cov (V : (objects S).FullSubcategory) : Set (PreZeroHypercover.{1} V) :=
    {E | E.sieve₀ ∈ ProEtaleSite S V ∧ GoodFamily S G B E}
  have h := Stacks.Cohomology.isIso_colimit_post_rightDerived_sheafSections_largeCoefficients.{0, 1, 0, 1}
    (ProEtaleSite S) B Cov (fun _ _ h ↦ h.1) (fun _ _ h ↦ goodFamily_intersections S G h.2)
    (fun V hV R hR ↦ by
      obtain ⟨E, he, hg, hle⟩ := hB.refine V hV R hR
      exact ⟨E, ⟨he, hg⟩, hle⟩) n U hU F
  have hp : PreservesColimit F
      (((sheafSections (ProEtaleSite S) AddCommGrpCat.{1}).obj (op U)).rightDerived n) :=
    preservesColimit_of_isIso_post _ _
  exact hp

end Site

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; Sch1 Lemma 3.16, p. 27. On the pro-étale site of an
analytic adic space the cohomology over an object presented by affinoid charts commutes with filtered
colimits of abelian sheaves. -/
theorem charts_preservesColimit {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (U : AnalyticProEtale X hX) (hU : U ∈ charts (analyticData X hX) (affinoids X)) (n : ℕ)
    {I : Type 1} [SmallCategory I] [IsFiltered I]
    (F : I ⥤ Sheaf (analyticTopology X hX) AddCommGrpCat.{1}) :
    PreservesColimit F (objectCohomology (analyticTopology X hX) U n) := by
  let := AnalyticEtale.finiteLimits hX
  have G := analyticGeometry X hX
  exact basis_preservesColimit (analyticData X hX) G (chart_basis _ G (analytic_charts X hX)) U hU n F

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticHigherVanishing
