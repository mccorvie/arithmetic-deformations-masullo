module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Affinoids
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Qcqs
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Imports

/-!
# Derived comparison along the analytic pro-étale projection

Paper: Complete, Theorem I.3.5.3.2, p. 103. We use the projection of
Scholze1, Corollary 3.17(i), p. 27, and work with abelian sheaves.

The stage presheaf is already a sheaf on each compact object
(`analytic_compact_isSheafFor`). The unit is invertible on all constants
(`analytic_unit`). The higher cohomology calculation on qcqs objects is
`analytic_qcqs_vanishing`. For the derived comparison it suffices to test
the higher direct images locally on affinoid charts. This gives
`analytic_comparison`, specialized to the formal generic fibre in
`rigid_comparison` and `rigid_constants`.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "Ab" => (AddCommGrpCat : Type 2)

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  {B : Set (objects S).FullSubcategory}

/-- The constant objects over a covering family of each étale object
belong to the collection on which we test cohomology. -/
@[expose] def CoversConstants (B : Set (objects S).FullSubcategory) : Prop :=
  ∀ U : C, ∃ P : Presieve U, Sieve.generate P ∈ EtaleSite S U ∧
    ∀ ⦃V : C⦄ (f : V ⟶ U), P f → (ν S).obj V ∈ B

/-- Paper: Scholze1, Lemma 3.16, p. 27. It suffices to have the geometric
refinements on a collection containing a cover of each constant object. -/
theorem acyclic_of_basis (G : Geometry S) (hB : Basis S G B) (hC : CoversConstants S B)
    (F : Sheaf (EtaleSite S) Ab) [Injective F] :
    (pushforward S).rightAcyclic ((inverseImage S).obj F) := by
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro p hp
  apply Stacks.Cohomology.HigherDirectImageOnACover.isZero_rightDerived_pushforward_of_presieve
    (J := EtaleSite S) (K := ProEtaleSite S) (ν S)
  intro U
  obtain ⟨P, hP, h⟩ := hC U
  exact ⟨P, hP, fun _ f hf => sections_vanishing S G hB F _ (h f hf) p hp⟩

/-- Paper: Scholze1, Corollary 3.17(i), p. 27, reduced to the geometry
of finite covering families on the pro-étale site. -/
theorem comparison_of_basis (G : Geometry S) (hB : Basis S G B) (hC : CoversConstants S B)
    (F : Sheaf (EtaleSite S) Ab) :
    Nonempty ((DerivedCategory.singleFunctor _ 0).obj F ≅
      (Rν S).obj ((DerivedCategory.singleFunctor _ 0).obj ((inverseImage S).obj F))) :=
  comparison_of_injective_descent S
    (fun I _ => stageUnit_isIso S I fun T => constant_isIso S I G T.unop)
    (fun I _ => acyclic_of_basis S G hB hC I) F

end

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)

/-- Ordinary charts cover every étale object, and their constant towers
are members of the chosen collection. -/
theorem charts_cover (G : Geometry S) {A : Set C} (M : Charts S A) :
    CoversConstants S (charts S A) := by
  intro U
  let R : Presieve U := fun {V} _ => V ∈ A
  refine ⟨R, Precoverage.generate_mem_toGrothendieck ?_,
    fun V _ h => chart_constant S V (show V ∈ A from h)⟩
  exact (mem_families S.etale (ProEtale.points S)).mpr
    ⟨fun _ f _ => G.etale f, fun x => by
      obtain ⟨V, f, hv, _, hx⟩ := M.cover U x
      exact ⟨V, f, hv, hx⟩⟩

end

open TauCeti AnalyticSite

section

variable (X : AdicSpace.{0})

/-- Paper: Scholze1, Lemma 3.16, p. 27. Over a topologically quasi-compact
pro-étale object the stage presheaf satisfies descent for every cover. -/
theorem analytic_compact_isSheafFor (hX : X.IsLocallyNoetherianAnalytic)
    (F : Sheaf (EtaleSite (analyticData X hX)) Ab)
    {U : (objects (analyticData X hX)).FullSubcategory}
    [CompactSpace ((Pro.space (analyticData X hX).space).obj U.obj)]
    (R : Presieve U) (hR : Sieve.generate R ∈ ProEtaleSite (analyticData X hX) U) :
    Presieve.IsSheafFor (stagePresheaf (analyticData X hX) F ⋙ forget Ab) R := by
  let := AnalyticEtale.finiteLimits hX
  exact analytic_isSheafFor X hX F
    (qc_of_compact _ (analyticGeometry X hX) (analytic_charts X hX)) R hR

/-- Paper: Scholze1, Lemma 3.16, p. 27. Positive-degree cohomology of the
pullback of an injective vanishes on every qcqs analytic pro-étale object. -/
theorem analytic_qcqs_vanishing (hX : X.IsLocallyNoetherianAnalytic)
    (F : Sheaf (EtaleSite (analyticData X hX)) Ab) [Injective F]
    (U : (objects (analyticData X hX)).FullSubcategory)
    [CompactSpace ((Pro.space (analyticData X hX).space).obj U.obj)]
    [QuasiSeparatedSpace ((Pro.space (analyticData X hX).space).obj U.obj)]
    (q : ℕ) (hq : 0 < q) :
    letI := AnalyticEtale.finiteLimits hX
    IsZero ((((sheafSections (ProEtaleSite (analyticData X hX)) Ab).obj (op U)).rightDerived q).obj
      ((inverseImage (analyticData X hX)).obj F)) := by
  let := AnalyticEtale.finiteLimits hX
  exact qcqs_vanishing _ (analyticGeometry X hX) (analytic_charts X hX) F U q hq

/-- Paper: Scholze1, Lemma 3.16, p. 27. On a tower of strongly noetherian
affinoids all higher cohomology of the pullback of an injective vanishes. -/
theorem affinoid_vanishing (hX : X.IsLocallyNoetherianAnalytic)
    (F : Sheaf (EtaleSite (analyticData X hX)) Ab) [Injective F]
    (U : (objects (analyticData X hX)).FullSubcategory) (q : ℕ) (hq : 0 < q) :
    letI := AnalyticEtale.finiteLimits hX
    U ∈ charts (analyticData X hX) (affinoids X) →
    IsZero ((((sheafSections (ProEtaleSite (analyticData X hX)) Ab).obj (op U)).rightDerived q).obj
      ((inverseImage (analyticData X hX)).obj F)) := by
  let := AnalyticEtale.finiteLimits hX
  have G := analyticGeometry X hX
  exact fun h => sections_vanishing _ G (chart_basis _ G (analytic_charts X hX)) F U h q hq

/-- Paper: Scholze1, Corollary 3.17(i), p. 27. Pulling back an injective
étale sheaf gives an acyclic object for the direct image. -/
theorem analytic_acyclic (hX : X.IsLocallyNoetherianAnalytic)
    (F : Sheaf (EtaleSite (analyticData X hX)) Ab) [Injective F] :
    letI := AnalyticEtale.finiteLimits hX
    (pushforward (analyticData X hX)).rightAcyclic ((inverseImage (analyticData X hX)).obj F) := by
  let := AnalyticEtale.finiteLimits hX
  have G := analyticGeometry X hX
  have M := analytic_charts X hX
  exact acyclic_of_basis _ G (chart_basis _ G M) (charts_cover _ G M) F

/-- Paper: Scholze1, Corollary 3.17(i), p. 27. The comparison for every
abelian étale sheaf, in the unbounded derived category. -/
theorem analytic_comparison (hX : X.IsLocallyNoetherianAnalytic)
    (F : Sheaf (EtaleSite (analyticData X hX)) Ab) :
    letI := AnalyticEtale.finiteLimits hX
    Nonempty ((DerivedCategory.singleFunctor _ 0).obj F ≅
      (Rν (analyticData X hX)).obj ((DerivedCategory.singleFunctor _ 0).obj
        ((inverseImage (analyticData X hX)).obj F))) := by
  let := AnalyticEtale.finiteLimits hX
  exact comparison_of_injective_descent (analyticData X hX) (fun I _ => analytic_unit X hX I)
    (fun I _ => analytic_acyclic X hX I) F

end

section

open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
open Analytification

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])} (D : ModelCover p)

local notation "S" => analyticData D.rigid (rigid_analytic D)

/-- Paper: Complete, Theorem I.3.5.3.2, p. 103, via Scholze1,
Corollary 3.17(i), p. 27. The derived direct image of the pullback of
the finite constant sheaf on the formal generic fibre. -/
theorem rigid_comparison (l k : ℕ) :
    letI := AnalyticEtale.finiteLimits (rigid_analytic D)
    let F := (constantSheaf (EtaleSite (S)) Ab).obj (AddCommGrpCat.of (ULift.{1} (ZMod (l ^ k))))
    Nonempty ((Rν (S)).obj ((DerivedCategory.singleFunctor _ 0).obj ((inverseImage (S)).obj F)) ≅
      (DerivedCategory.singleFunctor _ 0).obj F) := by
  let := AnalyticEtale.finiteLimits (rigid_analytic D)
  intro F
  exact ⟨(analytic_comparison D.rigid (rigid_analytic D) F).some.symm⟩

/-- Paper: Complete, Theorem I.3.5.3.2, p. 103. The same comparison
expressed directly in terms of the constant sheaves on the two sites. -/
theorem rigid_constants (l k : ℕ) :
    letI := AnalyticEtale.finiteLimits (rigid_analytic D)
    let B := AddCommGrpCat.of (ULift.{1} (ZMod (l ^ k)))
    Nonempty ((Rν (S)).obj ((DerivedCategory.singleFunctor _ 0).obj
        ((constantSheaf (ProEtaleSite (S)) Ab).obj B)) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((constantSheaf (EtaleSite (S)) Ab).obj B)) := by
  let := AnalyticEtale.finiteLimits (rigid_analytic D)
  intro B
  obtain ⟨e⟩ := rigid_comparison D l k
  exact ⟨(Rν (S)).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso
    ((inverseImageConstants (S)).app B).symm) ≪≫ e⟩

end

end Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
