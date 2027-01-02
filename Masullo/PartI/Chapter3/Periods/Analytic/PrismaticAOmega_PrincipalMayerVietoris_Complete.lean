module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Complete
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Descent
import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Limits
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactPlusHomologyComposition

/-!
# Derived completeness of pro-étale cohomology on every object

Paper: BMS Definition 5.4(vi), p. 46. The period complex is a derived limit of sheaves killed
by powers of `p`. Sections over a fixed object have an exact left adjoint, so they commute with
the derived limit. Hence the cohomology over every object is derived `p`-complete.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow ConstantsAssembly
open Stacks.DerivedFunctor ModMuBypass ProperPullback Analytification AnalyticSite AnalyticEtale
open Masullo.ADI.Scholze TauCeti
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
open DerivedCategory.Plus (ι)
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 10000] directSheafify
attribute [local instance] enoughSheaves enoughTowers enoughModuleTowers sheafGrothendieck

section Compose

open Stacks.Cohomology.SiteCohomologyPresheaf

variable {M N P : Type 2} [Category.{1} M] [Category.{1} N] [Category.{1} P]
    [Abelian M] [Abelian N] [Abelian P] [IsGrothendieckAbelian.{1} M]

private def postExact (F : M ⥤ N) (V : N ⥤ P)
    [F.Additive] [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V] :
    totalRightDerived (F ⋙ V) ≅ totalRightDerived F ⋙ V.mapDerivedCategory := by
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
  refine Functor.rightDerivedNatIso _ _
    ((homotopyMap (F ⋙ V)).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso M (.up ℤ)))
    (totalRightDerivedCompUnit (homotopyMap F) V.mapDerivedCategory)
    (HomotopyCategory.quasiIso M (.up ℤ)) ?_
  exact Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V))
    (.up ℤ)).symm DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ V.mapDerivedCategoryFactorsh.symm ≪≫
    (Functor.associator _ _ _).symm

end Compose

section Site

variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B) (A : Type 1) [CommRing A]

private theorem sumsExact (I : Type) :
    PreservesFiniteLimits (Functor.const (Discrete I) ⋙
      (colim : (Discrete I ⥤ ModuleCat.{1} A) ⥤ _)) := by
  have : HasExactColimitsOfShape (Discrete I) (ModuleCat.{1} A) :=
    HasExactColimitsOfShape.of_domain_equivalence _ (Discrete.equivalence Equiv.ulift.{1})
  have : PreservesFiniteLimits (Functor.const (Discrete I) :
      ModuleCat.{1} A ⥤ (Discrete I ⥤ ModuleCat.{1} A)) := by
    apply preservesFiniteLimits_of_evaluation
    intro i
    exact inferInstanceAs (PreservesFiniteLimits (𝟭 (ModuleCat.{1} A)))
  exact comp_preservesFiniteLimits _ _

private theorem leftExact (b : B) :
    PreservesFiniteLimits (evaluationLeftAdjoint (ModuleCat.{1} A) (op b)) := by
  apply preservesFiniteLimits_of_evaluation
  intro c
  have := sumsExact A (op b ⟶ c)
  let e : evaluationLeftAdjoint (ModuleCat.{1} A) (op b) ⋙
      (evaluation Bᵒᵖ (ModuleCat.{1} A)).obj c ≅
      Functor.const (Discrete (op b ⟶ c)) ⋙ colim :=
    NatIso.ofComponents (fun X => HasColimit.isoOfNatIso (Discrete.natIso fun _ => Iso.refl _))
      (fun f => by
        apply Sigma.hom_ext
        intro i
        dsimp [evaluationLeftAdjoint]
        simp)
  exact preservesFiniteLimits_of_natIso e.symm

/-- Paper: BMS Definition 5.4(vi), p. 46. The derived sections over an object of the derived limit
of a tower of sheaves killed by powers of `n` have derived `n`-complete cohomology. -/
theorem sectionsLimit_complete (b : B) (W : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) (n : ℕ)
    (h : ∀ k : ℕ, ∃ m : ℕ, n ^ m • 𝟙 (W.obj (op k)) = 0)
    (N : DerivedCategory (Sheaf J (ModuleCat.{1} A)))
    (e : N ≅ (RlimSheaves J A).obj ((inDegreeZero _).obj W)) :
    completeCohomology (n : A) (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj
      (op b)).mapDerivedCategory.obj
        ((totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A))).obj N)) := by
  let G := sheafToPresheaf J (ModuleCat.{1} A) ⋙ (evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b)
  let L := evaluationLeftAdjoint (ModuleCat.{1} A) (op b)
  have := leftExact A b
  let F := L ⋙ presheafToSheaf J (ModuleCat.{1} A)
  let ad : F ⊣ G := (evaluationAdjunctionRight (ModuleCat.{1} A) (op b)).comp
    (sheafificationAdjunction J (ModuleCat.{1} A))
  have : F.IsLeftAdjoint := ad.isLeftAdjoint
  have : F.Additive := ad.left_adjoint_additive
  have : PreservesFiniteLimits F := comp_preservesFiniteLimits _ _
  let : (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  have hc := complete_sections_limit G W n h
  let K := DerivedCategory.Plus.Q.obj ((inDegreeZero _).obj W)
  let u := (commuteLimit F G ad).app K
  let v := (rightDerivedFunctorPlusCompιIso G).app (lim.rightDerivedFunctorPlus.obj K)
  let w := (postExact (sheafToPresheaf J (ModuleCat.{1} A))
    ((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b))).app N
  let z := ι.mapIso u ≪≫ v ≪≫ (totalRightDerived G).mapIso e.symm ≪≫ w
  intro i
  exact (hc i).of_linearEquiv ((DerivedCategory.homologyFunctor _ i).mapIso z).toLinearEquiv

end Site

section Period

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension
  Cyclo.nonunit Cyclo.adic

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "S" => ProEtale.analyticData D.rigid (rigid_analytic D)
local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "A" => LargeRing (Ainf c)
local notation "F" => analyticTilted (rigid_analytic D) l.val
local notation "a" => tiltedConstants c (Specialization.scalars D) (rigid_analytic D)

/-- Paper: BMS Definition 5.4(vi), p. 46. The cohomology of the period complex over every object
of the pro-étale site is derived `p`-complete. -/
theorem periodSections_complete (b : AnalyticProEtale D.rigid (rigid_analytic D)) :
    completeCohomology (l.val : A) (((evaluation _ (ModuleCat.{1} A)).obj
      (op b)).mapDerivedCategory.obj
        ((totalRightDerived (sheafToPresheaf T (ModuleCat.{1} A))).obj
          (formalPeriodComplex c D))) := by
  let := finiteLimits (rigid_analytic D)
  let : (lim : (ℕᵒᵖ ⥤ Sheaf T (ModuleCat.{1} A)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  let H : DerivedCategory.Plus (ℕᵒᵖ ⥤ Sheaf T (ModuleCat.{1} A)) ⥤
      DerivedCategory (Sheaf T (ModuleCat.{1} A)) := lim.rightDerivedFunctorPlus ⋙ ι
  exact sectionsLimit_complete T A b (ConstantsArrow.periodTower S l.val F a (modelWittBase c D))
    l.val (fun k => ⟨k, periodTrunc_killed l.val F a (modelWittBase c D) k⟩) _
    (eqToIso (period_eq c D) ≪≫ H.mapIso (modelReduction c D))

end Period

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
