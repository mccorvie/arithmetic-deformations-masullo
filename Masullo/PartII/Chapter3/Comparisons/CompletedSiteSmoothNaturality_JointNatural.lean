module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Joint
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_ChartTests
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Flat
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction
import Masullo.PartII.Chapter2.Globalisation.Restriction
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Charts
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.QuotSMulTop

/-!
# Restriction of the joint map

Paper: Complete Theorem II.3.7.1.4, p. 205. The joint map on a diagram of smooth tests commutes with
every change of the diagram, in particular with composition of smooth tests with an arbitrary map
`g : Y ⟶ X`. On the affine étale charts of `X` it is the map `jointMap` to the marked charts.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.Foundations
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
open PrimewiseComparisonUncompleted

universe u

section Reindex

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] (F₀ : C ⥤ Presentation (A ⧸ G.I))
  (v : C' ⥤ C) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (E : AdamsPresentations N k p J)

/-- The completed envelopes on `C'` are the restriction of those on `C`. -/
@[expose] def testEnvelopesReindex : v.prod (𝟭 SimplexCategory) ⋙ testEnvelopes F₀ N k p J E ⟶
    testEnvelopes (v ⋙ F₀) N k p J E where
  app i := 𝟙 ((testEnvelopes F₀ N k p J E).obj ((v.prod (𝟭 SimplexCategory)).obj i))
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The joint map commutes with restriction along every
functor of tests. -/
theorem presentationJoint_reindex :
    Functor.whiskerLeft (v.prod (𝟭 SimplexCategory)) (presentationJoint F₀ N k p J E) ≫
        testEnvelopesReindex F₀ v N k p J E =
      testLimitsReindex F₀ v N k ≫ presentationJoint (v ⋙ F₀) N k p J E := by
  refine NatTrans.ext (funext fun i => ?_)
  apply testEnvelopes_hom_ext (v ⋙ F₀) N k p J E i
  intro m
  have h₁ := presentationJoint_eval F₀ N k p J E ((v.prod (𝟭 SimplexCategory)).obj i) m
  have h₂ := presentationJoint_eval (v ⋙ F₀) N k p J E i m
  have h₃ := limitsReindex_π (v.prod (𝟭 SimplexCategory)) (testLevelsReindex F₀ v N k) i
    (OrderDual.toDual (chartOrder p m))
  refine (congrArg (· ≫ _) (Category.comp_id _)).trans (h₁.trans (Eq.symm ?_))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
  exact congrArg (· ≫ _) ((congrArg (_ ≫ ·) ((projectionLift A).map_id _)).trans (Category.comp_id _))

end Reindex

section Charts

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (E : AdamsPresentations N k p J) (M : MarkedCharts f N k p J)

local notation "D" => Masullo.PartII.Chapter2.Chart f × SimplexCategory
local notation "Â" => AdicCompletion G.I A
local notation "q(" i ")" =>
  Prod.mk (SmoothChart.presentation (Functor.obj (SmoothChart.ofEtale f) (Prod.fst i))) (Prod.snd i)
local notation "F(" i ")" => (AllOrders.adams N
  (Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "c" => Functor.prod (SmoothChart.ofEtale f) (𝟭 SimplexCategory)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The completed envelopes of the affine étale charts of
`X`, mapped to the modules of the marked charts by the morphisms of tests `chartTests`. -/
@[expose] def envelopeCharts :
    c ⋙ testEnvelopes (SmoothChart.toPresentation f) N k p J E ⟶ markedModules f N k p J M :=
  Functor.whiskerRight (chartTests E M) (structureModules (J.structureMap f) J.normalization p ⋙
    ModuleCat.restrictScalars (toCompletedBase J.prism p) ⋙ ModuleCat.restrictScalars (algebraMap A Â))

private theorem jn_ext (i : D) {Z : ModuleCat.{u+1} A} {g h : Z ⟶ (markedModules f N k p J M).obj i}
    (he : ∀ m, g ≫ (chartReduction f N k p J M i m).d = h ≫ (chartReduction f N k p J M i m).d) :
    g = h := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  apply ULift.ext
  apply (M.ring i).symm.injective
  apply AdicCompletion.ext_evalₐ
  intro m
  exact ULift.up_injective (((chartReduction f N k p J M i m).hd (g.hom x).down).symm.trans
    ((ConcreteCategory.congr_hom (he m) x).trans ((chartReduction f N k p J M i m).hd (h.hom x).down)))

private theorem jn_reduce (i : D) (m : ℕ) :
    (envelopeCharts f N k p J E M).app i ≫ (chartReduction f N k p J M i m).d =
      envelopeReduce N k p J E q(i) m := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x⟩ := x
  obtain ⟨y, rfl⟩ := (E.ring q(i)).surjective x
  refine ((chartReduction f N k p J M i m).hd ((chartEnvelopeRing E M i).hom (E.ring q(i) y))).trans
    (Eq.trans ?_ (envelopeReduce_apply N k p J E q(i) m _).symm)
  have h₁ := (congrArg (M.ring i).symm (chartEnvelopeRing_ring E M i y)).trans
    ((M.ring i).symm_apply_apply y)
  have h₂ := (E.ring q(i)).symm_apply_apply y
  exact (congrArg (fun z => ULift.up (AdicCompletion.evalₐ H(i) m z)) h₁).trans
    (congrArg (fun z => ULift.up (AdicCompletion.evalₐ H(i) m z)) h₂).symm

private theorem jn_level (i : D) (m : ℕ) :
    (projectionLift A).map ((levelsReindex (Functor.prod c (𝟭 ℕ+ᵒᵈ)) (smoothChartsIso f N k)).app
        (i, OrderDual.toDual (chartOrder p m))) ≫ (chartReduction f N k p J M i m).q =
      levelReduce N k p q(i) m := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (chartReduction f N k p J M i m).hq x.down

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On the affine étale charts of `X` the joint map on
smooth tests is the joint map `jointMap` to the marked charts. -/
theorem presentationJoint_charts :
    Functor.whiskerLeft c (presentationJoint (SmoothChart.toPresentation f) N k p J E) ≫
        envelopeCharts f N k p J E M =
      smoothLimitsRestriction f N k ≫ jointMap f N k p J M := by
  refine NatTrans.ext (funext fun i => ?_)
  apply jn_ext f N k p J M i
  intro m
  have h₁ := presentationJoint_eval (SmoothChart.toPresentation f) N k p J E (Functor.obj c i) m
  have h₂ := jointMap_eval f N k p J M i m
  have h₃ := limitsReindex_π c (smoothChartsIso f N k) i (OrderDual.toDual (chartOrder p m))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (jn_reduce f N k p J E M i m)).trans
    (h₁.trans (Eq.symm ?_)))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (jn_level f N k p J M i m))

end Charts

end Masullo.ADIV.CompletedEtaleComparison
