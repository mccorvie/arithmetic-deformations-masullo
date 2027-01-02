module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeAssembly
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeOpen

/-!
# From ordinary Laurent domains to the integral pro-charts

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.5.
Every stage of each of the three diagrams presents the corresponding
rational domain. This both supplies the detectors and identifies the
three extension tests with the chosen numerator of the chart function.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity
open TauCeti Huber Perfectoid SharpResidue AnalyticSite AdicSpace
open LaurentApproximation Ordinary LocalizedTower
open scoped nonZeroDivisors Classical
open LaurentDetection

namespace BinaryStages

variable {X : AdicSpace.{0}} [HasFiniteLimits (AnalyticEtale X)]
  {S : Data (AnalyticEtale X)} {U : (objects S).FullSubcategory}
  {I : Type} [SmallCategory I] [IsCofiltered I] {B : Stages U.obj I}
  {i : I} {L R : AnalyticEtale X} {d : L ⟶ B.F.obj i} {e : R ⟶ B.F.obj i}
  (Q : BinaryStages S B i d e)
  {A : TateChart.{0}} {p : Nat.Primes} [Fact p.val.Prime]

local notation "D" => AnalyticEtale.toAdic X
local notation "F" => integralPresheaf S (analyticPlus X)
local notation "Ch" => charts S (affinoids X)

/-- The pullback diagrams consist entirely of strongly noetherian affinoids. -/
theorem laurent_charts (hX : X.IsLocallyNoetherianAnalytic)
    (aff : ∀ j, B.F.obj j ∈ affinoids X)
    (b : (D).obj (B.F.obj i) ⟶ A.space) (h : A.R)
    (hl : Presents ((D).map d) (b.hom.base ⁻¹' Side.left.domain A h))
    (hr : Presents ((D).map e) (b.hom.base ⁻¹' Side.right.domain A h)) :
    Q.left ∈ Ch ∧ Q.right ∈ Ch ∧ Q.meet ∈ Ch := by
  have := AnalyticEtale.toAdic_preservesPullbacks hX
  have left (j : Over i) : Presents ((D).map (Q.a.app j))
      (((D).map (B.F.map j.hom)).hom.base ⁻¹' b.hom.base ⁻¹' Side.left.domain A h) := by
    obtain ⟨v, sq⟩ := Q.leftLevel j
    exact hl.baseChange (sq.map D)
  have right (j : Over i) : Presents ((D).map (Q.b.app j))
      (((D).map (B.F.map j.hom)).hom.base ⁻¹' b.hom.base ⁻¹' Side.right.domain A h) := by
    obtain ⟨v, sq⟩ := Q.rightLevel j
    exact hr.baseChange (sq.map D)
  refine ⟨⟨Over i, inferInstance, inferInstance, Q.J, Q.leftTransition, fun j ↦ ?_⟩,
    ⟨Over i, inferInstance, inferInstance, Q.K, Q.rightTransition, fun j ↦ ?_⟩,
    ⟨Over i, inferInstance, inferInstance, Q.T, Q.meetTransition, fun j ↦ ?_⟩⟩
  · exact affinoid_pull (aff j.left) ((D).map (B.F.map j.hom) ≫ b) .left h (left j)
  · exact affinoid_pull (aff j.left) ((D).map (B.F.map j.hom) ≫ b) .right h (right j)
  · apply affinoid_pull (aff j.left) ((D).map (B.F.map j.hom) ≫ b) .meet h
      (r := (D).map (Q.s.app j) ≫ (D).map (Q.a.app j))
    rw [Side.meet_domain]
    exact (left j).inter (right j) ((Q.meetLevel j).map D)

local notation "legRing" => CommRingCat.Hom.hom (stageMap S (analyticPlus X) (leg S B i))
local notation "pull" b:max => CommRingCat.Hom.hom (adicPlus.map (Quiver.Hom.op b))

/-- The three ordinary tests give the chart data on the actual pro-objects. -/
theorem cut_of_domains (hX : X.IsLocallyNoetherianAnalytic)
    (aff : ∀ j, B.F.obj j ∈ affinoids X)
    (b : (D).obj (B.F.obj i) ⟶ A.space) (h : A.R)
    (hl : Presents ((D).map d) (b.hom.base ⁻¹' Side.left.domain A h))
    (hr : Presents ((D).map e) (b.hom.base ⁻¹' Side.right.domain A h))
    (hp : IsPseudoUniformizer (p.val : A.R))
    {x : adicPlus.obj (op A.space)} {n : ℕ}
    (hx : (p.val : A.R) ^ n * h = (chartPlus A x).val)
    (hi : ClearedInverse p.val ((F).map Q.g.op ((legRing).comp (pull b) x)))
    (det : ∀ V ∈ Ch, Nonempty (Detector p.val ((completedColimit S (analyticPlus X) p.val).obj (op V)))) :
    Nonempty (Q.CutData (analyticPlus X) p ((legRing).comp (pull b) x) n) := by
  obtain ⟨l, r, t⟩ := Q.laurent_charts hX aff b h hl hr
  obtain ⟨el⟩ := det _ l
  obtain ⟨er⟩ := det _ r
  obtain ⟨et⟩ := det _ t
  have ha (j : Over i) : ∃ C : TateChart.{0}, IsStronglyNoetherian C.R ∧
      Nonempty ((D).obj (B.F.obj j.left) ≅ C.space) := by
    obtain ⟨C, hC, ⟨u⟩⟩ := aff j.left
    exact ⟨C, hC, ⟨u.symm⟩⟩
  refine ⟨⟨?_, ?_, ?_, hi, el, er, et⟩⟩
  · refine mixedCut_of_universal hp hx _ _ _ fun E _ _ _ hE ↦ ?_
    exact (binary hX Q hp hE b h ha hl hr).1
  · refine mixedCut_of_universal hp hx _ _ _ fun E _ _ _ hE ↦ ?_
    exact (binary hX Q hp hE b h ha hl hr).2.1
  · refine mixedCut_of_universal hp hx _ _ _ fun E _ _ _ hE ↦ ?_
    exact (binary hX Q hp hE b h ha hl hr).2.2

end BinaryStages

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
