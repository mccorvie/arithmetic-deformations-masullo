module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofOverlap
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSubmersion
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Changes between relative coordinate charts

The first coordinates are identical because the base chart is shared.
The remaining coordinates are regular functions on an affine open,
evaluated on an analytic family in that open.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits AlgebraicGeometry Topology Filter
open Masullo.ADI.Scholze Masullo.Complete.EtaleToClassicalSite
open scoped TauCeti.PointTopology
local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "C(" s ")" => complexPointSpace s
local notation "sp(" x ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom x))
local notation "P(" A ")" => (A →ₐ[ℂ] ℂ)
local notation "aS(" A ")" => Spec.algebraMap ℂ A
local notation "V(" d ")" => (Fin d → ℂ)

variable {X : Scheme.{0}} (t : X ⟶ pt) {d m n : ℕ}

/-- Analyticity of inverse coordinates and regularity of the vertical
coordinates, witnessed on one fixed affine open chart. -/
@[expose] def RegularChart (c : OpenPartialHomeomorph C(t) (V(d) × V(n))) : Prop :=
  ∃ (A : CommAlgCat.{0} ℂ) (j : Spec (.of A) ⟶ X), IsOpenImmersion j ∧ j ≫ t = aS(A) ∧
    ∃ (f : V(d) × V(n) → P(A)) (v : Fin n → A), ∀ z ∈ c.target,
      (c.symm z).val = sp(f z) ≫ j ∧ (∀ i, z.2 i = f z (v i)) ∧
        ∀ a, AnalyticAt ℂ (fun w => f w a) z

/-- Transition maps of adapted regular charts are continuously
differentiable as real maps. -/
theorem transition {B : Type} [TopologicalSpace B] (p : C(t) → B)
    (b : OpenPartialHomeomorph B V(d))
    (c : OpenPartialHomeomorph C(t) (V(d) × V(m)))
    (e : OpenPartialHomeomorph C(t) (V(d) × V(n)))
    (ac : Adapted p b c) (ae : Adapted p b e) (hc : RegularChart t c) (he : RegularChart t e)
    (x : C(t)) (hx : x ∈ c.source) (hw : x ∈ e.source) :
    ContDiffAt ℝ 1 (e ∘ c.symm) (c x) := by
  obtain ⟨A,j,ho,hj,f,u,hf⟩ := hc
  obtain ⟨R,k,hk₀,hk,g,v,hg⟩ := he
  have hz : sp(f (c x)) ≫ j = sp(g (e x)) ≫ k := by
    rw [← (hf _ (c.map_source hx)).1,← (hg _ (e.map_source hw)).1,c.left_inv hx,e.left_inv hw]
  obtain ⟨a,ha,han⟩ := analytic_overlap t j k hj hk (c x) f _ hz (hf _ (c.map_source hx)).2.2
  have h₁ : AnalyticAt ℂ (fun z => (z.1, fun i => a z (v i))) (c x) :=
    analyticAt_fst.prod (AnalyticAt.pi fun i => han (v i))
  have h₂ : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source hx)
  apply (h₁.contDiffAt.restrict_scalars ℝ).congr_of_eventuallyEq
  filter_upwards [ha,c.open_target.mem_nhds (c.map_source hx),
    h₂ (e.open_source.mem_nhds (by rw [c.left_inv hx]; exact hw))] with z haz hcz hez
  apply Prod.ext
  · exact (ae _ hez).2.trans (((ac _ (c.map_target hcz)).2).symm.trans
      (congrArg Prod.fst (c.right_inv hcz)))
  · have hh := hg _ (e.map_source hez)
    have eq : g (e (c.symm z)) = a z := by
      apply spec_inj
      apply (cancel_mono k).mp
      rw [← hh.1,e.left_inv hez,haz,← (hf _ hcz).1]
    exact funext fun i => (hh.2.1 i).trans (congrArg (fun l : P(R) => l (v i)) eq)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
