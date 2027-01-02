module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofAnalyticLift
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofAffine
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Analytic coordinates on a smooth affine family

Apply the étale inverse lemma to a polynomial algebra over the chosen
base algebra. The base coordinates can be fixed in advance.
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
open TauCeti.PointTopology

variable {A R E : Type} [CommRing A] [CommRing R] [Algebra ℂ A] [Algebra ℂ R]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {n d : ℕ}

private theorem analytic_poly (g : MvPolynomial (Fin n) A →ₐ[ℂ] R) (hg : g.toRingHom.Etale)
    (u : E → P(R)) (x : E) (hu : ContinuousAt u x)
    (ha : ∀ a, AnalyticAt ℂ (fun w => u w (g (MvPolynomial.C a))) x)
    (hx : ∀ i, AnalyticAt ℂ (fun w => u w (g (MvPolynomial.X i))) x)
    (s : R) : AnalyticAt ℂ (fun w => u w s) x := by
  refine analytic_etale _ hg (fun w => (u w).toRingHom) x ?_
    (fun a => (continuous_eval a).continuousAt.comp hu) s
  intro p
  change AnalyticAt ℂ (fun w => u w (g p)) x
  induction p using MvPolynomial.induction_on with
  | C a => exact ha a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul]
    exact hp.mul (hx i)

/-- A Euclidean chart on a standard smooth affine complex scheme. -/
theorem base_coordinates (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A) (hg : g.toRingHom.Etale)
    (a : P(A)) :
    ∃ e : OpenPartialHomeomorph P(A) (Fin d → ℂ), a ∈ e.source ∧
      (∀ z i, e z i = z (g (MvPolynomial.X i))) ∧
      ∀ w ∈ e.target, ∀ s, AnalyticAt ℂ (fun z => e.symm z s) w := by
  obtain ⟨e,he,heq⟩ := (mvPolynomialHomeomorph ℂ ℂ (Fin d)).isLocalHomeomorph.comp
    (affine_etale g hg) a
  have hv (z : P(A)) (i : Fin d) : e z i = z (g (MvPolynomial.X i)) := by
    rw [← heq,Function.comp_apply,mvPolynomialHomeomorph_apply]
    rfl
  refine ⟨e,he,hv,fun w hw s => analytic_poly g hg e.symm w (e.continuousAt_symm hw) ?_ ?_ s⟩
  · intro r
    have hr (z : P(A)) : z (g (MvPolynomial.C r)) = r := (z.comp g).commutes r
    simp only [hr]
    exact analyticAt_const
  · intro i
    apply ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt w).congr
    filter_upwards [e.open_target.mem_nhds hw] with z hz
    exact (congrFun (e.right_inv hz).symm i).trans (hv _ i)

/-- The chart on the total space uses exactly the chosen base chart
in its first coordinate. All inverse coordinate evaluations are analytic. -/
theorem relative_coordinates (g : MvPolynomial (Fin n) A →ₐ[ℂ] R) (hg : g.toRingHom.Etale)
    (u : A →ₐ[ℂ] R) (he : ∀ a, g (MvPolynomial.C a) = u a)
    (b : OpenPartialHomeomorph P(A) (Fin d → ℂ))
    (hb : ∀ w ∈ b.target, ∀ a, AnalyticAt ℂ (fun z => b.symm z a) w)
    (x : P(R)) (hx : x.comp u ∈ b.source) :
    ∃ e : OpenPartialHomeomorph P(R) ((Fin d → ℂ) × (Fin n → ℂ)), x ∈ e.source ∧
      (∀ z ∈ e.source, z.comp u ∈ b.source) ∧
      (∀ z, (e z).1 = b (z.comp u)) ∧
      (∀ z i, (e z).2 i = z (g (MvPolynomial.X i))) ∧
      ∀ w ∈ e.target, ∀ s, AnalyticAt ℂ (fun z => e.symm z s) w := by
  obtain ⟨f,hf,hfe⟩ := (mvPolynomialTowerHomeomorph ℂ A ℂ (Fin n)).isLocalHomeomorph.comp
    (affine_etale g hg) x
  have h₁ (z : P(R)) : (f z).1 = z.comp u := by
    rw [← hfe,Function.comp_apply,mvPolynomialTowerHomeomorph_apply_fst]
    exact AlgHom.ext fun a => congrArg z (he a)
  have h₂ (z : P(R)) (i : Fin n) : (f z).2 i = z (g (MvPolynomial.X i)) := by
    rw [← hfe,Function.comp_apply,mvPolynomialTowerHomeomorph_apply_snd]
    rfl
  let e := f.trans (b.prod (OpenPartialHomeomorph.refl (Fin n → ℂ)))
  have h₃ (z : P(R)) (hz : z ∈ e.source) : z.comp u ∈ b.source := by
    rw [← h₁]
    exact hz.2.1
  have h₄ (z : P(R)) : (e z).1 = b (z.comp u) := congrArg b (h₁ z)
  refine ⟨e,⟨hf, ⟨show (f x).1 ∈ b.source by rw [h₁]; exact hx,Set.mem_univ _⟩⟩,h₃,h₄,h₂,
    fun w hw s => analytic_poly g hg e.symm w (e.continuousAt_symm hw) ?_ ?_ s⟩
  · intro a
    have hwt : w.1 ∈ b.target := hw.1.1
    apply ((hb _ hwt a).comp (f := Prod.fst) (x := w) analyticAt_fst).congr
    filter_upwards [e.open_target.mem_nhds hw] with z hz
    have h₅ : z.1 = b ((e.symm z).comp u) :=
      (congrArg Prod.fst (e.right_inv hz).symm).trans (h₄ _)
    rw [Function.comp_apply,h₅,b.left_inv (h₃ _ (e.map_target hz)),he]
    rfl
  · intro i
    apply (((ContinuousLinearMap.proj (R := ℂ) i).analyticAt w.2).comp
      (f := Prod.snd) (x := w) analyticAt_snd).congr
    filter_upwards [e.open_target.mem_nhds hw] with z hz
    exact (congrArg (fun t => t.2 i) (e.right_inv hz).symm).trans (h₂ _ i)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
