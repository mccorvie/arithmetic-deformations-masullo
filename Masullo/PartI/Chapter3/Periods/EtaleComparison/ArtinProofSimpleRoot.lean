module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Etale.StandardEtale
import TauCeti.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Analytic dependence in a standard étale presentation

The root of the defining polynomial selected by a continuous family
of points is analytic when the coefficients are analytic. The inverted
element makes the root simple and all other elements regular there.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Filter Topology TopologicalSpace
open Polynomial

variable {E A S : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [CommRing A] [CommRing S] [Algebra A S]

private theorem analytic_eval (u : E → A →+* ℂ) (x : E) (g : E → ℂ)
    (h : ∀ a, AnalyticAt ℂ (fun y => u y a) x) (hg : AnalyticAt ℂ g x) (p : A[X]) :
    AnalyticAt ℂ (fun y => eval₂ (u y) (g y) p) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,eval₂_mul,eval₂_X_pow,eval₂_C]
    exact (h a).mul (hg.pow n)

private theorem analytic_selected_root (u : E → A →+* ℂ) (x : E) (g : E → ℂ)
    (h : ∀ a, AnalyticAt ℂ (fun y => u y a) x) (hg : ContinuousAt g x)
    (p : A[X]) (he : ∀ y, eval₂ (u y) (g y) p = 0)
    (hd : eval₂ (u x) (g x) (derivative p) ≠ 0) : AnalyticAt ℂ g x := by
  let F := fun z : E × ℂ => eval₂ (u z.1) z.2 p
  have hf : AnalyticAt ℂ F (x,g x) :=
    analytic_eval (fun z => u z.1) _ Prod.snd
      (fun a => (h a).comp (x := (x,g x)) (f := Prod.fst) (g := fun y => u y a) analyticAt_fst) analyticAt_snd _
  have h₁ : deriv (fun z => F (x,z)) (g x) ≠ 0 := by
    simp only [F,eval₂_eq_eval_map,Polynomial.deriv,derivative_map]
    rwa [eval₂_eq_eval_map] at hd
  obtain ⟨q,hq,_,_,hu⟩ := hf.exists_analyticAt_eventually_eq_zero_iff (he x) h₁
  have ht : Tendsto (fun y => (y,g y)) (𝓝 x) (𝓝 (x,g x)) :=
    (continuousAt_id.prodMk hg).tendsto
  exact hq.congr ((ht.eventually hu).mono fun y hy => hy.mp (he y))

/-- Analytic dependence of an arbitrary element of a standard étale
algebra on the coefficients in a continuous family of points. -/
theorem analytic_standard_etale (P : StandardEtalePresentation A S)
    (u : E → S →+* ℂ) (x : E) (h : ∀ a, AnalyticAt ℂ (fun y => u y (algebraMap A S a)) x)
    (hc : ∀ a, ContinuousAt (fun y => u y a) x) (a : S) :
    AnalyticAt ℂ (fun y => u y a) x := by
  let v := fun y => (u y).comp (algebraMap A S)
  let g := fun y => u y P.x
  have hv (y : E) (p : A[X]) : eval₂ (v y) (g y) p = u y (aeval P.x p) := by
    rw [aeval_def, hom_eval₂]
  have hg : AnalyticAt ℂ g x := by
    apply analytic_selected_root v x g h (hc P.x) P.f
    · intro y
      rw [hv,P.hasMap.1,map_zero]
    · rw [hv]
      exact (P.hasMap.isUnit_derivative_f.map (u x)).ne_zero
  obtain ⟨p,n,hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x a
  have hn (y : E) : eval₂ (v y) (g y) P.g ≠ 0 := by
    rw [hv]
    exact (P.hasMap.2.map (u y)).ne_zero
  apply ((analytic_eval v x _ h hg p).div
    ((analytic_eval v x _ h hg P.g).pow n) (pow_ne_zero _ (hn x))).congr
  filter_upwards with y
  exact (div_eq_iff (pow_ne_zero n (hn y))).mpr (by
    dsimp only
    rw [hv,hv,← map_pow,← map_mul,hp])

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
