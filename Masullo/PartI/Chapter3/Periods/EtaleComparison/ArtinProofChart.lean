module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofLine
import Mathlib.RingTheory.Flat.Basic

/-!
# Connectedness of integral standard étale charts over the line

The local analytic branches determine actual points in the given
algebra. Each coordinate of those points is a rational expression with
nonvanishing denominator. Applying the polynomial partition argument
therefore tests clopen subsets of the full point space.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Polynomial Filter Topology Set
open scoped TauCeti.PointTopology

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra ℂ[X] A] [IsScalarTower ℂ ℂ[X] A]
    (P : StandardEtalePresentation ℂ[X] A)
local notation "ev(" p "," z "," w ")" => eval w (Polynomial.map (evalRingHom z) p)

section
private theorem point_of_root {z w : ℂ} (h : ev(P.f,z,w) = 0) (hg : ev(P.g,z,w) ≠ 0) :
    ∃ x : A →ₐ[ℂ] ℂ, parameter x = z ∧ x P.x = w := by
  let : Algebra ℂ[X] ℂ := (evalRingHom z).toAlgebra
  have : IsScalarTower ℂ ℂ[X] ℂ := IsScalarTower.of_algebraMap_eq fun a =>
    (eval_C (x := z) (a := a)).symm
  have he : P.P.HasMap w := by
    rw [StandardEtalePair.HasMap, aeval_def, aeval_def, RingHom.algebraMap_toAlgebra,
      eval₂_eq_eval_map, eval₂_eq_eval_map]
    exact ⟨h, isUnit_iff_ne_zero.mpr hg⟩
  let u := (P.P.lift w he).comp P.equivRing.toAlgHom
  refine ⟨u.restrictScalars ℂ, (u.commutes X).trans eval_X, ?_⟩
  change P.P.lift w he (P.equivRing P.x) = w
  rw [P.equivRing_x, StandardEtalePair.lift_X]

private theorem point_eval (x : A →ₐ[ℂ] ℂ) (p : ℂ[X][X]) :
    x (aeval P.x p) = ev(p,parameter x,x P.x) := by
  rw [aeval_def]
  exact (hom_eval₂ p (algebraMap ℂ[X] A) x.toRingHom P.x).trans
    (by rw [parameter_comp, eval₂_eq_eval_map]; rfl)

private theorem point_in_open (x : A →ₐ[ℂ] ℂ) :
    ev(P.f,parameter x,x P.x) = 0 ∧ ev(P.g,parameter x,x P.x) ≠ 0 := by
  rw [← point_eval, ← point_eval, P.hasMap.1, map_zero]
  exact ⟨rfl, (P.hasMap.2.map x).ne_zero⟩

private theorem point_formula (a : A) :
    ∃ (p : ℂ[X][X]) (n : ℕ), ∀ x : A →ₐ[ℂ] ℂ,
      x a = ev(p,parameter x,x P.x) / ev(P.g,parameter x,x P.x) ^ n := by
  obtain ⟨p, n, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x a
  refine ⟨p, n, fun x => (eq_div_iff (pow_ne_zero _ (point_in_open P x).2)).mpr ?_⟩
  rw [← point_eval, ← point_eval, ← map_pow, ← map_mul, hp]

private theorem continuous_eval (p : ℂ[X][X]) {z : ℂ} (f : ℂ → ℂ) (h : ContinuousAt f z) :
    ContinuousAt (fun t => ev(p,t,f t)) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.map_monomial, eval_monomial]
    exact a.continuous.continuousAt.mul (h.pow n)

private theorem points_on_branches [Nonempty (A →ₐ[ℂ] ℂ)] :
    ∃ v : ℂ → ℂ → (A →ₐ[ℂ] ℂ),
      (∀ x, v (parameter x) (x P.x) = x) ∧
      ∀ (z : ℂ) (f : ℂ → ℂ), ContinuousAt f z →
        (∀ᶠ t in 𝓝 z, ev(P.f,t,f t) = 0 ∧ ev(P.g,t,f t) ≠ 0) →
        ContinuousAt (fun t => v t (f t)) z := by
  classical
  have he (z w : ℂ) : ∃ x : A →ₐ[ℂ] ℂ,
      (ev(P.f,z,w) = 0 ∧ ev(P.g,z,w) ≠ 0) → parameter x = z ∧ x P.x = w := by
    by_cases h : ev(P.f,z,w) = 0 ∧ ev(P.g,z,w) ≠ 0
    · obtain ⟨x, hx⟩ := point_of_root P h.1 h.2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary _, fun e => (h e).elim⟩
  choose v hv using he
  refine ⟨v, ?_, ?_⟩
  · intro x
    obtain ⟨hu, hw⟩ := hv _ _ (point_in_open P x)
    apply AlgHom.ext
    intro a
    obtain ⟨p, n, h⟩ := point_formula P a
    rw [h (v _ _), hu, hw, ← h x]
  · intro z f hf hg
    apply TauCeti.PointTopology.isEmbedding_coeFn.isInducing.continuousAt_iff.mpr
    apply continuousAt_pi.mpr
    intro a
    obtain ⟨p, n, h⟩ := point_formula P a
    refine ((continuous_eval p f hf).div ((continuous_eval P.g f hf).pow n)
      (pow_ne_zero _ hg.self_of_nhds.2)).congr_of_eventuallyEq ?_
    filter_upwards [hg] with t ht
    obtain ⟨hu, hw⟩ := hv _ _ ht
    exact (h (v t (f t))).trans (by rw [hu, hw]; rfl)
end

section
variable [IsDomain A] [Module.IsTorsionFree ℂ[X] A] [Algebra.Smooth ℂ[X] A]

/-- Every integral standard étale chart of the affine line is
preconnected in the classical topology. -/
theorem standard_chart (P : StandardEtalePresentation ℂ[X] A) :
    PreconnectedSpace (A →ₐ[ℂ] ℂ) := by
  apply preconnectedSpace_iff_clopen.mpr
  intro U hU
  by_cases h : U = ∅
  · exact Or.inl h
  right
  have hu := Set.ne_empty_iff_nonempty.mp h
  have : Nonempty (A →ₐ[ℂ] ℂ) := ⟨hu.choose⟩
  obtain ⟨Q, s, hm, hx, hs, hgood⟩ := plane_equation P
  obtain ⟨v, hv, hc⟩ := points_on_branches P
  let R (z w : ℂ) := v z w ∈ U
  have hR : ∀ z ∉ s, StableRoots Q R z := by
    intro z hz f hf hr
    have hcont := hc z f hf (by
      filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hz, hr] with t ht hw
      exact (hgood t ht).2 _ hw)
    by_cases he : v z (f z) ∈ U
    · exact (hcont.eventually (hU.isOpen.eventually_mem he)).mono fun _ h => iff_of_true h he
    · exact (hcont.eventually (hU.compl.isOpen.eventually_mem he)).mono fun _ h => iff_of_false h he
  obtain ⟨b, hb⟩ := partition_constant Q hm hs (fun z hz => (hgood z hz).1) R hR
    (algebraMap ℂ[X] A) P.x hx
  have hu₁ (x : A →ₐ[ℂ] ℂ) (h : parameter x ∉ s) : x ∈ U ↔ b := by
    have he : v (parameter x) (x P.x) ∈ U ↔ b := hb x.toRingHom _ h (parameter_comp x)
    rw [hv] at he
    exact he
  obtain ⟨x, hxu, hxs⟩ := exists_parameter hU.isOpen hu hs
  by_contra hne
  obtain ⟨y, hyu, hys⟩ := exists_parameter hU.compl.isOpen (Set.nonempty_compl.mpr hne) hs
  exact hyu ((hu₁ y hys).mpr ((hu₁ x hxs).mp hxu))
end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
