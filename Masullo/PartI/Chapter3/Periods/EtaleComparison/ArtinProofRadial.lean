module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofStationary
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith

/-!
# Radial compression stationary near the centre of a convex domain
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Topology TopologicalSpace Metric
open scoped unitInterval

section
variable {X : Type} [TopologicalSpace X] {B : Set ℂ} {b : ℂ}

private theorem radial_scale (r : ℝ) (hr : 0 < r) (b : ℂ) :
    ∃ a : C(I × ℂ, ℝ), (∀ t z, a (t, z) ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ z, a (0, z) = 1) ∧ (∀ z, a (1, z) * ‖z - b‖ ≤ r) ∧
      ∀ t z, z ∈ ball b r → a (t, z) = 1 := by
  let g (z : ℂ) := r / max r ‖z - b‖
  have hd (z : ℂ) : 0 < max r ‖z - b‖ := hr.trans_le (le_max_left _ _)
  have pos (z : ℂ) : 0 < g z := div_pos hr (hd z)
  have bound (z : ℂ) : g z ≤ 1 := (div_le_one (hd z)).mpr (le_max_left _ _)
  have cont : Continuous g := continuous_const.div
    (continuous_const.max (continuous_id.sub continuous_const).norm) (fun x => (hd x).ne')
  let a (z : I × ℂ) := 1 - (z.1 : ℝ) + z.1.val * g z.2
  have ca : Continuous a := (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).add
    ((continuous_subtypeVal.comp continuous_fst).mul (cont.comp continuous_snd))
  refine ⟨⟨a, ca⟩, ?_, ?_, ?_, ?_⟩
  · intro t z
    change 1 - t.val + t.val * g z ∈ Set.Ioc (0 : ℝ) 1
    have ht := t.property.1
    have ht₁ := t.property.2
    have hm := mul_le_mul_of_nonneg_left (bound z) ht
    constructor
    · rcases ht.eq_or_lt with e|e
      · rw [← e, sub_zero, zero_mul, add_zero]
        exact zero_lt_one
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht₁) (mul_pos e (pos z))
    · linarith
  · intro z
    change 1 - (0 : ℝ) + 0 * g z = 1
    rw [sub_zero, zero_mul, add_zero]
  · intro z
    change (1 - (1 : ℝ) + 1 * g z) * ‖z - b‖ ≤ r
    rw [sub_self, one_mul, zero_add]
    exact (mul_le_mul_of_nonneg_left (le_max_right r ‖z - b‖) (pos z).le).trans_eq
      (div_mul_cancel₀ _ (hd z).ne')
  · intro t z hz
    have e : g z = 1 := by
      rw [mem_ball, dist_eq_norm] at hz
      dsimp only [g]
      rw [max_eq_left hz.le, div_self hr.ne']
    change 1 - t.val + t.val * g z = 1
    rw [e, mul_one, sub_add_cancel]

/-- Compress a branched covering of a convex open into the inverse
image of any small ball. Only the complement of the central fibre
has to be a covering. -/
theorem radial_compression (p : C(X, ℂ)) (hB : Convex ℝ B) (hb : b ∈ B)
    (hp : ∀ x, p x ∈ B) (h : IsCoveringMapOn p (B \ {b})) (r : ℝ) (hr : 0 < r) :
    ∃ H : C(I × X, X), (∀ x, H (0, x) = x) ∧ (∀ x, p (H (1, x)) ∈ closedBall b r) ∧
      ∀ x, p x = b → H (1, x) = x := by
  obtain ⟨a, ha, h₀, h₁, he⟩ := radial_scale r hr b
  let F : C(I × X, ℂ) := ⟨fun z => b + a (z.1, p z.2) • (p z.2 - b), by fun_prop⟩
  have hd : IsOpen (p ⁻¹' (B \ {b})) := by
    have e : p ⁻¹' (B \ {b}) = p ⁻¹' {b}ᶜ :=
      Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨hp x, hx⟩⟩
    rw [e]
    exact isClosed_singleton.isOpen_compl.preimage p.continuous
  have hf (t : I) (x : X) (hx : p x ∈ B \ {b}) : F (t, x) ∈ B \ {b} := by
    have hm := ha t (p x)
    refine ⟨hB.add_smul_sub_mem hb (hp x) ⟨hm.1.le, hm.2⟩, ?_⟩
    change b + a (t, p x) • (p x - b) ≠ b
    exact fun e => smul_ne_zero hm.1.ne' (sub_ne_zero.mpr hx.2) (add_left_cancel (e.trans (add_zero b).symm))
  have hc (x : X) : p x ∈ B \ {b} ∨ x ∈ p ⁻¹' ball b r := by
    by_cases e : p x = b
    · exact Or.inr (show p x ∈ ball b r from e.symm ▸ mem_ball_self hr)
    exact Or.inl ⟨hp x, e⟩
  have eq (t : I) (x : X) (ht : a (t, p x) = 1) : F (t, x) = p x := by
    change b + a (t, p x) • (p x - b) = p x
    rw [ht, one_smul, add_sub_cancel]
  obtain ⟨H, hz, hl, hs⟩ := stationary_lift h hd _ (isOpen_ball.preimage p.continuous) hc F
    (fun x => eq 0 x (h₀ _)) hf (fun t x hx => eq t x (he _ _ hx))
  refine ⟨H, hz, ?_, fun x e => hs 1 x (show p x ∈ ball b r from e.symm ▸ mem_ball_self hr)⟩
  intro x
  rw [hl, mem_closedBall, dist_eq_norm]
  change ‖b + a (1, p x) • (p x - b) - b‖ ≤ r
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ha 1 (p x)).1.le]
  exact h₁ _

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
