module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Polynomial.Monic.RootBound

/-!
# Polynomial growth of factors in a family of monic polynomials

Bounds for the roots give bounds for the coefficients of an arbitrary
subproduct. If the coefficients are holomorphic off a finite set, the
removable singularity theorem and Liouville give polynomial dependence.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Polynomial Filter Topology Set
open Bornology Asymptotics

section
private theorem remove_finite {f : ℂ → ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ z ∉ s, DifferentiableAt ℂ f z)
    (b : ∀ z, ∃ r : ℝ, ∀ᶠ y in 𝓝 z, y ∉ s → ‖f y‖ ≤ r) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z ∉ s, g z = f z := by
  classical
  induction s, hs using Set.Finite.induction_on generalizing f with
  | empty => exact ⟨f, fun z => h z (notMem_empty _), fun _ _ => rfl⟩
  | @insert a s ha hs ih =>
    obtain ⟨r, hr⟩ := b a
    let D := {y | y ∉ s ∧ (y ∉ insert a s → ‖f y‖ ≤ r)}
    have hD : D ∈ 𝓝 a := inter_mem (hs.isClosed.isOpen_compl.mem_nhds ha) hr
    let g := Function.update f a (limUnder (𝓝[≠] a) f)
    have hg : DifferentiableOn ℂ g D := by
      apply Complex.differentiableOn_update_limUnder_of_bddAbove hD
      · exact fun y hy => (h y (by simp only [mem_insert_iff, not_or]; exact ⟨hy.2, hy.1.1⟩)).differentiableWithinAt
      · refine ⟨r, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact hy.1.2 (by simp only [mem_insert_iff, not_or]; exact ⟨hy.2, hy.1.1⟩)
    have dg (z : ℂ) (hz : z ∉ s) : DifferentiableAt ℂ g z := by
      by_cases he : z = a
      · subst z
        exact hg.differentiableAt hD
      · apply (h z (by simp [he, hz])).congr_of_eventuallyEq
        filter_upwards [isOpen_ne.mem_nhds he] with y hy
        exact Function.update_of_ne hy _ _
    have bg (z : ℂ) : ∃ r : ℝ, ∀ᶠ y in 𝓝 z, y ∉ s → ‖g y‖ ≤ r := by
      obtain ⟨m, hm⟩ := b z
      refine ⟨max m ‖g a‖, ?_⟩
      filter_upwards [hm] with y hy
      intro hys
      by_cases hya : y = a
      · subst y
        exact le_max_right _ _
      · rw [show g y = f y from Function.update_of_ne hya _ _]
        exact (hy (by simp [hya, hys])).trans (le_max_left _ _)
    obtain ⟨u, du, hu⟩ := ih dg bg
    refine ⟨u, du, ?_⟩
    intro z hz
    rw [mem_insert_iff, not_or] at hz
    exact (hu z hz.2).trans (Function.update_of_ne hz.1 _ _)

private theorem polynomial_of_bound {f : ℂ → ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ z ∉ s, DifferentiableAt ℂ f z)
    (p : ℝ[X]) (b : ∀ z, ‖f z‖ ≤ p.eval ‖z‖) :
    ∃ q : ℂ[X], ∀ z ∉ s, q.eval z = f z := by
  have hb (z : ℂ) : ∃ r : ℝ, ∀ᶠ y in 𝓝 z, y ∉ s → ‖f y‖ ≤ r := by
    refine ⟨p.eval ‖z‖ + 1, ?_⟩
    have hc : Continuous (fun y : ℂ => p.eval ‖y‖) := p.continuous.comp continuous_norm
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (lt_add_one (p.eval ‖z‖)))] with y hy
    exact fun _ => (b y).trans (le_of_lt hy)
  obtain ⟨g, hg, he⟩ := remove_finite hs h hb
  have hn : Tendsto (fun z : ℂ => ‖z‖) (cobounded ℂ) (cobounded ℝ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [norm_norm] using (tendsto_norm_cobounded_atTop (E := ℂ))
  have h₁ : g =ᶠ[cobounded ℂ] f :=
    eventually_of_mem (isBounded_def.mp hs.isBounded) he
  have h₂ : f =O[cobounded ℂ] fun z => p.eval ‖z‖ :=
    isBigO_of_le _ (fun z => (b z).trans (Real.le_norm_self _))
  have h₃ : (fun z : ℂ => ‖z‖ ^ p.natDegree) =O[cobounded ℂ] fun z => z ^ p.natDegree :=
    isBigO_of_le _ (by intro z; simp only [norm_pow, norm_norm, le_refl])
  obtain ⟨q, -, hq⟩ := hg.exists_eq_polynomial_eval_of_isBigO_pow
    (h₁.isBigO.trans (h₂.trans ((p.isBigO_cobounded_pow_natDegree.comp_tendsto hn).trans h₃)))
  exact ⟨q, fun z hz => (congrFun hq z).symm.trans (he z hz)⟩
end

section
private theorem real_bound (p : ℂ[X]) : ∃ q : ℝ[X], ∀ z, ‖p.eval z‖ ≤ q.eval ‖z‖ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    exact ⟨u+v, fun z => by
      rw [eval_add, eval_add]
      exact (norm_add_le _ _).trans (add_le_add (hu z) (hv z))⟩
  | monomial n a =>
    exact ⟨monomial n ‖a‖, fun z => by rw [eval_monomial, eval_monomial, norm_mul, norm_pow]⟩

private theorem root_bound (p : ℂ[X][X]) (hp : p.Monic) :
    ∃ q : ℝ[X], ∀ z : ℂ, 1 ≤ q.eval ‖z‖ ∧
      ∀ w ∈ (p.map (evalRingHom z)).roots, ‖w‖ ≤ q.eval ‖z‖ := by
  choose u hu using fun i => real_bound (p.coeff i)
  let q := ∑ i ∈ Finset.range p.natDegree, u i
  refine ⟨q + 1, fun z => ?_⟩
  have h (i : ℕ) (_ : i ∈ Finset.range p.natDegree) : 0 ≤ (u i).eval ‖z‖ :=
    (norm_nonneg _).trans (hu i z)
  rw [eval_add, eval_one]
  constructor
  · rw [show q.eval ‖z‖ = _ from eval_finsetSum _ _ _]
    exact le_add_of_nonneg_left (Finset.sum_nonneg h)
  · intro w hw
    apply le_of_lt
    apply Polynomial.IsRoot.norm_lt_add_one (hp.map _) _ (isRoot_of_mem_roots hw)
    intro i hi
    rw [hp.natDegree_map] at hi
    rw [coeff_map, show q.eval ‖z‖ = _ from eval_finsetSum _ _ _]
    exact (hu i z).trans (Finset.single_le_sum h (Finset.mem_range.mpr hi))

private theorem subproduct_bound (s : Multiset ℂ) (n : ℕ) (hs : s.card ≤ n)
    (r : ℝ) (hr : 1 ≤ r) (h : ∀ z ∈ s, ‖z‖ ≤ r) (i : ℕ) :
    ‖(s.map fun z => X - C z).prod.coeff i‖ ≤ (2 * r) ^ n := by
  by_cases hi : i ≤ s.card
  · rw [Multiset.norm_coeff_prod_X_sub_C hi, mul_pow]
    refine (Multiset.norm_esymm_le h _).trans (mul_le_mul ?_ ?_
      (pow_nonneg (le_trans zero_le_one hr) _) (by positivity))
    · exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hs)
    · exact pow_le_pow_right₀ hr ((Nat.sub_le _ _).trans hs)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega),
      norm_zero]
    positivity
end

/-- Coefficients of any holomorphically varying subproduct away from
a finite set extend to polynomials in the base parameter. -/
theorem polynomial_factor_coeff (p : ℂ[X][X]) (hp : p.Monic)
    (u : ℂ → Multiset ℂ) (hu : ∀ z, u z ≤ (p.map (evalRingHom z)).roots)
    (i : ℕ) {s : Set ℂ} (hs : s.Finite)
    (h : ∀ z ∉ s, DifferentiableAt ℂ
      (fun t => ((u t).map fun w => X - C w).prod.coeff i) z) :
    ∃ q : ℂ[X], ∀ z ∉ s, q.eval z = ((u z).map fun w => X - C w).prod.coeff i := by
  obtain ⟨q, hq⟩ := root_bound p hp
  refine polynomial_of_bound hs h ((C 2 * q) ^ p.natDegree) ?_
  intro z
  rw [eval_pow, eval_mul, eval_C]
  apply subproduct_bound _ _ _ _ (hq z).1 (fun w hw =>
    (hq z).2 w (Multiset.mem_of_le (hu z) hw))
  exact (Multiset.card_le_card (hu z)).trans
    ((card_roots' _).trans_eq (hp.natDegree_map _))

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
