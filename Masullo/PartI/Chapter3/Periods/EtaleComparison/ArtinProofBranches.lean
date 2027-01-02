module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofGrowth
import TauCeti.Analysis.Polynomial.SimpleRoots.Basic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.RingTheory.Polynomial.SymmetricPower
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Products of continuously selected roots

Analytic branches exist near every parameter with simple roots. A
locally constant choice on the root space therefore gives holomorphic
coefficients for the selected subproduct near that parameter.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Polynomial Filter Topology Set

open TauCeti.Polynomial

variable (P : ℂ[X][X])
local notation "F(" z ")" => P.map (evalRingHom z)

/-- Ordered analytic roots locally near a separable fibre. -/
theorem branches (hp : P.Monic) (z : ℂ) (hs : (F(z)).Separable) :
    ∃ u : ℂ → Fin P.natDegree → ℂ, AnalyticAt ℂ u z ∧
      ∀ᶠ x in 𝓝 z, F(x) = ∏ i, (X - C (u x i)) := by
  let c : ℂ → Fin P.natDegree → ℂ := fun x i => (F(x)).coeff i
  have hc (x : ℂ) : monicOfCoeff (c x) = F(x) :=
    monicOfCoeff_coeff (hp.map _) (hp.natDegree_map _)
  have hcard : (F(z)).roots.toFinset.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), IsAlgClosed.card_roots_eq_natDegree,
      hp.natDegree_map]
  let e := (F(z)).roots.toFinset.equivFinOfCardEq hcard
  let w : Fin P.natDegree → ℂ := fun i => e.symm i
  have hw : Function.Injective w := Subtype.val_injective.comp e.symm.injective
  have he : monicOfCoeff (c z) = ∏ i, (X - C (w i)) := by
    rw [hc]
    refine (Sym.toMonic_ofFn_eq_of_forall_isRoot (hp.map _) (hp.natDegree_map _) hw fun i => ?_).symm.trans (Sym.toMonic_ofFn w)
    exact (mem_roots hs.ne_zero).mp (Multiset.mem_toFinset.mp (e.symm i).property)
  have ha : AnalyticAt ℂ c z := by
    apply analyticAt_pi_iff.mpr
    intro i
    simp only [coeff_map]
    exact (P.coeff i).differentiable.analyticAt z
  obtain ⟨ψ, -, hψ, h⟩ := exists_analyticAt_monicOfCoeff_eq_prod_X_sub_C hw he
  refine ⟨ψ ∘ c, hψ.comp ha, ?_⟩
  filter_upwards [ha.continuousAt.eventually h] with x hx
  exact (hc x).symm.trans hx.1

/-- Selection stable along continuous germs of roots. -/
@[expose] def StableRoots (R : ℂ → ℂ → Prop) (z : ℂ) : Prop :=
  ∀ f : ℂ → ℂ, ContinuousAt f z → (∀ᶠ x in 𝓝 z, (F(x)).IsRoot (f x)) →
    ∀ᶠ x in 𝓝 z, R x (f x) ↔ R z (f z)

section
private theorem roots_eq {n : ℕ} (u : Fin n → ℂ) :
    (∏ i, (X - C (u i))).roots = Finset.univ.val.map u := by
  have h := roots_multiset_prod_X_sub_C (Finset.univ.val.map u)
  rw [Multiset.map_map] at h
  exact h
end

/-- The coefficient of a selected product is analytic at a simple fibre. -/
theorem selected_analytic (hp : P.Monic) (R : ℂ → ℂ → Prop) [∀ t, DecidablePred (R t)]
    (z : ℂ) (hs : (F(z)).Separable) (hr : StableRoots P R z) (k : ℕ) :
    AnalyticAt ℂ (fun t => (((F(t)).roots.filter (R t)).map fun w => X - C w).prod.coeff k) z := by
  obtain ⟨u, hu, he⟩ := branches P hp z hs
  have hc : ∀ᶠ t in 𝓝 z, ∀ i, R t (u t i) ↔ R z (u z i) := by
    apply eventually_all.mpr
    intro i
    apply hr (fun t => u t i) (analyticAt_pi_iff.mp hu i).continuousAt
    filter_upwards [he] with t ht
    rw [ht, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub, eval_X, eval_C, sub_self])
  let S := Finset.univ.filter (fun i => R z (u z i))
  refine ((analyticAt_coeff_prod_X_sub_C S k (u z)).comp hu).congr ?_
  filter_upwards [hc, he] with t ht h
  have e : S = Finset.univ.filter (R t ∘ u t) := by
    ext i
    simp only [S, Finset.mem_filter, Function.comp_apply, ht i]
  rw [h, roots_eq, Multiset.filter_map, ← Finset.filter_val, ← e, Multiset.map_map]
  rfl

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
