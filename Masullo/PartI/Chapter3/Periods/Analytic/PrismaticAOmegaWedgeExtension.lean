module

public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Resolution

/-!
# Extending an ordered list of Koszul operators

Paper: Complete, I.3.5.3.1, p. 102. The extra directions of a larger
Kummer tower act trivially on coefficients from the original tower.
We express extension of exterior cochains relative to an additive
relation, so that evaluation on tuples in the two resolutions suffices.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison

open CategoryTheory PeriodChart
variable {k M N : Type} [CommRing k] [AddCommGroup M] [AddCommGroup N]
  {d m a : ℕ}
local notation "ι₀" => Fin.castLEOrderEmb (Nat.le_add_right d m)

/-- Coefficients in the original directions correspond under the given
relation. Coefficients involving at least one additional direction vanish. -/
structure WedgeExtension (S : AddSubgroup (M × N))
    (x : (Fin a ↪o Fin d) → M) (y : (Fin a ↪o Fin (d+m)) → N) : Prop where
  coord : ∀ I, (x I, y (I.trans ι₀)) ∈ S
  aux : ∀ J, (∃ i, d ≤ (J i).val) → y J = 0

namespace WedgeExtension

variable {S : AddSubgroup (M × N)}
  {x : (Fin a ↪o Fin d) → M} {y : (Fin a ↪o Fin (d+m)) → N}

theorem smul (h : WedgeExtension S x y) (z : ℤ) :
    WedgeExtension S (z • x) (z • y) where
  coord I := S.zsmul_mem (h.coord I) z
  aux J hJ := by rw [Pi.smul_apply, h.aux J hJ, smul_zero]

private theorem pair_sum {α : Type} (s : Finset α) (f : α → M) (g : α → N)
    (h : ∀ i, (f i, g i) ∈ S) :
    (∑ i ∈ s, f i, ∑ i ∈ s, g i) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact S.zero_mem
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact S.add_mem (h i) ih

private theorem pure {J : Fin a ↪o Fin (d+m)} (h : ∀ i, (J i).val < d) :
    ∃ I : Fin a ↪o Fin d, I.trans ι₀ = J := by
  refine ⟨OrderEmbedding.ofStrictMono (fun i => (J i).castLT (h i))
    (fun _ _ e => J.strictMono e), ?_⟩
  ext
  rfl

variable [Module k M] [Module k N]

theorem differential_ext (D : Fin d → Module.End k M) (E : Fin (d+m) → Module.End k N)
    (hc : ∀ (i : Fin d) (u : M) (v : N), (u, v) ∈ S → (D i u, E (ι₀ i) v) ∈ S)
    (ha : ∀ (j : Fin (d+m)), d ≤ j.val → ∀ (u : M) (v : N), (u, v) ∈ S → E j v = 0)
    (h : WedgeExtension S x y) :
    WedgeExtension S (differential D a x) (differential E a y) where
  coord I := by
    simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    refine pair_sum _ _ _ fun j => ?_
    exact S.zsmul_mem (hc (I j) _ _ (h.coord (j.succAboveOrderEmb.trans I))) _
  aux J hJ := by
    obtain ⟨i, hi⟩ := hJ
    simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hI : ∀ v, ((j.succAboveOrderEmb.trans J) v).val < d
    · have he : i = j := by
        by_contra hij
        obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq hij
        exact (Nat.not_lt_of_ge hi) (by
          simpa only [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply, hv] using hI v)
      obtain ⟨I, hIj⟩ := pure hI
      rw [← hIj, ha (J j) (he ▸ hi) _ _ (h.coord I), smul_zero]
    · have hex : ∃ v, d ≤ ((j.succAboveOrderEmb.trans J) v).val := by
        simpa only [not_forall, Nat.not_lt] using hI
      rw [h.aux _ hex, map_zero, smul_zero]

end WedgeExtension

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison
