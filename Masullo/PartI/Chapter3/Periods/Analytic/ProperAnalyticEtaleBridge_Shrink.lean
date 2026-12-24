module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Hensel
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Transition
import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Shrink_Imports

/-!
# Spreading an implicit equation to an affinoid neighbourhood

A finite list of integrality conditions holding after pullback to a test
holds on a rational neighbourhood of its image. The same holds for the
rescaled polynomial of the implicit equation.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBeta

open Masullo.Foundations.PrismaticSite.Analytification
open TauCeti Huber ValuationSpectrum Polynomial CategoryTheory Filter Topology

variable {B D : Test}

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

theorem pull_comp_apply {A : Test} (f : B.space ⟶ D.space) (g : D.space ⟶ A.space) (x : A.R) :
    ρ(f ≫ g) x = ρ(f) (ρ(g) x) := by
  rw [Test.pull_comp, Pair.Hom.toRingHom_comp, RingHom.comp_apply]

/-- Invert an element on an affinoid open containing the whole image of f. -/
theorem unit_along {p : ℕ} (hp : IsPseudoUniformizer (p : D.R)) (f : B.space ⟶ D.space)
    (a : D.R) (ha : IsUnit (ρ(f) a)) :
    ∃ (L : Test) (j : L.space ⟶ D.space) (g : B.space ⟶ L.space),
      PreAdicSpace.IsOpenImmersion j.hom ∧ g ≫ j = f ∧ IsUnit (ρ(j) a) := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp ha
  have h := hp.map (Test.pull f).continuous_toRingHom
  have ht := h.isTopologicallyNilpotent
  change Tendsto (fun n : ℕ => ρ(f) (p : D.R) ^ n) atTop (𝓝 0) at ht
  have he := ht.mul_const b
  rw [zero_mul] at he
  obtain ⟨n, hn⟩ := (he.eventually
    (B.pair.isRingOfIntegralElements.isOpen.mem_nhds (zero_mem B.pair.plus))).exists
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.mp (hp.isUnit.pow n)
  let s := a * u
  have hs : s * (p : D.R) ^ n = a := by rw [show s = _ from rfl, mul_assoc, hu, mul_one]
  have hsub : Set.range f.hom.base ⊆ D.valuations ⁻¹' (spaBasicOpen D.pair.plus {1} s : Set _) := by
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_preimage, SetLike.mem_coe, mem_spaBasicOpen, mem_rationalSubset_iff,
      and_iff_right (D.valuations _).property, Test.valuations_apply, Pair.Hom.spaComap_val]
    simp only [Finset.mem_singleton, forall_eq, comap_vle, ← valuation_le_iff,
      map_one, map_zero]
    have hle := ((mem_spa_iff _ _).mp (B.valuations x).property).2 _ hn
    rw [← valuation_le_iff, map_one] at hle
    have hmul : ρ(f) s * (ρ(f) (p : D.R) ^ n * b) = 1 := by
      rw [← mul_assoc, ← map_pow, ← map_mul, hs, hb]
    have hl : 1 ≤ (B.valuations x).val.valuation (ρ(f) s) := by
      have ht := congrArg (B.valuations x).val.valuation hmul
      rw [map_mul, map_one] at ht
      exact ht.symm.le.trans (mul_le_of_le_one_right' hle)
    exact ⟨hl, not_le_of_gt (lt_of_lt_of_le zero_lt_one hl)⟩
  obtain ⟨L, j, hj, ej⟩ := D.rational {1} s (by
    rw [Finset.coe_singleton, Ideal.span_singleton_one, Submodule.top_coe]
    exact isOpen_univ)
  obtain ⟨g, hg⟩ := (AdicSpace.exists_comp_eq_iff_of_isOpenImmersion j f).mpr (hsub.trans ej.ge)
  have hsu : IsUnit (ρ(j) s) := by
    apply (isUnit_iff_forall_mem_spa_notMem_supp _ L.pair.isRingOfIntegralElements _).mpr
    intro v hv
    obtain ⟨x, hx⟩ := L.valuations.surjective ⟨v, hv⟩
    have hm := ej.le ⟨x, rfl⟩
    rw [Set.mem_preimage, SetLike.mem_coe, mem_spaBasicOpen, mem_rationalSubset_iff,
      Test.valuations_apply, hx, Pair.Hom.spaComap_val] at hm
    have hne := hm.2.2
    rw [comap_vle, map_zero] at hne
    rw [← valuation_le_iff, map_zero] at hne
    rw [supp_eq_valuation_supp]
    exact fun e => hne (le_of_eq e)
  refine ⟨L, j, g, hj, hg, ?_⟩
  rw [← hs, map_mul]
  exact hsu.mul ((hp.isUnit.pow n).map _)

private theorem bound_along (f : B.space ⟶ D.space) {n : ℕ} (a : Fin n → D.R)
    (ha : ∀ i, ρ(f) (a i) ∈ B.pair.plus) :
    ∃ (L : Test) (j : L.space ⟶ D.space) (g : B.space ⟶ L.space),
      PreAdicSpace.IsOpenImmersion j.hom ∧ g ≫ j = f ∧ ∀ i, ρ(j) (a i) ∈ L.pair.plus := by
  obtain ⟨L, j, hj, ej⟩ := Test.locus_affinoid (C := D) a
  obtain ⟨g, hg⟩ := (AdicSpace.exists_comp_eq_iff_of_isOpenImmersion j f).mpr
    (((Test.range_subset_locus a f).mpr ha).trans ej.ge)
  exact ⟨L, j, g, hj, hg, (Test.range_subset_locus a j).mp ej.le⟩

private theorem polynomial_along {p : ℕ} (hp : IsPseudoUniformizer (p : D.R))
    (f : B.space ⟶ D.space) (F : D.R[X])
    (h₀ : ∃ w : B.pair.plus, ρ(f) (F.coeff 0) = (p : B.R) * w.val)
    (h : ∀ k, ρ(f) (F.coeff k) ∈ B.pair.plus) :
    ∃ (L : Test) (j : L.space ⟶ D.space) (g : B.space ⟶ L.space),
      PreAdicSpace.IsOpenImmersion j.hom ∧ g ≫ j = f ∧
      (∃ w : L.pair.plus, ρ(j) (F.coeff 0) = (p : L.R) * w.val) ∧
        ∀ k, ρ(j) (F.coeff k) ∈ L.pair.plus := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hp.isUnit
  let a : Fin (F.natDegree + 1 + 1) → D.R := Fin.cons (v * F.coeff 0) (fun i : Fin (F.natDegree + 1) => F.coeff i)
  have ha (i) : ρ(f) (a i) ∈ B.pair.plus := by
    cases i using Fin.cases with
    | zero =>
      obtain ⟨w, hw⟩ := h₀
      change ρ(f) (v * F.coeff 0) ∈ B.pair.plus
      rw [map_mul, hw, ← mul_assoc, ← map_natCast ρ(f), ← map_mul, hv, map_one, one_mul]
      exact w.property
    | succ i => exact h _
  obtain ⟨L, j, g, hj, hg, hl⟩ := bound_along f a ha
  refine ⟨L, j, g, hj, hg, ⟨⟨_, hl 0⟩, ?_⟩, fun k => ?_⟩
  · change ρ(j) (F.coeff 0) = (p : L.R) * ρ(j) (v * F.coeff 0)
    rw [← map_natCast ρ(j), ← map_mul, ← mul_assoc, mul_comm _ v, hv, one_mul]
  · by_cases hk : k < F.natDegree + 1
    · exact hl (Fin.succ ⟨k, hk⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact zero_mem _

theorem pseudo_pull {p : ℕ} (hp : IsPseudoUniformizer (p : D.R)) (f : B.space ⟶ D.space) :
    IsPseudoUniformizer (p : B.R) := by
  simpa only [map_natCast] using hp.map (Test.pull f).continuous_toRingHom

private theorem normal_along {p : ℕ} (hp : IsPseudoUniformizer (p : D.R))
    (f : B.space ⟶ D.space) (F : D.R[X]) (x r : D.R)
    (h : SimpleDisc B p (F.map ρ(f)) (ρ(f) x) (ρ(f) r))
    (hu : IsUnit ((expansion F x r).coeff 1)) :
    ∃ (L : Test) (j : L.space ⟶ D.space) (g : B.space ⟶ L.space),
      PreAdicSpace.IsOpenImmersion j.hom ∧ g ≫ j = f ∧
        SimpleDisc L p (F.map ρ(j)) (ρ(j) x) (ρ(j) r) := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hu
  let G := C v * expansion F x r
  obtain ⟨d, P, hd, h1, h0, he⟩ := h
  rw [← expansion_map] at he
  have heq : ρ(f) v = d := by
    have e := congrArg (fun t : B.R[X] => t.coeff 1) he
    rw [coeff_map, h1, map_one, coeff_C_mul, coeff_map] at e
    apply (hu.map ρ(f)).mul_left_inj.mp
    rw [← e, ← map_mul, hv, map_one]
  have hc (k : ℕ) : ρ(f) (G.coeff k) = B.pair.plus.subtype (P.coeff k) := by
    rw [← coeff_map, ← coeff_map, he, show G = C v * expansion F x r from rfl,
      Polynomial.map_mul, map_C, heq]
  obtain ⟨w, hw⟩ := h0
  obtain ⟨L, j, g, hj, hg, hz, hl⟩ := polynomial_along hp f G
    ⟨w, by rw [hc, hw, map_mul, map_natCast]; rfl⟩
    (fun k => (hc k).symm ▸ (P.coeff k).property)
  refine ⟨L, j, g, hj, hg, simpleDisc_of_coeffs
    ((isUnit_iff_exists_inv.mpr ⟨_, hv⟩).map ρ(j)) ?_ ?_ ?_⟩
  · rw [← expansion_map, coeff_map, ← map_mul, hv, map_one]
  · rw [← expansion_map, coeff_map, ← map_mul, ← coeff_C_mul]
    exact hz
  · intro k
    rw [← expansion_map, coeff_map, ← map_mul, ← coeff_C_mul]
    exact hl k

/-- Spread the normalized implicit equation from an affinoid test to an
open affinoid containing its image. -/
theorem simpleDisc_along {p : ℕ} (hp : IsPseudoUniformizer (p : D.R))
    (f : B.space ⟶ D.space) (F : D.R[X]) (x r : D.R)
    (h : SimpleDisc B p (F.map ρ(f)) (ρ(f) x) (ρ(f) r)) :
    ∃ (L : Test) (j : L.space ⟶ D.space) (g : B.space ⟶ L.space),
      PreAdicSpace.IsOpenImmersion j.hom ∧ g ≫ j = f ∧
        SimpleDisc L p (F.map ρ(j)) (ρ(j) x) (ρ(j) r) := by
  have hu : IsUnit (ρ(f) ((expansion F x r).coeff 1)) := by
    obtain ⟨d, P, hd, h1, _, he⟩ := h
    refine isUnit_iff_exists_inv'.mpr ⟨d, ?_⟩
    rw [← coeff_map, expansion_map, ← coeff_C_mul, ← he, coeff_map, h1, map_one]
  obtain ⟨L, j, g, hj, rfl, hl⟩ := unit_along hp f _ hu
  rw [Test.pull_comp, Pair.Hom.toRingHom_comp, ← Polynomial.map_map,
    RingHom.comp_apply, RingHom.comp_apply] at h
  rw [← coeff_map, expansion_map] at hl
  obtain ⟨M, i, l, hi, rfl, hm⟩ := normal_along (pseudo_pull hp j) g _ _ _ h hl
  refine ⟨M, i ≫ j, l, inferInstance, (Category.assoc _ _ _).symm, ?_⟩
  rw [Test.pull_comp, Pair.Hom.toRingHom_comp, ← Polynomial.map_map,
    RingHom.comp_apply, RingHom.comp_apply]
  exact hm

end Masullo.Complete.BettiLattices.ProperBeta
