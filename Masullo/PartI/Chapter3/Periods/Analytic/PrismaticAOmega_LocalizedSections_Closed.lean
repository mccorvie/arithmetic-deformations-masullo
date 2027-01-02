module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTower
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Closed_Imports

/-!
# The localized Kummer tower is integrally closed in its generic fibre

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.5 and Proposition 9.14, pp. 77–80. The
plus ring of the generic fibre of a localized level `LocalStage` is the integral closure of the
image of `LocalStage`. We prove that this image is already integrally closed. This is a property of
the Kummer tower and not a general fact on `p`-complete rings.

* `closed_etale`: integral closedness of `B` in `B[1/p]` passes to étale `B`-algebras. This is
  smooth base change for the integral closure.
* `closed_completion`: it passes to the `p`-completion. The argument is the approximation of the
  coefficients of an integral equation, Huber, Lemma 2.4.3(iv).
* `localStage_closed`, `localLimit_closed`: the conclusion for the localized tower, for every `f`.
* `localStage_plus`, `localLimit_plus`: the plus rings of the generic fibres.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open Ideal KummerTorus EtaleKummerTower EnlargedKummer TauCeti TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

section General

variable (p : ℕ) [Fact p.Prime] {B B' : Type} [CommRing B] [CommRing B']

local notation "D" X:max => GenericRing p X

/-- If the image of `B` is integrally closed, it is the plus ring of the generic fibre. -/
theorem pair_plus_eq [IsIntegrallyClosedIn B (D B)] :
    (GenericRing.pair p B).plus = (algebraMap B (D B)).range := by
  apply le_antisymm
  · intro x hx
    change IsIntegral (GenericRing.presentation p B).ringOfDefinition x at hx
    rw [GenericRing.presentation_ring] at hx
    obtain ⟨n, a, ha, he⟩ := isIntegral_iff_exists_pow_add_sum_mul_eq_zero.mp hx
    choose! d hd using ha
    refine (IsIntegrallyClosedIn.isIntegral_iff (R := B)).mp
      (isIntegral_iff_exists_pow_add_sum_smul_eq_zero.mpr ⟨n, d, ?_⟩)
    rw [← he]
    refine congrArg (x ^ (n + 1) + ·) (Finset.sum_congr rfl fun i hi => ?_)
    rw [Algebra.smul_def, hd i (Finset.mem_range.mp hi)]
  · rintro _ ⟨a, rfl⟩
    exact GenericRing.map_mem p B a

/-- Integral closedness of `B` in `B[1/p]` is inherited by étale `B`-algebras. -/
theorem closed_etale (hB : (p : B) ∈ B⁰) [IsIntegrallyClosedIn B (D B)] (u : B →+* B')
    (hu : u.Etale) : IsIntegrallyClosedIn B' (D B') := by
  let := u.toAlgebra
  have : Algebra.Etale B B' := hu
  let L := D B
  have hp : Algebra.algebraMapSubmonoid B' (.powers (p : B)) = .powers (p : B') := by
    rw [Algebra.algebraMapSubmonoid_powers, map_natCast]
  have : IsLocalization (Algebra.algebraMapSubmonoid B' (.powers (p : B))) (D B') := by
    rw [hp]; exact inferInstanceAs (IsLocalization.Away (p : B') (D B'))
  let e : (B' ⊗[B] L) ≃ₐ[B'] D B' :=
    IsLocalization.algEquiv (Algebra.algebraMapSubmonoid B' (.powers (p : B))) _ _
  have key (w : B' ⊗[B] integralClosure B L) : ∃ a : B', algebraMap B' (B' ⊗[B] L) a =
      Algebra.TensorProduct.map (AlgHom.id B B') (integralClosure B L).val w := by
    induction w using TensorProduct.inductionOn with
    | tmul b l =>
      obtain ⟨r, hr⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := B)).mp l.property
      refine ⟨r • b, ?_⟩
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self_apply]
      refine Eq.trans ?_ (congrArg (b ⊗ₜ[B] ·) hr)
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add w z hw hz =>
      obtain ⟨a, ha⟩ := hw
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  refine ⟨away_injective (D B') (etale_regular u hu hB), fun {x} => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨w, hw⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := B) (S := B')
      (B := L)).2 ⟨e.symm x, hx.map e.symm⟩
    obtain ⟨a, ha⟩ := key w
    refine ⟨a, ?_⟩
    have h : algebraMap B' (B' ⊗[B] L) a = e.symm x := ha.trans (congrArg Subtype.val hw)
    exact (e.commutes a).symm.trans ((congrArg e h).trans (e.apply_symm_apply x))
  · rintro ⟨a, rfl⟩
    exact isIntegral_algebraMap

section Completion

variable {L T : Type} [CommRing L] [CommRing T] [Algebra B L]

private theorem perturb [IsIntegrallyClosedIn B L] (u : L →+* T) (G : Subring T)
    (pull : ∀ x, u x ∈ G → x ∈ (algebraMap B L).range)
    (close : ∀ y ∈ G, ∀ z : T, ∃ a : B, (u (algebraMap B L a) - y) * z ∈ G)
    (x : L) (hx : IsIntegral G (u x)) : x ∈ (algebraMap B L).range := by
  obtain ⟨n, c, hc, he⟩ := isIntegral_iff_exists_pow_add_sum_mul_eq_zero.mp hx
  choose! d hd using fun i (h : i < n + 1) => close (c i) (hc i h) (u x ^ i)
  let e := x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap B L (d i) * x ^ i
  have eq : u e = ∑ i ∈ Finset.range (n + 1), (u (algebraMap B L (d i)) - c i) * u x ^ i := by
    simp only [e, map_add, map_pow, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib]
    rw [eq_neg_of_add_eq_zero_left he, sub_eq_add_neg, add_comm]
  obtain ⟨a, ha⟩ := pull e (eq.symm ▸ G.sum_mem fun i hi => hd i (Finset.mem_range.mp hi))
  apply (IsIntegrallyClosedIn.isIntegral_iff (R := B)).mp
  refine isIntegral_iff_exists_pow_add_sum_smul_eq_zero.mpr
    ⟨n, fun i => Nat.casesOn i (d 0 - a) fun j => d (j + 1), ?_⟩
  rw [Finset.sum_range_succ']
  change x ^ (n + 1) + ((∑ i ∈ Finset.range n, d (i + 1) • x ^ (i + 1)) + (d 0 - a) • x ^ 0) = 0
  simp only [Algebra.smul_def, map_sub, ha, e, Finset.sum_range_succ', pow_zero, mul_one]
  ring

local notation "C" => PComp(p, B)
local notation "j" => algebraMap B PComp(p, B)
local notation "k" => algebraMap PComp(p, B) (GenericRing p PComp(p, B))
local notation "v" => localMap p (GenericRing p B) (GenericRing p PComp(p, B)) (algebraMap B PComp(p, B))

private theorem pull_range (hB : (p : B) ∈ B⁰) (x : D B) (hx : v x ∈ (k).range) :
    x ∈ (algebraMap B (D B)).range := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : B) x
  have h := congrArg v ha
  rw [map_mul, ← hb, map_pow, localMap_apply, localMap_apply, map_natCast j,
    ← map_pow, ← map_mul, (away_injective (D C) (completion_regular hB)).eq_iff] at h
  obtain ⟨w, hw⟩ := (KummerTorus.dvd_iff p n a).mp (by rw [← h]; exact dvd_mul_left _ _)
  refine ⟨w, ((IsLocalization.Away.algebraMap_isUnit (S := D B) (p : B)).pow n).mul_left_inj.mp ?_⟩
  rw [ha, hw, map_mul, map_pow, mul_comm]

private theorem close_range (y : D C) (hy : y ∈ (k).range) (z : D C) :
    ∃ a : B, (v (algebraMap B (D B) a) - y) * z ∈ (k).range := by
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj (p : C) z
  obtain ⟨a, t, ht⟩ := KummerTorus.approx p n b
  refine ⟨a, -(t * w), ?_⟩
  rw [localMap_apply, ← map_sub, ← neg_sub, ht, map_neg, map_neg, map_mul, map_mul, map_pow, ← hw]
  ring

/-- Integral closedness of `B` in `B[1/p]` is inherited by the `p`-completion. -/
theorem closed_completion (hB : (p : B) ∈ B⁰) [IsIntegrallyClosedIn B (D B)] :
    IsIntegrallyClosedIn C (D C) := by
  refine ⟨away_injective (D C) (completion_regular hB), fun {x} => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (p : C) x
    obtain ⟨a, t, ht⟩ := KummerTorus.approx p n b
    let l := ((IsLocalization.Away.algebraMap_isUnit (S := D B) (p : B)).pow n).unit
    let y := algebraMap B (D B) a * (↑l⁻¹ : D B)
    have hy : y * algebraMap B (D B) (p : B) ^ n = algebraMap B (D B) a := by
      change _ * (l : D B) = _
      rw [show y = algebraMap B (D B) a * (↑l⁻¹ : D B) from rfl, mul_assoc, Units.inv_mul, mul_one]
    have hy' : v y = x - k t := by
      apply ((IsLocalization.Away.algebraMap_isUnit (S := D C) (p : C)).pow n).mul_left_inj.mp
      have e := congrArg v hy
      rw [map_mul, map_pow, localMap_apply, localMap_apply, map_natCast j] at e
      rw [e, sub_mul, hb, mul_comm (k t), ← map_pow, ← map_mul, ← map_sub]
      exact congrArg k (by rw [← ht, sub_sub_cancel])
    have hx' : IsIntegral (k).range x :=
      hx.map_of_comp_eq (k).rangeRestrict (RingHom.id _) (RingHom.ext fun _ => rfl)
    have h := perturb v (k).range (pull_range p hB) (close_range p) y
    rw [hy'] at h
    obtain ⟨d, hd⟩ := h (hx'.sub (isIntegral_algebraMap (x := (⟨k t, t, rfl⟩ : (k).range))))
    refine ⟨j d + t, ?_⟩
    rw [map_add, ← localMap_apply p (D B) (D C) j, hd, hy', sub_add_cancel]
  · rintro ⟨a, rfl⟩
    exact isIntegral_algebraMap

end Completion

end General

section Rings

variable {p : ℕ} [Fact p.Prime] {A D R T : Type} [CommRing A] [CommRing D] [CommRing R] [CommRing T]

/-- An étale chart over an integrally closed ring is integrally closed in its generic fibre. -/
theorem chart_closed (f : D →+* A) (g : D →+* R) (hg : g.Etale) (hA : (p : A) ∈ A⁰)
    [IsIntegrallyClosedIn A (GenericRing p A)] :
    IsIntegrallyClosedIn (ChartRing p f g) (GenericRing p (ChartRing p f g)) := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Algebra.Etale D R := hg
  have he : (algebraMap A (A ⊗[D] R)).Etale := RingHom.etale_algebraMap.mpr inferInstance
  have := closed_etale p hA _ he
  exact closed_completion p (etale_regular _ he hA)

/-- The completed localization of an integrally closed ring is integrally closed in its generic
fibre. The element `f` is arbitrary. -/
theorem away_closed (f : T) (hT : (p : T) ∈ T⁰) [IsIntegrallyClosedIn T (GenericRing p T)] :
    IsIntegrallyClosedIn (AwayRing p f) (GenericRing p (AwayRing p f)) := by
  have he : (algebraMap T (Localization.Away f)).Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway f)
  have := closed_etale p hT _ he
  exact closed_completion p (etale_regular _ he hT)

end Rings

section Tower

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "X" n:max => Stage(q, c, d, g, n)
local notation "U" => Limit(q, c, d, g)

/-- Paper: BMS Lemma 5.5. The finite levels of the Kummer tower are integrally closed in their
generic fibres. -/
theorem stage_closed (hg : g.Etale) (n : ℕ) : IsIntegrallyClosedIn (X n) (GenericRing q (X n)) :=
  have := (cycloGauss c d (stage q d n)).2.2
  chart_closed _ _ hg (regular _ (prime_norm c).1)

/-- Paper: BMS Lemma 5.5. The completed limit of the Kummer tower is integrally closed in its
generic fibre. -/
theorem limit_closed (hg : g.Etale) : IsIntegrallyClosedIn U (GenericRing q U) :=
  have := (cycloGauss c d (lattice q d)).2.2
  chart_closed _ _ hg (regular _ (prime_norm c).1)

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] R)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The localized levels are
integrally closed in their generic fibres, for every `f` in `𝒪_C ⊗ R`. -/
theorem localStage_closed (hg : g.Etale) (n : ℕ) :
    IsIntegrallyClosedIn (LocalStage c d g f n) (GenericRing q (LocalStage c d g f n)) :=
  have := stage_closed c d g hg n
  away_closed _ (stageRegular c d g hg n)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The localized limit is
integrally closed in its generic fibre, for every `f` in `𝒪_C ⊗ R`. -/
theorem localLimit_closed (hg : g.Etale) :
    IsIntegrallyClosedIn (LocalLimit c d g f) (GenericRing q (LocalLimit c d g f)) :=
  have := limit_closed c d g hg
  away_closed _ (limitRegular c d g hg)

/-- The plus ring of the generic fibre of a localized level is the image of the level. -/
theorem localStage_plus (hg : g.Etale) (n : ℕ) :
    (GenericRing.pair q (LocalStage c d g f n)).plus =
    (algebraMap (LocalStage c d g f n) (GenericRing q (LocalStage c d g f n))).range :=
  have := localStage_closed c d g f hg n
  pair_plus_eq q

/-- The plus ring of the generic fibre of the localized limit is the image of the limit. -/
theorem localLimit_plus (hg : g.Etale) : (GenericRing.pair q (LocalLimit c d g f)).plus =
    (algebraMap (LocalLimit c d g f) (GenericRing q (LocalLimit c d g f))).range :=
  have := localLimit_closed c d g f hg
  pair_plus_eq q

end Tower

end Masullo.Foundations.PrismaticSite.LocalizedTower
