module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedWeights_Ring
import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-!
# Coverings of completed localizations modulo an open ideal

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §9.2 and Proposition 9.14. Let `k` be a ring
with a finitely generated ideal `I`, and let `M` be a `k`-algebra. For `x` in `M` the ring
`LiftAway I x` is the `I`-completion of `M[1/x]`. Let `K` be an ideal of `k` which contains a power
of `I`. Modulo `K` the completion disappears, and `LiftAway I x` becomes the localization of `M/K`
at `x`.

* `liftAway_fraction_pow`: elements are fractions modulo every power of `I`.
* `liftAway_scalar_mem`: an element of `M` which vanishes in `LiftAway I x` modulo `K` is killed
  modulo `K` by a power of `x`.
* `liftAway_kill`: the same for the restriction from `LiftAway I x` to `LiftAway I v`.
* `liftAway_cover`: if `v` and `w` generate the unit ideal of `LiftAway I x`, then restriction to
  the pair `v`, `w` is injective modulo `K`.
* `coprime_of_residue`: the condition on `v` and `w` can be tested modulo `I`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open Ideal TauCeti AOmega

section Fraction

variable {k M : Type} [CommRing k] [CommRing M] [Algebra k M] {I : Ideal k} {x : M}

private theorem mul_mem_top {C : Type} [CommRing C] [Algebra k C] {K : Ideal k} (a : C) {b : C}
    (h : b ∈ K • (⊤ : Submodule k C)) : a * b ∈ K • (⊤ : Submodule k C) := by
  rw [Ideal.smul_top_eq_map] at h ⊢
  exact Ideal.mul_mem_left _ a h

private theorem map_mem_top {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C']
    {K : Ideal k} (u : C →ₐ[k] C') {b : C} (h : b ∈ K • (⊤ : Submodule k C)) :
    u b ∈ K • (⊤ : Submodule k C') :=
  Submodule.smul_top_le_comap_smul_top K u.toLinearMap h

/-- Elements of the completed localization are fractions modulo every power of `I`. -/
theorem liftAway_fraction_pow (fg : I.FG) (m : ℕ) (y : LiftAway I x) : ∃ (n : ℕ) (a : M),
    y * toLiftAway I x x ^ n - toLiftAway I x a ∈ I ^ m • (⊤ : Submodule k (LiftAway I x)) := by
  induction m generalizing y with
  | zero => exact ⟨0, 0, by rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; trivial⟩
  | succ m ih =>
    have key (w : LiftAway I x) (hw : w ∈ I • (⊤ : Submodule k (LiftAway I x))) :
        ∃ (n : ℕ) (a : M), w * toLiftAway I x x ^ n - toLiftAway I x a ∈
          I ^ (m + 1) • (⊤ : Submodule k (LiftAway I x)) := by
      refine Submodule.smul_induction_on hw (fun r hr w _ => ?_) fun w w' h h' => ?_
      · obtain ⟨n, a, ha⟩ := ih w
        refine ⟨n, r • a, ?_⟩
        rw [map_smul, smul_mul_assoc, ← smul_sub, pow_succ', Submodule.mul_smul]
        exact Submodule.smul_mem_smul hr ha
      · obtain ⟨n, a, ha⟩ := h
        obtain ⟨n', a', ha'⟩ := h'
        refine ⟨n + n', a * x ^ n' + a' * x ^ n, ?_⟩
        have e : (w + w') * toLiftAway I x x ^ (n + n') -
            toLiftAway I x (a * x ^ n' + a' * x ^ n) =
              toLiftAway I x x ^ n' * (w * toLiftAway I x x ^ n - toLiftAway I x a) +
              toLiftAway I x x ^ n * (w' * toLiftAway I x x ^ n' - toLiftAway I x a') := by
          simp only [map_add, map_mul, map_pow]
          ring
        rw [e]
        exact Submodule.add_mem _ (mul_mem_top _ ha) (mul_mem_top _ ha')
    obtain ⟨n, a, ha⟩ := liftAway_fraction fg y
    obtain ⟨n', a', ha'⟩ := key _ ha
    refine ⟨n + n', a * x ^ n' + a', ?_⟩
    have e : y * toLiftAway I x x ^ (n + n') - toLiftAway I x (a * x ^ n' + a') =
        (y * toLiftAway I x x ^ n - toLiftAway I x a) * toLiftAway I x x ^ n' -
          toLiftAway I x a' := by
      simp only [map_add, map_mul, map_pow]
      ring
    rwa [e]

end Fraction

section Localization

variable {k M : Type} [CommRing k] [CommRing M] [Algebra k M] {I : Ideal k} {x : M}
  {K : Ideal k} {m : ℕ}

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. Let `K` contain a power of
`I`. An element of `M` which vanishes modulo `K` in the completed localization at `x` is killed by a
power of `x` modulo `K`. -/
theorem liftAway_scalar_mem (hK : I ^ m ≤ K) {a : M}
    (h : toLiftAway I x a ∈ K • (⊤ : Submodule k (LiftAway I x))) :
    ∃ n : ℕ, x ^ n * a ∈ K • (⊤ : Submodule k M) := by
  let D := M ⧸ K.map (algebraMap k M)
  let r : M →ₐ[k] D := Ideal.Quotient.mkₐ k (K.map (algebraMap k M))
  let C := Localization.Away (r x)
  let l : D →ₐ[k] C := IsScalarTower.toAlgHom k D C
  have hD : K • (⊤ : Submodule k C) = ⊥ := by
    rw [Ideal.smul_top_eq_map, eq_bot_iff]
    change K.map (algebraMap k C) ≤ ⊥
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, Ideal.mem_bot, ← AlgHom.commutes (l.comp r)]
    have : r (algebraMap k M b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hb)
    rw [AlgHom.comp_apply, this, map_zero]
  have hC : IsAdicComplete I C := isAdicComplete_of_pow_smul_eq_bot (k := m)
    (eq_bot_iff.mpr ((Submodule.smul_mono_left hK).trans hD.le))
  have hu : IsUnit ((l.comp r) x) := IsLocalization.Away.algebraMap_isUnit (S := C) (r x)
  have h₁ := map_mem_top (liftAwayDescAlg (I := I) (l.comp r) hu) h
  rw [liftAwayDescAlg_apply, hD, Submodule.mem_bot] at h₁
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (.powers (r x)) C (r a)).mp h₁
  refine ⟨n, ?_⟩
  rw [Ideal.smul_top_eq_map]
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  change r (x ^ n * a) = 0
  rw [map_mul, map_pow]
  exact hn

variable {v w : M}

/-- Let `K` contain a power of `I`. An element which vanishes modulo `K` after restriction from the
completed localization at `x` to the one at `v` is killed by a power of `v` modulo `K`. -/
theorem liftAway_kill (fg : I.FG) (hK : I ^ m ≤ K) (u : LiftAway I x →ₐ[k] LiftAway I v)
    (hu : ∀ y, u (toLiftAway I x y) = toLiftAway I v y) {y : LiftAway I x}
    (h : u y ∈ K • (⊤ : Submodule k (LiftAway I v))) :
    ∃ n : ℕ, toLiftAway I x v ^ n * y ∈ K • (⊤ : Submodule k (LiftAway I x)) := by
  obtain ⟨n, a, ha⟩ := liftAway_fraction_pow fg m y
  replace ha := Submodule.smul_mono_left hK ha
  have h₁ : toLiftAway I v a ∈ K • (⊤ : Submodule k (LiftAway I v)) := by
    have e : toLiftAway I v a = toLiftAway I v x ^ n * u y -
        u (y * toLiftAway I x x ^ n - toLiftAway I x a) := by
      rw [map_sub, map_mul, map_pow, hu, hu]
      ring
    rw [e]
    exact Submodule.sub_mem _ (mul_mem_top _ h) (map_mem_top u ha)
  obtain ⟨j, hj⟩ := liftAway_scalar_mem hK h₁
  replace hj := map_mem_top (toLiftAway I x) hj
  obtain ⟨z, hz⟩ := (toLiftAway_unit I x).exists_right_inv
  refine ⟨j, ?_⟩
  have hn : toLiftAway I x x ^ n * z ^ n = 1 := by rw [← mul_pow, hz, one_pow]
  have e : toLiftAway I x v ^ j * y =
      toLiftAway I x v ^ j * z ^ n * (y * toLiftAway I x x ^ n - toLiftAway I x a) +
        z ^ n * toLiftAway I x (v ^ j * a) := by
    rw [map_mul, map_pow]
    linear_combination (-(toLiftAway I x v ^ j * y)) * hn
  rw [e]
  exact Submodule.add_mem _ (mul_mem_top _ ha) (mul_mem_top _ hj)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. Let `K` contain a power of
`I`, and let `v` and `w` generate the unit ideal of the completed localization at `x`. An element
which vanishes modulo `K` over `v` and over `w` vanishes modulo `K`. -/
theorem liftAway_cover (fg : I.FG) (hK : I ^ m ≤ K) (u : LiftAway I x →ₐ[k] LiftAway I v)
    (hu : ∀ y, u (toLiftAway I x y) = toLiftAway I v y) (u' : LiftAway I x →ₐ[k] LiftAway I w)
    (hu' : ∀ y, u' (toLiftAway I x y) = toLiftAway I w y)
    (hc : IsCoprime (toLiftAway I x v) (toLiftAway I x w)) {y : LiftAway I x}
    (h : u y ∈ K • (⊤ : Submodule k (LiftAway I v)))
    (h' : u' y ∈ K • (⊤ : Submodule k (LiftAway I w))) :
    y ∈ K • (⊤ : Submodule k (LiftAway I x)) := by
  obtain ⟨n, hn⟩ := liftAway_kill fg hK u hu h
  obtain ⟨n', hn'⟩ := liftAway_kill fg hK u' hu' h'
  obtain ⟨a, b, hab⟩ := hc.pow (m := n) (n := n')
  have e : y = a * (toLiftAway I x v ^ n * y) + b * (toLiftAway I x w ^ n' * y) := by
    linear_combination (-y) * hab
  rw [e]
  exact Submodule.add_mem _ (mul_mem_top _ hn) (mul_mem_top _ hn')

end Localization

section Residue

variable {k C D : Type} [CommRing k] [CommRing C] [Algebra k C] [CommRing D] {I : Ideal k}

/-- Two elements of a complete algebra generate the unit ideal if they do so in the reduction
modulo `I`. -/
theorem coprime_of_residue [IsAdicComplete I C] (r : C →+* D) (hr : Function.Surjective r)
    (kr : ∀ y, r y = 0 → y ∈ I • (⊤ : Submodule k C)) {v w : C} (h : IsCoprime (r v) (r w)) :
    IsCoprime v w := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨a, rfl⟩ := hr a
  obtain ⟨b, rfl⟩ := hr b
  have hu : IsUnit (a * v + b * w) := unit_of_residue (I := I) r hr kr (by
    rw [map_add, map_mul, map_mul, hab]
    exact isUnit_one)
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  exact ⟨a * z, b * z, by linear_combination hz⟩

end Residue

end Masullo.Foundations.PrismaticSite.LocalizedWeights
