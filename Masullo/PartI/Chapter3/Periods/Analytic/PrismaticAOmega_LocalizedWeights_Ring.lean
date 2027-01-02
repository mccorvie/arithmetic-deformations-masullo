module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Reduction
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Completed localizations over a base with a finitely generated ideal

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §9.2, pp. 70–72. Let `k` be a
ring with a finitely generated ideal `I`, for example `𝔸_inf` with `(p, ξ)`, and let `M` be a
`k`-algebra with an element `x`. We study the `I`-completion `LiftAway I x` of `M[1/x]`.

* `liftAwayDesc`, `liftAway_ext` are the universal property for maps to complete rings.
* `liftAway_fraction` describes elements modulo `I` as fractions.
* `residue_surjective`, `residue_kernel` compute the reduction modulo `I` from that of `M`.
* `liftAway_unit_of_residue` detects units on the reduction.
* `liftAway_congr` extends a congruence modulo an element of `k` from `M` to the completed
  localization.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open Ideal TauCeti AOmega

section Basic

variable {k M : Type} [CommRing k] [CommRing M] [Algebra k M] (I : Ideal k) (x : M)

/-- The `I`-completion of `M[1/x]`. -/
@[expose] def LiftAway : Type :=
  AdicCompletion (I.map (algebraMap k (Localization.Away x))) (Localization.Away x)

instance liftAwayCommRing : CommRing (LiftAway I x) :=
  inferInstanceAs (CommRing (AdicCompletion (I.map (algebraMap k (Localization.Away x))) _))

instance liftAwayAlgebra : Algebra k (LiftAway I x) :=
  inferInstanceAs (Algebra k (AdicCompletion (I.map (algebraMap k (Localization.Away x))) _))

/-- The map from the localization to its completion. -/
private def fromAway : Localization.Away x →+* LiftAway I x :=
  algebraMap (Localization.Away x)
    (AdicCompletion (I.map (algebraMap k (Localization.Away x))) (Localization.Away x))

private theorem fromAway_algebraMap (a : k) :
    fromAway I x (algebraMap k (Localization.Away x) a) = algebraMap k (LiftAway I x) a :=
  (IsScalarTower.algebraMap_apply k (Localization.Away x)
    (AdicCompletion (I.map (algebraMap k (Localization.Away x))) (Localization.Away x)) a).symm

/-- The canonical map to the completed localization. -/
def toLiftAway : M →ₐ[k] LiftAway I x :=
  { (fromAway I x).comp (algebraMap M (Localization.Away x)) with
    commutes' := fun a => by
      change fromAway I x (algebraMap M (Localization.Away x) (algebraMap k M a)) = _
      rw [← IsScalarTower.algebraMap_apply, fromAway_algebraMap] }

private theorem toLiftAway_eq (y : M) :
    toLiftAway I x y = fromAway I x (algebraMap M (Localization.Away x) y) := by rfl

theorem toLiftAway_unit : IsUnit (toLiftAway I x x) :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x) x).map (fromAway I x)

variable {I}

theorem liftAway_complete (fg : I.FG) : IsAdicComplete I (LiftAway I x) := by
  exact (IsAdicComplete.map_algebraMap_iff (S := Localization.Away x) I
    (AdicCompletion (I.map (algebraMap k (Localization.Away x))) (Localization.Away x))).mp
      (AdicCompletion.isAdicComplete (fg.map _))

variable {x} {C : Type} [CommRing C] {J : Ideal C}

private theorem descIdeal (u : M →+* C) (hu : IsUnit (u x))
    (hJ : I.map (u.comp (algebraMap k M)) ≤ J) :
    (I.map (algebraMap k (Localization.Away x))).map
      (IsLocalization.Away.lift (S := Localization.Away x) x hu) ≤ J := by
  rw [Ideal.map_map]
  refine le_of_eq_of_le (congrArg (fun v => I.map v) (RingHom.ext fun a => ?_)) hJ
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply k M (Localization.Away x),
    IsLocalization.Away.lift_eq, RingHom.comp_apply]

/-- A ring map to a complete ring which makes `x` invertible extends to the completed
localization. -/
def liftAwayDesc [IsAdicComplete J C] (u : M →+* C) (hu : IsUnit (u x))
    (hJ : I.map (u.comp (algebraMap k M)) ≤ J) : LiftAway I x →+* C :=
  AdicCompletion.liftOfComplete (J := J)
    (IsLocalization.Away.lift (S := Localization.Away x) x hu) (descIdeal u hu hJ)

theorem liftAwayDesc_apply [IsAdicComplete J C] (u : M →+* C) (hu : IsUnit (u x))
    (hJ : I.map (u.comp (algebraMap k M)) ≤ J) (y : M) :
    liftAwayDesc u hu hJ (toLiftAway I x y) = u y :=
  (AdicCompletion.liftOfComplete_algebraMap (J := J) _ (descIdeal u hu hJ) _).trans
    (IsLocalization.Away.lift_eq (S := Localization.Away x) x hu y)

/-- Two maps from the completed localization to a separated ring agree if they agree on `M`. -/
theorem liftAway_ext (fg : I.FG) [IsHausdorff J C] {u v : LiftAway I x →+* C}
    (hJ : I.map (u.comp (algebraMap k (LiftAway I x))) ≤ J)
    (h : ∀ y, u (toLiftAway I x y) = v (toLiftAway I x y)) : u = v := by
  have hc : u.comp (fromAway I x) = v.comp (fromAway I x) :=
    IsLocalization.ringHom_ext (.powers x) (RingHom.ext h)
  have hv : v.comp (algebraMap k (LiftAway I x)) = u.comp (algebraMap k (LiftAway I x)) :=
    RingHom.ext fun a => by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← AlgHom.commutes (toLiftAway I x) a, h]
  have hk (w : LiftAway I x →+* C) (hw : I.map (w.comp (algebraMap k (LiftAway I x))) ≤ J) :
      (I.map (algebraMap k (Localization.Away x))).map (fromAway I x) ≤ J.comap w := by
    rw [Ideal.map_map, ← Ideal.map_le_iff_le_comap, Ideal.map_map]
    refine le_of_eq_of_le (congrArg (fun v => I.map v) (RingHom.ext fun a => ?_)) hw
    exact congrArg w (fromAway_algebraMap I x a)
  exact AdicCompletion.ringHom_ext (J := J) (fg.map _) (hk u hJ) (hk v (hv ▸ hJ)) hc

/-- The ideal condition is automatic for maps of `k`-algebras. -/
theorem ideal_of_algHom [Algebra k C] (u : M →ₐ[k] C) :
    I.map (u.toRingHom.comp (algebraMap k M)) ≤ I.map (algebraMap k C) :=
  (congrArg (fun v => I.map v) (RingHom.ext u.commutes)).le

section Algebra

variable [Algebra k C] [hC : IsAdicComplete I C]

/-- The universal property for complete `k`-algebras. -/
def liftAwayDescAlg (u : M →ₐ[k] C) (hu : IsUnit (u x)) : LiftAway I x →ₐ[k] C :=
  letI : IsAdicComplete (I.map (algebraMap k C)) C :=
    (IsAdicComplete.map_algebraMap_iff (S := C) I C).mpr hC
  { liftAwayDesc (J := I.map (algebraMap k C)) u.toRingHom hu (ideal_of_algHom u) with
    commutes' := fun a => by
      change liftAwayDesc (J := I.map (algebraMap k C)) u.toRingHom hu (ideal_of_algHom u) _ = _
      rw [← AlgHom.commutes (toLiftAway I x) a, liftAwayDesc_apply]
      exact u.commutes a }

theorem liftAwayDescAlg_apply (u : M →ₐ[k] C) (hu : IsUnit (u x)) (y : M) :
    liftAwayDescAlg (I := I) u hu (toLiftAway I x y) = u y :=
  letI : IsAdicComplete (I.map (algebraMap k C)) C :=
    (IsAdicComplete.map_algebraMap_iff (S := C) I C).mpr hC
  liftAwayDesc_apply (J := I.map (algebraMap k C)) u.toRingHom hu (ideal_of_algHom u) y

theorem liftAway_algHom_ext (fg : I.FG) {u v : LiftAway I x →ₐ[k] C}
    (h : ∀ y, u (toLiftAway I x y) = v (toLiftAway I x y)) : u = v := by
  have : IsAdicComplete (I.map (algebraMap k C)) C :=
    (IsAdicComplete.map_algebraMap_iff (S := C) I C).mpr hC
  exact AlgHom.toRingHom_injective
    (liftAway_ext (J := I.map (algebraMap k C)) fg (ideal_of_algHom u) h)

end Algebra

/-- Elements of the completed localization are fractions modulo `I`. -/
theorem liftAway_fraction (fg : I.FG) (y : LiftAway I x) : ∃ (n : ℕ) (a : M),
    y * toLiftAway I x x ^ n - toLiftAway I x a ∈ I • (⊤ : Submodule k (LiftAway I x)) := by
  obtain ⟨z, hz⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (fg.map (algebraMap k (Localization.Away x))) 1 y
  rw [pow_one, Ideal.map_map, ← IsScalarTower.algebraMap_eq] at hz
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj x z
  refine ⟨n, a, ?_⟩
  rw [Ideal.smul_top_eq_map]
  have e : y * toLiftAway I x x ^ n - toLiftAway I x a =
      (y - fromAway I x z) * toLiftAway I x x ^ n := by
    rw [sub_mul, toLiftAway_eq, toLiftAway_eq, ← ha, map_mul, map_pow]
  rw [e]
  exact Ideal.mul_mem_right _ _ hz

end Basic

section Unit

variable {k C D : Type} [CommRing k] [CommRing C] [Algebra k C] [CommRing D] {I : Ideal k}

/-- An element of a complete algebra is a unit if it is a unit in the reduction modulo `I`. -/
theorem unit_of_residue [hC : IsAdicComplete I C] (r : C →+* D) (hr : Function.Surjective r)
    (kr : ∀ y, r y = 0 → y ∈ I • (⊤ : Submodule k C)) {y : C} (h : IsUnit (r y)) : IsUnit y := by
  have : IsAdicComplete (I.map (algebraMap k C)) C :=
    (IsAdicComplete.map_algebraMap_iff (S := C) I C).mpr hC
  obtain ⟨z, hz⟩ := h.exists_right_inv
  obtain ⟨z, rfl⟩ := hr z
  have hm := kr (y * z - 1) (by rw [map_sub, map_mul, hz, map_one, sub_self])
  rw [Ideal.smul_top_eq_map] at hm
  have hj := IsAdicComplete.le_jacobson (I.map (algebraMap k C)) hm
  have hu := Ring.mem_jacobson_iff.mp hj 1
  refine isUnit_of_mul_isUnit_left (y := z) ?_
  convert hu using 1
  ring

end Unit

section Residue

variable {k M D E : Type} [CommRing k] [CommRing M] [Algebra k M] [CommRing D] [CommRing E]
  {I : Ideal k} {x : M}

/-- The reduction of the completed localization is surjective if the target is given by fractions
of the reduction of `M`. -/
theorem residue_surjective {r : M →+* D} (hr : Function.Surjective r) {l : D →+* E}
    (hs : ∀ z, ∃ (n : ℕ) (a : D), z * l (r x) ^ n = l a) {r₁ : LiftAway I x →+* E}
    (h : ∀ y, r₁ (toLiftAway I x y) = l (r y)) : Function.Surjective r₁ := by
  intro z
  obtain ⟨n, a, ha⟩ := hs z
  obtain ⟨a, rfl⟩ := hr a
  obtain ⟨w, hw⟩ := (toLiftAway_unit I x).exists_right_inv
  refine ⟨toLiftAway I x a * w ^ n, ?_⟩
  have hw₁ : l (r x) * r₁ w = 1 := by rw [← h, ← map_mul, hw, map_one]
  rw [map_mul, map_pow, h, ← ha, mul_assoc, ← mul_pow, hw₁, one_pow, mul_one]

/-- Paper: BMS §9.2, pp. 70–72. The reduction modulo `I` of the completed
localization is the localization of the reduction. Here the target `E` is any localization of the
reduction `D` of `M` at the image of `x`. -/
theorem residue_kernel (fg : I.FG) {r : M →+* D}
    (kr : ∀ y, r y = 0 → y ∈ I • (⊤ : Submodule k M)) {l : D →+* E}
    (hz : ∀ a, l a = 0 → ∃ n : ℕ, r x ^ n * a = 0) {r₁ : LiftAway I x →+* E}
    (hI : ∀ y ∈ I • (⊤ : Submodule k (LiftAway I x)), r₁ y = 0)
    (h : ∀ y, r₁ (toLiftAway I x y) = l (r y)) (y : LiftAway I x) :
    r₁ y = 0 ↔ y ∈ I • (⊤ : Submodule k (LiftAway I x)) := by
  refine ⟨fun hy => ?_, hI y⟩
  obtain ⟨n, a, ha⟩ := liftAway_fraction fg y
  have h₁ := hI _ ha
  rw [map_sub, map_mul, hy, zero_mul, zero_sub, neg_eq_zero, h] at h₁
  obtain ⟨m, hm⟩ := hz _ h₁
  have h₂ := kr (x ^ m * a) (by rw [map_mul, map_pow, hm])
  have h₃ : toLiftAway I x (x ^ m * a) ∈ I • (⊤ : Submodule k (LiftAway I x)) :=
    Submodule.smul_top_le_comap_smul_top _ (toLiftAway I x).toLinearMap h₂
  rw [Ideal.smul_top_eq_map] at h₃ ha ⊢
  obtain ⟨w, hw⟩ := (toLiftAway_unit I x).exists_right_inv
  rw [map_mul, map_pow] at h₃
  have e : y = (y * toLiftAway I x x ^ n - toLiftAway I x a) * w ^ n +
      toLiftAway I x x ^ m * toLiftAway I x a * (w ^ m * w ^ n) := by
    have hn : toLiftAway I x x ^ n * w ^ n = 1 := by rw [← mul_pow, hw, one_pow]
    have hk : toLiftAway I x x ^ m * w ^ m = 1 := by rw [← mul_pow, hw, one_pow]
    linear_combination (-y) * hn - toLiftAway I x a * w ^ n * hk
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ h₃)

end Residue

section Congruence

variable {k M C : Type} [CommRing k] [CommRing M] [Algebra k M] [CommRing C] [Algebra k C]
  {I : Ideal k} {x : M}

/-- Two maps of `k`-algebras on a completed localization which are congruent on `M` modulo an
element `a` of `k` are congruent modulo `a`. The element `a` is arbitrary, and no completeness for
`a` is used. -/
theorem liftAway_congr (fg : I.FG) [hC : IsAdicComplete I C] (a : k) (u v : LiftAway I x →ₐ[k] C)
    (h : ∀ y, ∃ z, u (toLiftAway I x y) - v (toLiftAway I x y) = a • z) (y : LiftAway I x) :
    ∃ z, u y - v y = a • z := by
  have := liftAway_complete x fg
  let m : Module.End k C := a • LinearMap.id
  let d := (LinearMap.range m).mkQ.comp (u.toLinearMap - v.toLinearMap)
  have hd (y) : d y = 0 ↔ ∃ z, u y - v y = a • z := by
    change (LinearMap.range m).mkQ (u y - v y) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    exact exists_congr fun _ => eq_comm
  have hk : IsDerivedComplete I C := .of_isAdicComplete
  refine (hd y).mp (FrameLift.dense_zero fg .of_isAdicComplete (hk.quotient_range hk m) d ?_ y)
  intro y
  obtain ⟨n, b, hb⟩ := liftAway_fraction fg y
  obtain ⟨w, hw⟩ := (toLiftAway_unit I x).exists_right_inv
  refine ⟨toLiftAway I x b * w ^ n, ?_, (hd _).mpr ?_⟩
  · rw [Ideal.smul_top_eq_map] at hb ⊢
    have e : y - toLiftAway I x b * w ^ n =
        (y * toLiftAway I x x ^ n - toLiftAway I x b) * w ^ n := by
      have hn : toLiftAway I x x ^ n * w ^ n = 1 := by rw [← mul_pow, hw, one_pow]
      linear_combination (-y) * hn
    rw [e]
    exact Ideal.mul_mem_right _ _ hb
  · obtain ⟨z, hz⟩ := h b
    obtain ⟨s, hs⟩ := h (x ^ n)
    have hu : u (toLiftAway I x (x ^ n)) * u (w ^ n) = 1 := by
      rw [← map_mul, map_pow, ← mul_pow, hw, one_pow, map_one]
    have hv : v (toLiftAway I x (x ^ n)) * v (w ^ n) = 1 := by
      rw [← map_mul, map_pow, ← mul_pow, hw, one_pow, map_one]
    refine ⟨z * u (w ^ n) - v (toLiftAway I x b) * s * u (w ^ n) * v (w ^ n), ?_⟩
    rw [Algebra.smul_def] at hz hs ⊢
    rw [map_mul, map_mul]
    linear_combination u (w ^ n) * hz - v (toLiftAway I x b) * u (w ^ n) * v (w ^ n) * hs +
      v (toLiftAway I x b) * v (w ^ n) * hu - v (toLiftAway I x b) * u (w ^ n) * hv

end Congruence

end Masullo.Foundations.PrismaticSite.LocalizedWeights
