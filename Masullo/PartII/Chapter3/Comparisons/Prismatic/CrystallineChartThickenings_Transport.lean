module

public import StacksFrontier.AlgebraicGeometry.Crystalline.FiniteLevelBase
public import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.Construction

/-!
# Divided powers on the full kernel at finite precision

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `(D, K, δ)` be a divided power ring and let `ω` be a map to a divided power ring `(E, J, ε)`
with `p ∈ J`. Assume that `ω` is an isomorphism modulo `pᵐ` and that the inverse image of `J` is
`K + pD`. Then the image of `K + pD` in `D/pᵐ` has divided powers. They extend those of `K`, and
they correspond to those of `E/pᵐ`.

Maps out of a quotient with such divided powers can be tested on `K` and on the multiples of `p`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open Crystalline

universe u

section Levels

variable {E : Type u} [CommRing E] {J : Ideal E} (ε : DividedPowers J) (p : ℕ)

/-- If `p ∈ J` has divided powers divisible by `p`, all positive powers of `p` are divided power
levels. -/
theorem level_succ (hp : (p : E) ∈ J) (h : ∀ k : ℕ, k ≠ 0 → ε.dpow k (p : E) ∈ Ideal.span {(p : E)})
    (n : ℕ) : IsPAdicLevel J ε p (n+1) := by
  have h₁ : Ideal.span {(p : E)} ≤ J := (Ideal.span_singleton_le_iff_mem _).mpr hp
  have h₂ : Ideal.span {(p : E)} ^ (n+1) ≤ J := (Ideal.pow_le_self (by omega)).trans h₁
  refine ⟨h₂, h₂, ?_⟩
  intro k hk x hx
  change x ∈ Ideal.span {(p : E)} ^ (n+1) at hx
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_succ] at hx
  obtain ⟨a, rfl⟩ := hx
  have e : (p : E) ^ n * (p : E) * a = ((p : E) ^ n * a) * (p : E) := by ring
  rw [e, ε.dpow_mul hp]
  change _ ∈ Ideal.span {(p : E)} ^ (n+1)
  rw [pow_succ]
  refine Ideal.mul_mem_mul ?_ (h k hk)
  rw [mul_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) k (Nat.pos_of_ne_zero hk))

end Levels

section Lift

variable {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] {i : K →+* B} {J : Ideal B}

/-- The universal property of a divided power envelope, for homomorphisms on the presenting
ring. -/
theorem envelope_lift_exists {hJ : K.ideal.map i ≤ J} (Q : DividedPowerEnvelope K i J hJ)
    (T : DividedPowerRing.{u})
    (b : B →+* T) (hb : J.map b ≤ T.ideal)
    (ha : K.dividedPowers.IsDPMorphism T.dividedPowers (b.comp i)) :
    ∃ g : Q.object →+* T, Q.object.dividedPowers.IsDPMorphism T.dividedPowers g ∧
      g.comp Q.algebraMap.toRingHom = b := by
  let a := DividedPowers.DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom i hJ) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (Q.homEquiv T a).symm t
  refine ⟨q.val.toRingHom, q.val.isDPMorphism, ?_⟩
  have h := congrArg Subtype.val ((Q.homEquiv T a).apply_symm_apply t)
  rw [Q.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

end Lift

section Transport

variable {D E : Type u} [CommRing D] [CommRing E] (K : Ideal D) (p m : ℕ)

/-- The image of `K + pD` in `D/pᵐ`. -/
@[expose] def fullIdeal : Ideal (D ⧸ Ideal.span {(p : D)} ^ m) :=
  (K ⊔ Ideal.span {(p : D)}).map (Ideal.Quotient.mk (Ideal.span {(p : D)} ^ m))

/-- The generators of the full ideal: the classes of `K` and the multiples of `p`. -/
theorem fullIdeal_eq_span : fullIdeal K p m =
    Ideal.span (Ideal.Quotient.mk (Ideal.span {(p : D)} ^ m) '' (K : Set D) ∪
      {(p : D ⧸ Ideal.span {(p : D)} ^ m)}) := by
  rw [fullIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_union]
  rfl

theorem mk_mem_fullIdeal {x : D} (hx : x ∈ K) :
    Ideal.Quotient.mk (Ideal.span {(p : D)} ^ m) x ∈ fullIdeal K p m :=
  Ideal.mem_map_of_mem _ (Ideal.mem_sup_left hx)

theorem natCast_mem_fullIdeal : (p : D ⧸ Ideal.span {(p : D)} ^ m) ∈ fullIdeal K p m := by
  have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {(p : D)} ^ m))
    (Ideal.mem_sup_right (S := K) (Ideal.mem_span_singleton_self (p : D)))
  rwa [map_natCast] at h

variable {K p m}

/-- Membership in the full ideal is tested on any representative, for positive precision. -/
theorem mk_mem_fullIdeal_iff (hm : m ≠ 0) {x : D} :
    Ideal.Quotient.mk (Ideal.span {(p : D)} ^ m) x ∈ fullIdeal K p m ↔
      x ∈ K ⊔ Ideal.span {(p : D)} := by
  have h : Ideal.span {(p : D)} ^ m ≤ K ⊔ Ideal.span {(p : D)} :=
    (Ideal.pow_le_self hm).trans le_sup_right
  rw [fullIdeal, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr h]

variable (δ : DividedPowers K) {J : Ideal E} (ε : DividedPowers J) (ω : D →+* E)

/-- Transport of divided powers from `E/pᵐ` to the full ideal of `D/pᵐ`. -/
theorem fullPowers_exists (hω : δ.IsDPMorphism ε ω) (hl : IsPAdicLevel J ε p m)
    (hp : (p : E) ∈ J) (hc : J.comap ω ≤ K ⊔ Ideal.span {(p : D)})
    (h : Ideal.span {(p : D)} ^ m ≤ (Ideal.span {(p : E)} ^ m).comap ω)
    (hb : Function.Bijective (Ideal.quotientMap (Ideal.span {(p : E)} ^ m) ω h)) :
    ∃ β : DividedPowers (fullIdeal K p m),
      (∀ (k : ℕ) (x : D), x ∈ K → β.dpow k (Ideal.Quotient.mk _ x) =
        Ideal.Quotient.mk _ (δ.dpow k x)) ∧
      β.IsDPMorphism (DividedPowers.quotientDividedPowers J ε p m hl.1 hl.2)
        (Ideal.quotientMap (Ideal.span {(p : E)} ^ m) ω h) := by
  let t := Ideal.quotientMap (Ideal.span {(p : E)} ^ m) ω h
  let e := RingEquiv.ofBijective t hb
  let J' := J.map (Ideal.Quotient.mk (Ideal.span {(p : E)} ^ m))
  let κ := DividedPowers.quotientDividedPowers J ε p m hl.1 hl.2
  have hK (x : D) (hx : x ∈ K) : ω x ∈ J := hω.ideal_comp (Ideal.mem_map_of_mem _ hx)
  have hle : (fullIdeal K p m).map t ≤ J' := by
    rw [fullIdeal, Ideal.map_map, Ideal.map_le_iff_le_comap, sup_le_iff]
    refine ⟨fun x hx => Ideal.mem_map_of_mem _ (hK x hx), ?_⟩
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {(p : E)} ^ m)) hp
    rwa [map_natCast] at this
  have hge : J' ≤ (fullIdeal K p m).map t := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
    obtain ⟨z, hz⟩ := hb.2 (Ideal.Quotient.mk _ j)
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hd : ω d - j ∈ Ideal.span {(p : E)} ^ m := Ideal.Quotient.eq.mp hz
    have hd' : ω d ∈ J := by
      have := J.add_mem (hl.1 hd) hj
      rwa [sub_add_cancel] at this
    rw [← hz]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (hc hd'))
  have hs : J'.map e.symm = fullIdeal K p m := by
    refine (Ideal.map_symm e).trans (le_antisymm (fun z hz => ?_)
      (Ideal.map_le_iff_le_comap.mp hle))
    obtain ⟨w, hw, hwz⟩ := (Ideal.mem_map_iff_of_surjective t hb.2).mp (hge hz)
    exact hb.1 hwz ▸ hw
  let β : DividedPowers (fullIdeal K p m) := DividedPowers.ofRingEquiv hs κ
  have hβ (k : ℕ) (z : D ⧸ Ideal.span {(p : D)} ^ m) : β.dpow k z = e.symm (κ.dpow k (e z)) := rfl
  refine ⟨β, fun k x hx => ?_, hle, fun {k} z _ => ?_⟩
  · rw [hβ]
    refine e.symm_apply_eq.mpr ?_
    refine (quotientDividedPowers_dpow_mk J ε p hl k (hK x hx)).trans ?_
    exact congrArg (Ideal.Quotient.mk _) (hω.dpow_comp x hx)
  · rw [hβ]
    exact (e.apply_symm_apply _).symm

/-- Divided powers on the full ideal are determined by their values on `K` and at `p`. -/
theorem fullPowers_ext {β β' : DividedPowers (fullIdeal K p m)}
    (h : ∀ (k : ℕ) (x : D), x ∈ K → β.dpow k (Ideal.Quotient.mk _ x) =
      β'.dpow k (Ideal.Quotient.mk _ x))
    (hp : ∀ k : ℕ, β.dpow k (p : D ⧸ Ideal.span {(p : D)} ^ m) = β'.dpow k p) : β = β' := by
  refine (DividedPowers.dpow_eq_from_gens β β' (fullIdeal_eq_span K p m) ?_).symm
  rintro k _ (⟨x, hx, rfl⟩ | rfl)
  · exact h k x hx
  · exact hp k

/-- A homomorphism out of `D/pᵐ` respects the divided powers of the full ideal if it does so on
`K` and at `p`. -/
theorem fullPowers_isDPMorphism {T : Type u} [CommRing T] {L : Ideal T}
    (β : DividedPowers (fullIdeal K p m)) (τ : DividedPowers L)
    (g : D ⧸ Ideal.span {(p : D)} ^ m →+* T)
    (hL : ∀ x ∈ K, g (Ideal.Quotient.mk _ x) ∈ L) (hp : (p : T) ∈ L)
    (h : ∀ (k : ℕ) (x : D), x ∈ K → g (β.dpow k (Ideal.Quotient.mk _ x)) =
      τ.dpow k (g (Ideal.Quotient.mk _ x)))
    (hp' : ∀ k : ℕ, g (β.dpow k p) = τ.dpow k (p : T)) : β.IsDPMorphism τ g := by
  refine DividedPowers.IsDPMorphism.on_span β τ (fullIdeal_eq_span K p m) ?_ ?_
  · rintro _ (⟨x, hx, rfl⟩ | rfl)
    · exact hL x hx
    · rwa [map_natCast]
  · rintro k _ (⟨x, hx, rfl⟩ | rfl)
    · exact h k x hx
    · rw [map_natCast]
      exact hp' k

end Transport

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
