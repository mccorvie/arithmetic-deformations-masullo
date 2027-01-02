module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeChart
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentOrdinary
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentApproximation

/-!
# Laurent tests with mixed perfectoid targets

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.5.
Clearing a power of p gives a common coordinate in the integral presheaf.
Every mixed pair can be used as a target for the three ordinary universal
properties, including when the generic fibre is empty.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity
open TauCeti Huber Perfectoid SharpResidue AnalyticSite AdicSpace
open LaurentApproximation Ordinary LocalizedTower
open scoped nonZeroDivisors Classical

variable {q : ℕ} {R T : Type} [CommRing R] [CommRing T]

/-- Integrality, integrality of the inverse, or both. -/
@[expose] def Ordinary.Side.Holds (k : Side) (D : MixedPair.{0} q) (z : D.carrier) : Prop :=
  match k with
  | .left => z ∈ D.pair.plus
  | .right => ∃ w ∈ D.pair.plus, z * w = 1
  | .meet => z ∈ D.pair.plus ∧ ∃ w ∈ D.pair.plus, z * w = 1

theorem Ordinary.Side.holds_iff (k : Side) {D : MixedPair.{0} q} {z a : D.carrier}
    (h : Approximates D z a) : k.Holds D z ↔ k.Holds D a := by
  cases k with
  | left => exact h.mem_plus_iff
  | right => exact h.inverse_iff
  | meet => exact and_congr h.mem_plus_iff h.inverse_iff

/-- The universal property, evaluated on any mixed target using a numerator x
and a denominator pⁿ. -/
@[expose] def MixedCut (q : ℕ) (x : R) (n : ℕ) (r : R →+* T) (k : Side) : Prop :=
  ∀ (D : MixedPair.{0} q) (f : R →+* D.pair.plus) (z : D.carrier),
    (q : D.carrier) ^ n * z = f x →
    ((∃ g : T →+* D.pair.plus, g.comp r = f) → k.Holds D z) ∧
    (k.Holds D z → ∃! g : T →+* D.pair.plus, g.comp r = f)

section

variable (D : MixedPair.{0} q)
local notation "G" => GenericRing q D.pair.plus

private theorem closedMixed : IsIntegrallyClosedIn D.pair.plus G := by
  have := mixedAway D
  exact (IsLocalization.algEquiv (.powers (q : D.pair.plus)) (G) D.carrier).isIntegrallyClosedIn.mpr
    D.pair.isRingOfIntegralElements.isIntegrallyClosedIn

private theorem regularMixed : (q : D.pair.plus) ∈ (D.pair.plus)⁰ :=
  mem_nonZeroDivisors_of_injective (f := D.pair.plus.subtype) Subtype.val_injective
    (by rw [map_natCast]; exact D.unit.mem_nonZeroDivisors)

private theorem testMixed (k : Side) (v : G) (z : D.carrier)
    (e : G ≃ₐ[D.pair.plus] D.carrier) (he : e v = z) :
    k.Test q D.pair.plus v ↔ k.Holds D z := by
  have ev (x : D.pair.plus) : e (algebraMap D.pair.plus (G) x) = x := e.commutes _
  cases k with
  | left =>
    change (∃ a : D.pair.plus, algebraMap _ (G) a = v) ↔ z ∈ D.pair.plus
    constructor
    · rintro ⟨a, rfl⟩
      rw [ev] at he
      exact he ▸ a.property
    · intro hz
      refine ⟨⟨z, hz⟩, e.injective ?_⟩
      rw [ev, he]
  | right =>
    change (∃ b : D.pair.plus, v * algebraMap _ (G) b = 1) ↔ ∃ w ∈ D.pair.plus, z * w = 1
    constructor
    · rintro ⟨b, hb⟩
      have h := congrArg e hb
      rw [map_mul, ev, he, map_one] at h
      exact ⟨_, b.property, h⟩
    · rintro ⟨w, hw, h⟩
      refine ⟨⟨w, hw⟩, e.injective ?_⟩
      rw [map_mul, ev, he, map_one]
      exact h
  | meet =>
    change (∃ a : D.pair.plusˣ, algebraMap _ (G) (a : D.pair.plus) = v) ↔
      z ∈ D.pair.plus ∧ ∃ w ∈ D.pair.plus, z * w = 1
    constructor
    · rintro ⟨a, rfl⟩
      rw [ev] at he
      subst z
      exact ⟨a.val.property, _, a.inv.property, congrArg Subtype.val a.val_inv⟩
    · rintro ⟨hz, w, hw, h⟩
      have hwz : (⟨z, hz⟩ : D.pair.plus) * ⟨w, hw⟩ = 1 := Subtype.ext h
      refine ⟨⟨_, _, hwz, (mul_comm _ _).trans hwz⟩, e.injective ?_⟩
      rw [ev, he]

end

section

variable {A : TateChart.{0}} {p : Nat.Primes} [Fact p.val.Prime]

local notation "O" => adicPlus.obj (op A.space)

/-- Clear one common power of p on the original ordinary chart. -/
theorem exists_numerator (hp : IsPseudoUniformizer (p.val : A.R)) (h : A.R) :
    ∃ (n : ℕ) (x : O), (p.val : A.R) ^ n * h = (chartPlus A x).val := by
  obtain ⟨n, hn⟩ := hp.isTopologicallyNilpotent.exists_pow_mul h
  obtain ⟨x, hx⟩ := (chartPlus A).surjective
    ⟨_, A.pair.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hn⟩
  exact ⟨n, x, congrArg Subtype.val hx.symm⟩

/-- Translate the ordinary universal property into a mixed pair test. -/
theorem mixedCut_of_universal {h : A.R} {n : ℕ} {x : O}
    (hp : IsPseudoUniformizer (p.val : A.R))
    (hx : (p.val : A.R) ^ n * h = (chartPlus A x).val)
    (a : (O) →+* R) (r : R →+* T) (k : Side)
    (H : ∀ (E : Type) [CommRing E] [IsAdicComplete (Ideal.span {(p.val : E)}) E]
      [IsIntegrallyClosedIn E (GenericRing p.val E)], (p.val : E) ∈ E⁰ →
      Universal r (fun g : R →+* E ↦ k.Test p.val E ((extend hp (g.comp a)).toRingHom h))) :
    MixedCut p.val (a x) n r k := by
  intro D f z hz
  have := mixedAway D
  have := D.pair.isRingOfIntegralElements.isAdicComplete_span_natCast p.val D.nil.out
  have := closedMixed D
  let e := IsLocalization.algEquiv (.powers (p.val : D.pair.plus))
    (GenericRing p.val D.pair.plus) D.carrier
  have Hf := H D.pair.plus (regularMixed D)
  have he : e ((extend hp (f.comp a)).toRingHom h) = z := by
    apply (D.unit.pow n).mul_left_cancel
    rw [← map_natCast e p.val, ← map_pow, ← map_mul, ← map_natCast (extend hp (f.comp a)).toRingHom,
      ← map_pow, ← map_mul, hx, extend_apply, e.commutes]
    rw [map_pow, map_natCast, map_pow, map_natCast]
    exact hz.symm
  have ht := testMixed D k _ z e he
  refine ⟨?_, fun h ↦ Hf.lift f (ht.mpr h)⟩
  rintro ⟨g, rfl⟩
  exact ht.mp (Hf.valid g)

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
