module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentOrdinary_Rational
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Base
import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Period

/-!
# Ordinary Laurent domains and their integral points

Paper: Complete I.3.5.3.1, pp. 102–103. The coordinate is any element
of the generic ring. In particular it need not belong to the plus ring.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.Ordinary

open CategoryTheory CategoryTheory.Limits Opposite TauCeti Huber AdicSpace AnalyticSite
open LocalizedTower ProEtale
open scoped nonZeroDivisors Classical

open ValuationSpectrum
open PreAdicSpace (IsOpenImmersion)

variable {A B : TateChart.{0}} {p : ℕ} {E : Type} [CommRing E]
local notation "O" X:max => adicPlus.obj (op X)
local notation "pull" i:max => CommRingCat.Hom.hom (adicPlus.map (Quiver.Hom.op i))

section

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- The structural morphism supplies the pseudouniformizer on every stage. -/
theorem pseudoOver {q : Nat.Primes} [Fact q.val.Prime] (c : Cyclo q)
    (u : A.space ⟶ (Analytification.ground c.C).space) :
    IsPseudoUniformizer (q.val : A.R) := by
  let φ := ofPairHomEquiv (Analytification.ground c.C).sheaf A.sheaf u
  have h := (Analytification.Period.pseudo c).map φ.continuous_toRingHom
  erw [map_natCast φ.toRingHom q.val] at h
  exact h

end

/-- The two members of a Laurent cover and their intersection. -/
inductive Side
  | left
  | right
  | meet

namespace Side

variable {R : Type} [CommRing R]

/-- Insert 1 on the left as a redundant numerator to generate the unit ideal. -/
@[expose] def nums (k : Side) (h : R) : Finset R :=
  match k with
  | left => {1, h}
  | right => {1}
  | meet => {1, h * h}

@[expose] def den (k : Side) (h : R) : R :=
  match k with
  | left => 1
  | right => h
  | meet => h

/-- The inverse on the right is required to be integral. On the intersection
the element itself is the image of a unit of E. -/
@[expose] def Test (k : Side) (p : ℕ) (E : Type) [CommRing E] (x : GenericRing p E) : Prop :=
  match k with
  | left => ∃ a : E, algebraMap E (GenericRing p E) a = x
  | right => ∃ b : E, x * algebraMap E (GenericRing p E) b = 1
  | meet => ∃ a : Eˣ, algebraMap E (GenericRing p E) (a : E) = x

theorem open_span [TopologicalSpace R] (k : Side) (h : R) :
    IsOpen (Ideal.span (k.nums h : Set R) : Set R) := by
  have h1 : 1 ∈ k.nums h := by cases k <;> simp [nums]
  rw [Ideal.eq_top_iff_one (Ideal.span (k.nums h : Set R)) |>.mpr (Ideal.subset_span h1), Submodule.top_coe]
  exact isOpen_univ

private theorem inverse {D : Type} [CommRing D] (v : E →+* D) (x : D) :
    (∃ hx : IsUnit x, ↑hx.unit⁻¹ ∈ v.range) ↔ ∃ b : E, x * v b = 1 := by
  constructor
  · rintro ⟨hx, b, hb⟩
    exact ⟨b, by rw [hb, hx.mul_val_inv]⟩
  · rintro ⟨b, hb⟩
    have hx : IsUnit x := ⟨⟨x, v b, hb, (mul_comm _ _).trans hb⟩, rfl⟩
    exact ⟨hx, b, hx.mul_left_cancel (hb.trans hx.mul_val_inv.symm)⟩

private theorem unit {D : Type} [CommRing D] (v : E →+* D) (hv : Function.Injective v) (x : D) :
    (∃ hx : IsUnit x, ↑hx.unit⁻¹ ∈ v.range ∧ x ∈ v.range) ↔ ∃ a : Eˣ, v (a : E) = x := by
  constructor
  · rintro ⟨hx, ⟨b, hb⟩, a, ha⟩
    have hab : a * b = 1 := hv (by rw [map_mul, ha, hb, hx.mul_val_inv, map_one])
    exact ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, ha⟩
  · rintro ⟨a, rfl⟩
    have hx := a.isUnit.map v
    refine ⟨hx, ⟨↑a⁻¹, hx.mul_left_cancel ?_⟩, a, rfl⟩
    rw [← map_mul, Units.mul_inv, map_one, hx.mul_val_inv]

theorem fractions [Fact p.Prime] [IsIntegrallyClosedIn E (GenericRing p E)]
    (hr : (p : E) ∈ E⁰) (k : Side) (h : R) (u : R →+* GenericRing p E) :
    Fractions (k.nums h) (k.den h) (GenericRing.pair p E).plus u ↔ k.Test p E (u h) := by
  rw [pair_plus_eq]
  cases k with
  | left =>
    simp only [Fractions, nums, den, Test, map_one, IsUnit.unit_one, inv_one, Units.val_one,
      mul_one, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Subring.one_mem,
      true_and, exists_prop, isUnit_one]
    rfl
  | right =>
    simp only [Fractions, nums, den, Test, Finset.mem_singleton, forall_eq, map_one, one_mul]
    exact inverse _ _
  | meet =>
    simp only [Fractions, nums, den, Test, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      map_one, one_mul, map_mul, mul_assoc, IsUnit.mul_val_inv, mul_one]
    exact unit _ (KummerTorus.away_injective _ hr) _

/-- Underlying open in ordinary chart coordinates. -/
@[expose] def domain (k : Side) (A : TateChart.{0}) (h : A.R) : Set A.space.obj :=
  locus A (k.nums h) (k.den h)

theorem preimage (k : Side) (h : A.R) (i : B.space ⟶ A.space) :
    i.hom.base ⁻¹' k.domain A h = k.domain B (ringMap i h) := by
  let φ := ofPairHomEquiv A.sheaf B.sheaf i
  have e := comapOfPair_base_preimage_spaBasicOpen A.sheaf B.sheaf φ (k.nums h) (k.den h)
  erw [comapOfPair_ofPairHomEquiv A.sheaf B.sheaf i] at e
  refine e.trans ?_
  cases k <;> simp only [domain, locus, nums, den, Finset.image_insert, Finset.image_singleton,
    map_one, map_mul, ringMap, φ] <;> rfl

private theorem memLocus (T : Finset A.R) (s : A.R) (x : A.space.obj) :
    x ∈ locus A T s ↔
      (ofPairHomeomorph A.pair A.sheaf x).val ∈ rationalSubset A.pair.plus T s :=
  mem_spaBasicOpen

theorem meet_domain (h : A.R) :
    meet.domain A h = left.domain A h ∩ right.domain A h := by
  ext x
  let v := (ofPairHomeomorph A.pair A.sheaf x).val.toValuativeRel
  have h1 : v.vle 1 1 := or_self_iff.mp (v.vle_total 1 1)
  simp only [domain, Set.mem_inter_iff, nums, den, memLocus, mem_rationalSubset_iff,
    Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨hx, ⟨hl, hh⟩, hn⟩
    exact ⟨⟨hx, ⟨h1, v.vle_mul_cancel hn (by rw [one_mul]; exact hh)⟩, v.not_vle_one_zero⟩,
      hx, hl, hn⟩
  · rintro ⟨⟨hx, ⟨_, hh⟩, _⟩, _, hl, hn⟩
    have m := v.mul_vle_mul_left hh h
    rw [one_mul] at m
    exact ⟨hx, ⟨hl, m⟩, hn⟩

/-- All three universal properties on the ordinary integral sections. -/
theorem universal [IsStronglyNoetherian A.R] [Fact p.Prime]
    [IsAdicComplete (Ideal.span {(p : E)}) E] [IsIntegrallyClosedIn E (GenericRing p E)]
    (hp : IsPseudoUniformizer (p : A.R)) (hr : (p : E) ∈ E⁰)
    (k : Side) (h : A.R) {Y : AdicSpace.{0}} (i : Y ⟶ A.space) [IsOpenImmersion i.hom]
    (hi : Set.range i.hom.base = k.domain A h) :
    Universal (pull i) (fun f : O A.space →+* E => k.Test p E ((extend hp f).toRingHom h)) :=
  (rational hp hr _ _ (k.open_span h) i hi).congr fun f => k.fractions hr h (extend hp f).toRingHom

end Side

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.Ordinary
