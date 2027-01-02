module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralUltra

/-!
# Restriction to a member of an ultrafilter
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open Filter TauCeti
open Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeBoolean

universe u
variable {p : ℕ} [Fact p.Prime]

variable {ι : Type u} {T : ι → Type u} [∀ i, CommRing (T i)]
    {U : Ultrafilter ι} {W R : Type u} [CommRing W] [CommRing R]

/-- The quotient map onto the raw ultraproduct. -/
@[expose] def Raw (U : Ultrafilter ι) (q : (∀ i, T i) →+* R) : Prop :=
  Function.Surjective q ∧ ∀ x, q x = 0 ↔ ∀ᶠ i in U, x i = 0

/-- A specialization from the raw ultraproduct to its separated quotient. -/
@[expose] def Specializes (p : ℕ) (v : R →+* W) : Prop :=
  Function.Surjective v ∧ ∀ x, v x = 0 ↔ ∀ n : ℕ, (p : R) ^ n ∣ x

/-- The value at the ultrafilter, with its factorization before separation. -/
@[expose] def AtLimit (p : ℕ) (U : Ultrafilter ι) (a : (∀ i, T i) →+* W) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : ValuationRing R)
    (_ : TauCeti.IsAbsolutelyIntegrallyClosed R) (q : (∀ i, T i) →+* R) (v : R →+* W),
    Raw U q ∧ Specializes p v ∧ v.comp q = a

theorem exists_limit (p : ℕ) [Fact p.Prime] (T : ι → Type u)
    [∀ i, CommRing (T i)] [∀ i, IsCell p (T i)] (U : Ultrafilter ι) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsCell p W) (a : (∀ i, T i) →+* W),
      AtLimit p U a := by
  let R := (∀ i, T i) ⧸ ideal T U
  let q := Ideal.Quotient.mk (ideal T U)
  let v := Ideal.Quotient.mk (infinitesimals p R)
  obtain ⟨d, h, c, b, hp, hn⟩ := raw_cell (p := p) T U
  refine ⟨_, _, separated_cell hp hn, v.comp q, R, _, d, h, b, q, v,
    ⟨Ideal.Quotient.mk_surjective, ?_⟩, ⟨Ideal.Quotient.mk_surjective, ?_⟩, rfl⟩
  · exact fun x => Ideal.Quotient.eq_zero_iff_mem.trans (mem_ideal_iff _ _ x)
  · exact fun x => Ideal.Quotient.eq_zero_iff_mem.trans (mem_infinitesimals _)

/-- Projection onto a subproduct. -/
@[expose] def projectSet (T : ι → Type u) [∀ i, CommRing (T i)] (s : Set ι) :
    (∀ i, T i) →+* (∀ i : s, T i.val) :=
  RingHom.pi fun i => Pi.evalRingHom T i.val

theorem projectSet_surjective (s : Set ι) : Function.Surjective (projectSet T s) := by
  classical
  intro x
  refine ⟨fun i => if h : i ∈ s then x ⟨i, h⟩ else 0, ?_⟩
  funext i
  exact dite_eq_left i.property

@[expose] def restrictFilter (U : Ultrafilter ι) {s : Set ι} (hs : s ∈ U) : Ultrafilter s :=
  U.comap Subtype.val_injective (by rwa [Subtype.range_val])

theorem restrictFilter_mem {s : Set ι} (hs : s ∈ U) {t : Set s} :
    t ∈ restrictFilter U hs ↔ Subtype.val '' t ∈ U :=
  Ultrafilter.mem_comap _ _ _

theorem Raw.restrict {q : (∀ i, T i) →+* R} (h : Raw U q) {s : Set ι} (hs : s ∈ U) :
    ∃ r : (∀ i : s, T i.val) →+* R,
      Raw (restrictFilter U hs) r ∧ r.comp (projectSet T s) = q := by
  have hk : RingHom.ker (projectSet T s) ≤ RingHom.ker q := by
    intro x hx
    apply (h.2 x).mpr
    exact mem_of_superset hs (fun i hi => congrFun (RingHom.mem_ker.mp hx) (⟨i, hi⟩ : s))
  let r := (projectSet T s).liftOfSurjective (projectSet_surjective s) ⟨q, hk⟩
  have hr : r.comp (projectSet T s) = q := RingHom.liftOfSurjective_comp _ _ _
  refine ⟨r, ⟨fun x => ?_, fun x => ?_⟩, hr⟩
  · obtain ⟨y, rfl⟩ := h.1 x
    exact ⟨_, RingHom.congr_fun hr y⟩
  · obtain ⟨y, rfl⟩ := projectSet_surjective s x
    rw [← RingHom.comp_apply, hr, h.2]
    change {i | y i = 0} ∈ U ↔ {i : s | y i.val = 0} ∈ restrictFilter U hs
    rw [restrictFilter_mem]
    constructor
    · exact fun hy => mem_of_superset (inter_mem hs hy)
        (fun i hi => ⟨⟨i, hi.1⟩, hi.2, rfl⟩)
    · exact fun hy => mem_of_superset hy (by rintro _ ⟨i, hi, rfl⟩; exact hi)

theorem AtLimit.restrict {a : (∀ i, T i) →+* W} (h : AtLimit p U a) {s : Set ι} (hs : s ∈ U) :
    ∃ r : (∀ i : s, T i.val) →+* W,
      AtLimit p (restrictFilter U hs) r ∧ r.comp (projectSet T s) = a := by
  obtain ⟨R, c, d, l, t, q, v, hq, hv, rfl⟩ := h
  obtain ⟨r, hr, e⟩ := hq.restrict hs
  exact ⟨v.comp r, ⟨R, c, d, l, t, r, v, hr, hv, rfl⟩, by rw [RingHom.comp_assoc, e]⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
