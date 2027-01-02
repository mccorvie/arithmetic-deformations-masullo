module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_IntegralIdempotents

/-!
# Lifting approximate idempotents without completeness of the plus ring
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open Polynomial
universe u
variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E]
variable (p : ℕ)
local notation "cl" T:max W:max => integralClosure T W

private theorem closure_dvd {x y : cl A E} {z : E} (hz : IsIntegral A z)
    (he : (x : E) - y = p * z) :
    Ideal.Quotient.mk (Ideal.span {(p : cl A E)}) x =
      Ideal.Quotient.mk (Ideal.span {(p : cl A E)}) y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨⟨z, hz⟩, Subtype.ext he⟩

private theorem idem_in_closure (x : cl A E) (hx : IsIdempotentElem (x : E)) :
    IsIdempotentElem x := Subtype.ext hx.eq

/-- An approximate idempotent with error p times an integral element
automatically belongs to the integral closure. It lifts there. -/
theorem lift_integral_error (h : HenselianPair A (Ideal.span {(p : A)}))
    {x z : E} (hz : IsIntegral A z) (he : x * x - x = p * z) :
    ∃ e : E, IsIdempotentElem e ∧ ∃ w : E, IsIntegral A w ∧ e - x = p * w := by
  have hx : IsIntegral A x := integral_of_defect (by rw [he]; exact (isIntegral_natCast _).mul hz)
  let y : cl A E := ⟨x, hx⟩
  let I := Ideal.span {(p : cl A E)}
  have hi : IsIdempotentElem (Ideal.Quotient.mk I y) := by
    rw [IsIdempotentElem, ← map_mul]
    exact closure_dvd p hz he
  obtain ⟨e, eq⟩ := (closure_idem p h E).2 ⟨_, hi⟩
  have q : Ideal.Quotient.mk I e.val = Ideal.Quotient.mk I y := congrArg Subtype.val eq
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at q
  obtain ⟨a, ha⟩ := q
  exact ⟨e.val, e.property.map (cl A E).val, a, a.property, congrArg Subtype.val ha⟩

theorem unique_integral_error (h : HenselianPair A (Ideal.span {(p : A)}))
    {x y z : E} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (hz : IsIntegral A z) (he : x - y = p * z) : x = y := by
  let a : cl A E := ⟨x, integral_idempotent A hx⟩
  let b : cl A E := ⟨y, integral_idempotent A hy⟩
  have h' := (closure_idem p h E).1
    (a₁ := ⟨a, idem_in_closure a hx⟩) (a₂ := ⟨b, idem_in_closure b hy⟩)
    (Subtype.ext (closure_dvd p hz he))
  exact congrArg (fun v => v.val.val) h'

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
