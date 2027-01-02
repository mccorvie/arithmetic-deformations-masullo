module

public import Masullo.Foundations.PrismaticSite.QCrystallineNerve
public import TauCeti.RingTheory.DeltaRing.Prod
public import TauCeti.RingTheory.DeltaRing.Subring

/-!
# Pairs of evaluations congruent modulo a parameter

Paper: Complete I.3.5.3.1, p. 102. The ring of pairs equal modulo t is the basic step in
interpolating two choices of lifts in a q-PD test.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open TauCeti TauCeti.QCrys TauCeti.DeltaRing
variable {R : Type} [CommRing R] (t : R)

/-- Two copies of the base glued along their special fibres. -/
@[expose] def pairs : Subalgebra R (R × R) where
  carrier := {z | t ∣ z.2 - z.1}
  add_mem' := by
    intro x y hx hy
    change t ∣ x.2 + y.2 - (x.1 + y.1)
    rw [add_sub_add_comm]
    exact dvd_add hx hy
  mul_mem' := by
    intro x y hx hy
    change t ∣ x.2 * y.2 - x.1 * y.1
    rw [show x.2 * y.2 - x.1 * y.1 = x.2 * (y.2 - y.1) + (x.2 - x.1) * y.1 by ring]
    exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left hx _)
  algebraMap_mem' x := by
    change t ∣ x - x
    rw [sub_self]
    exact dvd_zero _
  zero_mem' := by exact (show t ∣ (0 : R) - 0 from by simp)
  one_mem' := by exact (show t ∣ (1 : R) - 1 from by simp)

@[expose] def left : pairs t →ₐ[R] R where
  toFun z := z.val.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

@[expose] def right : pairs t →ₐ[R] R where
  toFun z := z.val.2
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem ext {a b : pairs t} (h : left t a = left t b) (h' : right t a = right t b) :
    a = b := Subtype.ext (Prod.ext h h')

theorem difference (a : pairs t) : t ∣ right t a - left t a := a.property

@[expose] def join (a b : R) (h : t ∣ b - a) : pairs t := ⟨(a,b), h⟩

theorem left_join (a b : R) (h : t ∣ b - a) : left t (join t a b h) = a := rfl

theorem right_join (a b : R) (h : t ∣ b - a) : right t (join t a b h) = b := rfl

@[expose] def point (x y : R) : pairs t :=
  join t x (x + t * y) (by rw [add_sub_cancel_left]; exact dvd_mul_right _ _)

theorem left_point (x y : R) : left t (point t x y) = x := rfl

theorem right_point (x y : R) : right t (point t x y) = x + t * y := rfl

theorem exists_point (a : pairs t) : ∃ y, a = point t (left t a) y := by
  obtain ⟨y,hy⟩ := difference t a
  exact ⟨y, ext t rfl (by rw [right_point, add_comm, ← hy, sub_add_cancel])⟩

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
