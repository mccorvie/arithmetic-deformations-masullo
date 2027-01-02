module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Algebra

/-!
# The two coefficients of a pair

Paper: Complete I.3.5.3.1, p. 102. Division of the difference by a regular parameter displays
the ring of pairs as a free module and splits its ideal over the original ring.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open TauCeti TauCeti.QCrys TauCeti.DeltaRing
variable {R : Type} [CommRing R] (t : R)

theorem left_algebraMap (a : R) : left t (algebraMap R (pairs t) a) = a := rfl

theorem right_algebraMap (a : R) : right t (algebraMap R (pairs t) a) = a := rfl

theorem regular {a : R} (ha : IsRegular a) :
    IsRegular (algebraMap R (pairs t) a) := by
  constructor
  · intro x y h
    apply ext
    · apply ha.left
      exact congrArg (left t) h
    · apply ha.left
      exact congrArg (right t) h
  · intro x y h
    apply ext
    · apply ha.right
      exact congrArg (left t) h
    · apply ha.right
      exact congrArg (right t) h

/-- The two coefficients specify a value at the left endpoint and a
difference quotient. -/
@[expose] def assemble : (R × R) →ₗ[R] pairs t where
  toFun a := point t a.1 a.2
  map_add' a b := by
    apply ext t
    · rfl
    rw [right_point, map_add, right_point, right_point, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' a b := by
    apply ext t
    · rfl
    change right t (point t (a * b.1) (a * b.2)) = right t (a • point t b.1 b.2)
    rw [right_point, map_smul, right_point, smul_eq_mul]
    ring

theorem point_injective (ht : IsRegular t) : Function.Injective (assemble t) := by
  intro a b h
  have h₁ : a.1 = b.1 := congrArg (left t) h
  have h₂ : a.1 + t * a.2 = b.1 + t * b.2 := congrArg (right t) h
  rw [h₁] at h₂
  exact Prod.ext h₁ (ht.left (add_left_cancel h₂))

@[expose] def coefficients (ht : IsRegular t) : (R × R) ≃ₗ[R] pairs t :=
  LinearEquiv.ofBijective (assemble t) ⟨point_injective t ht, fun a => by
    obtain ⟨y, hy⟩ := exists_point t a
    exact ⟨(left t a,y),hy.symm⟩⟩

@[expose] def ideal (J : Ideal R) : Ideal (pairs t) := J.comap (left t).toRingHom

theorem mem_ideal (J : Ideal R) (a : pairs t) : a ∈ ideal t J ↔ left t a ∈ J := Iff.rfl

theorem right_mem {J : Ideal R} (ht : t ∈ J) {a : pairs t} (ha : a ∈ ideal t J) :
    right t a ∈ J := by
  obtain ⟨y,hy⟩ := exists_point t a
  rw [hy, right_point]
  exact J.add_mem ((mem_ideal t J a).mp ha) (J.mul_mem_right _ ht)

@[expose] def idealCoefficients (ht : IsRegular t) (J : Ideal R) :
    (J × R) ≃ₗ[R] ideal t J :=
  let f := J.subtype.prodMap (LinearMap.id : R →ₗ[R] R)
  let g := ((assemble t).comp f).codRestrict ((ideal t J).restrictScalars R)
    (fun x => (mem_ideal t J _).mpr x.1.property)
  LinearEquiv.ofBijective g ⟨by
    intro a b h
    have k : f a = f b := point_injective t ht (congrArg Subtype.val h)
    change (a.1.val,a.2) = (b.1.val,b.2) at k
    have hk : a.2 = b.2 := congrArg (Prod.snd : R × R → R) k
    exact Prod.ext (Subtype.ext (congrArg (Prod.fst : R × R → R) k)) hk, by
    intro a
    obtain ⟨y, hy⟩ := exists_point t a.val
    exact ⟨(⟨left t a.val, (mem_ideal t J _).mp a.property⟩, y), Subtype.ext hy.symm⟩⟩

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
