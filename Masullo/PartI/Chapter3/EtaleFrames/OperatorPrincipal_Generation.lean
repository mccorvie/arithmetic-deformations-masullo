module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Images

/-!
# The two lists already generate on the intersection

Paper: Complete I.3.5.3.1, pp. 102–103. The two inverse denominators multiply to the inverse needed for
the intersection. This makes the union construction work with arbitrary
refinements, including repetitions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

variable {A : Type} [CommRing A] {a b : A}
  (F : VerySmallFrame (Localization.Away a)) (G : VerySmallFrame (Localization.Away b))

/-- Restriction from the first factor. -/
@[expose] def fst (a b : A) : Localization.Away a →+* Localization.Away (a * b) :=
  IsLocalization.Away.awayToAwayRight a b

/-- Restriction from the second factor. -/
@[expose] def snd (a b : A) : Localization.Away b →+* Localization.Away (a * b) :=
  IsLocalization.Away.awayToAwayLeft b a

theorem fst_base (x : A) : fst a b (algebraMap A _ x) = algebraMap A _ x :=
  IsLocalization.Away.awayToAwayRight_eq a b x

theorem snd_base (x : A) : snd a b (algebraMap A _ x) = algebraMap A _ x :=
  IsLocalization.Away.awayToAwayLeft_eq b a x

/-- The union of the two images. -/
@[expose] def together : Finset (Localization.Away (a * b))ˣ :=
  unitImage (fst a b) F.units ∪ unitImage (snd a b) G.units

theorem first_mem : unitImage (fst a b) F.units ⊆ together F G :=
  Finset.subset_union_left

theorem second_mem : unitImage (snd a b) G.units ⊆ together F G :=
  Finset.subset_union_right

theorem product_top {B : Type} [CommRing B] [Algebra A B] [IsLocalization.Away (a * b) B]
    (S : Subalgebra ℤ B) (h : ∀ x, algebraMap A B x ∈ S) {u v : B} (hu : u ∈ S) (hv : v ∈ S)
    (eu : algebraMap A B a * u = 1) (ev : algebraMap A B b * v = 1) :
    S = ⊤ := by
  apply away_top (a * b) S h (u * v) (S.mul_mem hu hv)
  rw [map_mul, mul_mul_mul_comm, eu, ev, one_mul]

theorem together_generate : spanUnits (together F G) = ⊤ := by
  obtain ⟨u, hu, eu⟩ := inverse_mem F (fst a b) _ (first_mem F G)
  obtain ⟨v, hv, ev⟩ := inverse_mem G (snd a b) _ (second_mem F G)
  rw [fst_base] at eu
  rw [snd_base] at ev
  refine product_top (a := a) (b := b) (spanUnits (together F G)) ?_ hu hv eu ev
  intro x
  rw [← fst_base (a := a) (b := b)]
  exact image_mem F _ _ (first_mem F G) _

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
