module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Frame
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Saturation
import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Normalization_Imports

/-!
# Normalization for the frame alone

The framed model is the power-bounded ring at infinity. As every
finite stage embeds even modulo pᵏ, integrality in the generic union
forces membership in a finite integral stage. This argument uses
étaleness of the frame and does not apply to an arbitrary unit list.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {A T H : Type} [CommRing A] [CommRing T] [CommRing H] [Algebra A H]

private theorem maps_into_range (p : ℕ) (i : A →+* T) (v : H →+* GenericRing p T)
    (hv : ∀ a, v (algebraMap A H a) = algebraMap T _ (i a))
    (he : (algebraMap T (GenericRing p T)).range = powerBoundedSubring (GenericRing p T))
    (x : H) (hx : IsIntegral A x) :
    v x ∈ (algebraMap T (GenericRing p T)).range := by
  let j := algebraMap T (GenericRing p T)
  let a := (j.comp i).codRestrict (powerBoundedSubring (GenericRing p T))
    (fun z => by rw [← he]; exact ⟨i z,rfl⟩)
  rw [he, mem_powerBoundedSubring]
  exact isPowerBounded_of_isIntegral (hx.map_of_comp_eq a v
    (RingHom.ext fun z => (hv z).symm))

private theorem cancel_denominator (p : ℕ) (i : A →+* T) (hr : (p : T) ∈ T⁰)
    (hd : ∀ k x, (p : T) ^ k ∣ i x → (p : A) ^ k ∣ x)
    (x : GenericRing p A)
    (hx : localMap p (GenericRing p A) (GenericRing p T) i x ∈
      (algebraMap T (GenericRing p T)).range) : ∃ a, algebraMap A _ a = x := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨k,z,hz⟩ := IsLocalization.Away.surj (p : A) x
  have h := congrArg (localMap p (GenericRing p A) (GenericRing p T) i) hz
  rw [map_mul, ← hy, map_pow, localMap_apply, localMap_apply, map_natCast i, ← map_pow,
    ← map_mul, (away_injective (GenericRing p T) hr).eq_iff] at h
  obtain ⟨a,ha⟩ := hd k z (by rw [← h]; exact dvd_mul_left _ _)
  refine ⟨a, ((IsLocalization.Away.algebraMap_isUnit (S := GenericRing p A) (p : A)).pow k).mul_left_inj.mp ?_⟩
  rw [hz, ha, map_mul, map_pow, mul_comm]

end

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "X" n:max => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, n)
local notation "B" => Limit(q, c, VerySmallFrame.d F, VerySmallFrame.torus F)
local notation "D" n:max => Torus(q, O, stage q (VerySmallFrame.d F) n)
local notation "j₀" => functions q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)
local notation "t₀" => toric q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)

local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "S" n:max => Aux(q, c, b, U, n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "G" => GenericRing q B
local notation "L" => GenericLimit c b U

section

private def realize (n : ℕ) : S n →+* B :=
  (intoLimit c F.d F.torus n).comp (frameEquiv c F n).symm.toRingHom

private theorem realize_eq (n : ℕ) (x : X n) :
    realize c F n (frameEquiv c F n x) = intoLimit c F.d F.torus n x :=
  congrArg (intoLimit c F.d F.torus n) ((frameEquiv c F n).symm_apply_apply x)

private theorem realize_advance {m n : ℕ} (h : m ≤ n) (x : S m) :
    realize c F n (advance c b U h x) = realize c F m x := by
  obtain ⟨a,rfl⟩ := (frameEquiv c F m).surjective x
  rw [← frameEquiv_step, realize_eq, realize_eq, into_step]

private theorem realize_dvd (n k : ℕ) (x : S n) :
    (q : B) ^ k ∣ realize c F n x → (q : S n) ^ k ∣ x := by
  obtain ⟨a,rfl⟩ := (frameEquiv c F n).surjective x
  rw [realize_eq]
  intro h
  simpa only [map_pow, map_natCast] using map_dvd (frameEquiv c F n)
    (into_dvd c F.d F.torus F.torus_etale n k a h)

private def intoGeneric : L →+* G :=
  descK c b U (fun n => localMap q (K n) G (realize c F n)) (by
    intro m n h x
    suffices (localMap q (K n) G (realize c F n)).comp (transitionK c b U m n h) =
        localMap q (K m) G (realize c F m) from DFunLike.congr_fun this x
    apply generic_ext q
    intro a
    rw [RingHom.comp_apply, transitionK_apply, localMap_apply, localMap_apply, realize_advance])

private theorem intoGeneric_stage (n : ℕ) (x : K n) :
    intoGeneric c F (intoK c b U n x) = localMap q (K n) G (realize c F n) x := by
  rw [intoGeneric, descK_into]

private theorem intoGeneric_model (n : ℕ) (x : S n) :
    intoGeneric c F (modelToK c b U n x) = algebraMap B G (realize c F n x) := by
  rw [modelToK_apply, intoGeneric_stage, localMap_apply]

private theorem intoGeneric_integral (x : plus c b U) :
    intoGeneric c F x.val ∈ (algebraMap B G).range := by
  refine maps_into_range q (intoLimit c F.d F.torus 0) (intoGeneric c F) ?_
    (frame_range c F.d F.torus F.torus_etale) _ ((mem_plus c b U _).mp x.property)
  intro a
  have h := frameEquiv_base c F 0 a
  rw [step_id, RingHom.id_apply] at h
  rw [← modelToK_base c b U 0, intoGeneric_model, ← h, realize_eq]

/-- For the frame alone the integral closure is exhausted by the
finite models. -/
theorem framePlus_stage (x : plus c b U) : ∃ n y, toPlus c b U n y = x := by
  have h := intoGeneric_integral c F x
  obtain ⟨n,y,hy⟩ := exists_stage c b U x.val
  rw [← hy, intoGeneric_stage] at h
  obtain ⟨a,ha⟩ := cancel_denominator q (realize c F n)
    (limitRegular c F.d F.torus F.torus_etale) (realize_dvd c F n) y h
  refine ⟨n,a,Subtype.ext ?_⟩
  rw [toPlus_val, modelToK_apply, ha, hy]

private def fromPlus : plus c b U →+* B :=
  let i := algebraMap B G
  let e := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => away_injective G (limitRegular c F.d F.torus F.torus_etale)
      (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  e.symm.toRingHom.comp (((intoGeneric c F).comp (plus c b U).val.toRingHom).codRestrict
    i.range (intoGeneric_integral c F))

private theorem fromPlus_stage (n : ℕ) (x : S n) :
    fromPlus c F (toPlus c b U n x) = realize c F n x := by
  unfold fromPlus
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_eq]
  apply Subtype.ext
  change intoGeneric c F (toPlus c b U n x).val = algebraMap B G (realize c F n x)
  rw [toPlus_val, intoGeneric_model]

private def fromCompleted : Completed c b U →+* B := extendTo q (fromPlus c F)

private theorem fromCompleted_stage (n : ℕ) (x : S n) :
    fromCompleted c F (toCompleted c b U n x) = realize c F n x := by
  rw [toCompleted_apply, finish_def]
  exact (extendTo_apply q (fromPlus c F) _).trans (fromPlus_stage c F n x)

end

/-- Normalization followed by completion recovers the actual framed
tower when no additional generators are used. -/
def frameNormalization : B ≃+* Completed c b U :=
  RingEquiv.ofRingHom (frameComparison c F) (fromCompleted c F)
    (by
      apply finish_ext c b U
      intro x
      obtain ⟨n,y,rfl⟩ := framePlus_stage c F x
      obtain ⟨z,rfl⟩ := (frameEquiv c F n).surjective y
      rw [← toCompleted_apply, RingHom.comp_apply, fromCompleted_stage, realize_eq,
        frameComparison_stage, RingHom.id_apply])
    (by
      apply frame_ext c F.d F.torus
      intro n x
      rw [RingHom.comp_apply, frameComparison_stage, fromCompleted_stage, realize_eq,
        RingHom.id_apply])

theorem frameNormalization_apply (x : B) :
    frameNormalization c F x = frameComparison c F x := by rfl

/-- The closure Frobenius condition holds in the frame-only case. -/
theorem frameFrobenius : ClosureFrobenius c b U := by
  have := integral c F.d F.torus F.torus_etale
  exact (perfectoid_iff c b U).mp (.of_ringEquiv (frameNormalization c F))

end Masullo.Foundations.PrismaticSite.EnlargedKummer
