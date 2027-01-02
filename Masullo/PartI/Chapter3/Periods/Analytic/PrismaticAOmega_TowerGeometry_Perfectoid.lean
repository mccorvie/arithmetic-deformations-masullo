module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry_Functions
public import TauCeti.RingTheory.Perfectoid.Integral.Completion

/-!
# Integral perfectoidness at a cofiltered limit

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6.
Use a fixed p-th root of p. The relative Frobenius test can be
performed before completion and passes through a filtered colimit.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale Stacks.CechSite

open TauCeti TauCeti.Perfectoid Ideal
open scoped nonZeroDivisors

section Completion
variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A] {a : A}

private theorem frobenius_iff (h : a ^ p = p) (hr : (p : A) ∈ A⁰) :
    IsIntegralPerfectoid p (AdicCompletion (span {(p : A)}) A) ↔
      Function.Bijective (frobeniusModPow p (dvd_of_eq h)) := by
  let e := (AdicCompletion.equivOfPowLe (I := span {a}) (J := span {(p : A)})
    ⟨p, by rw [span_singleton_pow, h]⟩
    ⟨1, by
      rw [pow_one, span_singleton_le_span_singleton]
      exact (dvd_pow_self _ hp.out.ne_zero).trans (dvd_of_eq h)⟩).toRingEquiv
  constructor
  · intro ha
    have : IsIntegralPerfectoid p (AdicCompletion (span {a}) A) :=
      IsIntegralPerfectoid.of_ringEquiv e.symm
    let f := algebraMap A (AdicCompletion (span {a}) A)
    have hf : f a ^ p ∣ p := dvd_of_eq (by rw [← map_pow, h, map_natCast])
    have : IsAdicComplete (span {f a}) (AdicCompletion (span {a}) A) := by
      simpa [f, map_span] using
        AdicCompletion.isAdicComplete_self (span {a}) (Submodule.fg_span_singleton a)
    exact (frobeniusModPow_adicCompletion_bijective_iff (dvd_of_eq h) hf).mp
      (IsIntegralPerfectoid.frobeniusModPow_bijective hf)
  · intro hb
    have ha : a ∈ A⁰ := (TauCeti.pow_mem_nonZeroDivisors_iff hp.out.ne_zero).mp (h.symm ▸ hr)
    have := isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow ha (dvd_of_eq h) hb
    exact IsIntegralPerfectoid.of_ringEquiv e

end Completion

section Filtered

variable {I : Type} [SmallCategory I] [IsFiltered I] {F : I ⥤ CommRingCat.{0}}
  {c : Cocone F} {p : ℕ} [Fact p.Prime]

private theorem frobenius_limit (hc : IsColimit c)
    (a : ∀ i, F.obj i) (b : c.pt) (ha : ∀ i, a i ^ p = p) (hb : b ^ p = p)
    (hw : ∀ i, c.ι.app i (a i) = b)
    (h : ∀ i, Function.Bijective (frobeniusModPow p (dvd_of_eq (ha i)))) :
    Function.Bijective (frobeniusModPow p (dvd_of_eq hb)) := by
  have ht := isColimitOfPreserves (forget CommRingCat) hc
  constructor
  · apply (frobeniusModPow_injective_iff _).mpr
    intro y hy
    obtain ⟨i, x, rfl⟩ := Types.jointly_surjective_of_isColimit ht y
    have hd : c.ι.app i (a i ^ p) ∣ c.ι.app i (x ^ p) := by
      rw [map_pow, map_pow, hw]
      exact hy
    obtain ⟨j, f, hf⟩ := eventualDvd hc (i := i) _ _ hd
    rw [ha, map_natCast, map_pow, ← ha j] at hf
    have e := map_dvd (c.ι.app j).hom ((frobeniusModPow_injective_iff _).mp (h j).1 _ hf)
    rw [hw, ← CommRingCat.comp_apply, c.w] at e
    exact e
  · apply (frobeniusModPow_surjective_iff _).mpr
    intro y
    obtain ⟨i, x, rfl⟩ := Types.jointly_surjective_of_isColimit ht y
    obtain ⟨z, hz⟩ := (frobeniusModPow_surjective_iff _).mp (h i).2 x
    have e := map_dvd (c.ι.app i).hom hz
    rw [map_pow, hw, map_sub, map_pow] at e
    exact ⟨c.ι.app i z, e⟩

end Filtered

section Site

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {I : Type} [SmallCategory I] [IsCofiltered I]
  {F : I ⥤ (objects S).FullSubcategory} {c : Cone F} {p : ℕ} [Fact p.Prime]

/-- The p-adic completion on the limiting object is integral perfectoid
if the completions at all stages are, assuming p-regular integral functions
and a constant p-th root of p. -/
theorem perfectoid_limit (hc : IsLimit (Functor.mapCone (objects S).ι c))
    (r : Γ.obj (op (⊤_ C))) (hr : r ^ p = p)
    (reg : ∀ i, (p : Γ.obj i) ∈ (Γ.obj i)⁰)
    (h : ∀ i, IsIntegralPerfectoid p ((completedColimit S Γ p).obj (op (F.obj i)))) :
    IsIntegralPerfectoid p ((completedColimit S Γ p).obj (op c.pt)) := by
  have e (U : (objects S).FullSubcategory) : (constantAt S Γ U r) ^ p = p := by
    rw [← map_pow, hr, map_natCast]
  have test (U : (objects S).FullSubcategory) :=
    frobenius_iff (e U) (integral_regular S Γ p reg (op U))
  apply (test c.pt).mpr
  exact frobenius_limit (integralIsColimit Γ S hc)
    (fun i => constantAt S Γ (F.obj i.unop) r) _ (fun i => e _) (e c.pt)
    (fun i => constantAt_map_apply S Γ (c.π.app i.unop) r)
    (fun i => (test _).mp (h i.unop))

end Site

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry
