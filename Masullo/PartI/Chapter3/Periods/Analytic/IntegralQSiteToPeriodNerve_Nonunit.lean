module

public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Morphisms
import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerPerfectoidProof_Fixed
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion

/-!
# Nonvanishing on common enlargements

Paper: Complete I.3.5.3.1, p. 102. An inverse of p in an integral
closure is fixed by every extra Kummer direction, so descends to the
original frame. Concatenation avoids any injectivity requirement on
the images of the labels in the completed model.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory Ideal TauCeti KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section

private theorem reflect_unit (r : ℕ) [Fact r.Prime] (R : Type) [CommRing R]
    (h : IsUnit (r : PComp(r, R))) : IsUnit (r : R) := by
  have hz : (0 : ModP R r) = 1 := by
    let f := (completionMod r R).toRingHom.comp (Ideal.Quotient.mk (span {(r : PComp(r, R))}))
    have hu := h.map f
    have he : f r = 0 := by
      rw [map_natCast, ← map_natCast (Ideal.Quotient.mk (span {(r : R)})) r]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)
    rw [he] at hu
    obtain ⟨y,hy⟩ := isUnit_iff_dvd_one.mp hu
    exact (hy.trans (zero_mul y)).symm
  apply isUnit_iff_dvd_one.mpr
  apply mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (map_one _).trans hz.symm

private theorem inverse_fixed {R : Type} [CommRing R] (r : ℕ) (y : R)
    (h : 1 = r * y) (f : R ≃ₐ[ℤ] R) : f y = y := by
  have hr := isUnit_iff_dvd_one.mpr (show (r : R) ∣ 1 from ⟨y,h⟩)
  apply (mul_cancel_left_mem_nonZeroDivisors hr.mem_nonZeroDivisors).mp
  exact ((congrArg (· * f y) (map_natCast f r).symm).trans
    ((map_mul f _ _).symm.trans ((congrArg f h.symm).trans (map_one f)))).trans h

end

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

section

variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
    (b : 𝒪[c.C] →+* A) {d e : ℕ} (U : Fin d → Aˣ) (V : Fin e → Aˣ)

private theorem descend_unit (j : Fin d → Fin e) (h : ∀ i, V (j i) = U i)
    (hj : Function.Injective j) (hu : IsUnit (p.val : plus c b V)) :
    IsUnit (p.val : plus c b U) := by
  obtain ⟨x,hx⟩ := isUnit_iff_dvd_one.mp hu
  obtain ⟨y,hy⟩ := exists_onPlus_of_fixed c b U V j h hj x
    (fun _ _ => inverse_fixed p.val x hx _)
  let f := EnlargedKummer.reindex c b U V j h
  have hi : Function.Injective f.onPlus := by
    intro u v huv
    apply Subtype.ext
    apply reindex_generic_injective c b U V j h hj
    exact (f.onPlus_val u).symm.trans ((congrArg Subtype.val huv).trans (f.onPlus_val v))
  refine isUnit_iff_dvd_one.mpr ⟨y,hi ?_⟩
  rw [map_mul, map_one, map_natCast]
  exact hx.trans (congrArg _ hy.symm)

private theorem enlarged_nonunit (hu : Fact ¬IsUnit (p.val : Completed c b U)) :
    Fact ¬IsUnit (p.val : Completed c b V) := by
  let W := Fin.append U V
  let f := EnlargedKummer.reindex c b V W (Fin.natAdd d) (Fin.append_right U V)
  constructor
  intro h
  have ha := reflect_unit p.val (plus c b V) h
  have hb : IsUnit (p.val : plus c b W) := (map_natCast f.onPlus p.val) ▸ ha.map f.onPlus
  have hc := descend_unit c b U W (Fin.castAdd e) (Fin.append_left U V)
    (Fin.castAdd_injective d e) hb
  apply hu.out
  exact (map_natCast (finish c b U) p.val) ▸ hc.map (finish c b U)

end

variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))

/-- Every finite unit enlargement of the frame of a nonzero model
admits the tilt required for the Witt tests. -/
theorem modelNonunit [Nontrivial ((qTarget (.period c)).obj E)] :
    Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s)) :=
  enlarged_nonunit c (coeff c F) (frameUnits c F) (periodUnits c F s) (frameModelNonunit c E F)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
