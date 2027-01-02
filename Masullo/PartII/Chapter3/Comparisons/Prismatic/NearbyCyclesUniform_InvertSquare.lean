module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_NormalizedCompletion
import Mathlib.RingTheory.RingHom.Integral

/-!
# Compatibility of normalized charts with inverting p
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open AdicConstants

universe u
variable (p : ℕ) {W D : Type u} [CommRing W] [CommRing D]

/-- Inverting p on both sides of an integral model isomorphism. -/
theorem invert_equiv (w : W ≃+* D) :
    ∃ e : Localization.Away (p : W) ≃+* Localization.Away (p : D),
      e.toRingHom.comp (algebraMap W _) = (algebraMap D _).comp w.toRingHom := by
  let f := invertMap p w.toRingHom
  let g := invertMap p w.symm.toRingHom
  have hfg : f.comp g = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : D))
    refine RingHom.ext fun d => ?_
    simp only [f, g, RingHom.comp_apply, invertMap_apply, RingHom.id_apply]
    exact congrArg (algebraMap D _) (w.apply_symm_apply d)
  have hgf : g.comp f = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : W))
    refine RingHom.ext fun x => ?_
    simp only [f, g, RingHom.comp_apply, invertMap_apply, RingHom.id_apply]
    exact congrArg (algebraMap W _) (w.symm_apply_apply x)
  exact ⟨RingEquiv.ofRingHom f g hfg hgf, RingHom.ext (invertMap_apply p w.toRingHom)⟩

variable {V : Type u} [CommRing V]

theorem integral_of_equiv {f : V →+* W} [Algebra V D] [Algebra.IsIntegral V D]
    (w : W ≃+* D) (h : w.toRingHom.comp f = algebraMap V D) : f.IsIntegral := by
  have e : f = w.symm.toRingHom.comp (algebraMap V D) := by
    rw [← h]
    exact RingHom.ext fun x => (w.symm_apply_apply (f x)).symm
  rw [e]
  exact RingHom.isIntegral_respectsIso.1 _ w.symm (Algebra.IsIntegral.isIntegral (R := V) (A := D))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
