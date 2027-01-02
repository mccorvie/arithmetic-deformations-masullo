module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_InvertSquare

/-!
# Generic fibre of a completed normalization
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open AdicConstants

universe u
variable (p : ℕ) {V E W : Type u} [CommRing V] [CommRing E] [CommRing W]
    [Algebra V E] [Algebra (Localization.Away (p : V)) E]
    [IsScalarTower V (Localization.Away (p : V)) E] [Module.Finite (Localization.Away (p : V)) E]
local notation "D₀" => (integralClosure V E)
local notation "U₀" => Localization.Away (p : V)
local notation "Y₀" => Localization.Away (p : W)

/-- Identifying an integral model identifies both generic maps:
the inclusion of integral elements and the given map from the generic base. -/
theorem generic_of_square (f : V →+* W) (w : W ≃+* D₀)
    (h : w.toRingHom.comp f = algebraMap V D₀) :
    ∃ e : Y₀ ≃+* E, e.toRingHom.comp (algebraMap W _) =
        (algebraMap D₀ E).comp w.toRingHom ∧
      e.toRingHom.comp (invertMap p f) = algebraMap U₀ E := by
  obtain ⟨d, hd⟩ := invert_equiv p w
  obtain ⟨l, hl, -⟩ := exists_integralClosure_equiv p V E
  let e := d.trans l
  have he : e.toRingHom.comp (algebraMap W _) = (algebraMap D₀ E).comp w.toRingHom := by
    change (l.toRingHom.comp d.toRingHom).comp _ = _
    rw [RingHom.comp_assoc, hd, ← RingHom.comp_assoc, hl]
  refine ⟨e, he, ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : V))
  have hi : (invertMap p f).comp (algebraMap V U₀) = (algebraMap W Y₀).comp f :=
    RingHom.ext (invertMap_apply p f)
  rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc, he,
    RingHom.comp_assoc, h, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
