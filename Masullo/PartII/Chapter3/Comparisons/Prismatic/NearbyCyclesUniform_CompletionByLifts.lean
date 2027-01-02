module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_NormalizedLift

/-!
# Identifying the represented completion, with its specified structure map
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open AdicConstants

universe u
variable {C D : Type u} [CommRing C] [CommRing D] (p : ℕ)
local notation "PC" => AdicCompletion (Ideal.span {(p : C)}) C

/-- The test category of complete plus rings detects the completion if
both representing objects are themselves plus rings. -/
theorem completion_by_lifts (i : C →+* D) (hc : PlusRing p PC) (hd : PlusRing p D)
    (h : ∀ {T : Type u} [CommRing T], PlusRing p T → ∀ g : C →+* T,
      ∃! f : D →+* T, f.comp i = g) :
    ∃ e : PC ≃+* D, e.toRingHom.comp (algebraMap C PC) = i := by
  obtain ⟨f, hf, -⟩ := existsUnique_adicCompletion_lift hd i
  obtain ⟨g, hg, -⟩ := h hc (algebraMap C PC)
  have hfg : f.comp g = RingHom.id D := by
    apply (h hd i).unique _ (show (RingHom.id D).comp i = i from rfl)
    rw [RingHom.comp_assoc, hg, hf]
  have hgf : g.comp f = RingHom.id PC := by
    apply adicCompletion_ext hc
    rw [RingHom.comp_assoc, hf, hg, RingHom.id_comp]
  exact ⟨RingEquiv.ofRingHom f g hfg hgf, hf⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
