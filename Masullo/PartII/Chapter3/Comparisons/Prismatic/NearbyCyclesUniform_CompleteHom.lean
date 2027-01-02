module

public import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Functorial maps of p-adic completions
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
variable (p : ℕ) {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
local notation "Cₚ(" A ")" => AdicCompletion (Ideal.span {(p : A)}) A

private theorem complete_target (B : Type u) [CommRing B] :
    IsAdicComplete (Ideal.span {(p : Cₚ(B))}) Cₚ(B) := by
  let I := Ideal.span {(p : B)}
  have h : IsAdicComplete (I.map (algebraMap B Cₚ(B))) Cₚ(B) :=
    (IsAdicComplete.map_algebraMap_iff I Cₚ(B)).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  unfold I at h
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

private theorem map_prime (f : A →+* B) :
    (Ideal.span {(p : A)}).map f ≤ Ideal.span {(p : B)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- Complete a ring homomorphism for the same prime on both sides. -/
def completed (f : A →+* B) : Cₚ(A) →+* Cₚ(B) := by
  have := complete_target p B
  exact AdicCompletion.liftOfComplete _ (map_prime p ((algebraMap B Cₚ(B)).comp f))

theorem completed_apply (f : A →+* B) (x : A) :
    completed p f (algebraMap A _ x) = algebraMap B _ (f x) := by
  have := complete_target p B
  exact AdicCompletion.liftOfComplete_algebraMap _ (map_prime p ((algebraMap B Cₚ(B)).comp f)) x

theorem completed_ext {g h : Cₚ(A) →+* Cₚ(B)}
    (he : ∀ a : A, g (algebraMap A _ a) = h (algebraMap A _ a)) : g = h := by
  have := complete_target p B
  apply AdicCompletion.ringHom_ext (J := Ideal.span {(p : Cₚ(B))})
    (Submodule.fg_span_singleton _) _ _ (RingHom.ext he)
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact map_prime p _
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact map_prime p _

theorem completed_comp (g : B →+* D) (f : A →+* B) :
    completed p (g.comp f) = (completed p g).comp (completed p f) := by
  apply completed_ext
  intro a
  simp only [RingHom.comp_apply, completed_apply]

theorem completed_id : completed p (RingHom.id A) = RingHom.id _ := by
  apply completed_ext
  intro a
  rw [completed_apply]
  rfl

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
