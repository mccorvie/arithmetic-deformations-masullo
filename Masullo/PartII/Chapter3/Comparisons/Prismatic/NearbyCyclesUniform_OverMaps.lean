module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PlusMaps
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CompleteHom

/-!
# The map of Hom sets over an affinoid base
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {A : Type u} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsHuberRing A]
    {B : Type u} [CommRing B] [UniformSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {P : Huber.Pair R} {S : Huber.Pair A} {T : Huber.Pair B}
    (p : ℕ)

local notation "Cₚ(" A ")" => AdicCompletion (Ideal.span {(p : A)}) A

/-- Completion on the set of morphisms between charts over a given
affinoid. Both structure maps in the target are the completed ones. -/
@[expose] def overMap (f : S.Hom P) (a : S.Hom T) :
    {k : T.Hom P // k.comp a = f} →
      {ψ : Cₚ(T.plus) →+* Cₚ(P.plus) //
        ψ.comp (completed p (onPlus a)) = completed p (onPlus f)} :=
  fun k => ⟨completed p (onPlus k.1), by
    rw [← completed_comp, ← onPlus_comp, k.property]⟩

theorem overMap_bijective (f : S.Hom P) (a : S.Hom T)
    (h : ∀ ψ : Cₚ(T.plus) →+* Cₚ(P.plus),
      ψ.comp (completed p (onPlus a)) = completed p (onPlus f) →
        ∃! k : T.Hom P, k.comp a = f ∧ completed p (onPlus k) = ψ) :
    Function.Bijective (overMap p f a) := by
  refine (Function.bijective_iff_existsUnique _).mpr fun z => ?_
  obtain ⟨k, ⟨hk, hψ⟩, hu⟩ := h z.val z.property
  exact ⟨⟨k, hk⟩, Subtype.ext hψ, fun l hl =>
    Subtype.ext (hu _ ⟨l.property, congrArg Subtype.val hl⟩)⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
