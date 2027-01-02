module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_BaseChange

/-!
# Short exactness from the maps on sections

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A sequence of sheaves of modules that is short exact on all sections
is short exact in sheaves.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Trunc

open CategoryTheory CategoryTheory.Limits Opposite
variable {D : Type 1} [Category.{0} D] {J : GrothendieckTopology D}
    {A : Type 1} [CommRing A]


/-- Sufficient sectionwise test for a short exact sequence of sheaves of modules. -/
theorem short_of_sections (S : ShortComplex (Sheaf J (ModuleCat.{1} A)))
    (hf : ∀ X, Function.Injective (S.f.hom.app X))
    (hg : ∀ X, Function.Surjective (S.g.hom.app X))
    (hex : ∀ X x, S.g.hom.app X x = 0 → ∃ y, S.f.hom.app X y = x) :
    S.ShortExact := by
  have hm : Mono S.f := by
    have : ∀ X, Mono (((sheafToPresheaf J _).map S.f).app X) :=
      fun X => (ModuleCat.mono_iff_injective _).mpr (hf X)
    have : Mono ((sheafToPresheaf J _).map S.f) := NatTrans.mono_of_mono_app _
    exact (sheafToPresheaf J _).mono_of_mono_map this
  have he : Epi S.g := by
    have := Presheaf.isLocallySurjective_of_surjective J S.g.hom hg
    exact Sheaf.epi_of_isLocallySurjective S.g
  refine ShortComplex.ShortExact.mk' ?_ hm he
  rw [ShortComplex.exact_iff_epi_toCycles]
  have hi : ∀ X, Function.Injective (S.iCycles.hom.app X) := fun X => by
    have : Mono ((sheafToPresheaf J _).map S.iCycles) := inferInstance
    exact (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp this X)
  have : Presheaf.IsLocallySurjective J S.toCycles.hom :=
    Presheaf.isLocallySurjective_of_surjective J S.toCycles.hom fun X c => by
      obtain ⟨x, hx⟩ := hex X (S.iCycles.hom.app X c) (by
        change (S.iCycles ≫ S.g).hom.app X c = 0
        rw [S.iCycles_g]
        rfl)
      refine ⟨x, hi X ?_⟩
      change (S.toCycles ≫ S.iCycles).hom.app X x = _
      rw [S.toCycles_i]
      exact hx
  exact Sheaf.epi_of_isLocallySurjective S.toCycles

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Trunc
