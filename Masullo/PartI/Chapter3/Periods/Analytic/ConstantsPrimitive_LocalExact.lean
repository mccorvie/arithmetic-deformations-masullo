module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Sectionwise

/-!
# Testing exactness of module sheaves on local sections

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The image and surjectivity conditions only need local witnesses.
This permits the use of different covers for different roots.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {A : Type 1} [CommRing A]

local notation "M" => (ModuleCat A : Type 2)


/-- A local lifting criterion for short exactness of sheaves. -/
theorem short_of_local (S : ShortComplex (Sheaf J M))
    (hf : ∀ U : C, Function.Injective (S.f.hom.app (op U)))
    (hg : ∀ (U : C) (y : S.X₃.obj.obj (op U)), ∃ R ∈ J U,
      ∀ ⦃V : C⦄ (g : V ⟶ U), R g → ∃ x, S.g.hom.app (op V) x = S.X₃.obj.map g.op y)
    (hk : ∀ (U : C) (x : S.X₂.obj.obj (op U)), S.g.hom.app (op U) x = 0 →
      ∃ R ∈ J U, ∀ ⦃V : C⦄ (g : V ⟶ U), R g →
        ∃ a, S.f.hom.app (op V) a = S.X₂.obj.map g.op x) :
    S.ShortExact := by
  have hm : Mono S.f := by
    have : ∀ X, Mono (((sheafToPresheaf J _).map S.f).app X) :=
      fun X => (ModuleCat.mono_iff_injective _).mpr (hf X.unop)
    have : Mono ((sheafToPresheaf J _).map S.f) := NatTrans.mono_of_mono_app _
    exact (sheafToPresheaf J _).mono_of_mono_map this
  have he : Epi S.g := by
    have : Sheaf.IsLocallySurjective S.g := by
      refine ⟨fun {U} y => ?_⟩
      obtain ⟨R,hR,hl⟩ := hg U y
      exact J.superset_covering (fun _ g h => hl g h) hR
    exact Sheaf.epi_of_isLocallySurjective S.g
  refine ShortComplex.ShortExact.mk' ?_ hm he
  rw [ShortComplex.exact_iff_epi_toCycles]
  have hi : ∀ X, Function.Injective (S.iCycles.hom.app X) := fun X => by
    have : Mono ((sheafToPresheaf J _).map S.iCycles) := inferInstance
    exact (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp this X)
  have : Sheaf.IsLocallySurjective S.toCycles := by
    refine ⟨fun {U} c => ?_⟩
    obtain ⟨R,hR,hl⟩ := hk U (S.iCycles.hom.app (op U) c) (by
      change (S.iCycles ≫ S.g).hom.app (op U) c = 0
      rw [S.iCycles_g]
      rfl)
    refine J.superset_covering (fun V g h => ?_) hR
    obtain ⟨x,hx⟩ := hl g h
    refine ⟨x, hi (op V) ?_⟩
    change (S.toCycles ≫ S.iCycles).hom.app (op V) x = S.iCycles.hom.app (op V)
      (S.cycles.obj.map g.op c)
    rw [S.toCycles_i, hx]
    exact ConcreteCategory.congr_hom (S.iCycles.hom.naturality g.op).symm c
  exact Sheaf.epi_of_isLocallySurjective S.toCycles

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
