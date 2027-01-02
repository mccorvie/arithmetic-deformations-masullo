module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ApproximateTorsion

/-!
# Finiteness and the kernel of multiplication by p

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
To preserve the torsion estimate, apply the exact functor to the
kernel before extending scalars away from the noetherian base.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits ModuleCat

universe u v w t
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A]
    {X : ModuleCat.{w} R} {Y : ModuleCat.{t} A}


theorem finite_iso {Y : ModuleCat.{w} R} (e : X ≅ Y)
    (h : Module.Finite R X) : Module.Finite R Y :=
  Module.Finite.equiv e.toLinearEquiv

theorem finite_torsion_iff (n : ℕ) :
    (Submodule.torsionBy R X (n : R)).FG ↔ Module.Finite R (kernel (n • 𝟙 X) : ModuleCat.{w} R) := by
  have he : Submodule.torsionBy R X (n : R) = (n • 𝟙 X).hom.ker := by
    ext x
    rw [Submodule.mem_torsionBy_iff,Nat.cast_smul_eq_nsmul,LinearMap.mem_ker]
    rfl
  rw [he,← Module.Finite.iff_fg]
  let e := kernelIsoKer (n • 𝟙 X)
  exact ⟨finite_iso e.symm,finite_iso e⟩

theorem finitePair_iso (n : ℕ) {Z : ModuleCat.{w} R}
    (e : X ≅ Z) (h : finitePair (n : R) X) : finitePair (n : R) Z := by
  refine ⟨finite_iso e h.1,(finite_torsion_iff n).mpr ?_⟩
  let k := kernel.mapIso (n • 𝟙 X) (n • 𝟙 Z) e e (by
    rw [Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id])
  exact finite_iso k ((finite_torsion_iff n).mp h.2)

/-- An additive, left exact functor preserving finite generation
preserves the pair of bounds on a module and its n-torsion. -/
theorem finitePair_map (F : ModuleCat.{w} R ⥤ ModuleCat.{t} A) [F.Additive]
    [PreservesFiniteLimits F]
    (hf : ∀ V : ModuleCat.{w} R, Module.Finite R V → Module.Finite A (F.obj V)) (n : ℕ)
    (h : finitePair (n : R) X) : finitePair (n : A) (F.obj X) := by
  refine ⟨hf X h.1,(finite_torsion_iff n).mpr ?_⟩
  have hk := hf (kernel (n • 𝟙 X)) ((finite_torsion_iff n).mp h.2)
  have k := finite_iso (PreservesKernel.iso F (n • 𝟙 X)) hk
  exact finite_iso (kernel.mapIso (F.map (n • 𝟙 X)) (n • 𝟙 (F.obj X))
    (Iso.refl _) (Iso.refl _) (by
      rw [Iso.refl_hom,Category.comp_id,Category.id_comp,F.map_nsmul,F.map_id])) k

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
