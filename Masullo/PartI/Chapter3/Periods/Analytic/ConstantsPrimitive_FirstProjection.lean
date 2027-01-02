module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Torsion
public import StacksFrontier.Homology.DerivedIndexing.Basic

/-!
# The first finite quotient of a reduced tower

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The boundary of the map between the two finite quotients factors
through multiplication by p. This avoids choosing a functorial cone.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory Stacks.DerivedIndexing

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A : Type 1} [CommRing A]
    (H : DerivedCategory.Plus C ⥤ ModuleCat.{1} A) [H.IsHomological]
    (q : ℕ) (S T : ShortComplex C)

local notation "I" => DerivedCategory.Plus.singleFunctor C 0
local notation "F" => (I ⋙ H)

/-- When a transition becomes invertible, the first quotient embeds the
reduced cohomology of the tail in the cohomology of the first level. -/
theorem reduced_projection_injective (hS : S.ShortExact)
    (hq : ∀ X, q • 𝟙 (H.obj X) = 0) (u : S.X₂ ⟶ S.X₁)
    (hu : S.f ≫ u = q • 𝟙 S.X₁) (hi : IsIso ((F).map u)) :
    Function.Injective ((F).map S.g) := by
  have hz : (F).map S.f = 0 := by
    rw [← cancel_mono ((F).map u), ← Functor.map_comp, hu, Functor.map_nsmul,
      CategoryTheory.Functor.map_id, zero_comp]
    exact hq _
  apply (injective_iff_map_eq_zero _).mpr
  intro m hm
  obtain ⟨v,hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (H.map_distinguished_exact _ (singleTrianglePlus_distinguished hS)) m hm
  change (F).map S.f v = m at hv
  rw [hz] at hv
  exact hv.symm

/-- Under reduction, every class coming from the second finite stage
belongs to the image of the first quotient map. -/
theorem reduced_projection_image (hS : S.ShortExact) (hT : T.ShortExact)
    (hq : ∀ X, q • 𝟙 (H.obj X) = 0) (a : T ⟶ S)
    (b : T.X₁ ⟶ S.X₁) (ha : a.τ₁ = q • b)
    (m : (F).obj T.X₃) :
    ∃ v : (F).obj S.X₂, (F).map S.g v = (F).map a.τ₃ m := by
  let d := singleDeltaFunctorStructure (C := C)
  have hd := (d.δ_naturality hT hS a).symm
  have hz : (F).map a.τ₃ ≫ H.map (d.δ hS) = 0 := by
    rw [Functor.comp_map, ← Functor.map_comp]
    rw [hd, ha, Functor.map_nsmul, Functor.map_nsmul, Functor.map_comp, Functor.map_nsmul,
      ← Category.comp_id (H.map (((I).map b)⟦(1 : ℤ)⟧')),
      ← Preadditive.comp_nsmul, hq, comp_zero, comp_zero]
  exact (ShortComplex.moduleCat_exact_iff _).mp
    (H.map_distinguished_exact _ (rot_of_distTriang _ (d.distinguished hS)))
      _ (ConcreteCategory.congr_hom hz m)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
