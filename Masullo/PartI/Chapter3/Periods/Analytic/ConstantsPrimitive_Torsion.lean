module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Homological

/-!
# The differential annihilates derived reduction

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The endomorphism factors through the cone of the identity.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (q : ℕ)
local notation "ρ" => (Masullo.ADIV.PrimeComparison.FiniteFixed.reduction (C := C) q)
local notation "D" => (derivedReduction (C := C) q)


private theorem nullCone (K : CochainComplex C ℤ) :
    q • 𝟙 (Q.obj (mappingCone (q • 𝟙 K))) = 0 := by
  let u := q • 𝟙 K
  let i := mappingCone.map u (𝟙 K) u (𝟙 K) (by simp)
  let j := mappingCone.map (𝟙 K) u (𝟙 K) u (by simp)
  have hij : i ≫ j = q • 𝟙 (mappingCone u) := by
    ext k
    simp [mappingCone.ext_from_iff _ (k + 1) k rfl, i, j, mappingCone.map, u]
  have hz : Limits.IsZero (Q.obj (mappingCone (𝟙 K))) := by
    apply (Triangle.isZero₃_iff_isIso₁ _ (mappingCone_triangle_distinguished (𝟙 K))).mpr
    change IsIso (Q.map (𝟙 K))
    infer_instance
  have hw : Q.map (i ≫ j) = 0 := by
    rw [Functor.map_comp, hz.eq_of_tgt (Q.map i) 0, Limits.zero_comp]
  rw [hij, Functor.map_nsmul, CategoryTheory.Functor.map_id] at hw
  exact hw

/-- In the complex model the integer itself kills derived reduction. -/
theorem annihilate_reduction (X : DerivedCategory C) :
    q • 𝟙 ((D).obj X) = 0 := by
  let K := Q.objPreimage X
  let e : (D).obj X ≅ Q.obj (mappingCone (q • 𝟙 K)) :=
    (D).mapIso (Q.objObjPreimageIso X).symm ≪≫ (derivedReductionIso q).app K
  rw [← cancel_mono e.hom, Limits.zero_comp, Preadditive.nsmul_comp, Category.id_comp]
  exact (by
    have hn := congrArg (e.hom ≫ ·) (nullCone q K)
    rw [Preadditive.comp_nsmul, Category.comp_id, Limits.comp_zero] at hn
    exact hn)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
