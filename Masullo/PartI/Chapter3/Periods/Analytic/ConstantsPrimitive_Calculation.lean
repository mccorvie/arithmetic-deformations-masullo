module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Mate

/-!
# Reduction mate on representing complexes

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Compute the transpose against the ordinary unit of the scalar
adjunction. Both changes of complexes use their specified cone maps.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
open CategoryTheory CategoryTheory.Limits DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed
local notation:max "Cpx" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (G : D ⥤ C) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (p : ℕ)

variable {L : DerivedCategory C ⥤ DerivedCategory D} (a : L ⊣ G.mapDerivedCategory)

variable (F : C ⥤ D) [F.Additive] (η : 𝟭 C ⟶ F ⋙ G)
    (e : ∀ K : CochainComplex C ℤ, L.obj (Q.obj K) ⟶ Q.obj ((Cpx F).obj K))
local notation "u(" K ")" => NatTrans.app (NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)) K
attribute [local instance] mapCone_isIso

private theorem reduced_unit_representation
    (h : ∀ K : CochainComplex C ℤ, a.unit.app (Q.obj K) ≫ G.mapDerivedCategory.map (e K) ≫
      G.mapDerivedCategoryFactors.hom.app ((Cpx F).obj K) = Q.map (u(K)))
    (K : CochainComplex C ℤ) :
    a.unit.app (Q.obj ((reduction p).obj K)) ≫
      G.mapDerivedCategory.map (e ((reduction p).obj K) ≫ Q.map (mapCone F p K)) ≫
      G.mapDerivedCategoryFactors.hom.app ((reduction p).obj ((Cpx F).obj K)) ≫
      Q.map (mapCone G p ((Cpx F).obj K)) = Q.map ((reduction p).map (u(K))) := by
  have hn := G.mapDerivedCategoryFactors.hom.naturality (mapCone F p K)
  simp only [Functor.comp_map] at hn
  rw [G.mapDerivedCategory.map_comp, Category.assoc,
    ← Category.assoc (G.mapDerivedCategory.map (Q.map _)), hn,
    Category.assoc, ← Category.assoc (G.mapDerivedCategory.map (e _)), ← Category.assoc,
    h, ← Q.map_comp, ← Q.map_comp, mapCone_unit]

/-- The reduction mate agrees with the canonical map between the scalar
cones after the two changes of representatives. -/
theorem reductionMate_Q
    (h : ∀ K : CochainComplex C ℤ, a.unit.app (Q.obj K) ≫ G.mapDerivedCategory.map (e K) ≫
      G.mapDerivedCategoryFactors.hom.app ((Cpx F).obj K) = Q.map (u(K)))
    (K : CochainComplex C ℤ) :
    reductionMate G p a (Q.obj K) ≫
        (derivedReduction p).map (e K) ≫ (derivedReductionIso p).hom.app ((Cpx F).obj K) =
    L.map ((derivedReductionIso p).hom.app K) ≫ e ((reduction p).obj K) ≫ Q.map (mapCone F p K) := by
  apply (a.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    G.mapDerivedCategory.map_comp, ← Category.assoc, reductionMate_app, Category.assoc]
  apply (cancel_mono (G.mapDerivedCategoryFactors.hom.app ((reduction p).obj ((Cpx F).obj K)) ≫
    Q.map (mapCone G p ((Cpx F).obj K)))).mp
  simp only [Category.assoc, Functor.comp_obj]
  rw [reduced_unit_representation G p a F η e h]
  exact reduced_map_representation G p _ _ _ (h K)

/-- If the left adjoint is computed degreewise on complexes and its unit
is the given degreewise transformation, its reduction mate is invertible. -/
theorem reductionMate_isIso_of_representatives
    (h : ∀ K : CochainComplex C ℤ, a.unit.app (Q.obj K) ≫ G.mapDerivedCategory.map (e K) ≫
      G.mapDerivedCategoryFactors.hom.app ((Cpx F).obj K) = Q.map (u(K)))
    (he : ∀ K, IsIso (e K)) (X : DerivedCategory C) :
    IsIso (reductionMate G p a X) := by
  have hK (K : CochainComplex C ℤ) : IsIso (reductionMate G p a (Q.obj K)) := by
    have h₁ := he K
    have h₂ := he ((reduction p).obj K)
    rw [← isIso_comp_right_iff _ ((derivedReduction p).map (e K) ≫
      (derivedReductionIso p).hom.app ((Cpx F).obj K)),
      reductionMate_Q G p a F η e h]
    infer_instance
  let i := Q.objObjPreimageIso X
  have := hK (Q.objPreimage X)
  rw [← isIso_comp_left_iff (L.map ((derivedReduction p).map i.hom)) _,
    reductionMate_natural]
  infer_instance

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
