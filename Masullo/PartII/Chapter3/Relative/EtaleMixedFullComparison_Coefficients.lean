module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Crystal
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCoefficientIdentification

/-!
# The perfect complexes over the two-order coefficient rings
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift
open StacksDraft.Perfect (IsPerfect isPerfect_of_iso)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f] [IsProper f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

open CoefficientIdentification EffectivityUncompleted
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete (II.3.5.2.3), p. 188. The completed chart value expressed
over the actual limit of the two coefficient orders. -/
@[expose] def chartValue (C : Chart g) (a : SimplexCategory) :
    DerivedCategory (ModuleCat.{u} (completedRing N k C a.len)) :=
  (totalDerivedExtensionScalars.{u,u,0} (coefficientEquiv N k C a).toRingHom).functor.obj
    (completedComplex f N k C a)

/-- The arrow of the crystal over the map characterized at all finite orders. -/
@[expose] def chartComparison (t : C ⟶ D) (θ : a ⟶ b) :
    (totalDerivedExtensionScalars.{u,u,0} (coefficientMap N k t θ)).functor.obj
      (chartValue f N k C a) ⟶ chartValue f N k D b :=
  comparison N k f t θ (coefficient_square N k t θ)

theorem chart_perfect (hG : G.IsICrystalline) (C : Chart g) (a : SimplexCategory) :
    IsPerfect (chartValue f N k C a) :=
  extension_perfect N k f _ hG (finiteLevels (g := g) f)

theorem chart_cartesian (hG : G.IsICrystalline) (t : C ⟶ D) (θ : a ⟶ b) :
    IsIso (chartComparison f N k t θ) :=
  coefficient_comparison N k f t θ hG (finiteLevels (g := g) f)

theorem chart_id (C : Chart g) (a : SimplexCategory) :
    chartComparison f N k (𝟙 C) (𝟙 a) =
      extendId _ (coefficientMap_id N k C a) (chartValue f N k C a) :=
  comparison_id N k f (coefficientMap_id N k C a) (coefficient_square N k _ _)

theorem chart_comp {E : Chart g} {c : SimplexCategory}
    (t : C ⟶ D) (v : D ⟶ E) (θ : a ⟶ b) (η : b ⟶ c) :
    extendComp (coefficientMap_comp N k t v θ η) (chartValue f N k C a) ≫
      (totalDerivedExtensionScalars.{u,u,0} (coefficientMap N k v η)).functor.map
        (chartComparison f N k t θ) ≫ chartComparison f N k v η =
      chartComparison f N k (t ≫ v) (θ ≫ η) :=
  comparison_comp N k f t v θ η (coefficient_square N k t θ) (coefficient_square N k v η)
    (coefficientMap_comp N k t v θ η) (coefficient_square N k _ _)

/-- Paper: Complete II.3.5.2.2, p. 188. Both the adic and the factorial
precision may decrease along a substitution of charts and simplices. -/
theorem finite_cartesian (hG : G.IsICrystalline) :
    (∀ (C : Chart g) (a : SimplexCategory) (m r : ℕ+),
      IsPerfect ((totalDerivedExtensionScalars.{u,u,0} (finiteProjection N k C a m r)).functor.obj
        (completedComplex f N k C a))) ∧
    ∀ {C D : Chart g} {a b : SimplexCategory} (t : C ⟶ D) (θ : a ⟶ b)
      {m n r s : ℕ+} (hm : n ≤ m) (hr : s ≤ r),
        IsIso (comparison N k f t θ (finiteProjection_map N k t θ hm hr)) :=
  finite_crystal N k f hG (finiteLevels (g := g) f)

/-- Paper: Complete (II.3.5.2.6), pp. 188–190. The augmentation of the
actual derived completion is the de Rham direct image over the chart. -/
@[expose] def augmentationIso (hG : G.IsICrystalline) (C : Chart g) (a : SimplexCategory) :
    (totalDerivedExtensionScalars.{u,u,0} (towerAugmentation N k C a)).functor.obj
      (completedComplex f N k C a) ≅ Stacks.DeRhamSmooth.affineDeRhamModel (pullback.snd f C.U.hom) :=
  @asIso _ _ _ _ _ (augmentationRow_isIso N k f C a hG (finiteLevels (g := g) f)) ≪≫
    rowOneIso f C a

/-- The augmentation at any finite coordinate induces this same identification
over the chart functions on the two-order limit. -/
@[expose] def chartAugmentationIso (hG : G.IsICrystalline) (C : Chart g) (a : SimplexCategory)
    (m r : ℕ+) :
    (totalDerivedExtensionScalars.{u,u,0} ((EffectivityUncompleted.augmentation N k C a.len m r).comp
      (completedProjection N k C a.len m r))).functor.obj (chartValue f N k C a) ≅
        Stacks.DeRhamSmooth.affineDeRhamModel (pullback.snd f C.U.hom) :=
  let e : ((EffectivityUncompleted.augmentation N k C a.len m r).comp
      (completedProjection N k C a.len m r)).comp (coefficientEquiv N k C a).toRingHom =
      towerAugmentation N k C a := RingHom.ext (coefficientEquiv_augmentation N k C a m r)
  (@asIso _ _ _ _ _ (extendComp_isIso e (completedComplex f N k C a))).symm ≪≫
    augmentationIso f N k hG C a

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
