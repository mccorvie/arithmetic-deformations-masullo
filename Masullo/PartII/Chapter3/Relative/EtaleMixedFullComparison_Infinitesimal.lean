module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Second
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Vertices

/-!
# Infinitesimal transport at the augmentation
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory AlgebraicGeometry Crystalline DividedPowers
open Masullo.PartII.Chapter2 (Chart)
open SpecialDiagonal SmoothLift
open scoped Simplicial Pointwise

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth g] (C : Chart g)
  (v : Derivation (A ⧸ G.I) (baseChartRing C) (baseChartRing C))

open PerfectTower CoefficientIdentification
variable {X : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
  (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

local notation "R" => baseChartRing C
local notation "targetD" => dualTarget R
local notation "P(" a ")" => basePresentation C a

open CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete II.3.5.2.2, p. 190. The infinitesimal point of the
actual completed double diagonal factors through the second PD order. -/
@[expose] def completedPoint :
    completedBaseRing N k C ⦋1⦌ →+* DualNumber R :=
  (point C v).toRingHom.comp (secondProjection C f N k ⦋1⦌)

/-- Both coefficient squares with the completed chart maps commute. -/
theorem completedPoint_square (i : Fin 2) :
    (vertex v i).comp (towerAugmentation N k C ⦋0⦌) =
      (completedPoint C v f N k).comp (completedBaseMap N k (𝟙 C) (face i)) := by
  apply RingHom.ext
  intro x
  exact (congrArg (vertex v i) (secondProjection_augmentation C f N k x).symm).trans
    ((point_face C v i _).symm.trans (congrArg (point C v).toRingHom
      (secondProjection_map C f N k (face i) x).symm))

variable [IsProper f]

/-- The direct image evaluated on the infinitesimal point. -/
@[expose] def firstOrder :
    DerivedCategory (ModuleCat.{u} (DualNumber R)) :=
  (totalDerivedExtensionScalars.{u,u,0} (completedPoint C v f N k)).functor.obj
    (completedComplex f N k C ⦋1⦌)

/-- The actual two transposed pullbacks are isomorphisms at this point. -/
theorem vertex_isIso (hG : G.IsICrystalline) (i : Fin 2) :
    IsIso (comparison N k f (𝟙 C) (face i) (completedPoint_square C v f N k i)) :=
  comparison_isIso N k f (𝟙 C) (face i) _ hG (finiteLevels (g := g) f)

/-- Both vertex identifications use the same de Rham augmentation. -/
@[expose] def vertexIso (hG : G.IsICrystalline) (i : Fin 2) :
    (totalDerivedExtensionScalars.{u,u,0} (vertex v i)).functor.obj
      (Stacks.DeRhamSmooth.affineDeRhamModel (pullback.snd f C.U.hom)) ≅ firstOrder C v f N k :=
  (totalDerivedExtensionScalars.{u,u,0} (vertex v i)).functor.mapIso
    (augmentationIso f N k hG C ⦋0⦌).symm ≪≫ @asIso _ _ _ _ _ (vertex_isIso C v f N k hG i)

/-- Paper: Complete II.3.5.2.2, p. 190. The infinitesimal stratification
in the convention p₁* → p₀* of II.2.2.2.2. -/
@[expose] def infinitesimal (hG : G.IsICrystalline) :
    (totalDerivedExtensionScalars.{u,u,0} (vertex v 1)).functor.obj
        (Stacks.DeRhamSmooth.affineDeRhamModel (pullback.snd f C.U.hom)) ≅
      (totalDerivedExtensionScalars.{u,u,0} (vertex v 0)).functor.obj
        (Stacks.DeRhamSmooth.affineDeRhamModel (pullback.snd f C.U.hom)) :=
  vertexIso C v f N k hG 1 ≪≫ (vertexIso C v f N k hG 0).symm

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
