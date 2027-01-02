module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Site
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Composition

/-!
# Cohomology on the factorial site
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

open Masullo.PartII.Chapter2 (EtaleChart)
open ADIV.CompletionBridge Opposite

local notation "O" => crystalCoefficientRings g N k

variable {i j l : (EtaleChart g N k × ℕ+)ᵒᵖ}

/-- Semilinear site restriction whose transpose is the given comparison. -/
@[expose] def siteArrow (t : i ⟶ j) :
    siteValue f N k i ⟶
      (ModuleCat.restrictScalars ((O).map t).hom).mapDerivedCategory.obj (siteValue f N k j) :=
  transfer (site_square N k t) (completedBaseChange f N k t.unop.1.indices.1.1 t.unop.1.indices.1.2)

theorem siteArrow_base (hG : G.IsICrystalline) (t : i ⟶ j) :
    PerfectTower.IsBaseChange ((O).map t).hom (siteArrow f N k t) :=
  (isBaseChange_iff _).mpr (site_change f N k hG t)

theorem siteArrow_id (i : (EtaleChart g N k × ℕ+)ᵒᵖ) :
    siteArrow f N k (𝟙 i) = scalarId _ (siteRing_id N k i) (siteValue f N k i) := by
  let C := i.unop.1.index.1.1
  let a := i.unop.1.index.1.2
  change transfer (site_square N k (𝟙 i)) (completedBaseChange f N k (𝟙 C) (𝟙 a)) = _
  rw [completedBaseChange_id]
  exact transfer_id (completedBaseMap_id N k C a) (siteRing_id N k i) (site_square N k (𝟙 i)) _

theorem siteArrow_comp (t : i ⟶ j) (v : j ⟶ l) :
    scalarComp (siteRing_comp N k t v) (siteArrow f N k t) (siteArrow f N k v) =
      siteArrow f N k (t ≫ v) := by
  unfold siteArrow
  refine (transfer_comp (site_square N k t) (site_square N k v)
    (completedBaseMap_comp N k t.unop.1.indices.1.1 v.unop.1.indices.1.1
      t.unop.1.indices.1.2 v.unop.1.indices.1.2) (siteRing_comp N k t v) (site_square N k (t ≫ v)) _ _).trans ?_
  exact congrArg (transfer (site_square N k (t ≫ v))) (completedBaseChange_comp f N k _ _ _ _)

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. The actual cohomology modules
and induced semilinear restrictions on all affine étale objects and precisions. -/
@[expose] def system (d : ℤ) : PresheafOfModules.{u} ((O) ⋙ forget₂ _ RingCat) where
  obj i := (homologyFunctor _ d).obj (siteValue f N k i)
  map t := Cohomology.change _ d (siteArrow f N k t)
  map_id i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [siteArrow_id]
    exact Cohomology.change_id d _ (siteRing_id N k i) _ x
  map_comp t v := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [← siteArrow_comp]
    exact Cohomology.change_comp d (siteRing_comp N k t v) _ _ x

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
