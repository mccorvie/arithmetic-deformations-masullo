module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Coefficients

/-!
# The crystal of perfect complexes on the factorial site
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

/-- Paper: Complete II.3.5.2.2, p. 190. Value on the indicated affine
étale object at the indicated adic precision. -/
@[expose] def siteValue (i : (EtaleChart g N k × ℕ+)ᵒᵖ) :
    DerivedCategory (ModuleCat.{u} ((O).obj i)) :=
  (totalDerivedExtensionScalars.{u,u,0} (siteProjection N k i.unop.1 i.unop.2)).functor.obj
    (completedComplex f N k i.unop.1.index.1.1 i.unop.1.index.1.2)

variable {i j l : (EtaleChart g N k × ℕ+)ᵒᵖ}

/-- The cartesian comparison over the actual arrow of the coefficient
presheaf, allowing all indices and the affine étale object to vary. -/
@[expose] def siteComparison (t : i ⟶ j) :
    (totalDerivedExtensionScalars.{u,u,0} ((O).map t).hom).functor.obj (siteValue f N k i) ⟶
      siteValue f N k j :=
  comparison N k f t.unop.1.indices.1.1 t.unop.1.indices.1.2 (site_square N k t)

theorem site_perfect (hG : G.IsICrystalline) (i : (EtaleChart g N k × ℕ+)ᵒᵖ) :
    IsPerfect (siteValue f N k i) :=
  (site_cartesian N k f hG (finiteLevels (g := g) f)).1 _ _

theorem site_change (hG : G.IsICrystalline) (t : i ⟶ j) :
    IsIso (siteComparison f N k t) :=
  (site_cartesian N k f hG (finiteLevels (g := g) f)).2 t

theorem siteRing_id (i : (EtaleChart g N k × ℕ+)ᵒᵖ) :
    ((O).map (𝟙 i)).hom = RingHom.id _ :=
  congrArg CommRingCat.Hom.hom ((O).map_id i)

theorem siteRing_comp (t : i ⟶ j) (v : j ⟶ l) :
    ((O).map v).hom.comp ((O).map t).hom = ((O).map (t ≫ v)).hom :=
  congrArg CommRingCat.Hom.hom ((O).map_comp t v).symm

/-- Identity law over the identity of the coefficient presheaf. -/
theorem site_id (i : (EtaleChart g N k × ℕ+)ᵒᵖ) :
    siteComparison f N k (𝟙 i) =
      extendId _ (siteRing_id N k i) (siteValue f N k i) :=
  comparison_id N k f (siteRing_id N k i) (site_square N k (𝟙 i))

/-- Composition law over the composite of two arbitrary site arrows. -/
theorem site_comp (t : i ⟶ j) (v : j ⟶ l) :
    extendComp (siteRing_comp N k t v) (siteValue f N k i) ≫
      (totalDerivedExtensionScalars.{u,u,0} ((O).map v).hom).functor.map (siteComparison f N k t) ≫
        siteComparison f N k v = siteComparison f N k (t ≫ v) :=
  comparison_comp N k f t.unop.1.indices.1.1 v.unop.1.indices.1.1
    t.unop.1.indices.1.2 v.unop.1.indices.1.2 (site_square N k t) (site_square N k v)
    (siteRing_comp N k t v) (site_square N k (t ≫ v))

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
