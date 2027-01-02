module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_TaylorLift
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Comparison
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Limit

/-!
# Restriction of the scalar-extended limit

Paper: Complete I.3.5.1.1, p. 98. Taking the limit in Ŝ-algebras
recovers the previous model over ℋ together with every projection.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor

open CategoryTheory Limits Opposite
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "H₀" => algebraMap S Habiro h
local notation "hs" => algebraMap S Sh h
local notation "HA" => (CommAlgCat Habiro : Type 1)
local notation "SA" => (CommAlgCat Sh : Type 1)

open PrincipalTower Masullo.ADII.Scholze.RelativeTotal
open Masullo.Complete.CrystallineSite.TaylorSite

local notation "Q₀" n:max X:max => quotient H₀ n X
local notation "π₀" n:max X:max => project H₀ n X

local notation "HN" => (SimplexCategory ⥤ HA)
local notation "SN" => (SimplexCategory ⥤ SA)
local notation "U" => restrictAlgebras taylor
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U


attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

theorem restrictionLimits : PreservesLimits W := by
  have : PreservesLimits (forget HA) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Habiro)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  have : ReflectsLimits (forget HA) := reflectsLimits_of_reflectsIsomorphisms
  have : PreservesLimits (forget SA) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Sh)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  have : PreservesLimits (U ⋙ forget HA) := inferInstanceAs (PreservesLimits (forget SA))
  have : PreservesLimits U := preservesLimits_of_reflects_of_preserves U (forget HA)
  infer_instance

/-- The completion over Ŝ before totalization. -/
@[expose] def extendedLimit (X : HN) : SN := limit (extendTower X)

/-- The map induced by the original map over ℋ. -/
@[expose] def extendedLimitMap {X Y : HN} (f : X ⟶ Y) :
    extendedLimit X ⟶ extendedLimit Y :=
  lim.map (extendTowerMap f)

attribute [local instance] restrictionLimits
open HabiroFamily

/-- The old limit is recovered by restriction of scalars. -/
def extendedIdentification (X : HN) :
    taylorNerveLimit X ≅ (W).obj (extendedLimit X) :=
  lim.mapIso (@asIso _ _ _ _ _ (restrictTower_iso X)) ≪≫
    (preservesLimitIso W (extendTower X)).symm

theorem extendedIdentification_projection (X : HN) (n : ℕᵒᵖ) :
    (extendedIdentification X).hom ≫ (W).map (limit.π (extendTower X) n) =
      limit.π (tower H₀ X) n ≫ (restrictTower X).app n := by
  unfold extendedIdentification
  erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, preservesLimitIso_inv_π,
    Functor.mapIso_hom, limMap_π]
  rfl

theorem extendedIdentification_natural {X Y : HN} (f : X ⟶ Y) :
    taylorMap f ≫ (extendedIdentification Y).hom =
      (extendedIdentification X).hom ≫ (W).map (extendedLimitMap f) := by
  apply (cancel_mono (preservesLimitIso W (extendTower Y)).hom).mp
  apply limit.hom_ext
  intro n
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, preservesLimitIso_hom_π,
    extendedIdentification_projection, Category.assoc, ← CategoryTheory.Functor.map_comp, extendedLimitMap,
    limMap_π, CategoryTheory.Functor.map_comp, ← Category.assoc (extendedIdentification X).hom, extendedIdentification_projection,
    taylorMap, limMap_π_assoc, Category.assoc]
  exact congrArg (limit.π (tower H₀ X) n ≫ ·)
    (NatTrans.congr_app (restrictTower_natural f) n)

end Masullo.Complete.EInfinity.AbsoluteTaylor
