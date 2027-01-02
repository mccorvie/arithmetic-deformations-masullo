module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_ExtendedCone
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_TaylorLift
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Family

/-!
# Identifying the two completed families of algebras

Paper: Complete I.3.5.1.1, p. 98. The Taylor comparison of the systems
of quotient algebras identifies their limits over Ŝ and respects the
arrows from the original ℋ-algebras.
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

local notation "HB" => Hab.commonFunctor habiroData
local notation "SB" => Affine.commonFunctor
local notation "Q" Y:max => (Functor.obj HB Y : SimplexCategory ⥤ HA)
local notation "J" Y:max => (Functor.obj SB Y : SimplexCategory ⥤ SA)


attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory restrictionLimits

open HabiroFamily

/-- The limit comparison over the completed ground ring. -/
def comparisonLimit (Y : Sm) :
    extendedLimit (Q Y) ≅ completed hs (J Y) :=
  lim.mapIso (comparisonTower Y)

theorem comparisonLimit_projection (Y : Sm) (n : ℕᵒᵖ) :
    (comparisonLimit Y).hom ≫ limit.π (tower hs (J Y)) n =
      limit.π (extendTower (Q Y)) n ≫ (comparisonTower Y).hom.app n :=
  limMap_π (comparisonTower Y).hom n

theorem comparisonLimit_natural {Y Z : Sm} (f : Y ⟶ Z) :
    extendedLimitMap ((HB).map f) ≫ (comparisonLimit Z).hom =
      (comparisonLimit Y).hom ≫ (complete hs).map ((SB).map f) := by
  have h := congrArg lim.map (comparisonTower_natural f)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

/-- The unit of the extended limit, seen over the original ring. -/
def extendedUnit (X : HN) : X ⟶ (W).obj (extendedLimit X) :=
  taylorNerveUnit X ≫ (extendedIdentification X).hom

theorem extendedUnit_projection (X : HN) (n : ℕᵒᵖ) :
    extendedUnit X ≫ (W).map (limit.π (extendTower X) n) =
      (reductions H₀ X).π.app n ≫ (restrictTower X).app n := by
  erw [extendedUnit, Category.assoc, extendedIdentification_projection,
    ← Category.assoc, taylorNerveUnit_π]
  rfl

theorem extendedUnit_natural {X Y : HN} (g : X ⟶ Y) :
    extendedUnit X ≫ (W).map (extendedLimitMap g) = g ≫ extendedUnit Y := by
  rw [extendedUnit, Category.assoc, ← extendedIdentification_natural, ← Category.assoc,
    extendedUnit, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  apply limit.hom_ext
  intro n
  erw [Category.assoc, taylorMap, limMap_π, ← Category.assoc, taylorNerveUnit_π,
    Category.assoc, taylorNerveUnit_π, reductions_natural]

private theorem uniqueToLimit {X : HN} (F : ℕᵒᵖ ⥤ SN)
    (a b : X ⟶ (W).obj (limit F))
    (h : ∀ n, a ≫ (W).map (limit.π F n) = b ≫ (W).map (limit.π F n)) : a = b := by
  apply (cancel_mono (preservesLimitIso W F).hom).mp
  apply limit.hom_ext
  intro n
  rw [Category.assoc, Category.assoc, preservesLimitIso_hom_π, h]

theorem comparisonLimit_unit (Y : Sm) :
    extendedUnit (Q Y) ≫ (W).map (comparisonLimit Y).hom =
      taylorAlgebra Y ≫ (W).map (unit hs (J Y)) := by
  apply uniqueToLimit (tower hs (J Y))
  intro n
  have l : (W).map (comparisonLimit Y).hom ≫ (W).map (limit.π (tower hs (J Y)) n) =
      (W).map (limit.π (extendTower (Q Y)) n) ≫ (W).map ((comparisonTower Y).hom.app n) :=
    ((W).map_comp _ _).symm.trans ((congrArg (W).map
      (comparisonLimit_projection Y n)).trans ((W).map_comp _ _))
  have r : (W).map (unit hs (J Y)) ≫ (W).map (limit.π (tower hs (J Y)) n) =
      (W).map ((reductions hs (J Y)).π.app n) :=
    ((W).map_comp _ _).symm.trans (congrArg (W).map (unit_proj hs (J Y) n))
  erw [Category.assoc (extendedUnit (Q Y)), Category.assoc (taylorAlgebra Y), l, r,
    ← Category.assoc (extendedUnit (Q Y)), extendedUnit_projection,
    Category.assoc ((reductions H₀ (Q Y)).π.app n)]
  exact comparisonTower_projection Y n

end Masullo.Complete.EInfinity.AbsoluteTaylor
