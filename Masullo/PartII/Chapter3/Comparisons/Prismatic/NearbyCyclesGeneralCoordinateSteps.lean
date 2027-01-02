module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralCoordinates

/-!
# Precision transitions in the two canonical arc identifications
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal

open NearbyCoverage NearbyCriterion DerivedCategory ArcTopology AdicConstants
attribute [local instance] HasDerivedCategory.standard

variable (X : PadicFormalTarget P) (o : P.obj.prism.Orientation)
local notation:max "C₀" r:arg => modelCoefficients X ((Subtype.val p) ^ (PNat.val r))
local notation:max "K" r:arg => Functor.obj Q (fixedPresheaf P X r)
local notation "F" => Functor.mapDerivedCategory (formalSheaf X)
local notation "L" => Functor.mapDerivedCategory (analyticPull X)
local notation "G" => Functor.rightDerivedFunctor (genericSections X)

/-- The coefficient map on the common formal arc sections. -/
@[expose] def arcStep (r : ℕ+) :
    (F).obj ((arcSections X).obj (C₀ (r+1))) ⟶ (F).obj ((arcSections X).obj (C₀ r)) :=
  (F).map ((arcSections X).map (modelConstantStep P X r))

private theorem step {B E I : Type*} [Category* B] [Category* E] [Category* I]
    (U : B ⥤ I) (V : E ⥤ B) {a b : B} {c d e f : E}
    (x : a ⟶ V.obj c) (y : b ⟶ V.obj d) (i : c ≅ e) (j : d ≅ f)
    (s : a ⟶ b) (t : c ⟶ d) (h : s ≫ y = x ≫ V.map t) :
    U.map s ≫ U.map y ≫ (V ⋙ U).map j.hom =
      (U.map x ≫ (V ⋙ U).map i.hom) ≫ (V ⋙ U).map (i.inv ≫ t ≫ j.hom) := by
  rw [← assoc, ← U.map_comp, h, U.map_comp, assoc, assoc, ← (V ⋙ U).map_comp,
    i.hom_inv_id_assoc, (V ⋙ U).map_comp]
  rfl

theorem arcNearby_step (hp : DeltaRing.IsPerfect p.val A) (hs : SmoothPadic P X) (r : ℕ+) :
    arcStep X r ≫ (arcNearby X o hp hs r).hom =
      (arcNearby X o hp hs (r+1)).hom ≫ RpsiStep P hp X hs r := by
  have h : (arcSections X).map (modelConstantStep P X r) ≫
      genericComparison X (p.val ^ r.val) = genericComparison X (p.val ^ (r+1).val) ≫
        (G).map ((L).map (modelConstantStep P X r)) := by
    rw [modelConstantStep_eq]
    exact genericComparison_coefficients X _ (reduction p.val r)
  exact step (F) (G) _ _
    (((analyticPull X).mapDerivedCategorySingleFunctor 0).app
      ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ (r+1).val)))))
    (((analyticPull X).mapDerivedCategorySingleFunctor 0).app
      ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ r.val)))))
    _ _ h

theorem fixedArc_step (hp : DeltaRing.IsPerfect p.val A) (hs : SmoothPadic P X) (r : ℕ+) :
    (fixedArc X o hp hs (r+1)).hom ≫ arcStep X r =
      fixedStep P X hs r o ≫ (fixedArc X o hp hs r).hom := by
  have h := congrArg (F).map (fixedToConstants_step X o hp r)
  exact ((F).map_comp (fixedToConstants X o hp (r+1))
    ((arcSections X).map (modelConstantStep P X r))).symm.trans
      (h.trans ((F).map_comp (Q.map (fixedPresheafStep P X r)) (fixedToConstants X o hp r)))

end Masullo.Foundations.PrismaticSite.NearbyAssembly
