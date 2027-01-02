module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Milnor
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Towers
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorBoundedBelow

/-!
# The derived limit on the derived category of towers

Complete, Theorem II.3.8.2.1, pp. 208–209.

The derived limit of towers is the right derived functor `towerLimit` of `lim`, defined on the
bounded below derived category of `ℕᵒᵖ ⥤ A`. Being a functor on this category it carries an
isomorphism of objects there to one isomorphism of derived limits. No triangle has to be
completed.

On a complex of injective towers it is the ordinary limit (`towerLimitIso`). The projections
`towerLimitLeg` are natural transformations to the derived evaluations.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open Opposite

variable {A : Type*} [Category* A] [Abelian A] [HasLimitsOfShape ℕᵒᵖ A]
  [HasDerivedCategory A] [HasDerivedCategory (ℕᵒᵖ ⥤ A)] [EnoughInjectives (ℕᵒᵖ ⥤ A)]

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "ew" j:arg => Functor.obj (evaluation ℕᵒᵖ A) j
local notation "limT" => (lim : (ℕᵒᵖ ⥤ A) ⥤ A)

variable (A) in
/-- The derived limit of towers, on the bounded below derived category of towers. -/
@[expose] def towerLimit : DerivedCategory.Plus (ℕᵒᵖ ⥤ A) ⥤ DerivedCategory.Plus A :=
  (limT).rightDerivedFunctorPlus

variable (A) in
/-- The map from the ordinary limit of a complex of towers to the derived limit. -/
@[expose] def towerLimitUnit : (limT).mapCochainComplexPlus ⋙ Plus.Q ⟶ Plus.Q ⋙ towerLimit A :=
  (limT).rightDerivedFunctorPlusUnit

section Model

/-- A bounded below complex of injective towers computes its derived limit by the
ordinary limit. -/
theorem towerLimitUnit_isIso (W : CochainComplex.Plus (ℕᵒᵖ ⥤ A)) [∀ q, Injective (W.obj.X q)] :
    IsIso ((towerLimitUnit A).app W) := by
  let L : CochainComplex (InjectiveObject (ℕᵒᵖ ⥤ A)) ℤ :=
    HomologicalComplex.liftObjectProperty _ W.obj (fun q => (inferInstance : Injective (W.obj.X q)))
  obtain ⟨b, hb⟩ := W.property
  have hL : L.IsStrictlyGE b := by
    rwa [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
  let L' : CochainComplex.Plus (InjectiveObject (ℕᵒᵖ ⥤ A)) := ⟨L, b, hL⟩
  exact inferInstanceAs (IsIso ((limT).rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι _).mapCochainComplexPlus.obj L')))

/-- The derived limit of a bounded below complex of injective towers, as an object of the
derived category of `A`. -/
@[expose] def towerLimitIso (W : CochainComplex.Plus (ℕᵒᵖ ⥤ A)) [∀ q, Injective (W.obj.X q)] :
    Q.obj ((mc (limT)).obj W.obj) ≅ Plus.ι.obj ((towerLimit A).obj (Plus.Q.obj W)) :=
  letI := towerLimitUnit_isIso W
  Plus.ι.mapIso (asIso ((towerLimitUnit A).app W))

/-- The computation is natural for maps of complexes of towers. -/
theorem towerLimitIso_naturality {W W' : CochainComplex.Plus (ℕᵒᵖ ⥤ A)}
    [∀ q, Injective (W.obj.X q)] [∀ q, Injective (W'.obj.X q)] (g : W ⟶ W') :
    Q.map ((mc (limT)).map g.hom) ≫ (towerLimitIso W').hom =
      (towerLimitIso W).hom ≫ Plus.ι.map ((towerLimit A).map (Plus.Q.map g)) :=
  congrArg (fun t => Plus.ι.map t) ((towerLimitUnit A).naturality g)

end Model

section Legs

-- An exact functor on complexes and on the bounded below derived category.
private def exactPlus {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    [Category* D] [Abelian D] [HasDerivedCategory D] (H : C ⥤ D) [H.Additive]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    H.mapCochainComplexPlus ⋙ Plus.Q ≅ Plus.Q ⋙ H.mapDerivedCategoryPlus :=
  NatIso.ofComponents (fun W => ObjectProperty.isoMk _ (H.mapDerivedCategoryFactors.app W.obj).symm)
    fun g => ObjectProperty.hom_ext _ (H.mapDerivedCategoryFactors.inv.naturality g.hom)

private def legTransformation (n : ℕᵒᵖ) : towerLimit A ⟶ (ew n).mapDerivedCategoryPlus :=
  (limT).rightDerivedFunctorPlus.rightDerivedDesc (limT).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ A)) _
    (Functor.whiskerRight (NatTrans.mapCochainComplexPlus (limitProjection n)) Plus.Q ≫
      (exactPlus (ew n)).hom)

/-- The projection from the derived limit of an object of the derived category of towers to the
derived evaluation at the level `n`. -/
def towerLimitLeg (n : ℕᵒᵖ) (X : DerivedCategory.Plus (ℕᵒᵖ ⥤ A)) :
    Plus.ι.obj ((towerLimit A).obj X) ⟶ ((underlying ℕᵒᵖ A).obj (Plus.ι.obj X)).obj n :=
  Plus.ι.map ((legTransformation n).app X)

/-- The projections are natural on the derived category of towers. -/
theorem towerLimitLeg_naturality (n : ℕᵒᵖ) {X X' : DerivedCategory.Plus (ℕᵒᵖ ⥤ A)} (g : X ⟶ X') :
    Plus.ι.map ((towerLimit A).map g) ≫ towerLimitLeg n X' =
      towerLimitLeg n X ≫ ((underlying ℕᵒᵖ A).map (Plus.ι.map g)).app n :=
  congrArg (fun t => Plus.ι.map t) ((legTransformation n).naturality g)

private theorem cancel_factor {C : Type*} [Category* C] {x y z w : C} {a : x ⟶ y} {b : y ⟶ z}
    {c : x ⟶ w} {i : w ⟶ z} {j : z ⟶ w} (h : a ≫ b = c ≫ i) (e : i ≫ j = 𝟙 _) :
    a ≫ b ≫ j = c := by
  rw [← Category.assoc, h, Category.assoc, e, Category.comp_id]

/-- On the ordinary limit of a complex of towers the projection is the projection of the limit. -/
theorem towerLimitLeg_unit (n : ℕᵒᵖ) (W : CochainComplex.Plus (ℕᵒᵖ ⥤ A)) :
    Plus.ι.map ((towerLimitUnit A).app W) ≫ towerLimitLeg n (Plus.Q.obj W) ≫
        (ew n).mapDerivedCategoryFactors.hom.app W.obj =
      Q.map ((NatTrans.mapHomologicalComplex (limitProjection n) (.up ℤ)).app W.obj) := by
  have h := (limT).rightDerivedFunctorPlus.rightDerived_fac_app
    (limT).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ A)) _
    (Functor.whiskerRight (NatTrans.mapCochainComplexPlus (limitProjection (A := A) n)) Plus.Q ≫
      (exactPlus (ew n)).hom) W
  have h' : Plus.ι.map ((towerLimitUnit A).app W) ≫ towerLimitLeg n (Plus.Q.obj W) =
      Q.map ((NatTrans.mapHomologicalComplex (limitProjection n) (.up ℤ)).app W.obj) ≫
        (ew n).mapDerivedCategoryFactors.inv.app W.obj := congrArg (fun t => Plus.ι.map t) h
  exact cancel_factor h' ((ew n).mapDerivedCategoryFactors.inv_hom_id_app W.obj)

end Legs

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
