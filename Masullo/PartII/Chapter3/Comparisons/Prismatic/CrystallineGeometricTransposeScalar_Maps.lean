module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricTransposeScalar_Sections
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricCochains

/-!
# Restriction on both ends of a transposed map

Complete II.3.8.2.1, pp. 208–209. The comparison of double constants is
induced by composition of exact functors. The comparison at the other
end uses the single-complex isomorphism in the small diagram category.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
open CategoryTheory CategoryTheory.Limits DerivedCategory Coherent Marked Evaluation
attribute [local instance] HasDerivedCategory.standard
universe u
variable {C : Type u} [SmallCategory C] {S : Type u} [CommRing S] (q : S →+* S)

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "sc" F:arg => HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0
local notation "s" => CochainComplex.singleFunctor _ (0 : ℤ)
local notation "D" => doubleConstant C S
local notation "F" => towerLift C S

section Exact

private theorem towerLimits (A : Type*) [Category* A] [HasFiniteLimits A]
    (G : A ⥤ A) [PreservesFiniteLimits G] :
    PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
      ((Functor.whiskeringRight C _ _).obj G)) where
  preservesFiniteLimits _ _ _ := inferInstance

private theorem towerColimits (A : Type*) [Category* A] [HasFiniteColimits A]
    (G : A ⥤ A) [PreservesFiniteColimits G] :
    PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
      ((Functor.whiskeringRight C _ _).obj G)) where
  preservesFiniteColimits _ _ _ := inferInstance

instance twist_finiteLimits : PreservesFiniteLimits (twist.{u,u+1} C q) :=
  towerLimits (C := C) _ (ModuleCat.restrictScalars.{u+1} q)

instance twist_finiteColimits : PreservesFiniteColimits (twist.{u,u+1} C q) :=
  towerColimits (C := C) _ (ModuleCat.restrictScalars.{u+1} q)

end Exact

variable (C) in
/-- Restricting modules and forming the constant diagram in both variables commute. -/
@[expose] def scalarSource :
    (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory ⋙ (D).mapDerivedCategory ≅
      (D).mapDerivedCategory ⋙ (twist.{u,u+1} C q).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{u+1} q) (D) ≪≫
    (Functor.mapDerivedCategoryCompIso (D) (twist.{u,u+1} C q)).symm

variable (T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S)

/-- On complexes, lift the single-complex comparison for the small restriction. -/
@[expose] def scalarSingle :
    (mc (twist.{u,u+1} C q)).obj ((mc (F)).obj ((s).obj T)) ≅
      (mc (F)).obj ((s).obj ((twist.{u,u} C q).obj T)) :=
  (mc (F)).mapIso ((sc (twist.{u,u} C q)).app T)

/-- Restriction of the lifted tower in degree zero. -/
@[expose] def scalarTarget :
    (twist.{u,u+1} C q).mapDerivedCategory.obj (Q.obj ((mc (F)).obj ((s).obj T))) ≅
      Q.obj ((mc (F)).obj ((s).obj ((twist.{u,u} C q).obj T))) :=
  (twist.{u,u+1} C q).mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso (scalarSingle q T)

section Factors

/-- Compute the source comparison on an actual complex. -/
theorem scalarSource_Q (X : CochainComplex (ModuleCat.{u+1} S) ℤ) :
    (scalarSource C q).hom.app (Q.obj X) ≫
        (twist.{u,u+1} C q).mapDerivedCategory.map ((D).mapDerivedCategoryFactors.hom.app X) ≫
        (twist.{u,u+1} C q).mapDerivedCategoryFactors.hom.app ((mc (D)).obj X) =
      (D).mapDerivedCategory.map ((ModuleCat.restrictScalars.{u+1} q).mapDerivedCategoryFactors.hom.app X) ≫
        (D).mapDerivedCategoryFactors.hom.app ((mc (ModuleCat.restrictScalars.{u+1} q)).obj X) := by
  erw [← scalarCompFactors, ← scalarCompFactors, scalarSource, Iso.trans_hom, NatTrans.comp_app,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl

/-- The target comparison uses the single-complex comparison before lifting. -/
theorem scalarTarget_hom :
    (scalarTarget q T).hom =
      (twist.{u,u+1} C q).mapDerivedCategoryFactors.hom.app ((mc (F)).obj ((s).obj T)) ≫
        Q.map (scalarSingle q T).hom := by
  rfl

end Factors

section Maps

/-- The universe lift and pointwise restriction give the same map on complexes
in either order. -/
theorem scalarLiftedMap {Y Y₂ : CochainComplex (ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S) ℤ} (a : Y ⟶ Y₂) :
    (mc (twist.{u,u+1} C q)).map ((mc (F)).map a) =
      (mc (F)).map ((mc (twist.{u,u} C q)).map a) := by
  ext1 n
  rfl

variable {T} {Z Z₀ : DerivedCategory (ModuleCat.{u+1} S)}

/-- Restrict a transposed map, identifying both ends with the objects for
the restricted source and tower. -/
@[expose] def scalarMap (a : (D).mapDerivedCategory.obj Z ⟶ Q.obj ((mc (F)).obj ((s).obj T))) :
    (D).mapDerivedCategory.obj ((ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.obj Z) ⟶
      Q.obj ((mc (F)).obj ((s).obj ((twist.{u,u} C q).obj T))) :=
  (scalarSource C q).hom.app Z ≫ (twist.{u,u+1} C q).mapDerivedCategory.map a ≫
    (scalarTarget q T).hom

theorem scalarMap_pre (g : Z₀ ⟶ Z)
    (a : (D).mapDerivedCategory.obj Z ⟶ Q.obj ((mc (F)).obj ((s).obj T))) :
    scalarMap q ((D).mapDerivedCategory.map g ≫ a) =
      (D).mapDerivedCategory.map ((ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.map g) ≫
        scalarMap q a := by
  unfold scalarMap
  have e := (scalarSource C q).hom.naturality g
  simp only [Functor.comp_map] at e
  rw [Functor.map_comp, Category.assoc, ← Category.assoc, ← e, Category.assoc]

/-- The source computation followed by restriction of a strict complex map. -/
theorem scalarSource_strict {X : CochainComplex (ModuleCat.{u+1} S) ℤ}
    {Y : CochainComplex (ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u+1} S) ℤ}
    (a : (mc (D)).obj X ⟶ Y) :
    (scalarSource C q).hom.app (Q.obj X) ≫
        (twist.{u,u+1} C q).mapDerivedCategory.map
          ((D).mapDerivedCategoryFactors.hom.app X ≫ Q.map a) ≫
        (twist.{u,u+1} C q).mapDerivedCategoryFactors.hom.app Y =
      (D).mapDerivedCategory.map ((ModuleCat.restrictScalars.{u+1} q).mapDerivedCategoryFactors.hom.app X) ≫
        (D).mapDerivedCategoryFactors.hom.app ((mc (ModuleCat.restrictScalars.{u+1} q)).obj X) ≫
          Q.map ((mc (twist.{u,u+1} C q)).map a) := by
  rw [Functor.map_comp, Category.assoc, Functor.mapDerivedCategoryFactors_hom_naturality,
    ← Category.assoc _ _ (Q.map _), ← Category.assoc _ _ (Q.map _), scalarSource_Q]
  exact Category.assoc _ _ _

private theorem appendStrict {A : Type*} [Category* A] {x y z y₁ z₁ w t : A}
    {a : x ⟶ y} {b : y ⟶ z} {c : z ⟶ w} {d : x ⟶ y₁} {e : y₁ ⟶ z₁} {f : z₁ ⟶ w}
    (h : a ≫ b ≫ c = d ≫ e ≫ f) (k : w ⟶ t) :
    a ≫ b ≫ c ≫ k = d ≫ e ≫ f ≫ k := by
  rw [← Category.assoc b, ← Category.assoc a, h, Category.assoc, Category.assoc]

/-- On a strict representative restriction acts termwise, followed by the
single-complex comparison for the small tower. -/
theorem scalarMap_strict {X : CochainComplex (ModuleCat.{u+1} S) ℤ}
    (a : (mc (D)).obj X ⟶ (mc (F)).obj ((s).obj T)) :
    scalarMap q (Z := Q.obj X) (T := T) ((D).mapDerivedCategoryFactors.hom.app X ≫ Q.map a) =
      (D).mapDerivedCategory.map ((ModuleCat.restrictScalars.{u+1} q).mapDerivedCategoryFactors.hom.app X) ≫
        (D).mapDerivedCategoryFactors.hom.app ((mc (ModuleCat.restrictScalars.{u+1} q)).obj X) ≫
          Q.map ((mc (twist.{u,u+1} C q)).map a) ≫ Q.map (scalarSingle q T).hom := by
  unfold scalarMap
  rw [scalarTarget_hom]
  exact appendStrict (scalarSource_strict q a) (Q.map (scalarSingle q T).hom)

end Maps

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
