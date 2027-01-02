module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricTransposeScalar_Maps

/-!
# Restricting the transpose on the whole PD tower

Complete II.3.8.2.1, pp. 208–209. Cancel the localized augmentation
on the restricted complex before comparing the repeated evaluation cones.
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

section Cones

local notation "c" => Functor.const ℕᵒᵖ
local notation "W" => Functor.obj (Functor.whiskeringRight C (ModuleCat S) (ModuleCat S))
  (ModuleCat.restrictScalars q)
local notation "L" => largeLimit C S
local notation "e" => NatTrans.mapHomologicalComplex (repeatedCone C S) (ComplexShape.up ℤ)
local notation:max "ex" G:arg => NatIso.mapHomologicalComplex
  (preservesLimitNatIso (J := C) G) (ComplexShape.up ℤ)

variable {P : C ⥤ ModuleCat.{u} S} {X : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ}
    (i : (s).obj P ⟶ X) [QuasiIso i]

private def coneLeg :
    (mc (F)).obj ((s).obj ((c).obj P)) ⟶ (mc (F)).obj ((mc (c)).obj X) :=
  (mc (F)).map ((sc (c)).inv.app P ≫ (mc (c)).map i)

private theorem coneLeg_iso : IsIso (Q.map (coneLeg i)) := by
  unfold coneLeg
  rw [Functor.map_comp, Q.map_comp]
  infer_instance


private theorem cancelLeg {A : Type*} [Category* A] {a b x y z : A}
    (g : a ⟶ b) (h : b ⟶ x) (j : y ⟶ x) [IsIso j] (k : y ≅ z) :
    (g ≫ h ≫ (asIso j).inv ≫ k.hom) ≫ (k.inv ≫ j) = g ≫ h := by
  rw [Category.assoc, Category.assoc, Category.assoc, k.hom_inv_id_assoc,
    asIso_inv, IsIso.inv_hom_id, Category.comp_id]

private theorem coneLeg_value :
    coneValue i ≫ Q.map (coneLeg i) =
      (D).mapDerivedCategoryFactors.hom.app ((mc (L)).obj X) ≫ Q.map ((e).app X) := by
  unfold coneLeg
  rw [Functor.map_comp, Q.map_comp]
  exact cancelLeg _ _ _ (Q.mapIso ((mc (F)).mapIso ((sc (c)).app P)))

private theorem repeatSingle :
    (sc (c)).inv.app ((W).obj P) ≫ (mc (c)).map ((sc (W)).inv.app P) =
      (sc (twist.{u,u} C q)).inv.app ((c).obj P) ≫
        (mc (twist.{u,u} C q)).map ((sc (c)).inv.app P) := by
  rw [← HomologicalComplex.singleMapHomologicalComplex_comp_inv_app,
    ← HomologicalComplex.singleMapHomologicalComplex_comp_inv_app]
  rfl

private theorem composeLeg {A : Type*} [Category* A] {a b x y z : A} (k : a ≅ b)
    {g : b ⟶ x} {h : x ⟶ y} {j : a ⟶ y} (w : g ≫ h = k.inv ≫ j) (t : y ⟶ z) :
    k.hom ≫ g ≫ h ≫ t = j ≫ t := by
  rw [← Category.assoc g, w, Category.assoc, k.hom_inv_id_assoc]

private theorem repeatLeg :
    (sc (twist.{u,u} C q)).hom.app ((c).obj P) ≫
        (sc (c)).inv.app ((W).obj P) ≫
        (mc (c)).map ((sc (W)).inv.app P ≫ (mc (W)).map i) =
      (mc (twist.{u,u} C q)).map ((sc (c)).inv.app P ≫ (mc (c)).map i) := by
  rw [(mc (c)).map_comp, (mc (twist.{u,u} C q)).map_comp]
  exact composeLeg ((sc (twist.{u,u} C q)).app ((c).obj P))
    (repeatSingle q (P := P)) ((mc (c)).map ((mc (W)).map i))

/-- Lift a map out of a single complex, transporting its domain along the
single-complex comparison for restriction. -/
theorem singleLeg {T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S}
    {Y : CochainComplex (ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S) ℤ}
    (a : (s).obj T ⟶ Y)
    (b : (s).obj ((twist.{u,u} C q).obj T) ⟶ (mc (twist.{u,u} C q)).obj Y)
    (h : (sc (twist.{u,u} C q)).hom.app T ≫ b = (mc (twist.{u,u} C q)).map a) :
    (scalarSingle q T).hom ≫ (mc (F)).map b =
      (mc (twist.{u,u+1} C q)).map ((mc (F)).map a) := by
  have k := congrArg (mc (F)).map h
  rw [(mc (F)).map_comp] at k
  rw [scalarLiftedMap]
  exact k

private theorem legComparison {T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S}
    {Y : CochainComplex (ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S) ℤ}
    (a : (s).obj T ⟶ Y)
    (b : (s).obj ((twist.{u,u} C q).obj T) ⟶ (mc (twist.{u,u} C q)).obj Y)
    (h : (sc (twist.{u,u} C q)).hom.app T ≫ b = (mc (twist.{u,u} C q)).map a) :
    (scalarTarget q T).hom ≫ Q.map ((mc (F)).map b) =
      (twist.{u,u+1} C q).mapDerivedCategory.map (Q.map ((mc (F)).map a)) ≫
        (twist.{u,u+1} C q).mapDerivedCategoryFactors.hom.app ((mc (F)).obj Y) := by
  rw [scalarTarget_hom, Functor.mapDerivedCategoryFactors_hom_naturality, Category.assoc]
  have k := congrArg Q.map (singleLeg q a b h)
  rw [Q.map_comp] at k
  exact congrArg (_ ≫ ·) k

private theorem pasteLeg {A B : Type*} [Category* A] [Category* B]
    (G : A ⥤ B) {a b d : A} {x y z : B} (l : x ⟶ G.obj a)
    (f : a ⟶ b) (g : b ⟶ d) (r : a ⟶ d)
    (m : G.obj b ⟶ y) (n : y ⟶ z) (p : G.obj d ⟶ z)
    (hf : f ≫ g = r) (hg : m ≫ n = G.map g ≫ p) :
    (l ≫ G.map f ≫ m) ≫ n = l ≫ G.map r ≫ p := by
  rw [Category.assoc, Category.assoc, hg, ← Functor.map_comp_assoc, hf]

private theorem legTarget :
    (scalarTarget q ((c).obj P)).hom ≫
        Q.map (coneLeg (P := (W).obj P) ((sc (W)).inv.app P ≫ (mc (W)).map i)) =
      (twist.{u,u+1} C q).mapDerivedCategory.map (Q.map (coneLeg i)) ≫
        (twist.{u,u+1} C q).mapDerivedCategoryFactors.hom.app
          ((mc (F)).obj ((mc (c)).obj X)) :=
  legComparison q (T := (c).obj P) (Y := (mc (c)).obj X)
    ((sc (c)).inv.app P ≫ (mc (c)).map i)
    ((sc (c)).inv.app ((W).obj P) ≫ (mc (c)).map ((sc (W)).inv.app P ≫ (mc (W)).map i))
    (repeatLeg q i)

private theorem coneLeg_scalar :
    scalarMap q (Z := Q.obj ((mc (L)).obj X)) (T := (c).obj P) (coneValue i) ≫
        Q.map (coneLeg ((sc (W)).inv.app P ≫ (mc (W)).map i)) =
      (D).mapDerivedCategory.map
        ((ModuleCat.restrictScalars.{u+1} q).mapDerivedCategoryFactors.hom.app ((mc (L)).obj X)) ≫
      (D).mapDerivedCategoryFactors.hom.app
        ((mc (ModuleCat.restrictScalars.{u+1} q)).obj ((mc (L)).obj X)) ≫
      Q.map ((mc (twist.{u,u+1} C q)).map ((e).app X)) := by
  exact (pasteLeg (twist.{u,u+1} C q).mapDerivedCategory
    ((scalarSource C q).hom.app (Q.obj ((mc (L)).obj X))) _ _ _ _ _ _
    (coneLeg_value i) (legTarget q i)).trans (scalarSource_strict q (C := C)
      (X := (mc (L)).obj X) (Y := (mc (F)).obj ((mc (c)).obj X)) ((e).app X))

/-- The normalized restriction of the evaluation cone on any representative
uses the comparison for ordinary limits and the restricted augmentation. -/
theorem scalarMap_coneValue :
    scalarMap q (Z := Q.obj ((mc (L)).obj X)) (T := (c).obj P) (coneValue i) =
      (D).mapDerivedCategory.map
        ((ModuleCat.restrictScalars.{u+1} q).mapDerivedCategoryFactors.hom.app ((mc (L)).obj X) ≫
          Q.map ((mc (ModuleCat.uliftFunctor.{u+1,u} S)).map ((ex (ModuleCat.restrictScalars.{u} q)).hom.app X))) ≫
        coneValue ((sc (W)).inv.app P ≫ (mc (W)).map i) := by
  let j := (sc (W)).inv.app P ≫ (mc (W)).map i
  have := coneLeg_iso j
  apply (cancel_mono (Q.map (coneLeg j))).mp
  dsimp only [j]
  refine (coneLeg_scalar q i).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  erw [coneLeg_value j, (D).mapDerivedCategory.map_comp, Category.assoc]
  erw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc, ← Q.map_comp,
    repeatedCone_restrict q X]
  rfl

end Cones

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
