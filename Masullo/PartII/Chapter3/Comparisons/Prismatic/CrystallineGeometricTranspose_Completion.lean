module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricTranspose_Model
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# The completion cone in the double diagram category

Complete II.3.8.2.1, p. 208. Normalize the comparison on the constant
tower. There the projection is a split inverse to an isomorphism, so
cancellation is valid. Pass to every completion cone by naturality.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite Coherent Evaluation Marked
attribute [local instance] HasDerivedCategory.standard largeModules_limits

universe u

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)
variable {C : Type u} [SmallCategory C] {V : Type u} [CommRing V]

local notation "L" => largeLimit C V
local notation "lw" => Functor.obj (Functor.whiskeringRight ℕᵒᵖ _ _) (L)
local notation "D" => doubleConstant C V
local notation "R" => doubleLimit C V
local notation "U" => towerLift C V

variable {P : C ⥤ ModuleCat.{u} V} (K : InjectiveResolution P)

section Constant

instance constantAdditive :
    (Functor.const ℕᵒᵖ : (C ⥤ ModuleCat.{u} V) ⥤ _).Additive where
  map_add := rfl

instance constantLimits :
    PreservesFiniteLimits (Functor.const ℕᵒᵖ : (C ⥤ ModuleCat.{u} V) ⥤ _) where
  preservesFiniteLimits _ _ _ := inferInstance

instance constantColimits :
    PreservesFiniteColimits (Functor.const ℕᵒᵖ : (C ⥤ ModuleCat.{u} V) ⥤ _) where
  preservesFiniteColimits _ _ _ := inferInstance

variable (P) in
private theorem exactId :
    (ShortComplex.mk _ _ (constant_zero (𝟙 ((Functor.const ℕᵒᵖ).obj P)))).ShortExact := by
  refine (tower_shortExact (Y := fun _ => P) (fun _ => 𝟙 P) (fun _ => 𝟙 P)
    (fun _ => Category.id_comp _) (fun _ _ => Function.surjective_id)
    (fun _ _ h => h 0) ?_).choose_spec
  intro i y hy
  refine ⟨y 0, fun n => ?_⟩
  change y 0 = y n
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (hy n).symm

variable (I : InjectiveResolution ((Functor.const ℕᵒᵖ).obj P))

private theorem extensionZero {φ : (mc (Functor.const ℕᵒᵖ)).obj K.cochainComplex ⟶ I.cochainComplex} (h : Extends (𝟙 ((Functor.const ℕᵒᵖ).obj P)) K I φ) :
    Q.map ((mc (L)).map ((mc ((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ)))).map φ)) ≫
        Q.map ((mc (L)).map (imageComplexIso ((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ))) I).hom) =
      resolvedMap (L) (𝟙 P) K (levelResolution (op 0) I) := by
  let x : K.cochainComplex ⟶ (levelResolution (op 0) I).cochainComplex :=
    (mc ((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ)))).map φ ≫ (imageComplexIso ((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ))) I).hom
  have e : (mc ((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ)))).map
      ((HomologicalComplex.singleMapHomologicalComplex (Functor.const ℕᵒᵖ (C := C ⥤ ModuleCat.{u} V)) (.up ℤ) 0).hom.app P) =
      (HomologicalComplex.singleMapHomologicalComplex ((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ))) (.up ℤ) 0).inv.app ((Functor.const ℕᵒᵖ).obj P) := by
    refine HomologicalComplex.from_single_hom_ext ?_
    rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
    rfl
  have hx : Homotopy (K.ι' ≫ x)
      ((single).map (𝟙 P) ≫ (levelResolution (op 0) I).ι') := by
    have k := (((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ))).mapHomotopy h.some).compRight (imageComplexIso ((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ))) I).hom
    refine (Homotopy.ofEq ?_).trans (k.trans (Homotopy.ofEq ?_))
    · rw [(mc ((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ)))).map_comp, Category.assoc]
      rfl
    · erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp,
        (mc ((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ)))).map_comp, e, Category.assoc]
      exact (imageResolution_augmentation ((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ))) I).symm
  rw [resolvedMap_of_homotopy (L) _ _ _ x hx, ← Q.map_comp, ← (mc (L)).map_comp]
  rfl

private def strictApp {X : C ⥤ ModuleCat.{u} V} {T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V}
    (a : (Functor.const ℕᵒᵖ (C := C ⥤ ModuleCat.{u} V)).obj X ⟶ T) : (L).obj X ⟶ limit ((lw).obj T) :=
  limit.lift ((lw).obj T) ⟨(L).obj X, {
    app := fun n => (L).map (a.app n)
    naturality := fun i j f => by
      have e : a.app j = a.app i ≫ T.map f := (Category.id_comp _).symm.trans (a.naturality f)
      exact (Category.id_comp _).trans ((congrArg (L).map e).trans ((L).map_comp _ _)) }⟩

private theorem strictApp_leg {X : C ⥤ ModuleCat.{u} V} {T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V}
    (a : (Functor.const ℕᵒᵖ (C := C ⥤ ModuleCat.{u} V)).obj X ⟶ T) (j : ℕᵒᵖ) :
    strictApp a ≫ limit.π ((lw).obj T) j = (L).map (a.app j) :=
  limit.lift_π _ _

private def strictCone (φ : (mc (Functor.const ℕᵒᵖ (C := C ⥤ ModuleCat.{u} V))).obj K.cochainComplex ⟶ I.cochainComplex) :
    (mc (L)).obj K.cochainComplex ⟶ (mc (lim : (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) ⥤ _)).obj (towerComplex (L) I) where
  f q := strictApp (φ.f q)
  comm' i j _ := by
    refine limit.hom_ext (F := (lw).obj (I.cochainComplex.X j)) fun n => ?_
    have e : K.cochainComplex.d i j ≫ (φ.f j).app n =
        (φ.f i).app n ≫ (I.cochainComplex.d i j).app n := (NatTrans.congr_app (φ.comm i j) n).symm
    symm
    change ((L).map (K.cochainComplex.d i j) ≫ strictApp (φ.f j)) ≫ limit.π ((lw).obj (I.cochainComplex.X j)) n =
      (strictApp (φ.f i) ≫ limMap ((lw).map (I.cochainComplex.d i j))) ≫ limit.π ((lw).obj (I.cochainComplex.X j)) n
    rw [Category.assoc, strictApp_leg, Category.assoc, limMap_π, ← Category.assoc,
      strictApp_leg, ← (L).map_comp, e, (L).map_comp]
    rfl

private theorem strictZero {φ : (mc (Functor.const ℕᵒᵖ)).obj K.cochainComplex ⟶ I.cochainComplex} (h : Extends (𝟙 ((Functor.const ℕᵒᵖ).obj P)) K I φ) :
    Q.map (strictCone K I φ) ≫ Q.map (limitLevel (towerComplex (L) I) 0) ≫
      Q.map ((mc (L)).map (imageComplexIso ((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ))) I).hom) =
        resolvedMap (L) (𝟙 P) K (levelResolution (op 0) I) := by
  have e : strictCone K I φ ≫ limitLevel (towerComplex (L) I) 0 =
      (mc (L)).map ((mc ((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ)))).map φ) := by
    ext1 q
    exact strictApp_leg (φ.f q) (op 0)
  rw [← Category.assoc, ← Q.map_comp, e]
  exact extensionZero K I h

private theorem normalize {B : Type*} [Category* B] {x y z u v w : B}
    (d : x ≅ y) (s : z ≅ y) (m : x ≅ w) (f : x ⟶ z) (l : y ⟶ u)
    (a : u ⟶ v) (b : v ⟶ w) (c : z ⟶ v)
    (hd : d.hom ≫ l ≫ a ≫ b ≫ 𝟙 _ = m.hom)
    (hs : s.hom ≫ l ≫ a = c) (hf : f ≫ c ≫ b = m.hom) :
    d.hom = f ≫ s.hom := by
  rw [Category.comp_id] at hd
  have h : (f ≫ s.hom) ≫ l ≫ a ≫ b = m.hom := by
    rw [Category.assoc, ← Category.assoc l, ← Category.assoc s.hom, hs, hf]
  have e : l ≫ a ≫ b = d.inv ≫ m.hom := by rw [← hd, d.inv_hom_id_assoc]
  rw [e] at hd h
  exact (cancel_mono _).mp (hd.trans h.symm)

private theorem comparisonId {φ : (mc (Functor.const ℕᵒᵖ)).obj K.cochainComplex ⟶ I.cochainComplex} (h : Extends (𝟙 ((Functor.const ℕᵒᵖ).obj P)) K I φ) :
    (derivedLimitComparison (L) (𝟙 ((Functor.const ℕᵒᵖ).obj P)) (exactId P) K I).hom =
      Q.map (strictCone K I φ) ≫ (strictIso I).hom := by
  let J := levelResolution (op 0) I
  have hd := derivedLimitComparison_level (L) (𝟙 ((Functor.const ℕᵒᵖ).obj P)) (exactId P) K I 0 J
  have hi : resolvedMap (L) (𝟙 _) J J = 𝟙 _ := resolvedMap_id (L) J
  let W := towerPlus (L) I
  let a := ((evaluation ℕᵒᵖ (ModuleCat.{u+1} V)).obj (op (0 : ℕ))).mapDerivedCategoryFactors.hom.app
    (towerComplex (L) I)
  let b := Q.map ((mc (L)).map (imageComplexIso
    ((evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u} V)).obj (op (0 : ℕ))) I).hom)
  refine normalize _ _ (resolvedIso (L) (Iso.refl P) K J) _ (towerLimitLeg (op 0)
    (towerValuePlus (L) I)) a b (Q.map (limitLevel (towerComplex (L) I) 0)) ?_
    (towerLimitLeg_unit (op 0) W) (strictZero K I h)
  erw [← hi]
  exact hd

section Cone

variable (C V)

/-- The ordinary evaluation cone on a diagram, repeated unchanged at every precision. -/
@[expose] def repeatedCone :
    (L) ⋙ (D) ⟶ (Functor.const ℕᵒᵖ) ⋙ (U) :=
  Functor.whiskerRight
    (Functor.whiskerRight (constLimAdj (J := C) (C := ModuleCat.{u} V)).counit
      (diagramLift C V)) (Functor.const ℕᵒᵖ)

private theorem counit_component (T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u+1} V) (j : ℕᵒᵖ) (i : C) :
    (((doubleAdj C V).counit.app T).app j).app i =
      limit.π (T ⋙ lim) j ≫ limit.π (T.obj j) i := by
  unfold doubleAdj
  rw [Adjunction.comp_counit_app, NatTrans.comp_app, Adjunction.whiskerRight_counit_app_app]
  rfl

end Cone

private theorem exchange_component {X : C ⥤ ModuleCat.{u} V} {T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V}
    (a : (Functor.const ℕᵒᵖ).obj X ⟶ T) (j : ℕᵒᵖ) (i : C) :
    (strictApp a ≫ (modelExchange C V).inv.app T) ≫
        (((doubleAdj C V).counit.app ((U).obj T)).app j).app i =
      (ModuleCat.uliftFunctor.{u+1,u} V).map (limit.π X i) ≫
        (ModuleCat.uliftFunctor.{u+1,u} V).map ((a.app j).app i) := by
  have e : (modelExchange C V).inv.app T ≫ limit.π (((U).obj T) ⋙ lim) j =
      limit.π ((lw).obj T) j ≫ (largeLimitLift C V).inv.app (T.obj j) :=
    limMap_π ((towerLimitLift C V).inv.app T) j
  have r : (largeLimitLift C V).inv.app (T.obj j) ≫ limit.π (((U).obj T).obj j) i =
      (ModuleCat.uliftFunctor.{u+1,u} V).map (limit.π (T.obj j) i) :=
    preservesLimitIso_hom_π _ _ _
  erw [counit_component, Category.assoc, reassoc_of% e, Category.assoc, r,
    ← Category.assoc, strictApp_leg]
  exact ((ModuleCat.uliftFunctor.{u+1,u} V).map_comp _ _).symm.trans
    ((congrArg (ModuleCat.uliftFunctor.{u+1,u} V).map (limMap_π (a.app j) i)).trans
      ((ModuleCat.uliftFunctor.{u+1,u} V).map_comp _ _))

local notation "ct" => Functor.obj (Functor.const ℕᵒᵖ) P

/-- Raise the resolution unit of the completed diagram and repeat it in precision. -/
@[expose] def repeatedUnit :
    Q.obj ((mc (U)).obj ((mc (Functor.const ℕᵒᵖ)).obj ((single).obj P))) ≅
      Q.obj ((mc (U)).obj ((mc (Functor.const ℕᵒᵖ)).obj K.cochainComplex)) :=
  let e := asIso (Q.map ((mc (U)).map ((mc (Functor.const ℕᵒᵖ)).map K.ι')))
  e

/-- Transpose of the identity on derived sections of the completed diagram,
constant in the precision variable. -/
@[expose] def completedTranspose :
    (D).mapDerivedCategory.obj (resolved (L) K) ⟶ Q.obj ((mc (U)).obj ((single).obj (ct))) :=
  (D).mapDerivedCategoryFactors.hom.app ((mc (L)).obj K.cochainComplex) ≫
    Q.map ((NatTrans.mapHomologicalComplex (repeatedCone C V) (.up ℤ)).app K.cochainComplex) ≫
      (repeatedUnit K).inv ≫ Q.map ((mc (U)).map
        ((HomologicalComplex.singleMapHomologicalComplex (Functor.const ℕᵒᵖ) (.up ℤ) 0).hom.app P))

private theorem undo {B : Type*} [Category* B] {w x y z : B}
    (a : w ≅ x) (b : y ≅ z) (f : x ⟶ z) (g : w ⟶ y)
    (h : a.hom ≫ f = g ≫ b.hom) : f ≫ b.inv = a.inv ≫ g := by
  rw [← cancel_epi a.hom, a.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc,
    b.hom_inv_id, Category.comp_id]

private theorem repeatedUnit_extension {φ : (mc (Functor.const ℕᵒᵖ)).obj K.cochainComplex ⟶
    I.cochainComplex} (h : Extends (𝟙 (ct)) K I φ) :
    Q.map ((mc (U)).map φ) ≫ (liftedUnit I).inv =
      (repeatedUnit K).inv ≫ Q.map ((mc (U)).map
        ((HomologicalComplex.singleMapHomologicalComplex (Functor.const ℕᵒᵖ) (.up ℤ) 0).hom.app P)) := by
  refine undo (repeatedUnit K) (liftedUnit I) _ _ ?_
  let a := (HomologicalComplex.singleMapHomologicalComplex (Functor.const ℕᵒᵖ) (.up ℤ) 0).hom.app P
  have r : Homotopy ((mc (Functor.const ℕᵒᵖ)).map K.ι' ≫ φ) (a ≫ I.ι') :=
    h.some.trans (Homotopy.ofEq (congrArg (a ≫ ·)
      ((congrArg (· ≫ I.ι') ((single).map_id ((Functor.const ℕᵒᵖ).obj P))).trans
        (Category.id_comp _))))
  let B := (mc (U)) ⋙ Q
  exact (B.map_comp _ _).symm.trans
    ((Q_map_eq_of_homotopy _ ((U).mapHomotopy r)).trans (B.map_comp _ _))

private def modelCone (φ : (mc (Functor.const ℕᵒᵖ)).obj K.cochainComplex ⟶ I.cochainComplex) :
    (mc (L)).obj K.cochainComplex ⟶ (mc (R)).obj (liftedComplex I) :=
  strictCone K I φ ≫ (NatIso.mapHomologicalComplex (modelExchange C V) (.up ℤ)).inv.app
    I.cochainComplex

private theorem modelCone_eq (φ : (mc (Functor.const ℕᵒᵖ)).obj K.cochainComplex ⟶ I.cochainComplex) :
    (mc (D)).map (modelCone K I φ) ≫
      (NatTrans.mapHomologicalComplex (doubleAdj C V).counit (.up ℤ)).app (liftedComplex I) =
    (NatTrans.mapHomologicalComplex (repeatedCone C V) (.up ℤ)).app K.cochainComplex ≫
      (mc (U)).map φ := by
  ext1 q
  refine NatTrans.ext (funext fun j => NatTrans.ext (funext fun i => ?_))
  exact exchange_component (φ.f q) j i

private theorem pasteModel {B : Type*} [Category* B] {x y z w : B}
    (f : x ⟶ z) (a : y ≅ z) (b : z ≅ w) :
    f ≫ b.hom = (f ≫ a.inv) ≫ (a ≪≫ b).hom := by
  rw [Iso.trans_hom, Category.assoc, a.inv_hom_id_assoc]

private theorem transpose_id :
    transpose I (derivedLimitComparison (L) (𝟙 (ct)) (exactId P) K I).hom =
      completedTranspose K := by
  obtain ⟨φ, h⟩ := extends_exists (𝟙 (ct)) K I
  have e : (derivedLimitComparison (L) (𝟙 (ct)) (exactId P) K I).hom =
      Q.map (modelCone K I φ) ≫ (modelIso I).hom := by
    refine (comparisonId K I h).trans ?_
    let a := (NatIso.mapHomologicalComplex (modelExchange C V) (.up ℤ)).app I.cochainComplex
    exact (pasteModel (Q.map (strictCone K I φ)) (Q.mapIso a) (strictIso I)).trans
      (congrArg (· ≫ (modelIso I).hom) (Q.map_comp (strictCone K I φ) a.inv).symm)
  erw [e, transpose_strict, modelCone_eq, Q.map_comp, Category.assoc, repeatedUnit_extension K I h]
  rfl

end Constant

/-- The transpose of the comparison for a completion cone is evaluation on
the completed diagram, repeated in precision, followed by the whole cone. -/
theorem transpose_comparison {T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V}
    (a : (Functor.const ℕᵒᵖ).obj P ⟶ T) (ha : (ShortComplex.mk _ _ (constant_zero a)).ShortExact)
    (J : InjectiveResolution T) :
    transpose J (derivedLimitComparison (L) a ha K J).hom =
      completedTranspose K ≫ Q.map ((mc (U)).map ((single).map a)) := by
  let I := InjectiveResolution.of ((Functor.const ℕᵒᵖ).obj P)
  have e : (derivedLimitComparison (L) (𝟙 ((Functor.const ℕᵒᵖ).obj P)) (exactId P) K I).hom ≫
      coherentLimitMap a I J = (derivedLimitComparison (L) a ha K J).hom := by
    have r := derivedLimitComparison_natural (L) (𝟙 ((Functor.const ℕᵒᵖ).obj P)) a
      (exactId P) ha (𝟙 P) a (by rw [CategoryTheory.Functor.map_id]) K I K J
    rw [resolvedMap_id, Category.id_comp] at r
    exact r
  erw [← e, transpose_map, transpose_id]

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
