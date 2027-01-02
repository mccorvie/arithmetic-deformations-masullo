module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Resolved
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Resolving all levels of a diagram at once

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `T` be a diagram on `J` with values in an abelian category `E` and let `F` be an additive
functor on `E`. Choose one injective resolution `I` of `T` in the category `J ⥤ E`. Applying `F`
on every level of `I` gives a strict complex of `J`-diagrams, hence the object
`towerValue F I` of the derived category of `J`-diagrams. This is stronger
than a `J`-diagram in the derived category.

If evaluation at the levels preserves injective objects, then the level `j` of `I` resolves
`T.obj j`. Therefore the evaluation of `towerValue F I` at `j` is computed by any injective
resolution of `T.obj j`, and the comparison `towerValueLevelIso` is natural in `T` and commutes
with all transitions.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits DerivedCategory

section Transformations

variable {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  [Category* D] [Abelian D] [HasDerivedCategory D] {F G H : C ⥤ D}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The identity transformation induces the identity on derived categories. -/
theorem derivedTransformation_id : NatTrans.mapDerivedCategory (𝟙 F) = 𝟙 _ := by
  refine Localization.natTrans_ext Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) fun X => ?_
  rw [NatTrans.mapDerivedCategory_app_Q_obj, NatTrans.mapHomologicalComplex_id, NatTrans.id_app,
    CategoryTheory.Functor.map_id]
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.hom_inv_id_app _ _)

/-- Transformations of exact functors compose on derived categories. -/
theorem derivedTransformation_comp (a : F ⟶ G) (b : G ⟶ H) :
    NatTrans.mapDerivedCategory (a ≫ b) =
      NatTrans.mapDerivedCategory a ≫ NatTrans.mapDerivedCategory b := by
  refine Localization.natTrans_ext Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) fun X => ?_
  rw [NatTrans.comp_app, NatTrans.mapDerivedCategory_app_Q_obj,
    NatTrans.mapDerivedCategory_app_Q_obj, NatTrans.mapDerivedCategory_app_Q_obj,
    NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app, Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

end Transformations

section Levels

variable (J : Type*) [Category* J] (A : Type*) [Category* A] [Abelian A]
  [HasDerivedCategory A] [HasDerivedCategory (J ⥤ A)]

/-- The diagram in the derived category underlying an object of the derived category of
diagrams. The transitions are the values of the transformations between evaluations. -/
@[expose] def underlying : DerivedCategory (J ⥤ A) ⥤ J ⥤ DerivedCategory A where
  obj X :=
    { obj := fun j => ((evaluation J A).obj j).mapDerivedCategory.obj X
      map := fun a => (NatTrans.mapDerivedCategory ((evaluation J A).map a)).app X
      map_id := fun j => by
        rw [CategoryTheory.Functor.map_id, derivedTransformation_id]
        rfl
      map_comp := fun a b => by
        rw [CategoryTheory.Functor.map_comp, derivedTransformation_comp]
        rfl }
  map g :=
    { app := fun j => ((evaluation J A).obj j).mapDerivedCategory.map g
      naturality := fun _ _ a =>
        ((NatTrans.mapDerivedCategory ((evaluation J A).map a)).naturality g).symm }
  map_id X := NatTrans.ext (funext fun j => CategoryTheory.Functor.map_id _ _)
  map_comp g h := NatTrans.ext (funext fun j => CategoryTheory.Functor.map_comp _ _ _)

end Levels

section Values

variable {J : Type*} [Category* J] {E A : Type*} [Category* E] [Abelian E] [Category* A] [Abelian A]
  (F : E ⥤ A) [F.Additive]

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "lw" => Functor.obj (Functor.whiskeringRight J E A) F
local notation:max "ev" j:arg => Functor.obj (evaluation J E) j
local notation:max "ew" j:arg => Functor.obj (evaluation J A) j

section Object

variable [HasDerivedCategory (J ⥤ A)]

/-- The strict complex of `J`-diagrams obtained by applying `F` on every level of one
injective resolution of the whole diagram. -/
@[expose] def towerComplex {T : J ⥤ E} (I : InjectiveResolution T) : CochainComplex (J ⥤ A) ℤ :=
  (mc (lw)).obj I.cochainComplex

/-- The value of `F` on all levels of `T`, as an object of the derived category of `J`-diagrams. -/
@[expose] def towerValue {T : J ⥤ E} (I : InjectiveResolution T) : DerivedCategory (J ⥤ A) :=
  resolved (lw) I

/-- It is represented by the strict complex `towerComplex`. -/
theorem towerValue_eq {T : J ⥤ E} (I : InjectiveResolution T) :
    towerValue F I = Q.obj (towerComplex F I) := rfl

/-- The canonical map in the derived category of `J`-diagrams induced by a map of diagrams. -/
@[expose] def towerValueMap {T T' : J ⥤ E} (g : T ⟶ T') (I : InjectiveResolution T)
    (I' : InjectiveResolution T') : towerValue F I ⟶ towerValue F I' :=
  resolvedMap (lw) g I I'

/-- The canonical isomorphism in the derived category of `J`-diagrams induced by an
isomorphism of diagrams. -/
@[expose] def towerValueIso {T T' : J ⥤ E} (e : T ≅ T') (I : InjectiveResolution T)
    (I' : InjectiveResolution T') : towerValue F I ≅ towerValue F I' :=
  resolvedIso (lw) e I I'

end Object

section Evaluation

variable [HasDerivedCategory A] [HasDerivedCategory (J ⥤ A)]
  [∀ j : J, ((evaluation J E).obj j).PreservesInjectiveObjects]

/-- The level `j` of a resolution of the whole diagram. It resolves `T.obj j`. -/
@[expose] def levelResolution (j : J) {T : J ⥤ E} (I : InjectiveResolution T) :
    InjectiveResolution (T.obj j) :=
  imageResolution (ev j) I

private def evaluationIso (j : J) {T : J ⥤ E} (I : InjectiveResolution T) :
    (ew j).mapDerivedCategory.obj (towerValue F I) ≅ resolved F (levelResolution j I) :=
  (ew j).mapDerivedCategoryFactors.app (towerComplex F I) ≪≫
    Q.mapIso ((mc F).mapIso (imageComplexIso (ev j) I))

private theorem evaluationIso_natural (j : J) {T T' : J ⥤ E} (g : T ⟶ T')
    (I : InjectiveResolution T) (I' : InjectiveResolution T') :
    (ew j).mapDerivedCategory.map (towerValueMap F g I I') ≫ (evaluationIso F j I').hom =
      (evaluationIso F j I).hom ≫
        resolvedMap F (g.app j) (levelResolution j I) (levelResolution j I') := by
  let x := extension g I I'
  have h : Q.map ((mc F).map ((mc (ev j)).map x.hom')) ≫
      Q.map ((mc F).map (imageComplexIso (ev j) I').hom) =
      Q.map ((mc F).map (imageComplexIso (ev j) I).hom) ≫
        Q.map ((mc F).map (imageHom (ev j) x).hom') := by
    rw [← Q.map_comp, ← Q.map_comp, ← (mc F).map_comp, ← (mc F).map_comp,
      imageComplexIso_natural]
  have n := (ew j).mapDerivedCategoryFactors.hom.naturality ((mc (lw)).map x.hom')
  refine Eq.trans ?_ (congrArg ((evaluationIso F j I).hom ≫ ·)
    (resolvedMap_eq F (imageHom (ev j) x)).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)

private theorem evaluationIso_transition {i j : J} (a : i ⟶ j) {T : J ⥤ E}
    (I : InjectiveResolution T) :
    (NatTrans.mapDerivedCategory ((evaluation J A).map a)).app (towerValue F I) ≫
        (evaluationIso F j I).hom =
      (evaluationIso F i I).hom ≫
        resolvedMap F (T.map a) (levelResolution i I) (levelResolution j I) := by
  let t := NatTrans.mapHomologicalComplex ((evaluation J E).map a) (ComplexShape.up ℤ)
  have h : Q.map ((mc F).map (t.app I.cochainComplex)) ≫
      Q.map ((mc F).map (imageComplexIso (ev j) I).hom) =
      Q.map ((mc F).map (imageComplexIso (ev i) I).hom) ≫
        Q.map ((mc F).map (imageTrans ((evaluation J E).map a) I).hom') := by
    rw [← Q.map_comp, ← Q.map_comp, ← (mc F).map_comp, ← (mc F).map_comp,
      imageComplexIso_trans]
  have n : (NatTrans.mapDerivedCategory ((evaluation J A).map a)).app (towerValue F I) ≫
      (ew j).mapDerivedCategoryFactors.hom.app (towerComplex F I) =
      (ew i).mapDerivedCategoryFactors.hom.app (towerComplex F I) ≫
        Q.map ((mc F).map (t.app I.cochainComplex)) := by
    refine (congrArg (· ≫ _) (NatTrans.mapDerivedCategory_app_Q_obj
      ((evaluation J A).map a) (towerComplex F I))).trans ?_
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  refine Eq.trans ?_ (congrArg ((evaluationIso F i I).hom ≫ ·)
    (resolvedMap_eq F (imageTrans ((evaluation J E).map a) I)).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)

/-- The level `j` of `towerValue F I` is the value of `F` on any injective resolution `K` of
`T.obj j`. The resolutions `I` and `K` are unrelated. -/
@[expose] def towerValueLevelIso (j : J) {T : J ⥤ E} (I : InjectiveResolution T)
    (K : InjectiveResolution (T.obj j)) :
    ((underlying J A).obj (towerValue F I)).obj j ≅ resolved F K :=
  (ew j).mapDerivedCategoryFactors.app (towerComplex F I) ≪≫
    Q.mapIso ((mc F).mapIso (imageComplexIso (ev j) I)) ≪≫
      resolvedIso F (Iso.refl (T.obj j)) (levelResolution j I) K

private theorem towerValueLevelIso_hom (j : J) {T : J ⥤ E} (I : InjectiveResolution T)
    (K : InjectiveResolution (T.obj j)) : (towerValueLevelIso F j I K).hom =
      (evaluationIso F j I).hom ≫ resolvedMap F (𝟙 _) (levelResolution j I) K :=
  (Category.assoc _ _ _).symm

private theorem paste {B : Type*} [Category* B] {x x' y y' z z' : B} {a : x ⟶ x'} {e : x ⟶ y}
    {e' : x' ⟶ y'} {m : y ⟶ y'} {k : y ⟶ z} {k' : y' ⟶ z'} {n : z ⟶ z'} (h : a ≫ e' = e ≫ m)
    (l : m ≫ k' = k ≫ n) : a ≫ e' ≫ k' = (e ≫ k) ≫ n := by
  rw [← Category.assoc, h, Category.assoc, l, Category.assoc]

/-- Two resolutions of the level `j` give the same identification, up to the canonical
comparison of these resolutions. -/
theorem towerValueLevelIso_change (j : J) {T : J ⥤ E} (I : InjectiveResolution T)
    (K K' : InjectiveResolution (T.obj j)) :
    (towerValueLevelIso F j I K).hom ≫ resolvedMap F (𝟙 _) K K' =
      (towerValueLevelIso F j I K').hom := by
  rw [towerValueLevelIso_hom, towerValueLevelIso_hom]
  exact (Category.assoc _ _ _).trans (congrArg ((evaluationIso F j I).hom ≫ ·)
    ((resolvedMap_comp F _ _ _ _ _).trans
      (congrArg (fun t => resolvedMap F t (levelResolution j I) K') (Category.comp_id _))))

/-- The identification of levels is natural for maps of diagrams. -/
theorem towerValueLevelIso_natural (j : J) {T T' : J ⥤ E} (g : T ⟶ T')
    (I : InjectiveResolution T) (I' : InjectiveResolution T')
    (K : InjectiveResolution (T.obj j)) (K' : InjectiveResolution (T'.obj j)) :
    ((underlying J A).map (towerValueMap F g I I')).app j ≫ (towerValueLevelIso F j I' K').hom =
      (towerValueLevelIso F j I K).hom ≫ resolvedMap F (g.app j) K K' := by
  rw [towerValueLevelIso_hom, towerValueLevelIso_hom]
  refine paste (evaluationIso_natural F j g I I') ?_
  rw [resolvedMap_comp, resolvedMap_comp, Category.comp_id, Category.id_comp]

/-- The identification of levels commutes with the transitions of the diagram. -/
theorem towerValueLevelIso_transition {i j : J} (a : i ⟶ j) {T : J ⥤ E}
    (I : InjectiveResolution T) (K : InjectiveResolution (T.obj i))
    (K' : InjectiveResolution (T.obj j)) :
    ((underlying J A).obj (towerValue F I)).map a ≫ (towerValueLevelIso F j I K').hom =
      (towerValueLevelIso F i I K).hom ≫ resolvedMap F (T.map a) K K' := by
  rw [towerValueLevelIso_hom, towerValueLevelIso_hom]
  refine paste (evaluationIso_transition F a I) ?_
  rw [resolvedMap_comp, resolvedMap_comp, Category.comp_id, Category.id_comp]

variable (T : J ⥤ E) in
/-- The `J`-diagram in the derived category formed by the levels of `T`, each computed by its own
resolution. This diagram does not remember the strict complex of `J`-diagrams. -/
@[expose] def levelDiagram (K : ∀ j, InjectiveResolution (T.obj j)) : J ⥤ DerivedCategory A where
  obj j := resolved F (K j)
  map a := resolvedMap F (T.map a) _ _
  map_id j := by rw [T.map_id, resolvedMap_id]
  map_comp a b := by rw [T.map_comp, resolvedMap_comp]

/-- The diagram underlying `towerValue F I` is computed by arbitrary resolutions of the levels. -/
@[expose] def towerValueUnderlyingIso {T : J ⥤ E} (I : InjectiveResolution T)
    (K : ∀ j, InjectiveResolution (T.obj j)) :
    (underlying J A).obj (towerValue F I) ≅ levelDiagram F T K :=
  NatIso.ofComponents (fun j => towerValueLevelIso F j I (K j))
    (fun a => by exact towerValueLevelIso_transition F a I (K _) (K _))

end Evaluation

end Values

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
