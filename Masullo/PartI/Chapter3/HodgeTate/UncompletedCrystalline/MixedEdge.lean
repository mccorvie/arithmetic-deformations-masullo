module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.Crystalline
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.MixedEdge_Imports

/-! # The common projection to functions

Evaluate the mixed Čech–de Rham complex in bidegree (0,0) by identifying
both copies of the smooth algebra. This splits the inclusion of constant
zero-forms and computes the augmentation of the PD complex.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.MixedEdge
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ClassicalCech HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns

local notation "Sm" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.up ℕ
local notation "mixedB" => flatSlotConnections.vertical.bicomplex
local notation "FC" => (functions ⋙ CochainComplex.single₀ (ModuleCat ℤ : Type 1))

private def fold (A : Sm) (M : ModuleCat.{0} A.obj) : rowTerm A M 1 →ₗ[A.obj] M :=
  (rowUnit A M).symm.toLinearMap.comp
    (rowMap A M (fun _ : Fin (1+1) => Fin.last 0) rfl)

private theorem fold_step (A : Sm) (M : ModuleCat.{0} A.obj) (x : rowTerm A M 0) :
    fold A M (rowStep A M 0 x) = (rowUnit A M).symm x := by
  rw [rowStep, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  let f := (0 : Fin (0+1)).castSucc.succAbove
  let g := fun _ : Fin (1+1) => Fin.last 0
  have e : g ∘ f = id := funext fun i => Fin.ext (by change 0 = i.val; omega)
  have h := rowMap_comp A M f g (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _)) rfl
  have eq : rowMap A M (g ∘ f) rfl = LinearMap.id := by
    have he : ∀ (u : Fin (0+1) → Fin (0+1)) (hu : u (Fin.last 0) = Fin.last 0), u = id →
        rowMap A M u hu = LinearMap.id := by
      rintro _ _ rfl
      exact rowMap_id _ _ _
    exact he _ _ e
  exact congrArg (rowUnit A M).symm (LinearMap.congr_fun (h.trans eq) x)

private theorem fold_constant (A : Sm) (M : ModuleCat.{0} A.obj) (x : M) :
    fold A M (rowConstants A M x).val = x :=
  (fold_step A M (rowUnit A M x)).trans ((rowUnit A M).symm_apply_apply _)

private theorem fold_pull {A Z : Sm} (f : A ⟶ Z) {M : ModuleCat.{0} A.obj} {N : ModuleCat.{0} Z.obj}
    (g : M →ₛₗ[f.hom.hom] N) (x : rowTerm A M 1) :
    fold Z N (rowPull f g 1 x) = g (fold A M x) := by
  have he (z : rowTerm A M 0) :
      (rowUnit Z N).symm (rowPull f g 0 z) = g ((rowUnit A M).symm z) := by
    obtain ⟨y, rfl⟩ := (rowUnit A M).surjective z
    rw [LinearEquiv.symm_apply_apply, ← fold_step, ← rowPull_step]
    exact (congrArg (fold Z N) (rowPull_constants f g y)).trans (fold_constant Z N _)
  exact (congrArg (rowUnit Z N).symm
    (rowPull_map f g (fun _ : Fin (1+1) => Fin.last 0) rfl x).symm).trans (he _)

private def retraction (A : Sm) :
    (((mixedB).obj A).X 0).X 0 ⟶ (deRham.obj A).X 0 :=
  let M := Vertical.forms A 0
  ModuleCat.ofHom (X := (((mixedB).obj A).X 0).X 0) (Y := (deRham.obj A).X 0)
    (((fold A M).comp (normalizedRow A M 0).subtype).toAddMonoidHom.toIntLinearMap)

private theorem retraction_natural {A Z : Sm} (f : A ⟶ Z) :
    (((mixedB).map f).f 0).f 0 ≫ retraction Z = retraction A ≫ (deRham.map f).f 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (congrArg (fold Z (Vertical.forms Z 0)) (rowComplexMap_apply f (Vertical.formPull f 0) 0 x)).trans
    (fold_pull f (Vertical.formPull f 0) x.val)

private theorem retracts (A : Sm) :
    ((flatSlotConnections.vertical.augmentation.app A).f 0).f 0 ≫ retraction A = 𝟙 _ := by
  rw [VerticalDifferential.augmentation_app_f]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  let M := Vertical.forms A 0
  exact (congrArg (fold A M) (rowAugmentation_zero A M x)).trans (fold_constant A M x)

private def atOrigin (A : Sm) (p q : ℕ) (h : p + q = 0) :
    (((mixedB).obj A).X p).X q ⟶ functions.obj A := by
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
  exact retraction A ≫ degreeZero A

private def project (A : Sm) : (((mixedB).obj A).total upN).X 0 ⟶ functions.obj A :=
  ((mixedB).obj A).totalDesc (c₁₂ := upN) (i₁₂ := 0) (atOrigin A)

private theorem project_origin (A : Sm) :
    ((mixedB).obj A).ιTotal upN 0 0 0 rfl ≫ project A = retraction A ≫ degreeZero A :=
  ι_totalDesc (c₁₂ := upN) (i₁₂ := 0) ((mixedB).obj A) (atOrigin A) 0 0 rfl

private theorem zero_natural {A Z : Sm} (f : A ⟶ Z) :
    (deRham.map f).f 0 ≫ degreeZero Z = degreeZero A ≫ functions.map f := by
  have h := HomologicalComplex.congr_hom (formsToFunctions.naturality f) 0
  change (deRham.map f).f 0 ≫ ((CochainComplex.toSingle₀Equiv _ _).symm (degreeZero Z)).f 0 =
    ((CochainComplex.toSingle₀Equiv _ _).symm (degreeZero A)).f 0 ≫
      ((CochainComplex.single₀ _).map (functions.map f)).f 0 at h
  rw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero, CochainComplex.toSingle₀Equiv_symm_apply_f_zero,
    CochainComplex.single₀_map_f_zero] at h
  exact h

private theorem corner_map {C : Type*} [Category* C] [Preadditive C]
    {K L : HomologicalComplex₂ C upN upN} [K.HasTotal upN] [L.HasTotal upN] (t : K ⟶ L)
    {X Y : C} (a : (K.total upN).X 0 ⟶ X) (b : (L.total upN).X 0 ⟶ Y) (u : X ⟶ Y)
    (h : (t.f 0).f 0 ≫ L.ιTotal upN 0 0 0 rfl ≫ b = K.ιTotal upN 0 0 0 rfl ≫ a ≫ u) :
    (total.map t upN).f 0 ≫ b = a ≫ u := by
  apply total.hom_ext
  intro p q hpq
  change p + q = 0 at hpq
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hpq
  rw [ιTotal_map_assoc, h]

private theorem project_natural {A Z : Sm} (f : A ⟶ Z) :
    (classicalTotal.map f).f 0 ≫ project Z = project A ≫ functions.map f := by
  refine corner_map ((mixedB).map f) (project A) (project Z) (functions.map f) ?_
  have eq := retraction_natural f
  have hm := zero_natural f
  rw [← Category.assoc _ (project A), project_origin A, project_origin Z, ← Category.assoc,
    eq, Category.assoc, hm, Category.assoc]

/-- Multiply the old and distinguished copies and take the zero-form. -/
public def projection : classicalTotal ⟶ FC where
  app A := (CochainComplex.toSingle₀Equiv _ _).symm (project A)
  naturality A Z f := by
    apply HomologicalComplex.to_single_hom_ext
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      CochainComplex.toSingle₀Equiv_symm_apply_f_zero, CochainComplex.toSingle₀Equiv_symm_apply_f_zero,
      CochainComplex.single₀_map_f_zero]
    exact project_natural f

/-- The de Rham inclusion followed by the projection is evaluation in degree zero. -/
public theorem forms_projection : classicalFromForms ≫ projection = formsToFunctions := by
  refine NatTrans.ext (funext fun A => ?_)
  apply HomologicalComplex.to_single_hom_ext
  erw [NatTrans.comp_app, HomologicalComplex.comp_f, classicalFromForms_def, fromColumn_app_f,
    Category.assoc, ιTotal_map_assoc]
  change ((flatSlotConnections.vertical.augmentation.app A).f 0).f 0 ≫
      ((mixedB).obj A).ιTotal upN 0 0 0 rfl ≫ ((CochainComplex.toSingle₀Equiv _ _).symm (project A)).f 0 =
    ((CochainComplex.toSingle₀Equiv _ _).symm (degreeZero A)).f 0
  rw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero, CochainComplex.toSingle₀Equiv_symm_apply_f_zero,
    project_origin, ← Category.assoc, retracts, Category.id_comp]


open scoped TensorProduct Simplicial
open ToricPresentation

private theorem collapse (A : Sm) (x : (nerve A).obj ⦋0⦌) :
    slotMap A (fun _ : Fin (1+1) => Fin.last 0) rfl (oldSlot A 0 x) = x := by
  let f := (Fin.castSucc : Fin (0+1) → Fin (1+1))
  let g := fun _ : Fin (1+1) => Fin.last 0
  have h : g ∘ f = id := funext fun i => Fin.ext (by change 0 = i.val; omega)
  have e := ClassicalCech.map_comp (𝟙 A) (𝟙 A) f g
  rw [Category.id_comp, h, ClassicalCech.map_id] at e
  rw [oldSlot_apply]
  exact ConcreteCategory.congr_hom e x

private theorem fold_old (A : Sm) (M : ModuleCat.{0} A.obj) (a : A.obj) (m : M) :
    fold A M (oldSlot A 0 (star A 0 a) ⊗ₜ[A.obj] m) = a • m := by
  let one : slot A 1 := (1 : complete (envelope A 1).object)
  let one' : slot A 0 := (1 : complete (envelope A 0).object)
  let u := slotMap A (fun _ : Fin (1+1) => Fin.last 0) rfl
  have hu : u one = one' := map_one (ClassicalCech.map (𝟙 A)
    (fun _ : Fin (1+1) => Fin.last 0)).hom
  have h : u (oldSlot A 0 (star A 0 a)) = a • u one := by
    rw [hu]
    exact (collapse A _).trans (mul_one (star A 0 a)).symm
  refine Eq.trans ?_ (congrArg (a • ·) (fold_constant A M m))
  rw [rowConstants_apply]
  refine Eq.trans ?_ (map_smul (fold A M) a (one ⊗ₜ[A.obj] m))
  apply congrArg (rowUnit A M).symm
  have e := map_smul (rowMap A M (fun _ : Fin (1+1) => Fin.last 0) rfl) a (one ⊗ₜ[A.obj] m)
  refine Eq.trans ?_ e.symm
  exact (congrArg (fun z => z ⊗ₜ[A.obj] m) h).trans (TensorProduct.smul_tmul' _ _ _)

local notation "old" => flatSlotConnections.oldInclude slotConnection_oldSlot

/-- The PD inclusion followed by the projection reads off the unique scalar
representing the normalized coefficient in degree zero. -/
public theorem pd_projection (A : Sm) (x : normalizedTerm (nerve A) 0) (a : A.obj)
    (ha : star A 0 a = x.val) :
    (((fromRow old ≫ projection).app A).f 0) x = a := by
  erw [NatTrans.comp_app, HomologicalComplex.comp_f, fromRow_app_f, Category.assoc, ιTotal_map_assoc]
  change ((((old).app A).f 0).f 0 ≫ ((mixedB).obj A).ιTotal upN 0 0 0 rfl ≫
    ((CochainComplex.toSingle₀Equiv _ _).symm (project A)).f 0) x = _
  rw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero, project_origin]
  let M := Vertical.forms A 0
  have he : fold A M (((((old).app A).f 0).f 0) x).val = zeroFormEquiv A a := by
    refine (congrArg (fold A M) (flatSlotConnections.oldInclude_apply slotConnection_oldSlot A 0 x)).trans ?_
    refine (congrArg (fun z => fold A M (oldSlot A 0 z ⊗ₜ[A.obj] zeroFormEquiv A 1)) ha.symm).trans ?_
    refine (fold_old A M a (zeroFormEquiv A 1)).trans ?_
    exact (map_smul (zeroFormEquiv A) a (1 : A.obj)).symm.trans
      (congrArg (zeroFormEquiv A) (mul_one a))
  exact (congrArg (degreeZero A) he).trans ((zeroFormEquiv A).symm_apply_apply _)


section Points

local notation "Sp" => smoothSpec.rightOp
local notation "BMod" => (ModuleCat ℤ : Type 2)
local notation "tot" => HomologicalComplex₂.totalFunctor BMod upN upN upN
local notation "liftC" => Functor.mapHomologicalComplex liftModules upN

private theorem on_points {J T : Type 1} [Category.{0} J] [Category.{0} T]
    {F G : T ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ}
    {L R : J ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ} {P : J ⥤ (T ⥤ Type)ᵒᵖ}
    (a : PointFamily L P F) (b : PointFamily R P G) (s : L ⟶ R) (t : F ⟶ G)
    (h : ∀ j z x, a.map j z x ≫ t.app z = s.app j ≫ b.map j z x) (j : J) :
    (fromRow a.rows).app j ≫ (tot).map ((pointBicomplexMap t).app (P.obj j)) =
      (liftC).map (s.app j) ≫ (fromRow b.rows).app j := by
  apply HomologicalComplex.hom_ext
  intro p
  have he : a.cochain j p ≫ (((pointBicomplexMap t).app (P.obj j)).f p).f 0 =
      liftModules.map ((s.app j).f p) ≫ b.cochain j p := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun (σ : ComposableArrows T 0) =>
      funext fun y => ?_)
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (h j (σ.obj 0) y) p) x.down
  have eq (q : PointFamily L P F) :
      ((fromRow q.rows).app j).f p = q.cochain j p ≫
        ((pointBicomplex F).obj (P.obj j)).ιTotal upN p 0 p rfl := by
    erw [fromRow_app_f, ιTotal_map]
    exact congrArg (· ≫ _) (q.edge_f j p)
  have eq' : ((fromRow b.rows).app j).f p = b.cochain j p ≫
      ((pointBicomplex G).obj (P.obj j)).ιTotal upN p 0 p rfl := by
    erw [fromRow_app_f, ιTotal_map]
    exact congrArg (· ≫ _) (b.edge_f j p)
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, eq a, eq', Category.assoc,
    ιTotal_map, ← Category.assoc, he, Category.assoc]

/-- Pull back functions to each smooth affine point. -/
@[expose] public def family : PointFamily FC (Sp ⋙ smoothPoints.op) FC where
  map A Z x := (FC).map (pointRing (A := A) (B := Z) x)
  map_arrow A {Z Z'} g x :=
    ((FC).map_comp _ _).symm.trans (congrArg (FC).map
      ((congrArg (pointRing (A := A) (B := Z) x ≫ ·) (pointRing_map g).symm).trans
        (pointRing_comp (A := A) (B := Z) (C := Z') (smoothSpec.map g.op) x).symm))
  map_index {A A'} g Z x :=
    ((FC).map_comp _ _).symm.trans (congrArg (FC).map
      ((congrArg (· ≫ pointRing (A := A') (B := Z) x) (pointRing_map g).symm).trans
        (pointRing_comp (A := A) (B := A') (C := Z) x (smoothSpec.map g.op)).symm))

/-- The affine augmentations are compatible with projection to functions. -/
public theorem forms_square (A : Sm) :
    (fromRow formsFamily.rows).app A ≫ (tot).map
      ((pointBicomplexMap formsToFunctions).app ((Sp ⋙ smoothPoints.op).obj A)) =
    (liftC).map (formsToFunctions.app A) ≫ (fromRow family.rows).app A :=
  on_points formsFamily family formsToFunctions formsToFunctions
    (fun j z x => formsToFunctions.naturality (pointRing (A := j) (B := z) x)) A

end Points

end Masullo.Complete.UncompletedCrystalline.MixedEdge
