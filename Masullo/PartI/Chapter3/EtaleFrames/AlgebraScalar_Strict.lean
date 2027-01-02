module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Sections
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Resolution

/-!
# Comparing strict operator diagrams with their augmentations

Paper: Complete I.1.6.4.3, p. 46. The entire operator diagram of a
strict algebra, including empty fibres, commutes with the extension.
A multiplicative quasi-isomorphism from a K-flat family gives a vertical
equivalence to its target in the ambient operator localization.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open CAlgEndpoint OperatorSingleton OperatorDescent OperatorTuples Series SSet
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory

section Strict
variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory C] [SymmetricCategory D]
  (G : C ⥤ D) [G.Braided] {I : Type}
open scoped MonObj

theorem tensor_product (A : CommMon C) (l : List I) :
    (tensor G (fun _ => A.X) l).hom ≫ G.map (strictFibreProduct A l) =
      strictFibreProduct (G.mapCommMon.obj A) l := by
  induction l with
  | nil =>
    rw [strictFibreProduct_nil, strictFibreProduct_nil, tensor_nil]
    rfl
  | cons i l ih =>
    rw [strictFibreProduct_cons, strictFibreProduct_cons, tensor_cons,
      G.map_comp, Category.assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ih]
    rfl

/-- Apply the strict operator construction to a parameterized family. -/
@[expose] def family {J : Type 1} [Category.{0} J] (F : J ⥤ CommMon C) :
    FinPointed.{1} × J ⥤ CategoryOfOperators.{1} C :=
  (Functor.prod (𝟭 _) F) ⋙ strictOperator C

theorem operators_family_map {J : Type 1} [Category.{0} J] (F : J ⥤ CommMon C)
    {X Y : FinPointed.{1} × J} (f : X ⟶ Y) :
    (family (F ⋙ G.mapCommMon)).map f = applyOp G ((family F).map f) := by
  symm
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp]
  change (tensor G (fun _ => (F.obj X.2).X) (f.1.fiber j)).hom ≫
    G.map (strictFibreProduct (F.obj X.2) (f.1.fiber j) ≫ (F.map f.2).hom.hom) = _
  erw [G.map_comp, ← Category.assoc, tensor_product G (F.obj X.2) (f.1.fiber j)]
  rfl
theorem operators_family {J : Type 1} [Category.{0} J] (F : J ⥤ CommMon C) :
    family F ⋙ operators G = family (F ⋙ G.mapCommMon) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y f
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (operators_family_map G F f).symm

end Strict

section Inclusion
open OperatorRestriction

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
  (P : ObjectProperty C) [P.IsMonoidal] {I : Type}

private theorem tensor_cancel (X : I → P.FullSubcategory) (l : List I) :
    (forgetTensor X l).hom ≫ (tensor P.ι X l).hom = 𝟙 _ := by
  induction l with
  | nil =>
    erw [forgetTensor_nil, Category.id_comp]
    rfl
  | cons i l ih =>
    rw [forgetTensor_cons, tensor_cons]
    change _ ≫ (X i).obj ◁ (tensor P.ι X l).hom ≫ 𝟙 _ = _
    rw [Category.comp_id, ← MonoidalCategory.whiskerLeft_comp, ih, MonoidalCategory.whiskerLeft_id]
    rfl

theorem restrict_applyOp {X Y : CategoryOfOperators.{1} P.FullSubcategory} (f : X ⟶ Y) :
    restrict X Y (applyOp P.ι f) = f := by
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp]
  apply InducedCategory.hom_ext
  erw [restrict_app]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (f.app j).hom) (tensor_cancel P X.obj (f.base.fiber j))).trans
      (Category.id_comp _))

end Inclusion

section Comparison
open scoped MonObj
variable {J : Type 1} [Category.{0} J] {R : Type} [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

private theorem fibre_single {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    [SymmetricCategory C] (A : CommMon C) {I : Type} {j : I} {l : List I} (e : l = [j]) :
    strictFibreProduct A l =
      (listTensorPermIso (fun _ => A.X) (.of_eq e)).hom ≫ (ρ_ A.X).hom := by
  subst l
  rw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp, strictFibreProduct_cons,
    strictFibreProduct_nil, MonObj.mul_one]

private theorem strict_vertical {A B : CommMon Ch} (f : A ⟶ B) (m : FinPointed.{1}) :
    (strictOperator Ch).map (X := (m, A)) (Y := (m, B)) (𝟙 m, f) =
      (CategoryOfOperators.ι Ch m).map (X := fun _ => A.X) (Y := fun _ => B.X) (fun _ => f.hom.hom) := by
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp, ι_map_app]
  change strictFibreProduct A (FinPointed.Hom.fiber (𝟙 m) j) ≫ f.hom.hom = _
  erw [fibre_single A (FinPointed.fiber_id j), Category.assoc]

variable (F : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains R)))
  (H : J ⥤ CommMon (CochainComplex (ModuleCat.{0} R) ℤ))
  (a : F ⋙ (flatCochains R).ι.mapCommMon ⟶ H)

@[expose] def augmentOp :
    family (F ⋙ (flatCochains R).ι.mapCommMon) ⟶ family H where
  app x := (strictOperator Ch).map (𝟙 x.1, a.app x.2)
  naturality x y f := by
    dsimp only [family, Functor.comp_map, Functor.prod_map, Functor.id_map]
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg (strictOperator Ch).map
    exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) (a.naturality f.2)

@[expose] def operatorChoices (ha : ∀ j, QuasiIso (a.app j).hom.hom) :
    FinPointed.{1} × J ⥤ Choice (OperatorTuples.flat R) (weak R) where
  obj x := {
    source := (family (F ⋙ (flatCochains R).ι.mapCommMon)).obj x
    target := (family H).obj x
    arrow := (augmentOp F H a).app x
    good := fun _ => (F.obj x.2).X.property
    weak := by
      dsimp only [augmentOp]
      erw [strict_vertical (a.app x.2) x.1]
      exact IsWeak.tuple _ (fun _ => ha x.2) }
  map f := ⟨_, _, (augmentOp F H a).naturality f⟩
  map_id x := Choice.Hom.ext ((family _).map_id x) ((family H).map_id x)
  map_comp f g := Choice.Hom.ext ((family _).map_comp f g) ((family H).map_comp f g)

theorem choices_source (ha : ∀ j, QuasiIso (a.app j).hom.hom) :
    operatorChoices F H a ha ⋙ goodSource (OperatorTuples.flat R) (weak R) ⋙ toFlatOp R = family F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y f
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  change OperatorRestriction.restrict ((family F).obj X) ((family F).obj Y)
    ((family (F ⋙ (flatCochains R).ι.mapCommMon)).map f) = _
  erw [operators_family_map (flatCochains R).ι F f]
  exact restrict_applyOp (flatCochains R) ((family F).map f)

theorem choices_target (ha : ∀ j, QuasiIso (a.app j).hom.hom) :
    operatorChoices F H a ha ⋙ projection (OperatorTuples.flat R) (weak R) = family H := rfl

/-- The comparison uses the given augmentation simultaneously on every
label and for every operation. -/
theorem augmentation_vertical (ha : ∀ j, QuasiIso (a.app j).hom.hom) :
    Vertical (derivedArity R) (nerveMap (family F) ≫ localizeOp R)
      (nerveMap (family H) ≫ localizeAll R) := by
  have h : Vertical (derivedArity R)
      (nerveMap (goodSource (OperatorTuples.flat R) (weak R)) ≫ localizeFlat R)
      (nerveMap (projection (OperatorTuples.flat R) (weak R)) ≫ localizeAll R) :=
    ⟨comparison R, comparison_equiv R, by rw [comparison_vertical, Category.assoc, localizeAll_over]⟩
  rw [← choices_source F H a ha]
  exact h.pre (nerveMap (operatorChoices F H a ha))

end Comparison

end Masullo.Complete.EInfinity.AlgebraScalar
