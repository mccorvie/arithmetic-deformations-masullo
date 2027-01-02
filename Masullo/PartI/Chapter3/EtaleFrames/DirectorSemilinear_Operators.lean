module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Descent
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorExtension_Choice

/-!
# Extension of a tuple of K-flat resolutions

Degreewise extension on the ambient category carries the full subcategory
of K-flat tuples into the corresponding subcategory. Its operator on the
bundled K-flat complexes is the operator used by derived scalar extension.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent OperatorRestriction SSet HomotopyCategory
open Functor.LaxMonoidal Functor.Monoidal
open scoped Simplicial

attribute [local instance] CochainComplex.symmetricCategory modAdditive

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "F" => (ModuleCat.extendScalars φ : (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "E" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "Good" T:max => OperatorTuples.flat T

/-- Degreewise scalar extension on all operators, before deriving. -/
@[expose] def ordinaryOperators : CategoryOfOperators.{1} (Ch R) ⥤
    CategoryOfOperators.{1} (Ch S) := operators E

/-- The same functor on tuples whose entries are K-flat. -/
@[expose] def goodOperators : (Good R).FullSubcategory ⥤ (Good S).FullSubcategory :=
  (Good S).lift ((Good R).ι ⋙ ordinaryOperators φ) fun X i =>
    ((flat φ).obj ⟨X.obj.obj i, X.property i⟩).property

section Tuples

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D] [SymmetricCategory D]
  {P : ObjectProperty C} {Q : ObjectProperty D} [P.IsMonoidal] [Q.IsMonoidal]
  (G : C ⥤ D) [G.Braided]

local notation "packing" u:max => Q.lift (P.ι ⋙ G) u

private theorem tensor_packed {I : Type}
    (h : ∀ x : P.FullSubcategory, Q (G.obj x.obj))
    [CategoryTheory.Functor.Braided (packing h)]
    (ue : (ε (packing h)).hom = ε G)
    (mu : ∀ x y, (μ (packing h) x y).hom = μ G x.obj y.obj)
    (X : I → P.FullSubcategory) (l : List I) :
    (forgetTensor (fun i => (packing h).obj (X i)) l).hom ≫
        (tensor G (fun i => (X i).obj) l).hom =
      (tensor (packing h) X l).hom.hom ≫ G.map (forgetTensor X l).hom := by
  induction l with
  | nil =>
    erw [forgetTensor_nil, forgetTensor_nil, G.map_id, Category.id_comp, Category.comp_id]
    exact ue.symm
  | cons i l ih =>
    rw [forgetTensor_cons, forgetTensor_cons, tensor_cons, tensor_cons]
    erw [← MonoidalCategory.whiskerLeft_comp_assoc, ih, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    change (G.obj (X i).obj ◁ (tensor (packing h) X l).hom.hom) ≫ _ =
      ((G.obj (X i).obj ◁ (tensor (packing h) X l).hom.hom) ≫ (μ (packing h) (X i) (listTensor X l)).hom) ≫ _
    rw [Category.assoc, mu]
    exact congrArg (_ ≫ ·) (μ_natural_right G _ _)

private theorem restrict_pack_map
    (h : ∀ x : P.FullSubcategory, Q (G.obj x.obj))
    [CategoryTheory.Functor.Braided (packing h)]
    (ue : (ε (packing h)).hom = ε G)
    (mu : ∀ x y, (μ (packing h) x y).hom = μ G x.obj y.obj)
    {X Y : CategoryOfOperators.{1} P.FullSubcategory}
    (f : underlying X ⟶ underlying Y) :
    restrict ((operators (packing h)).obj X) ((operators (packing h)).obj Y) (applyOp G f) =
      applyOp (packing h) (restrict X Y f) := by
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp]
  apply InducedCategory.hom_ext
  change (forgetTensor (fun i => (packing h).obj (X.obj i)) (f.base.fiber j)).hom ≫
      (tensor G (fun i => (X.obj i).obj) (f.base.fiber j)).hom ≫ G.map (f.app j) =
    (tensor (packing h) X.obj (f.base.fiber j)).hom.hom ≫
      G.map ((forgetTensor X.obj (f.base.fiber j)).hom ≫ f.app j)
  erw [← Category.assoc, tensor_packed G h ue mu X.obj, G.map_comp, Category.assoc]

end Tuples

private theorem pack_map {X Y : (Good R).FullSubcategory} (f : X ⟶ Y) :
    (OperatorTuples.toFlatOp S).map ((goodOperators φ).map f) =
      (operators (flat φ)).map ((OperatorTuples.toFlatOp R).map f) := by
  let h : ∀ x : Flat R, flatCochains S ((E).obj x.obj) :=
    fun x => ((flat φ).obj x).property
  let : ((flatCochains S).lift ((flatCochains R).ι ⋙ E) h).Braided :=
    flatBraided φ
  exact restrict_pack_map (P := flatCochains R) (Q := flatCochains S) (E) h
    (flat_unit φ) (flat_tensor φ) (X := (OperatorTuples.toFlatOp R).obj X)
    (Y := (OperatorTuples.toFlatOp R).obj Y) f.hom

/-- Scalar extension commutes with bundling a tuple of K-flat complexes,
on every operator including operations with empty fibres. -/
theorem goodOperators_pack :
    goodOperators φ ⋙ OperatorTuples.toFlatOp S =
      OperatorTuples.toFlatOp R ⋙ operators (flat φ) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y f
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact pack_map φ f

end Masullo.Complete.EInfinity.AlgebraScalar
