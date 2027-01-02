module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_At

/-!
# The marked map of a row change

Paper: Complete I.3.5.3.1, pp. 102–103. Specify the identification on every row by restricting the single isomorphism for the diagram. Calculate the map given by the coherent cylinder in those markings.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
local notation "D" => (ULift.downFunctor : (ULift J : Type 1) ⥤ J)
local notation "M" => (ModuleCat R : Type 1)

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
variable {S : Type 1} [SmallCategory S]
local notation "I" => (ULift J : Type 1)
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "Al" => OperatorRealization.algebras R


open AlgebraTotalization DiscreteResolution

open OperatorSingleton
attribute [local instance] HasDerivedCategory.standard

namespace Rows

open OperatorDescent OperatorDescent.Strings AlgebraRoof.Family
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable {W : Type} [Category.{0} W]

variable {V : W ⥤ S × J ⥤ ChainAlgebra R} (T : Total (together V))
local notation "forgetR" => AlgebraRoof.forget R
local notation "cv" => CategoryTheory.Functor.obj CategoryTheory.Functor.curry (Total.values T)

/-- The underlying arrow of a coherent map on a parameter category. -/
@[expose] def readOver {R : CommRingCat.{0}} {S : Type 1} [SmallCategory S]
    {F G : nerve S ⟶ (TotalLoc.derivedAlgebras R).obj} (e : Edge pt(F) pt(G)) :
    read F ⋙ AlgebraRoof.forget R ⟶ read G ⋙ AlgebraRoof.forget R :=
  CategoryTheory.Functor.whiskerRight (readMap e) (AlgebraRoof.forget R)

/-- Reading a row commutes with restricting the whole diagram to it. -/
@[expose] def rowIso (x : W) : read (row T x) ⋙ forgetR ≅ (cv).obj x :=
  CategoryTheory.Functor.isoWhiskerRight
    (eqToIso (read_pre ((insertRow W S).obj x) T.functor)) (forgetR)

theorem pass_square {C Y₀ : Type*} [Category* C] [Category* Y₀]
    (H : C ⥤ Y₀) {a b c d : C} {f : a ⟶ b} {g : b ⟶ d} {i : a ⟶ c} {j : c ⟶ d}
    (h : f ≫ g = i ≫ j) : H.map f ≫ H.map g = H.map i ≫ H.map j := by
  rw [← H.map_comp, ← H.map_comp, h]

theorem move_square {x y : W} (f : x ⟶ y) :
    readOver (move T f) ≫ (rowIso T y).hom = (rowIso T x).hom ≫ (cv).map f := by
  let i := insertRow W S
  have a := read_strict T.functor (i.map f)
  have h : readMap (move T f) ≫ eqToHom (read_pre (i.obj y) T.functor) =
      eqToHom (read_pre (i.obj x) T.functor) ≫
        CategoryTheory.Functor.whiskerRight (i.map f) (read T.functor) := by
    rw [← a, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  let H := (CategoryTheory.Functor.whiskeringRight S _ _).obj (forgetR)
  exact pass_square H h

variable (e : CategoryTheory.Functor.curry.obj T.values ≅ V ⋙ derived R S J)

/-- The identification of a chosen algebra limit with the row of complexes. -/
@[expose] def label (e : CategoryTheory.Functor.curry.obj T.values ≅ V ⋙ derived R S J) (x : W) : read (row T x) ⋙ forgetR ≅ (derived R S J).obj (V.obj x) :=
  rowIso T x ≪≫ e.app x

theorem label_move {x y : W} (f : x ⟶ y) :
    readOver (move T f) ≫ (label T e y).hom =
      (label T e x).hom ≫ (derived R S J).map (V.map f) := by
  rw [label, label, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    move_square, Category.assoc, Category.assoc]
  exact congrArg ((rowIso T x).hom ≫ ·) (e.hom.naturality f)

end Rows

end Masullo.Complete.EInfinity.CechLimit
