module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Path

/-!
# Derived completion units in the category of algebra diagrams

Paper: Complete I.3.5.3.1, p. 102. Use the actual coherent algebra map
and the forgetful functor at arity one. The unit criterion uses the
reflection at the indicated ideal, including its specified unit.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher Masullo.Complete.EInfinity CechLimit
open CAlgEndpoint SectionLimit Holim AlgebraTotalization
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
variable {S : Type 1} [SmallCategory S] {W : Type} [Category.{0} W]
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

open OperatorSingleton AlgebraRoof.Family OperatorDescent.Strings

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "Al" => OperatorRealization.algebras R
local notation "U" => AlgebraRoof.forget R
local notation "Q" => DerivedCategory.Q
local notation "Ev" => ChainAlgebra.evaluation R

variable {n : ℕ}

@[expose] def Completes (b : Fin n → R)
    {X Y : nerve S ⟶ (D₀).obj} (e : Edge pt(X) pt(Y)) : Prop :=
  ∀ s, Presents b ((Rows.readOver e).app s)

variable (A : S ⥤ ChainAlgebra R)

/-- Arity one of a strict diagram, after localization. -/
@[expose] def realizationMark :
    read (nerveMap A ≫ Al) ⋙ U ≅ A ⋙ Ev ⋙ Q :=
  CategoryTheory.Functor.isoWhiskerRight (eqToIso (read_pre A (Al))) (U) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft A (forgetIso R)

variable {A} {B : S ⥤ ChainAlgebra R}

theorem realizationMark_natural (f : A ⟶ B) :
    Rows.readOver (leg f) ≫ (realizationMark B).hom =
      (realizationMark A).hom ≫ CategoryTheory.Functor.whiskerRight f (Ev ⋙ Q) := by
  have h : readMap (leg f) ≫ eqToHom (read_pre B (Al)) =
      eqToHom (read_pre A (Al)) ≫ CategoryTheory.Functor.whiskerRight f (read (Al)) := by
    rw [← Rows.read_strict (Al) f, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  let H := (CategoryTheory.Functor.whiskeringRight S _ _).obj (U)
  erw [realizationMark, realizationMark, Iso.trans_hom, Iso.trans_hom, ← Category.assoc]
  refine (congrArg (· ≫ _) (Rows.pass_square H h)).trans ?_
  erw [Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) (NatTrans.ext (funext fun i => ?_))
  exact (forgetIso R).hom.naturality (f.app i)

theorem leg_completes (b : Fin n → R) (f : A ⟶ B)
    (h : ∀ i, Presents b (DerivedCategory.Q.map ((Ev).map (f.app i)))) :
    Completes (R := R) (X := nerveMap A ≫ Al) (Y := nerveMap B ≫ Al) b (leg f) :=
  fun i => (h i).change ((realizationMark A).app i) ((realizationMark B).app i)
    (NatTrans.congr_app (realizationMark_natural f) i)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
