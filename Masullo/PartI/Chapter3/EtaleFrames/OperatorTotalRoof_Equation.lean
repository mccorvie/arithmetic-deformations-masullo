module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Fraction

/-!
# The underlying map after both endpoint identifications

Paper: Complete I.3.5.3.1, pp. 102–103. Compute with a simultaneous identification of all rows. The left leg cancels by an actual quasi-isomorphism.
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

theorem cancel_marked {C : Type*} [Category* C] {x y z a b d : C}
    {l : x ⟶ y} {r : x ⟶ z} {t : y ⟶ z} {L : a ⟶ b} {R : a ⟶ d}
    (i : x ≅ a) (j : y ≅ b) (k : z ≅ d)
    (hl : l ≫ j.hom = i.hom ≫ L) (hr : r ≫ k.hom = i.hom ≫ R)
    (h : l ≫ t = r) :
    L ≫ j.inv ≫ t ≫ k.hom = R := by
  apply (cancel_epi i.hom).mp
  rw [← Category.assoc, ← hl, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, h, hr]

theorem Good.isIso {A B : S × J ⥤ ChainAlgebra R} {f : A ⟶ B} (h : Good f) :
    IsIso ((derived R S J).map f) := by
  haveI : ∀ s, IsIso (((derived R S J).map f).app s) :=
    fun s => (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (h.total s)
  exact NatIso.isIso_of_isIso_app _

variable {V : W ⥤ S × J ⥤ ChainAlgebra R} (T : Total (together V))
local notation "forgetR" => AlgebraRoof.forget R
local notation "cv" => CategoryTheory.Functor.obj CategoryTheory.Functor.curry (Total.values T)

theorem fraction_mark (e : CategoryTheory.Functor.curry.obj T.values ≅ V ⋙ derived R S J)
    {x y z : W} (l : x ⟶ y) (r : x ⟶ z) (t : Edge pt(row T y) pt(row T z))
    (h : homMk (move T l) ≫ homMk t = homMk (move T r)) :
    (derived R S J).map (V.map l) ≫ (label T e y).inv ≫ readOver t ≫ (label T e z).hom =
      (derived R S J).map (V.map r) :=
  cancel_marked (label T e x) (label T e y) (label T e z) (label_move T e l) (label_move T e r)
    (over_triangle T l r t h)

end Rows

end Masullo.Complete.EInfinity.CechLimit
