module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactorDescent_Products

/-!
# Transport of refinement along strict quasi-isomorphisms

Paper: Complete I.3.5.3.1, pp. 102–103. Levelwise comparisons
give a commutative square on the original total cochain maps.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

namespace Labelled

open DerivedCategory Holim

variable {I J : Type} [SmallCategory I] [SmallCategory J] {R : Type} [CommRing R]
  (P : (I × J)ᵒᵖ ⥤ Type)
local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "Z" => ComplexShape.up ℤ

/-- A particular transition between two families of complexes passes the
totalization test. -/
@[expose] def Pass (X : I × J ⥤ CochainComplex M ℤ) {i j : I} (f : i ⟶ j) : Prop :=
  QuasiIso (System.limMap (System.homOfNatTrans ((Functor.curry.obj X).map f)))

theorem pass_iff {X Y : I × J ⥤ CochainComplex M ℤ} (u : X ⟶ Y)
    (h : ∀ x, QuasiIso (u.app x)) {i j : I} (f : i ⟶ j) :
    Pass X f ↔ Pass Y f := by
  let R' := CommRingCat.of R
  let D := (totalFunctor R J) ⋙ Q
  let a := Functor.curry.map u
  have e (l : I) : IsIso (D.map (a.app l)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr
      (CechLimit.pointwise (R := R') (a.app l) (fun m => h (l,m)))
  exact (CechLimit.strict_iff (R := R') ((Functor.curry.obj X).map f)).symm.trans
    ((isIso_Q_map_iff_quasiIso _ _).symm.trans
      ((Detection.move_test D (a.naturality f) (e i) (e j)).trans
        ((isIso_Q_map_iff_quasiIso _ _).trans
          (CechLimit.strict_iff (R := R') ((Functor.curry.obj Y).map f)))))

theorem pass_presentation {T : P.Elementsᵒᵖ ⥤ CochainComplex M ℤ}
    {X : I × J ⥤ CochainComplex M ℤ} (a : Presentation P T X) {i j : I} (f : i ⟶ j) :
    Pass X f ↔ Pass (products P T) f :=
  pass_iff a.iso.hom (fun _ => inferInstance) f

end Labelled

end Masullo.Complete.EInfinity.CechLimit
