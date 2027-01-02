module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalDiagram
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalLaurent
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowResult

/-! Complete II.3.8.4.1, p. 211. From the original Laurent orbit to the sheaf fibre. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open FixedRecovery LiftConstants
open Coherent
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R B : CommAlgCat.{u} (T ⧸ H)} {e : T}
    {D : RelativeCech p R} {E : RelativeCech p B}
    (f : R ⟶ B) (a : chart D ⟶ chart E ⋙ forgetMark f)


section
variable {X Y : CosimplicialObject CommRingCat.{u}} (p : Nat.Primes) [Fact p.val.Prime]
    (v : X ⟶ X) (w : Y ⟶ Y) (t : X ⟶ Y)

private theorem completion_square (h : v ≫ t = t ≫ w) :
    Choices.induced _ _ _ h ≫ toCompleted p w =
      toCompleted p v ≫ Choices.induced (action p v) (action p w)
        (Functor.whiskerRight t (completion p.val)) (by
          unfold action
          rw [← Functor.whiskerRight_comp, h, Functor.whiskerRight_comp]) := by
  unfold toCompleted
  rw [Choices.induced_comp, Choices.induced_comp]
  congr 1
  exact NatTrans.ext (funext fun i ↦ (LiftConstants.unit p.val).naturality (t.app i))
end

private theorem pasteSquare {C : Type*} [Category* C] {A B X Y U V : C}
    {x : A ⟶ B} {y : X ⟶ Y} {z : U ⟶ V} {a : A ⟶ X} {b : B ⟶ Y} {c : X ⟶ U}
    {d : Y ⟶ V} (h : x ≫ b = a ≫ y) (k : y ≫ d = c ≫ z) :
    x ≫ b ≫ d = (a ≫ c) ≫ z := by
  rw [← assoc, h, assoc, k, assoc]

/-- The original affine fixed object maps integrally to the completed fibre. -/
@[expose] def direct (he : H = Ideal.span {e}) (L : RelativeLaurent D e) :
    Choices.fixedObject L.frob ⟶ diagramFixed e (simplices he D) :=
  Reflection.toPerfect he L ≫ toCompleted p (Reflection.action he D) ≫
    (diagramIso e (simplices he D)).hom

theorem direct_one (he : H = Ideal.span {e}) (L : RelativeLaurent D e) :
    fixedOne L.frob ≫ direct he L = diagramOne e (simplices he D) := by
  have i := fixedOne_natural _ _ _ (Reflection.comparison_comm he L)
  have j := fixedOne_natural _ _ _ (LiftConstants.square p (Reflection.action he D))
  unfold direct
  erw [← assoc, i, ← assoc, j]
  exact diagramIso_one e (simplices he D)

/-- The integral restriction on the completed fibres with both endpoints specified. -/
@[expose] def chartRestriction (he : H = Ideal.span {e}) :
    diagramFixed e (simplices he D) ⟶ diagramFixed e (simplices he E) :=
  restrict (testLift f he a) e

private theorem final_square (he : H = Ideal.span {e}) :
    Choices.induced _ _ _ (diagram_comm e (testLift f he a)) ≫
      (diagramIso e (simplices he E)).hom =
        (diagramIso e (simplices he D)).hom ≫ chartRestriction f a he :=
  diagramIso_natural e (testLift f he a)

theorem direct_square (he : H = Ideal.span {e}) (L : RelativeLaurent D e) (K : RelativeLaurent E e) :
    laurentRestriction f a L K ≫ direct he K =
      direct he L ≫ chartRestriction f a he := by
  exact pasteSquare (specialization_square f a he L K)
    (pasteSquare (completion_square p _ _ _ (perfect_comm f a he)) (final_square f a he))

/-- A single integral arrow to the marked fixed points. -/
@[expose] def toMarked (he : H = Ideal.span {e}) (L : RelativeLaurent D e) : Choices.fixedObject L.frob ⟶ ResidueFibre.fixed p R e :=
  direct he L ≫ recovery he D

theorem toMarked_one (he : H = Ideal.span {e}) (L : RelativeLaurent D e) (W : Model p R e) : fixedOne L.frob ≫ toMarked he L = markedOne W := by
  rw [toMarked, ← assoc, direct_one]
  exact recovery_one he D W

section
variable (P : Prism p.val T) {A : CommAlgCat.{u} (T ⧸ P.ideal)}
    [Algebra.Smooth (T ⧸ P.ideal) A] {C : RelativeCech p A}

theorem direct_iso (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent C e) (r : ℕ) :
    IsIso ((FiniteFixed.derivedReduction (p.val ^ r)).map (direct he L)) := by
  have h := Reflection.invert_toPerfect_pow P he hb hp L r
  have i := LiftConstants.invert p _ (Reflection.action_power he C) (Reflection.regular_rings he C) r
  unfold direct
  erw [Functor.map_comp, Functor.map_comp]
  have t := ((FiniteFixed.derivedReduction (p.val ^ r)).mapIso
    (diagramIso e (simplices he C))).isIso_hom
  exact IsIso.comp_isIso' h (IsIso.comp_isIso' i t)

theorem toMarked_iso (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent C e) (r : ℕ) :
    IsIso ((FiniteFixed.derivedReduction (p.val ^ r)).map (toMarked he L)) := by
  rw [toMarked, Functor.map_comp]
  exact IsIso.comp_isIso' (direct_iso P he hb hp L r)
    (isIso_derivedReduction_pow _ _ (recovery_mod P he C hp) r)
end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
