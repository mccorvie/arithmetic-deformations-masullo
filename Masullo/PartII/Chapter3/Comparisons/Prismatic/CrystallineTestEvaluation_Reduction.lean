module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTestEvaluation_Strings
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineQuotientTests

/-!
# Evaluation and reduction of marked strings

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. Evaluation at a quotient
point and reduction of the value at the integral point are joined by the
homotopy associated to the quotient arrows.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked.MarkedFamily

open CategoryTheory AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimewiseComparisonUncompleted
open Prismatic CrystallineFlatAlgebra
attribute [local instance] HasDerivedCategory.standard instCocontinuous_of_bs_3_12

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "S" => B ⧸ Ideal.map (toCompletedBase G p) G.I
local notation "𝐏" => completedBP p N
local notation "𝐐" => crystallineBP p N
local notation "π₀" => crystallineProjection p N
local notation "Y" => adamsOver p N f
local notation "Z" => twistedTarget f p N
local notation "e" => adamsTwistIso p N f
local notation "L" => DiagonalChart f × SimplexCategory
local notation "d" => indexDown (L)
local notation "E" => deltaRings 𝐏 Y
local notation "v" => d ⋙ M.adamsTests
local notation "w" => d ⋙ M.pointedQuotientTests ⋙ changeTestsSite π₀ Y
local notation "η" => Functor.whiskerLeft (d) M.changeTestsSquare
local notation "C" => replacement (d ⋙ M.algebras)
local notation "D" => replacement (d ⋙ M.fibre)
local notation "R" => restrictAlgebras (Ideal.Quotient.mk (Ideal.map (toCompletedBase G p) G.I))

/-- Integral coefficient identification on all strings of marked diagrams. -/
@[expose] def adamsStringsIso : replacement (v ⋙ E) ≅ C :=
  replacementMapIso (Functor.isoWhiskerLeft (d) M.adamsTestsIso)

/-- Integral evaluation followed by the identification with the marked terms. -/
@[expose] def integralEvaluation : replacement E ⟶ C :=
  evaluateTests M.adamsTests ≫ M.adamsStringsIso.hom

/-- Evaluation on the twisted points with values in the marked fibres. -/
@[expose] def quotientEvaluation : replacement (deltaRings 𝐐 Z) ⟶ D :=
  evaluateTests M.twistedTests ≫ M.quotientStringsIso.hom

/-- Coefficients of a quotient test, over the original base. -/
@[expose] def quotientValues : replacement (w ⋙ E) ⟶ D ⋙ R :=
  changeValues π₀ Y e M.pointedQuotientTests ≫
    Functor.whiskerRight M.quotientStringsIso.hom R

/-- The quotient arrows transported through the two coefficient identifications. -/
@[expose] def reduceStrings : C ⟶ D ⋙ R :=
  M.adamsStringsIso.inv ≫ coefficients (Functor.whiskerRight (η) E) ≫ M.quotientValues

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. On every string the reduction
is the class of its last value modulo the extension of the base ideal. -/
theorem reduceStrings_apply (a : SimplexCategory) (x : (C).obj a)
    (s : Fin (a.len + 1) ⥤ AsSmall.{u+1} (L)) :
    let i := (d).obj (s.obj (Fin.last a.len))
    (M.reduceStrings.app a).hom x s = markedClass (M.diagram i.1) i.2 (x s) := by
  intro i
  refine (M.quotientTestsIso_apply i ((M.adamsTestsIso.inv.app i).hom (x s))).trans ?_
  exact congrArg (markedClass (M.diagram i.1) i.2)
    (ConcreteCategory.congr_hom (M.adamsTestsIso.inv_hom_id_app i) (x s))

theorem integralEvaluation_reduce :
    M.integralEvaluation ≫ M.reduceStrings =
      (restrictStrings E (v) ≫ coefficients (Functor.whiskerRight (η) E)) ≫
        M.quotientValues := by
  erw [integralEvaluation, reduceStrings, Category.assoc (evaluateTests M.adamsTests),
    Iso.hom_inv_id_assoc, Category.assoc]
  rfl

theorem changePull_quotientEvaluation :
    changePull π₀ Y (e).inv ≫ Functor.whiskerRight M.quotientEvaluation R =
      restrictStrings E (w) ≫ M.quotientValues := by
  unfold quotientEvaluation quotientValues
  erw [Functor.whiskerRight_comp, ← Category.assoc]
  exact (congrArg (· ≫ Functor.whiskerRight M.quotientStringsIso.hom R)
    (changePull_evaluate π₀ Y e M.pointedQuotientTests)).trans (Category.assoc _ _ _)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The two sides of the
projection square agree in the derived category of the completed base. -/
theorem evaluationSquare :
    (total B).map (M.integralEvaluation ≫ M.reduceStrings) =
      (total B).map (changePull π₀ Y (e).inv ≫ Functor.whiskerRight M.quotientEvaluation R) := by
  refine (congrArg (total B).map M.integralEvaluation_reduce).trans ?_
  refine Eq.trans ?_ (congrArg (total B).map M.changePull_quotientEvaluation).symm
  refine ((total B).map_comp _ _).trans (Eq.trans ?_ ((total B).map_comp _ _).symm)
  exact congrArg (· ≫ (total B).map M.quotientValues) (restrictStrings_total E (η))

section Transport

private theorem transport {T U : Type u} [CommRing T] [CommRing U] (r : T →+* U)
    {K : CosimplicialObject (CommAlgCat.{u+1} T)}
    {H J : CosimplicialObject (CommAlgCat.{u+1} U)}
    (a : K ⟶ H ⋙ restrictAlgebras r) (b : H ⟶ J)
    {X₀ : DerivedCategory (ModuleCat.{u+1} U)}
    (t : (total U).obj H ≅ X₀) (z : X₀ ⟶ (total U).obj J)
    (h : t.hom ≫ z = (total U).map b) :
    (total T).map (a ≫ Functor.whiskerRight b (restrictAlgebras r)) ≫
        (restrictTotal r J).hom =
      ((total T).map a ≫ (restrictTotal r H).hom ≫
        (ModuleCat.restrictScalars.{u+1} r).mapDerivedCategory.map t.hom) ≫
        (ModuleCat.restrictScalars.{u+1} r).mapDerivedCategory.map z := by
  rw [Functor.map_comp, Category.assoc, restrictTotal_natural, Category.assoc,
    Category.assoc, ← Functor.map_comp, h]

end Transport

/-- Scalar restriction of the twisted evaluation, with the source and the
target identified by the comparison isomorphisms on totals. -/
theorem evaluationSquare_delta :
    (toDelta 𝐏 Y).hom ≫ evaluateDelta M.adamsTests ≫
        (total B).map M.adamsStringsIso.hom ≫ (total B).map M.reduceStrings ≫
        (restrictTotal (π₀).hom.toRingHom D).hom =
      (extAdj π₀).homEquiv _ _ ((ext π₀).map (toDelta 𝐏 Y).hom ≫
        rawBC π₀ Y ≫ deltaPullback 𝐐 (e).inv) ≫
      (ModuleCat.restrictScalars.{u+1} (π₀).hom.toRingHom).mapDerivedCategory.map
        (evaluateDelta M.twistedTests ≫ (total S).map M.quotientStringsIso.hom) := by
  let z := evaluateDelta M.twistedTests ≫ (total S).map M.quotientStringsIso.hom
  have hz : (toDelta 𝐐 Z).hom ≫ z = (total S).map M.quotientEvaluation := by
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ (total S).map M.quotientStringsIso.hom)
      (toDelta_evaluateDelta M.twistedTests)).trans ((total S).map_comp _ _).symm
  have ht := transport (π₀).hom.toRingHom (changePull π₀ Y (e).inv)
    M.quotientEvaluation (toDelta 𝐐 Z) z hz
  have hr := congrArg (· ≫ (ModuleCat.restrictScalars.{u+1}
    (π₀).hom.toRingHom).mapDerivedCategory.map z) (changePull_adj π₀ Y (e).inv)
  refine Eq.trans ?_ (ht.trans hr)
  refine Eq.trans ?_ (congrArg (· ≫ (restrictTotal (π₀).hom.toRingHom D).hom) M.evaluationSquare)
  erw [← Category.assoc, toDelta_evaluateDelta, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc]
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked.MarkedFamily
