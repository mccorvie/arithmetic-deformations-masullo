module

public import Masullo.Foundations.PrismaticSite.Basic
public import Masullo.Foundations.PrismaticSite.QCrystallinePeriod
public import Masullo.Foundations.PrismaticSite.QCrystallinePresentation
public import Masullo.Foundations.PrismaticSite.QCrystallineTwist
public import Masullo.Foundations.PrismaticSite.QCrystallineDescent

/-!
# Affine q-crystalline sections and the twisted prismatic comparison

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §§16.1–16.2.
The map on diagrams is unconditional. Passing from sheaf cohomology to
the diagram model uses descent for the **ordinary** prismatic structure
sheaf. No comparison between the two cohomology theories is an input.

* `QCrystallineBase` contains the q-PD conditions and coefficient rings.
* `QCrystallinePeriod` constructs the Fontaine q-PD base for every `Cyclo p`.
* `QCrystallineSite` contains the site of thickenings and `qSections`.
* `QCrystallineNerve` contains `QPresentation`, `smallNerve` and `smallRes`.
* `QCrystallinePresentation` connects the lifts to completed polynomial quotients.
* `QCrystallineTwist` constructs the functor on tests.
* `QCrystallineDescent` compares diagram and sheaf sections by sheafification.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
open scoped PowerSeries TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard

section Bot
open DerivedCategory
variable {C : Type 1} [SmallCategory C] {A : Type 1} [CommRing A]

/-- Over the indiscrete topology, derived diagram limits agree with
derived sheaf sections by the equivalence taking a sheaf to its diagram. -/
@[expose] def botSectionsIso (M : Sheaf (⊥ : GrothendieckTopology C) (ModuleCat.{1} A)) :
    diagramSections M.obj ≅
      (derivedGlobalSections A (⊥ : GrothendieckTopology C)).obj
        (Plus.Q.obj (inDegreeZero M)) := by
  let e := sheafBotEquivalence (C := C) (ModuleCat.{1} A)
  let G := globalSections A (⊥ : GrothendieckTopology C)
  have : e.inverse.Additive := ⟨rfl⟩
  have : e.functor.Additive := ⟨rfl⟩
  let u : lim ⟶ e.inverse ⋙ G := 𝟙 _
  let v : G ⟶ e.functor ⋙ lim := 𝟙 _
  refine ⟨transferZero lim G e.inverse u (M := M.obj) (𝟙 M),
    transferZero G lim e.functor v (M := M) (𝟙 M.obj), ?_, ?_⟩
  · erw [← transferZero_comp, e.functor.map_id, Category.id_comp, Category.id_comp]
    exact transferZero_id _ _
  · erw [← transferZero_comp, e.inverse.map_id, Category.id_comp, Category.id_comp]
    exact transferZero_id _ _

end Bot

local notation "SmoothZ" => smoothZ.FullSubcategory

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)

/-- Paper: BS Definition 16.12, p. 111. The semilinear Frobenius of the
structure sheaf uses the full test rings, without requiring φ(J) ⊆ J. -/
@[expose] def qOFrob (R : SmoothZ) :
    qO b R ⟶ (sheafCompose (qTopology b R)
      (ModuleCat.restrictScalars.{1}
        (DeltaRing.frobenius p.val b.P.obj.carrier).ulift.{1,1})).obj (qO b R) :=
  ObjectProperty.homMk
    { app := fun E => testFrob b.P ((qUnder b R).obj E)
      naturality := by
        intro E F f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact congrArg ULift.up
          (((qUnder b R).map f).right.hom.map_frobenius (ULift.down x)).symm }

/-- Paper: BS Definition 16.12, p. 111. The semilinear endomorphism of
additive derived sections induced by Frobenius on the rings of the site. -/
@[expose] def qFrob (R : SmoothZ) :
    (qSections b).obj R ⟶
      (ModuleCat.restrictScalars.{1}
      (DeltaRing.frobenius p.val b.P.obj.carrier)).mapDerivedCategory.obj
        ((qSections b).obj R) :=
  let e := (lowerSections b.ring).mapIso (botSectionsIso (qO b R))
  e.hom ≫ (ModuleCat.restrictScalars.{1}
    (ULift.ringEquiv (R := b.P.obj.carrier)).symm.toRingHom).mapDerivedCategory.map
    (twistedAction (qTopology b R) _ (DeltaRing.frobenius p.val b.P.obj.carrier).ulift
      (qO b R) (qOFrob b R)) ≫ (twistLiftIso b.P).hom.app _ ≫
    (ModuleCat.restrictScalars.{1}
      (DeltaRing.frobenius p.val b.P.obj.carrier)).mapDerivedCategory.map e.inv

/-- Paper: BS Theorem 16.18, p. 113. The source in the ordinary sheaf model. -/
@[expose] def twistedDeltaSections : SmoothZ ⥤ DerivedCategory (ModuleCat.{1} b.ring) :=
  (twistFunctor b.P).rightOp ⋙ deltaFunctor b.P

/-- The canonical comparison from diagram sections to sheaf cohomology
on the twisted family. This is where flat descent enters. -/
@[expose] def twistSheafification :
    (twistFunctor b.P).rightOp ⋙ prismaticDiagram b.P ⟶ twistedDeltaSections b :=
  Functor.whiskerLeft _ (prismaticSheafification b.P)

section Restriction

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {A : Type 1} [CommRing A]
  (T : C ⥤ D) (M : D ⥤ ModuleCat.{1} A) {F F' : C ⥤ Type} {G G' : D ⥤ Type}

/-- Change the test category and its points simultaneously. -/
@[expose] def changeTests (η : F ⟶ T ⋙ G) :
    (AsSmall.{1} F.Elements)ᵒᵖᵒᵖ ⥤ (AsSmall.{1} G.Elements)ᵒᵖᵒᵖ :=
  (opOpEquivalence _).functor ⋙ AsSmall.down ⋙ η.mapElements ⋙
    Functor.Elements.precomp T G ⋙ AsSmall.up ⋙ (opOpEquivalence _).inverse

/-- Restrict the derived cone along a change of test category. -/
@[expose] def changeTestSections (η : F ⟶ T ⋙ G) :
    (pointedSections M).obj (op G) ⟶ (pointedSections (T ⋙ M)).obj (op F) :=
  diagramRestriction ((forgetPoint G).leftOp ⋙ M) (changeTests T η)

theorem changeTestSections_pre (a : F' ⟶ F) (η : F ⟶ T ⋙ G) :
    changeTestSections T M (a ≫ η) =
      changeTestSections T M η ≫ (pointedSections (T ⋙ M)).map a.op :=
  diagramRestriction_comp ((forgetPoint G).leftOp ⋙ M) (onPoints a).op (changeTests T η)

theorem changeTestSections_post (η : F ⟶ T ⋙ G') (c : G' ⟶ G) :
    changeTestSections T M (η ≫ Functor.whiskerLeft T c) =
      (pointedSections M).map c.op ≫ changeTestSections T M η :=
  diagramRestriction_comp ((forgetPoint G).leftOp ⋙ M) (changeTests T η) (onPoints c).op

theorem changeTestSections_natural (a : F' ⟶ F) (c : G' ⟶ G)
    (η : F ⟶ T ⋙ G) (θ : F' ⟶ T ⋙ G') (h : a ≫ η = θ ≫ Functor.whiskerLeft T c) :
    (pointedSections M).map c.op ≫ changeTestSections T M θ =
      changeTestSections T M η ≫ (pointedSections (T ⋙ M)).map a.op := by
  rw [← changeTestSections_post, ← changeTestSections_pre, h]

end Restriction

/-- Paper: BS Theorem 16.18, p. 113. The map on derived limits obtained by
restricting along the Frobenius-linearized test functor. -/
@[expose] def prismDiagramToQ :
    (twistFunctor b.P).rightOp ⋙ prismaticDiagram b.P ⟶ qSections b where
  app R := (lowerSections b.ring).map (changeTestSections (QTest.forget b)
    (testModules b.P) (twistPoints b R))
  naturality R S f := by
    have h := changeTestSections_natural (QTest.forget b) (testModules b.P)
      ((qPoints b).map f.op) (pointMap (twistMap b.P f)) (twistPoints b R)
      (twistPoints b S) (twistPoints_natural b f)
    exact ((lowerSections b.ring).map_comp _ _).symm.trans
      ((congrArg (fun v => (lowerSections b.ring).map v) h).trans
        ((lowerSections b.ring).map_comp _ _))

/-- The component is the restriction of the derived cone along the
pointed test functor of BS Theorem 16.18. -/
theorem prismDiagramToQ_app (R : SmoothZ) :
    (prismDiagramToQ b).app R = (lowerSections b.ring).map
      (diagramRestriction (deltaPre b.P (twistedTarget b.P R)) (prismTests b R)) := by rfl

/-- Paper: BS Theorem 16.18, p. 113. Restriction from twisted prismatic
cohomology to q-crystalline cohomology. The only descent hypothesis identifies
the ordinary prismatic sheaf model with its own diagram of test rings. -/
@[expose] def prismToQ [h : IsIso (twistSheafification b)] :
    twistedDeltaSections b ⟶ qSections b :=
  inv (I := h) (twistSheafification b) ≫ prismDiagramToQ b

/-- The comparison on the sheaf model is characterized by restriction
of the derived cone on test rings. -/
theorem prismToQ_restrict [IsIso (twistSheafification b)] :
    twistSheafification b ≫ prismToQ b = prismDiagramToQ b := by
  exact IsIso.hom_inv_id_assoc (twistSheafification b) (prismDiagramToQ b)

/-- At the integer point over the Taylor base, Frobenius moves q.
The two power series differ already in their coefficient of degree p. -/
theorem taylor_frob_moves (p : Nat.Primes) [Fact p.val.Prime] :
    let a := QBase.taylor p
    ∃ (E : (QSite a integerPoint)ᵒᵖ) (x : (qO a integerPoint).obj.obj E),
      (qOFrob a integerPoint).hom.app E x ≠ x := by
  let a := QBase.taylor p
  have : IsAdicComplete (Ideal.span {(p.val : a.V)}) a.V :=
    inferInstanceAs (IsAdicComplete (Ideal.span {(p.val : ℤ_[p.val])}) ℤ_[p.val])
  let E : (QSite a integerPoint)ᵒᵖ := op (op (AsSmall.up.obj (integerTest a)))
  refine ⟨E, ULift.up a.q, fun h => ?_⟩
  let := DeltaRing.qDeRham p.val
  let x : Polynomial ℤ_[p.val] := 1 + Polynomial.X
  have hx : x ^ p.val = x := by
    apply Polynomial.coe_injective
    rw [Polynomial.coe_pow, show (x : PowerSeries ℤ_[p.val]) = 1 + PowerSeries.X by
      rw [show x = 1 + Polynomial.X from rfl, Polynomial.coe_add, Polynomial.coe_one,
        Polynomial.coe_X]]
    exact DeltaRing.frobenius_one_add_X_qDeRham.symm.trans (congrArg ULift.down h)
  have he := congrArg (fun y : Polynomial ℤ_[p.val] => y.coeff p.val) hx
  have hp : p.val.Prime := Fact.out
  simp [x, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one, Polynomial.coeff_X,
    hp.ne_zero, Ne.symm hp.ne_one] at he

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Joint non-vacuity at the period base. Every cyclotomic datum gives
a nonzero completed target and the constant Witt ring nerve at ℤ. -/
theorem period_empty_nerve (c : Cyclo p) :
    let a := QBase.period c
    Nontrivial ((qTarget a).obj integerPoint) ∧
    ∃ _s : SmallEnvelopes a integerPoint (emptyPresentation a),
      smallNerve a integerPoint (emptyPresentation a) =
        (Functor.const SimplexCategory).obj ((underAlgebras a.P).obj a.selfTest.U) := by
  let a := QBase.period c
  have : IsAdicComplete (Ideal.span {(p.val : a.V)}) a.V := c.adic
  have : Nontrivial a.V := inferInstanceAs (Nontrivial 𝒪[c.C])
  exact ⟨(integerTargetEquiv a).surjective.nontrivial, integerEnvelopes a, integerNerve_constant a⟩

end Masullo.Foundations.PrismaticSite
