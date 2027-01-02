module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ShiftedResolution
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_SpecFunctions
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_GluedAgreement_Completed
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperAnalyticCech

/-!
# Comparison on sections before taking the Čech nerve

Paper: Complete I.3.5.3.2–3, pp. 103–104. Both the glued and the affine
maps use the same comparison of complexes of sheaves.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
open CategoryTheory Limits Opposite TauCeti
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open ProperBeta ShiftedResolution
open AlgebraicGeometry (Scheme Spec)
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "T(" Y ")" => AnalyticEtale.topology Y
local notation "G(" Y ")" => specFunctions Y
local notation "F(" Y ")" => specFunctionsPullback Y
local notation "P(" J ")" => Support.sect (Support.shifted (InjectiveResolution.cocomplex J))

section
variable {Y : AdicSpace.{0}} {X Z : Scheme.{0}} {V W : AnalyticEtale Y}

/-- Evaluation on the whole analytic site, also used at intersections. -/
@[expose] def evaluate (V : AnalyticEtale Y) : Sheaf T(Y) Ab ⥤ Ab :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)

instance evaluateAdditive (V : AnalyticEtale Y) : (evaluate V).Additive := ⟨by intros; rfl⟩

/-- Restriction to a spectrum of functions followed by analytic sheafification. -/
@[expose] def localUnit (V : AnalyticEtale Y) (f : (G(Y)).obj V ⟶ X) :
    atScheme (op X) ⟶ F(Y) ⋙ evaluate V where
  app A := A.obj.map f.op ≫ (toSheafify T(Y) ((G(Y)).op ⋙ A.obj)).app (op V)
  naturality A B u := by
    have h := NatTrans.congr_app (toSheafify_naturality T(Y)
      (Functor.whiskerLeft (G(Y)).op u.hom)) (op V)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (u.hom.naturality f.op).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)))

variable [(G(Y)).IsCocontinuous T(Y) Scheme.etaleTopology]
  {m : ℕ} [NeZero m] (J : InjectiveResolution (analyticConstant Y m))

/-- The coefficient isomorphism in the direction used by the shifted resolution. -/
@[expose] def coefficient (Y : AdicSpace.{0})
    [(G(Y)).IsCocontinuous T(Y) Scheme.etaleTopology] (m : ℕ) :
    (F(Y)).obj (ShiftedResolution.coefficients m) ≅ analyticConstant Y m :=
  (specFunctionsConstant Y).symm.app (AddCommGrpCat.of (ULift.{1} (ZMod m)))

/-- Evaluate the fixed shifted comparison after the indicated map on sections. -/
@[expose] def compareAt (V : AnalyticEtale Y) (a : atScheme (op X) ⟶ F(Y) ⋙ evaluate V) :
    (ProperPunctured.sections m).obj (op X) ⟶ (P(J)).obj (op V) :=
  onSections F(Y) m (coefficient Y m) J (evaluate V) a

theorem compareAt_restrict (f : Z ⟶ X) (a : atScheme (op Z) ⟶ F(Y) ⋙ evaluate V) :
    (ProperPunctured.sections m).map f.op ≫ compareAt J V a =
      compareAt J V (restriction f.op ≫ a) :=
  onSections_restrict F(Y) m (coefficient Y m) J (evaluate V) f a

/-- Restriction in the analytic variable commutes with the chain comparison. -/
theorem compareAt_map (b : W ⟶ V) (a : atScheme (op X) ⟶ F(Y) ⋙ evaluate V)
    (r : atScheme (op X) ⟶ F(Y) ⋙ evaluate W)
    (h : ∀ A, a.app A ≫ ((F(Y)).obj A).obj.map b.op = r.app A) :
    compareAt J V a ≫ (P(J)).map b.op = compareAt J W r := by
  let u := toResolution F(Y) m (coefficient Y m) J
  apply HomologicalComplex.Hom.ext
  funext n
  let i := (sectionsIso m (op X)).inv.f n
  let A := (big m).X n
  change (i ≫ a.app A ≫ (u.f n).hom.app (op V)) ≫ _ =
    i ≫ r.app A ≫ (u.f n).hom.app (op W)
  erw [Category.assoc, Category.assoc, ← h, Category.assoc]
  exact congrArg (i ≫ ·) (congrArg (a.app A ≫ ·) ((u.f n).hom.naturality b.op).symm)

/-- Paper: Complete I.3.5.3.2, p. 103. The individual affine map of complexes. -/
@[expose] def localMap (V : AnalyticEtale Y) (f : (G(Y)).obj V ⟶ X) :
    (ProperPunctured.sections m).obj (op X) ⟶ (P(J)).obj (op V) :=
  compareAt J V (localUnit V f)

theorem localMap_restrict (f : Z ⟶ X) (g : (G(Y)).obj V ⟶ Z) :
    (ProperPunctured.sections m).map f.op ≫ localMap J V g = localMap J V (g ≫ f) := by
  rw [localMap, compareAt_restrict, localMap]
  apply congrArg (compareAt J V)
  refine NatTrans.ext (funext fun A => ?_)
  exact (A.obj.map_comp_assoc f.op g.op _).symm

theorem localMap_map (b : W ⟶ V) (f : (G(Y)).obj V ⟶ X) :
    localMap J V f ≫ (P(J)).map b.op = localMap J W ((G(Y)).map b ≫ f) := by
  refine compareAt_map J b _ _ fun A => ?_
  let u := toSheafify T(Y) ((G(Y)).op ⋙ A.obj)
  exact (Category.assoc _ _ _).trans ((congrArg (A.obj.map f.op ≫ ·) (u.naturality b.op).symm).trans
    (A.obj.map_comp_assoc f.op ((G(Y)).map b).op _).symm)

end

section Global
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} (D : SchemeCover s) [Geometry D]


local notation "U" => Scheme.Etale.mk (𝟙 X)

/-- The global transformation evaluated at any analytic object. -/
@[expose] def gluedUnit (V : AnalyticEtale D.space) :
    atScheme (op X) ⟶ (specFunctionsPullback D.space) ⋙ evaluate V where
  app A := (GluedAgreement.unitComparison D A.obj).app (op U) ≫
    ((specFunctionsPullback D.space).obj A).obj.map (GluedAgreement.toIdentity D V).op
  naturality A B u := by
    have h := NatTrans.congr_app (GluedAgreement.unitComparison_natural D u.hom) (op U)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (((specFunctionsPullback D.space).map u).hom.naturality (GluedAgreement.toIdentity D V).op).symm).trans
          (Category.assoc _ _ _).symm)))

variable [(specFunctions D.space).IsCocontinuous (AnalyticEtale.topology D.space) Scheme.etaleTopology]
  {m : ℕ} [NeZero m] (J : InjectiveResolution (analyticConstant D.space m))

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The global cochain map. -/
@[expose] def gluedMap :
    (ProperPunctured.sections m).obj (op X) ⟶
      (P(J)).obj (op (AnalyticEtale.base (locallyNoetherian D))) :=
  compareAt J (AnalyticEtale.base (locallyNoetherian D))
    (gluedUnit D (AnalyticEtale.base (locallyNoetherian D)))

theorem gluedMap_restrict {V : AnalyticEtale D.space}
    (b : V ⟶ AnalyticEtale.base (locallyNoetherian D)) :
    gluedMap D J ≫ (P(J)).map b.op = compareAt (X := X) (Y := D.space) J V (gluedUnit D V) := by
  have : IsIso (U).hom := inferInstanceAs (IsIso (𝟙 X))
  have := anEtale_terminal D
  have t := IsTerminal.isTerminalObj (anEtale D) U (Stacks.EtaleCohomology.isTerminalOfIsIsoHom U)
  refine compareAt_map J b (gluedUnit D _) (gluedUnit D V) fun A => ?_
  let H := ((specFunctionsPullback D.space).obj A).obj
  have e := t.hom_ext (b ≫ GluedAgreement.toIdentity D _) (GluedAgreement.toIdentity D V)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((H.map_comp _ _).symm.trans (congrArg H.map (congrArg Quiver.Hom.op e))))

theorem gluedMap_agrees {V : AnalyticEtale D.space}
    (b : V ⟶ AnalyticEtale.base (locallyNoetherian D))
    (l : (specFunctions D.space).obj V ⟶ X) (hl : Agrees D V.π l) :
    gluedMap D J ≫ (P(J)).map b.op = localMap (X := X) (Y := D.space) J V l := by
  rw [gluedMap_restrict]
  apply congrArg (compareAt (X := X) (Y := D.space) J V)
  exact NatTrans.ext (funext fun A => GluedAgreement.unitComparison_identity D (P := A.obj) V l hl)

end Global
end Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
