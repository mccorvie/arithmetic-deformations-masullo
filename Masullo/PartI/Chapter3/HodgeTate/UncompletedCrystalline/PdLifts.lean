module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.Crystalline
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.LiftCech
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.MixedEdge
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PdLifts_Imports

/-! # Computing crystalline cochains using lifts of smooth algebras

Smoothness supplies lifts over arbitrary bounded PD thickenings. On a trivial
thickening the lift is unique, which determines the map back to functions.
This reduces the normalized comparison and its compatibility with forms to
a computation on the individual columns for tuples of lifts.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.PdLifts

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open scoped Pointwise

private theorem smooth_lift {A : DividedPowerRing.{0}} {S : CrisBase A}
    (X : Cris S) {P : Type} [CommRing P] [Algebra A P] [Algebra.Smooth A P]
    (a : P →ₐ[A] S.R) : ∃ f : P →ₐ[A] X.B, X.augmentation.comp f = a := by
  let e := Ideal.quotientKerAlgEquivOfSurjective X.surjective
  have hnil : Ideal.IsLocallyNilpotent (RingHom.ker X.augmentation.toRingHom) := by
    rw [X.ker_eq]
    obtain ⟨m, n, hb⟩ := X.bounded
    exact fun x hx ↦ ⟨_, pow_max_eq_zero_of_smul_pdFiltration_eq_bot
      X.B.dividedPowers m.pos n.pos hb x hx⟩
  obtain ⟨f, hf⟩ := main_theorem07K4 A P X.B _ hnil (e.symm.toAlgHom.comp a)
  exact ⟨f, AlgHom.ext fun x ↦ (Ideal.quotientKerAlgEquivOfSurjective_mk X.surjective
    (f x)).symm.trans ((congrArg e (AlgHom.congr_fun hf x)).trans (e.apply_symm_apply _))⟩

private theorem pd_of_bot {B C : DividedPowerRing.{0}} (f : B →+* C) (h : B.ideal = ⊥) :
    B.dividedPowers.IsDPMorphism C.dividedPowers f :=
  DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm)
    (fun x hx => (Set.notMem_empty x hx).elim) (fun x hx => (Set.notMem_empty x hx).elim)

private theorem trivial_lifts (A : smoothRings.FullSubcategory) (T : Thickening)
    (a : A.obj ⟶ T.R) : ∃ g : trivialThickening.obj A ⟶ T, g.base = a := by
  let : Algebra (Crystalline.botDPRing ℤ) A.obj := inferInstanceAs (Algebra ℤ A.obj)
  let : Algebra.Smooth (Crystalline.botDPRing ℤ) A.obj := A.property
  let b : A.obj →ₐ[Crystalline.botDPRing ℤ] (integralCrisBase T.R).R := a.hom.toIntAlgHom
  obtain ⟨f, hf⟩ := smooth_lift T.D b
  have pd : DividedPowers.IsDPMorphism
      (trivialThickening.obj A).D.B.dividedPowers T.D.B.dividedPowers f.toRingHom := by
    exact pd_of_bot (B := (trivialThickening.obj A).D.B) f.toRingHom rfl
  exact ⟨⟨a, f, pd, AlgHom.congr_fun hf⟩, rfl⟩

/-- The closed point underlying one lift. -/
@[expose] public def liftPointMap (A : smoothRings.FullSubcategory) :
    coyoneda.obj (op (trivialThickening.obj A)) ⟶ crystallinePoints.obj (smoothSpec.obj (op A)) where
  app T := ↾fun g => Spec.map (Thickening.Hom.base g)
  naturality T T' u := by
    apply ConcreteCategory.hom_ext
    intro g
    exact Spec.map_comp (Thickening.Hom.base g) (Thickening.Hom.base u)

/-- Forget the lift, naturally in the smooth algebra. -/
@[expose] public def liftPoints : trivialThickening.op ⋙ coyoneda ⟶ smoothSpec ⋙ crystallinePoints where
  app A := liftPointMap A.unop
  naturality A B f := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro g
    exact Spec.map_comp f.unop.hom (Thickening.Hom.base g)

private theorem liftPointMap_surjective (A : smoothRings.FullSubcategory) (T : Thickening) :
    Function.Surjective ((liftPointMap A).app T) := by
  intro x
  let a : A.obj ⟶ T.R := Spec.preimage x
  obtain ⟨g, hg⟩ := trivial_lifts A T a
  refine ⟨g, ?_⟩
  exact (congrArg Spec.map hg).trans (Spec.map_preimage x)

/-- There is a unique lift to a trivial thickening. -/
public theorem trivialPoint_bijective (A B : smoothRings.FullSubcategory) :
    Function.Bijective ((liftPointMap A).app (trivialThickening.obj B)) := by
  refine ⟨?_, liftPointMap_surjective A (trivialThickening.obj B)⟩
  intro f g h
  have hb : Thickening.Hom.base f = Thickening.Hom.base g := Spec.map_injective h
  refine Thickening.Hom.ext hb (AlgHom.ext fun x => ?_)
  exact (f.aug x).trans ((congrArg (fun t : A.obj ⟶ B.obj => t.hom x) hb).trans (g.aug x).symm)

open Masullo.ADII.Descent HomologicalComplex₂ ClassicalCech ToricPresentation Limits
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
local notation "Sm" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.up ℕ
local notation "SMod" => (ModuleCat ℤ : Type 1)
local notation "BMod" => (ModuleCat ℤ : Type 2)
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "ints" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars (algebraMap ℤ Sh)) upN
local notation "modules" => (forget₂ (CommAlgCat Sh : Type 1) (AlgCat Sh : Type 1) ⋙
  forget₂ (AlgCat Sh : Type 1) (ModuleCat Sh : Type 1))
local notation "tot" => HomologicalComplex₂.totalFunctor BMod upN upN upN
local notation "liftC" => Functor.mapHomologicalComplex liftModules upN
local notation "row" => Functor.mapHomologicalComplex (CochainComplex.single₀ BMod) upN
local notation "Sp" => smoothSpec.rightOp
local notation "FC" => (functions ⋙ CochainComplex.single₀ SMod)
local notation "CC" => (Thickening.structureModules ⋙ CochainComplex.single₀ SMod)
local notation "lifted" => LiftCech.bicomplex liftPoints Thickening.structureModules
local notation "CRB" => (Sp ⋙ crystallinePoints.op ⋙ pointBicomplex CC)
local notation "FB" => (Sp ⋙ smoothPoints.op ⋙ pointBicomplex FC)

/-- Full alternating PD cochains before imposing the codegeneracy kernels. -/
@[expose] public def full : Sm ⥤ CochainComplex SMod ℕ :=
  diagram ⋙ (Functor.whiskeringRight _ _ _).obj (modules) ⋙
    alternatingCofaceMapComplex (ModuleCat.{0} Sh) ⋙ ints

private def inclusion : integral ⟶ full :=
  Functor.whiskerRight (Functor.whiskerLeft diagram normalizationInclusion) (ints)

private theorem quasiIso_inclusion (A : Sm) : QuasiIso (inclusion.app A) := by
  have := quasiIso_normalizationInclusion (nerve A)
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    (normalizationInclusion.app (nerve A)) (ModuleCat.restrictScalars (algebraMap ℤ Sh))

/-- Resolve the crystalline point bar by taking tuples of lifts. -/
public def resolve : CRB ⟶ lifted :=
  LiftCech.augmentation liftPoints Thickening.structureModules

/-- Smoothness makes the Čech augmentation a quasi-isomorphism. -/
public theorem quasiIso_resolve (A : Sm) : QuasiIso ((tot).map (resolve.app A)) :=
  LiftCech.quasiIso_augmentation liftPoints Thickening.structureModules A
    (liftPointMap_surjective A)

local notation "tp" => Functor.whiskerLeft smoothSpec trivialPoints

/-- Evaluate on the unique lift over a trivial thickening. -/
public def evaluate : lifted ⟶ FB :=
  LiftCech.restrict liftPoints Thickening.structureModules trivialThickening tp trivialPoint_bijective

/-- This evaluation composed with the resolution is ordinary restriction. -/
public theorem resolve_evaluate (A : Sm) :
    resolve.app A ≫ evaluate.app A =
      (pointBicomplexRestrict trivialThickening CC).app
        (op (crystallinePoints.obj (smoothSpec.obj (op A)))) ≫
      (pointBicomplex FC).map (trivialPoints.app (smoothSpec.obj (op A))).op :=
  LiftCech.augmentation_restrict liftPoints Thickening.structureModules trivialThickening tp
    trivialPoint_bijective A

local notation "pd" => fromRow (flatSlotConnections.oldInclude slotConnection_oldSlot)
local notation "coeff" => HomologicalComplex.X (termDiagrams CC) 0

/-- The only normalization needed on a column comparison is the value at
a vertex. The lift itself acts on scalars. -/
@[expose] public def OnVertices (t : (full ⋙ liftC) ⋙ row ⟶ lifted) : Prop :=
  ∀ (A : Sm) (a : A.obj) (σ : ComposableArrows Thickening 0)
    (y : LiftCech.Tuple liftPoints A 0 (σ.obj 0)),
    (show PointCochain (LiftCech.points liftPoints A 0) (coeff) ⦋0⦌ from
      (((t.app A).f 0).f 0) (ULift.up (star A 0 a))) σ y =
        (Thickening.Hom.ring (y.lift 0)) a

section Edge

variable {J : Type 1} [Category.{0} J]
  {L R : J ⥤ CochainComplex BMod ℕ} {D E : J ⥤ HomologicalComplex₂ BMod upN upN}

private theorem fromRow_pre (i : L ⟶ R) (t : R ⋙ row ⟶ D) :
    fromRow (Functor.whiskerRight i (row) ≫ t) = i ≫ fromRow t := by
  refine NatTrans.ext (funext fun j => HomologicalComplex.Hom.ext (funext fun p => ?_))
  erw [NatTrans.comp_app, HomologicalComplex.comp_f, fromRow_app_f, fromRow_app_f,
    ιTotal_map, ιTotal_map, NatTrans.comp_app, HomologicalComplex.comp_f,
    Category.assoc]

private theorem fromRow_post (t : L ⋙ row ⟶ D) (e : D ⟶ E) :
    fromRow (t ≫ e) = fromRow t ≫ Functor.whiskerRight e (tot) := by
  refine NatTrans.ext (funext fun j => HomologicalComplex.Hom.ext (funext fun p => ?_))
  erw [NatTrans.comp_app, HomologicalComplex.comp_f, fromRow_app_f, fromRow_app_f,
    ιTotal_map, ιTotal_map, NatTrans.comp_app, HomologicalComplex.comp_f,
    Category.assoc, Category.assoc, ιTotal_map]
  rfl

end Edge

private def normalized (t : (full ⋙ liftC) ⋙ row ⟶ lifted) :
    (integral ⋙ liftC) ⋙ row ⟶ lifted :=
  Functor.whiskerRight (Functor.whiskerRight inclusion (liftC)) (row) ≫ t

private theorem normalized_quasiIso (t : (full ⋙ liftC) ⋙ row ⟶ lifted)
    (ht : ∀ A p, QuasiIso ((t.app A).f p)) (A : Sm) :
    QuasiIso ((fromRow (normalized t)).app A) := by
  rw [normalized, fromRow_pre, NatTrans.comp_app]
  have := quasiIso_inclusion A
  have : QuasiIso ((Functor.whiskerRight inclusion (liftC)).app A) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology (inclusion.app A) liftModules
  have := fromRow_quasiIso t ht A
  exact quasiIso_comp _ _

local notation "smP" A:max => smoothPoints.obj (smoothSpec.obj (op A))
local notation "smCoef" => HomologicalComplex.X (termDiagrams FC) 0

private theorem evaluation_zero (t : (full ⋙ liftC) ⋙ row ⟶ lifted) (ht : OnVertices t)
    (A : Sm) (a : A.obj) (σ : ComposableArrows Sm 0) (x : (smP A).obj (σ.obj 0)) :
    (show PointCochain (smP A) (smCoef) ⦋0⦌ from
      (((evaluate.app A).f 0).f 0) ((((t.app A).f 0).f 0) (ULift.up (star A 0 a)))) σ x =
        (pointRing (A := A) (B := σ.obj 0) x).hom.hom a := by
  let f := pointRing (A := A) (B := σ.obj 0) x
  let z : LiftCech.Tuple liftPoints A 0 (trivialThickening.obj (σ.obj 0)) :=
    ⟨x.hom, fun _ => trivialThickening.map f, fun _ => Spec.map_preimage x.hom⟩
  exact (LiftCech.restrict_apply liftPoints Thickening.structureModules trivialThickening tp trivialPoint_bijective A
    0 ((((t.app A).f 0).f 0) (ULift.up (star A 0 a))) σ x z rfl).trans
    (ht A a (σ ⋙ trivialThickening) z)

private theorem family_zero (A : Sm) (a : A.obj)
    (σ : ComposableArrows Sm 0) (x : (smP A).obj (σ.obj 0)) :
    (show PointCochain (smP A) (smCoef) ⦋0⦌ from
      (MixedEdge.family.cochain A 0) (ULift.up a)) σ x =
        (pointRing (A := A) (B := σ.obj 0) x).hom.hom a :=
  ConcreteCategory.congr_hom (CochainComplex.single₀_map_f_zero (functions.map
    (pointRing (A := A) (B := σ.obj 0) x))) a

private theorem inclusion_zero (A : Sm) (x : normalizedTerm (nerve A) 0) :
    ((inclusion.app A).f 0) x = x.val := normalizationInclusion_apply (nerve A) 0 x

local notation "proj" => (pd ≫ MixedEdge.projection)

private theorem edge_zero (t : (full ⋙ liftC) ⋙ row ⟶ lifted) (ht : OnVertices t)
    (A : Sm) :
    liftModules.map ((inclusion.app A).f 0) ≫
      (((t.app A).f 0).f 0) ≫ (((evaluate.app A).f 0).f 0) =
      liftModules.map (((proj).app A).f 0) ≫ MixedEdge.family.cochain A 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => funext fun y => ?_)
  obtain ⟨a, ha⟩ := (star_zero_bijective A).surjective x.down.val
  have hf := (inclusion_zero A x.down).trans ha.symm
  have hg := MixedEdge.pd_projection A x.down a ha
  change (show PointCochain (smP A) (smCoef) ⦋0⦌ from
    (((evaluate.app A).f 0).f 0) ((((t.app A).f 0).f 0)
      (ULift.up (((inclusion.app A).f 0) x.down)))) σ y =
    (show PointCochain (smP A) (smCoef) ⦋0⦌ from
      (MixedEdge.family.cochain A 0) (ULift.up ((((proj).app A).f 0) x.down))) σ y
  rw [hf, hg, evaluation_zero _ ht, family_zero]

private theorem columns_square (t : (full ⋙ liftC) ⋙ row ⟶ lifted) (ht : OnVertices t) :
    normalized t ≫ evaluate =
      Functor.whiskerRight (Functor.whiskerRight (proj) (liftC)) (row) ≫ MixedEdge.family.rows := by
  refine NatTrans.ext (funext fun A => HomologicalComplex.Hom.ext (funext fun p => ?_))
  cases p with
  | succ n => exact (LiftCech.vanishing functions (smP A) n).eq_of_tgt _ _
  | zero =>
    apply HomologicalComplex.from_single_hom_ext
    change ((((CochainComplex.single₀ BMod).map (liftModules.map ((inclusion.app A).f 0))) ≫
      (t.app A).f 0) ≫ (evaluate.app A).f 0).f 0 =
      (((CochainComplex.single₀ BMod).map (liftModules.map (((proj).app A).f 0))) ≫
        MixedEdge.family.edge A 0).f 0
    simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
      PointFamily.edge_f, Category.assoc]
    exact edge_zero t ht A

/-- The columnwise computation for full PD cochains suffices. Normalization
and totalization preserve the comparison and its augmentation to functions. -/
public theorem comparison (t : (full ⋙ liftC) ⋙ row ⟶ lifted) (hv : OnVertices t)
    (ht : ∀ A p, QuasiIso ((t.app A).f p)) :
    ∃ d : integral ⋙ liftC ⟶ lifted ⋙ tot, (∀ A, QuasiIso (d.app A)) ∧
      d ≫ Functor.whiskerRight evaluate (tot) =
        Functor.whiskerRight (proj) (liftC) ≫ fromRow MixedEdge.family.rows := by
  refine ⟨fromRow (normalized t), normalized_quasiIso t ht, ?_⟩
  rw [← fromRow_post, columns_square t hv, fromRow_pre]

end Masullo.Complete.UncompletedCrystalline.PdLifts
