module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityAdmissible
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Descent

/-!
# Local divisibility of integral functions on the pro-étale site

Paper: Complete, Theorem I.3.5.3.1, p. 102, via BMS, Lemma 5.6. An integral
function on a pro-étale object which is divisible by a nonzero scalar on the
members of a covering is divisible by this scalar.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti ProEtaleAcyclicity AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Stage

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {U V : (objects S).FullSubcategory} {B T : C}

/-- Pull back a function on an object of the original site along a map from a pro-object. -/
@[expose] def stageMap (g : U ⟶ (ν S).obj B) : Γ.obj (op B) ⟶ (integralPresheaf S Γ).obj (op U) :=
  ((Pro.extend Γ.rightOp).map g.hom ≫ (Pro.extendConst Γ.rightOp).hom.app B).unop

private theorem slide {P : Type*} [Category* P] {E : Type*} [Category* E] {C : Type*}
    [Category* C] (R : P ⥤ E) (K : C ⥤ P) (F : C ⥤ E) (e : K ⋙ R ⟶ F) {U : P} {B T : C}
    (g : U ⟶ K.obj B) (d : B ⟶ T) :
    (R.map g ≫ e.app B) ≫ F.map d = R.map (g ≫ K.map d) ≫ e.app T := by
  rw [Category.assoc, ← e.naturality d, R.map_comp, Category.assoc]
  rfl

private theorem push {P : Type*} [Category* P] {E : Type*} [Category* E]
    (R : P ⥤ E) {V U W : P} {Z : E} (f : V ⟶ U) (g : U ⟶ W) (e : R.obj W ⟶ Z) :
    R.map f ≫ R.map g ≫ e = R.map (f ≫ g) ≫ e := by
  rw [R.map_comp, Category.assoc]

theorem stageMap_source (f : V ⟶ U) (g : U ⟶ (ν S).obj B) :
    stageMap S Γ g ≫ (integralPresheaf S Γ).map f.op = stageMap S Γ (f ≫ g) :=
  congrArg Quiver.Hom.unop (push (Pro.extend Γ.rightOp) f.hom g.hom
    ((Pro.extendConst Γ.rightOp).hom.app B))

theorem stageMap_target (g : U ⟶ (ν S).obj B) (d : B ⟶ T) :
    Γ.map d.op ≫ stageMap S Γ g = stageMap S Γ (g ≫ (ν S).map d) :=
  congrArg Quiver.Hom.unop (slide (Pro.extend Γ.rightOp) (constPro C) Γ.rightOp
    (Pro.extendConst Γ.rightOp).hom g.hom d)

variable {I : Type} [SmallCategory I] [IsCofiltered I] (A : Stages U.obj I)

private def functionCone : Cone (A.F ⋙ Γ.rightOp) :=
  (Cone.postcompose (Functor.whiskerLeft A.F (Pro.extendConst Γ.rightOp).hom)).obj
    ((Pro.extend Γ.rightOp).mapCone (Cone.mk U.obj A.π))

private def functionLimit : IsLimit (functionCone S Γ A) := by
  let c : Cone (A.F ⋙ constPro C) := Cone.mk U.obj A.π
  refine (IsLimit.postcomposeHomEquiv (Functor.isoWhiskerLeft A.F (Pro.extendConst Γ.rightOp))
    ((Pro.extend Γ.rightOp).mapCone c)).symm ?_
  let t : Cocone (A.F.op ⋙ Ind.yoneda) := coconeLeftOpOfCone c
  have ht : IsColimit t := isColimitCoconeLeftOpOfCone _ A.lim
  exact Functor.Initial.isLimitWhiskerEquiv (unopUnop I) _
    (Pro.isLimitOfPresentation Γ.rightOp ht)

/-- Every integral function on a pro-object comes from a stage. -/
theorem stage_exists (x : (integralPresheaf S Γ).obj (op U)) :
    ∃ (i : I) (y : Γ.obj (op (A.F.obj i))), stageMap S Γ (leg S A i) y = x := by
  obtain ⟨i, y, h⟩ := Concrete.isColimit_exists_rep (A.F ⋙ Γ.rightOp).leftOp
    (isColimitCoconeLeftOpOfCone _ (functionLimit S Γ A)) x
  exact ⟨i.unop, y, h⟩

/-- Functions at one stage which agree on the pro-object agree at a later stage. -/
theorem stage_eventually {i : I} (y z : Γ.obj (op (A.F.obj i)))
    (h : stageMap S Γ (leg S A i) y = stageMap S Γ (leg S A i) z) :
    ∃ (j : I) (r : j ⟶ i), Γ.map (A.F.map r).op y = Γ.map (A.F.map r).op z := by
  obtain ⟨j, r, s, e⟩ := Concrete.isColimit_exists_of_rep_eq (A.F ⋙ Γ.rightOp).leftOp
    (isColimitCoconeLeftOpOfCone _ (functionLimit S Γ A)) (i := op i) (j := op i) y z h
  let k := IsCofiltered.eq r.unop s.unop
  let q := IsCofiltered.eqHom r.unop s.unop
  refine ⟨k, q ≫ r.unop, ?_⟩
  have hq : q ≫ r.unop = q ≫ s.unop := IsCofiltered.eq_condition _ _
  have hm (t : j.unop ⟶ i) (w : Γ.obj (op (A.F.obj i))) :
      Γ.map (A.F.map (q ≫ t)).op w = Γ.map (A.F.map q).op (Γ.map (A.F.map t).op w) := by
    rw [A.F.map_comp, op_comp, Γ.map_comp]
    rfl
  rw [hm, hq, hm]
  exact congrArg (Γ.map (A.F.map q).op) e

/-- The map to the constant final object. -/
@[expose] def toTop (U : (objects S).FullSubcategory) : U ⟶ (ν S).obj (⊤_ C) :=
  (IsTerminal.isTerminalObj (ν S) _ (terminalIsTerminal (C := C))).from U

theorem toTop_eq (f : U ⟶ (ν S).obj (⊤_ C)) : f = toTop S U :=
  (IsTerminal.isTerminalObj (ν S) _ (terminalIsTerminal (C := C))).hom_ext _ _

/-- A constant function on a pro-object. -/
@[expose] def constantAt (U : (objects S).FullSubcategory) :
    Γ.obj (op (⊤_ C)) ⟶ (integralPresheaf S Γ).obj (op U) := stageMap S Γ (toTop S U)

theorem constantAt_map (f : V ⟶ U) :
    constantAt S Γ U ≫ (integralPresheaf S Γ).map f.op = constantAt S Γ V := by
  rw [constantAt, stageMap_source, toTop_eq S (f ≫ toTop S U), constantAt]

theorem constantAt_stage (g : U ⟶ (ν S).obj B) :
    Γ.map (terminal.from B).op ≫ stageMap S Γ g = constantAt S Γ U := by
  rw [stageMap_target, toTop_eq S (g ≫ (ν S).map (terminal.from B)), constantAt]

/-- If two functions at stages have proportional pullbacks to a pro-object,
the same relation holds at some stage. -/
theorem stage_divides {i : I} (y s : Γ.obj (op (A.F.obj i)))
    (h : stageMap S Γ (leg S A i) y ∣ stageMap S Γ (leg S A i) s) :
    ∃ (j : I) (r : j ⟶ i), Γ.map (A.F.map r).op y ∣ Γ.map (A.F.map r).op s := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨j, b, rfl⟩ := stage_exists S Γ A b
  let k := IsCofiltered.min i j
  let r : k ⟶ i := IsCofiltered.minToLeft i j
  let t : k ⟶ j := IsCofiltered.minToRight i j
  have he {l m : I} (r : l ⟶ m) (w : Γ.obj (op (A.F.obj m))) :
      stageMap S Γ (leg S A l) (Γ.map (A.F.map r).op w) = stageMap S Γ (leg S A m) w := by
    rw [← ConcreteCategory.comp_apply, stageMap_target, leg_comp]
  obtain ⟨l, d, hd⟩ := stage_eventually S Γ A (Γ.map (A.F.map r).op s)
    (Γ.map (A.F.map r).op y * Γ.map (A.F.map t).op b) (by
      rw [map_mul, he, he, he, hb])
  have hm (w : Γ.obj (op (A.F.obj i))) : Γ.map (A.F.map (d ≫ r)).op w =
      Γ.map (A.F.map d).op (Γ.map (A.F.map r).op w) := by
    rw [A.F.map_comp, op_comp, Γ.map_comp]
    rfl
  exact ⟨l, d ≫ r, Γ.map (A.F.map d).op (Γ.map (A.F.map t).op b), by
    rw [hm, hm, hd, map_mul]⟩

theorem stageMap_source_apply (f : V ⟶ U) (g : U ⟶ (ν S).obj B) (y : Γ.obj (op B)) :
    (integralPresheaf S Γ).map f.op (stageMap S Γ g y) = stageMap S Γ (f ≫ g) y :=
  ConcreteCategory.congr_hom (stageMap_source S Γ f g) y

theorem stageMap_target_apply (g : U ⟶ (ν S).obj B) (d : B ⟶ T) (y : Γ.obj (op T)) :
    stageMap S Γ g (Γ.map d.op y) = stageMap S Γ (g ≫ (ν S).map d) y :=
  ConcreteCategory.congr_hom (stageMap_target S Γ g d) y

theorem constantAt_stage_apply (g : U ⟶ (ν S).obj B) (a : Γ.obj (op (⊤_ C))) :
    stageMap S Γ g (Γ.map (terminal.from B).op a) = constantAt S Γ U a :=
  ConcreteCategory.congr_hom (constantAt_stage S Γ g) a

theorem constantAt_map_apply (f : V ⟶ U) (a : Γ.obj (op (⊤_ C))) :
    (integralPresheaf S Γ).map f.op (constantAt S Γ U a) = constantAt S Γ V a :=
  ConcreteCategory.congr_hom (constantAt_map S Γ f) a

/-- Divisibility by a constant after a pullback is already visible at a stage. -/
theorem stage_pull (g : U ⟶ (ν S).obj B) (y : Γ.obj (op B)) (a : Γ.obj (op (⊤_ C)))
    (h : constantAt S Γ U a ∣ stageMap S Γ g y) :
    ∃ (k : I) (d : A.F.obj k ⟶ B), leg S A k ≫ (ν S).map d = g ∧
      Γ.map (terminal.from (A.F.obj k)).op a ∣ Γ.map d.op y := by
  obtain ⟨j, d, rfl⟩ := factor S A g
  rw [← stageMap_target_apply, ← constantAt_stage_apply S Γ (leg S A j)] at h
  obtain ⟨k, r, hk⟩ := stage_divides S Γ A _ _ h
  refine ⟨k, A.F.map r ≫ d, ?_, ?_⟩
  · rw [Functor.map_comp, ← Category.assoc, leg_comp]
  · have hm {E F : C} (e : A.F.obj k ⟶ E) (f : E ⟶ F) (w : Γ.obj (op F)) :
        Γ.map e.op (Γ.map f.op w) = Γ.map (e ≫ f).op w := by
      rw [op_comp, Γ.map_comp]
      rfl
    rw [hm, hm] at hk
    rw [terminal.hom_ext (terminal.from (A.F.obj k)) (A.F.map r ≫ terminal.from _)]
    exact hk

end Stage

section Points

/-- Subunit values at a point, after pulling back a global function. -/
private theorem vle_top {Y Z : PreAdicSpace.{0}} (f : Y ⟶ Z) (y : Y)
    (s : Z.toRingPresheafedSpace.presheaf.obj (op ⊤)) :
    (Y.stalkValuation y).toValuativeRel.vle
        (Y.toRingPresheafedSpace.presheaf.germ ⊤ y trivial
          ((PreAdicSpace.toRingPresheafedSpaceHom f.toHom).c.app (op ⊤) s)) 1 ↔
      (Z.stalkValuation (f.base y)).toValuativeRel.vle
        (Z.toRingPresheafedSpace.presheaf.germ ⊤ (f.base y) trivial s) 1 := by
  rw [f.stalkValuation_eq_comap y, ValuationSpectrum.comap_vle, map_one,
      PreAdicSpace.Hom.stalkMap_def]
  convert Iff.rfl using 2
  exact AlgebraicGeometry.PresheafedSpace.stalkMap_germ_apply
    (PreAdicSpace.toRingPresheafedSpaceHom f.toHom) ⊤ y trivial s

private theorem cancel_unit {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T) {a t s : R}
    (h : s = a * t) (ha : IsUnit a) {b : T} (hb : φ s = φ a * b) : φ t = b := by
  apply (ha.map φ).mul_left_cancel
  rw [← map_mul, ← h, hb]

/-- A global integral function is divisible by an invertible integral function
if this can be tested at every point after some pullback. -/
theorem dvd_of_points {Z : AdicSpace.{0}} (s a : adicPlus.obj (op Z))
    (ha : IsUnit (show Z.obj.plusSubring ⊤ from a).val)
    (h : ∀ z : Z.obj, ∃ (Y : AdicSpace.{0}) (f : Y ⟶ Z) (y : Y.obj), f.hom.base y = z ∧
      adicPlus.map f.op a ∣ adicPlus.map f.op s) : a ∣ s := by
  obtain ⟨t, ht'⟩ := ha.dvd (a := (show Z.obj.plusSubring ⊤ from s).val)
  have ht : t ∈ Z.obj.plusSubring ⊤ := by
    rw [PreAdicSpace.mem_plusSubring_iff]
    intro z _
    obtain ⟨Y, f, y, rfl, b, hb⟩ := h z
    refine (vle_top f.hom y t).mp ?_
    let φ := ((PreAdicSpace.toRingPresheafedSpaceHom f.hom.toHom).c.app (op ⊤)).hom
    have e : φ t = (show Y.obj.plusSubring ⊤ from b).val :=
      cancel_unit φ ht' ha (congrArg Subtype.val hb)
    exact (congrArg (fun w => (Y.obj.stalkValuation y).toValuativeRel.vle
      (Y.obj.toRingPresheafedSpace.presheaf.germ ⊤ y trivial w) 1) e).mpr
        (PreAdicSpace.mem_plusSubring_iff.mp (show Y.obj.plusSubring ⊤ from b).property y trivial)
  exact ⟨⟨t, ht⟩, Subtype.ext ht'⟩

end Points

section Descent

variable {X : AdicSpace.{0}}

private theorem unit_pull {Y Z : AdicSpace.{0}} (f : Y ⟶ Z) (a : adicPlus.obj (op Z))
    (ha : IsUnit (show Z.obj.plusSubring ⊤ from a).val) :
    IsUnit (show Y.obj.plusSubring ⊤ from adicPlus.map f.op a).val :=
  ha.map ((PreAdicSpace.toRingPresheafedSpaceHom f.hom.toHom).c.app (op ⊤)).hom

/-- Paper: BMS, Lemma 5.6. Divisibility of an integral function by an
invertible constant can be tested on a pro-étale covering. -/
theorem dvd_of_cover (hX : X.IsLocallyNoetherianAnalytic) {U : AnalyticProEtale X hX} {R : Sieve U}
    (hR : R ∈ ProEtale.analyticTopology X hX U) :
    letI := AnalyticEtale.finiteLimits hX
    ∀ (a : (analyticPlus X).obj (op (⊤_ (AnalyticEtale X))))
      (_ : IsUnit (show ((AnalyticEtale.toAdic X).obj (⊤_ _)).obj.plusSubring ⊤ from a).val)
      (f : (integralPresheaf (ProEtale.analyticData X hX) (analyticPlus X)).obj (op U))
      (_ : ∀ ⦃V⦄ (g : V ⟶ U), R g → constantAt (ProEtale.analyticData X hX) (analyticPlus X) V a ∣
        (integralPresheaf (ProEtale.analyticData X hX) (analyticPlus X)).map g.op f),
      constantAt (ProEtale.analyticData X hX) (analyticPlus X) U a ∣ f := by
  let := AnalyticEtale.finiteLimits hX
  intro a ha f h
  let S := ProEtale.analyticData X hX
  let Γ := analyticPlus X
  have G := analyticGeometry X hX
  obtain ⟨I, _, _, A, hA⟩ := Stages.of_mem S U.property
  obtain ⟨i, y, rfl⟩ := stage_exists S Γ A f
  rw [← constantAt_stage_apply S Γ (leg S A i)]
  apply map_dvd
  apply dvd_of_points y (Γ.map (terminal.from (A.F.obj i)).op a)
  · exact unit_pull ((AnalyticEtale.toAdic X).map (terminal.from (A.F.obj i))) a ha
  intro z
  obtain ⟨w, hw⟩ := project_onto S G A hA i z
  obtain ⟨V, g, hg, -, v, rfl⟩ := (refinement S G.products R).mp hR w
  obtain ⟨J, _, _, T, hT⟩ := Stages.of_mem S V.property
  have hv := (h g hg).trans (dvd_of_eq (stageMap_source_apply S Γ g (leg S A i) y))
  obtain ⟨k, d, hd, hk⟩ := stage_pull S Γ T (g ≫ leg S A i) y a hv
  refine ⟨(AnalyticEtale.toAdic X).obj (T.F.obj k),
    (AnalyticEtale.toAdic X).map d, project S (leg S T k) v, ?_, ?_⟩
  · refine Eq.trans (project_map S (leg S T k) d v).symm ?_
    exact ((congrArg (fun q => project S q v) hd).trans
      (project_comp S g (leg S A i) v)).trans hw
  · have ht : Γ.map d.op (Γ.map (terminal.from (A.F.obj i)).op a) =
        Γ.map (terminal.from (T.F.obj k)).op a := by
      rw [← ConcreteCategory.comp_apply, ← Γ.map_comp, ← op_comp]
      exact congrArg (fun q => Γ.map (Quiver.Hom.op q) a) (terminal.hom_ext _ _)
    change Γ.map d.op _ ∣ Γ.map d.op y
    rw [ht]
    exact hk

end Descent

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
