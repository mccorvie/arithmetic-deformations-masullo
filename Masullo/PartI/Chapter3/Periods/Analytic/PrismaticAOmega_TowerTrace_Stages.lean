module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry

/-!
# Traces on pro-objects via affinoid stages

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemmas 4.5 and 4.10.
The input here only concerns ordinary transitions between charts.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity TowerGeometry

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {A : Set C}

local notation "R" Z:max => Γ.obj (op Z)
local notation "L" => integralPresheaf S Γ

/-- Ordinary integral transfers on finite étale surjections with affinoid target. -/
structure Transfers (S : Data C) (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (A : Set C) where
  tr {X Y : C} (f : X ⟶ Y) : S.transition f → Y ∈ A → Γ.obj (op X) →+ Γ.obj (op Y)
  proj {X Y : C} (f : X ⟶ Y) (h : S.transition f) (k : Y ∈ A) (z : Γ.obj (op X))
    (y : Γ.obj (op Y)) : tr f h k (z * Γ.map f.op y) = tr f h k z * y
  change {W Z X Y : C} {l : W ⟶ X} {q : W ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    (s : IsPullback l q f g) (h : S.transition f) (k : Y ∈ A) (m : S.transition q)
    (n : Z ∈ A) (z : Γ.obj (op X)) : tr q m n (Γ.map l.op z) = Γ.map g.op (tr f h k z)

variable {X Y : C} {d : X ⟶ Y} {U V : (objects S).FullSubcategory} {a : V ⟶ (ν S).obj X} {q : V ⟶ U}
  {b : U ⟶ (ν S).obj Y}

/-- A fixed ordinary map and its base change. The ambient square remembers the
first coordinate as well as the projection whose trace we take. -/
structure Square (S : Data C) (A : Set C) {X Y : C} (d : X ⟶ Y)
    {U V : (objects S).FullSubcategory} (a : V ⟶ (ν S).obj X) (q : V ⟶ U)
    (b : U ⟶ (ν S).obj Y) : Prop where
  trans : S.transition d
  chart : U ∈ charts S A
  pb : IsPullback a.hom q.hom ((constPro C).map d) b.hom

section Presentation

private def constStages (X : C) (I : Type) [SmallCategory I] [IsCofiltered I] :
    Stages ((constPro C).obj X) I where
  F := (Functor.const I).obj X
  π := (Functor.constComp I X (constPro C)).inv
  lim := by
    have : CategoryTheory.IsConnected I := IsCofiltered.isConnected _
    exact IsLimit.ofIsoLimit
      ((IsLimit.postcomposeHomEquiv (Functor.constComp I X (constPro C)).symm
        (constCone I ((constPro C).obj X))).symm (isLimitConstCone I _))
      (Cone.ext (Iso.refl _) (fun _ => rfl))

private structure TraceStages {C : Type 1} [Category.{0} C] [HasFiniteLimits C]
    {S : Data C} {X Y : C} {U V : (objects S).FullSubcategory}
    (A₀ : Set C) (d₀ : X ⟶ Y) (a₀ : V ⟶ (ν S).obj X) (q₀ : V ⟶ U)
    (b₀ : U ⟶ (ν S).obj Y) (I : Type) [SmallCategory I] : Type 1 where
  stepD : S.transition d₀
  B : Stages U.obj I
  T : Stages V.obj I
  mem (i : I) : B.F.obj i ∈ A₀
  g : B.F ⟶ (Functor.const I).obj Y
  l : T.F ⟶ (Functor.const I).obj X
  f : T.F ⟶ B.F
  base (i : I) : leg S (U := U) B i ≫ (ν S).map (g.app i) = b₀
  top (i : I) : leg S (U := V) T i ≫ (ν S).map (l.app i) = a₀
  side (i : I) : leg S (U := V) T i ≫ (ν S).map (f.app i) = q₀ ≫ leg S (U := U) B i
  pb (i : I) : IsPullback (l.app i) (f.app i) d₀ (g.app i)

private theorem model (s : Square S A d a q b) :
    ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I), Nonempty (TraceStages (S := S) A d a q b I) := by
  obtain ⟨I, _, _, B, _, hb⟩ := s.chart
  obtain ⟨i, e, he⟩ := factor S B b
  let D := B.reindex (Over.forget i)
  let g : D.F ⟶ (Functor.const (Over i)).obj Y := {
    app j := B.F.map j.hom ≫ e
    naturality j k f := by
      change B.F.map f.left ≫ B.F.map k.hom ≫ e = (B.F.map j.hom ≫ e) ≫ 𝟙 _
      rw [← Category.assoc, ← Functor.map_comp, Over.w, Category.comp_id] }
  have hg (j : Over i) : leg S (U := U) D j ≫ (ν S).map (g.app j) = b := by
    change leg S (U := U) B j.left ≫ (ν S).map (B.F.map j.hom ≫ e) = b
    rw [Functor.map_comp, ← Category.assoc, leg_comp, he]
  have hd : (constStages X (Over i)).Represents (constStages Y (Over i))
      ((constPro C).map d) ((Functor.const (Over i)).map d) :=
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
  have hr : D.Represents (constStages Y (Over i)) b.hom g :=
    fun j => (Category.comp_id _).trans (congrArg (fun t => (objects S).ι.map t) (hg j).symm)
  obtain ⟨T, l, f, hl, hf, hs⟩ := Stages.fibreStages hd hr
  let u : V.obj ≅ pullback ((constPro C).map d) b.hom := s.pb.isoPullback
  let E : Stages V.obj (Over i) :=
    ⟨T.F, ((Cone.mk _ T.π).extend u.hom).π, IsLimit.extendIso (s := Cone.mk _ T.π) u.hom T.lim⟩
  refine ⟨Over i, inferInstance, inferInstance, ⟨⟨s.trans, D, E, fun j => hb j.left, g, l, f,
    hg, ?_, ?_, hs⟩⟩⟩
  · intro j
    apply (objects S).hom_ext
    change (u.hom ≫ T.π.app j) ≫ (constPro C).map (l.app j) = a.hom
    erw [Category.assoc, ← hl j, ← Category.assoc]
    erw [IsPullback.isoPullback_hom_fst, Category.comp_id]
  · intro j
    apply (objects S).hom_ext
    change (u.hom ≫ T.π.app j) ≫ (constPro C).map (f.app j) = q.hom ≫ D.π.app j
    erw [Category.assoc, ← hf j, ← Category.assoc]
    erw [IsPullback.isoPullback_hom_snd]

variable {I : Type} [SmallCategory I] [IsCofiltered I]

private theorem TraceStages.step (m : TraceStages (S := S) A d a q b I) (G : Geometry S) (i : I) :
    S.transition (m.f.app i) := by
  have := G.products.closure.base
  exact MorphismProperty.of_isPullback (m.pb i) m.stepD

private theorem restrictLeg {Z : (objects S).FullSubcategory} (B : Stages Z.obj I) {i j : I} (r : j ⟶ i)
    (z : R (B.F.obj i)) :
    stageMap S Γ (leg S (U := Z) B j) (Γ.map (B.F.map r).op z) = stageMap S Γ (leg S (U := Z) B i) z := by
  rw [← ConcreteCategory.comp_apply, stageMap_target, leg_comp]

private def imageAt (m : TraceStages (S := S) A d a q b I)
    (G : Geometry S) (t : Transfers S Γ A) (i : I) : R (m.T.F.obj i) →+ (L).obj (op U) :=
  (stageMap S Γ (leg S (U := U) m.B i)).hom.toAddMonoidHom.comp
    (t.tr (m.f.app i) (m.step G i) (m.mem i))

private theorem image_res (m : TraceStages (S := S) A d a q b I)
    (G : Geometry S) (t : Transfers S Γ A) {i j : I} (r : j ⟶ i) (z : R (m.T.F.obj i)) :
    imageAt m G t j (Γ.map (m.T.F.map r).op z) = imageAt m G t i z := by
  have sq : IsPullback (m.T.F.map r ≫ m.l.app i) (m.f.app j) d
      (m.B.F.map r ≫ m.g.app i) := by
    erw [m.l.naturality, m.g.naturality, Functor.const_obj_map, Functor.const_obj_map,
      Category.comp_id, Category.comp_id]
    exact m.pb j
  have h := sq.of_right (m.f.naturality r) (m.pb i)
  exact (congrArg (stageMap S Γ (leg S (U := U) m.B j))
    (t.change h (m.step G i) (m.mem i) (m.step G j) (m.mem j) z)).trans
    (restrictLeg m.B r _)

private def onLimit (m : TraceStages (S := S) A d a q b I)
    (G : Geometry S) (t : Transfers S Γ A) (z : (L).obj (op V)) : (L).obj (op U) :=
  let e := stage_exists S Γ m.T z
  imageAt m G t e.choose e.choose_spec.choose

private theorem onLeg (m : TraceStages (S := S) A d a q b I)
    (G : Geometry S) (t : Transfers S Γ A) (i : I) (z : R (m.T.F.obj i)) :
    onLimit m G t (stageMap S Γ (leg S (U := V) m.T i) z) = imageAt m G t i z := by
  let e := stage_exists S Γ m.T (stageMap S Γ (leg S (U := V) m.T i) z)
  let j := e.choose
  let w := e.choose_spec.choose
  let r := IsCofiltered.minToLeft j i
  let u := IsCofiltered.minToRight j i
  have he : stageMap S Γ (leg S (U := V) m.T (IsCofiltered.min j i)) (Γ.map (m.T.F.map r).op w) =
      stageMap S Γ (leg S (U := V) m.T _) (Γ.map (m.T.F.map u).op z) := by
    rw [restrictLeg, restrictLeg]
    exact e.choose_spec.choose_spec
  obtain ⟨k, v, hv⟩ := stage_eventually S Γ m.T _ _ he
  have h := congrArg (imageAt m G t k) hv
  rw [image_res, image_res, image_res, image_res] at h
  exact h

private theorem pairStage {W Z : (objects S).FullSubcategory} (B : Stages W.obj I) (D : Stages Z.obj I)
    (x : (L).obj (op W)) (y : (L).obj (op Z)) :
    ∃ (i : I) (v : R (B.F.obj i)) (w : R (D.F.obj i)),
      stageMap S Γ (leg S (U := W) B i) v = x ∧ stageMap S Γ (leg S (U := Z) D i) w = y := by
  obtain ⟨i, v, rfl⟩ := stage_exists S Γ B x
  obtain ⟨j, w, rfl⟩ := stage_exists S Γ D y
  exact ⟨_, _, _, restrictLeg B (IsCofiltered.minToLeft i j) v,
    restrictLeg D (IsCofiltered.minToRight i j) w⟩

private def transfer (m : TraceStages (S := S) A d a q b I)
    (G : Geometry S) (t : Transfers S Γ A) : (L).obj (op V) →+ (L).obj (op U) :=
  AddMonoidHom.mk' (onLimit m G t) (by
    intro x y
    obtain ⟨i, v, w, rfl, rfl⟩ := pairStage m.T m.T x y
    rw [← map_add, onLeg, onLeg, onLeg, map_add])

private theorem transfer_proj (m : TraceStages (S := S) A d a q b I)
    (G : Geometry S) (t : Transfers S Γ A) (x : (L).obj (op V)) (y : (L).obj (op U)) :
    transfer m G t (x * (L).map q.op y) = transfer m G t x * y := by
  obtain ⟨i, v, w, rfl, rfl⟩ := pairStage m.T m.B x y
  change onLimit m G t _ = onLimit m G t _ * _
  rw [← ConcreteCategory.comp_apply, stageMap_source, ← m.side, ← stageMap_target,
    ConcreteCategory.comp_apply, ← map_mul, onLeg, onLeg]
  exact (congrArg (stageMap S Γ (leg S (U := U) m.B i)) (t.proj _ (m.step G i) (m.mem i) v w)).trans
    (map_mul _ _ _)

private theorem refineBase (m : TraceStages (S := S) A d a q b I)
    {Z : C} (e : Z ⟶ Y) (r : U ⟶ (ν S).obj Z)
    (hr : r ≫ (ν S).map e = b) :
    ∃ (i : I) (v : m.B.F.obj i ⟶ Z), leg S (U := U) m.B i ≫ (ν S).map v = r ∧ v ≫ e = m.g.app i := by
  obtain ⟨j, w, rfl⟩ := factor S m.B r
  rw [Category.assoc, ← Functor.map_comp] at hr
  let c : Cocone (m.B.F.op ⋙ Ind.yoneda) := coconeLeftOpOfCone (Cone.mk U.obj m.B.π)
  have hc : IsColimit c := isColimitCoconeLeftOpOfCone _ m.B.lim
  obtain ⟨i, u, v, hv⟩ := Rooted.eventually hc (i := op j) (j := op j)
    (Ind.yoneda.map (w ≫ e).op) (Ind.yoneda.map (m.g.app j).op)
    (congrArg (fun l => l.hom.unop) (hr.trans (m.base j).symm))
  refine ⟨i.unop, m.B.F.map u.unop ≫ w, ?_, ?_⟩
  · rw [Functor.map_comp, ← Category.assoc, leg_comp]
  · change _ ≫ Ind.yoneda.map (m.B.F.map u.unop).op =
      _ ≫ Ind.yoneda.map (m.B.F.map v.unop).op at hv
    rw [← Ind.yoneda.map_comp, ← Ind.yoneda.map_comp] at hv
    have he := congrArg Quiver.Hom.unop (Ind.yoneda.map_injective hv)
    erw [Category.assoc, show m.B.F.map u.unop ≫ w ≫ e = m.B.F.map v.unop ≫ m.g.app j from he,
      m.g.naturality, Functor.const_obj_map, Category.comp_id]

private theorem transfer_stage (m : TraceStages (S := S) A d a q b I)
    (G : Geometry S) (t : Transfers S Γ A) {W Z : C} {l : W ⟶ X} {f : W ⟶ Z} {e : Z ⟶ Y}
    (sq : IsPullback l f d e) (hf : S.transition f) (hz : Z ∈ A)
    (p : V ⟶ (ν S).obj W) (r : U ⟶ (ν S).obj Z) (hr : r ≫ (ν S).map e = b)
    (hp : p ≫ (ν S).map l = a) (hw : p ≫ (ν S).map f = q ≫ r) (z : R W) :
    transfer m G t (stageMap S Γ p z) = stageMap S Γ r (t.tr f hf hz z) := by
  obtain ⟨i, v, hv, he⟩ := refineBase m e r hr
  have h : IsPullback (m.l.app i) (m.f.app i) d (v ≫ e) := he.symm ▸ m.pb i
  let u := sq.lift (m.l.app i) (m.f.app i ≫ v) (by rw [Category.assoc, h.w])
  have ul : u ≫ l = m.l.app i := sq.lift_fst ..
  have uf : u ≫ f = m.f.app i ≫ v := sq.lift_snd ..
  have hu : leg S (U := V) m.T i ≫ (ν S).map u = p := by
    apply (sq.map (ν S)).hom_ext
    · rw [Category.assoc, ← Functor.map_comp, ul, hp, m.top]
    · rw [Category.assoc, ← Functor.map_comp, uf, hw, Functor.map_comp, ← Category.assoc,
        m.side, Category.assoc, hv]
  rw [← hu, ← stageMap_target, ConcreteCategory.comp_apply, ← hv, ← stageMap_target,
    ConcreteCategory.comp_apply]
  change onLimit m G t _ = _
  rw [onLeg]
  rw [← ul] at h
  exact congrArg (stageMap S Γ (leg S (U := U) m.B i))
    (t.change (h.of_right uf sq) hf hz (m.step G i) (m.mem i) z)

private theorem existsTransfer (G : Geometry S) (t : Transfers S Γ A)
    (s : Square S A d a q b) :
    ∃ F : (L).obj (op V) →+ (L).obj (op U),
      (∀ (x : (L).obj (op V)) (y : (L).obj (op U)), F (x * (L).map q.op y) = F x * y) ∧
      ∀ {W Z : C} {l : W ⟶ X} {f : W ⟶ Z} {e : Z ⟶ Y},
        IsPullback l f d e → ∀ (hf : S.transition f) (hz : Z ∈ A)
        (p : V ⟶ (ν S).obj W) (r : U ⟶ (ν S).obj Z), r ≫ (ν S).map e = b →
        p ≫ (ν S).map l = a → p ≫ (ν S).map f = q ≫ r → ∀ z : R W,
        F (stageMap S Γ p z) = stageMap S Γ r (t.tr f hf hz z) := by
  obtain ⟨I, _, _, ⟨m⟩⟩ := model s
  exact ⟨transfer m G t, transfer_proj m G t, fun sq => transfer_stage m G t sq⟩

/-- Integral trace on the uncompleted colimit. -/
def trace (G : Geometry S) (t : Transfers S Γ A) (s : Square S A d a q b) :
    (L).obj (op V) →+ (L).obj (op U) := (existsTransfer G t s).choose

theorem projection (G : Geometry S) (t : Transfers S Γ A) (s : Square S A d a q b)
    (x : (L).obj (op V)) (y : (L).obj (op U)) :
    trace G t s (x * (L).map q.op y) = trace G t s x * y :=
  (existsTransfer G t s).choose_spec.1 x y

theorem atStage (G : Geometry S) (t : Transfers S Γ A) (s : Square S A d a q b)
    {W Z : C} {l : W ⟶ X} {f : W ⟶ Z} {e : Z ⟶ Y}
    (sq : IsPullback l f d e) (hf : S.transition f) (hz : Z ∈ A)
    (p : V ⟶ (ν S).obj W) (r : U ⟶ (ν S).obj Z) (hr : r ≫ (ν S).map e = b)
    (hp : p ≫ (ν S).map l = a) (hw : p ≫ (ν S).map f = q ≫ r) (z : R W) :
    trace G t s (stageMap S Γ p z) = stageMap S Γ r (t.tr f hf hz z) :=
  (existsTransfer G t s).choose_spec.2 sq hf hz p r hr hp hw z

/-- Base change between pro-objects, including all the noninitial faces. -/
theorem baseChange (G : Geometry S) (t : Transfers S Γ A) (s : Square S A d a q b)
    {U₁ V₁ : (objects S).FullSubcategory} {a₁ : V₁ ⟶ (ν S).obj X} {q₁ : V₁ ⟶ U₁} {b₁ : U₁ ⟶ (ν S).obj Y}
    (s₁ : Square S A d a₁ q₁ b₁) (v : V₁ ⟶ V) (u : U₁ ⟶ U)
    (ha : v ≫ a = a₁) (hb : u ≫ b = b₁) (hq : v ≫ q = q₁ ≫ u) (x : (L).obj (op V)) :
    trace G t s₁ ((L).map v.op x) = (L).map u.op (trace G t s x) := by
  obtain ⟨I, _, _, ⟨m⟩⟩ := model s
  obtain ⟨i, z, rfl⟩ := stage_exists S Γ m.T x
  rw [atStage G t s (m.pb i) (m.step G i) (m.mem i) _ _ (m.base i) (m.top i) (m.side i),
    ← ConcreteCategory.comp_apply, stageMap_source, ← ConcreteCategory.comp_apply, stageMap_source]
  apply atStage G t s₁ (m.pb i)
  · rw [Category.assoc, m.base, hb]
  · rw [Category.assoc, m.top, ha]
  · rw [Category.assoc, m.side, ← Category.assoc, hq, Category.assoc]

/-- A trace value attained over an ordinary chart through which the base factors.
The chart may be later than the one where the arrow was first defined. -/
@[expose] def StageValue (t : Transfers S Γ A) (d : X ⟶ Y) (b : U ⟶ (ν S).obj Y)
    (x : R (⊤_ C)) : Prop :=
  ∃ (W Z : C) (l : W ⟶ X) (f : W ⟶ Z) (e : Z ⟶ Y)
    (hf : S.transition f) (hz : Z ∈ A) (r : U ⟶ (ν S).obj Z),
    IsPullback l f d e ∧ r ≫ (ν S).map e = b ∧
    ∃ z : R W, t.tr f hf hz z = Γ.map (terminal.from Z).op x

/-- Equality of the trace with a constant in the uncompleted colimit is
equivalent to equality on an ordinary finite étale base change. -/
theorem trace_iff_stage (G : Geometry S) (t : Transfers S Γ A) (s : Square S A d a q b)
    (x : R (⊤_ C)) :
    (∃ w, trace G t s w = constantAt S Γ U x) ↔ StageValue t d b x := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨I, _, _, ⟨m⟩⟩ := model s
    obtain ⟨i, z, rfl⟩ := stage_exists S Γ m.T w
    rw [atStage G t s (m.pb i) (m.step G i) (m.mem i) _ _ (m.base i) (m.top i) (m.side i),
      ← constantAt_stage S Γ (leg S (U := U) m.B i), ConcreteCategory.comp_apply] at hw
    obtain ⟨j, v, hv⟩ := stage_eventually S Γ m.B _ _ hw
    refine ⟨_, _, _, _, _, m.step G j, m.mem j, _, m.pb j, m.base j, Γ.map (m.T.F.map v).op z, ?_⟩
    have sq : IsPullback (m.T.F.map v ≫ m.l.app i) (m.f.app j) d
        (m.B.F.map v ≫ m.g.app i) := by
      erw [m.l.naturality, m.g.naturality, Functor.const_obj_map, Functor.const_obj_map,
        Category.comp_id, Category.comp_id]
      exact m.pb j
    rw [t.change (sq.of_right (m.f.naturality v) (m.pb i)) (m.step G i) (m.mem i),
      hv, ← Γ.map_comp_apply, ← op_comp, terminal.comp_from]
  · rintro ⟨W, Z, l, f, e, hf, hz, r, sq, hr, z, h⟩
    have he : a ≫ (ν S).map d = q ≫ r ≫ (ν S).map e := by
      rw [hr]
      exact (objects S).hom_ext s.pb.w
    obtain ⟨p, hp, hw⟩ := (sq.map (ν S)).exists_lift a (q ≫ r) (by rw [he, Category.assoc])
    refine ⟨stageMap S Γ p z, ?_⟩
    rw [atStage G t s sq hf hz p r hr hp hw, h, ← ConcreteCategory.comp_apply, constantAt_stage]

end Presentation

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
