module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Morphisms
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Objects_Imports

/-!
# Admissible presentations of pro-étale objects and arrows

Paper: Theorem I.3.5.3.1, p. 102 (BMS §5.2).
All stages of a covering tower are required to be objects of the site.
The transfinite calculation takes place in the ambient pro-category so
that the continuity condition uses genuine inverse limits there.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite

universe v u u' w

variable {C : Type u} [Category.{v} C] (S : Data C)

/-- BMS §5.2. An admissible object has some presentation all of whose
transition maps are finite étale surjections. -/
@[expose] def objects : ObjectProperty (Pro C) :=
  fun X => ∃ (I : Type v) (_ : SmallCategory I) (_ : IsCofiltered I) (U : I ⥤ C),
    (∀ {i j} (f : i ⟶ j), S.transition (U.map f)) ∧ Nonempty (X ≅ Pro.ofDiagram U)

/-- A system with finite étale surjective transitions as an object of the site. -/
@[expose] def ofTower {I : Type v} [SmallCategory I] [IsCofiltered I] (U : I ⥤ C)
    (h : ∀ {i j} (f : i ⟶ j), S.transition (U.map f)) : (objects S).FullSubcategory :=
  ⟨Pro.ofDiagram U, I, inferInstance, inferInstance, U, h, ⟨Iso.refl _⟩⟩

theorem constant_mem (X : C) : objects S ((constPro C).obj X) := by
  let I := Discrete PUnit.{v+1}
  let U : I ⥤ C := (Functor.const I).obj X
  refine ⟨I, inferInstance, inferInstance, U, fun _ => S.transition.id_mem X, ⟨?_⟩⟩
  exact (isLimitConstCone I ((constPro C).obj X)).conePointUniqueUpToIso
    (limit.isLimit _) ≪≫ (HasLimit.isoOfNatIso (Functor.constComp I X (constPro C))).symm ≪≫
      (Pro.ofDiagramIso U).symm

/-- One continuous tower with all stages and both endpoints in the site. -/
@[expose] def admissibleBlock : MorphismProperty (Ind Cᵒᵖ) :=
  fun X Y f => objects S (op X) ∧ objects S (op Y) ∧
    ∃ (J : Type v) (_ : LinearOrder J) (_ : SuccOrder J) (_ : OrderBot J)
      (_ : WellFoundedLT J)
      (t : (Tower.step S.transition.op).TransfiniteCompositionOfShape J f),
        ∀ j, objects S (op (t.F.obj j))

/-- BMS §5.2. An étale step followed by finite étale surjections, with
every intermediate object in the full subcategory. -/
@[expose] def arrows : MorphismProperty (objects S).FullSubcategory :=
  fun _ _ f => ∃ (U : Pro C) (t : _ ⟶ U) (e : U ⟶ _),
    objects S U ∧ (admissibleBlock S).multiplicativeClosure t.unop ∧
      Relative S.etale e ∧ t ≫ e = f.hom

/-- Every eligible covering arrow is pro-étale in the ambient category. -/
theorem arrows_isProEtale {X Y : (objects S).FullSubcategory} {f : X ⟶ Y}
    (h : arrows S f) : IsProEtale S f.hom := by
  obtain ⟨U, t, e, _, ht, he, eq⟩ := h
  have le : admissibleBlock S ≤
      MorphismProperty.transfiniteCompositions.{v} (Tower.step S.transition.op) := by
    rintro A B g ⟨_, _, J, _, _, _, _, d, _⟩
    exact (MorphismProperty.transfiniteCompositions_iff _ _).mpr
      ⟨J, inferInstance, inferInstance, inferInstance, inferInstance, ⟨d⟩⟩
  exact (isProEtale_iff S _).mpr
    ⟨U, t, e, MorphismProperty.multiplicativeClosure_monotone le _ ht, he, eq⟩

/-- An ordinary étale pullback is eligible with an empty finite tail. -/
theorem relative_arrow {X Y : (objects S).FullSubcategory} {f : X ⟶ Y}
    (h : Relative S.etale f.hom) : arrows S f :=
  ⟨_, 𝟙 _, f.hom, X.property, .id _, h, Category.id_comp _⟩

/-- Geometric closure used for the refinement criterion (Sch1 Lemma 3.10(vi)).
The limit hypothesis only concerns well-ordered systems of objects already
in the site and only the finite étale part of the tower. -/
structure Closure : Prop where
  base : S.transition.IsStableUnderBaseChange
  limit {J : Type v} [LinearOrder J] [WellFoundedLT J] [Nonempty J]
      {F : J ⥤ Ind Cᵒᵖ} {c : Cocone F} :
    IsColimit c → (∀ j, objects S (op (F.obj j))) →
    (∀ (i j : J) (h : i ≤ j), FiniteEtaleTower S (F.map (homOfLE h)).op) →
    objects S (op c.pt)

section

variable {D : Type u'} [Category.{v} D] [HasFiniteColimits D]
    {A B : D}

/-- A pushout of constants can be computed before embedding. -/
private def pushCompare (d : A ⟶ B) :
    (Under.post Ind.yoneda ⋙ Under.pushout (Ind.yoneda.map d)) ⋙ Under.forget _ ≅
      (Under.pushout d ⋙ Under.forget _) ⋙ Ind.yoneda :=
  NatIso.ofComponents (fun i => PreservesPushout.iso _ i.hom d) (by
    intro i j a
    change ((Under.pushout (Ind.yoneda.map d)).map ((Under.post Ind.yoneda).map a)).right ≫
        pushoutComparison Ind.yoneda j.hom d =
      pushoutComparison Ind.yoneda i.hom d ≫
        Ind.yoneda.map ((Under.pushout d).map a).right
    apply pushout.hom_ext
    · simp only [Under.pushout_map, Under.homMk_right]
      erw [pushout.inl_desc_assoc, inl_comp_pushoutComparison_assoc, Category.assoc,
        inl_comp_pushoutComparison, ← Ind.yoneda.map_comp, ← Ind.yoneda.map_comp, pushout.inl_desc]
      rfl
    · simp only [Under.pushout_map, Under.homMk_right]
      erw [pushout.inr_desc_assoc, inr_comp_pushoutComparison_assoc, inr_comp_pushoutComparison,
        ← Ind.yoneda.map_comp, pushout.inr_desc]
      rfl)

variable {I : Type v} [SmallCategory I] [IsFiltered I] (F : I ⥤ D)
    {Y : Ind D}

private theorem pushDiagram {c : Cocone (F ⋙ Ind.yoneda)} (hc : IsColimit c)
    {f : c.pt ⟶ Y} (i : I) {B : D} (d : F.obj i ⟶ B) {b : Ind.yoneda.obj B ⟶ Y}
    (h : IsPushout (c.ι.app i) (Ind.yoneda.map d) f b) :
    Nonempty (colimit (((Under.post F ⋙ Under.pushout d) ⋙ Under.forget _) ⋙ Ind.yoneda) ≅ Y) := by
  let e := Functor.isoWhiskerLeft (Under.post F) (pushCompare d)
  have : IsConnected (Under i) := IsFiltered.isConnected _
  have hd := isColimitOfPreserves (Under.pushout (Ind.yoneda.map d) ⋙ Under.forget _)
    (hc.underPost i)
  exact ⟨(HasColimit.isoOfNatIso e).symm ≪≫ (colimit.isColimit _).coconePointUniqueUpToIso hd ≪≫
    h.isoPushout.symm⟩

end

section

variable [HasFiniteLimits C] [S.transition.IsStableUnderBaseChange]

/-- Sch1 Lemma 3.10(vi), the single-step case. Descend the defining map to
a stage, pass to the cofinal slice above it and take fibre products there. -/
theorem relative_mem {X Y : Pro C} {P : MorphismProperty C} {e : X ⟶ Y}
    (he : Relative P e) (hy : objects S Y) : objects S X := by
  obtain ⟨I, _, _, V, hV, ⟨iY⟩⟩ := hy
  let F := V.op
  have : @IsIso (Ind Cᵒᵖ) _ (colimit (F ⋙ Ind.yoneda)) Y.unop iY.hom.unop :=
    ⟨iY.inv.unop, congrArg Quiver.Hom.unop iY.inv_hom_id,
      congrArg Quiver.Hom.unop iY.hom_inv_id⟩
  let c : Cocone (F ⋙ Ind.yoneda) := (colimit.cocone _).extend iY.hom.unop
  have hc : IsColimit c := IsColimit.extendIso _ (colimit.isColimit _)
  obtain ⟨A, B, d, a, b, _, sq⟩ := he
  obtain ⟨i, p, hp⟩ := Tower.factor hc a
  obtain ⟨p, rfl⟩ := Ind.yoneda.map_surjective p
  rw [← hp] at sq
  let t := (IsPushout.of_hasPushout p d).map Ind.yoneda
  let m := pushout.inl p d
  let W := (Under.post F ⋙ Under.pushout m) ⋙ Under.forget _
  obtain ⟨iso⟩ := pushDiagram F hc i m (sq.of_left' t)
  refine ⟨(Under i)ᵒᵖ, inferInstance, inferInstance, W.leftOp, ?_,
    ⟨iso.op ≪≫ (Functor.Final.colimitIso (unopUnop (Under i)) (W ⋙ Ind.yoneda)).op⟩⟩
  intro j k f
  let r := (Under.post F).map f.unop
  exact MorphismProperty.of_isPushout (P := S.transition.op)
    (Tower.isPushout_map m r).flip (hV f.unop.right.unop)

end

/-- The closure hypotheses supply stability of finite étale surjections under
pullback. This suffices for membership after any single relative step. -/
theorem Closure.step [HasFiniteLimits C] (G : Closure S) {X Y : Pro C} (e : X ⟶ Y)
    (he : Relative S.etale e) (hy : objects S Y) : objects S X := by
  have := G.base
  exact relative_mem S he hy

section

variable [HasFiniteLimits C] {X Y : Ind Cᵒᵖ} {f : X ⟶ Y}

private theorem block_mem (G : Closure S) (hX : objects S (op X))
    (hf : MorphismProperty.transfiniteCompositions.{v} (Tower.step S.transition.op) f) :
    objects S (op Y) ∧ admissibleBlock S f := by
  obtain ⟨J, _, _, _, _, ⟨t⟩⟩ := (MorphismProperty.transfiniteCompositions_iff _ _).mp hf
  have seg (i j : J) (h : i ≤ j) : FiniteEtaleTower S (t.F.map (homOfLE h)).op :=
    Tower.block ((t.iic j).ici ⟨i, h⟩)
  have mem (j : J) : objects S (op (t.F.obj j)) := by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
      obtain rfl := hj.eq_bot
      exact G.step S t.isoBot.inv.op (Tower.step_iso _ t.isoBot.inv) hX
    | succ j hj ih =>
      obtain ⟨A, B, d, a, b, hd, sq⟩ := t.map_mem j hj
      exact G.step S (t.F.map (homOfLE (Order.le_succ j))).op
        ⟨A, B, d, a, b, S.finite_le _ hd.1, sq⟩ ih
    | isSuccLimit j hj ih =>
      have : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
      exact G.limit (t.F.isColimitOfIsWellOrderContinuous j hj) (fun i => ih i i.property)
        (fun i k h => seg i k h)
  have hY := G.limit t.isColimit mem seg
  exact ⟨hY, hX, hY, J, inferInstance, inferInstance, inferInstance, inferInstance, t, mem⟩

private theorem blocks_mem (G : Closure S) (hX : objects S (op X))
    (hf : Tower.blocks (Tower.step S.transition.op) f) :
    objects S (op Y) ∧ (admissibleBlock S).multiplicativeClosure f := by
  change (MorphismProperty.transfiniteCompositions.{v}
    (Tower.step S.transition.op)).multiplicativeClosure f at hf
  induction hf with
  | of f hf =>
    obtain ⟨h, ht⟩ := block_mem S G hX hf
    exact ⟨h, .of _ ht⟩
  | id => exact ⟨hX, .id _⟩
  | comp_of f g _ hg ih =>
    obtain ⟨h, ht⟩ := ih hX
    obtain ⟨h', ht'⟩ := block_mem S G h hg
    exact ⟨h', .comp_of _ _ ht ht'⟩

end

variable [HasFiniteLimits C]

/-- Closure under a relative pro-étale map follows by induction on its tower. -/
theorem Closure.mem (G : Closure S) {X Y : Pro C} (f : X ⟶ Y)
    (hf : IsProEtale S f) (hy : objects S Y) : objects S X := by
  obtain ⟨U, t, e, ht, he, _⟩ := (isProEtale_iff S _).mp hf
  exact (blocks_mem S G (G.step S e he hy) (f := t.unop) ht).1

/-- With geometric closure, intermediate membership is automatic. -/
theorem arrows_iff (G : Closure S) {X Y : (objects S).FullSubcategory} (f : X ⟶ Y) :
    arrows S f ↔ IsProEtale S f.hom := by
  refine ⟨arrows_isProEtale S, fun h => ?_⟩
  obtain ⟨U, t, e, ht, he, eq⟩ := (isProEtale_iff S _).mp h
  have hu := G.step S e he Y.property
  exact ⟨U, t, e, hu, (blocks_mem S G hu (f := t.unop) ht).2, he, eq⟩

theorem arrows_comp (G : Closure S) {X Y Z : (objects S).FullSubcategory}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : arrows S f) (hg : arrows S g) :
    arrows S (f ≫ g) :=
  (arrows_iff S G _).mpr ((IsProEtale S).comp_mem _ _
    (arrows_isProEtale S hf) (arrows_isProEtale S hg))

/-- A base change of an eligible covering map is again eligible, and its
domain still lies in the site. -/
theorem arrows_pullback (G : Closure S) {X Y Z : (objects S).FullSubcategory}
    (f : X ⟶ Z) (g : Y ⟶ Z) (hf : arrows S f) :
    ∃ h : objects S (pullback f.hom g.hom),
      arrows S (ObjectProperty.homMk (X := ⟨_, h⟩) (Y := Y) (pullback.snd f.hom g.hom)) := by
  have he := (IsProEtale S).pullback_snd f.hom g.hom (arrows_isProEtale S hf)
  exact ⟨G.mem S _ he Y.property, (arrows_iff S G _).mpr he⟩

end Masullo.Foundations.PrismaticSite.ProEtale
