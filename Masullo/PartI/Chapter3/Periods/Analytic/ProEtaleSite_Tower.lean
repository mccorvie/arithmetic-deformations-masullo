module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Tower_Imports

/-!
# Transfinite towers and the initial étale step

We work in the opposite category, so passage to an inverse limit is written
as a colimit. A block is an ordinal-indexed continuous composition. Finite
concatenations record ordinal sums without choosing an ordinal representative.
The object at a limit cut is the limit *before* the next finite étale step.
Thus a nonidentity map at a BMS limit index is recorded as the successor
of this inserted limit, just as a step at an ordinary successor is.

For composition one cannot simply concatenate two towers with initial
étale steps. We move the second étale step back down the first tower, by
induction at successor stages and finite presentation at limit stages.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite

universe v u u' w

namespace Tower

open MorphismProperty

variable {D : Type u} [Category.{v} D] [HasPushouts D]
  {P E : MorphismProperty D}

section Change

variable {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
  {X Y Z : D} {f : X ⟶ Y}

/-- The pushout functor on under categories sends each arrow to its cobase change. -/
theorem isPushout_map (g : X ⟶ Z) {A B : Under X} (t : A ⟶ B) :
    IsPushout t.right (pushout.inl A.hom g) (pushout.inl B.hom g)
      ((Under.pushout g).map t).right := by
  apply IsPushout.of_left _ _ (IsPushout.of_hasPushout A.hom g)
  · rw [Under.w]
    erw [Under.w ((Under.pushout g).map t)]
    exact IsPushout.of_hasPushout _ _
  · simp only [Under.pushout_map, Under.homMk_right, pushout.inl_desc]

private theorem wellOrderLift (F : J ⥤ D) [F.IsWellOrderContinuous]
    (s : (Functor.const J).obj X ⟶ F) : (Under.lift F s).IsWellOrderContinuous where
  nonempty_isColimit j hj := by
    have : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
    exact ⟨isColimitOfReflects (Under.forget X) (F.isColimitOfIsWellOrderContinuous j hj)⟩

private theorem wellOrderPush (g : X ⟶ Z) :
    PreservesWellOrderContinuousOfShape J (Under.pushout g ⋙ Under.forget Z) where
  preservesColimitsOfShape j hj := by
    have : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
    infer_instance

private def fromBase (t : P.TransfiniteCompositionOfShape J f) :
    (Functor.const J).obj X ⟶ t.F where
  app j := t.isoBot.inv ≫ t.F.map (homOfLE bot_le)
  naturality i j h := by
    erw [Functor.const_obj_map, Category.id_comp, Category.assoc, ← t.F.map_comp]
    rfl

private theorem fromBase_fac (t : P.TransfiniteCompositionOfShape J f) (j : J) :
    (fromBase t).app j ≫ t.incl.app j = f := by
  have h := t.incl.naturality (homOfLE bot_le : ⊥ ⟶ j)
  erw [Functor.const_obj_map, Category.comp_id] at h
  exact (Category.assoc _ _ _).trans ((congrArg (t.isoBot.inv ≫ ·) h).trans t.fac)

private theorem changeBlock [P.IsStableUnderCobaseChange]
    (t : P.TransfiniteCompositionOfShape J f) (g : X ⟶ Z) :
    P.transfiniteCompositionsOfShape J (pushout.inr f g) := by
  let s := fromBase t
  let A := Under.lift t.F s
  let G := Under.pushout g ⋙ Under.forget Z
  have : A.IsWellOrderContinuous := wellOrderLift _ _
  have : PreservesWellOrderContinuousOfShape J G := wellOrderPush g
  let c : Cocone t.F := ⟨Y, t.incl⟩
  let d := Under.liftCocone t.F s c f (fromBase_fac t)
  have hd : IsColimit d := Under.isColimitLiftCocone _ _ _ _ _ t.isColimit
  have : IsIso (s.app ⊥) := by
    change IsIso (t.isoBot.inv ≫ t.F.map (𝟙 _))
    infer_instance
  let e := pushout.inr (s.app ⊥) g
  have : IsIso e := (IsPushout.of_hasPushout (s.app ⊥) g).isIso_inr_of_isIso
  refine ⟨{ F := A ⋙ G
            isoBot := (asIso e).symm
            incl := (G.mapCocone d).ι
            isColimit := isColimitOfPreserves G hd
            fac := ?_
            map_mem := fun j hj => ?_ }⟩
  · exact Under.w ((Under.pushout g).map (d.ι.app ⊥))
  · exact of_isPushout (P := P) (isPushout_map g
      (A.map (homOfLE (Order.le_succ j)))).flip (t.map_mem j hj)

end Change

/-- Finite concatenations of small well-ordered continuous compositions.
The seams in the ordinal sum are the colimit objects of the preceding blocks. -/
@[expose] def blocks (P : MorphismProperty D) : MorphismProperty D :=
  (transfiniteCompositions.{v} P).multiplicativeClosure

/-- An initial step in E followed by blocks of P steps. -/
@[expose] def normal (E P : MorphismProperty D) : MorphismProperty D :=
  fun X Y f => ∃ (A : D) (e : X ⟶ A) (t : A ⟶ Y), E e ∧ blocks P t ∧ e ≫ t = f

/-- Spreading out a single initial step from a filtered colimit. -/
@[expose] def Spreads (E : MorphismProperty D) : Prop :=
  ∀ {I : Type v} [SmallCategory I] [IsFiltered I] {F : I ⥤ D} {c : Cocone F},
    IsColimit c → ∀ {Z : D} (e : c.pt ⟶ Z), E e →
      ∃ (i : I) (A : D) (d : F.obj i ⟶ A) (p : A ⟶ Z), E d ∧ IsPushout d (c.ι.app i) p e

section

variable {X Y Z T : D} {f : X ⟶ Y} {g : Y ⟶ Z}

instance blocksMult : (blocks P).IsMultiplicative :=
  inferInstanceAs (transfiniteCompositions.{v} P).multiplicativeClosure.IsMultiplicative

/-- A single transfinite presentation supplies a block. -/
theorem block {J : Type v} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
    (t : P.TransfiniteCompositionOfShape J f) : blocks P f :=
  .of _ (transfiniteCompositionsOfShape_le_transfiniteCompositions _ J _ ⟨t⟩)

private theorem changeOne [P.IsStableUnderCobaseChange]
    (hf : transfiniteCompositions.{v} P f) {a : X ⟶ Z} {b : Z ⟶ T} {d : Y ⟶ T}
    (sq : IsPushout a f b d) : blocks P b := by
  obtain ⟨J, _, _, _, _, ⟨t⟩⟩ := (transfiniteCompositions_iff P f).mp hf
  have e : Arrow.mk (pushout.inr f a) ≅ Arrow.mk b :=
    Arrow.isoMk (Iso.refl _) sq.flip.isoPushout.symm
      (by simpa only [Iso.refl_hom, Category.id_comp] using! sq.flip.inr_isoPushout_inv.symm)
  exact block ((changeBlock t a).some.ofArrowIso e)

instance blocksChange [P.IsStableUnderCobaseChange] :
    (blocks P).IsStableUnderCobaseChange where
  of_isPushout {X Y Z T} f a b d sq hf := by
    change (transfiniteCompositions.{v} P).multiplicativeClosure f at hf
    induction hf generalizing Z T with
    | of _ h => exact changeOne h sq
    | id =>
      exact changeOne ((transfiniteCompositions_iff _ _).mpr
        ⟨Shrink.{v} (Fin 1), inferInstance, inferInstance, inferInstance, inferInstance,
          ⟨(MorphismProperty.TransfiniteCompositionOfShape.id _ _).ofOrderIso
            (orderIsoShrink.{v} (Fin 1)).symm⟩⟩) sq
    | comp_of f g _ hg ih =>
      let r := pushout.desc b (g ≫ d) (by rw [sq.w, Category.assoc])
      have hr : pushout.inl a f ≫ r = b := pushout.inl_desc _ _ _
      have ht : IsPushout (pushout.inr a f) g r d := by
        apply IsPushout.of_top _ _ (IsPushout.of_hasPushout a f)
        · rw [hr]
          exact sq
        · exact pushout.inr_desc _ _ _
      rw [← hr]
      exact (blocks P).comp_mem _ _ (ih _ _ _ (IsPushout.of_hasPushout a f)) (changeOne hg ht)

/-- A single initial map is a tower with empty finite tail. -/
theorem of_initial (P : MorphismProperty D) (hf : E f) : normal E P f :=
  ⟨_, f, 𝟙 _, hf, (blocks P).id_mem _, Category.comp_id _⟩

private theorem append (hf : normal E P f) (hg : blocks P g) : normal E P (f ≫ g) := by
  obtain ⟨A, e, t, he, ht, rfl⟩ := hf
  exact ⟨A, e, t ≫ g, he, (blocks P).comp_mem _ _ ht hg, (Category.assoc _ _ _).symm⟩

instance normalChange [E.IsStableUnderCobaseChange] [P.IsStableUnderCobaseChange] :
    (normal E P).IsStableUnderCobaseChange where
  of_isPushout {X Y Z T} f a b d sq hf := by
    obtain ⟨A, e, t, he, ht, rfl⟩ := hf
    let r := pushout.desc b (t ≫ d) (by rw [sq.w, Category.assoc])
    have hr : pushout.inl a e ≫ r = b := pushout.inl_desc _ _ _
    have h : IsPushout (pushout.inr a e) t r d := by
      apply IsPushout.of_top _ _ (IsPushout.of_hasPushout a e)
      · rw [hr]
        exact sq
      · exact pushout.inr_desc _ _ _
    exact ⟨_, _, r, of_isPushout (IsPushout.of_hasPushout a e) he,
      of_isPushout h ht, hr⟩

end

section Composition

variable [P.IsStableUnderCobaseChange] [E.IsStableUnderComposition]
  {X Y Z : D} {f : X ⟶ Y} {e : Y ⟶ Z}

private theorem slideLimit (hs : Spreads E) {I : Type v} [SmallCategory I] [IsFiltered I]
    {F : I ⥤ D} {c : Cocone F} (hc : IsColimit c) {q : X ⟶ c.pt}
    (h : ∀ i : I, ∃ a : X ⟶ F.obj i, a ≫ c.ι.app i = q ∧
      (∀ {B : D} (d : F.obj i ⟶ B), E d → normal E P (a ≫ d)) ∧ blocks P (c.ι.app i))
    (e : c.pt ⟶ Z) (he : E e) : normal E P (q ≫ e) := by
  obtain ⟨i, A, d, p, hd, sq⟩ := hs hc e he
  obtain ⟨a, ha, hi, ht⟩ := h i
  rw [← ha, Category.assoc, ← sq.w, ← Category.assoc]
  exact append (hi _ hd) (of_isPushout sq ht)

private theorem slideBlock (hPE : P ≤ E) (hs : Spreads E)
    {J : Type v} [LinearOrder J] [SuccOrder J] [OrderBot J]
    [WellFoundedLT J] (t : P.TransfiniteCompositionOfShape J f)
    (hi : ∀ {A B : D} (i : A ⟶ B) [IsIso i], E i) (he : E e) :
    normal E P (f ≫ e) := by
  have aux (j : J) : ∀ {B : D} (d : t.F.obj j ⟶ B), E d →
      normal E P ((fromBase t).app j ≫ d) := by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
      obtain rfl := hj.eq_bot
      intro B d hd
      have : IsIso ((fromBase t).app ⊥) := by
        change IsIso (t.isoBot.inv ≫ t.F.map (𝟙 _))
        infer_instance
      exact of_initial _ (E.comp_mem _ _ (hi _) hd)
    | succ j hj ih =>
      intro B d hd
      have eq : (fromBase t).app (Order.succ j) =
          (fromBase t).app j ≫ t.F.map (homOfLE (Order.le_succ j)) := by
        exact (Category.id_comp _).symm.trans ((fromBase t).naturality
          (homOfLE (Order.le_succ j)))
      rw [eq, Category.assoc]
      exact ih _ (E.comp_mem _ _ (hPE _ (t.map_mem j hj)) hd)
    | isSuccLimit j hj ih =>
      intro B d hd
      have : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
      apply slideLimit hs (t.F.isColimitOfIsWellOrderContinuous j hj) _ d hd
      intro i
      refine ⟨(fromBase t).app i.val, ?_, ih i.val i.property, ?_⟩
      · exact ((fromBase t).naturality (homOfLE i.property.le)).symm.trans
          (Category.id_comp _)
      · exact block ((t.iic j).ici ⟨i.val, i.property.le⟩)
  apply slideLimit hs t.isColimit _ e he
  exact fun i => ⟨(fromBase t).app i, fromBase_fac t i, aux i, block (t.ici i)⟩

private theorem slideOne (hPE : P ≤ E) (hs : Spreads E)
    (hf : transfiniteCompositions.{v} P f)
    (hi : ∀ {A B : D} (i : A ⟶ B) [IsIso i], E i) (he : E e) :
    normal E P (f ≫ e) := by
  obtain ⟨J, _, _, _, _, ⟨t⟩⟩ := (transfiniteCompositions_iff P f).mp hf
  exact slideBlock hPE hs t hi he

private theorem slide (hPE : P ≤ E) (hs : Spreads E)
    (hf : blocks P f)
    (hi : ∀ {A B : D} (i : A ⟶ B) [IsIso i], E i) (he : E e) :
    normal E P (f ≫ e) := by
  change (transfiniteCompositions.{v} P).multiplicativeClosure f at hf
  induction hf generalizing Z with
  | of _ h => exact slideOne hPE hs h hi he
  | id =>
    rw [Category.id_comp]
    exact of_initial _ he
  | comp_of f g _ hg ih =>
    obtain ⟨A, d, t, hd, ht, hdt⟩ := slideOne hPE hs hg hi he
    rw [Category.assoc, ← hdt, ← Category.assoc]
    exact append (ih hd) ht

/-- Composition, with the second initial step moved down the first tower. -/
theorem comp (hPE : P ≤ E) (hs : Spreads E)
    (hi : ∀ {A B : D} (i : A ⟶ B) [IsIso i], E i)
    (hf : normal E P f) (he : normal E P e) : normal E P (f ≫ e) := by
  obtain ⟨A, a, t, ha, ht, rfl⟩ := hf
  obtain ⟨B, b, u, hb, hu, rfl⟩ := he
  obtain ⟨K, d, r, hd, hr, h⟩ := slide hPE hs ht hi hb
  rw [← Category.assoc, Category.assoc a, ← h, ← Category.assoc, Category.assoc]
  exact ⟨K, a ≫ d, r ≫ u, E.comp_mem _ _ ha hd, (blocks P).comp_mem _ _ hr hu, rfl⟩

end Composition

end Tower

end Masullo.Foundations.PrismaticSite.ProEtale
