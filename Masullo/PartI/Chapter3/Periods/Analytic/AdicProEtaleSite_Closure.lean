module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Rooted
import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Closure_Imports

/-!
# Closure under towers of finite étale surjections

Paper: Complete, I.3.5.3.1, p. 102, via BMS §5.2 and Sch1, Lemma 3.10.
At a limit ordinal, maps from constants factor through some stage and
equalities hold eventually. This allows one to refine the stages of a
small presentation to finite étale covers of a fixed stage. At successor
ordinals the presentation is obtained by base change.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale.Rooted

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

variable {C : Type u} [Category.{v} C] {I : Type v} [SmallCategory I] [IsFiltered I]
    {A B : C} {X Y Z : Ind C} {P Q : MorphismProperty C}

local notation "y" => Ind.yoneda

/-- The two cancellation laws used below. In the application, P is finite
étale surjectivity and Q is surjectivity alone, both in opposite notation. -/
structure Laws (P Q : MorphismProperty C) : Prop where
  left {A B D : C} (d : A ⟶ B) (m : B ⟶ D) : P (d ≫ m) → Q d
  right {A B D : C} (d : A ⟶ B) (m : B ⟶ D) : P d → P (d ≫ m) → Q m → P m

/-- Preservation of presentations over every specified starting stage. -/
@[expose] def PreservesStage (P : MorphismProperty C) : MorphismProperty (Ind C) :=
  fun _ _ f => ∀ {A : C} (a : (y).obj A ⟶ _), OverStage P a → OverStage P (a ≫ f)

instance preservesStageMult (P : MorphismProperty C) : (PreservesStage P).IsMultiplicative where
  id_mem _ := by
    intro A a h
    rwa [Category.comp_id]
  comp_mem f g hf hg := by
    intro A a h
    rw [← Category.assoc]
    exact hg _ (hf a h)

section

variable {F : I ⥤ C} {c : Cocone (F ⋙ y)}

theorem stage (hc : IsColimit c) (hF : ∀ {i j} (r : i ⟶ j), P (F.map r))
    (i : I) : OverStage P (c.ι.app i) := by
  refine ⟨Under i, inferInstance, inferInstance, Under.forget i ⋙ F,
    (c.whisker (Under.forget i)).ι, ⟨(Functor.Final.isColimitWhiskerEquiv _ _).symm hc⟩,
    fun r => hF r.right, fun j => ⟨F.map j.hom, hF _, c.w j.hom⟩⟩

private theorem refineStage [P.IsMultiplicative] {a : (y).obj A ⟶ X} (ha : OverStage P a)
    (p : A ⟶ B) (b : (y).obj B ⟶ X) (e : (y).map p ≫ b = a) :
    ∃ (R : C) (u : B ⟶ R) (r : (y).obj R ⟶ X),
      P (p ≫ u) ∧ (y).map u ≫ r = b ∧ OverStage P r := by
  obtain ⟨J, _, _, F, ι, ⟨hc⟩, hF, hA⟩ := ha
  obtain ⟨i, f, hf⟩ := Tower.factor hc b
  obtain ⟨f, rfl⟩ := (y).map_surjective f
  obtain ⟨d, hd, ed⟩ := hA i
  obtain ⟨j, r, s, he⟩ := eventually hc (i := i) (j := i) ((y).map d) ((y).map (p ≫ f))
    (by rw [Functor.map_comp, Category.assoc, hf, e]; exact ed)
  simp only [Functor.comp_map, ← Functor.map_comp] at he
  refine ⟨F.obj j, f ≫ F.map s, ι.app j, ?_, ?_, stage hc hF j⟩
  · rw [← Category.assoc, ← (y).map_injective he]
    exact P.comp_mem _ _ hd (hF _)
  · rw [Functor.map_comp, Category.assoc]
    exact (congrArg ((y).map f ≫ ·) ((Cocone.mk X ι).w s)).trans hf

end

section

variable {F : I ⥤ Ind C} {c : Cocone F}

private theorem refineAt (hc : IsColimit c) {i : I} (a : (y).obj A ⟶ F.obj i)
    (p : A ⟶ B) (b : (y).obj B ⟶ c.pt) (e : (y).map p ≫ b = a ≫ c.ι.app i) :
    ∃ (j : I) (m : i ⟶ j) (r : (y).obj B ⟶ F.obj j),
      (y).map p ≫ r = a ≫ F.map m ∧ r ≫ c.ι.app j = b := by
  obtain ⟨k, l, hl⟩ := Tower.factor hc b
  obtain ⟨j, t, m, hm⟩ := eventually hc (i := k) (j := i) ((y).map p ≫ l) a
    (by rw [Category.assoc, hl, e])
  exact ⟨j, m, l ≫ F.map t, (Category.assoc _ _ _).symm.trans hm,
    by rw [Category.assoc, c.w, hl]⟩

/-- Filtered colimits preserve the fixed-stage condition along such diagrams. -/
theorem leg [P.IsMultiplicative] (L : Laws P Q) (hc : IsColimit c)
    (hF : ∀ {i j} (r : i ⟶ j), PreservesStage P (F.map r)) (i : I) :
    PreservesStage P (c.ι.app i) := by
  intro A a ha
  apply of_refinements P Q L.right
  intro B p b e
  obtain ⟨j, m, r, er, hr⟩ := refineAt hc a p b e
  obtain ⟨R, u, d, hu, hd, hR⟩ := refineStage (hF m a ha) p r er
  refine ⟨R, u, d ≫ c.ι.app j, hu, by rw [← Category.assoc, hd, hr], ?_⟩
  intro T v l el
  obtain ⟨k, n, s, es, _⟩ := refineAt hc d v l el
  obtain ⟨_, t, _, ht, _⟩ := refineStage (hF n d hR) v s es
  exact L.left v t ht

end

section

variable [HasFiniteColimits C] [P.IsStableUnderCobaseChange] [P.IsMultiplicative]

/-- A pushout of constants can be computed before embedding. -/
private def pushCompare {D : Type u} [Category.{v} D] [HasFiniteColimits D] {A B : D} (d : A ⟶ B) :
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

private theorem pasteLeg {D : Type*} [Category* D] {A B C E F G H : D}
    {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ E} {d : E ⟶ F} {e : F ⟶ G}
    {p : B ⟶ E} {q : B ⟶ H} {r : H ⟶ F} {s : H ⟶ G} {t : A ⟶ H}
    (h₁ : b ≫ c = p) (h₂ : p ≫ d = q ≫ r) (h₃ : r ≫ e = s) (h₄ : a ≫ q = t) :
    (a ≫ b) ≫ c ≫ d ≫ e = t ≫ s := by
  rw [Category.assoc, ← Category.assoc b, h₁, ← Category.assoc p, h₂,
    Category.assoc q, h₃, ← Category.assoc, h₄]

private theorem push {F : I ⥤ C} {c : Cocone (F ⋙ y)} (hc : IsColimit c)
    (hF : ∀ {i j} (r : i ⟶ j), P (F.map r)) (a : (y).obj A ⟶ c.pt)
    (hA : ∀ i, ∃ p : A ⟶ F.obj i, P p ∧ (y).map p ≫ c.ι.app i = a)
    (i : I) {d : F.obj i ⟶ B} (hd : P d) {f : c.pt ⟶ Y} {b : (y).obj B ⟶ Y}
    (h : IsPushout (c.ι.app i) ((y).map d) f b) : OverStage P (a ≫ f) := by
  let W := (Under.post F ⋙ Under.pushout d) ⋙ Under.forget _
  let e := Functor.isoWhiskerLeft (Under.post F) (pushCompare d)
  have : IsConnected (Under i) := IsFiltered.isConnected _
  let G := Under.pushout ((y).map d) ⋙ Under.forget _
  let z := (G.mapCocone (c.underPost i)).extend h.isoPushout.inv
  have : IsIso (show (G.mapCocone (c.underPost i)).pt ⟶ Y from h.isoPushout.inv) :=
    inferInstanceAs (IsIso h.isoPushout.inv)
  have hz : IsColimit z := IsColimit.extendIso _ (isColimitOfPreserves G (hc.underPost i))
  let w : Cocone (W ⋙ y) := (Cocone.precompose e.inv).obj z
  refine ⟨Under i, inferInstance, inferInstance, W, w.ι,
    ⟨(IsColimit.precomposeHomEquiv e.symm z).symm hz⟩, ?_, ?_⟩
  · intro j k r
    exact MorphismProperty.of_isPushout (P := P)
      (Tower.isPushout_map d ((Under.post F).map r)).flip (hF r.right)
  · intro j
    obtain ⟨p, hp, ep⟩ := hA j.right
    refine ⟨p ≫ pushout.inl (F.map j.hom) d, P.comp_mem _ _ hp (P.pushout_inl _ _ hd), ?_⟩
    have he : (y).map (pushout.inl (F.map j.hom) d) ≫ e.inv.app j =
        pushout.inl ((y).map (F.map j.hom)) ((y).map d) :=
      (Iso.comp_inv_eq (e.app j)).mpr (inl_comp_pushoutComparison _ _ _).symm
    have ht : pushout.inl ((y).map (F.map j.hom)) ((y).map d) ≫
        (G.mapCocone (c.underPost i)).ι.app j =
        c.ι.app j.right ≫ pushout.inl (c.ι.app i) ((y).map d) := by
      change _ ≫ ((Under.pushout ((y).map d)).map ((c.underPost i).ι.app j)).right = _
      simp only [Under.pushout_map, Under.homMk_right]
      exact pushout.inl_desc _ _ _
    change (y).map (p ≫ pushout.inl (F.map j.hom) d) ≫ e.inv.app j ≫
      (G.mapCocone (c.underPost i)).ι.app j ≫ h.isoPushout.inv = _
    rw [Functor.map_comp]
    exact pasteLeg he ht h.inl_isoPushout_inv ep

theorem step {f : X ⟶ Y} (hf : Tower.step P f) : PreservesStage P f := by
  intro A a ha
  obtain ⟨I, _, _, F, ι, ⟨hc⟩, hF, hA⟩ := ha
  obtain ⟨U, V, d, l, b, hd, h⟩ := hf
  obtain ⟨i, p, hp⟩ := Tower.factor hc l
  obtain ⟨p, rfl⟩ := (y).map_surjective p
  rw [← hp] at h
  exact push hc hF a hA i (P.pushout_inl p d hd)
    (h.of_left' ((IsPushout.of_hasPushout p d).map (y)))

end

section

variable [HasFiniteColimits C] [P.IsStableUnderCobaseChange] [P.IsMultiplicative]
  {J : Type v} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
  {f : X ⟶ Y}

private theorem segment (L : Laws P Q) (t : (Tower.step P).TransfiniteCompositionOfShape J f)
    (j : J) : ∀ (i : J) (h : i ≤ j), PreservesStage P (t.F.map (homOfLE h)) := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    intro i h
    obtain rfl := (hj.eq_of_le h)
    rw [Subsingleton.elim (homOfLE h) (𝟙 _), t.F.map_id]
    exact (PreservesStage P).id_mem _
  | succ j hj ih =>
    intro i h
    rcases h.eq_or_lt with e | e
    · subst i
      rw [Subsingleton.elim (homOfLE h) (𝟙 _), t.F.map_id]
      exact (PreservesStage P).id_mem _
    have l := Order.le_of_lt_succ e
    have k : PreservesStage P (t.F.map (homOfLE l) ≫ t.F.map (homOfLE (Order.le_succ j))) :=
      (PreservesStage P).comp_mem _ _ (ih i l) (step (t.map_mem j hj))
    rw [← t.F.map_comp] at k
    rw [Subsingleton.elim (homOfLE l ≫ homOfLE (Order.le_succ j)) (homOfLE h)] at k
    exact @k
  | isSuccLimit j hj ih =>
    intro i h
    rcases h.eq_or_lt with e | e
    · subst i
      rw [Subsingleton.elim (homOfLE h) (𝟙 _), t.F.map_id]
      exact (PreservesStage P).id_mem _
    have : Nonempty (Set.Iio j) := ⟨⟨i, e⟩⟩
    intro T a ha
    exact leg L (t.F.isColimitOfIsWellOrderContinuous j hj)
      (fun {k l} r => ih l l.property k (leOfHom r)) ⟨i, e⟩ a ha

private theorem block (L : Laws P Q)
    (h : MorphismProperty.transfiniteCompositions.{v} (Tower.step P) f) :
    PreservesStage P f := by
  obtain ⟨J, _, _, _, _, ⟨t⟩⟩ := (MorphismProperty.transfiniteCompositions_iff _ _).mp h
  rw [← t.fac]
  exact (PreservesStage P).comp_mem _ _ (step (Tower.step_iso _ t.isoBot.inv))
    (leg L t.isColimit (fun {i j} r => segment L t j i (leOfHom r)) ⊥)

theorem blocks (L : Laws P Q) (h : Tower.blocks (Tower.step P) f) : PreservesStage P f := by
  change (MorphismProperty.transfiniteCompositions.{v} (Tower.step P)).multiplicativeClosure f at h
  induction h with
  | of _ h => exact block L h
  | id => exact (PreservesStage P).id_mem _
  | comp_of f g _ hg ih => exact (PreservesStage P).comp_mem _ _ ih (block L hg)

end

section

variable (S : Data C)

private theorem root_exists {X : Ind Cᵒᵖ} (h : objects S (op X)) :
    ∃ (A : Cᵒᵖ) (a : Ind.yoneda.obj A ⟶ X), OverStage S.transition.op a := by
  obtain ⟨I, _, _, V, hV, ⟨e⟩⟩ := h
  have : @IsIso (Ind Cᵒᵖ) _ (colimit (V.op ⋙ Ind.yoneda)) X e.hom.unop :=
    ⟨e.inv.unop, congrArg Quiver.Hom.unop e.inv_hom_id, congrArg Quiver.Hom.unop e.hom_inv_id⟩
  let c : Cocone (V.op ⋙ Ind.yoneda) := (colimit.cocone _).extend e.hom.unop
  have hc : IsColimit c := IsColimit.extendIso _ (colimit.isColimit _)
  let i : Iᵒᵖ := Classical.choice IsFiltered.nonempty
  exact ⟨_, c.ι.app i, stage hc (fun r => hV r.unop) i⟩

private theorem root_mem {X : Ind Cᵒᵖ} {A : Cᵒᵖ} {a : Ind.yoneda.obj A ⟶ X}
    (h : OverStage S.transition.op a) : objects S (op X) := by
  obtain ⟨I, _, _, F, ι, ⟨hc⟩, hF, _⟩ := h
  exact ⟨Iᵒᵖ, inferInstance, inferInstance, F.leftOp, fun r => hF r.unop,
    ⟨((colimit.isColimit _).coconePointUniqueUpToIso hc).op ≪≫
      (Functor.Final.colimitIso (unopUnop I) (F ⋙ Ind.yoneda)).op⟩⟩

/-- Sch1 Lemma 3.10(vi) for a site with finite cancellation and stable transitions. -/
theorem closure [HasFiniteLimits C] (h : S.transition.IsStableUnderBaseChange)
    (L : Laws S.transition.op S.covering.op) : Closure S where
  base := h
  limit {J _ _ _ F c} hc ho ht := by
    let i : J := Classical.choice ‹Nonempty J›
    obtain ⟨A, a, ha⟩ := root_exists S (ho i)
    exact root_mem S (leg L hc (fun {j k} r => blocks L (ht j k (leOfHom r))) i a ha)

end

end Masullo.Foundations.PrismaticSite.ProEtale.Rooted
