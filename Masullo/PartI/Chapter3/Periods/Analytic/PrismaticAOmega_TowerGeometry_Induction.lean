module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Cartan
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# A fixed-base induction principle for arbitrary towers

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6.
Keep one more relative finite étale step in the induction hypothesis.
At a limit this step spreads to a stage. The pushouts on the tail then
give a new filtered presentation to which the limit test applies.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale Stacks.CechSite

open MorphismProperty

section Induction

variable {D : Type 1} [Category.{0} D] [HasPushouts D]
  (P : MorphismProperty D) [P.IsStableUnderCobaseChange] [P.IsStableUnderComposition]
  {X : D} (Q : ∀ {Y : D}, (X ⟶ Y) → Prop)

/-- Closure under colimits of factorizations with fixed source. -/
@[expose] def Closed (P : MorphismProperty D) (Q : ∀ {Y : D}, (X ⟶ Y) → Prop) : Prop :=
  ∀ {I : Type} [SmallCategory I] [IsFiltered I] {F : I ⥤ D} {c : Cocone F},
    IsColimit c → ∀ (q : X ⟶ c.pt), Tower.blocks P q →
      ∀ (a : ∀ i, X ⟶ F.obj i), (∀ {i j} (g : i ⟶ j), a i ≫ F.map g = a j) →
        (∀ i, a i ≫ c.ι.app i = q ∧ Tower.blocks P (a i) ∧ Q (a i)) → Q q

private theorem afterLimit (hs : Tower.Spreads P) (hl : Closed P Q)
    {I : Type} [SmallCategory I] [IsFiltered I] {F : I ⥤ D} {c : Cocone F}
    (hc : IsColimit c) (q : X ⟶ c.pt) (hq : Tower.blocks P q)
    (a : ∀ i, X ⟶ F.obj i) (nat : ∀ {i j} (g : i ⟶ j), a i ≫ F.map g = a j)
    (h : ∀ i, a i ≫ c.ι.app i = q ∧ Tower.blocks P (a i) ∧
      ∀ {B : D} (d : F.obj i ⟶ B), P d → Q (a i ≫ d))
    {Z : D} (e : c.pt ⟶ Z) (he : P e) : Q (q ≫ e) := by
  obtain ⟨i, A, d, b, hd, sq⟩ := hs hc e he
  let K := Under.forget i
  let t : (Functor.const (Under i)).obj (F.obj i) ⟶ K ⋙ F :=
    { app j := F.map j.hom
      naturality := by
        intro j k f
        erw [Functor.const_obj_map, Category.id_comp, ← F.map_comp, Under.w] }
  have : Nonempty (Under i) := ⟨Under.mk (𝟙 i)⟩
  let y := Under.liftCocone _ t (c.whisker K) (c.ι.app i) (fun j => c.w j.hom)
  have hy : IsColimit y := Under.isColimitLiftCocone _ _ _ _ _
    ((Functor.Final.isColimitWhiskerEquiv K c).symm hc)
  have := IsFiltered.isConnected (Under i)
  let G := Under.pushout d ⋙ Under.forget A
  have : IsIso (show (G.mapCocone y).pt ⟶ Z from sq.flip.isoPushout.inv) :=
    inferInstanceAs (IsIso sq.flip.isoPushout.inv)
  let z := (G.mapCocone y).extend sq.flip.isoPushout.inv
  have hz : IsColimit z := (isColimitOfPreserves G hy).extendIso _
  refine hl hz (q ≫ e) ?_ (fun j => a j.right ≫ pushout.inl (F.map j.hom) d) ?_ ?_
  · exact (Tower.blocks P).comp_mem _ _ hq (le_multiplicativeClosure _ _ (le_transfiniteCompositions _ _ he))
  · intro j k f
    change (_ ≫ _) ≫ ((Under.pushout d).map ((Under.lift _ t).map f)).right = _
    erw [Category.assoc]
    simp only [Under.pushout_map, Under.homMk_right]
    erw [pushout.inl_desc, ← Category.assoc, nat f.right]
    rfl
  intro j
  obtain ⟨ha, hbase, hstep⟩ := h j.right
  have hdj : P (pushout.inl (F.map j.hom) d) :=
    of_isPushout (IsPushout.of_hasPushout _ _) hd
  refine ⟨?_, (Tower.blocks P).comp_mem _ _ hbase
    (le_multiplicativeClosure _ _ (le_transfiniteCompositions _ _ hdj)), hstep _ hdj⟩
  have hi : pushout.inl (F.map j.hom) d ≫ (G.mapCocone y).ι.app j =
      c.ι.app j.right ≫ pushout.inl (c.ι.app i) d := by
    change _ ≫ ((Under.pushout d).map (y.ι.app j)).right = _
    simp only [Under.pushout_map, Under.homMk_right]
    exact pushout.inl_desc _ _ _
  erw [Category.assoc, ← Category.assoc (pushout.inl _ _) _ _, hi,
    Category.assoc, sq.flip.inl_isoPushout_inv, ← Category.assoc, ha]

private theorem afterBlock (hs : Tower.Spreads P) (hl : Closed P Q)
    (hi : ∀ {A B : D} (i : A ⟶ B) [IsIso i], P i)
    {Y Z : D} (a : X ⟶ Y) (ha : Tower.blocks P a)
    (ih : ∀ {B : D} (d : Y ⟶ B), P d → Q (a ≫ d))
    {f : Y ⟶ Z} (hf : transfiniteCompositions.{0} P f)
    {B : D} (d : Z ⟶ B) (hd : P d) : Q ((a ≫ f) ≫ d) := by
  obtain ⟨J, _, _, _, _, ⟨t⟩⟩ := (transfiniteCompositions_iff P f).mp hf
  let u (j : J) := (a ≫ t.isoBot.inv) ≫ t.F.map (homOfLE (bot_le : ⊥ ≤ j))
  have hu (j : J) : Tower.blocks P (u j) :=
    (Tower.blocks P).comp_mem _ _ ((Tower.blocks P).comp_mem _ _ ha
      (le_multiplicativeClosure _ _ (le_transfiniteCompositions _ _ (hi t.isoBot.inv))))
      (Tower.block (t.iic j))
  have hw {j k : J} (g : j ⟶ k) : u j ≫ t.F.map g = u k := by
    unfold u
    rw [Category.assoc, ← t.F.map_comp]
    rfl
  have aux (j : J) : ∀ {L : D} (e : t.F.obj j ⟶ L), P e → Q (u j ≫ e) := by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
      obtain rfl := hj.eq_bot
      intro L e he
      unfold u
      rw [show (homOfLE (bot_le : ⊥ ≤ (⊥ : J))) = 𝟙 _ from rfl,
        t.F.map_id, Category.comp_id, Category.assoc]
      exact ih _ (P.comp_mem _ _ (hi _) he)
    | succ j hj prev =>
      intro L e he
      rw [← hw (homOfLE (Order.le_succ j)), Category.assoc]
      exact prev _ (P.comp_mem _ _ (t.map_mem j hj) he)
    | isSuccLimit j hj prev =>
      intro L e he
      have : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
      apply afterLimit P Q hs hl (t.F.isColimitOfIsWellOrderContinuous j hj) _ (hu j) (fun i => u i.val)
        (fun g => hw (homOfLE (leOfHom g))) _ e he
      exact fun i => ⟨hw (homOfLE i.property.le), hu _, prev i.val i.property⟩
  apply afterLimit P Q hs hl t.isColimit _ ((Tower.blocks P).comp_mem _ _ ha (Tower.block t)) u hw _ d hd
  intro i
  refine ⟨?_, hu i, aux i⟩
  have h := t.incl.naturality (homOfLE bot_le : ⊥ ⟶ i)
  erw [Functor.const_obj_map, Category.comp_id] at h
  unfold u
  erw [Category.assoc, h, Category.assoc, t.fac]

/-- A test closed at filtered limits need only be verified on single steps. -/
theorem ofBlocks (hs : Tower.Spreads P) (hl : Closed P Q)
    (hi : ∀ {A B : D} (i : A ⟶ B) [IsIso i], P i)
    (h : ∀ {Y : D} (a : X ⟶ Y), P a → Q a)
    {Y : D} (a : X ⟶ Y) (ha : Tower.blocks P a) : Q a := by
  suffices aux : ∀ {B : D} (d : Y ⟶ B), P d → Q (a ≫ d) by
    simpa only [Category.comp_id] using aux (𝟙 Y) (hi _)
  change (transfiniteCompositions.{0} P).multiplicativeClosure a at ha
  have base : ∀ {B : D} (d : X ⟶ B), P d → Q (𝟙 X ≫ d) := by
    intro B d hd
    rw [Category.id_comp]
    exact h _ hd
  induction ha with
  | id => exact @base
  | of f hf =>
    intro B d hd
    simpa only [Category.id_comp] using
      afterBlock P Q hs hl hi (𝟙 _) ((Tower.blocks P).id_mem _) (@base) hf d hd
  | comp_of f g hf hg ih =>
    exact fun {_} d hd => afterBlock P Q hs hl hi f hf (ih Q hl h (@base)) hg d hd

end Induction

section Site

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  {U : (objects S).FullSubcategory}
local notation "T" => FiniteEtaleTower S
local notation "P" => Tower.step (MorphismProperty.op (Data.transition S))
local notation "H" => Over.post (X := U) (ObjectProperty.ι (objects S))

/-- Induction on a tower over a fixed site object. At a limit, only
the underlying pro-objects need exhibit the indicated limit. -/
theorem tower_induction (G : FibreProducts S) (Q : Over U → Prop)
    (step : ∀ A : Over U, Relative S.transition A.hom.hom → Q A)
    (lim : ∀ {I : Type} [SmallCategory I] [IsCofiltered I] {F : I ⥤ Over U} {c : Cone F},
      IsLimit ((H).mapCone c) → (∀ i, T (F.obj i).hom.hom) → T c.pt.hom.hom →
      (∀ i, Q (F.obj i)) → Q c.pt)
    (A : Over U) (ha : T A.hom.hom) : Q A := by
  have := G.closure.base
  let R {Y : Ind Cᵒᵖ} (f : U.obj.unop ⟶ Y) : Prop :=
    ∀ hy : objects S (op Y), Q (Over.mk (ObjectProperty.homMk f.op :
      (⟨op Y, hy⟩ : (objects S).FullSubcategory) ⟶ U))
  suffices h : R A.hom.hom.unop from h A.left.property
  refine ofBlocks (P) (@R) (Tower.step_spreads _) ?_ (fun i => Tower.step_iso _ i)
    (fun f hf _ => step _ hf) _ ha
  intro I _ _ F c hc q hq a nat h hy
  have hw := fun i => (h i).1
  have ht := fun i => (h i).2.1
  let mem (i : I) : objects S (op (F.obj i)) :=
    G.closure.mem S (a i).op (finite_pro S (ht i)) U.property
  let L := (objects S).lift (show Iᵒᵖ ⥤ Pro C from F.op) (fun i => mem i.unop)
  let t : L ⟶ (Functor.const _).obj U :=
    { app i := ObjectProperty.homMk (a i.unop).op
      naturality := by
        intro i j f
        erw [Functor.const_obj_map, Category.comp_id]
        apply (objects S).hom_ext
        change (F.map f.unop).op ≫ (a j.unop).op = (a i.unop).op
        rw [← op_comp]
        apply congrArg Quiver.Hom.op
        exact nat f.unop }
  let V : (objects S).FullSubcategory := ⟨_, hy⟩
  let z : Cone L :=
    { pt := V
      π := { app i := ObjectProperty.homMk (c.ι.app i.unop).op
             naturality := by
               intro i j f
               erw [Functor.const_obj_map, Category.id_comp]
               exact (objects S).hom_ext (congrArg Quiver.Hom.op (c.w f.unop).symm) } }
  let r : V ⟶ U := ObjectProperty.homMk q.op
  have hrz (i : Iᵒᵖ) : z.π.app i ≫ t.app i = r :=
    (objects S).hom_ext (congrArg Quiver.Hom.op (hw i.unop))
  let w := Over.liftCone L t z r hrz
  have := IsCofiltered.isConnected Iᵒᵖ
  have hwz : IsLimit ((H).mapCone w) :=
    isLimitOfReflects (Over.forget _) hc.op
  exact lim hwz (fun i => ht i.unop) hq (fun i => (h i.unop).2.2 (mem i.unop))

end Site

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry
