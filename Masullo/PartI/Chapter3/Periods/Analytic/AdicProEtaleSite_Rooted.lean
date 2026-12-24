module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Objects
import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Rooted_Imports

/-!
# A criterion for a presentation over a fixed stage

All diagrams in this file are written on the ind side. A leg is rooted
if the ind-object admits a presentation with admissible transitions and
admissible maps from the specified constant. To produce such a presentation,
refine each stage of any small presentation and then interleave the two
systems. Only the chosen refinements are needed as objects of the new
index category, so the hom universe suffices.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale.Rooted

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

variable {C : Type u} [Category.{v} C] {I : Type v} [SmallCategory I] [IsFiltered I]
    {A : C} {X : Ind C}

local notation "y" => Ind.yoneda

private def evaluationIso (A : C) :
    coyoneda.obj (op ((y).obj A)) ≅ Ind.inclusion C ⋙ (evaluation _ (Type v)).obj (op A) :=
  NatIso.ofComponents (fun W =>
    ((Ind.inclusion.fullyFaithful.homEquiv.trans
      ((Ind.yonedaCompInclusion.app A).homCongr (Iso.refl _))).trans yonedaEquiv).toIso) (by
        intro W V g
        ext a
        change yonedaEquiv (Ind.yonedaCompInclusion.inv.app A ≫
            (Ind.inclusion _).map (a ≫ g)) =
          ((Ind.inclusion _).map g).app (op A)
            (yonedaEquiv (Ind.yonedaCompInclusion.inv.app A ≫ (Ind.inclusion _).map a))
        rw [Functor.map_comp, ← Category.assoc]
        rfl)

/-- Equality of two maps from a constant can be witnessed at a common later stage. -/
theorem eventually {F : I ⥤ Ind C} {c : Cocone F} (hc : IsColimit c)
    {i j : I} (f : (y).obj A ⟶ F.obj i) (g : (y).obj A ⟶ F.obj j)
    (h : f ≫ c.ι.app i = g ≫ c.ι.app j) :
    ∃ (k : I) (r : i ⟶ k) (s : j ⟶ k), f ≫ F.map r = g ≫ F.map s := by
  have : PreservesColimit F (coyoneda.obj (op ((y).obj A))) :=
    preservesColimit_of_natIso _ (evaluationIso A).symm
  exact exists_eq_of_preservesColimit_coyoneda hc f g h

/-- A presentation in which all legs can be extended back to the fixed stage. -/
@[expose] def OverStage (P : MorphismProperty C) (a : (y).obj A ⟶ X) : Prop :=
  ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C)
    (ι : F ⋙ y ⟶ (Functor.const J).obj X), Nonempty (IsColimit (Cocone.mk X ι)) ∧
    (∀ {i j} (r : i ⟶ j), P (F.map r)) ∧
    ∀ i, ∃ p : A ⟶ F.obj i, P p ∧ (y).map p ≫ ι.app i = a

/-- A stage satisfying the prescribed property in every further factorization. -/
@[expose] def Onto (Q : MorphismProperty C) (a : (y).obj A ⟶ X) : Prop :=
  ∀ {B : C} (d : A ⟶ B) (b : (y).obj B ⟶ X), (y).map d ≫ b = a → Q d

/-- A replacement stage chosen for each member of a presentation. -/
structure Replacement {F : I ⥤ C} (c : Cocone (F ⋙ y)) (A : C) where
  R : I → C
  u : ∀ i, F.obj i ⟶ R i
  d : ∀ i, A ⟶ R i
  b : ∀ i, (y).obj (R i) ⟶ c.pt
  ub : ∀ i, (y).map (u i) ≫ b i = c.ι.app i
  k : I → I
  t : ∀ i, i ⟶ k i
  w : ∀ i, R i ⟶ F.obj (k i)
  uw : ∀ i, u i ≫ w i = F.map (t i)
  wb : ∀ i, (y).map (w i) ≫ c.ι.app (k i) = b i
  compat : ∀ i j (m : k i ⟶ j), d i ≫ w i ≫ F.map m ≫ u j = d j

namespace Replacement

variable {F : I ⥤ C} {c : Cocone (F ⋙ y)} (T : Replacement c A)

/-- A small index for the chosen replacements. -/
structure Idx (T : Replacement c A) where
  i : I

instance idxCategory : SmallCategory T.Idx where
  Hom i j := {f : T.R i.i ⟶ T.R j.i // T.d i.i ≫ f = T.d j.i ∧
    (y).map f ≫ T.b j.i = T.b i.i}
  id i := ⟨𝟙 _, Category.comp_id _, by rw [(y).map_id, Category.id_comp]⟩
  comp f g := ⟨f.val ≫ g.val, by rw [← Category.assoc, f.property.1, g.property.1],
    by rw [Functor.map_comp, Category.assoc, g.property.2, f.property.2]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- The comparison going from a replacement back to the original diagram and forward again. -/
@[expose] def link {i j : I} (m : T.k i ⟶ j) : (⟨i⟩ : T.Idx) ⟶ ⟨j⟩ :=
  ⟨T.w i ≫ F.map m ≫ T.u j, T.compat i j m, by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, T.ub]
    exact (congrArg ((y).map (T.w i) ≫ ·) (c.w m)).trans (T.wb i)⟩

/-- All parallel pairs can be equalized by re-entering the original presentation. -/
theorem filtered (hc : IsColimit c) : IsFiltered T.Idx where
  nonempty := ⟨⟨Classical.choice IsFiltered.nonempty⟩⟩
  cocone_objs i j := by
    obtain ⟨k, r, s, _⟩ := IsFilteredOrEmpty.cocone_objs (T.k i.i) (T.k j.i)
    exact ⟨⟨k⟩, T.link r, T.link s, trivial⟩
  cocone_maps {i j} f g := by
    have h : (y).map (f.val ≫ T.w j.i) ≫ c.ι.app (T.k j.i) =
        (y).map (g.val ≫ T.w j.i) ≫ c.ι.app (T.k j.i) := by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, T.wb,
        f.property.2, g.property.2]
    obtain ⟨k, r, s, e⟩ := eventually hc _ _ h
    obtain ⟨l, t, et⟩ := IsFilteredOrEmpty.cocone_maps r s
    have h' := congrArg (· ≫ (F ⋙ y).map t) e
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, et] at h'
    simp only [Functor.comp_map, ← Functor.map_comp] at h'
    refine ⟨⟨l⟩, T.link (s ≫ t), Subtype.ext ?_⟩
    change f.val ≫ T.w j.i ≫ _ ≫ T.u l = g.val ≫ T.w j.i ≫ _ ≫ T.u l
    simpa only [Category.assoc] using congrArg (· ≫ T.u l) ((y).map_injective h')

@[expose] def diagram : T.Idx ⥤ C where
  obj i := T.R i.i
  map f := f.val

@[expose] def cone : Cocone (T.diagram ⋙ y) where
  pt := c.pt
  ι :=
    { app := fun i => T.b i.i
      naturality := fun _ _ f => f.property.2.trans (Category.comp_id _).symm }

private theorem link_fac {i j : I} (m : T.k i ⟶ j) (s : Cocone (T.diagram ⋙ y)) :
    (y).map (F.map (T.t i ≫ m)) ≫ (y).map (T.u j) ≫ s.ι.app ⟨j⟩ =
    (y).map (T.u i) ≫ s.ι.app ⟨i⟩ := by
  have h : (y).map (T.w i ≫ F.map m ≫ T.u j) ≫ s.ι.app ⟨j⟩ = s.ι.app ⟨i⟩ :=
    s.w (T.link m)
  rw [F.map_comp, ← T.uw]
  erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc] at h
  erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h]

private def spread (s : Cocone (T.diagram ⋙ y)) : Cocone (F ⋙ y) where
  pt := s.pt
  ι :=
    { app := fun i => (y).map (T.u i) ≫ s.ι.app ⟨i⟩
      naturality := by
        intro i j a
        obtain ⟨k, r, t, _⟩ := IsFilteredOrEmpty.cocone_objs (T.k i) (T.k j)
        obtain ⟨l, m, e⟩ := IsFilteredOrEmpty.cocone_maps (T.t i ≫ r) (a ≫ T.t j ≫ t)
        rw [Category.assoc, Category.assoc, Category.assoc] at e
        erw [Functor.const_obj_map, Category.comp_id, ← T.link_fac (t ≫ m),
          ← T.link_fac (r ≫ m), e, Functor.comp_map, ← Category.assoc, ← Functor.map_comp,
          ← F.map_comp] }

/-- The refined system still has the same colimit. -/
def isColimit (hc : IsColimit c) : IsColimit T.cone where
  desc s := hc.desc (T.spread s)
  fac s j := by
    change T.b j.i ≫ hc.desc (T.spread s) = _
    erw [← T.wb, Category.assoc, hc.fac]
    change (y).map (T.w j.i) ≫ (y).map (T.u (T.k j.i)) ≫ _ = _
    have h := s.w (T.link (i := j.i) (𝟙 _))
    change (y).map (T.w j.i ≫ F.map (𝟙 _) ≫ T.u (T.k j.i)) ≫ _ = _ at h
    erw [F.map_id, Category.id_comp, Functor.map_comp, Category.assoc] at h
    exact h
  uniq s m h := by
    apply hc.hom_ext
    intro i
    erw [hc.fac, ← T.ub, Category.assoc]
    exact congrArg ((y).map (T.u i) ≫ ·) (h ⟨i⟩)

end Replacement

section

variable {F : I ⥤ C} {c : Cocone (F ⋙ y)}

private theorem returnMap (hc : IsColimit c) (i : I) {R : C} (u : F.obj i ⟶ R)
    (b : (y).obj R ⟶ c.pt) (e : (y).map u ≫ b = c.ι.app i) :
    ∃ (j : I) (t : i ⟶ j) (w : R ⟶ F.obj j),
      u ≫ w = F.map t ∧ (y).map w ≫ c.ι.app j = b := by
  obtain ⟨j, p, hp⟩ := Tower.factor hc b
  obtain ⟨p, rfl⟩ := (y).map_surjective p
  obtain ⟨k, r, t, h⟩ := eventually hc (i := j) (j := i) ((y).map (u ≫ p)) (𝟙 _)
    (by rw [Functor.map_comp, Category.assoc, hp, e, Category.id_comp])
  refine ⟨k, t, p ≫ F.map r, (y).map_injective ?_, ?_⟩
  · rw [← Category.assoc, Functor.map_comp]
    exact h.trans (Category.id_comp _)
  · rw [Functor.map_comp, Category.assoc]
    exact (congrArg ((y).map p ≫ ·) (c.w r)).trans hp

/-- Refinement criterion. The cancellation hypothesis is finite étale cancellation
together with surjectivity of the arrow between the two replacement stages. -/
theorem of_refinements (P Q : MorphismProperty C)
    (cancel : ∀ {B D : C} (d : A ⟶ B) (m : B ⟶ D), P d → P (d ≫ m) → Q m → P m)
    (a : (y).obj A ⟶ X)
    (h : ∀ {B : C} (p : A ⟶ B) (b : (y).obj B ⟶ X), (y).map p ≫ b = a →
      ∃ (R : C) (u : B ⟶ R) (r : (y).obj R ⟶ X),
        P (p ≫ u) ∧ (y).map u ≫ r = b ∧ Onto Q r) :
    OverStage P a := by
  let U := X.presentation.F
  let d := (colimit.cocone (U ⋙ y)).extend X.colimitPresentationCompYoneda.hom
  have hd : IsColimit d := (colimit.isColimit _).extendIso _
  obtain ⟨i, p, hp⟩ := Tower.factor hd a
  obtain ⟨p, rfl⟩ := (y).map_surjective p
  let F := Under.forget i ⋙ U
  let c : Cocone (F ⋙ y) := d.whisker (Under.forget i)
  have hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv _ _).symm hd
  let s (j : Under i) : A ⟶ F.obj j := p ≫ U.map j.hom
  have hs (j) : (y).map (s j) ≫ c.ι.app j = a := by
    rw [show s j = p ≫ U.map j.hom from rfl, Functor.map_comp, Category.assoc]
    exact (congrArg ((y).map p ≫ ·) (d.w j.hom)).trans hp
  have nat {j k : Under i} (t : j ⟶ k) : s j ≫ F.map t = s k := by
    change (p ≫ U.map j.hom) ≫ U.map t.right = p ≫ U.map k.hom
    rw [Category.assoc, ← U.map_comp, Under.w]
  choose R u b hu hb ho using fun j => h (s j) (c.ι.app j) (hs j)
  choose k t w hw he using fun j => returnMap hc j (u j) (b j) (hb j)
  let T : Replacement c A :=
    { R := R, u := u, d := fun j => s j ≫ u j, b := b, ub := hb, k := k,
      t := t, w := w, uw := hw, wb := he
      compat := by
        intro j l m
        rw [Category.assoc, ← Category.assoc (u j), hw, ← Category.assoc, nat,
          ← Category.assoc, nat] }
  have := T.filtered hc
  refine ⟨T.Idx, inferInstance, inferInstance, T.diagram, T.cone.ι, ⟨T.isColimit hc⟩, ?_, ?_⟩
  · intro j l m
    apply cancel (T.d j.i) m.val (hu j.i)
    · rw [m.property.1]
      exact hu l.i
    · exact ho j.i m.val _ m.property.2
  · intro j
    refine ⟨_, hu j.i, ?_⟩
    change (y).map (s j.i ≫ u j.i) ≫ b j.i = _
    rw [Functor.map_comp, Category.assoc, hb, hs]

end

end Masullo.Foundations.PrismaticSite.ProEtale.Rooted
