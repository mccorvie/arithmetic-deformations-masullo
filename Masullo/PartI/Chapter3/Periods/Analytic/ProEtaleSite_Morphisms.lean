module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Pro
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Tower
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Morphisms_Imports

/-!
# Relative pro-étale maps

Paper: Theorem I.3.5.3.1, p. 102. We follow BMS §5.2 for the
transfinite condition on covering maps. The first step and the individual
finite étale steps have the pullback meaning of Sch1 Definition 3.9.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite

universe v u u' w

open MorphismProperty

namespace Tower

variable {C : Type u} [Category.{v} C] (P : MorphismProperty C)

/-- In the dual picture a relative step is a pushout of a map of constants. -/
@[expose] def step : MorphismProperty (Ind C) :=
  fun X Y e => ∃ (A B : C) (d : A ⟶ B) (a : Ind.yoneda.obj A ⟶ X)
    (b : Ind.yoneda.obj B ⟶ Y), P d ∧ IsPushout a (Ind.yoneda.map d) e b

instance stepChange : (step P).IsStableUnderCobaseChange where
  of_isPushout sq he := by
    obtain ⟨A, B, d, a, b, hd, h⟩ := he
    exact ⟨A, B, d, _, _, hd, h.paste_horiz sq⟩

/-- A map out of a constant into a filtered colimit factors at one stage. -/
theorem factor {I : Type v} [SmallCategory I] [IsFiltered I] {F : I ⥤ Ind C}
    {c : Cocone F} (hc : IsColimit c) {A : C} (a : Ind.yoneda.obj A ⟶ c.pt) :
    ∃ (i : I) (b : Ind.yoneda.obj A ⟶ F.obj i), b ≫ c.ι.app i = a := by
  let H := Ind.inclusion C
  let G := (evaluation Cᵒᵖ (Type v)).obj (op A)
  let e := Ind.yonedaCompInclusion.inv.app A
  obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves G (isColimitOfPreserves H hc)) (yonedaEquiv (e ≫ H.map a))
  let t : yoneda.obj A ⟶ H.obj (F.obj i) := yonedaEquiv.symm x
  let b := H.preimage (Ind.yonedaCompInclusion.hom.app A ≫ t)
  refine ⟨i, b, H.map_injective ?_⟩
  apply (cancel_epi e).mp
  rw [H.map_comp, ← Category.assoc, show H.map b = _ from H.map_preimage _, ← Category.assoc]
  erw [Ind.yonedaCompInclusion.inv_hom_id_app, Category.id_comp]
  apply yonedaEquiv.injective
  have hx' : (H.map (c.ι.app i)).app (op A) x = yonedaEquiv (e ≫ H.map a) := hx
  rw [← hx', ← show yonedaEquiv t = x from yonedaEquiv.apply_symm_apply _]
  rfl

/-- The initial étale step descends across a filtered colimit. -/
theorem step_spreads [HasFiniteColimits C] : Spreads (step P) := by
  intro I _ _ F c hc Z e he
  obtain ⟨A, B, d, a, b, hd, h⟩ := he
  obtain ⟨i, p, rfl⟩ := factor hc a
  let sq := IsPushout.of_hasPushout p (Ind.yoneda.map d)
  exact ⟨i, _, _, _, ⟨_, _, _, _, _, hd, sq⟩, (h.of_left' sq).flip⟩

/-- Étale identities are available on every ind-object. -/
theorem step_iso [P.ContainsIdentities] {X Y : Ind C} (i : X ⟶ Y) [IsIso i] :
    step P i := by
  let j : X.presentation.I := Classical.choice IsFiltered.nonempty
  let a := colimit.ι (X.presentation.F ⋙ Ind.yoneda) j ≫ X.colimitPresentationCompYoneda.hom
  exact ⟨_, _, _, a, a ≫ i, P.id_mem _, IsPushout.of_vert_isIso
    ⟨by rw [Ind.yoneda.map_id, Category.id_comp]⟩⟩

section

variable [HasFiniteColimits C] {A B L : C} {X Y : Ind C}

/-- Reindex a presentation so that a fixed map to a constant in the dual
category is defined at every stage. -/
private theorem presentUnder (a : Ind.yoneda.obj A ⟶ X) :
    ∃ (I : Type v) (_ : SmallCategory I) (_ : IsFiltered I) (F : I ⥤ C)
      (ι : F ⋙ Ind.yoneda ⟶ (Functor.const I).obj X) (_ : IsColimit (Cocone.mk X ι))
      (s : (Functor.const I).obj (Ind.yoneda.obj A) ⟶ F ⋙ Ind.yoneda),
      ∀ i, s.app i ≫ ι.app i = a := by
  let F := X.presentation.F
  let c := (colimit.cocone (F ⋙ Ind.yoneda)).extend X.colimitPresentationCompYoneda.hom
  have hc : IsColimit c := (colimit.isColimit _).extendIso _
  obtain ⟨i, p, hp⟩ := factor hc a
  refine ⟨Under i, inferInstance, inferInstance, Under.forget i ⋙ F,
    (c.whisker (Under.forget i)).ι, (Functor.Final.isColimitWhiskerEquiv _ _).symm hc,
    { app := fun j => p ≫ (F ⋙ Ind.yoneda).map j.hom
      naturality := ?_ }, ?_⟩
  · intro j k g
    change 𝟙 _ ≫ _ = _ ≫ (F ⋙ Ind.yoneda).map g.right
    rw [Category.id_comp, Category.assoc, ← Functor.map_comp, Under.w]
  · intro j
    exact (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (c.w j.hom)).trans hp)

/-- A second map to a constant descends to a stage of the first pushout. -/
private theorem factorPush {a : Ind.yoneda.obj A ⟶ X} {d : A ⟶ B}
    {f : X ⟶ Y} {b : Ind.yoneda.obj B ⟶ Y} (h : IsPushout a (Ind.yoneda.map d) f b)
    (l : Ind.yoneda.obj L ⟶ Y) :
    ∃ (T : C) (p : Ind.yoneda.obj A ⟶ Ind.yoneda.obj T)
      (q : Ind.yoneda.obj T ⟶ X) (r : pushout p (Ind.yoneda.map d) ⟶ Y)
      (m : Ind.yoneda.obj L ⟶ pushout p (Ind.yoneda.map d)),
      IsPushout q (pushout.inl p (Ind.yoneda.map d)) f r ∧ m ≫ r = l := by
  obtain ⟨I, _, _, F, ι, hc, s, hs⟩ := presentUnder a
  have : Nonempty I := IsFiltered.nonempty
  let c : Cocone (F ⋙ Ind.yoneda) := ⟨X, ι⟩
  have : IsConnected I := IsFiltered.isConnected I
  let G := Under.pushout (Ind.yoneda.map d) ⋙ Under.forget _
  let y := Under.liftCocone _ s c a hs
  have hy : IsColimit y := Under.isColimitLiftCocone _ _ _ _ _ hc
  let z := (G.mapCocone y).extend h.isoPushout.inv
  have : IsIso (show (G.mapCocone y).pt ⟶ Y from h.isoPushout.inv) :=
    inferInstanceAs (IsIso h.isoPushout.inv)
  have hz : IsColimit z := (isColimitOfPreserves G hy).extendIso _
  obtain ⟨i, m, hm⟩ := factor hz l
  refine ⟨F.obj i, s.app i, c.ι.app i, z.ι.app i, m, ?_, hm⟩
  have hh : IsPushout (s.app i ≫ c.ι.app i) (Ind.yoneda.map d) f
      (pushout.inr (s.app i) (Ind.yoneda.map d) ≫ z.ι.app i) := by
    have hi : pushout.inr (s.app i) (Ind.yoneda.map d) ≫ (G.mapCocone y).ι.app i =
        pushout.inr a (Ind.yoneda.map d) :=
      Under.w ((Under.pushout (Ind.yoneda.map d)).map (y.ι.app i))
    change IsPushout _ _ _ (_ ≫ (G.mapCocone y).ι.app i ≫ h.isoPushout.inv)
    erw [← Category.assoc, hi, h.inr_isoPushout_inv, hs]
    exact h
  apply IsPushout.of_left hh _ (IsPushout.of_hasPushout _ _)
  have hi : pushout.inl (s.app i) (Ind.yoneda.map d) ≫ (G.mapCocone y).ι.app i =
      c.ι.app i ≫ pushout.inl a (Ind.yoneda.map d) := by
    change _ ≫ ((Under.pushout (Ind.yoneda.map d)).map (y.ι.app i)).right = _
    simp only [Under.pushout_map, Under.homMk_right]
    exact pushout.inl_desc _ _ _
  change _ = _ ≫ (G.mapCocone y).ι.app i ≫ h.isoPushout.inv
  erw [← Category.assoc, hi, Category.assoc, h.inl_isoPushout_inv]

private theorem descendStep [P.IsStableUnderCobaseChange] {f : X ⟶ Y} (hf : step P f)
    (l : Ind.yoneda.obj L ⟶ Y) :
    ∃ (T U : C) (p : T ⟶ U) (q : Ind.yoneda.obj T ⟶ X) (r : Ind.yoneda.obj U ⟶ Y)
      (m : L ⟶ U), P p ∧ IsPushout q (Ind.yoneda.map p) f r ∧ Ind.yoneda.map m ≫ r = l := by
  obtain ⟨A, B, d, a, b, hd, h⟩ := hf
  obtain ⟨T, p, q, r, m, sq, hm⟩ := factorPush h l
  obtain ⟨p, rfl⟩ := Ind.yoneda.map_surjective p
  let e := ((IsPushout.of_hasPushout p d).map Ind.yoneda).isoPushout
  obtain ⟨n, hn⟩ := Ind.yoneda.map_surjective (m ≫ e.inv)
  refine ⟨T, _, pushout.inl p d, q, e.hom ≫ r, n,
    of_isPushout (IsPushout.of_hasPushout _ _) hd, ?_, ?_⟩
  · apply sq.of_iso' (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    · simp
    · simpa only [Iso.refl_hom, Category.id_comp] using!
        ((IsPushout.of_hasPushout p d).map Ind.yoneda).inl_isoPushout_hom.symm
    · simp
    · simp
  · rw [hn, Category.assoc, Iso.inv_hom_id_assoc, hm]

end

instance stepComp [HasFiniteColimits C] [P.IsStableUnderCobaseChange]
    [P.IsStableUnderComposition] : (step P).IsStableUnderComposition where
  comp_mem f g hf hg := by
    obtain ⟨L, M, d, a, b, hd, h⟩ := hg
    obtain ⟨T, U, p, q, r, m, hp, sq, hm⟩ := descendStep P hf a
    rw [← hm] at h
    let k := (IsPushout.of_hasPushout m d).map Ind.yoneda
    refine ⟨T, _, p ≫ pushout.inl m d, q, k.desc (r ≫ g) b (by
      rw [← Category.assoc, h.w]), P.comp_mem _ _ hp
      (of_isPushout (IsPushout.of_hasPushout _ _) hd), ?_⟩
    rw [Ind.yoneda.map_comp]
    exact sq.paste_vert (h.of_left' k)

end Tower

variable {C : Type u} [Category.{v} C]

/-- Geometric input on the étale category. The covering predicate on a single
arrow means surjectivity on the given spaces. Joint covers need not have
surjective members. -/
structure Data (C : Type u) [Category.{v} C] where
  space : C ⥤ TopCat.{v}
  etale : MorphismProperty C
  finiteEtale : MorphismProperty C
  covering : MorphismProperty C
  covering_iff {X Y : C} (f : X ⟶ Y) : covering f ↔ Function.Surjective (space.map f)
  finite_le : finiteEtale ≤ etale
  [etaleMult : etale.IsMultiplicative]
  [etaleChange : etale.IsStableUnderBaseChange]
  [finiteMult : finiteEtale.IsMultiplicative]
  [finiteChange : finiteEtale.IsStableUnderBaseChange]

attribute [instance] Data.etaleMult Data.etaleChange Data.finiteMult Data.finiteChange

variable (S : Data C)

/-- The transition maps required of a BMS presentation. -/
@[expose] def Data.transition : MorphismProperty C := S.finiteEtale ⊓ S.covering

instance Data.coveringMult : S.covering.IsMultiplicative where
  id_mem X := by
    rw [S.covering_iff, S.space.map_id]
    exact Function.surjective_id
  comp_mem f g hf hg := by
    rw [S.covering_iff, S.space.map_comp]
    exact ((S.covering_iff g).mp hg).comp ((S.covering_iff f).mp hf)

instance Data.transitionMult : S.transition.IsMultiplicative :=
  inferInstanceAs (S.finiteEtale ⊓ S.covering).IsMultiplicative

/-- A relative map cut out by a single ordinary map with property P. -/
@[expose] def Relative (P : MorphismProperty C) : MorphismProperty (Pro C) :=
  fun _ _ f => Tower.step P.op f.unop

/-- Sch1 Definition 3.9, p. 20. A relative step is a pullback from constants. -/
theorem relative_iff (P : MorphismProperty C) {X Y : Pro C} (f : X ⟶ Y) :
    Relative P f ↔ ∃ (A B : C) (d : A ⟶ B) (a : X ⟶ (constPro C).obj A)
      (b : Y ⟶ (constPro C).obj B), P d ∧ IsPullback a f ((constPro C).map d) b := by
  constructor
  · rintro ⟨B, A, d, b, a, hd, h⟩
    exact ⟨A.unop, B.unop, d.unop, a.op, b.op, hd, h.op⟩
  · rintro ⟨A, B, d, a, b, hd, h⟩
    exact ⟨op B, op A, d.op, b.unop, a.unop, hd, h.unop⟩

instance relativeChange (P : MorphismProperty C) : (Relative P).IsStableUnderBaseChange where
  of_isPullback sq h := of_isPushout (P := Tower.step P.op) sq.unop h

instance relativeComp [HasFiniteLimits C] (P : MorphismProperty C)
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] :
    (Relative P).IsStableUnderComposition where
  comp_mem f g hf hg := (Tower.step P.op).comp_mem g.unop f.unop hg hf

/-- The finite étale surjective part of a covering tower, with no initial
open or étale restriction. -/
@[expose] def FiniteEtaleTower : MorphismProperty (Pro C) :=
  fun _ _ f => Tower.blocks (Tower.step S.transition.op) f.unop

/-- BMS §5.2, relative transfinite condition (including the erratum).
A single étale pullback precedes the transfinite finite étale surjections.
We use this stronger predicate on arrows, including for uncountable diagrams. -/
@[expose] def IsProEtale : MorphismProperty (Pro C) :=
  fun _ _ f => Tower.normal (Tower.step S.etale.op) (Tower.step S.transition.op) f.unop

/-- The two parts of the tower in the geometric direction. -/
theorem isProEtale_iff {X Y : Pro C} (f : X ⟶ Y) :
    IsProEtale S f ↔ ∃ (U : Pro C) (t : X ⟶ U) (e : U ⟶ Y),
      FiniteEtaleTower S t ∧ Relative S.etale e ∧ t ≫ e = f := by
  constructor
  · rintro ⟨U, e, t, he, ht, h⟩
    exact ⟨op U, t.op, e.op, ht, he, congrArg Quiver.Hom.op h⟩
  · rintro ⟨U, t, e, ht, he, h⟩
    exact ⟨U.unop, e.unop, t.unop, he, ht, congrArg Quiver.Hom.unop h⟩

/-- In particular every étale pullback is allowed. -/
theorem of_relative {X Y : Pro C} {f : X ⟶ Y} (hf : Relative S.etale f) :
    IsProEtale S f :=
  ⟨_, f.unop, 𝟙 _, hf, (Tower.blocks _).id_mem _, Category.comp_id _⟩

/-- The embedding takes ordinary étale maps to relative pro-étale maps. -/
theorem const_isProEtale {X Y : C} {f : X ⟶ Y} (hf : S.etale f) :
    IsProEtale S ((constPro C).map f) :=
  of_relative S ((relative_iff _ _).mpr ⟨_, _, f, 𝟙 _, 𝟙 _, hf, IsPullback.of_id_fst⟩)

theorem iso_isProEtale {X Y : Pro C} (f : X ⟶ Y) [IsIso f] : IsProEtale S f := by
  have : IsIso f.unop := by
    exact ⟨(inv f).unop, congrArg Quiver.Hom.unop (IsIso.inv_hom_id f),
      congrArg Quiver.Hom.unop (IsIso.hom_inv_id f)⟩
  exact of_relative S (Tower.step_iso S.etale.op f.unop)

variable [HasFiniteLimits C]

instance proEtaleChange : (IsProEtale S).IsStableUnderBaseChange where
  of_isPullback sq h := of_isPushout
    (P := Tower.normal (Tower.step S.etale.op) (Tower.step S.transition.op)) sq.unop h

instance proEtaleMult : (IsProEtale S).IsMultiplicative where
  id_mem _ := iso_isProEtale _ _
  comp_mem f g hf hg := by
    have h : Tower.step S.transition.op ≤ Tower.step S.etale.op := by
      rintro _ _ _ ⟨A, B, d, a, b, hd, sq⟩
      exact ⟨A, B, d, a, b, S.finite_le _ hd.1, sq⟩
    exact Tower.comp h (Tower.step_spreads _) (fun i _ => Tower.step_iso _ i)
      (f := g.unop) (e := f.unop) hg hf

end Masullo.Foundations.PrismaticSite.ProEtale
