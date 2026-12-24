module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalModelMorphisms
import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackClosure_Lex_Imports

/-!
# Exactness of analytic pro-étale inverse image

Paper: Complete, Theorem I.3.5.3.1, p. 102. Scholze1, Proposition 3.13.
A pullback of admissible systems initially has finite étale transitions.
Its stable images represent the pullback on the site of admissible objects.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open ProEtale AnalyticSite AnalyticEtale

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C]
    (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    {X Y Z X' Y' Z' U V : C}
    {a : X ⟶ Z} {b : Y ⟶ Z} {a' : X' ⟶ Z'} {b' : Y' ⟶ Z'}

private theorem finiteFibre (cancel : ∀ {A B D : C} {f : A ⟶ B} {g : B ⟶ D},
    P g → P (f ≫ g) → P f)
    {p : U ⟶ X} {q : U ⟶ Y} {p' : V ⟶ X'} {q' : V ⟶ Y'}
    (h : IsPullback p q a b) (k : IsPullback p' q' a' b')
    {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'} (hx : P x) (hy : P y) (hz : P z)
    (ha : x ≫ a' = a ≫ z) (hb : y ≫ b' = b ≫ z) (u : U ⟶ V)
    (hp : u ≫ p' = p ≫ x) (hq : u ≫ q' = q ≫ y) : P u := by
  have hd : P (pullback.diagonal z) :=
    cancel (P.pullback_fst z z hz) (by rw [pullback.diagonal_fst]; exact P.id_mem _)
  let l := pullback.map a b (a ≫ z) (b ≫ z) (𝟙 _) (𝟙 _) z
    (Category.id_comp _).symm (Category.id_comp _).symm
  have hl : P l := P.of_isPullback (pullback_map_diagonal_isPullback a b z) hd
  have hr := P.pullbackMap hx hy ha.symm hb.symm
  let r := pullback.map (a ≫ z) (b ≫ z) a' b' x y (𝟙 _)
    ((Category.comp_id _).trans ha.symm) ((Category.comp_id _).trans hb.symm)
  have e : u = h.isoPullback.hom ≫ (l ≫ r) ≫ k.isoPullback.inv := by
    apply k.hom_ext
    · simp only [l, r, hp, Category.assoc, IsPullback.isoPullback_inv_fst,
        pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp, IsPullback.isoPullback_hom_fst_assoc]
    · simp only [l, r, hq, Category.assoc, IsPullback.isoPullback_inv_snd,
        pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp, IsPullback.isoPullback_hom_snd_assoc]
  rw [e, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]
  exact P.comp_mem _ _ hl hr

end

section

variable {C : Type 1} [Category.{0} C] (S : ObjectProperty C)
    {A B D U : S.FullSubcategory} {Z : C} {f : A ⟶ D} {g : B ⟶ D}
    {p : Z ⟶ A.obj} {q : Z ⟶ B.obj} {u : U ⟶ A} {v : U ⟶ B}

private theorem subPullback (sq : IsPullback p q f.hom g.hom)
    (j : U.obj ⟶ Z) (mono : Mono j) (hu : u.hom = j ≫ p) (hv : v.hom = j ≫ q)
    (univ : ∀ {W} (_ : S W) (a : W ⟶ Z), ∃ b, b ≫ j = a) :
    IsPullback u v f g := by
  have comm : u ≫ f = v ≫ g := S.hom_ext (by
    change u.hom ≫ f.hom = v.hom ≫ g.hom
    rw [hu, hv, Category.assoc, sq.w, Category.assoc])
  refine IsPullback.of_isLimit (c := PullbackCone.mk u v comm) ?_
  refine PullbackCone.isLimitAux' _ fun s => ?_
  have e : s.fst.hom ≫ f.hom = s.snd.hom ≫ g.hom :=
    congrArg (fun a => a.hom) s.condition
  let b := (univ s.pt.property (sq.lift _ _ e)).choose
  have hb : b ≫ j = sq.lift _ _ e := (univ s.pt.property (sq.lift _ _ e)).choose_spec
  refine ⟨ObjectProperty.homMk b, ?_, ?_, fun {m} hm hn => ?_⟩
  · apply S.hom_ext
    change b ≫ u.hom = _
    rw [hu, ← Category.assoc, hb, sq.lift_fst]
  · apply S.hom_ext
    change b ≫ v.hom = _
    rw [hv, ← Category.assoc, hb, sq.lift_snd]
  · apply S.hom_ext
    apply (cancel_mono j).mp
    change m.hom ≫ j = b ≫ j
    rw [hb]
    apply sq.hom_ext
    · rw [sq.lift_fst, Category.assoc, ← hu]
      exact congrArg (fun a => a.hom) hm
    · rw [sq.lift_snd, Category.assoc, ← hv]
      exact congrArg (fun a => a.hom) hn

end

section

variable {X Y : AdicSpace.{0}} (m : Y ⟶ X)

local notation "S" h:max => ProEtale.analyticData X h
local notation "T" h:max => ProEtale.analyticData Y h

private theorem fibreStages (hX : X.IsLocallyNoetherianAnalytic)
    {A B D : (objects (S hX)).FullSubcategory} (f : A ⟶ D) (g : B ⟶ D) :
    letI := finiteLimits hX
    ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I)
      (F : Stages (pullback f.hom g.hom) I),
      ∀ {i j} (r : i ⟶ j), analyticFiniteEtale X (F.F.map r) := by
  let := finiteLimits hX
  have := analyticFiniteChange X hX
  obtain ⟨_, _, _, U, hU⟩ := Stages.of_mem (S hX) A.property
  obtain ⟨_, _, _, V, hV⟩ := Stages.of_mem (S hX) B.property
  obtain ⟨_, _, _, W, hW⟩ := Stages.of_mem (S hX) D.property
  obtain ⟨_, _, _, G, K, _, _, a, ha⟩ := U.align W f.hom
  obtain ⟨I, _, _, H, L, _, _, b, hb⟩ := V.align (W.reindex K) g.hom
  obtain ⟨F, p, q, _, _, hs⟩ := Stages.fibreStages (ha.reindex L) hb
  refine ⟨I, inferInstance, inferInstance, F, ?_⟩
  intro i j r
  exact finiteFibre (analyticFiniteEtale X) (fun hg hfg => analyticFiniteCancel X hg hfg)
    (hs i) (hs j) (hU (G.map (L.map r))).1 (hV (H.map r)).1 (hW (K.map (L.map r))).1
    (a.naturality (L.map r)) (b.naturality r) _ (p.naturality r) (q.naturality r)

private theorem changePullback (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic)
    {A B D : (objects (S hX)).FullSubcategory} (f : A ⟶ D) (g : B ⟶ D) :
    let F := proChange m hX hY
    ∃ (U : (objects (S hX)).FullSubcategory) (u : U ⟶ A) (v : U ⟶ B),
      IsPullback u v f g ∧ IsPullback (F.map u) (F.map v) (F.map f) (F.map g) := by
  have := finiteLimits hX
  have := finiteLimits hY
  have := baseChange_preservesFiniteLimits m hX hY
  obtain ⟨I, _, _, A', hA'⟩ := fibreStages hX f g
  obtain ⟨Z, j, hZ, hj, hu, hv⟩ := prune m A' hX hY hA'
  let U : (objects (S hX)).FullSubcategory := ⟨Z, hZ⟩
  let u : U ⟶ A := ObjectProperty.homMk (j ≫ pullback.fst _ _)
  let v : U ⟶ B := ObjectProperty.homMk (j ≫ pullback.snd _ _)
  let P := Pro.map (baseChange m hY)
  have mon : Mono (P.map j) := (Pro.map (baseChange m hY)).map_mono j
  have sq := IsPullback.of_hasPullback f.hom g.hom
  refine ⟨U, u, v, subPullback _ sq j hj rfl rfl hu, ?_⟩
  exact subPullback (objects (T hY)) (sq.map P) (P.map j) mon (P.map_comp j _) (P.map_comp j _) hv

end

section

private theorem flatFromSquares {C B : Type 1} [Category.{0} C] [Category.{0} B] (F : C ⥤ B)
    {T : C} (ht : IsTerminal T) (hs : IsTerminal (F.obj T))
    (sq : ∀ {A B D : C} (f : A ⟶ D) (g : B ⟶ D), ∃ (U : C) (u : U ⟶ A) (v : U ⟶ B),
      IsPullback u v f g ∧ IsPullback (F.map u) (F.map v) (F.map f) (F.map g)) :
    RepresentablyFlat F := by
  have := ht.hasTerminal
  have : ∀ {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) := by
    intro X Y Z f g
    obtain ⟨_, _, _, h, _⟩ := sq f g
    exact h.hasPullback
  have := hasPullbacks_of_hasLimit_cospan C
  have : PreservesLimitsOfShape WalkingCospan F := by
    apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
    intro X Y Z f g _
    exact sq f g
  have : PreservesLimit (Functor.empty.{0} C) F :=
    preservesLimit_of_preserves_limit_cone ht ((isLimitMapConeEmptyConeEquiv _ _).symm hs)
  have := preservesLimitsOfShape_pempty_of_preservesTerminal F
  have : HasFiniteLimits C := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have := preservesFiniteLimits_of_preservesTerminal_and_pullbacks F
  exact flat_of_preservesFiniteLimits F

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. Analytic base change is
representably flat on the site. Pruning is tested only against admissible
towers and does not identify the ambient pro-objects. -/
instance proChangeFlat {X Y : AdicSpace.{0}} (m : Y ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    RepresentablyFlat (proChange m hX hY) := by
  have := finiteLimits hX
  have := finiteLimits hY
  have := baseChange_preservesFiniteLimits m hX hY
  let t := baseIsTerminal hX
  let ht := IsTerminal.isTerminalObj (ν_X X hX) _ t
  let hs := IsTerminal.isTerminalObj (baseChange m hY ⋙ ν_X Y hY) _ t
  exact flatFromSquares _ ht (hs.ofIso ((νChange m hX hY).app _).symm)
    (fun f g => changePullback m hX hY f g)

end

end Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure
