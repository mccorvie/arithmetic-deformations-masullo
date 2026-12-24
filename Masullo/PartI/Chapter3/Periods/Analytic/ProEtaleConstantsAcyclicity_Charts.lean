module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Compact
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Towers
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Cech
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Charts_Imports

/-!
# Charts for finite pro-étale covers

Paper: Scholze1, Lemma 3.16, p. 27. A chart is presented by a system
of ordinary charts. We require the members of the special covering families
to remain charts after base change to any chart.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity

open CategoryTheory CategoryTheory.Limits Opposite ProEtale

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)

local notation "D" => ObjectProperty.FullSubcategory (objects S)
local notation "H" => proPoints S
local notation "Pts" => ProEtale.points S

/-- Ordinary maps whose inverse images of charts are charts. -/
@[expose] def SmallMap (A : Set C) {Y X : C} (f : Y ⟶ X) : Prop :=
  ∀ ⦃Z W : C⦄ (p : Z ⟶ Y) (q : Z ⟶ W) (g : W ⟶ X), IsPullback p q f g → W ∈ A → Z ∈ A

/-- Conditions imposed on the ordinary étale site and its distinguished charts. -/
structure Charts (A : Set C) : Prop where
  laws : Rooted.Laws S.transition.op S.covering.op
  spectral : ∀ U ∈ A, SpectralSpace (S.space.obj U)
  maps {U V : C} (f : U ⟶ V) : U ∈ A → V ∈ A → IsSpectralMap (S.space.map f)
  opens {U V : C} (f : U ⟶ V) : IsOpenMap (S.space.map f)
  transition {U V : C} (f : U ⟶ V) : S.transition f → V ∈ A → U ∈ A
  cover (V : C) (x : (Pts).obj V) :
    ∃ (U : C) (f : U ⟶ V), U ∈ A ∧ Mono f ∧ x ∈ Set.range ((Pts).map f)
  refine {U V : C} (f : U ⟶ V) : V ∈ A → ∀ x : (Pts).obj U,
    ∃ (T : C) (d : T ⟶ U), SmallMap A (d ≫ f) ∧ x ∈ Set.range ((Pts).map d)

/-- A cofiltered presentation by ordinary charts with admissible transitions. -/
@[expose] def charts (A : Set C) : Set D :=
  {U | ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (B : Stages U.obj I),
    (∀ {i j} (r : i ⟶ j), S.transition (B.F.map r)) ∧ ∀ i, B.F.obj i ∈ A}

variable {A : Set C} {U V W : (objects S).FullSubcategory}

private theorem chart_of_iso (e : U ≅ V) (h : V ∈ charts S A) : U ∈ charts S A := by
  obtain ⟨I, _, _, B, hB, hb⟩ := h
  let i : U.obj ≅ V.obj := (objects S).ι.mapIso e
  have hi := IsLimit.extendIso (s := Cone.mk _ B.π) i.hom B.lim
  exact ⟨I, inferInstance, inferInstance, ⟨B.F, ((Cone.mk V.obj B.π).extend i.hom).π,
    hi⟩, hB, hb⟩

private def constantStages (Y : C) (I : Type) [SmallCategory I] [IsCofiltered I] :
    Stages ((constPro C).obj Y) I where
  F := (Functor.const I).obj Y
  π := (Functor.constComp I Y (constPro C)).inv
  lim := by
    have : CategoryTheory.IsConnected I := IsCofiltered.isConnected _
    refine IsLimit.ofIsoLimit
      ((IsLimit.postcomposeHomEquiv (Functor.constComp I Y (constPro C)).symm
        (constCone I ((constPro C).obj Y))).symm (isLimitConstCone I _)) ?_
    exact Cone.ext (Iso.refl _) (fun i => rfl)

/-- A constant tower on an ordinary chart is a chart on the pro-site. -/
theorem chart_constant (Y : C) (hy : Y ∈ A) : (ν S).obj Y ∈ charts S A :=
  ⟨Discrete PUnit, inferInstance, inferInstance, constantStages Y (Discrete PUnit),
    fun _ => S.transition.id_mem _, fun _ => hy⟩

private theorem extraction (G : Geometry S) (M : Charts S A) (hu : U ∈ charts S A)
    {Y : (H).obj U → D} (f : ∀ z, Y z ⟶ U) (he : ∀ z, IsProEtale S (f z).hom)
    (h : ∀ z, z ∈ Set.range ((H).map (f z))) :
    ∃ s : Finset ((H).obj U), ∀ x : (H).obj U, ∃ z ∈ s, x ∈ Set.range ((H).map (f z)) := by
  obtain ⟨I, _, _, B, _, hb⟩ := hu
  refine finite_subcover (X := B.F ⋙ S.space) (B.pointLimit S) (fun i => M.spectral _ (hb i))
    (fun r => M.maps _ (hb _) (hb _)) _ h ?_
  intro z
  obtain ⟨Y, T, d, b, e⟩ := image_at_stage S G M.laws (f z) (he z)
  obtain ⟨i, a, rfl⟩ := factor S B b
  refine ⟨i, (S.space.map a) ⁻¹' Set.range (S.space.map d),
    (M.opens d).isOpen_range.preimage (S.space.map a).hom.continuous, ?_⟩
  rw [e]
  ext x
  rw [Set.mem_preimage, project_map]
  rfl

/-- Covering sieves of a chart admit finite refinements. -/
theorem chart_qc (G : Geometry S) (M : Charts S A) (hu : U ∈ charts S A) :
    (ProEtaleSite S).IsQuasiCompactObject U := by
  intro E hE
  choose Y f hf he hs using (refinement S G.products _).mp hE
  obtain ⟨s, h⟩ := extraction S G M hu f he hs
  choose i a ha using fun z => (Sieve.mem_ofArrows_iff _ _ _).mp (hf z)
  let B : PreZeroHypercover.{1} U := ⟨ULift.{1} ↥s, fun z => Y z.down, fun z => f z.down⟩
  refine ⟨B, ⟨fun z => i z.down, fun z => a z.down, fun z => (ha z.down).symm⟩, ?_,
    Set.finite_range _⟩
  apply covers
  refine (family_iff S B.X B.f).mpr ⟨fun z => (arrows_iff S G.products.closure _).mpr
    (he z.down), fun x => ?_⟩
  obtain ⟨z, hz, hzx⟩ := h x
  exact ⟨⟨⟨z, hz⟩⟩, hzx⟩

section

private theorem chart_of_tower (G : Geometry S) (M : Charts S A) (f : V ⟶ U)
    (hf : FiniteEtaleTower S f.hom) (hu : U ∈ charts S A) : V ∈ charts S A := by
  obtain ⟨I, _, _, B, hB, hb⟩ := hu
  let i : I := Classical.choice IsCofiltered.nonempty
  obtain ⟨J, _, _, T, hT, ht⟩ := over_leg S G M.laws f hf B hB i
  refine ⟨J, inferInstance, inferInstance, T, hT, fun j => ?_⟩
  obtain ⟨d, hd, _⟩ := ht j
  exact M.transition d hd (hb i)

private theorem relative_aligned (G : Geometry S) {X Y : C} {I : Type} [SmallCategory I]
    [IsCofiltered I] (d : X ⟶ Y) (g : U ⟶ (ν S).obj Y)
    (p : W ⟶ (ν S).obj X) (q : W ⟶ U)
    (sq : IsPullback p.hom q.hom ((constPro C).map d) g.hom)
    (B : Stages U.obj I) (hB : ∀ {i j} (r : i ⟶ j), S.transition (B.F.map r))
    (b : B.F ⟶ (Functor.const I).obj Y)
    (hb : ∀ (i : I) {T : C} (l : T ⟶ X) (r : T ⟶ B.F.obj i),
      IsPullback l r d (b.app i) → T ∈ A)
    (he : B.Represents (constantStages Y I) g.hom b) : W ∈ charts S A := by
  let a := (Functor.const I).map d
  have ha : (constantStages X I).Represents (constantStages Y I) ((constPro C).map d) a := by
    intro i
    exact (Category.comp_id ((constPro C).map d)).trans (Category.id_comp _).symm
  obtain ⟨T, l, r, _, _, hs⟩ := Stages.fibreStages ha he
  let i : W.obj ≅ pullback ((constPro C).map d) g.hom := sq.isoPullback
  have hi := IsLimit.extendIso (s := Cone.mk _ T.π) i.hom T.lim
  refine ⟨I, inferInstance, inferInstance, ⟨T.F, ((Cone.mk _ T.π).extend i.hom).π, hi⟩, ?_,
    fun j => hb j _ _ (hs j)⟩
  have := G.products.closure.base
  intro j k u
  have hl : T.F.map u ≫ l.app k = l.app j :=
    (l.naturality u).trans (Category.comp_id _)
  have hr : B.F.map u ≫ b.app k = b.app j :=
    (b.naturality u).trans (Category.comp_id _)
  have H' : IsPullback (T.F.map u ≫ l.app k) (r.app j) d (B.F.map u ≫ b.app k) := by
    rw [hl, hr]
    exact hs j
  exact MorphismProperty.of_isPullback (H'.of_right (r.naturality u) (hs k)).flip (hB u)

private theorem chart_relative (G : Geometry S) {X Y : C} (d : X ⟶ Y) (hd : SmallMap A d)
    (g : U ⟶ (ν S).obj Y) (p : W ⟶ (ν S).obj X) (q : W ⟶ U)
    (sq : IsPullback p.hom q.hom ((constPro C).map d) g.hom)
    (hu : U ∈ charts S A) : W ∈ charts S A := by
  obtain ⟨I, _, _, B, hB, hb⟩ := hu
  obtain ⟨i, b, eb⟩ := factor S B g
  let a : (B.reindex (Over.forget i)).F ⟶ (Functor.const (Over i)).obj Y := {
    app j := B.F.map j.hom ≫ b
    naturality j k f := by
      change B.F.map f.left ≫ B.F.map k.hom ≫ b = (B.F.map j.hom ≫ b) ≫ 𝟙 _
      rw [← Category.assoc, ← Functor.map_comp, Over.w, Category.comp_id] }
  apply relative_aligned S G d g p q sq (B.reindex (Over.forget i))
    (fun u => hB u.left) a (fun j _ l r h => hd l r _ h (hb j.left))
  intro j
  have h : g = leg S B j.left ≫ (ν S).map (B.F.map j.hom ≫ b) := by
    rw [Functor.map_comp, ← Category.assoc, leg_comp, eb]
  exact (Category.comp_id _).trans (congrArg (fun k => (objects S).ι.map k) h)

/-- Restriction to a chart at one stage gives a presentation by charts. -/
theorem chart_at_leg (G : Geometry S) (M : Charts S A) {X : C}
    {I : Type} [SmallCategory I] [IsCofiltered I]
    (B : Stages U.obj I) (hB : ∀ {i j} (r : i ⟶ j), S.transition (B.F.map r))
    (i : I) (d : X ⟶ B.F.obj i) (hx : X ∈ A)
    (p : W ⟶ (ν S).obj X) (q : W ⟶ U)
    (sq : IsPullback p.hom q.hom ((constPro C).map d) (B.π.app i)) :
    W ∈ charts S A := by
  let a : (B.reindex (Over.forget i)).F ⟶ (Functor.const (Over i)).obj (B.F.obj i) := {
    app j := B.F.map j.hom
    naturality j k f := by
      change B.F.map f.left ≫ B.F.map k.hom = B.F.map j.hom ≫ 𝟙 _
      rw [← Functor.map_comp, Over.w, Category.comp_id] }
  refine relative_aligned S G d (leg S B i) p q sq (B.reindex (Over.forget i))
    (fun u => hB u.left) a ?_ ?_
  · have := G.products.closure.base
    intro j T l r h
    exact M.transition l (MorphismProperty.of_isPullback h.flip (hB j.hom)) hx
  · intro j
    exact (Category.comp_id _).trans ((Cone.mk U.obj B.π).w j.hom).symm

end

section

private def Nice (A : Set C) (f : V ⟶ U) : Prop :=
  IsProEtale S f.hom ∧ ∀ ⦃T Z : D⦄ (p : Z ⟶ V) (q : Z ⟶ T) (g : T ⟶ U),
    IsPullback p q f g → T ∈ charts S A → Z ∈ charts S A

private theorem nice_comp (G : Geometry S) (f : W ⟶ V) (g : V ⟶ U)
    (hf : Nice S A f) (hg : Nice S A g) : Nice S A (f ≫ g) := by
  refine ⟨(IsProEtale S).comp_mem _ _ hf.1 hg.1, ?_⟩
  intro T Z p q r h ht
  have := (covering_pullback S G g r hg.1).1
  have a := IsPullback.of_hasPullback g r
  exact hf.2 p _ _ (h.of_bot' a) (hg.2 _ _ _ a ht)

private theorem nice_tower (G : Geometry S) (M : Charts S A) (f : V ⟶ U)
    (hf : FiniteEtaleTower S f.hom) : Nice S A f := by
  have he : IsProEtale S f.hom := (isProEtale_iff S _).mpr
    ⟨_, _, 𝟙 _, hf, Tower.step_iso _ (𝟙 U.obj.unop), Category.comp_id _⟩
  refine ⟨he, ?_⟩
  intro T Z p q g sq ht
  have := (covering_pullback S G f g he).2
  apply chart_of_tower S G M q _ ht
  exact MorphismProperty.of_isPushout (P := Tower.blocks (Tower.step S.transition.op))
    (sq.map (objects S).ι).unop hf

private theorem nice_relative (G : Geometry S) {X Y : C} (d : X ⟶ Y) (hd : SmallMap A d)
    (g : U ⟶ (ν S).obj Y) (p : W ⟶ (ν S).obj X) (q : W ⟶ U)
    (sq : IsPullback p q ((ν S).map d) g) : Nice S A q := by
  have h := const_isProEtale S (G.etale d)
  have := (covering_pullback S G ((ν S).map d) g h).2
  have he := MorphismProperty.of_isPullback (P := IsProEtale S)
    (sq.map (objects S).ι) h
  refine ⟨he, ?_⟩
  intro T Z a b c k ht
  have := (covering_pullback S G q c he).2
  exact chart_relative S G d hd (c ≫ g) (a ≫ p) b
    ((k.map (objects S).ι).paste_horiz (sq.map (objects S).ι)) ht

private theorem nice_products (G : Geometry S) :
    ∀ (n : ℕ) (Y : Fin (n + 1) → Over U) [HasProduct Y],
      (∀ i, Nice S A (Y i).hom) → (∀ i, (Y i).left ∈ charts S A) → (∏ᶜ Y).left ∈ charts S A := by
  intro n
  induction n with
  | zero =>
    intro Y _ _ h0
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    apply chart_of_iso S ((Over.forget U).mapIso (productUniqueIso Y))
    exact h0 _
  | succ n ih =>
    intro Y _ h hY
    let Z := fun i : Fin (n + 1) => Y i.succ
    have : HasProduct Z := Stacks.Sites.hasProduct_over_fin n Z
      (fun i _ g => (covering_pullback S G _ g (h i.succ).1).1)
    let T := ∏ᶜ Z
    have := (covering_pullback S G _ T.hom (h 0).1).1
    have a := pullback.isLimit (Y 0).hom T.hom
    have b := extendFanIsLimit Y (productIsProduct Z) a.pullbackConeEquivBinaryFanFunctor
    apply chart_of_iso S ((Over.forget U).mapIso ((productIsProduct Y).conePointUniqueUpToIso b))
    exact (h 0).2 _ _ _ (IsPullback.of_hasPullback (Y 0).hom T.hom)
      (ih Z (fun i => h i.succ) (fun i => hY i.succ))

end

section

private theorem refine_step (G : Geometry S) (M : Charts S A)
    (hu : U ∈ charts S A) (f : V ⟶ U) (hf : Relative S.etale f.hom)
    (z : (H).obj V) :
    ∃ (T : D) (l : T ⟶ V), Nice S A (l ≫ f) ∧
      (H).map f z ∈ Set.range ((H).map (l ≫ f)) := by
  obtain ⟨I, _, _, B, _, hb⟩ := hu
  obtain ⟨X, Y, d, a, b, _, sq⟩ := (relative_iff _ _).mp hf
  let a' : V ⟶ (ν S).obj X := ObjectProperty.homMk a
  let b' : U ⟶ (ν S).obj Y := ObjectProperty.homMk b
  have w : a' ≫ (ν S).map d = f ≫ b' := (objects S).hom_ext sq.w
  obtain ⟨i, c, ec⟩ := factor S B b'
  let p := leg S B i
  have hx : (Pts).map d (project S a' z) =
      (Pts).map c (project S p ((H).map f z)) := by
    rw [← project_map, w, project_comp, ← ec, project_map]
  obtain ⟨v, _, hv⟩ := (G.lifts (IsPullback.of_hasPullback d c) _ _ hx).2
  obtain ⟨T, m, hm, t, ht⟩ := M.refine (pullback.snd d c) (hb i) v
  let u := m ≫ pullback.fst d c
  let r := m ≫ pullback.snd d c
  have he : IsProEtale S ((ν S).map r).hom := const_isProEtale S (G.etale r)
  obtain ⟨hp, hp'⟩ := covering_pullback S G ((ν S).map r) p he
  let j := pullback.fst ((ν S).map r) p
  let k := pullback.snd ((ν S).map r) p
  have hk : IsPullback j k ((ν S).map r) p := .of_hasPullback _ _
  have eq : (j ≫ (ν S).map u) ≫ (ν S).map d = k ≫ b' := by
    have h : u ≫ d = r ≫ c := by simp only [u, r, Category.assoc, pullback.condition]
    have hm' : (ν S).map u ≫ (ν S).map d = (ν S).map r ≫ (ν S).map c :=
      ((ν S).map_comp u d).symm.trans ((congrArg (ν S).map h).trans ((ν S).map_comp r c))
    rw [Category.assoc, hm', ← Category.assoc, hk.w, Category.assoc]
    exact congrArg (k ≫ ·) ec
  have sq' : IsPullback a' f ((ν S).map d) b' := IsPullback.of_map (objects S).ι w sq
  refine ⟨_, sq'.lift _ _ eq, ?_⟩
  rw [sq'.lift_snd]
  refine ⟨nice_relative S G r hm p j k hk, ?_⟩
  obtain ⟨t', ht'⟩ := (ConcreteCategory.bijective_of_isIso ((constantPoints S).hom.app T)).2 t
  have ht'' : (H).map ((ν S).map r) t' = (H).map p ((H).map f z) := by
    apply (ConcreteCategory.bijective_of_isIso ((constantPoints S).hom.app _)).1
    refine (ConcreteCategory.congr_hom ((constantPoints S).hom.naturality r) t').trans ?_
    change (Pts).map (m ≫ pullback.snd d c) ((constantPoints S).hom.app T t') = _
    rw [ht', Functor.map_comp, ConcreteCategory.comp_apply, ht]
    exact hv
  obtain ⟨x, _, hx'⟩ := lift_square S G (p := j) (q := k) (f := (ν S).map r) (g := p)
    (hk.map (objects S).ι) t' _ ht''
  exact ⟨x, hx'⟩

private theorem refine_one (G : Geometry S) (M : Charts S A)
    (hu : U ∈ charts S A) (f : V ⟶ U) (hf : IsProEtale S f.hom) (z : (H).obj V) :
    ∃ (T : D) (l : T ⟶ V), Nice S A (l ≫ f) ∧
      (H).map f z ∈ Set.range ((H).map (l ≫ f)) := by
  obtain ⟨Y, t, e, ht, he, eq⟩ := (isProEtale_iff S _).mp hf
  let Y' : D := ⟨Y, G.products.closure.mem S e (of_relative S he) U.property⟩
  let s : V ⟶ Y' := ObjectProperty.homMk t
  let r : Y' ⟶ U := ObjectProperty.homMk e
  have h : s ≫ r = f := (objects S).hom_ext eq
  obtain ⟨T, l, hl, x, hx⟩ := refine_step S G M hu r he ((H).map s z)
  obtain ⟨hp, hp'⟩ := covering_pullback S G s l (nice_tower S G M s ht).1
  let a := pullback.fst s l
  let b := pullback.snd s l
  have k : IsPullback a b s l := .of_hasPullback _ _
  have hb : FiniteEtaleTower S b.hom :=
    MorphismProperty.of_isPushout (P := Tower.blocks (Tower.step S.transition.op))
      (k.map (objects S).ι).unop ht
  refine ⟨_, a, ?_⟩
  rw [← h, ← Category.assoc, k.w, Category.assoc]
  obtain ⟨u, hu'⟩ := tower_onto S G M.laws b hb x
  refine ⟨nice_comp S G b _ (nice_tower S G M _ hb) hl, u, ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
    hu', ← Functor.map_comp]
  exact hx

end

/-- Paper: Scholze1, Lemma 3.16, p. 27. Cofinal finite coverings whose
members and iterated fibre products are again presented by ordinary charts. -/
theorem chart_basis (G : Geometry S) (M : Charts S A) : Basis S G (charts S A) where
  qc _ h := chart_qc S G M h
  refine U hu R hR := by
    have hr (x : (H).obj U) :
        ∃ (V : D) (f : V ⟶ U), R f ∧ Nice S A f ∧ x ∈ Set.range ((H).map f) := by
      obtain ⟨T, g, hg, he, z, rfl⟩ := (refinement S G.products R).mp hR x
      obtain ⟨V, l, hl, hx⟩ := refine_one S G M hu g he z
      exact ⟨_, _, R.downward_closed hg l, hl, hx⟩
    choose Y f hf hn hs using hr
    obtain ⟨s, h⟩ := extraction S G M hu f (fun x => (hn x).1) hs
    let E : PreZeroHypercover.{1} U := ⟨ULift.{1} ↥s, fun z => Y z.down, fun z => f z.down⟩
    have he (i : E.I₀) : Nice S A (E.f i) := hn i.down
    refine ⟨E, ?_, ⟨hu, inferInstanceAs (Finite (ULift.{1} ↥s)), fun i => (he i).1, ?_, ?_⟩, ?_⟩
    · apply covers
      refine (family_iff S E.X E.f).mpr ⟨fun i => (arrows_iff S G.products.closure _).mpr
        (he i).1, fun x => ?_⟩
      obtain ⟨z, hz, hzx⟩ := h x
      exact ⟨⟨⟨z, hz⟩⟩, hzx⟩
    · intro i
      exact (he i).2 (𝟙 (E.X i)) (E.f i) (𝟙 U) IsPullback.of_id_fst hu
    · have := hasProducts S E G (fun i => (he i).1)
      exact fun n t => nice_products S G n _ (fun a => he (t a))
        (fun a => (he (t a)).2 (𝟙 _) _ (𝟙 _) IsPullback.of_id_fst hu)
    · intro V g hg
      obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
      exact R.downward_closed (hf i.down) a

/-- For a relatively open subobject of a chart one can choose covering
maps whose nonempty finite products are charts. Finiteness of the
subcover will follow from compactness of the image. -/
theorem refine_mono (G : Geometry S) (M : Charts S A) (f : U ⟶ V) [Mono f]
    (hf : IsProEtale S f.hom) (hv : V ∈ charts S A) :
    ∃ (Y : (H).obj U → D) (g : ∀ i, Y i ⟶ U),
      (∀ i, (H).map f i ∈ Set.range ((H).map (g i ≫ f))) ∧
      (∀ i, IsProEtale S (g i).hom) ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → (H).obj U)
        [HasProduct (fun i => Over.mk (g (t i)))],
        (∏ᶜ fun i => Over.mk (g (t i))).left ∈ charts S A := by
  choose Y g hn hs using fun z => refine_one S G M hv f hf z
  have he (i) : Nice S A (g i) := by
    have sq : IsPullback (𝟙 (Y i)) (g i) (g i ≫ f) f :=
      IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
    have := (covering_pullback S G (g i ≫ f) f (hn i).1).2
    exact ⟨MorphismProperty.of_isPullback (P := IsProEtale S) (sq.map (objects S).ι) (hn i).1,
      fun _ _ p q a h ht => (hn i).2 p q (a ≫ f) (h.comp_monoTC f) ht⟩
  refine ⟨Y, g, hs, fun i => (he i).1, ?_⟩
  intro n t _
  exact nice_products S G n _ (fun i => he (t i))
    (fun i => (hn (t i)).2 (𝟙 _) _ (𝟙 V) IsPullback.of_id_fst hv)

end Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
