module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Functions
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Pullback

/-!
# Morphisms to an analytification and morphisms of schemes

Paper: Complete Theorem I.3.5.3.2, p. 103. Let `X` be a scheme over a complete field with its
analytification. A morphism from an adic space `V` to the analytification and a morphism from the
spectrum of the functions on `V` to `X` agree if they do so on an affinoid covering of `V`. We
prove functoriality, local existence and local uniqueness. A morphism from the spectrum of a
complete sheafy pair to `X` over the field gives a unique morphism from its adic spectrum to the
analytification of `X`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber
  TauCeti.ValuationSpectrum
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec)
open PreAdicSpace
open scoped NormedField Valued

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

section Evaluation
variable {B C : Test} {V W : AdicSpace.{0}}

/-- The morphism from the spectrum of a ring to the spectrum of the functions on a space given by
a morphism from the adic spectrum. -/
def evalAt (b : B.space ⟶ V) :
    Spec (CommRingCat.of B.R) ⟶ Spec (globalFunctions.obj (op V)) :=
  Spec.map (globalFunctions.map b.op ≫ (testFunctions B).hom)

theorem evalAt_map (b : B.space ⟶ V) (f : V ⟶ W) :
    evalAt b ≫ Spec.map (globalFunctions.map f.op) = evalAt (b ≫ f) := by
  refine (AlgebraicGeometry.Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (globalFunctions.map_comp f.op b.op).symm)

theorem pull_evalAt (a : C.space ⟶ B.space) (b : B.space ⟶ V) :
    sp ρ(a) ≫ evalAt b = evalAt (a ≫ b) := by
  refine (AlgebraicGeometry.Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (testFunctions_naturality a).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (globalFunctions.map_comp b.op a.op).symm)

theorem evalAt_functions (a : C.space ⟶ B.space) :
    evalAt a ≫ Spec.map (testFunctions B).inv = sp ρ(a) := by
  refine (AlgebraicGeometry.Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  rw [testFunctions_naturality, Iso.inv_hom_id_assoc]

instance evalAt_isIso (B : Test) : IsIso (evalAt (𝟙 B.space)) := by
  have h : evalAt (𝟙 B.space) = Spec.map (testFunctions B).hom := by
    refine congrArg Spec.map ((congrArg (· ≫ _) (globalFunctions.map_id _)).trans
      (Category.id_comp _))
  rw [h]
  infer_instance

end Evaluation

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Y : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} {t : Y ⟶ Spec (CommRingCat.of K)}
  (D : SchemeCover s) (E : SchemeCover t) {V W : AdicSpace.{0}}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A morphism to the analytification of `X` agrees
with a morphism from the spectrum of the functions to `X` if they give the same morphism to `X`
near each point. -/
@[expose] def Agrees (m : V ⟶ D.space) (l : Spec (globalFunctions.obj (op V)) ⟶ X) : Prop :=
  ∀ x : V.obj, ∃ (B : Test) (b : B.space ⟶ V) (i : D.I) (a : B.space.obj ⟶ (D.atlas.U i).X),
    IsOpenImmersion b.hom ∧ x ∈ Set.range b.hom.base ∧
      b.hom ≫ m.hom = a ≫ D.atlas.incl i ∧ evalAt b ≫ l = (D.atlas.U i).alg a

private theorem refine {B : Test} (f : V ⟶ W) (b : B.space ⟶ W) [IsOpenImmersion b.hom]
    {x : V.obj} (hx : f.hom.base x ∈ Set.range b.hom.base) :
    ∃ (C : Test) (u : C.space ⟶ V) (v : C.space ⟶ B.space), IsOpenImmersion u.hom ∧
      x ∈ Set.range u.hom.base ∧ u ≫ f = v ≫ b := by
  obtain ⟨C, u, v, hu, h, e⟩ := Local.refineAt V.property f.hom b.hom hx
  exact ⟨C, ObjectProperty.homMk u, ObjectProperty.homMk v, hu, h, ObjectProperty.hom_ext _ e⟩

private theorem alg_res {i : D.I} {B C : Test} (u : C.space ⟶ B.space)
    (a : B.space.obj ⟶ (D.atlas.U i).X) :
    (D.atlas.U i).alg (u.hom ≫ a) = sp ρ(u) ≫ (D.atlas.U i).alg a :=
  (D.atlas.U i).res u.hom a

variable {D E}

namespace Agrees

theorem pull {m : V ⟶ D.space} {l : Spec (globalFunctions.obj (op V)) ⟶ X} (h : Agrees D m l)
    (f : W ⟶ V) : Agrees D (f ≫ m) (Spec.map (globalFunctions.map f.op) ≫ l) := by
  intro x
  obtain ⟨B, b, i, a, hb, hx, e, he⟩ := h (f.hom.base x)
  obtain ⟨C, u, v, hu, hx', e'⟩ := refine f b hx
  refine ⟨C, u, i, v.hom ≫ a, hu, hx', ?_, ?_⟩
  · have := congrArg (fun k ↦ k.hom ≫ m.hom) e'
    refine (Category.assoc _ _ _).symm.trans (this.trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (v.hom ≫ ·) e).trans ?_)
    exact (Category.assoc _ _ _).symm
  · rw [alg_res, ← he, ← Category.assoc, ← Category.assoc, evalAt_map, pull_evalAt, e']

theorem post {m : V ⟶ D.space} {l : Spec (globalFunctions.obj (op V)) ⟶ X} (h : Agrees D m l)
    (f : X ⟶ Y) (hf : f ≫ t = s) : Agrees E (m ≫ D.map E f hf) (l ≫ f) := by
  intro x
  obtain ⟨B, b, i, a, hb, ⟨y, rfl⟩, e, he⟩ := h x
  obtain ⟨j, hj⟩ := E.atlas.cover ((a ≫ D.atlas.incl i ≫ (D.map E f hf).hom).base y)
  obtain ⟨C, u, c, hu, ⟨z, rfl⟩, e'⟩ := Local.refineAt B.space.property _ (E.atlas.incl j) hj
  obtain ⟨P, w, hw, ⟨o, rfl⟩, hd⟩ := D.map_over E f hf C.space.property (u ≫ a) c
    (by erw [Category.assoc, e']) z
  let u' : C.space ⟶ B.space := ObjectProperty.homMk u
  let w' : P.space ⟶ C.space := ObjectProperty.homMk w
  refine ⟨P, w' ≫ u' ≫ b, j, w ≫ c, ?_, ⟨o, ?_⟩, ?_, ?_⟩
  · change IsOpenImmersion (w ≫ u ≫ b.hom)
    infer_instance
  · change (w ≫ u ≫ b.hom).base o = _
    rw [comp_base_apply, comp_base_apply]
  · change (w ≫ u ≫ b.hom) ≫ m.hom ≫ (D.map E f hf).hom = _
    rw [Category.assoc, Category.assoc, ← Category.assoc b.hom, e, Category.assoc w c]
    exact congrArg (w ≫ ·) ((congrArg (u ≫ ·) (Category.assoc _ _ _)).trans e')
  · rw [← hd, ← Category.assoc, ← pull_evalAt, ← pull_evalAt]
    have h₁ : (D.atlas.U i).alg (w ≫ u ≫ a) = sp ρ(w') ≫ sp ρ(u') ≫ (D.atlas.U i).alg a :=
      (alg_res D w' (u ≫ a)).trans (congrArg (_ ≫ ·) (alg_res D u' a))
    rw [h₁, ← he]
    simp only [Category.assoc]

/-- Two morphisms of schemes which agree with the same morphism of adic spaces are equal on an
affinoid neighbourhood of each point. -/
theorem unique {m : V ⟶ D.space} {l l' : Spec (globalFunctions.obj (op V)) ⟶ X}
    (h : Agrees D m l) (h' : Agrees D m l') (x : V.obj) :
    ∃ (B : Test) (b : B.space ⟶ V), IsOpenImmersion b.hom ∧ x ∈ Set.range b.hom.base ∧
      Spec.map (globalFunctions.map b.op) ≫ l = Spec.map (globalFunctions.map b.op) ≫ l' := by
  obtain ⟨B, b, i, a, hb, hx, e, he⟩ := h x
  obtain ⟨B', b', i', a', hb', hx', e', he'⟩ := h' x
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨C, u, v, hu, ⟨z, rfl⟩, hc⟩ := refine b b' hx'
  have hm : (u.hom ≫ a) ≫ D.atlas.incl i = (v.hom ≫ a') ≫ D.atlas.incl i' := by
    rw [Category.assoc, Category.assoc, ← e, ← e']
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k ↦ k.hom ≫ m.hom) hc).trans (Category.assoc _ _ _))
  obtain ⟨P, w, hw, ⟨o, rfl⟩, hd⟩ := D.atlas.match_of_eq C.space.property hm z
  let w' : P.space ⟶ C.space := ObjectProperty.homMk w
  refine ⟨P, w' ≫ u ≫ b, ?_, ⟨o, ?_⟩, ?_⟩
  · change IsOpenImmersion (w ≫ u.hom ≫ b.hom)
    infer_instance
  · change (w ≫ u.hom ≫ b.hom).base o = _
    rw [comp_base_apply, comp_base_apply]
  · rw [← cancel_epi (evalAt (𝟙 P.space)), ← Category.assoc (evalAt _),
      ← Category.assoc (evalAt _), evalAt_map, Category.id_comp]
    have h₁ : evalAt (w' ≫ u ≫ b) ≫ l = (D.atlas.U i).alg (w ≫ u.hom ≫ a) := by
      refine Eq.trans ?_ ((alg_res D w' (u.hom ≫ a)).trans
        (congrArg (_ ≫ ·) (alg_res D u a))).symm
      rw [← he, ← pull_evalAt, ← pull_evalAt, Category.assoc, Category.assoc]
    have h₂ : evalAt (w' ≫ u ≫ b) ≫ l' = (D.atlas.U i').alg (w ≫ v.hom ≫ a') := by
      refine Eq.trans ?_ ((alg_res D w' (v.hom ≫ a')).trans
        (congrArg (_ ≫ ·) (alg_res D v a'))).symm
      rw [← he', hc, ← pull_evalAt, ← pull_evalAt, Category.assoc, Category.assoc]
    rw [h₁, h₂]
    exact (Category.comp_id _).symm.trans hd

/-- Two morphisms of adic spaces which agree with the same morphism of schemes are equal. -/
theorem eq {m m' : V ⟶ D.space} {l : Spec (globalFunctions.obj (op V)) ⟶ X}
    (h : Agrees D m l) (h' : Agrees D m' l) : m = m' := by
  apply ObjectProperty.hom_ext
  apply hom_ext_of_forall_exists_isOpenImmersion V.property.isSheafy
  intro x
  obtain ⟨B, b, i, a, hb, ⟨y, rfl⟩, e, he⟩ := h x
  obtain ⟨B', b', i', a', hb', hx', e', he'⟩ := h' (b.hom.base y)
  obtain ⟨C, u, v, hu, ⟨z, rfl⟩, hc⟩ := refine b b' hx'
  refine ⟨_, u.hom ≫ b.hom, inferInstance, ⟨z, by rw [comp_base_apply]⟩, ?_⟩
  have h₁ : (u.hom ≫ b.hom) ≫ m'.hom = (v.hom ≫ b'.hom) ≫ m'.hom :=
    congrArg (fun k ↦ k.hom ≫ m'.hom) hc
  rw [h₁, Category.assoc, Category.assoc, e, e']
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  apply D.atlas.eq_of_match C.space.property
  apply Patch.Along.of_eq
  rw [Category.comp_id, alg_res, alg_res, ← he, ← he', ← Category.assoc, ← Category.assoc,
    pull_evalAt, pull_evalAt, hc]

end Agrees

variable (D)

/-- Near each point every morphism to the analytification agrees with a morphism of schemes. -/
theorem agrees_exists (m : V ⟶ D.space) (x : V.obj) :
    ∃ (B : Test) (b : B.space ⟶ V) (l : Spec (globalFunctions.obj (op B.space)) ⟶ X),
      IsOpenImmersion b.hom ∧ x ∈ Set.range b.hom.base ∧ Agrees D (b ≫ m) l := by
  obtain ⟨i, hi⟩ := D.atlas.cover (m.hom.base x)
  have := D.atlas.incl_open i
  obtain ⟨B, b, a, hb, hx, e⟩ := Local.refineAt V.property _ (D.atlas.incl i) hi
  refine ⟨B, ObjectProperty.homMk b, inv (evalAt (𝟙 B.space)) ≫ (D.atlas.U i).alg a, hb, hx,
    fun y ↦ ⟨B, 𝟙 _, i, a, inferInstanceAs (IsOpenImmersion (𝟙 B.space.obj)), ⟨y, rfl⟩, ?_, ?_⟩⟩
  · exact (Category.id_comp _).trans e
  · rw [IsIso.hom_inv_id_assoc]

section Chart
variable {B : Test} (a : Spec (CommRingCat.of B.R) ⟶ X)

private theorem chart_local (c : Pair.Hom (base K) B.pair) (ha : a ≫ s = sp c.toRingHom)
    (x : B.space.obj) :
    ∃ (i : D.I) (C : Test) (u : C.space ⟶ B.space) (f : C.space.obj ⟶ (D.atlas.U i).X),
      IsOpenImmersion u.hom ∧ x ∈ Set.range u.hom.base ∧
      sp ρ(u) ≫ a = (D.atlas.U i).alg f := by
  let v := (B.valuations x).val
  let F := v.supp.ResidueField
  let r := algebraMap B.R F
  let b := sp r ≫ a
  obtain ⟨i, hi⟩ := D.cover (b (IsLocalRing.closedPoint F))
  have h : Set.range b ⊆ Set.range (D.U i).j := by
    rintro _ ⟨y, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint y).map b.continuous).mem_open
      (D.U i).j.isOpenEmbedding.isOpen_range hi
  obtain ⟨w, hw⟩ := AlgebraicGeometry.Spec.map_surjective
    (AlgebraicGeometry.IsOpenImmersion.lift (D.U i).j b h)
  have he : b = sp w.hom ≫ (D.U i).j :=
    ((congrArg (fun k => k ≫ (D.U i).j) hw).trans
      (AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ h)).symm
  have hs : a ≫ s ≫ sp (Subring.subtype 𝒪[K]) = sp (c.toRingHom.comp (𝒪[K]).subtype) := by
    rw [← Category.assoc, ha, ← sp_comp]
  exact ⟨i, (D.U i).window.near x a c hs r (ofValuation (residueFieldValuation v))
    (comap_algebraMap_residueField_ofValuation v) w.hom he (fun i => Fin.elim0 i)⟩

private theorem chart_exists (c : Pair.Hom (base K) B.pair) (ha : a ≫ s = sp c.toRingHom) :
    ∃ q : B.space ⟶ D.space, Agrees D q (Spec.map (testFunctions B).inv ≫ a) := by
  choose i C u f hu hx he using chart_local D a c ha
  have (x : B.space.obj) : IsOpenImmersion (u x).hom := hu x
  obtain ⟨q, hq⟩ := Local.glue B.space.property (fun x ↦ (u x).hom)
    (fun x ↦ f x ≫ D.atlas.incl (i x)) (fun x ↦ ⟨x, hx x⟩) (by
      intro x y T hT k l h
      rw [← Category.assoc, ← Category.assoc]
      apply D.atlas.eq_of_match hT
      intro z
      obtain ⟨P, w, hw, hz, _⟩ := Local.near hT isOpen_univ (Set.mem_univ z)
      refine ⟨P, w, hw, hz, ?_⟩
      let k' : P.space ⟶ (C x).space := ObjectProperty.homMk (w ≫ k)
      let l' : P.space ⟶ (C y).space := ObjectProperty.homMk (w ≫ l)
      have h' : k' ≫ u x = l' ≫ u y := ObjectProperty.hom_ext _ (by
        change (w ≫ k) ≫ (u x).hom = (w ≫ l) ≫ (u y).hom
        rw [Category.assoc, h, Category.assoc])
      rw [Category.comp_id, ← Category.assoc, ← Category.assoc]
      refine (alg_res D k' (f x)).trans (Eq.trans ?_ (alg_res D l' (f y)).symm)
      rw [← he, ← he, ← Category.assoc, ← Category.assoc, ← sp_comp, ← sp_comp,
        ← Pair.Hom.toRingHom_comp, ← Pair.Hom.toRingHom_comp, ← Test.pull_comp,
        ← Test.pull_comp, h'])
  refine ⟨ObjectProperty.homMk q, fun x ↦ ⟨C x, u x, i x, f x, hu x, hx x, hq x, ?_⟩⟩
  rw [← Category.assoc, evalAt_functions, he]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The morphism from the adic spectrum of a pair to
the analytification of `X` given by a morphism from the spectrum of its ring to `X`. -/
def analyticChart (h : ∃ c : Pair.Hom (base K) B.pair, a ≫ s = sp c.toRingHom) :
    B.space ⟶ D.space :=
  (chart_exists D a h.choose h.choose_spec).choose

/-- The morphism of adic spaces agrees with the given morphism of schemes. -/
theorem analyticChart_agrees (h : ∃ c : Pair.Hom (base K) B.pair, a ≫ s = sp c.toRingHom) :
    Agrees D (analyticChart D a h) (Spec.map (testFunctions B).inv ≫ a) :=
  (chart_exists D a h.choose h.choose_spec).choose_spec

theorem analyticChart_unique (h : ∃ c : Pair.Hom (base K) B.pair, a ≫ s = sp c.toRingHom)
    {q : B.space ⟶ D.space} (hq : Agrees D q (Spec.map (testFunctions B).inv ≫ a)) :
    q = analyticChart D a h :=
  hq.eq (analyticChart_agrees D a h)

theorem bounded_comp (h : ∃ c : Pair.Hom (base K) B.pair, a ≫ s = sp c.toRingHom)
    (f : X ⟶ Y) (hf : f ≫ t = s) :
    ∃ c : Pair.Hom (base K) B.pair, (a ≫ f) ≫ t = sp c.toRingHom := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [Category.assoc, hf, hc]⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The morphism to the analytification is natural for
morphisms of schemes over the field. -/
theorem analyticChart_comp (h : ∃ c : Pair.Hom (base K) B.pair, a ≫ s = sp c.toRingHom)
    (f : X ⟶ Y) (hf : f ≫ t = s) :
    analyticChart D a h ≫ D.map E f hf = analyticChart E (a ≫ f) (bounded_comp a h f hf) := by
  apply analyticChart_unique
  rw [← Category.assoc]
  exact (analyticChart_agrees D a h).post f hf

end Chart

end Masullo.Complete.BettiLattices.FormalGluing
