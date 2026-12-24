module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Scheme

/-!
# Analytification preserves fibre products

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Test equalities locally
by maps from affinoids. The algebraic universal property then supplies
local lifts, and uniqueness glues these lifts over any adic space.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory CategoryTheory.Limits TauCeti PreAdicSpace
open Masullo.Foundations.PrismaticSite.Analytification
open AlgebraicGeometry (Scheme Spec)
open Huber ValuationSpectrum
open scoped NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Y Z W : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} {t : Y ⟶ Spec (CommRingCat.of K)}
  {r : Z ⟶ Spec (CommRingCat.of K)} {w : W ⟶ Spec (CommRingCat.of K)}

section Charts

variable (D : SchemeCover s) (E : SchemeCover t) (F : SchemeCover r)

/-- Analytification commutes with chart inclusions whenever the two
maps agree algebraically on test affinoids. -/
theorem map_of_along (f : X ⟶ Y) (hf : f ≫ t = s)
    {i : D.I} {j : E.I} {T : PreAdicSpace.{0}} (ht : isAdic T)
    {a : T ⟶ (D.atlas.U i).X} {b : T ⟶ (E.atlas.U j).X}
    (h : (D.atlas.U i).Along (E.atlas.U j) f a b) :
    a ≫ D.atlas.incl i ≫ (D.map E f hf).hom = b ≫ E.atlas.incl j := by
  apply hom_ext_of_forall_exists_isOpenImmersion ht.isSheafy
  intro x
  obtain ⟨k, hk⟩ := E.atlas.cover ((a ≫ D.atlas.incl i ≫ (D.map E f hf).hom).base x)
  obtain ⟨B, u, c, hu, hx, he⟩ := Local.refineAt ht _ (E.atlas.incl k) hk
  refine ⟨_, u, hu, hx, ?_⟩
  erw [he, ← Category.assoc]
  have hm := D.map_over E f hf B.space.property (u ≫ a) c (by erw [Category.assoc, he])
  exact E.atlas.eq_of_match B.space.property (hm.compare (h.pull B.space.property u))

private theorem local_equation (f : X ⟶ Z) (g : Y ⟶ Z) (hf : f ≫ r = s) (hg : g ≫ r = t)
    {i : D.I} {j : E.I} {T : PreAdicSpace.{0}} (ht : isAdic T)
    (a : T ⟶ (D.atlas.U i).X) (b : T ⟶ (E.atlas.U j).X)
    (h : a ≫ D.atlas.incl i ≫ (D.map F f hf).hom = b ≫ E.atlas.incl j ≫ (E.map F g hg).hom)
    (x : T) : ∃ (B : Test) (u : B.space.obj ⟶ T), IsOpenImmersion u ∧ x ∈ Set.range u.base ∧
      (D.atlas.U i).alg (u ≫ a) ≫ f = (E.atlas.U j).alg (u ≫ b) ≫ g := by
  obtain ⟨k, hk⟩ := F.atlas.cover ((a ≫ D.atlas.incl i ≫ (D.map F f hf).hom).base x)
  obtain ⟨B, u, c, hu, ⟨y, rfl⟩, he⟩ := Local.refineAt ht _ (F.atlas.incl k) hk
  have ha := D.map_over F f hf B.space.property (u ≫ a) c (by erw [Category.assoc, he])
  have hb := E.map_over F g hg B.space.property (u ≫ b) c (by erw [Category.assoc, ← h, he])
  obtain ⟨C, v, hv, ⟨z, rfl⟩, e⟩ := ha y
  obtain ⟨P, l, hl, ⟨z', hz⟩, d⟩ := hb.pull C.space.property v z
  refine ⟨P, l ≫ v ≫ u, inferInstance, ⟨z', by rw [comp_base_apply, hz, comp_base_apply]⟩, ?_⟩
  rw [Category.assoc, Category.assoc v, Category.assoc l _ b, Category.assoc v,
    Patch.res, Category.assoc, e, d, Patch.res, Patch.res, Patch.res]

private theorem refine_pair {T : PreAdicSpace.{0}} (ht : isAdic T)
    (a : T ⟶ D.space.obj) (b : T ⟶ E.space.obj) (x : T) :
    ∃ (i : D.I) (j : E.I) (B : Test) (u : B.space.obj ⟶ T)
      (v : B.space.obj ⟶ (D.atlas.U i).X) (l : B.space.obj ⟶ (E.atlas.U j).X),
      IsOpenImmersion u ∧ x ∈ Set.range u.base ∧
      u ≫ a = v ≫ D.atlas.incl i ∧ u ≫ b = l ≫ E.atlas.incl j := by
  obtain ⟨i, hi⟩ := D.atlas.cover (a.base x)
  obtain ⟨B, u, v, hu, ⟨y, rfl⟩, e⟩ := Local.refineAt ht _ (D.atlas.incl i) hi
  obtain ⟨j, hj⟩ := E.atlas.cover ((u ≫ b).base y)
  obtain ⟨C, l, d, hl, ⟨z, hz⟩, h⟩ := Local.refineAt B.space.property _ (E.atlas.incl j) hj
  exact ⟨i, j, C, l ≫ u, l ≫ v, d, inferInstance, ⟨z, by rw [comp_base_apply, hz]⟩,
    by erw [Category.assoc, e, Category.assoc]; rfl, by erw [Category.assoc, h]⟩

end Charts

section Lifting

local notation "η" => sp (Subring.subtype 𝒪[K])

variable (D : SchemeCover s)

private theorem local_lift {B : Test} (x : B.space.obj) (a : Spec (CommRingCat.of B.R) ⟶ X)
    (c : Pair.Hom (base K) B.pair) (ha : a ≫ s ≫ η = sp (c.toRingHom.comp (𝒪[K]).subtype)) :
    ∃ (i : D.I) (C : Test) (u : C.space ⟶ B.space)
      (f : C.space.obj ⟶ (D.U i).window.patch.X),
      IsOpenImmersion u.hom ∧ x ∈ Set.range u.hom.base ∧
      sp (Test.pull u).toRingHom ≫ a = (D.U i).window.patch.alg f := by
  let v := (B.valuations x).val
  let F := v.supp.ResidueField
  let ρ := algebraMap B.R F
  let b := sp ρ ≫ a
  obtain ⟨i, hi⟩ := D.cover (b (IsLocalRing.closedPoint F))
  have h : Set.range b ⊆ Set.range (D.U i).j := by
    rintro _ ⟨y, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint y).map b.continuous).mem_open
      (D.U i).j.isOpenEmbedding.isOpen_range hi
  obtain ⟨t, ht⟩ := AlgebraicGeometry.Spec.map_surjective
    (AlgebraicGeometry.IsOpenImmersion.lift (D.U i).j b h)
  have he : b = sp t.hom ≫ (D.U i).j :=
    ((congrArg (fun k => k ≫ (D.U i).j) ht).trans
      (AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ h)).symm
  exact ⟨i, (D.U i).window.near x a c ha ρ (ofValuation (residueFieldValuation v))
    (comap_algebraMap_residueField_ofValuation v) t.hom he (fun i => Fin.elim0 i)⟩

end Lifting

section Square

variable (D : SchemeCover s) (E : SchemeCover t) (F : SchemeCover r) (G : SchemeCover w)
  {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

private theorem joint (ha : a ≫ s = w) (hb : b ≫ t = w) (sq : IsPullback a b f g)
    {T : PreAdicSpace.{0}} (ht : isAdic T) (m n : T ⟶ G.space.obj)
    (h : m ≫ (G.map D a ha).hom = n ≫ (G.map D a ha).hom)
    (k : m ≫ (G.map E b hb).hom = n ≫ (G.map E b hb).hom) : m = n := by
  apply hom_ext_of_forall_exists_isOpenImmersion ht.isSheafy
  intro x
  obtain ⟨i, j, B, u, p, q, hu, ⟨y, rfl⟩, hp, hq⟩ := refine_pair G G ht m n x
  refine ⟨_, u, hu, ⟨y, rfl⟩, ?_⟩
  rw [hp, hq]
  apply G.atlas.eq_of_match B.space.property
  intro z
  obtain ⟨C, v, hv, ⟨l, rfl⟩, e⟩ := local_equation G G D a a ha ha B.space.property p q
    (by erw [← Category.assoc, ← hp, ← Category.assoc q, ← hq, Category.assoc, h, Category.assoc]; rfl) z
  obtain ⟨P, d, hd, ⟨l', hl⟩, e'⟩ := local_equation G G E b b hb hb C.space.property
    (v ≫ p) (v ≫ q) (by
      erw [Category.assoc, Category.assoc v q, ← Category.assoc p, ← hp, ← Category.assoc q,
        ← hq, Category.assoc u, k, Category.assoc u]) l
  refine ⟨P, d ≫ v, inferInstance, ⟨l', by rw [comp_base_apply, hl]⟩, ?_⟩
  rw [Category.comp_id, Category.assoc, Category.assoc]
  apply sq.hom_ext
  · rw [(G.atlas.U i).res d, (G.atlas.U j).res d, Category.assoc, e, Category.assoc]
  · exact e'

private theorem lift_fac (ha : a ≫ s = w) {T : PreAdicSpace.{0}} {B C P : Test}
    {i : D.I} {k : G.I} (u : B.space.obj ⟶ T) (v : C.space.obj ⟶ B.space.obj)
    (p : B.space.obj ⟶ (D.atlas.U i).X) (m : T ⟶ D.space.obj)
    (hp : u ≫ m = p ≫ D.atlas.incl i) (l : Spec (CommRingCat.of C.R) ⟶ W)
    (hl : l ≫ a = (D.atlas.U i).alg (v ≫ p)) (d : P.space ⟶ C.space)
    (z : P.space.obj ⟶ (G.atlas.U k).X)
    (hd : sp (Test.pull d).toRingHom ≫ l = (G.atlas.U k).alg z) :
    (z ≫ G.atlas.incl k) ≫ (G.map D a ha).hom = (d.hom ≫ v ≫ u) ≫ m := by
  have h : (G.atlas.U k).Along (D.atlas.U i) a z (d.hom ≫ v ≫ p) := by
    apply Patch.Along.of_eq
    rw [← hd, Category.assoc, hl]
    exact ((D.atlas.U i).res (B := C) (C := P) d.hom (v ≫ p)).symm
  refine (Category.assoc _ _ _).trans ((map_of_along G D a ha P.space.property h).trans ?_)
  simp only [Category.assoc, hp]
  rfl

private theorem lift_at (ha : a ≫ s = w) (hb : b ≫ t = w) (hf : f ≫ r = s) (hg : g ≫ r = t)
    (sq : IsPullback a b f g) {T : PreAdicSpace.{0}} (ht : isAdic T)
    (m : T ⟶ D.space.obj) (n : T ⟶ E.space.obj)
    (h : m ≫ (D.map F f hf).hom = n ≫ (E.map F g hg).hom) (x : T) :
    ∃ (B : Test) (u : B.space.obj ⟶ T) (l : B.space.obj ⟶ G.space.obj), IsOpenImmersion u ∧
      x ∈ Set.range u.base ∧ l ≫ (G.map D a ha).hom = u ≫ m ∧ l ≫ (G.map E b hb).hom = u ≫ n := by
  obtain ⟨i, j, B, u, p, q, hu, ⟨y, rfl⟩, hp, hq⟩ := refine_pair D E ht m n x
  obtain ⟨C, v, hv, ⟨z, rfl⟩, e⟩ := local_equation D E F f g hf hg B.space.property p q
    (by erw [← Category.assoc, ← hp, ← Category.assoc q, ← hq, Category.assoc, h, Category.assoc]; rfl) y
  let l := sq.lift _ _ e
  obtain ⟨c, hc⟩ := (D.U i).window.base_map (v ≫ p)
  have hl : l ≫ w ≫ sp (Subring.subtype 𝒪[K]) = sp (c.toRingHom.comp (𝒪[K]).subtype) := by
    rw [← ha, Category.assoc a, ← Category.assoc l, show l ≫ a = _ from sq.lift_fst _ _ e]
    exact hc
  obtain ⟨k, P, d, z', hd, ⟨z₀, hz⟩, hd'⟩ := local_lift G z l c hl
  refine ⟨P, d.hom ≫ v ≫ u, z' ≫ G.atlas.incl k, inferInstance,
    ⟨z₀, by rw [comp_base_apply, hz, comp_base_apply]⟩, ?_, ?_⟩
  · exact lift_fac D G ha u v p m hp l (sq.lift_fst _ _ e) d z' hd'
  · exact lift_fac E G hb u v q n hq l (sq.lift_snd _ _ e) d z' hd'

private theorem lift_exists (ha : a ≫ s = w) (hb : b ≫ t = w) (hf : f ≫ r = s) (hg : g ≫ r = t)
    (sq : IsPullback a b f g) {T : PreAdicSpace.{0}} (ht : isAdic T)
    (m : T ⟶ D.space.obj) (n : T ⟶ E.space.obj)
    (h : m ≫ (D.map F f hf).hom = n ≫ (E.map F g hg).hom) :
    ∃ l : T ⟶ G.space.obj, l ≫ (G.map D a ha).hom = m ∧ l ≫ (G.map E b hb).hom = n := by
  choose B u l hu hx hm hn using lift_at D E F G ha hb hf hg sq ht m n h
  have cov (x : T) : ∃ y : T, x ∈ Set.range (u y).base := ⟨x, hx x⟩
  have compat (i j : T) (S : PreAdicSpace.{0}) (hs : isAdic S)
      (p : S ⟶ (B i).space.obj) (q : S ⟶ (B j).space.obj) (e : p ≫ u i = q ≫ u j) :
      p ≫ l i = q ≫ l j := by
    apply joint D E G ha hb sq hs
    · rw [Category.assoc, Category.assoc, hm, hm, ← Category.assoc, e, Category.assoc]
    · rw [Category.assoc, Category.assoc, hn, hn, ← Category.assoc, e, Category.assoc]
  obtain ⟨r', hr⟩ := Local.glue ht u l cov compat
  refine ⟨r', hom_ext_of_jointly_surjective ht.isSheafy u cov fun i => ?_,
    hom_ext_of_jointly_surjective ht.isSheafy u cov fun i => ?_⟩
  · rw [← Category.assoc, hr, hm]
  · rw [← Category.assoc, hr, hn]

/-- Analytification of a pullback over the ground field is a pullback of adic spaces. -/
theorem map_isPullback (ha : a ≫ s = w) (hb : b ≫ t = w) (hf : f ≫ r = s) (hg : g ≫ r = t)
    (sq : IsPullback a b f g) :
    IsPullback (G.map D a ha) (G.map E b hb) (D.map F f hf) (E.map F g hg) := by
  have comm : G.map D a ha ≫ D.map F f hf = G.map E b hb ≫ E.map F g hg := by
    rw [SchemeCover.map_comp, SchemeCover.map_comp]
    congr 1
    exact sq.w
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ comm) ?_
  refine PullbackCone.isLimitAux' _ fun c => ?_
  have liftData := lift_exists D E F G ha hb hf hg sq c.pt.property c.fst.hom c.snd.hom
    (congrArg (fun x => x.hom) c.condition)
  let l := liftData.choose
  have hl := liftData.choose_spec.1
  have hr := liftData.choose_spec.2
  refine ⟨ObjectProperty.homMk l, ObjectProperty.hom_ext _ hl,
    ObjectProperty.hom_ext _ hr, fun {m} hm hn => ?_⟩
  apply ObjectProperty.hom_ext
  exact joint D E G ha hb sq c.pt.property m.hom l
    ((congrArg (fun x => x.hom) hm).trans hl.symm)
    ((congrArg (fun x => x.hom) hn).trans hr.symm)

end Square

/-- Realize a lift of the algebraic chart map over a point of a test. -/
theorem point_of_lift (D : SchemeCover s) (E : SchemeCover t)
    (f : X ⟶ Y) (hf : f ≫ t = s) {B : Test} (x : B.space.obj)
    {i : E.I} (a : B.space.obj ⟶ (E.atlas.U i).X)
    (l : Spec (CommRingCat.of B.R) ⟶ X) (hl : l ≫ f = (E.atlas.U i).alg a) :
    (a ≫ E.atlas.incl i).base x ∈ Set.range (D.map E f hf).hom.base := by
  obtain ⟨c, hc⟩ := (E.U i).window.base_map a
  have h : l ≫ s ≫ sp (Subring.subtype 𝒪[K]) = sp (c.toRingHom.comp (𝒪[K]).subtype) := by
    rw [← hf, Category.assoc f, ← Category.assoc l, hl]
    exact hc
  obtain ⟨j, C, d, z, _, ⟨y, hy⟩, hd⟩ := local_lift D x l c h
  have he : (D.atlas.U j).Along (E.atlas.U i) f z (d.hom ≫ a) := by
    apply Patch.Along.of_eq
    change (D.U j).window.patch.alg z ≫ f = _
    rw [← hd, Category.assoc, hl]
    exact ((E.atlas.U i).res (B := B) (C := C) d.hom a).symm
  have eq := map_of_along D E f hf C.space.property he
  refine ⟨(z ≫ D.atlas.incl j).base y, ?_⟩
  change ((z ≫ D.atlas.incl j) ≫ (D.map E f hf).hom).base y = _
  erw [Category.assoc, eq, Category.assoc, comp_base_apply, hy]
  rfl

end Masullo.Complete.BettiLattices.ProperBeta
