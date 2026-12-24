module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Atlas

/-!
# Morphisms and comparison of analytic atlases

Maps are characterized by agreement with the scheme map on all matching
pairs of charts. This gives uniqueness and naturality independently of
the local choices needed for existence.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti CategoryTheory CategoryTheory.Limits TopologicalSpace
open PreAdicSpace

open AlgebraicGeometry (Scheme)

namespace Atlas

variable {Y Z W : Scheme.{0}} (D : Atlas Y) (E : Atlas Z) (F : Atlas W)

/-- An algebraic morphism carries the source charts locally into the target charts. -/
@[expose] def Covered (f : Y ⟶ Z) : Prop :=
  ∀ (i : D.I) (x : (D.U i).X), ∃ (j : E.I) (B : Test)
    (u : B.space.obj ⟶ (D.U i).X) (v : B.space.obj ⟶ (E.U j).X),
    IsOpenImmersion u ∧ x ∈ Set.range u.base ∧ (D.U i).Along (E.U j) f u v

/-- Compatibility on every pair of charts where the analytic map can be evaluated. -/
@[expose] def Over (f : Y ⟶ Z) (p : D.space ⟶ E.space) : Prop :=
  ∀ ⦃i : D.I⦄ ⦃j : E.I⦄ ⦃T : PreAdicSpace.{0}⦄, isAdic T →
    ∀ (a : T ⟶ (D.U i).X) (b : T ⟶ (E.U j).X),
      a ≫ D.incl i ≫ p.hom = b ≫ E.incl j → (D.U i).Along (E.U j) f a b

theorem over_id : D.Over D (𝟙 Y) (𝟙 D.space) := by
  intro i j T ht a b h
  rw [ObjectProperty.FullSubcategory.id_hom, Category.comp_id] at h
  exact D.match_of_eq ht h

variable {D E F} {f : Y ⟶ Z} {g : Z ⟶ W}

theorem Over.comp {p : D.space ⟶ E.space} {q : E.space ⟶ F.space}
    (hp : D.Over E f p) (hq : E.Over F g q) : D.Over F (f ≫ g) (p ≫ q) := by
  intro i k T ht a c h
  rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, ← Category.assoc] at h
  apply Patch.Along.localize
  intro x
  obtain ⟨j, hj⟩ := E.cover ((a ≫ D.incl i ≫ p.hom).base x)
  obtain ⟨B, u, b, hu, hx, he⟩ := Local.refineAt ht _ (E.incl j) hj
  refine ⟨_, u, hu, hx, Patch.Along.trans (hp B.space.property _ b ?_)
    (hq B.space.property b _ ?_)⟩
  · rw [Category.assoc]; exact he
  · rw [← Category.assoc, ← he, Category.assoc u c, ← h]
    simp only [Category.assoc]

theorem Over.unique {p q : D.space ⟶ E.space} (hp : D.Over E f p) (hq : D.Over E f q) :
    p = q := by
  apply ObjectProperty.hom_ext
  apply hom_ext_of_jointly_surjective D.space.property.isSheafy D.incl D.cover
  intro i
  apply hom_ext_of_forall_exists_isOpenImmersion (D.U i).adic.isSheafy
  intro x
  obtain ⟨j, hj⟩ := E.cover ((D.incl i ≫ p.hom).base x)
  obtain ⟨B, u, b, hu, ⟨y, hy⟩, he⟩ := Local.refineAt (D.U i).adic _ (E.incl j) hj
  obtain ⟨k, hk⟩ := E.cover ((u ≫ D.incl i ≫ q.hom).base y)
  obtain ⟨C, v, c, hv, ⟨z, hz⟩, hd⟩ := Local.refineAt B.space.property _ (E.incl k) hk
  have e₁ := (hp B.space.property u b he).pull C.space.property v
  have e₂ := hq C.space.property (v ≫ u) c (by rw [Category.assoc, hd])
  refine ⟨_, v ≫ u, inferInstance, ⟨z, by rw [comp_base_apply, hz, hy]⟩, ?_⟩
  rw [Category.assoc, Category.assoc v u, hd, he, ← Category.assoc]
  exact E.eq_of_match C.space.property (e₁.compare e₂)

theorem Covered.exists_over (h : D.Covered E f) : ∃ p, D.Over E f p := by
  choose j B u v hu hx he using h
  let I := Σ i : D.I, (D.U i).X.toTopCat
  let U (t : I) := (B t.1 t.2).space.obj
  let a (t : I) : U t ⟶ D.space.obj := u t.1 t.2 ≫ D.incl t.1
  let b (t : I) : U t ⟶ E.space.obj := v t.1 t.2 ≫ E.incl (j t.1 t.2)
  have ha (t : I) : IsOpenImmersion (a t) := by dsimp only [a, U]; infer_instance
  have cov (x : D.space.obj) : ∃ t : I, x ∈ Set.range (a t).base := by
    obtain ⟨i, y, rfl⟩ := D.cover x
    obtain ⟨z, hz⟩ := hx i y
    exact ⟨⟨i, y⟩, z, by dsimp only [a]; rw [comp_base_apply, hz]⟩
  have compat (t s : I) (T : PreAdicSpace.{0}) (ht : isAdic T)
      (l : T ⟶ U t) (r : T ⟶ U s) (e : l ≫ a t = r ≫ a s) : l ≫ b t = r ≫ b s := by
    dsimp only [a] at e
    rw [← Category.assoc, ← Category.assoc] at e
    have ee := D.match_of_eq ht e
    dsimp only [b]
    rw [← Category.assoc, ← Category.assoc]
    exact E.eq_of_match ht (((he t.1 t.2).pull ht l).compare
      (ee.left ((he s.1 s.2).pull ht r)))
  obtain ⟨p, hp⟩ := Local.glue D.space.property a b cov compat
  refine ⟨ObjectProperty.homMk p, ?_⟩
  intro i k T ht l r eq
  change l ≫ D.incl i ≫ p = r ≫ E.incl k at eq
  apply Patch.Along.localize
  intro x
  obtain ⟨t, ht'⟩ := cov ((l ≫ D.incl i).base x)
  obtain ⟨C, w, d, hw, hy, hd⟩ := Local.refineAt ht _ (a t) ht'
  have hs : w ≫ r ≫ E.incl k = d ≫ b t := by
    rw [← eq, ← Category.assoc l, ← Category.assoc, hd, Category.assoc, hp]
  dsimp only [a] at hd
  dsimp only [b] at hs
  rw [← Category.assoc, ← Category.assoc] at hd hs
  have e₁ := D.match_of_eq C.space.property hd
  have e₂ := E.match_of_eq C.space.property hs
  exact ⟨_, w, hw, hy, (e₁.left ((he t.1 t.2).pull C.space.property d)).right e₂.symm⟩

/-- The induced morphism on glued adic spaces. -/
def Covered.map (h : D.Covered E f) : D.space ⟶ E.space := h.exists_over.choose

theorem Covered.over (h : D.Covered E f) : D.Over E f h.map := h.exists_over.choose_spec

theorem Covered.map_comp (h : D.Covered E f) (k : E.Covered F g)
    (l : D.Covered F (f ≫ g)) : h.map ≫ k.map = l.map :=
  (h.over.comp k.over).unique l.over

theorem Covered.map_id (h : D.Covered D (𝟙 Y)) : h.map = 𝟙 _ :=
  h.over.unique D.over_id

/-- Mutually covering atlases over the same scheme give canonically
isomorphic adic spaces. -/
@[expose] def comparison {D' : Atlas Y} (h : D.Covered D' (𝟙 Y)) (k : D'.Covered D (𝟙 Y)) :
    D.space ≅ D'.space where
  hom := h.map
  inv := k.map
  hom_inv_id := by
    have he := h.over.comp k.over
    rw [Category.id_comp] at he
    exact he.unique D.over_id
  inv_hom_id := by
    have he := k.over.comp h.over
    rw [Category.id_comp] at he
    exact he.unique D'.over_id

/-- Naturality even when the affine covers have been chosen independently. -/
theorem comparison_natural {D' : Atlas Y} {E' : Atlas Z}
    (h : D.Covered D' (𝟙 Y)) (k : D'.Covered D (𝟙 Y))
    (h' : E.Covered E' (𝟙 Z)) (k' : E'.Covered E (𝟙 Z))
    (u : D.Covered E f) (v : D'.Covered E' f) :
    u.map ≫ (comparison h' k').hom = (comparison h k).hom ≫ v.map := by
  have e := u.over.comp h'.over
  have e' := h.over.comp v.over
  rw [Category.comp_id] at e
  rw [Category.id_comp] at e'
  exact e.unique e'

end Atlas

end Masullo.Foundations.PrismaticSite.Analytification
