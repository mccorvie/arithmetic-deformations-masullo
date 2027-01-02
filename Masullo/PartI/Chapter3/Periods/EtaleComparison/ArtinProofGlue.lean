module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofGerms
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofBundle

/-!
# Gluing families of lifts after a finite covering
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite TopologicalSpace EtaleToClassicalSite
open Stacks.Cohomology.FreeYonedaUnivLE
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Loc(" T ")" => localHomeo.Over ⊤ T
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {T : TopCat.{0}} {U V W : Loc(T)}
local notation "K" => localTopology T
variable {E F : Sheaf (localTopology T) Ab₁}

section
private theorem glue_lifts (g : E ⟶ F) (s : F.obj.obj (op U))
    (P : ∀ V : Loc(T), (V ⟶ U) → E.obj.obj (op V) → Prop)
    (hc : ∀ x : U.left, ∃ (V : Loc(T)) (f : V ⟶ U) (a : E.obj.obj (op V)),
      P V f a ∧ x ∈ Set.range f.left)
    (hr : ∀ {V W : Loc(T)} (f : V ⟶ U) (k : W ⟶ V) a, P V f a →
      P W (k ≫ f) (E.obj.map k.op a))
    (hu : ∀ {V : Loc(T)} (f : V ⟶ U) a b, P V f a → P V f b → a = b)
    (hl : ∀ {V : Loc(T)} (f : V ⟶ U) a, P V f a → g.hom.app _ a = F.obj.map f.op s) :
    ∃ a : E.obj.obj (op U), g.hom.app _ a = s := by
  let S : Sieve U := {
    arrows V f := ∃ a, P V f a
    downward_closed := by
      rintro V W f ⟨a, ha⟩ k
      exact ⟨_, hr _ _ _ ha⟩ }
  have hS : S ∈ (K) U := by
    intro x
    obtain ⟨V, f, a, h, hx⟩ := hc x
    exact ⟨V, f, ⟨a, h⟩, hx⟩
  have sheaf (G : Sheaf K Ab₁) : Presieve.IsSheaf K (G.obj ⋙ forget Ab₁) := by
    rw [← isSheaf_iff_isSheaf_of_type]
    exact ((sheafCompose K (forget Ab₁)).obj G).property
  let u : Presieve.FamilyOfElements (E.obj ⋙ forget Ab₁) S.arrows :=
    fun {V} f hf => Classical.choose (show ∃ a, P V f a from hf)
  have h (V : Loc(T)) (f : V ⟶ U) (hf : S f) : P V f (u f hf) :=
    Classical.choose_spec (show ∃ a, P V f a from hf)
  have compat : u.Compatible := by
    intro V W Z k l f m hf hm e
    apply hu (k ≫ f) _ _ (hr f k _ (h V f hf))
    rw [e]
    exact hr m l _ (h W m hm)
  let a := (sheaf E S hS).amalgamate u compat
  refine ⟨a, ((sheaf F).isSeparated S hS).ext ?_⟩
  intro V f hf
  have ha : E.obj.map f.op a = u f hf := (sheaf E S hS).valid_glue compat f hf
  exact (ConcreteCategory.congr_hom (g.hom.naturality f.op) a).symm.trans
    (ha.symm ▸ hl f _ (h V f hf))
end

section
variable {ι A : Type*} (g : E ⟶ F) (s : F.obj.obj (op U)) (O : ι → Opens U.left)
    (a : ∀ i, A → E.obj.obj (op (part U (O i))))

/-- Compatible coordinates on a chart over the original one give a
single section lifting the pullback of the prescribed section. -/
theorem lift_of_coordinates
    (ho : ∀ x, ∃ i, x ∈ O i)
    (ha : ∀ i b, g.hom.app _ (a i b) = F.obj.map (inc U (O i)).op s)
    (p : V ⟶ U) (b : ι → V.left → A)
    (hb : ∀ i c, IsOpen {y | p.left y ∈ O i ∧ b i y = c})
    (he : ∀ i j y, p.left y ∈ O i → p.left y ∈ O j →
      Agree E (inc U (O i)) (inc U (O j)) (a i (b i y)) (a j (b j y)) (p.left y)) :
    ∃ t : E.obj.obj (op V), g.hom.app _ t = F.obj.map p.op s := by
  let P (W : Loc(T)) (f : W ⟶ V) (t : E.obj.obj (op W)) : Prop :=
    ∃ (i : ι) (c : A) (r : W ⟶ part U (O i)), r ≫ inc U (O i) = f ≫ p ∧
      (∀ w, b i (f.left w) = c) ∧ E.obj.map r.op (a i c) = t
  apply glue_lifts g _ P
  · intro y
    obtain ⟨i, hi⟩ := ho (p.left y)
    let D : Opens V.left := ⟨_, hb i (b i y)⟩
    obtain ⟨r, hr⟩ := fac_inc (inc V D ≫ p) (O i) (fun w => w.property.1)
    exact ⟨_, inc V D, _, ⟨i, b i y, r, hr, fun w => w.property.2, rfl⟩,
      ⟨y, hi, rfl⟩, rfl⟩
  · rintro W Z f k _ ⟨i, c, r, hr, h, rfl⟩
    exact ⟨i, c, k ≫ r, by rw [Category.assoc, hr, Category.assoc], fun z => h (k.left z),
      by rw [op_comp, E.obj.map_comp, ConcreteCategory.comp_apply]⟩
  · rintro W f _ _ ⟨i, c, r, hr, h, rfl⟩ ⟨j, d, t, ht, h₁, rfl⟩
    apply eq_of_agree (inc_injective _) (inc_injective _) r t (hr.trans ht.symm)
    intro w
    have hi : (f ≫ p).left w ∈ O i := by rw [← hr]; exact (r.left w).property
    have hj : (f ≫ p).left w ∈ O j := by rw [← ht]; exact (t.left w).property
    rw [hr, ← h w, ← h₁ w]
    exact he i j (f.left w) hi hj
  · rintro W f _ ⟨i, c, r, hr, -, rfl⟩
    refine (ConcreteCategory.congr_hom (g.hom.naturality r.op) (a i c)).trans ?_
    rw [ConcreteCategory.comp_apply, ha, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
      ← op_comp, hr, op_comp, F.obj.map_comp, ConcreteCategory.comp_apply]

/-- If the lifts are locally parametrized without repetition by a fixed
finite nonempty set, the lifting obstruction disappears on a surjective
finite covering of classical spaces. -/
theorem finite_lift [Finite A] [Nonempty A] (ho : ∀ x, ∃ i, x ∈ O i)
    (ha : ∀ i b, g.hom.app _ (a i b) = F.obj.map (inc U (O i)).op s)
    (hu : ∀ i j x, x ∈ O i → x ∈ O j → ∀ c, ∃! d,
      Agree E (inc U (O i)) (inc U (O j)) (a i c) (a j d) x) :
    ∃ (V : Loc(T)) (p : V ⟶ U), IsCoveringMap p.left ∧ Function.Surjective p.left ∧
      (∀ x, Finite (p.left ⁻¹' {x})) ∧
      ∃ t : E.obj.obj (op V), g.hom.app _ t = F.obj.map p.op s := by
  let R i j x c d := Agree E (inc U (O i)) (inc U (O j)) (a i c) (a j d) x
  obtain ⟨Y, f, b, hf, hs, hfin, hb, he⟩ := finite_coordinates O ho R
    (fun _ _ _ _ => Agree.isOpen)
    (fun _ _ hx _ => Agree.refl _ ⟨⟨_, hx⟩, rfl⟩)
    (fun _ _ _ _ _ _ _ h h₁ => Agree.trans h h₁ (inc_injective _)) hu
  let q : Y ⟶ U.left := TopCat.ofHom ⟨f, hf.continuous⟩
  let V : Loc(T) := MorphismProperty.Over.mk ⊤ (q ≫ U.hom)
    ((show IsLocalHomeomorph U.hom from U.prop).comp hf.isLocalHomeomorph)
  let p : V ⟶ U := MorphismProperty.Over.homMk q rfl trivial
  exact ⟨V, p, hf, hs, hfin, lift_of_coordinates g s O a ho ha p b hb he⟩
end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
