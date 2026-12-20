module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! Complete III.4.2.3.4. A tuple of lifts as a single lift of the diagonal embedding. -/

public section

noncomputable section

namespace Masullo.ADIII.RamifiedCrisObj

open NumberField CategoryTheory Limits AlgebraicGeometry

section Products

variable {S Y : Scheme.{0}}

/-- A finite nonempty product of smooth schemes over the same base is smooth. -/
private theorem smooth_tuple (y : Y ⟶ S) [Smooth y] (n : ℕ) :
    ∃ (Q : Scheme.{0}) (q : Q ⟶ S) (p : Fin (n+1) → (Q ⟶ Y)), Smooth q ∧
      (∀ i, p i ≫ y = q) ∧
      (∀ {T : Scheme.{0}} (u v : T ⟶ Q), (∀ i, u ≫ p i = v ≫ p i) → u = v) ∧
      ∀ {T : Scheme.{0}} (t : T ⟶ S) (f : Fin (n+1) → (T ⟶ Y)), (∀ i, f i ≫ y = t) →
        ∃ g : T ⟶ Q, g ≫ q = t ∧ ∀ i, g ≫ p i = f i := by
  induction n with
  | zero =>
    refine ⟨Y, y, fun _ ↦ 𝟙 _, inferInstance, fun _ ↦ Category.id_comp _, ?_, ?_⟩
    · exact fun _ _ h ↦ by simpa only [Category.comp_id] using h 0
    · exact fun _ f hf ↦ ⟨f 0, hf 0, fun i ↦ by rw [Category.comp_id, show i = 0 by omega]⟩
  | succ n ih =>
    obtain ⟨Q, q, p, hq, hp, ext, lift⟩ := ih
    let r := pullback.fst y q
    let s := pullback.snd y q
    let d : Fin (n+2) → (pullback y q ⟶ Y) := Fin.cons r (fun i ↦ s ≫ p i)
    refine ⟨_, r ≫ y, d, inferInstance, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases rfl (fun k ↦ ?_) i
      change (s ≫ p k) ≫ y = _
      rw [Category.assoc, hp]
      exact (pullback.condition).symm
    · intro T u v h
      apply pullback.hom_ext
      · exact h 0
      · apply ext
        intro i
        rw [Category.assoc, Category.assoc]
        exact h i.succ
    · intro T t f hf
      obtain ⟨g, hg, hg'⟩ := lift t (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
      refine ⟨pullback.lift (f 0) g ((hf 0).trans hg.symm), ?_, ?_⟩
      · rw [← Category.assoc, pullback.lift_fst, hf]
      · intro i
        refine Fin.cases (pullback.lift_fst _ _ _) (fun k ↦ ?_) i
        change _ ≫ (pullback.snd _ _ ≫ p k) = _
        rw [pullback.lift_snd_assoc, hg']

end Products

variable {H : Type} [Field H] [NumberField H]

/-- Paper: Complete III.4.2.3.4, p. 318. The diagonal into the iterated
product is an immersion. Restricting to the open coborder of its image
makes it closed and preserves every lift across a surjective thickening. -/
theorem diagonal_ambient {X : Over (specB H)} (Y : (smoothBSchemes H).FullSubcategory)
    (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left) (n : ℕ) :
    ∃ (Z : (smoothBSchemes H).FullSubcategory) (k : X ⟶ Z.obj)
      (p : Fin (n+1) → (Z.obj ⟶ Y.obj)), IsClosedImmersion k.left ∧
      (∀ a, k ≫ p a = j) ∧
      (∀ {T : Over (specB H)} (g h : T ⟶ Z.obj), (∀ a, g ≫ p a = h ≫ p a) → g = h) ∧
      ∀ {T : Over (specB H)} {U : Scheme.{0}} (i : U ⟶ T.left), Function.Surjective i.base →
        ∀ (u : U ⟶ X.left) (f : Fin (n+1) → (T ⟶ Y.obj)),
          (∀ a, i ≫ (f a).left = u ≫ j.left) →
          ∃ g : T ⟶ Z.obj, i ≫ g.left = u ≫ k.left ∧ ∀ a, g ≫ p a = f a := by
  have : Smooth Y.obj.hom := Y.property
  obtain ⟨Q, q, d, hq, hd, ext, lift⟩ := smooth_tuple Y.obj.hom n
  obtain ⟨a, ha, ha'⟩ := lift X.hom (fun _ ↦ j.left) (fun _ ↦ j.w)
  have : IsImmersion (a ≫ d 0) := by rw [ha']; infer_instance
  have : IsImmersion a := IsImmersion.of_comp a (d 0)
  let ι := a.coborderRange.ι
  let Z : (smoothBSchemes H).FullSubcategory :=
    ⟨Over.mk (ι ≫ q), inferInstanceAs (Smooth (ι ≫ q))⟩
  let k : X ⟶ Z.obj := Over.homMk a.liftCoborder
    (by change _ ≫ (a.coborderRange.ι ≫ q) = _; rw [a.liftCoborder_ι_assoc, ha])
  let p (b) : Z.obj ⟶ Y.obj := Over.homMk (ι ≫ d b) (by rw [Category.assoc, hd]; rfl)
  refine ⟨Z, k, p, inferInstanceAs (IsClosedImmersion a.liftCoborder), ?_, ?_, ?_⟩
  · intro b
    apply Over.OverMorphism.ext
    change a.liftCoborder ≫ (a.coborderRange.ι ≫ d b) = j.left
    rw [a.liftCoborder_ι_assoc, ha']
  · intro T g h he
    apply Over.OverMorphism.ext
    apply (cancel_mono ι).mp
    apply ext
    intro b
    rw [Category.assoc, Category.assoc]
    exact congrArg Over.Hom.left (he b)
  · intro T U i hi u f hf
    obtain ⟨b, hb, hb'⟩ := lift T.hom (fun a ↦ (f a).left) (fun a ↦ (f a).w)
    have h : i ≫ b = u ≫ a := ext _ _ fun k ↦ by rw [Category.assoc, Category.assoc, ha', hb', hf]
    have hr : Set.range b ⊆ Set.range ι := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨w, rfl⟩ := hi t
      refine ⟨(u ≫ a.liftCoborder) w, ?_⟩
      change (u ≫ a.liftCoborder ≫ a.coborderRange.ι) w = (i ≫ b) w
      rw [a.liftCoborder_ι, h]
    let g : T ⟶ Z.obj := Over.homMk (IsOpenImmersion.lift ι b hr)
      (by change _ ≫ (ι ≫ q) = _; rw [← Category.assoc, IsOpenImmersion.lift_fac, hb])
    have hg : g.left ≫ ι = b := IsOpenImmersion.lift_fac _ _ _
    refine ⟨g, (cancel_mono ι).mp ?_, fun m ↦ ?_⟩
    · rw [Category.assoc, hg, h, Category.assoc]
      exact congrArg (u ≫ ·) a.liftCoborder_ι.symm
    · apply Over.OverMorphism.ext
      change g.left ≫ (ι ≫ d m) = _
      rw [← Category.assoc, hg, hb']

end Masullo.ADIII.RamifiedCrisObj
