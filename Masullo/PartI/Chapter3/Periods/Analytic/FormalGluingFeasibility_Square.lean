module
public import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.MayerVietorisSquare

/-!
# Gluing sections along a square of Nisnevich type

Paper: Complete Theorem I.3.5.3.2, p. 103. A sheaf on any site takes a pullback
square `T = U ×_X V` to a pullback square when `U ⟶ X` is a monomorphism, the two
arrows cover `X`, and `V ⟶ X` is locally injective away from `U`.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits Opposite
universe w v u u'

section Site
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {T U V X : C} {a : T ⟶ U} {b : T ⟶ V} {i : U ⟶ X} {q : V ⟶ X}
  {A : Type u'} [Category.{w} A]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Two maps to `V` with the same composite in `X`
agree locally, except where this composite factors through `U`. -/
@[expose] public def LocallyEqualOff (J : GrothendieckTopology C) (i : U ⟶ X) (q : V ⟶ X) : Prop :=
  ∀ (W : C) (f g : W ⟶ V), f ≫ q = g ≫ q → ∃ S ∈ J W, ∀ (Z : C) (h : Z ⟶ W), S h →
    h ≫ f = h ≫ g ∨ ∃ l : Z ⟶ U, l ≫ i = h ≫ f ≫ q

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Sections over `X` are pairs of sections over `U`
and `V` which agree on `T`. The arrow `V ⟶ X` need not be a monomorphism. -/
public theorem site_square (P : Cᵒᵖ ⥤ A) (hP : Presheaf.IsSheaf J P) [Mono i]
    (sq : IsPullback a b i q) (hc : Sieve.ofTwoArrows i q ∈ J X)
    (hd : LocallyEqualOff J i q) :
    IsPullback (P.map i.op) (P.map q.op) (P.map a.op) (P.map b.op) := by
  have key {E : A} (x : E ⟶ P.obj (op U)) (y : E ⟶ P.obj (op V))
      (e : x ≫ P.map a.op = y ≫ P.map b.op) (W : C) (f g : W ⟶ V) (h : f ≫ q = g ≫ q) :
      y ≫ P.map f.op = y ≫ P.map g.op := by
    obtain ⟨S, hS, hs⟩ := hd W f g h
    refine hP.hom_ext ⟨S, hS⟩ _ _ fun ⟨Z, k, hk⟩ ↦ ?_
    change (y ≫ P.map f.op) ≫ P.map k.op = (y ≫ P.map g.op) ≫ P.map k.op
    rw [Category.assoc, Category.assoc, ← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp]
    rcases hs Z k hk with h₁ | ⟨l, hl⟩
    · rw [h₁]
    have hf : l ≫ i = (k ≫ f) ≫ q := by rw [hl, Category.assoc]
    have hg : l ≫ i = (k ≫ g) ≫ q := by rw [hl, h, Category.assoc]
    rw [← sq.lift_snd _ _ hf, ← sq.lift_snd _ _ hg, op_comp, op_comp, P.map_comp, P.map_comp,
      ← reassoc_of% e, ← reassoc_of% e, ← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp,
      sq.lift_fst, sq.lift_fst]
  have mix {E : A} (x : E ⟶ P.obj (op U)) (y : E ⟶ P.obj (op V))
      (e : x ≫ P.map a.op = y ≫ P.map b.op) (W : C) (c : W ⟶ U) (d : W ⟶ V)
      (h : c ≫ i = d ≫ q) : x ≫ P.map c.op = y ≫ P.map d.op := by
    let l : W ⟶ T := sq.lift c d h
    have hc : l ≫ a = c := sq.lift_fst _ _ h
    have hd : l ≫ b = d := sq.lift_snd _ _ h
    rw [← hc, ← hd, op_comp, op_comp, P.map_comp, P.map_comp, reassoc_of% e]
  refine ⟨⟨by rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp, sq.w]⟩, ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ hP.amalgamateOfArrows _ hc (fun j ↦ WalkingPair.casesOn j s.fst s.snd) ?_)
    (fun _ ↦ ?_) (fun _ ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_)
  · rintro W (_ | _) (_ | _) c d fac
    · obtain rfl : c = d := (cancel_mono i).mp fac
      rfl
    · exact mix _ _ s.condition W c d fac
    · exact (mix _ _ s.condition W d c fac.symm).symm
    · exact key _ _ s.condition W c d fac
  · exact hP.amalgamateOfArrows_map _ _ _ _ WalkingPair.left
  · exact hP.amalgamateOfArrows_map _ _ _ _ WalkingPair.right
  · apply hP.hom_ext_ofArrows _ hc
    rintro (_ | _)
    · rw [hP.amalgamateOfArrows_map _ _ _ _ WalkingPair.left]
      exact hm₁
    · rw [hP.amalgamateOfArrows_map _ _ _ _ WalkingPair.right]
      exact hm₂
end Site

end Masullo.Complete.BettiLattices.FormalGluing
