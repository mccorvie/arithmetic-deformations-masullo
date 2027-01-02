module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofLocalPatches
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofInduction

/-!
# A geometric sufficient condition for Artin comparison

There are no sheaves in the input. The two required pieces of data
are a topological decomposition in a family of punctured curves and
an algebraic étale cover with a specified group of translations.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "C(" s ")" => complexPointSpace s
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

open Stacks.Cohomology.FreeYonedaUnivLE
local notation "Loc(" T ")" => localHomeo.Over ⊤ T

section
variable {Y U S : Scheme.{0}} (i : Y ⟶ U) (f : U ⟶ S) (t : S ⟶ pt)

/-- An algebraic group of translations, tested for simple transitivity
on complex points of each fibre. -/
@[expose] def DeckAction (D : Type) [AddCommGroup D] : Prop :=
  ∃ σ : D → (Y ⟶ Y), σ 0 = 𝟙 Y ∧ (∀ a b, σ (a+b) = σ b ≫ σ a) ∧
    (∀ a, σ a ≫ i = i) ∧
    ∀ y z : pt ⟶ Y, y ≫ i = z ≫ i → ∃! a, z ≫ σ a = y

/-- The realization of the action uses the same translations on every
classical fibre. -/
theorem DeckAction.realize {D : Type} [AddCommGroup D] (h : DeckAction i D)
    {u : U ⟶ pt} {s : Y ⟶ pt} (e : i ≫ u = s) :
    Translations (pointMap i e).hom D := by
  obtain ⟨σ, h₀, ha, hi, hu⟩ := h
  have he (d : D) : σ d ≫ s = s := by rw [← e, ← Category.assoc, hi]
  refine ⟨fun d => (pointMap (σ d) (he d)).hom, ?_, ?_, ?_, ?_⟩
  · intro y
    apply Subtype.ext
    erw [pointMap_apply, h₀, Category.comp_id]
  · intro d b y
    apply Subtype.ext
    erw [pointMap_apply, pointMap_apply, pointMap_apply, ha, Category.assoc]
  · intro d y
    apply Subtype.ext
    erw [pointMap_apply, pointMap_apply, pointMap_apply, Category.assoc, hi]
  · intro y z hy
    have h₁ : y.val ≫ i = z.val ≫ i :=
      (pointMap_apply i e y).symm.trans ((congrArg Subtype.val hy).trans (pointMap_apply i e z))
    obtain ⟨d, hd, hd₁⟩ := hu _ _ h₁
    refine ⟨d, Subtype.ext ((pointMap_apply _ _ _).trans hd), fun a h => hd₁ a ?_⟩
    exact (pointMap_apply (σ a) (he a) z).symm.trans (congrArg Subtype.val h)

private theorem transport_patches {u : U ⟶ pt} (e : f ≫ t = u) {n : ℕ}
    (h : LocalPatches (pointMap f (t := t) rfl) n) : LocalPatches (pointMap f e) n := by
  subst u
  exact h

end

/-- On each positive-length tower, near each closed point one can
choose a family, a two-open description locally on its classical base,
and a surjective algebraic étale covering with the corresponding
translations and integral complex fibres over the base. -/
@[expose] def CurveGeometry (m : ℕ) : Prop :=
  ∀ {V : Scheme.{0}} (s : V ⟶ pt) (d : ℕ), Tower (d+1) s →
    ∀ x : V, IsClosed ({x} : Set V) →
      ∃ (U S Y : Scheme.{0}) (j : U ⟶ V) (f : U ⟶ S) (t : S ⟶ pt) (i : Y ⟶ U) (n : ℕ),
        Etale j ∧ x ∈ Set.range j ∧ IsElementaryFibration f ∧ f ≫ t = j ≫ s ∧
        SmoothOfRelativeDimension d t ∧ LocalPatches (pointMap f (t := t) rfl) n ∧
        Etale i ∧ Surjective i ∧ DeckAction i (Fin n → ZMod m) ∧
        ∀ y : C(t), IsIntegral (pullback (i ≫ f) y.val)

local notation "A(" m ")" => AddCommGrpCat.of (ULift (ZMod m) : Type 1)

section
variable {X S : Scheme.{0}} (s : X ⟶ pt) {U W : X.Etale} (i : W ⟶ U)
  (f : U.left ⟶ S) (t : S ⟶ pt)

theorem first_of_action {m n : ℕ} [NeZero m] (e : f ≫ t = U.hom ≫ s)
    (hf : IsElementaryFibration f) (h : LocalPatches (pointMap f e) n)
    [Etale i.left] [Surjective i.left] (tr : DeckAction i.left (Fin n → ZMod m))
    (hi : ∀ y : C(t), IsIntegral (pullback (i.left ≫ f) y.val)) :
    FirstOnCurves s i f t A(m) e := by
  have he : i.left ≫ U.hom ≫ s = W.hom ≫ s := by erw [← Category.assoc, MorphismProperty.Over.w i]
  have hs : Function.Surjective ((realize s).map i).left := by
    rw [realize_map]
    exact fun y => pointMap_lift i.left he y (i.left.surjective _)
  have ht : Translations ((realize s).map i).left.hom (Fin n → ZMod m) := by
    rw [realize_map]
    exact DeckAction.realize i.left tr he
  have := fibration_dimension f hf
  have : SmoothOfRelativeDimension 1 (i.left ≫ f) :=
    inferInstanceAs (SmoothOfRelativeDimension (0+1) (i.left ≫ f))
  obtain ⟨hl, hc⟩ := integral_fibres (i.left ≫ f) t (over_base s i f t e) hi
  exact first_patches ((realize s).map i) (point_over_base s i f t e) h hs ht hl hc

end

/-- Discharge both relative cohomological requirements from geometry. -/
theorem CurveGeometry.selected {m : ℕ} [NeZero m] (r : CurveGeometry m) (k : ℕ) :
    SelectedCurves A(m) k := by
  intro X s _ d V hv x hx
  obtain ⟨U, S, Y, j, f, t, i, n, hj, ⟨z, hz⟩, hf, e, ht, h, hi, hs, tr, hc⟩ :=
    r (V.hom ≫ s) d hv x hx
  let P := Scheme.Etale.mk (j ≫ V.hom)
  let Q := Scheme.Etale.mk (i ≫ j ≫ V.hom)
  let a : P ⟶ V := MorphismProperty.Over.homMk j rfl trivial
  let b : Q ⟶ P := MorphismProperty.Over.homMk i rfl trivial
  have he : f ≫ t = P.hom ≫ s := e.trans (Category.assoc j V.hom s).symm
  have hh := transport_patches f t he h
  obtain ⟨w, hw⟩ := i.surjective z
  have : Etale b.left := hi
  have : Surjective b.left := hs
  exact ⟨P, a, S, f, t, he, Q, b, ⟨w, (congrArg j hw).trans hz⟩, hf, ht, hc,
    first_of_action s b f t he hf hh tr hc,
    above_patches ((realize s).obj P) (pointMap f he) hh (AddCommGrpCat.of (ZMod m)) k⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
