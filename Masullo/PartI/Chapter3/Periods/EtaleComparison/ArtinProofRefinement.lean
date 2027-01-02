module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofBasis
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofTorsor

/-!
# Passing from finite topological covers to the small étale site

The existence of algebraic refinements is a separate condition on the
complex scheme. A lift need only exist on an étale neighbourhood of
each closed point. No isomorphism of covers is required.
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
variable {Y : Scheme.{0}} (t : Y ⟶ pt)

/-- Every finite topological covering of the complex locus admits a
continuous lift of an algebraic étale neighbourhood at each closed point. -/
@[expose] def RefinesFinite : Prop :=
  ∀ (D : TopCat.{0}) (p : D ⟶ C(t)), IsCoveringMap p → Function.Surjective p →
    (∀ x, Finite (p ⁻¹' {x})) → ∀ y : Y, IsClosed ({y} : Set Y) →
      ∃ (Z : Scheme.{0}) (f : Z ⟶ Y), Etale f ∧ y ∈ Set.range f ∧
        ∃ j : C(f ≫ t) ⟶ D, j ≫ p = pointMap f (t := t) rfl
end

section
variable {T : TopCat.{0}} (U : Loc(T)) (A : Ab₁)
local notation "K" => localTopology T

/-- Higher cohomology effacement on the classical chart. Degree one
is excluded because it holds without a geometric hypothesis. -/
@[expose] def HigherCovers (n : ℕ) : Prop :=
  ∀ q : ℕ, q + 2 ≤ n →
    ∀ a : Ext.{2} ((freeYoneda.{1} K).obj U) ((constantSheaf K Ab₁).obj A) (q+2),
      ∃ (V : Loc(T)) (p : V ⟶ U), IsCoveringMap p.left ∧ Function.Surjective p.left ∧
        (∀ x, Finite (p.left ⁻¹' {x})) ∧
        (Ext.mk₀ ((freeYoneda.{1} K).map p)).comp a (zero_add (q+2)) = 0

theorem HigherCovers.low {n : ℕ} (h : n ≤ 1) : HigherCovers U A n := by
  intro q hq
  omega

theorem HigherCovers.positive [Finite A] {n : ℕ} (h : HigherCovers U A n)
    (q : ℕ) (hq : q < n)
    (a : Ext.{2} ((freeYoneda.{1} K).obj U) ((constantSheaf K Ab₁).obj A) (q+1)) :
    ∃ (V : Loc(T)) (p : V ⟶ U), IsCoveringMap p.left ∧ Function.Surjective p.left ∧
      (∀ x, Finite (p.left ⁻¹' {x})) ∧
      (Ext.mk₀ ((freeYoneda.{1} K).map p)).comp a (zero_add (q+1)) = 0 := by
  cases q with
  | zero => exact finite_cover_one A a
  | succ q => exact h q hq a
end

variable {X : Scheme.{0}} (s : X ⟶ pt)
local notation "K" => localTopology C(s)
local notation "G" => realize s

section
/-- A lift of complex points factors the corresponding arrow in the classical site. -/
theorem factor_realization (U : X.Etale) (D : Loc(C(s))) (p : D ⟶ (G).obj U)
    {Z : Scheme.{0}} (f : Z ⟶ U.left) [Etale f]
    (j : C(f ≫ U.hom ≫ s) ⟶ D.left)
    (hj : j ≫ p.left = pointMap f (t := U.hom ≫ s) rfl) :
    ∃ k : (G).obj (Scheme.Etale.mk (f ≫ U.hom)) ⟶ D,
      k ≫ p = (G).map (MorphismProperty.Over.homMk f rfl trivial) := by
  let W := Scheme.Etale.mk (f ≫ U.hom)
  let i : W ⟶ U := MorphismProperty.Over.homMk f rfl trivial
  let r : C(W.hom ≫ s) ⟶ C(f ≫ U.hom ≫ s) :=
    pointMap (𝟙 Z) ((Category.id_comp _).trans (Category.assoc f U.hom s).symm)
  have e : (r ≫ j) ≫ p.left = ((G).map i).left := by
    rw [Category.assoc, hj, realize_map]
    apply TopCat.ext
    intro x
    apply Subtype.ext
    erw [ConcreteCategory.comp_apply, pointMap_apply, pointMap_apply, pointMap_apply,
      Category.comp_id]
    rfl
  have hr : (r ≫ j) ≫ D.hom = ((G).obj W).hom := by
    rw [← MorphismProperty.Over.w p, ← Category.assoc, e]
    exact MorphismProperty.Over.w ((G).map i)
  exact ⟨MorphismProperty.Over.homMk (r ≫ j) hr trivial, MorphismProperty.Over.Hom.ext e⟩
end

/-- A lift over the finite covering kills the original class by
precomposition with the map of free abelian sheaves. -/
theorem kill_of_covers (U : X.Etale) (A : Ab₁) [Finite A] (n : ℕ)
    (r : RefinesFinite (U.hom ≫ s)) (h : HigherCovers ((G).obj U) A n)
    (q : ℕ) (hq : q < n) (a : Ext.{2} ((freeYoneda.{1} K).obj ((G).obj U))
      ((constantSheaf K Ab₁).obj A) (q+1)) (x : U.left) (hx : IsClosed ({x} : Set U.left)) :
    ∃ (W : X.Etale) (f : W ⟶ U), killingSieve (G) a f ∧ x ∈ Set.range f.left := by
  obtain ⟨D, p, hp, hs, hf, ha⟩ := h.positive _ _ q hq a
  obtain ⟨Z, f, hfe, hfx, j, hj⟩ := r D.left p.left hp hs hf x hx
  obtain ⟨k, hk⟩ := factor_realization s U D p f j hj
  let W := Scheme.Etale.mk (f ≫ U.hom)
  let i : W ⟶ U := MorphismProperty.Over.homMk f rfl trivial
  refine ⟨W, i, ?_, hfx⟩
  change (Ext.mk₀ ((freeYoneda.{1} K).map ((G).map i))).comp a _ = 0
  rw [← hk, Functor.map_comp, ← Ext.mk₀_comp_mk₀_assoc, ha, Ext.comp_zero]

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
