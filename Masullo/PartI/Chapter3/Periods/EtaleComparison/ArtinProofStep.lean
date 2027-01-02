module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofCartesian
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension

/-!
# An elementary fibration step

Only the original family needs a bound on its relative cohomological
dimension. The second family need only have integral geometric fibres
and kill degree one locally on the classical base.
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

/-- The length of a tower computes the smooth relative dimension. -/
theorem Tower.dimension {Y : Scheme.{0}} {t : Y ⟶ pt} {d : ℕ} (h : Tower d t) :
    SmoothOfRelativeDimension d t := by
  induction d generalizing Y with
  | zero =>
    have : IsIso t := h
    infer_instance
  | succ d ih =>
    obtain ⟨S, f, u, hf, hu, rfl⟩ := h
    have := fibration_dimension f hf
    have := ih hu
    rw [Nat.add_comm]
    infer_instance

/-- In a fixed smooth dimension the tower neighbourhoods can all be
taken of that length, even on a disconnected scheme. -/
theorem fixed_cover {X : Scheme.{0}} (s : X ⟶ pt) (d : ℕ) [SmoothOfRelativeDimension d s] :
    CoversClosed (X := X) (fun V => Tower d (V.hom ≫ s)) := by
  have := SmoothOfRelativeDimension.smooth d s
  intro U x hx
  obtain ⟨V, j, ⟨z, hz⟩, m, hm⟩ := tower_cover s U x hx
  have := hm.dimension
  have hc : SmoothOfRelativeDimension (0+d) (V.hom ≫ s) := inferInstance
  rw [Nat.zero_add] at hc
  have he := (fiberDimensionAt_eq_of_smoothOfRelativeDimension (V.hom ≫ s) m z).symm.trans
    (fiberDimensionAt_eq_of_smoothOfRelativeDimension (V.hom ≫ s) d z)
  have h : m = d := by simpa using he
  exact ⟨V, j, ⟨z, hz⟩, h ▸ hm⟩

end

variable {X S : Scheme.{0}} (s : X ⟶ pt) {U W : X.Etale} (i : W ⟶ U)
  (f : U.left ⟶ S) (t : S ⟶ pt) (A : Ab₁)
local notation "G" => realize s
local notation "K" => localTopology C(s)
local notation "J" => localTopology C(t)

/-- Local cohomological dimension one on the base of each elementary
fibration, for the specified constant coefficients. -/
@[expose] def CurveBound (A : Ab₁) (n : ℕ) : Prop :=
  ∀ {X : Scheme.{0}} (s : X ⟶ pt) [Smooth s] (U : X.Etale)
    {S : Scheme.{0}} (f : U.left ⟶ S) (t : S ⟶ pt) [Smooth t]
    (_ : IsElementaryFibration f) (e : f ≫ t = U.hom ≫ s),
    AboveOne (localTopology C(t)) (family ((realize s).obj U) (pointMap f e))
      ((constantSheaf (localTopology C(s)) Ab₁).obj A) n

/-- The precise degree-one restriction required of the second family. -/
@[expose] def FirstOnCurves (e : f ≫ t = U.hom ≫ s) : Prop :=
  KillsFirst (J) (familyMap ((G).map i) (point_over_base s i f t e))
    ((constantSheaf (K) Ab₁).obj A)

/-- Each point has a neighbourhood with a map of families over a
smooth lower-dimensional base. The second total space is étale over
the first with integral geometric fibres over that base. -/
@[expose] def CurveRefinements (A : Ab₁) : Prop :=
  ∀ {X : Scheme.{0}} (s : X ⟶ pt) [Smooth s] (d : ℕ) (V : X.Etale),
    Tower (d+1) (V.hom ≫ s) → ∀ x : V.left, IsClosed ({x} : Set V.left) →
      ∃ (U : X.Etale) (j : U ⟶ V) (S : Scheme.{0}) (f : U.left ⟶ S) (t : S ⟶ pt)
        (e : f ≫ t = U.hom ≫ s) (W : X.Etale) (i : W ⟶ U),
        x ∈ Set.range (i ≫ j).left ∧ IsElementaryFibration f ∧ SmoothOfRelativeDimension d t ∧
          (∀ y : C(t), IsIntegral (pullback (i.left ≫ f) y.val)) ∧ FirstOnCurves s i f t A e

/-- Apply relative descent and lift the obstruction along an actual
algebraic base change of the second family. -/
theorem kill_in_family_of_bound (n : ℕ)
    (e : f ≫ t = U.hom ≫ s) (hf : IsElementaryFibration f)
    (hi : ∀ y : C(t), IsIntegral (pullback (i.left ≫ f) y.val))
    (bound : AboveOne (J) (family ((G).obj U) (pointMap f e))
      ((constantSheaf (K) Ab₁).obj A) (n+1)) (first : FirstOnCurves s i f t A e)
    (base : LocalVanishing t A (n+1))
    (a : Ext.{2} ((freeYoneda.{1} (K)).obj ((G).obj U)) ((constantSheaf (K) Ab₁).obj A) (n+1))
    (w : W.left) :
    ∃ (Y : X.Etale) (j : Y ⟶ U), killingSieve (G) a j ∧ i.left w ∈ Set.range j.left := by
  have : Etale (i.left ≫ U.hom) := by erw [MorphismProperty.Over.w i]; infer_instance
  have : Etale i.left := Etale.of_comp i.left U.hom
  have := fibration_dimension f hf
  have : SmoothOfRelativeDimension 1 (i.left ≫ f) :=
    inferInstanceAs (SmoothOfRelativeDimension (0+1) (i.left ≫ f))
  obtain ⟨hs, hc⟩ := integral_fibres (i.left ≫ f) t (over_base s i f t e) hi
  refine lift_obstruction s t (i.left ≫ f) i A (over_base s i f t e) (n+1) a
    (fun V => ?_) base (Nat.succ_pos _) w
  exact family_descent ((G).map i) (point_over_base s i f t e) A n hs hc
    bound first a ((realize t).obj V)

/-- Specialization to the uniform relative dimension bound. -/
theorem kill_in_family [Smooth s] [Smooth t] (n : ℕ)
    (e : f ≫ t = U.hom ≫ s) (hf : IsElementaryFibration f)
    (hi : ∀ y : C(t), IsIntegral (pullback (i.left ≫ f) y.val))
    (bound : CurveBound A (n+1)) (first : FirstOnCurves s i f t A e)
    (base : LocalVanishing t A (n+1))
    (a : Ext.{2} ((freeYoneda.{1} (K)).obj ((G).obj U)) ((constantSheaf (K) Ab₁).obj A) (n+1))
    (w : W.left) :
    ∃ (Y : X.Etale) (j : Y ⟶ U), killingSieve (G) a j ∧ i.left w ∈ Set.range j.left := by
  exact kill_in_family_of_bound s i f t A n e hf hi (bound s U f t hf e) first base a w

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
