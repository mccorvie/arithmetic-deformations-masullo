module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofTranslates
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Geometric fibres of a represented torsor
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

open Stacks.Cohomology.Torsors

section
variable {X : Scheme.{0}} {U V W : X.Etale}

private theorem forget_square (i : U ⟶ W) (j : V ⟶ W) :
    IsPullback (pullback.fst i j).left (pullback.snd i j).left i.left j.left :=
  ((IsPullback.of_hasPullback i j).map
    (Scheme.Etale.forget X)).map (Over.forget X)

private theorem etale_arrow (i : U ⟶ V) : Etale i.left := by
  have : Etale (i.left ≫ V.hom) := by erw [MorphismProperty.Over.w i]; infer_instance
  exact Etale.of_comp i.left V.hom

variable {A : Ab₁} (σ : A → (U ⟶ U))

private theorem point_unique
    (free : ∀ (V : X.Etale) (f : V ⟶ U) (_ : V.left) (a b : A), f ≫ σ a = f ≫ σ b → a = b)
    {z : pt ⟶ U.left} {a b : A} (e : z ≫ (σ a).left = z ≫ (σ b).left) : a = b := by
  let r : U ⟶ Scheme.Etale.mk (𝟙 X) :=
    MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial
  let k (d : A) := pullback.lift (𝟙 U) (σ d) (show 𝟙 U ≫ r = σ d ≫ r from
    (etaleTerminal X).hom_ext _ _)
  have h₁ (d : A) : (k d).left ≫ (pullback.fst r r).left = 𝟙 U.left :=
    congrArg (fun g : U ⟶ U => g.left) (pullback.lift_fst _ _ _)
  have h₂ (d : A) : (k d).left ≫ (pullback.snd r r).left = (σ d).left :=
    congrArg (fun g : U ⟶ U => g.left) (pullback.lift_snd _ _ _)
  have he : z ≫ (k a).left = z ≫ (k b).left := by
    apply (forget_square r r).hom_ext
    · rw [Category.assoc, Category.assoc, h₁, h₁]
    · rw [Category.assoc, Category.assoc, h₂, h₂, e]
  let q := (forget_square (k a) (k b)).lift z z he
  have ht := pullback.condition (f := k a) (g := k b)
  have h : pullback.fst (k a) (k b) = pullback.snd (k a) (k b) := by
    simpa only [Category.assoc, k, pullback.lift_fst, Category.comp_id] using
      congrArg (fun g => g ≫ pullback.fst r r) ht
  apply free _ (pullback.fst (k a) (k b)) (q (IsLocalRing.closedPoint ℂ))
  rw [← h] at ht
  simpa only [Category.assoc, k, pullback.lift_snd] using
    congrArg (fun g => g ≫ pullback.snd r r) ht

private theorem point_transitive
    (trans : ∀ (V : X.Etale) (f g : V ⟶ U) (v : V.left),
        ∃ (W : X.Etale) (i : W ⟶ V) (a : A), v ∈ Set.range i.left ∧ i ≫ f ≫ σ a = i ≫ g)
    {y z : pt ⟶ U.left} (e : y ≫ U.hom = z ≫ U.hom) :
    ∃ a : A, z ≫ (σ a).left = y := by
  let r : U ⟶ Scheme.Etale.mk (𝟙 X) :=
    MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial
  have he : z ≫ r.left = y ≫ r.left := e.symm
  let w := (forget_square r r).lift z y he
  obtain ⟨D, i, a, hi, h⟩ := trans _ (pullback.fst r r) (pullback.snd r r)
    (w (IsLocalRing.closedPoint ℂ))
  have := etale_arrow i
  obtain ⟨u, hu⟩ := (i.left.exists_comp_eq_iff_mem_range w).mpr hi
  have h₁ : u ≫ i.left ≫ (pullback.fst r r).left = z := by
    rw [← Category.assoc, hu]
    exact (forget_square r r).lift_fst _ _ _
  have h₂ : u ≫ i.left ≫ (pullback.snd r r).left = y := by
    rw [← Category.assoc, hu]
    exact (forget_square r r).lift_snd _ _ _
  have h₃ : i.left ≫ (pullback.fst r r).left ≫ (σ a).left =
      i.left ≫ (pullback.snd r r).left :=
    congrArg (fun g : D ⟶ U => g.left) h
  refine ⟨a, ?_⟩
  rw [← h₁, Category.assoc, Category.assoc, h₃, h₂]

/-- A choice of coordinates on the coefficient group exhibits the
deck action required in the comparison argument. -/
theorem Represents.action {P : AbelianTorsor ((constantSheaf X.smallEtaleTopology Ab₁).obj A)}
    {s : P.val.presheaf.obj (op U)} (h : Represents A P U s)
    {D : Type} [AddCommGroup D] (e : D ≃+ A) : DeckAction U.hom D := by
  obtain ⟨τ, h₀, ha, hf, ht⟩ := h.translations
  refine ⟨fun a => (τ (e a)).left, ?_, ?_, fun a => MorphismProperty.Over.w _, ?_⟩
  · dsimp only
    rw [map_zero, h₀]
    rfl
  · intro a b
    dsimp only
    rw [map_add, ha]
    rfl
  · intro y z he
    obtain ⟨a, hu⟩ := point_transitive τ ht he
    refine ⟨e.symm a, ?_, fun d hd => e.injective ?_⟩
    · dsimp only
      rw [e.apply_symm_apply, hu]
    · rw [e.apply_symm_apply]
      exact point_unique τ hf (hd.trans hu.symm)

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
