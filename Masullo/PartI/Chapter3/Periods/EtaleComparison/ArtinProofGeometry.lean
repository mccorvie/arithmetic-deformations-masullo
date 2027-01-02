module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofTower
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofCurve
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofRefinement

/-!
# Comparison on smooth complex schemes using elementary fibrations

The comparison in degree zero follows from the existence of a tower
basis and connectedness for each stage. For positive degrees we state
the two covering conditions separately.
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


/-- Towers of arbitrary length have preconnected classical locus. -/
theorem Tower.preconnected {X : Scheme.{0}} {s : X ⟶ pt} {d : ℕ} (h : Tower d s) :
    PreconnectedSpace C(s) := by
  induction d generalizing X with
  | zero =>
    have : IsIso s := h
    have := (point_space s).2
    infer_instance
  | succ d ih =>
    obtain ⟨S, f, t, hf, ht, rfl⟩ := h
    have := ih ht
    exact preconnected_fibration f t curve_connected hf

variable {X : Scheme.{0}} (s : X ⟶ pt) [Smooth s]
local notation "J" => Scheme.smallEtaleTopology X

/-- The small étale site has a basis of tower neighbourhoods. -/
theorem tower_cover : CoversClosed (X := X) (fun V => ∃ d, Tower d (V.hom ≫ s)) := by
  intro U x hx
  obtain ⟨W, j, hj, he, d, hd⟩ := tower_neighbourhood (Y := U.left) (U.hom ≫ s) x hx
  let V := Scheme.Etale.mk (j ≫ U.hom)
  refine ⟨V, MorphismProperty.Over.homMk j rfl trivial, he, d, ?_⟩
  change Tower d ((j ≫ U.hom) ≫ s)
  rw [Category.assoc]
  exact hd

/-- Smoothness suffices for the local connectedness test, even on an
arbitrary étale object over the original scheme. -/
theorem connected_charts : ConnectedCharts s := by
  intro U x hx
  obtain ⟨V, f, h, d, hd⟩ := tower_cover s U x hx
  exact ⟨V, f, h, hd.preconnected⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The actual Artin map
is bijective in degree zero on any smooth complex scheme, with
arbitrary constant coefficients. -/
theorem imageClass_zero_smooth (A : Ab₁) :
    Function.Bijective (imageClass s ((constantSheaf J Ab₁).obj A) 0) :=
  imageClass_zero s A (connected_charts s)

/-- Check the finite covering conditions just for positive-length
tower charts. This does not impose any condition on components of
relative dimension zero. -/
theorem imageClass_of_towers (A : Ab₁) [Finite A] (n : ℕ)
    (r : ∀ (V : X.Etale) (d : ℕ), Tower (d+1) (V.hom ≫ s) → RefinesFinite (V.hom ≫ s))
    (h : ∀ (V : X.Etale) (d : ℕ), Tower (d+1) (V.hom ≫ s) →
      HigherCovers ((realize s).obj V) A n) :
    Function.Bijective (imageClass s ((constantSheaf J Ab₁).obj A) n) := by
  apply imageClass_of_basis s _ A n (tower_cover s) (fun _ hv => hv.choose_spec.preconnected)
  rintro q hq V ⟨d, hd⟩ a x hx
  cases d with
  | zero => exact kill_on_point s A q V hd a x
  | succ d => exact kill_of_covers s V A n (r V d hd) (h V d hd) q hq a x hx

/-- For degree one only the geometric refinement condition remains. -/
theorem imageClass_one_of_refinements (A : Ab₁) [Finite A]
    (r : ∀ (V : X.Etale) (d : ℕ), Tower (d+1) (V.hom ≫ s) → RefinesFinite (V.hom ≫ s)) :
    Function.Bijective (imageClass s ((constantSheaf J Ab₁).obj A) 1) :=
  imageClass_of_towers s A 1 r (fun _ _ _ => HigherCovers.low _ _ le_rfl)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
