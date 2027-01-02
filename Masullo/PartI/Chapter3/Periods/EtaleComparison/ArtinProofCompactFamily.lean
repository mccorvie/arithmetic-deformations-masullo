module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofNumerical
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPunctures
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSheets
import Masullo.PartI.Chapter3.Periods.BettiFiniteness_Compact
import TauCeti.Topology.Algebra.PointTopology.Smooth.Chart

/-!
# From compact curve families to elementary fibrations

Realize the open immersion and the finite étale boundary in the same
compactification. The model for the compact family can always be taken
to be the actual smooth compact geometric fibre over the chosen point.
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
open Topology
open scoped TauCeti.PointTopology

/-- Only the compact, unmarked projective family needs to be trivialized. -/
@[expose] def CompactFamilies : Prop :=
  ∀ {D B : Scheme.{0}} (p : D ⟶ B) (t : B ⟶ pt) [Smooth t],
    SmoothOfRelativeDimension 1 p → IsProjectiveMorphism p → GeometricallyIrreducible p →
      TrivialAround (pointMap p (t := t) rfl)

section
variable {U B : Scheme.{0}} (f : U ⟶ pt)

theorem smooth_movable [Smooth f] [IsSeparated f] : Movable C(f) := by
  have := t2Space_complexPointSpace f
  intro x V hv
  obtain ⟨A, j, hj, _, c, _, hc, a, rfl⟩ := exists_complexPointChart f x
  have h : Smooth (Spec.algebraMap ℂ A) := hj ▸ inferInstanceAs (Smooth (j ≫ f))
  have : Algebra.Smooth ℂ A :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  obtain ⟨d, g, _, _, ha, -⟩ := Algebra.Smooth.exists_openPartialHomeomorph_points a
  exact chart_motion (g.lift_openEmbedding hc) (c a) (Set.mem_image_of_mem _ ha) V hv

private theorem in_range {s : U ⟶ pt} {t : B ⟶ pt} (j : U ⟶ B) (e : j ≫ t = s)
    [LocallyOfFiniteType j] (x : C(t)) :
    x ∈ Set.range (pointMap j e) ↔ x.val (IsLocalRing.closedPoint ℂ) ∈ Set.range j := by
  refine ⟨?_, pointMap_lift j e x⟩
  rintro ⟨w,rfl⟩
  rw [pointMap_apply]
  exact ⟨_,rfl⟩

private theorem points_inj {s : U ⟶ pt} {t : B ⟶ pt} (j : U ⟶ B) (e : j ≫ t = s) [Mono j] :
    Function.Injective (pointMap j e) := by
  intro x y h
  apply Subtype.ext
  exact (cancel_mono j).mp ((pointMap_apply j e x).symm.trans
    ((congrArg Subtype.val h).trans (pointMap_apply j e y)))

private theorem nonempty_fibre (a : U ⟶ B) (t : B ⟶ pt) (h : IsElementaryFibration a)
    (y : C(t)) : y ∈ Set.range (pointMap a (t := t) rfl) := by
  obtain ⟨Y, j, p, hp, sq⟩ := fibre_fibration h y.val
  obtain ⟨g, hg⟩ := point_fibre a t j p y sq
  have := curve_connected p hp
  let z := Classical.arbitrary C(p)
  exact ⟨g z, show g z ∈ (pointMap a (t := t) rfl) ⁻¹' {y} from hg ▸ Set.mem_range_self z⟩

end

section
variable {D B U Z : Scheme.{0}} (p : D ⟶ B) (t : B ⟶ pt) (j : U ⟶ D) (i : Z ⟶ D)
local notation "π" => pointMap p (t := t) rfl
local notation "J" => pointMap j (t := p ≫ t) (s := (j ≫ p) ≫ t) (Eq.symm (Category.assoc j p t))
local notation "I" => pointMap i (t := p ≫ t) (s := (i ≫ p) ≫ t) (Eq.symm (Category.assoc i p t))

private theorem composite_points (x : C((j ≫ p) ≫ t)) :
    (π) ((J) x) = pointMap (j ≫ p) (t := t) rfl x := by
  apply Subtype.ext
  rw [pointMap_apply, pointMap_apply, pointMap_apply, Category.assoc]

private theorem open_family [IsOpenImmersion j] [IsClosedImmersion i]
    [IsFinite (i ≫ p)] [Etale (i ≫ p)] [Smooth p] [IsProper p]
    (h : TrivialAround (π)) (hr : Set.range i.base = (Set.range j.base)ᶜ)
    (hf : IsElementaryFibration (j ≫ p)) :
    TrivialAround (pointMap (j ≫ p) (t := t) rfl) := by
  intro y
  obtain ⟨F,e,hy⟩ := h y
  let g := pullback.snd p y.val
  obtain ⟨u⟩ := fibre_homeo p t _ g y (.of_hasPullback _ _)
  have := compactSpace_complexPointSpace g
  have := t2Space_complexPointSpace g
  let H := e.transFiberHomeomorph ((e.preimageSingletonHomeomorph hy).symm.trans u.symm)
  have hj : IsEmbedding (J) :=
    ((isLocalHomeomorph_pointMap j _).isOpenEmbedding_of_injective (points_inj _ _)).isEmbedding
  have hji : Set.range (J) = (Set.range (I))ᶜ := by
    ext z
    rw [Set.mem_compl_iff, in_range, in_range]
    rw [hr, Set.mem_compl_iff, not_not]
  obtain ⟨R,w,hw⟩ := punctured_trivialization (π) (J)
    (pointMap (j ≫ p) (t := t) rfl) hj (TopCat.Hom.hom _).continuous
    (composite_points p t j) y (nonempty_fibre _ _ hf y) H hy (smooth_movable g)
    (I) (TopCat.Hom.hom _).continuous (points_inj _ _) hji
    (pointMap (i ≫ p) (t := t) rfl) (composite_points p t i)
    (isLocalHomeomorph_pointMap _ _) (fun z => (sheet_count (i ≫ p) t z).1)
    (locally_same_count (i ≫ p) t y)
  exact ⟨TopCat.of R,w,hw⟩

end

/-- Trivializing smooth projective curve families suffices, without any
compatibility with a boundary in the input. -/
theorem CompactFamilies.trivial (h : CompactFamilies) : TrivialFamilies := by
  intro U B f t ht hf
  obtain ⟨D, Z, j, p, i, hj, rfl, hp, hpr, hg, hi, _, hr, hfi, he, -⟩ :=
    hf.exists_compactification
  have := SmoothOfRelativeDimension.smooth 1 p
  have := isProper_of_isProjectiveMorphism p hpr
  exact open_family p t j i (h p t hp hpr hg) hr hf

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
