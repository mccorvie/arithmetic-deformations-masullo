module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofRegular
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofFibreModel
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Separating the curve, the family and the étale cover

The numerical invariant used in both tests is twice the genus of
the smooth projective completion plus the number of punctures minus one.
The hypotheses on a cover concern schemes and scheme morphisms alone.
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

/-- Compute the rank using a compactification with nonempty boundary. -/
@[expose] def CurveRank {U : Scheme.{0}} (f : U ⟶ pt) (n : ℕ) : Prop :=
  ∃ (D Z : Scheme.{0}) (j : U ⟶ D) (p : D ⟶ pt) (i : Z ⟶ D),
    IsOpenImmersion j ∧ j ≫ p = f ∧ SmoothOfRelativeDimension 1 p ∧
    IsProjectiveMorphism p ∧ GeometricallyIrreducible p ∧ IsClosedImmersion i ∧
    IsReduced Z ∧ Set.range i.base = (Set.range j.base)ᶜ ∧ IsFinite (i ≫ p) ∧
    Etale (i ≫ p) ∧ Surjective (i ≫ p) ∧ n+1 = 2 * genus p + Nat.card C(i ≫ p)

/-- A topological assertion about individual punctured Riemann surfaces. -/
@[expose] def CurveShapes : Prop :=
  ∀ {U : Scheme.{0}} (f : U ⟶ pt) (n : ℕ), CurveRank f n → Shape C(f) n

/-- A local triviality assertion with varying model allowed. -/
@[expose] def TrivialFamilies : Prop :=
  ∀ {V B : Scheme.{0}} (f : V ⟶ B) (t : B ⟶ pt) [Smooth t],
    IsElementaryFibration f → TrivialAround (pointMap f (t := t) rfl)

/-- Every geometric fibre over a complex point has the given rank. -/
@[expose] def FibreRank {V B : Scheme.{0}} (f : V ⟶ B) (t : B ⟶ pt) (n : ℕ) : Prop :=
  ∀ (y : C(t)) {Y : Scheme.{0}} (j : Y ⟶ V) (p : Y ⟶ pt),
    IsElementaryFibration p → IsPullback j p f y.val → CurveRank p n

/-- The algebraic assertion after étale localization of the base. -/
@[expose] def CurveCovers (m : ℕ) : Prop :=
  ∀ {V B : Scheme.{0}} (f : V ⟶ B) (t : B ⟶ pt) [Smooth t],
    IsElementaryFibration f → ∀ y : B, IsClosed ({y} : Set B) →
      ∃ (S : Scheme.{0}) (a : S ⟶ B) (n : ℕ), Etale a ∧ y ∈ Set.range a ∧
        ∀ {U : Scheme.{0}} (j : U ⟶ V) (g : U ⟶ S), IsElementaryFibration g →
          IsPullback j g f a → FibreRank g (a ≫ t) n ∧
            ∃ (Y : Scheme.{0}) (i : Y ⟶ U), Etale i ∧ Surjective i ∧
              DeckAction i (Fin n → ZMod m) ∧
              ∀ z : C(a ≫ t), IsIntegral (pullback (i ≫ g) z.val)

/-- Étale localization of the base gives the required neighbourhood on
the total space. The point in the cartesian square is chosen over both
prescribed points. -/
theorem geometry_of_numerical (h : TrivialFamilies) (c : CurveShapes)
    {m : ℕ} (r : CurveCovers m) : CurveGeometry m := by
  intro V s d hv x hx
  obtain ⟨B, f, t, hf, ht, rfl⟩ := hv
  have := ht.smooth
  have := ht.dimension
  have := smooth_fibration hf
  have : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace t
  obtain ⟨S, a, n, ha, ⟨w, hw⟩, hr⟩ := r f t hf (f x)
    (f.closedPoints_subset_preimage_closedPoints hx)
  obtain ⟨U, j, g, hj, hg, sq⟩ := etale_fibration hf t a
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback sq x w hw.symm
  obtain ⟨hn, Y, i, hi, hs, tr, hc⟩ := hr j g hg sq
  have hd : SmoothOfRelativeDimension (0+d) (a ≫ t) := inferInstance
  rw [zero_add] at hd
  refine ⟨U, S, Y, j, g, a ≫ t, i, n, hj, ⟨z, hz⟩, hg, ?_, hd,
    patches_of_fibres g (a ≫ t) hg (h g _ hg) ?_, hi, hs, tr, hc⟩
  · rw [← Category.assoc, ← sq.w, Category.assoc]
  · exact fun y _ b p hp hsq => c p n (hn y b p hp hsq)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
