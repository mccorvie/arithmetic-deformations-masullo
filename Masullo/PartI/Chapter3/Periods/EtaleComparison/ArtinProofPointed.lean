module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSpread
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPropagation
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# One pointed cover per fibre

The rank, shape and integrality conditions need only be checked at
one chosen point. Both propagation steps use the classical topology
inside a neighbourhood that is already algebraically étale.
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


private theorem lift_at_source {U B : Scheme.{0}} (t : B ⟶ pt) [LocallyOfFiniteType t]
    (i : U ⟶ B) [IsClosedImmersion i] (x : B) (u : U) (h : ∀ z, i z = x) :
    ∃ y : C(t), y.val (IsLocalRing.closedPoint ℂ) = x := by
  have : Nonempty U := ⟨u⟩
  obtain ⟨a⟩ := nonempty_complexPointSpace (i ≫ t)
  refine ⟨pointMap i rfl a, ?_⟩
  rw [pointMap_apply]
  exact h _

/-- A closed point on a locally finite type complex scheme lifts to a
complex point. -/
theorem closed_lift {B : Scheme.{0}} (t : B ⟶ pt) [LocallyOfFiniteType t]
    (x : B) (hx : IsClosed ({x} : Set B)) :
    ∃ y : C(t), y.val (IsLocalRing.closedPoint ℂ) = x := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  exact lift_at_source t (B.fromSpecResidueField x) x
    (IsLocalRing.closedPoint (B.residueField x)) (Scheme.fromSpecResidueField_apply x)

theorem exists_curve_rank {U : Scheme.{0}} (p : U ⟶ pt) (hp : IsElementaryFibration p) :
    ∃ n, CurveRank p n := by
  obtain ⟨D, Z, j, q, i, hj, e, hq, hpr, hg, hi, hz, hr, hf, he, hs⟩ :=
    hp.exists_compactification
  obtain ⟨z, -⟩ := (i ≫ q).surjective (default : pt)
  have : Nonempty Z := ⟨z⟩
  have := nonempty_complexPointSpace (i ≫ q)
  have := finite_points (i ≫ q)
  have h : 0 < Nat.card C(i ≫ q) := Nat.card_pos
  refine ⟨2 * genus q + Nat.card C(i ≫ q) - 1, D, Z, j, q, i, hj, e, hq, hpr, hg, hi,
    hz, hr, hf, he, hs, ?_⟩
  exact Nat.sub_add_cancel (by omega)

/-- Étale locally on the base, extend a connected cover with the
specified translations on the chosen fibre. The covering and the
neighbourhood are quantified together. -/
@[expose] def PointedCovers (m : ℕ) : Prop :=
  ∀ {V B : Scheme.{0}} (f : V ⟶ B) (t : B ⟶ pt) [Smooth t],
    IsElementaryFibration f → ∀ (y : C(t)) {W : Scheme.{0}} (b : W ⟶ V) (p : W ⟶ pt),
      IsPullback b p f y.val → ∀ n, CurveRank p n →
      ∃ (S U Y : Scheme.{0}) (a : S ⟶ B) (j : U ⟶ V) (g : U ⟶ S) (i : Y ⟶ U)
        (z : C(a ≫ t)) (l : W ⟶ U),
        Etale a ∧ PreconnectedSpace C(a ≫ t) ∧ z.val ≫ a = y.val ∧
        IsElementaryFibration g ∧ IsPullback j g f a ∧ IsPullback l p g z.val ∧
        Etale i ∧ Surjective i ∧ DeckAction i (Fin n → ZMod m) ∧
        IsIntegral (pullback (i ≫ g) z.val)

/-- A numerical bound on a disc partition of each punctured curve. -/
@[expose] def CurveTiles : Prop :=
  ∀ {U : Scheme.{0}} (f : U ⟶ pt) (n : ℕ), CurveRank f n → Tiled C(f) n

/-- A model and a connected covering over a single fibre suffice. -/
theorem geometry_of_tiles (c : CurveTiles) {m : ℕ} (r : PointedCovers m) :
    CurveGeometry m := by
  intro V s d hv x hx
  obtain ⟨B, f, t, hf, ht, rfl⟩ := hv
  have := ht.smooth
  have := ht.dimension
  have := smooth_fibration hf
  have : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace t
  obtain ⟨y, hy⟩ := closed_lift t (f x) (f.closedPoints_subset_preimage_closedPoints hx)
  obtain ⟨W, b, p, hp, hb⟩ := fibre_fibration hf y.val
  obtain ⟨n, hn⟩ := exists_curve_rank p hp
  obtain ⟨S, U, Y, a, j, g, i, z, l, ha, hc, hz, hg, hsq, hl, hi, hs, tr, hI⟩ :=
    r f t hf y b p hb n hn
  have hj : Etale j := MorphismProperty.of_isPullback (P := @Etale) hsq.flip ha
  have e : a (z.val (IsLocalRing.closedPoint ℂ)) = f x := by
    change (z.val ≫ a) (IsLocalRing.closedPoint ℂ) = f x
    rw [hz, hy]
  obtain ⟨v, hv, -⟩ := Scheme.exists_preimage_of_isPullback hsq x _ e.symm
  have hd : SmoothOfRelativeDimension (0+d) (a ≫ t) := inferInstance
  rw [zero_add] at hd
  refine ⟨U, S, Y, j, g, a ≫ t, i, n, hj, ⟨v, hv⟩, hg, ?_, hd, ?_, hi, hs, tr,
    integral_over_one g (a ≫ t) i hg tr z hI⟩
  · rw [← Category.assoc, ← hsq.w, Category.assoc]
  · have := curve_metrizable p hp
    have := smooth_fibration hp
    have := smooth_strong p
    obtain ⟨u⟩ := fibre_homeo g (a ≫ t) l p z hl
    exact local_tiles_of_one _ (trivial_families g _ hg) (smooth_basis (a ≫ t))
      (F := C(p)) (c p n hn) z u

/-- Specialize to the two-disc criterion. -/
theorem geometry_of_pointed (c : CurveShapes) {m : ℕ} (r : PointedCovers m) :
    CurveGeometry m :=
  geometry_of_tiles (fun p n h => (c p n h).tiled) r

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
