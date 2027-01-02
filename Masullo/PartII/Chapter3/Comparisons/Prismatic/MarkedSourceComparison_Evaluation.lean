module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Changes
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Resolution
import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagonal

/-!
# Evaluation of the common Čech–Alexander cover

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. The identity restriction on
generators compares the evaluations into any two marked Adams diagrams.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory AlgebraicGeometry CrystallineTower.Marked CrystallineTower

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  (M M₁ : MarkedFamily p N f)

/-- The reference family only supplies restrictions on the fixed cover. Their
uniqueness follows from `Matches.unique`. -/
def sourceReference (p : Nat.Primes) (N : Normalization G)
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] : MarkedFamily p N f :=
  ⟨fun C => (markedDiagram_exists p N C).choose, fun C => (markedDiagram_exists p N C).choose_spec⟩

local notation "M₀" => sourceReference p N f

/-- Evaluation with a fixed source on the full chart category. -/
@[expose] def sourceEvaluation : resolution M₀ ⟶ M.charts where
  app C := (evaluation M).app C
  naturality C D g := by
    have h := (changeCover_matches M₀ g).unique (changeCover_matches M g)
    exact (congrArg (· ≫ evaluate M D) h).trans ((evaluation M).naturality g)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Evaluation commutes with
the change preserving the polynomial variables, simultaneously on all pairs. -/
theorem sourceEvaluation_change :
    Functor.uncurry.map (sourceEvaluation M) ≫ M.change M₁ =
      Functor.uncurry.map (sourceEvaluation M₁) := by
  apply NatTrans.ext
  funext i
  obtain ⟨C, t⟩ := i
  let g := 𝟙 C
  obtain ⟨r, a, d, hr, ha, _, hx, h⟩ := evaluation_restriction (Finite.restriction g)
    (MarkedFamily.restriction_generators g) (cover p N C) (M.diagram C) (cover p N C)
    (M₁.diagram C) (cover_spec p N C) (M.adams C) (cover_spec p N C) (M₁.adams C)
    _ (evaluate_spec M C) _ (evaluate_spec M₁ C)
  have h₀ : Matches g a := ⟨r, hr, ha⟩
  rw [h₀.unique matches_id, Category.id_comp] at h
  have hd : d.app t = (M.change M₁).app (C,t) := by
    apply Interpolation.HodgeTateSpectral.adams_ext (M.diagram C) (M₁.diagram C)
      (M.adams C) (M₁.adams C) t t (C.envelope_flat t.len N)
    intro v
    refine (hx t v).trans (Eq.trans ?_ (M.change_keepsLabels M₁ (C,t) v).symm)
    exact congrArg (fun z => (M₁.diagram C).polynomialMap (M₁.adams C) t (MvPolynomial.X z))
      (Prod.ext rfl (Subtype.ext (restriction_id v.2.val)))
  exact (congrArg ((evaluate M C).app t ≫ ·) hd.symm).trans (NatTrans.congr_app h t)

/-- The specified inverse of change is the change in the other direction. -/
@[expose] def sourceChange : M.algebras ≅ M₁.algebras where
  hom := M.change M₁
  inv := M₁.change M
  hom_inv_id := (M.change_trans M₁ M).trans M.change_refl
  inv_hom_id := (M₁.change_trans M M₁).trans M₁.change_refl

/-- The square is characterized solely by preservation of the labels. -/
theorem sourceEvaluation_keepsLabels {a : M.algebras ⟶ M₁.algebras}
    (ha : MarkedFamily.KeepsLabels a) :
    Functor.uncurry.map (sourceEvaluation M) ≫ a = Functor.uncurry.map (sourceEvaluation M₁) := by
  rw [M.keepsLabels_unique M₁ ha (M.change_keepsLabels M₁), sourceEvaluation_change]

end Masullo.ADIV.PrimeComparison.MarkedDescent
