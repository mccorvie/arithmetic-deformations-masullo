module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPrimitive
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofKummer
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofVectors
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Finite étale covers on a single punctured curve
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


section
variable {X : Scheme.{0}} (t : X ⟶ pt) {n : ℕ}
local notation "J" => Scheme.smallEtaleTopology X
local notation "V(" p ")" => AddCommGrpCat.of (Fin n → (ULift (ZMod p) : Type 1))

/-- The vector formed by a basis of first étale cohomology. -/
theorem CurveRank.primitive (h : CurveRank t n) (p : ℕ) [Fact p.Prime] :
    ∃ x : Sheaf.H.{2} ((constantSheaf J Ab₁).obj V(p)) 1, Primitive p x := by
  have : (constantSheaf J Ab₁).Additive :=
    (constantSheafAdj (J) Ab₁ (etaleTerminal X)).left_adjoint_additive
  exact universal_vector p (constantSheaf J Ab₁ ⋙ Sheaf.functorH.{2} (J) 1)
    (h.etale_count t p)

/-- Every punctured smooth projective curve of the indicated rank
has an integral finite étale cover with the prescribed translations. -/
theorem CurveRank.connected_cover (h : CurveRank t n) (p : ℕ) [Fact p.Prime] :
    ∃ U : X.Etale, IsFinite U.hom ∧ Surjective U.hom ∧ IsIntegral U.left ∧
      DeckAction U.hom (Fin n → ZMod p) := by
  obtain ⟨hi, hd⟩ := elementary_curve t h.elementary
  have := SmoothOfRelativeDimension.smooth 1 t
  obtain ⟨x, hx⟩ := h.primitive t p
  let e : (Fin n → ZMod p) ≃+ V(p) := AddEquiv.piCongrRight (fun _ => AddEquiv.ulift.symm)
  have : Finite V(p) := Finite.of_surjective e e.surjective
  let : Module (ZMod p) V(p) :=
    inferInstanceAs (Module (ZMod p) (Fin n → ULift.{1} (ZMod p)))
  exact connected_deck_of_primitive t hx e

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
