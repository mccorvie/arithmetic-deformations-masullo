module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofCharacterClass
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofTransitive
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSchemeValues

/-!
# Connectedness detected by characters of a torsor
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
variable {X : Scheme.{0}} {A : Ab₁}
local notation "J" => Scheme.smallEtaleTopology X
local notation "H" => Functor.obj (constantSheaf J Ab₁) A

/-- Every nonzero character to the prime field detects this class. -/
@[expose] def Primitive (p : ℕ) (x : Sheaf.H.{2} (H) 1) : Prop :=
  ∀ χ : A ⟶ AddCommGrpCat.of (ULift.{1} (ZMod p)),
    Sheaf.H.map.{2} ((constantSheaf J Ab₁).map χ) 1 x = 0 → χ = 0

/-- A finite representative of a primitive torsor over a connected
smooth complex scheme is integral. -/
theorem Represents.integral {P : AbelianTorsor ((constantSheaf X.smallEtaleTopology Ab₁).obj A)}
    {U : X.Etale} {s : P.val.presheaf.obj (op U)} (r : Represents A P U s)
    [IsFinite U.hom] (t : X ⟶ pt) [Smooth t] [ConnectedSpace X]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] (h : Primitive p (torsor_class P)) :
    IsIntegral U.left := by
  have := r.surjective
  obtain ⟨σ, hσ, h₀, ha, -, trans⟩ := r.coordinates
  by_contra hn
  obtain ⟨χ, g, hc, hg⟩ := label_of_disconnected σ t p h₀ ha trans hn
  obtain ⟨b, hb⟩ := scheme_label (AddCommGrpCat.of (ULift.{1} (ZMod p))) σ (⇑χ) g hg
  exact hc (h χ (r.kills_character χ σ hσ b hb))

/-- Realize a primitive class by a connected cover, with the
action indexed by any chosen small model of the coefficient group. -/
theorem connected_deck_of_primitive (t : X ⟶ pt) [Smooth t] [ConnectedSpace X]
    {p : ℕ} [Fact p.Prime] [Finite A] [Module (ZMod p) A] {x : Sheaf.H.{2} (H) 1}
    (h : Primitive p x) {D : Type} [AddCommGroup D] (e : D ≃+ A) :
    ∃ U : X.Etale, IsFinite U.hom ∧ Surjective U.hom ∧ IsIntegral U.left ∧
      DeckAction U.hom D := by
  obtain ⟨P, rfl⟩ := torsor_class_surjective x
  obtain ⟨U, s, hu, r⟩ := finite_representative A P
  exact ⟨U, hu, r.surjective, r.integral t h, r.action e⟩

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
