module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSiteClass
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofFibreCover
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPullTranslations
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSchemeValues

/-!
# Integrality of the fibre of a relative torsor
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
variable {X W B : Scheme.{0}} (l : W ⟶ X) {A : Ab₁} {p : ℕ} [Fact p.Prime]
local notation "G" => smallEtaleBaseChange l

/-- A primitive restriction detects connectedness of the scheme
obtained by base change of the representative. -/
theorem Represents.integral_restriction [Module (ZMod p) A]
    {P : AbelianTorsor ((constantSheaf X.smallEtaleTopology Ab₁).obj A)}
    {U : X.Etale} {s : P.val.presheaf.obj (op U)} (r : Represents A P U s)
    [IsFinite U.hom] (t : W ⟶ pt) [Smooth t] [ConnectedSpace W]
    (h : Primitive p (restrict_first l (torsor_class P))) :
    IsIntegral (pullback U.hom l) := by
  have := r.surjective
  have : Surjective ((G).obj U).hom := inferInstanceAs (Surjective (pullback.snd U.hom l))
  have : IsFinite ((G).obj U).hom := inferInstanceAs (IsFinite (pullback.snd U.hom l))
  obtain ⟨σ, hσ, h₀, ha, -, trans⟩ := r.coordinates
  let τ (a : A) := (G).map (σ a)
  have ht : τ 0 = 𝟙 _ := by rw [show τ 0 = (G).map (σ 0) from rfl, h₀, (G).map_id]
  have ht₂ (a b : A) : τ (a+b) = τ b ≫ τ a := by
    dsimp only [τ]
    rw [ha, Functor.map_comp]
  by_contra hn
  obtain ⟨χ, g, hc, hg⟩ := label_of_disconnected τ t p ht ht₂ (pull_transitive l σ trans) hn
  obtain ⟨b, hb⟩ := scheme_label (AddCommGrpCat.of (ULift.{1} (ZMod p))) τ (⇑χ) g hg
  exact hc (h χ (r.kills_restriction l χ σ hσ b hb))

private theorem integral_paste {Y : Scheme.{0}} (i : Y ⟶ X) (t : W ⟶ pt)
    (g : X ⟶ B) (z : pt ⟶ B) (hl : IsPullback l t g z)
    [IsIntegral (pullback i l)] : IsIntegral (pullback (i ≫ g) z) := by
  let e := ((IsPullback.of_hasPullback i l).paste_vert hl).isoPullback
  have : Nonempty ↥(pullback (i ≫ g) z) := ⟨e.hom (Classical.arbitrary _)⟩
  exact isIntegral_of_isOpenImmersion e.inv

/-- A class over the total space whose restriction is primitive
provides the required algebraic action and an integral chosen fibre. -/
theorem connected_over_fibre (t : W ⟶ pt) [Smooth t] [ConnectedSpace W]
    (g : X ⟶ B) (z : pt ⟶ B) (hl : IsPullback l t g z) {n : ℕ}
    {x : Sheaf.H.{2} ((constantSheaf X.smallEtaleTopology Ab₁).obj
      (AddCommGrpCat.of (Fin n → ULift.{1} (ZMod p)))) 1}
    (h : Primitive p (restrict_first l x)) :
    ∃ U : X.Etale, IsFinite U.hom ∧ Surjective U.hom ∧
      DeckAction U.hom (Fin n → ZMod p) ∧ IsIntegral (pullback (U.hom ≫ g) z) := by
  let D := AddCommGrpCat.of (Fin n → ULift.{1} (ZMod p))
  let e : (Fin n → ZMod p) ≃+ D := AddEquiv.piCongrRight (fun _ => AddEquiv.ulift.symm)
  have : Finite D := Finite.of_surjective e e.surjective
  let : Module (ZMod p) D :=
    inferInstanceAs (Module (ZMod p) (Fin n → ULift.{1} (ZMod p)))
  obtain ⟨P, rfl⟩ := torsor_class_surjective x
  obtain ⟨U, s, hu, r⟩ := finite_representative D P
  have hI := r.integral_restriction l t h
  exact ⟨U, hu, r.surjective, r.action e, integral_paste l U.hom t g z hl⟩

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
