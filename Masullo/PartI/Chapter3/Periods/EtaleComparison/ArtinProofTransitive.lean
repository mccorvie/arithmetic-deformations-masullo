module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofGeometricAction
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofOrbit
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Transitivity on components of the representing scheme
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
variable {X : Scheme.{0}} {U : X.Etale} {A : Ab₁}
  (σ : A → (U ⟶ U))

private theorem orbit_on_points
    (trans : ∀ (V : X.Etale) (f g : V ⟶ U) (v : V.left),
      ∃ (W : X.Etale) (i : W ⟶ V) (a : A), v ∈ Set.range i.left ∧ i ≫ f ≫ σ a = i ≫ g)
    (y z : U.left) (e : U.hom y = U.hom z) : ∃ d : A, (σ d).left y = z := by
  let r : U ⟶ Scheme.Etale.mk (𝟙 X) :=
    MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial
  have hq : IsPullback (pullback.fst r r).left (pullback.snd r r).left r.left r.left :=
    ((IsPullback.of_hasPullback r r).map (Scheme.Etale.forget X)).map (Over.forget X)
  obtain ⟨v, hv, hw⟩ := Scheme.exists_preimage_of_isPullback hq y z e
  obtain ⟨W, i, a, ⟨w, rfl⟩, ha⟩ := trans _ (pullback.fst r r) (pullback.snd r r) v
  refine ⟨a, ?_⟩
  have h : (σ a).left ((pullback.fst r r).left (i.left w)) =
      (pullback.snd r r).left (i.left w) :=
    congrArg (fun g : W ⟶ U => g.left w) ha
  rw [hv, hw] at h
  exact h

/-- If a finite étale torsor over a connected smooth complex scheme
is disconnected, it admits a nontrivial equivariant label. -/
theorem label_of_disconnected (t : X ⟶ pt) [Smooth t] [ConnectedSpace X]
    [IsFinite U.hom] [Surjective U.hom] (p : ℕ) [Fact p.Prime] [Module (ZMod p) A]
    (h₀ : σ 0 = 𝟙 U) (ha : ∀ a b, σ (a+b) = σ b ≫ σ a)
    (trans : ∀ (V : X.Etale) (f g : V ⟶ U) (v : V.left),
      ∃ (W : X.Etale) (i : W ⟶ V) (a : A), v ∈ Set.range i.left ∧ i ≫ f ≫ σ a = i ≫ g)
    (hn : ¬ IsIntegral U.left) :
    ∃ (χ : A ⟶ AddCommGrpCat.of (ULift.{1} (ZMod p)))
      (g : LocallyConstant U.left (ULift.{1} (ZMod p))),
      χ ≠ 0 ∧ ∀ d y, g ((σ d).left y) = χ d + g y := by
  let i : U.left ⟶ X := U.hom
  obtain ⟨v, -⟩ := U.hom.surjective (Classical.arbitrary X)
  have ho := Stacks.Chow.isOpen_connectedComponent_of_smooth (U.hom ≫ t)
  have hnc : ¬ PreconnectedSpace U.left := by
    intro h
    have : ConnectedSpace U.left := { toNonempty := ⟨v⟩ }
    exact hn (Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (U.hom ≫ t))
  have ht (y : U.left) : ∃ d : A, (σ d).left v ∈ connectedComponent y := by
    have hc : IsClopen (i '' connectedComponent y) :=
      ⟨U.hom.isClosedMap _ isClosed_connectedComponent, U.hom.isOpenMap _ (ho y)⟩
    have h : U.hom v ∈ i '' connectedComponent y := by
      rw [hc.eq_univ (connectedComponent_nonempty.image i)]
      exact Set.mem_univ _
    obtain ⟨z, hz, he⟩ := h
    obtain ⟨d, hd⟩ := orbit_on_points σ trans v z he.symm
    exact ⟨d, hd.symm ▸ hz⟩
  obtain ⟨χ, g, hχ, hg⟩ := component_character p (fun d y => (σ d).left y)
    (fun d => (σ d).left.continuous) (fun y => by rw [h₀]; rfl)
    (fun a b y => by rw [ha]; rfl) ho v ht hnc
  let ψ := AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp χ.toAddMonoidHom)
  refine ⟨ψ, LocallyConstant.map ULift.up g, ?_, ?_⟩
  · intro he
    apply hχ
    ext x
    exact congrArg ULift.down (ConcreteCategory.congr_hom he x)
  · intro d y
    apply ULift.ext
    exact hg d y

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
