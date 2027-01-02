module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofRegular
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.TorsorUnderConstantSheaf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.MainstreamRepresentability

/-!
# Representing finite constant torsors on the small étale site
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
variable {X : Scheme.{0}} (A : Ab₁)
local notation "J" => Scheme.smallEtaleTopology X
local notation "H" => Functor.obj (constantSheaf J Ab₁) A

/-- A representative with its universal section. -/
@[expose] def Represents (P : AbelianTorsor (H)) (U : X.Etale)
    (s : P.val.presheaf.obj (op U)) : Prop :=
  ∀ V : X.Etale, Function.Bijective (fun i : V ⟶ U => P.val.presheaf.map i.op s)

/-- Use finite local constancy of the torsor and transport its
representative to the actual small étale site. -/
theorem finite_representative [Finite A] (P : AbelianTorsor (H)) :
    ∃ (U : X.Etale) (s : P.val.presheaf.obj (op U)), IsFinite U.hom ∧ Represents A P U s := by
  let F : Sheaf J (Type 1) := ⟨P.val.presheaf, P.val.isSheaf⟩
  have : Stacks.ConstantSheaf.IsFiniteLocallyConstant J F :=
    isFiniteLocallyConstant_abelianTorsor_constantSheaf (J) A P
  obtain ⟨U, hu, ⟨e⟩⟩ := exists_isFinite_iso_uliftYoneda_of_isFiniteLocallyConstant F
  let s := e.inv.hom.app (op U) (ULift.up (𝟙 U))
  refine ⟨U, s, hu, ?_⟩
  intro V
  have h : (fun i : V ⟶ U => P.val.presheaf.map i.op s) =
      (fun i : V ⟶ U => e.inv.hom.app (op V) (ULift.up i)) := by
    funext i
    have q := congrArg (fun g : ((J).uliftYoneda.{1}.obj U).obj.obj (op U) ⟶ F.obj.obj (op V) =>
      g (ULift.up (𝟙 U))) (e.inv.hom.naturality i.op)
    change e.inv.hom.app (op V) (ULift.up (i ≫ 𝟙 U)) = _ at q
    rw [Category.comp_id] at q
    exact q.symm
  rw [h]
  have := (sheafToPresheaf (J) (Type 1)).map_isIso e.inv
  exact (ConcreteCategory.bijective_of_isIso (e.inv.hom.app (op V))).comp
    (Equiv.ulift.symm.bijective)

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
