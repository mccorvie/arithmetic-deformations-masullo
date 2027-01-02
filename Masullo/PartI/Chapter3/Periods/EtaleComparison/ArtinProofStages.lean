module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofLiftFirst
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkOfHigherDirectImage
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofNormalize

/-!
# Descending a class over the strict henselization to an étale stage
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
variable {S V : Scheme.{0}} (D : BigEtaleSite.{0})
  (f : V ⟶ S) (s : GeometricPoint S)
local notation "T(" hS ")" => strictHenselizationBaseChange D hS f s
local notation "L(" hS ")" => strictHenselizationToBase D S hS s
local notation "R(" X "," A ")" => Functor.obj (constantSheaf (Scheme.smallEtaleTopology X) Ab₁) A

/-- In the large Ext universe, every class on the strict localization
comes by normalized restriction from a pointed étale stage. -/
theorem stage_class [QuasiCompact f] [QuasiSeparated f] (hS : D.Contains S) (A : Ab₁)
    (x : Sheaf.H.{2} R(T(hS),A) 1) :
    ∃ (U : S.Etale) (u : strictHenselization D S hS s ⟶ U.left)
      (hu : u ≫ U.hom = (L(hS))) (v : Sheaf.H.{2} R(pullback f U.hom,A) 1),
      restrict_first (pullback.lift (pullback.fst f (L(hS))) (pullback.snd f (L(hS)) ≫ u)
        (by rw [Category.assoc, hu, pullback.condition])) v = x := by
  let a := strictHenselizationBaseChangeToSource D hS f s
  obtain ⟨x₀, rfl⟩ := read_first_surjective a A x
  obtain ⟨i, z, hz⟩ :=
    (isOfCoconeCohomologyColimit_strictHenselizationBaseChange D hS f s R(V,A) 1).exists_eq x₀
  let U := etaleNeighborhoodDirectedObj D S hS s i
  let w := etaleNeighborhoodDirectedPoint D S hS s i
  let u := strictHenselizationNeighborhoodLift D S hS s U w
  have hu : u ≫ U.hom = (L(hS)) := strictHenselizationNeighborhoodLift_comp D S hS s U w
  let k : (T(hS)) ⟶ pullback f U.hom :=
    pullback.lift (pullback.fst f (L(hS))) (pullback.snd f (L(hS)) ≫ u)
      (by rw [Category.assoc, hu, pullback.condition])
  let c := (strictHenselizationBaseChangeDirectedCone D hS f s).π.app i
  let b := strictHenselizationBaseChangeDirectedι D hS f s i
  have he : c = k ≫ (pullbackSymmetry f U.hom).hom := by
    change strictHenselizationBaseChangeEtaleLift D hS f s U w = _
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
      exact (pullback.lift_fst _ _ _).trans (pullback.lift_snd _ _ _).symm
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_fst _ _ _).symm
  have hc : a = c ≫ b := (strictHenselizationBaseChangeDirectedCone_π_app_ι D hS f s i).symm
  refine ⟨U, u, hu, restrict_first (pullbackSymmetry f U.hom).hom (read_first b A z),
    (restrict_first_comp _ k c he _).trans ?_⟩
  exact (read_first_transition b A c a hc z).trans (congrArg (read_first a A) hz)

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
