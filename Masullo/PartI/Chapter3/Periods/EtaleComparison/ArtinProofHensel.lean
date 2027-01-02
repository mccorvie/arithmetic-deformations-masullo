module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofLiftFirst
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.StrictHenselizationCriterion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictlyHenselianStrictHenselization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedPointDirectSumCohomology

/-!
# Passing from higher base change to a strict henselian neighbourhood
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


open AlgebraicGeometry.Scheme

section
variable {S V W : Scheme.{0}} (f : V ⟶ S) (y : pt ⟶ S) (p : W ⟶ pt) (b : W ⟶ V)
  [QuasiCompact f] [QuasiSeparated f] (A : Ab₁)
local notation "F" => Functor.obj (constantSheaf (Scheme.smallEtaleTopology V) Ab₁) A

/-- Base change in degree one suffices on scalar coefficients. -/
@[expose] def FirstChange (hb : IsPullback b p f y) : Prop :=
  IsIso ((higherBaseChangeMapAb y f p b hb.w.symm 1).app (F))

/-- The geometric point defined by the identity on the complex point. -/
@[expose] def complex_geometric : GeometricPoint pt where
  residueField := ℂ
  hom := 𝟙 pt

/-- The complex point is already strictly henselian. -/
theorem point_iso (D : BigEtaleSite.{0}) (hD : D.Contains pt) :
    IsIso (strictHenselizationToBase D (pt) hD complex_geometric) := by
  have := StrictlyHenselianLocalRing.of_isSepClosed ℂ
  apply isIso_strictHenselizationToBase_of_strictlyHenselian D ℂ hD
  exact Subsingleton.elim _ _

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
