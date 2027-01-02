module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPaste
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleRestrictionInverseImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.ConstantCoefficientsCohomologyUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleForgetBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule

/-!
# Constant module model for the lifted cyclic coefficient group
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance high] AlgebraicGeometry.Scheme.hasSheafify_smallEtaleTopology
attribute [local instance high] AlgebraicGeometry.Scheme.wEqualsLocallyBijective_smallEtaleTopology

section
variable {V D : Scheme.{0}} (j : V ⟶ D) [IsOpenImmersion j] (m : ℕ) [NeZero m]

/-- A locally constant module of finite type on the compactification
whose restriction has the required underlying abelian sheaf. -/
theorem scalar_model :
    ∃ M : EtaleModules.{0,0} (ZMod m) D, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant
      (ZMod m) D.smallEtaleTopology M ∧
      Nonempty ((etaleModuleForgetAb.{0,0} (ZMod m) V).obj
        ((etaleModuleRestriction.{0,0} (ZMod m) j).obj M) ≅
        (constantSheaf V.smallEtaleTopology AddCommGrpCat.{1}).obj
          (AddCommGrpCat.of (ULift.{1} (ZMod m)))) := by
  let A := ModuleCat.of (ZMod m) (ULift.{1} (ZMod m))
  let M := (constantSheaf D.smallEtaleTopology (ModuleCat.{1} (ZMod m))).obj A
  have h : ModuleCat.isFG (ZMod m) A := by
    have : Finite A := inferInstanceAs (Finite (ULift.{1} (ZMod m)))
    exact Module.Finite.of_finite
  refine ⟨M, Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ A h, ?_⟩
  let e := (etaleModuleForgetConstantSheafIsoGeneral (ZMod m) D).app A
  exact ⟨(etaleModuleForgetAb.{0,0} (ZMod m) V).mapIso
      ((etaleModuleInverseImageRestrictionIso.{0,0} (ZMod m) j).app M).symm ≪≫
    ((etaleModuleForgetInverseImageIso.{0,0} (ZMod m) j).app M).symm ≪≫
    (etaleAbelianInverseImage.{0,0} j).mapIso e ≪≫
    (etaleAbelianInverseImageConstantIso.{0,0} j).app _⟩

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
