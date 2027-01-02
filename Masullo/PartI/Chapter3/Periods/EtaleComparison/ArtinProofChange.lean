module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofGeometricLift
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofLinearLift
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofCube
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofScalarModel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.ModuleBaseChangeFromAbelian
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# Base change along the complex point of an elementary fibration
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


attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section
variable {V D E W S T : Scheme.{0}} (y : T ⟶ S) (q : D ⟶ S) (r : E ⟶ T)
  (a : E ⟶ D) (j : V ⟶ D) [IsOpenImmersion j] (k : W ⟶ E) (b : W ⟶ V)
  (m : ℕ) [NeZero m]

private theorem paste_cyclic [IsProper q] (ha : IsPullback a r q y) (hb : IsPullback b k j a)
    (p : W ⟶ T) (hp : p = k ≫ r) (e : p ≫ y = b ≫ j ≫ q)
    (F : Sheaf V.smallEtaleTopology AddCommGrpCat.{1})
    (M : EtaleModules.{0,0} (ZMod m) V)
    (u : (etaleModuleForgetAb.{0,0} (ZMod m) V).obj M ≅ F)
    (h : ∀ d, IsIso ((higherBaseChangeMapAb a j k b hb.w.symm d).app F)) (n : ℕ) :
    IsIso ((higherBaseChangeMapAb y (j ≫ q) p b e n).app F) := by
  let U := etaleModuleForgetAb.{0,0} (ZMod m) V
  let Z := DerivedCategory.Plus.singleFunctor (Sheaf V.smallEtaleTopology AddCommGrpCat.{1}) 0
  let K := (DerivedCategory.Plus.singleFunctor _ 0).obj M
  let v₀ : U.mapDerivedCategoryPlus.obj K ≅ Z.obj (U.obj M) :=
    DerivedCategory.Plus.ι.preimageIso ((U.mapDerivedCategorySingleFunctor 0).app M)
  let v := v₀ ≪≫ Z.mapIso u
  have h₀ := isIso_smallEtaleDerivedBaseChangeAb_app_single_of_forall a j k b hb.w.symm F h
  have h₁ := paste_proper y q r a j k b m ha hb (j ≫ q) rfl p hp e K (iso_at _ v.symm h₀)
  have h₂ : IsIso ((smallEtaleDerivedBaseChangeAb y (j ≫ q) p b e).app (Z.obj F)) :=
    iso_at _ v h₁
  rw [isIso_higherBaseChangeMapAb_app_iff]
  exact Functor.map_isIso _ _

end

section
variable {V D Z S W : Scheme.{0}} (t : S ⟶ pt) [Smooth t] (q : D ⟶ S)
  [SmoothOfRelativeDimension 1 q] [IsProper q] (j : V ⟶ D) [IsOpenImmersion j]
  (i : Z ⟶ D) [IsClosedImmersion i] [Etale (i ≫ q)]

include i in
/-- Over the standard compactification and an arbitrary cartesian
fibre, base change holds in every degree for cyclic coefficients. -/
theorem change_compactified (e : Set.range i.base = (Set.range j.base)ᶜ) (m : ℕ) [NeZero m]
    (y : C(t)) (b : W ⟶ V) (p : W ⟶ pt) (hb : IsPullback b p (j ≫ q) y.val) (n : ℕ) :
    IsIso ((higherBaseChangeMapAb y.val (j ≫ q) p b hb.w.symm n).app
      ((constantSheaf V.smallEtaleTopology Ab₁).obj (AddCommGrpCat.of (ULift.{1} (ZMod m))))) := by
  obtain ⟨k, hk, hp, h, -, -⟩ := boundary_fibre j q i e y.val b p hb
  let a := pullback.fst q y.val
  let r := pullback.snd q y.val
  have ha := IsPullback.of_hasPullback q y.val
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian (q ≫ t)
  have : QuasiCompact k := MorphismProperty.of_isPullback (P := @QuasiCompact) h inferInstance
  have c := common_charts t q y a r ha j i e
  obtain ⟨M, -, ⟨u⟩⟩ := scalar_model j m
  exact paste_cyclic y.val q r a j k b m ha h p hp.symm hb.w.symm _ _ u
    (change_on_charts j a k b m h.flip (q ≫ t) c) n

end

/-- Every elementary fibration over a smooth complex base satisfies
first base change with cyclic coefficients at complex points. -/
theorem cyclic_change (m : ℕ) [NeZero m] :
    ChangesFirst (AddCommGrpCat.of (ULift.{1} (ZMod m))) := by
  intro V S f t _ hf y W b p hb
  obtain ⟨D, Z, j, q, i, hj, rfl, hq, hp, _, hi, _, e, _, he, _⟩ := hf.exists_compactification
  have : IsProper q := isProper_of_isProjectiveMorphism q hp
  exact change_compactified t q j i e m y b p hb 1

/-- Scalar lifting to a pointed étale base neighbourhood. -/
theorem lifts_cyclic (m : ℕ) [NeZero m] :
    LiftsFirst (AddCommGrpCat.of (ULift.{1} (ZMod m))) :=
  ChangesFirst.lifts (cyclic_change m)

/-- The finite covers over a neighbourhood of the chosen fibre
exist for every prime, independently of the topological model. -/
theorem pointed_prime (q : ℕ) [Fact q.Prime] : PointedCovers q :=
  pointed_of_lifts q (LiftsFirst.power (lifts_cyclic q))

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
