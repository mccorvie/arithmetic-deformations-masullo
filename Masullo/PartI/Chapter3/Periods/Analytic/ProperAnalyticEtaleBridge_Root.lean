module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Inverse
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Etale
import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Root_Imports

/-!
# The finite étale cover representing a separable monic equation

Use the finite module topology. Neither the coefficients nor the root
are required to be integral in the chosen rings of integral elements.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open Masullo.Foundations.PrismaticSite.Analytification
open TauCeti Huber Polynomial CategoryTheory

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

/-- Affinoid representing roots of F over D. -/
structure RootChart (D : Test) (F : D.R[X]) where
  W : Test
  π : W.space ⟶ D.space
  finite : AdicSpace.IsFiniteEtale π
  z : W.R
  root : (F.map ρ(π)).eval z = 0
  lift : ∀ {B : Test} (a : B.space ⟶ D.space) (y : B.R), (F.map ρ(a)).eval y = 0 →
    ∃! g : B.space ⟶ W.space, g ≫ π = a ∧ ρ(g) z = y

/-- A separable monic equation over a strongly noetherian affinoid is
represented by an actual finite étale map of adic spaces. -/
theorem rootChart_exists (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R]
    (F : D.R[X]) (hm : F.Monic) (hs : F.Separable) : Nonempty (RootChart D F) := by
  let W := AdjoinRoot F
  have : Module.Finite D.R W := hm.finite_adjoinRoot
  have : Module.Free D.R W := hm.free_adjoinRoot
  have : Algebra.Etale D.R W := hm.etale_adjoinRoot_iff.mpr hs
  let _ : TopologicalSpace W := moduleTopology D.R W
  have : IsModuleTopology D.R W := ⟨rfl⟩
  have : IsTopologicalRing W := IsModuleTopology.isTopologicalRing D.R W
  have : IsTateRing W := IsTateRing.of_isModuleTopology (A := D.R)
  let _ : UniformSpace W := IsTopologicalAddGroup.rightUniformSpace W
  have : IsUniformAddGroup W := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _⟩ := isNaturallyComplete_iff.mp
    (IsNaturallyComplete.of_projective (A := D.R) (M := W))
  let a := Pair.finiteAlgebra.algebraHom D.pair W
  have ha := Pair.finiteAlgebra.isFiniteEtale_algebraHom D.pair W
  have he : a.toRingHom = AdjoinRoot.of F :=
    (Pair.finiteAlgebra.algebraHom_toRingHom D.pair W).trans (AdjoinRoot.algebraMap_eq F)
  have : IsStronglyNoetherian W :=
    ha.isFinite.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  let V := Test.ofStrong (D.pair.finiteAlgebra W)
  let π : V.space ⟶ D.space := Test.map a
  have hπ : ρ(π) = AdjoinRoot.of F := by
    rw [show Test.pull π = a from Test.pull_map (B := V) (C := D) a]
    exact he
  refine ⟨V, π, AdicSpace.isFiniteEtale_comapOfPair D.sheaf V.sheaf a ha,
    AdjoinRoot.root F, ?_, ?_⟩
  · erw [eval_map, hπ, AdjoinRoot.eval₂_root]
    rfl
  intro B b y hy
  rw [eval_map] at hy
  let l := AdjoinRoot.lift ρ(b) y hy
  have hl : l.comp a.toRingHom = ρ(b) := by
    rw [he]
    exact RingHom.ext fun _ => AdjoinRoot.lift_of hy
  obtain ⟨m, hm⟩ := ha.exists_hom (Test.pull b) l hl
  let g : B.space ⟶ V.space := Test.map m
  have hg : ρ(g) = l := by
    rw [show Test.pull g = m from Test.pull_map (B := B) (C := V) m]
    exact hm
  have hgb : g ≫ π = b := by
    apply Test.pull_injective
    apply Pair.Hom.ext
    erw [Test.pull_comp, Pair.Hom.toRingHom_comp, hg, hπ, ← he, hl]
  have hgy : ρ(g) (AdjoinRoot.root F) = y := by rw [hg]; exact AdjoinRoot.lift_root hy
  refine ⟨g, ⟨hgb, hgy⟩, fun k hk => Test.pull_injective (Pair.Hom.ext ?_)⟩
  refine AdjoinRoot.ringHom_ext ?_ (hk.2.trans hgy.symm)
  rw [← hπ]
  exact RingHom.ext fun x => (pull_comp_apply k π x).symm.trans
    ((congrArg (fun m : B.space ⟶ D.space => ρ(m) x) (hk.1.trans hgb.symm)).trans
      (pull_comp_apply g π x))

end Masullo.Complete.BettiLattices.ProperBeta
