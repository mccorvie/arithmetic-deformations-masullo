module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofNormalize
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPaste
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineChartVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.BaseChangeEtaleLocal
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Comparison in a common smooth chart

Over the complex numbers both members of the pair map to the same
model. Smooth base change for the chart and for its composite gives
the desired comparison by cancellation.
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


local notation "A(" m ")" => AddCommGrpCat.of (ULift (ZMod m) : Type 1)
local notation "F(" X "," m ")" => Functor.obj (constantSheaf (Scheme.smallEtaleTopology X) Ab₁) A(m)

section
variable {D E V W Y Z : Scheme.{0}} (j : V ⟶ D) (a : E ⟶ D) (k : W ⟶ E) (b : W ⟶ V)
  (m : ℕ) [NeZero m]

private theorem killed_constant (X : Scheme.{0}) : m • 𝟙 F(X,m) = 0 := by
  have h : m • 𝟙 A(m) = 0 := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ULift.ext
    change m • x.down = (0 : ZMod m)
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let G := constantSheaf X.smallEtaleTopology Ab₁
  have : G.Additive := (smallEtaleConstantAdj X).left_adjoint_additive
  have hc := congrArg G.map h
  rw [G.map_nsmul, G.map_id, G.map_zero] at hc
  exact hc

/-- Smooth base change for the specified constant coefficient sheaf. -/
theorem smooth_constant_change [Smooth a] [QuasiCompact j] [QuasiSeparated j]
    (s : D ⟶ pt) (sq : IsPullback k b a j) (n : ℕ) :
    IsIso ((higherBaseChangeMapAb a j k b sq.w n).app F(V,m)) := by
  have u : IsUnit (m : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne _))
  have hu : IsUnit ((m : ℤ) : Γ(D, ⊤)) := by
    exact_mod_cast Purity.isUnit_natCast_globalSections_of_over (ℓ := m) s u
  exact SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth a k b j sq F(V,m)
    (fun t x => ⟨m, Nat.pos_of_ne_zero (NeZero.ne m), hu,
      Purity.nsmul_eq_zero_stalk_of_nsmul_id (killed_constant m V) t x⟩) n

/-- Cancel smooth base change for the model open immersion in two
cartesian squares. The map between the charts need not be smooth. -/
theorem chart_change (sq : IsPullback k b a j) (z : Z ⟶ Y) [QuasiCompact z]
    [QuasiSeparated z] (s : Y ⟶ pt) (g : D ⟶ Y) [Smooth g] [Smooth (a ≫ g)]
    (l : V ⟶ Z) (ht : IsPullback j l g z) (n : ℕ) :
    IsIso ((higherBaseChangeMapAb a j k b sq.w n).app F(V,m)) := by
  have h₁ := smooth_constant_change z g j l m s ht n
  have h₂ := smooth_constant_change z (a ≫ g) k (b ≫ l) m s (sq.paste_vert ht) n
  have h := isIso_higherBaseChangeMapAb_app_of_paste_left z j k g a l b ht.w sq.w n
    F(Z,m) h₂ (Functor.map_isIso _ _)
  exact iso_at _ ((smallEtalePullbackAbConstantIso l).app A(m)) h

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
