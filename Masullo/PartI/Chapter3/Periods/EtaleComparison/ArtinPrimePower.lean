module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinPrimePower_Sequence
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinPrimePower_Constants

/-!
# Reduction of the Artin input to mod p

Paper: Complete I.3.5.3.2, p. 103, via SGA 4, Exposé XVI, Theorem 4.1.
Only the canonical comparison for a constant cyclic group of prime order
is needed on each complex fibre. All transition maps are the original ones.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison
open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Et(" X ")" => Sheaf (Scheme.smallEtaleTopology X) Ab₁
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal


namespace PrimePowerArtin

variable {X : Scheme.{0}} (s : X ⟶ pt) (p : Nat.Primes)

local notation "Z(" k ")" => Functor.obj (constantSheaf (Scheme.smallEtaleTopology X) Ab₁) (coeff p k)

/-- Bijectivity of the actual comparison on the constant sheaf with p elements. -/
@[expose] def ModPrime : Prop :=
  ∀ n, Function.Bijective (imageClass s Z(1) n)

private theorem zero_level (n : ℕ) : Function.Bijective (imageClass s Z(0) n) := by
  have z : IsZero (coeff p 0) := by
    have : Subsingleton (coeff p 0) := by
      change Subsingleton (ULift.{1} (ZMod (p.val ^ 0)))
      rw [pow_zero]
      infer_instance
    exact AddCommGrpCat.isZero_of_subsingleton _
  have u := (constantSheaf X.smallEtaleTopology Ab₁).map_isZero z
  have hx : Subsingleton (Sheaf.H.{2} Z(0) n) :=
    AddCommGrpCat.subsingleton_of_isZero ((Sheaf.functorH.{2,1} X.smallEtaleTopology n).map_isZero u)
  have hy : Subsingleton (Sheaf.H.{2} ((inverseImage s).obj Z(0)) n) :=
    AddCommGrpCat.subsingleton_of_isZero
      ((Sheaf.functorH.{2,1} (Opens.grothendieckTopology (complexPointSpace s)) n).map_isZero ((inverseImage s).map_isZero u))
  exact ⟨fun _ _ _ => hx.elim _ _, fun y => ⟨0, hy.elim _ _⟩⟩

/-- The conclusion applies to every exponent, including the trivial coefficient group. -/
theorem all_levels (h : ModPrime s p) (k n : ℕ) :
    Function.Bijective (imageClass s Z(k) n) := by
  induction k generalizing n with
  | zero => exact zero_level s p n
  | succ k ih =>
    have : PreservesFiniteLimits (constantSheaf X.smallEtaleTopology Ab₁) := by
      unfold constantSheaf
      infer_instance
    have t := (shortExact p k).map_of_exact (constantSheaf X.smallEtaleTopology Ab₁)
    exact imageClass_extension s t h ih n

end PrimePowerArtin
end Masullo.Complete.BettiLattices.EtaleComparison
