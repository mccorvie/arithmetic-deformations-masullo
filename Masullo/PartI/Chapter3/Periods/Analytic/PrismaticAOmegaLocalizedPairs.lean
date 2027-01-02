module

public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalage
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Eta

/-!
# Recovering the degree factors of the logarithmic comparison

Paper: Complete, I.3.5.3.1, p. 102. The first projection of the pair
model acquires the degree factor under localization. The formula
continues to hold after raising the universe of the coefficient modules.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange

open CategoryTheory Masullo.ADI.Scholze Masullo.Complete.EInfinity.BEDecalage
open InvertMu
open scoped TensorProduct ChangeOfRings

variable {R : Type} [CommRing R] (μ : R)
local notation "x" => largeUp R μ
variable (S : Type 1) [CommRing S] [Algebra (LargeRing R) S] [IsLocalization.Away (largeUp R μ) S]
local notation "E" => enlarge R
local notation "L" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (algebraMap (LargeRing R) S)) (ComplexShape.up ℤ)

private theorem move {M : ModuleCat.{1} (LargeRing R)} (n : ℕ) (z : M) :
    (1 * ↑(parameter x S ^ (n : ℤ)) : S) ⊗ₜ[LargeRing R,algebraMap (LargeRing R) S] z =
      (1 : S) ⊗ₜ[LargeRing R,algebraMap (LargeRing R) S] (x ^ n • z) := by
  rw [mul_comm, zpow_natCast, Units.val_pow_eq_pow_val]
  have hv : (parameter x S).val = algebraMap (LargeRing R) S x := rfl
  rw [hv, ← map_pow]
  let := Module.compHom S (algebraMap (LargeRing R) S)
  exact TensorProduct.smul_tmul (x ^ n) (1 : S) z

variable {A D : CochainComplex (ModuleCat.{0} R) ℤ}

theorem localized_pairs (f : A ⟶ (etaComplex μ).obj D) (g : A ⟶ D)
    (hn : ∀ i : ℤ, i < 0 → Subsingleton (A.X i))
    (hs : ∀ (i : ℤ) (z : A.X i), μ ^ i.toNat • ((f.f i).hom z).val.1 = (g.f i).hom z) :
    (L).map ((E).map f ≫ (enlargeEtaIso μ).hom.app D) ≫
      (etaIso x S).hom.app ((E).obj D) = (L).map ((E).map g) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.ExtendScalars.hom_ext
  intro u
  obtain ⟨z⟩ := (show ULift.{1} (A.X i) from u)
  let w : etaTerm x ((E).obj D) i := (((enlargeEtaIso μ).hom.app D).f i).hom
    (ULift.up.{1} ((f.f i).hom z))
  refine (etaIso_hom_tmul x S ((E).obj D) i 1 w).trans ?_
  have hw : w.val.1 = ULift.up.{1} ((f.f i).hom z).val.1 :=
    enlargeEtaIso_fst μ D i _
  by_cases hi : i < 0
  · have := hn i hi
    have hz : z = 0 := Subsingleton.elim _ _
    subst z
    rw [hw, map_zero]
    change _ ⊗ₜ[LargeRing R,algebraMap (LargeRing R) S] (0 : ((E).obj D).X i) =
      (1 : S) ⊗ₜ[LargeRing R,algebraMap (LargeRing R) S] (show ((E).obj D).X i from ULift.up.{1} ((g.f i).hom 0))
    rw [map_zero, TensorProduct.tmul_zero]
    let := Module.compHom S (algebraMap (LargeRing R) S)
    exact (TensorProduct.tmul_zero _ _).symm
  · have ht : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (le_of_not_gt hi)
    have h := move μ S (M := ((E).obj D).X i) i.toNat w.val.1
    rw [ht] at h
    refine h.trans ?_
    have h₂ : x ^ i.toNat • w.val.1 = ULift.up.{1} ((g.f i).hom z) := by
      rw [hw, ← hs, ← map_pow]
      rfl
    exact congrArg (fun y : ((E).obj D).X i =>
      (1 : S) ⊗ₜ[LargeRing R,algebraMap (LargeRing R) S] y) h₂

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange
