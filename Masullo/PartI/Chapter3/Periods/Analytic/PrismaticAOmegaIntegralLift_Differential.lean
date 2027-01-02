module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Linear

/-!
# The divided differential

Paper: Complete I.3.5.3.1, p. 102 and A.7.6.11, p. 595. Dividing in degree i by the ith power
changes the compatibility equation by one factor of c. The source is assumed zero in negative
degrees.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open CategoryTheory Masullo.ADI.Scholze
variable {R : Type} [CommRing R] {c : R}

variable {X K : CochainComplex (ModuleCat.{0} R) ℤ}

/-- Hypotheses on the original map, before any division. -/
structure Data (c : R) (f : X ⟶ K) : Prop where
  negative : ∀ i < (0 : ℤ), Subsingleton (X.X i)
  regular : ∀ i, IsSMulRegular (K.X i) c
  divisible : ∀ i, Factors (c ^ i.toNat) (f.f i)

namespace Data

variable {f : X ⟶ K}

/-- Degree i divided by the prescribed power. -/
@[expose] def quotient (h : Data c f) (i : ℤ) : X.X i ⟶ K.X i :=
  divide ((h.regular i).pow i.toNat) (f.f i) (h.divisible i)

theorem quotient_eq (h : Data c f) (i : ℤ) (x : X.X i) :
    c ^ i.toNat • (h.quotient i).hom x = (f.f i).hom x :=
  divide_eq _ _ _ x

theorem differential (h : Data c f) (i : ℤ) (x : X.X i) :
    (K.d i (i+1)).hom ((h.quotient i).hom x) =
      c • (h.quotient (i+1)).hom ((X.d i (i+1)).hom x) := by
  by_cases hi : i < 0
  · have := h.negative i hi
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero, smul_zero]
  apply (h.regular (i+1)).pow i.toNat
  change c ^ i.toNat • (K.d i (i+1)).hom ((h.quotient i).hom x) =
    c ^ i.toNat • c • (h.quotient (i+1)).hom ((X.d i (i+1)).hom x)
  rw [← map_smul, quotient_eq, ← mul_smul, ← pow_succ,
    ← show (i+1).toNat = i.toNat + 1 by omega, quotient_eq]
  exact ConcreteCategory.congr_hom (f.comm i (i+1)) x

theorem cycle (h : Data c f) (i : ℤ) (x : X.X i) :
    (K.d (i+1) (i+1+1)).hom ((h.quotient (i+1)).hom ((X.d i (i+1)).hom x)) = 0 := by
  have hd : (X.d (i+1) (i+1+1)).hom ((X.d i (i+1)).hom x) = 0 :=
    ConcreteCategory.congr_hom (X.d_comp_d i (i+1) (i+1+1)) x
  rw [differential, hd, map_zero, smul_zero]

end Data

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
