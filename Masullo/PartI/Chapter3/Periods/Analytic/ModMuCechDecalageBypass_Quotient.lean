module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Resolution
import StacksFrontier.Algebra.Homology.RightDerivedDelta
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.DerivedFunctorAdditive

/-!
# Comparison using a single quotient

The connecting homomorphism in the category of modules is linear.
Consequently it carries annihilation on positive cohomology of the
quotient to annihilation on the torsion in the next degree. In degree
one we use surjectivity on sections.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits
open Stacks.Cohomology.RightDerivedDelta
open ModMuBypass.Coefficient

variable {R : Type 1} [CommRing R] (p : ℕ) (a : ℕ → R)
  {A : Type 2} [Category.{1} A] [Abelian A] [EnoughInjectives A]

variable (U : A ⥤ ModuleCat.{1} R) [U.Additive] [PreservesFiniteLimits U]

private theorem epi_zero {X T : A} (g : X ⟶ T) (he : Epi (U.map g)) :
    Epi ((U.rightDerived 0).map g) := by
  let e := U.rightDerivedZeroIsoSelf
  apply (epi_comp_iff_of_isIso _ (e.hom.app T)).mp
  rw [e.hom.naturality]
  exact epi_comp _ _

private theorem quotient_torsion {X T : A} (g : X ⟶ T) (he : Epi (U.map g))
    (w : (p • 𝟙 X) ≫ g = 0) (hs : (ShortComplex.mk _ _ w).ShortExact)
    (h : ∀ i : ℕ, 0 < i → ∀ n (x : (U.rightDerived i).obj T), a n • x = 0)
    (i n : ℕ) (x : (U.rightDerived (i+1)).obj X) (hx : p • x = 0) : a n • x = 0 := by
  let d := (horseshoe hs).delta U i
  have hex := (horseshoe hs).exact_composableArrows₅ U i
  have hf : (U.rightDerived (i+1)).map (p • 𝟙 X) x = 0 := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact hx
  obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hex.exact 2) x hf
  change d y = x at hy
  rw [← hy]
  by_cases hi : 0 < i
  · rw [← map_smul, h i hi n y, map_zero]
  · obtain rfl : i = 0 := by omega
    have := epi_zero U g he
    have hd : (U.rightDerived 0).map g ≫ d = 0 := hex.toIsComplex.zero 1
    have hz : d = 0 := by rw [← cancel_epi ((U.rightDerived 0).map g), hd, comp_zero]
    rw [hz]
    exact smul_zero _

/-- Almost comparison at a single evaluation functor from the mod p
short exact sequence, assuming only positive-degree annihilation on the quotient. -/
theorem almostOnResolution_of_quotient
    (hrec : ∀ n, ∃ b, a n = ((p : R) + b * a (n+1)) * a (n+1))
    {X T : A} (g : X ⟶ T) (he : Epi (U.map g))
    (w : (p • 𝟙 X) ≫ g = 0) (hs : (ShortComplex.mk _ _ w).ShortExact)
    (h : ∀ i : ℕ, 0 < i → ∀ n (x : (U.rightDerived i).obj T), a n • x = 0) :
    AlmostOnResolution p a U X := by
  refine almostOnResolution_of_rightDerived p a hrec U X fun i hi => ⟨?_, ?_⟩
  · intro n x
    have hex := (horseshoe hs).exact_composableArrows₅ U i
    have hg : (U.rightDerived i).map g (a n • x) = 0 := by rw [map_smul, h i hi]
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hex.exact 0) (a n • x) hg
    change (U.rightDerived i).map (p • 𝟙 X) y = _ at hy
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at hy
    exact ⟨y, hy.symm⟩
  · obtain _|i := i
    · omega
    exact quotient_torsion p a U g he w hs h i
