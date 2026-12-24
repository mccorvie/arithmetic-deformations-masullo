module

public import Masullo.PartI.Chapter3.Periods.ScalarComparison.PeriodCoefficientBridge
import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Localization_Imports

/-!
# Inverting the cyclotomic period on a comparison triangle

Paper: Complete I.3.5.3.2, p. 103, and BMS Theorem 5.7. The hypothesis on the
cone is coordinatewise annihilation by the Witt ideal. Only the zeroth tilt
coordinate of ε is used to show that μ belongs to this ideal.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex.DerivedExtensionScalars
open Masullo.Complete.BettiLattices
open Masullo.ADII.Scholze
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

section Localization

universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

private theorem zero_extension (f : R →+* S) (x : R) (hx : IsUnit (f x))
    (M : ModuleCat.{u} R) (h : ∀ m : M, x • m = 0) :
    IsZero ((ModuleCat.extendScalars f).obj M) := by
  let := f.toAlgebra
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change (1 : S) ⊗ₜ[R] m = 0
  change IsUnit (algebraMap R S x) at hx
  apply hx.smul_left_cancel.mp
  rw [smul_zero, TensorProduct.smul_tmul', IsScalarTower.algebraMap_smul,
    TensorProduct.smul_tmul, h, TensorProduct.tmul_zero]

/-- In a distinguished triangle, the first arrow becomes invertible over a flat
algebra in which an annihilator of all the cohomology of the cone is a unit. -/
theorem isIso_of_cone_annihilator (x : R) (hx : IsUnit (algebraMap R S x))
    (hf : (algebraMap R S).Flat) (T : Triangle (DerivedCategory (ModuleCat.{u} R)))
    (hT : T ∈ distTriang _) (h : ∀ i : ℤ,
      ∀ m : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj T.obj₃, x • m = 0) :
    IsIso ((totalDerivedExtensionScalars (algebraMap R S)).functor.map T.mor₁) := by
  let F := totalDerivedExtensionScalars.{u,u,u} (algebraMap R S)
  let := F.commShift
  have := F.isTriangulated
  apply (Triangle.isZero₃_iff_isIso₁ _ (F.functor.map_distinguished T hT)).mp
  change IsZero (F.functor.obj T.obj₃)
  rw [DerivedCategory.isZero_iff_forall_isZero_homology]
  intro i
  exact (zero_extension _ x hx _ (h i)).of_iso
    ((RingTheory.TorIndependence.flatDerivedHomologyIso (algebraMap R S) hf i).app T.obj₃)

end Localization

section Witt

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- Paper: BMS Theorem 5.7. Every coefficient of μ is a nonunit of the tilt.
In fact all coefficients vanish under projection of the tilt to O/p. -/
theorem mu_coeff_nonunit (ε : PreTilt O p) (hε : PreTilt.untilt ε = 1) (n : ℕ) :
    ¬ IsUnit ((WittVector.teichmuller p ε - 1).coeff n) := by
  let r : PreTilt O p →+* ModP O p := PreTilt.coeff 0
  have he : r ε = 1 := by
    rw [show r ε = _ from (PreTilt.mk_untilt_eq_coeff_zero ε).symm, hε, map_one]
  have hz : WittVector.map r (WittVector.teichmuller p ε - 1) = 0 := by
    rw [map_sub, WittVector.map_teichmuller, he, map_one, map_one, sub_self]
  intro hu
  have hv := hu.map r
  rw [← WittVector.map_coeff, hz, WittVector.zero_coeff] at hv
  exact not_isUnit_zero hv

end Witt

/-- Paper: Complete I.3.5.3.2, p. 103, BMS Theorem 5.7. If the Witt vectors
with coordinates in the maximal ideal of the tilt kill the cohomology of the
cone, the given arrow becomes an isomorphism under the project's `invertMu`. -/
theorem invertMu_of_witt_annihilation {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime]
    (d : PeriodData N p) (T : Triangle (DerivedCategory (ModuleCat.{0} d.W)))
    (hT : T ∈ distTriang _)
    (h : ∀ i : ℤ, ∀ a : d.W,
      (∀ n, ¬ IsUnit ((show WittVector p.val (PreTilt (valuationRing ℂ_[p.val]) p.val) from a).coeff n)) →
      ∀ m : (DerivedCategory.homologyFunctor (ModuleCat.{0} d.W) i).obj T.obj₃, a • m = 0) :
    IsIso (d.invertMu.map T.mor₁) :=
  isIso_of_cone_annihilator d.μ
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d.μ) d.μ)
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers d.μ)))
    T hT (fun i => h i d.μ (mu_coeff_nonunit d.ε d.hε.1))

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
