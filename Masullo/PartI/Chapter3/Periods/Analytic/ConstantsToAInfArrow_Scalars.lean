module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Witt
public import Masullo.PartI.Chapter3.Periods.ScalarComparison.PeriodCoefficientBridge
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodFlat
import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Scalars_Imports

/-!
# The p-adic scalar homomorphism in the period comparison

Paper: Complete I.3.5.3.2, p. 103 and BMS Theorem 5.7. Use the restriction of
the period map on the Taylor base to the p-adic constants. This makes the
choice of scalar homomorphism agree with that of the period comparison.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
open CategoryTheory Opposite
open Masullo.Complete.BettiLattices Masullo.ADII.Scholze
open CochainComplex.DerivedExtensionScalars
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {p : ℕ} [Fact p.Prime]

private theorem flatPadic {B : Type} [CommRing B] [IsDomain B] (f : ℤ_[p] →+* B)
    (hp : (p : B) ≠ 0) : f.Flat := by
  let := f.toAlgebra
  have : Module.IsTorsionFree ℤ_[p] B := .of_smul_eq_zero fun a b h => by
    refine or_iff_not_imp_left.mpr fun ha => ?_
    rw [Algebra.smul_def] at h
    apply (mul_eq_zero.mp h).resolve_left
    rw [PadicInt.unitCoeff_spec ha, map_mul, map_pow, map_natCast]
    exact mul_ne_zero ((PadicInt.unitCoeff ha).isUnit.map _).ne_zero (pow_ne_zero _ hp)
  exact inferInstanceAs (Module.Flat ℤ_[p] B)

/-- A p-adic scalar map to any algebra over ℤ/pᵏ is the usual reduction followed
by its algebra map. This argument does not require continuity or a nonzero target. -/
theorem factor_through_reduction {B : Type*} [CommRing B] (k : ℕ)
    (f : ℤ_[p] →+* B) (b : ZMod (p ^ k) →+* B) (x : ℤ_[p]) :
    f x = b (PadicInt.toZModPow k x) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let n := (PadicInt.toZModPow k x).val
  have hn : (n : ZMod (p ^ k)) = PadicInt.toZModPow k x := ZMod.natCast_zmod_val _
  have h : x - n ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hn, sub_self]
  have le : RingHom.ker (PadicInt.toZModPow (p := p) k) ≤ RingHom.ker f := by
    rw [PadicInt.ker_toZModPow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      map_pow, map_natCast, ← Nat.cast_pow, ← map_natCast b, ZMod.natCast_self, map_zero]
  have he := RingHom.mem_ker.mp (le h)
  rw [map_sub, map_natCast, sub_eq_zero] at he
  rw [he, ← hn, map_natCast]

end

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

/-- Paper: BMS Theorem 5.7. The base map on the constant coefficients. -/
@[expose] def padicScalars : ℤ_[p.val] →+* Ainf c :=
  letI : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
  letI : IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic
  (periodBaseDp p.val c.C c.ε c.roots).comp PowerSeries.C

/-- The period ring is flat over the p-adic integers. -/
theorem padicScalars_flat : (padicScalars c).Flat := by
  have : CharZero c.C := charZero_of_injective_algebraMap (algebraMap ℚ_[p.val] c.C).injective
  have : IsDomain (Ainf c) := inferInstanceAs (IsDomain (WittVector p.val (PreTilt 𝒪[c.C] p.val)))
  let θ : Ainf c →+* c.C := (𝒪[c.C]).subtype.comp (WittVector.fontaineTheta 𝒪[c.C] p.val)
  apply flatPadic
  intro h
  exact (Nat.cast_ne_zero (R := c.C).mpr p.property.ne_zero)
    (by simpa only [map_natCast, map_zero] using congrArg θ h)

/-- The same map in the coefficient universe of the analytic sites. -/
@[expose] def liftedScalars : ULift.{1} ℤ_[p.val] →+* ULift.{1} (Ainf c) :=
  ULift.ringEquiv.symm.toRingHom.comp ((padicScalars c).comp ULift.ringEquiv.toRingHom)

theorem liftedScalars_flat : (liftedScalars c).Flat :=
  ((RingHom.Flat.of_bijective ULift.ringEquiv.bijective).comp
    (padicScalars_flat c)).comp (RingHom.Flat.of_bijective ULift.ringEquiv.symm.bijective)

/-- The scalar extension functor on the unbounded derived categories. -/
@[expose] def extendConstants :
    DerivedCategory (ModuleCat.{1} (ULift.{1} ℤ_[p.val])) ⥤
    DerivedCategory (ModuleCat.{1} (ULift.{1} (Ainf c))) :=
  (totalDerivedExtensionScalars.{1,1,1} (liftedScalars c)).functor

/-- Cohomology of this extension is ordinary extension of cohomology, naturally. -/
def extendConstantsHomology (i : ℤ) :
    extendConstants c ⋙ DerivedCategory.homologyFunctor _ i ≅
      DerivedCategory.homologyFunctor _ i ⋙ ModuleCat.extendScalars (liftedScalars c) :=
  RingTheory.TorIndependence.flatDerivedHomologyIso (liftedScalars c) (liftedScalars_flat c) i

/-- The cyclotomic field with exactly the roots fixed by the period coefficients. -/
@[expose] def cycloOfPeriod {N : ℕ+} (d : PeriodData N p) : Cyclo p where
  C := ℂ_[p.val]
  nonunit := d.nonunit
  adic := d.adic
  ε := d.ε
  roots := d.hε

/-- Under this specialization the lifted period is the specified μ. -/
theorem cycloOfPeriod_mu {N : ℕ+} (d : PeriodData N p) :
    periodMu (cycloOfPeriod d) = ULift.up d.μ := rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
