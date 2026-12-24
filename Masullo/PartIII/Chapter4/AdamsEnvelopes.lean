module

public import Masullo.PartIII.Chapter4.DivisionSeries
public import Masullo.PartIII.Chapter1.FormalModules.RelativeFrobenius
public import Masullo.Foundations.Completion.Tower
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.PartIII.Chapter4.AdamsEnvelopes_Imports

/-! Complete, Part III, Chapter 4, §III.4.2.1 (PDF pp. 309–312; TeX lines 28042–28275).

The Lubin–Tate Adams envelopes and the `h`-factorial filtration:
* §III.4.2.1 (p. 309): Frobenius lifts `ψ_v` (`3lt:psi`), polynomial presentations `P = S[X_i] → R`.
* §III.4.2.1.1 (pp. 309–310): prime Adams envelopes `E_v`, global Adams envelope `E`, and tensor
  product decomposition `⨂_{P,v} E_v ≃ E` (`3lt:tensor`).
* §III.4.2.1.2 (p. 310): formal group factorials `n!_G`, division-factor factorials `b_n`, scalar
  factorials `c_n = b_n(0)` (`3lt:factorials`–`3lt:valuations`), and the free `S`-basis `T^n / b_n`
  for `P = S[T]`, `K = (h, T)`.
* §III.4.2.1.3 (pp. 310–312): the `h`-factorial filtration `G_r = b_r M_r` and completion `Ê`
  (`3lt:fil`), Lemma III.4.2.1.1 (`3lt:fibre`, `3lt:qpd`), and Lemma III.4.2.1.2
  (`3lt:completion`, `3lt:cofinal`).

Standing hypotheses (`g : Ground F H`, `c : CoherentGenerators g`, `M : IntegralModel c`,
`Algebra.Smooth (𝓞 H) R`, `w.asIdeal.LiesOver v.asIdeal`, etc.) are passed explicitly rather than
via proposition-typed `variable` binders. Continued in `Masullo.PartIII.Chapter4.LubinTateSite`
(§III.4.2.2). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits
open scoped nonZeroDivisors TensorProduct

/-! ### §III.4.2.1: Frobenius lifts, polynomial presentations, and Adams envelopes -/

section AdamsEnvelopes

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

/-- Paper: Complete III.4.2.1, (III.4.2.1.1), p. 309. The Frobenius lift `ψ_v` on the polynomial
ring `P = S[X_i : i ∈ ι]` over `S = B⟦h⟧`, acting on `S` by `M.globalFrobenius v`
(`f(h) ↦ f^{σ_v}(Φ_v(h))`) and sending each variable `X_i` to `X_i^{Q_v}`. -/
@[expose] def polyFrobenius (v : HeightOneSpectrum (𝓞 F)) (ι : Type) : P[ι] →+* P[ι] :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (M.globalFrobenius v))
    (fun i ↦ MvPolynomial.X i ^ v.asIdeal.absNorm)

/-- Paper: Complete III.4.2.1, (III.4.2.1.1), p. 309. The polynomial presentation map
`P = S[X_i : i ∈ ι] → R` sending `h` to `0`, `b ∈ B` to `algebraMap B R b`, and `X_i` to `u i`. -/
@[expose] def presentationMap (H : Type) [Field H] [NumberField H] {R ι : Type} [CommRing R]
    [Algebra (𝓞 H) R] (u : ι → R) : MvPolynomial ι (PowerSeries (𝓞 H)) →+* R :=
  MvPolynomial.eval₂Hom ((algebraMap (𝓞 H) R).comp PowerSeries.constantCoeff) u

/-- Paper: Complete III.4.2.1, (III.4.2.1.1), p. 309. The parameter `h` lies in the kernel of
every polynomial presentation `P = S[X_i] → R`. -/
theorem presentationMap_ker_mem_h {R ι : Type} [CommRing R] [Algebra (𝓞 H) R]
    (u : ι → R) : MvPolynomial.C PowerSeries.X ∈ RingHom.ker (presentationMap H u) := by
  simp only [RingHom.mem_ker, presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    PowerSeries.constantCoeff_X, map_zero]

section PolynomialFrobeniusHelpers

private theorem polyFrobenius_C (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (a : S) :
    polyFrobenius M v ι (MvPolynomial.C a) = MvPolynomial.C (M.globalFrobenius v a) := by
  simp only [polyFrobenius, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]

private theorem polyFrobenius_X (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (i : ι) :
    polyFrobenius M v ι (MvPolynomial.X i) = MvPolynomial.X i ^ v.asIdeal.absNorm := by
  simp only [polyFrobenius, MvPolynomial.eval₂Hom_X']

private theorem globalFrobenius_comp_apply (u v : HeightOneSpectrum (𝓞 F)) (a : S) :
    M.globalFrobenius u (M.globalFrobenius v a) =
      (a.map (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal u * primeIdeal v))).toRingHom).subst
        (M.idealHom (primeIdeal u * primeIdeal v)).toPowerSeries := by
  have hu := PowerSeries.HasSubst.of_constantCoeff_zero'
    (M.idealHom (primeIdeal u)).zero_constantCoeff
  have hv := PowerSeries.HasSubst.of_constantCoeff_zero'
    (M.idealHom (primeIdeal v)).zero_constantCoeff
  let σ := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal u))).toRingHom
  have hv' : PowerSeries.HasSubst ((M.idealHom (primeIdeal v)).toPowerSeries.map σ) :=
    .of_constantCoeff_zero' (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      (M.idealHom (primeIdeal v)).zero_constantCoeff, map_zero])
  simp only [IntegralModel.globalFrobenius, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, PowerSeries.coe_substAlgHom]
  have hm (b : S) : PowerSeries.map σ (b.subst (M.idealHom (primeIdeal v)).toPowerSeries) =
      (PowerSeries.map σ b).subst (PowerSeries.map σ (M.idealHom (primeIdeal v)).toPowerSeries) :=
    PowerSeries.map_subst hv b
  rw [hm, PowerSeries.subst_comp_subst_apply hv' hu, ← M.idealHom_mul]
  congr 1
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, Ground.sigma, map_mul]
  rfl

end PolynomialFrobeniusHelpers

/-- Paper: Complete III.4.2.1, (III.4.2.1.1), p. 309. The Frobenius lifts `ψ_u` and `ψ_v` on
`P = S[X_i]` commute for all finite places `u, v` of `F`. -/
theorem polyFrobenius_comm (u v : HeightOneSpectrum (𝓞 F)) (ι : Type) :
    (polyFrobenius M u ι).comp (polyFrobenius M v ι) =
      (polyFrobenius M v ι).comp (polyFrobenius M u ι) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, polyFrobenius_C, globalFrobenius_comp_apply]
    rw [mul_comm (primeIdeal u) (primeIdeal v)]
  · intro i
    simp only [RingHom.comp_apply, polyFrobenius_X, map_pow, ← pow_mul]
    rw [Nat.mul_comm]

section FrobeniusCongruenceHelpers

private theorem ae329_mem_map_tower (v : HeightOneSpectrum (𝓞 F))
    {R A : Type} [CommRing R] [CommRing A] [Algebra (𝓞 F) R] [Algebra R A]
    [Algebra (𝓞 F) A] [IsScalarTower (𝓞 F) R A] {x : R}
    (hx : x ∈ v.asIdeal.map (algebraMap (𝓞 F) R)) :
    algebraMap R A x ∈ v.asIdeal.map (algebraMap (𝓞 F) A) := by
  rw [IsScalarTower.algebraMap_eq (𝓞 F) R A, ← Ideal.map_map]
  exact Ideal.mem_map_of_mem _ hx

-- The power map is additive after reduction, including when the quotient is trivial.
private theorem ae329_power_hom (v : HeightOneSpectrum (𝓞 F)) (R : Type)
    [CommRing R] [Algebra (𝓞 F) R] :
    let I := v.asIdeal.map (algebraMap (𝓞 F) R)
    ∃ φ : R →+* R ⧸ I, ∀ x, φ x = Ideal.Quotient.mk I (x ^ v.asIdeal.absNorm) := by
  intro I
  let ρ := Ideal.Quotient.mk I
  have hp : (residueChar v : 𝓞 F) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, residueChar, CharP.cast_eq_zero]
  have hz : ρ (residueChar v : R) = 0 := by
    rw [← map_natCast (algebraMap (𝓞 F) R)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hp)
  have hq : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  refine ⟨{ toFun := fun x ↦ ρ (x ^ v.asIdeal.absNorm)
            map_zero' := by rw [zero_pow hq, map_zero]
            map_one' := by rw [one_pow, map_one]
            map_mul' := fun x y ↦ by rw [mul_pow, map_mul]
            map_add' := ?_ }, fun _ ↦ rfl⟩
  intro x y
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (residueChar_prime v) x y
    (v.asIdeal.inertiaDeg ℤ)
  rw [absNorm_eq_residueChar_pow_inertiaDeg, hr, map_add, map_add, map_mul, map_mul,
    map_mul, hz, zero_mul, zero_mul, zero_mul, add_zero]

end FrobeniusCongruenceHelpers

/-- Paper: Complete III.4.2.1, (III.4.2.1.1), p. 309. At every finite place `v`, `ψ_v` lifts the
`Q_v`-power Frobenius on `P` modulo `𝔭_v P`. -/
theorem polyFrobenius_frobenius (v : HeightOneSpectrum (𝓞 F)) (ι : Type) (f : P[ι]) :
    polyFrobenius M v ι f - f ^ v.asIdeal.absNorm ∈
      v.asIdeal.map (algebraMap (𝓞 F) P[ι]) := by
  let ρ := Ideal.Quotient.mk (v.asIdeal.map (algebraMap (𝓞 F) P[ι]))
  obtain ⟨φ, hφ⟩ := ae329_power_hom v P[ι]
  have he : ρ.comp (polyFrobenius M v ι) = φ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, polyFrobenius_C, hφ, ← map_pow, Ideal.Quotient.eq, ← map_sub,
        ← MvPolynomial.algebraMap_eq]
      exact ae329_mem_map_tower v (formalAdams_frobenius M v a)
    · intro i
      rw [RingHom.comp_apply, polyFrobenius_X, hφ]
  exact Ideal.Quotient.eq.mp ((RingHom.congr_fun he f).trans (hφ f))

/-- Paper: Complete III.4.2.1.1, p. 309. Multiplicative submonoid of `P` generated by `d_{v,j}`
(`j ≥ 1`) at a finite place `v`. -/
@[expose] def primeDenoms (v : HeightOneSpectrum (𝓞 F)) (ι : Type) : Submonoid P[ι] :=
  Submonoid.closure (Set.range fun j : ℕ ↦ MvPolynomial.C (M.divisionFactor v (j + 1)))

/-- Paper: Complete III.4.2.1.1, p. 309. `ψ_v` maps `primeDenoms` into itself (`ψ_v(d_{v,j}) = d_{v,j+1}`). -/
theorem primeDenoms_stable (v : HeightOneSpectrum (𝓞 F)) (ι : Type) :
    primeDenoms M v ι ≤ (primeDenoms M v ι).comap (polyFrobenius M v ι) := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  change polyFrobenius M v ι (MvPolynomial.C (M.divisionFactor v (j + 1))) ∈ primeDenoms M v ι
  rw [polyFrobenius_C]
  apply Submonoid.subset_closure
  refine ⟨j + 1, congrArg MvPolynomial.C ?_⟩
  change (M.globalFrobenius v ^ (j + 1)) (M.firstDivisionFactor v) =
    M.globalFrobenius v ((M.globalFrobenius v ^ j) (M.firstDivisionFactor v))
  rw [pow_succ']
  rfl

/-- Paper: Complete III.4.2.1.1, p. 309. Extension of `ψ_v` to `P[1/d_{v,j} : j ≥ 1]`. -/
@[expose] def locFrobenius (v : HeightOneSpectrum (𝓞 F)) (ι : Type) :
    Localization (primeDenoms M v ι) →+* Localization (primeDenoms M v ι) :=
  IsLocalization.map (Localization (primeDenoms M v ι)) (polyFrobenius M v ι)
    (primeDenoms_stable M v ι)

section DividedFrobeniusHelpers

private theorem ae329_loc_congruence (v : HeightOneSpectrum (𝓞 F)) (ι : Type)
    (z : Localization (primeDenoms M v ι)) :
    locFrobenius M v ι z - z ^ v.asIdeal.absNorm ∈
      v.asIdeal.map (algebraMap (𝓞 F) (Localization (primeDenoms M v ι))) := by
  let L := Localization (primeDenoms M v ι)
  let ρ := Ideal.Quotient.mk (v.asIdeal.map (algebraMap (𝓞 F) L))
  obtain ⟨φ, hφ⟩ := ae329_power_hom v L
  have he : ρ.comp (locFrobenius M v ι) = φ := by
    apply IsLocalization.ringHom_ext (primeDenoms M v ι)
    apply RingHom.ext
    intro f
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, locFrobenius,
      IsLocalization.map_eq, hφ, ← map_pow, Ideal.Quotient.eq, ← map_sub]
    exact ae329_mem_map_tower v (polyFrobenius_frobenius M v ι f)
  exact Ideal.Quotient.eq.mp ((RingHom.congr_fun he z).trans (hφ z))

private theorem ae329_pi_regular (v : HeightOneSpectrum (𝓞 F)) (ι : Type) :
    IsRegular (algebraMap (𝓞 H) (Localization (primeDenoms M v ι)) (c.pi v)) := by
  have hπ : c.pi v ≠ 0 := by
    intro h
    exact Ideal.map_ne_bot_of_ne_bot v.ne_bot
      ((c.generates v).symm.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hP : algebraMap (𝓞 H) P[ι] (c.pi v) ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (𝓞 H) S P[ι], MvPolynomial.algebraMap_eq,
      MvPolynomial.C_ne_zero, PowerSeries.algebraMap_eq]
    exact (map_ne_zero_iff _ PowerSeries.C_injective).mpr hπ
  rw [IsScalarTower.algebraMap_apply (𝓞 H) P[ι], isRegular_iff_mem_nonZeroDivisors]
  exact IsLocalization.map_nonZeroDivisors_le (primeDenoms M v ι) _
    ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr hP, rfl⟩

end DividedFrobeniusHelpers

/-- Paper: Complete III.4.2.1.1, p. 309. On `P[1/d_{v,j} : j ≥ 1]`, `ψ_v(z) - z^{Q_v}` is uniquely
divisible by `π_v = c.pi v` inside the localization. -/
theorem existsUnique_dividedFrobenius (v : HeightOneSpectrum (𝓞 F)) (ι : Type)
    (z : Localization (primeDenoms M v ι)) :
    ∃! w : Localization (primeDenoms M v ι),
      algebraMap (𝓞 H) (Localization (primeDenoms M v ι)) (c.pi v) * w =
        locFrobenius M v ι z - z ^ v.asIdeal.absNorm := by
  have h := ae329_loc_congruence M v ι z
  rw [IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 H), ← Ideal.map_map, ← c.generates,
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw.symm, fun y hy ↦ (ae329_pi_regular M v ι).left (hy.trans hw)⟩

/-- Paper: Complete III.4.2.1.1, p. 309. Divided Frobenius `z ↦ (ψ_v(z) - z^{Q_v}) / π_v`. -/
@[expose] def dividedFrobenius (v : HeightOneSpectrum (𝓞 F)) (ι : Type)
    (z : Localization (primeDenoms M v ι)) : Localization (primeDenoms M v ι) :=
  (existsUnique_dividedFrobenius M v ι z).exists.choose

/-- Paper: Complete III.4.2.1.1, p. 309. Basic fraction `ψ_v(f) / d_{v,1}` in `P[1/d_{v,j}]`. -/
@[expose] def primeFraction (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (f : P[ι]) :
    Localization (primeDenoms M v ι) :=
  Localization.mk (polyFrobenius M v ι f)
    ⟨MvPolynomial.C (M.divisionFactor v 1), Submonoid.subset_closure ⟨0, rfl⟩⟩

/-- Paper: Complete III.4.2.1.1, p. 309. Prime Adams envelope `E_v`: smallest `P`-subalgebra of
`P[1/d_{v,j} : j ≥ 1]` containing `ψ_v(f)/d_{v,1}` (`f ∈ K`) and stable under `dividedFrobenius`. -/
@[expose] def primeEnvelope (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (K : Ideal P[ι]) :
    Subalgebra P[ι] (Localization (primeDenoms M v ι)) :=
  sInf {E | (∀ f ∈ K, primeFraction M v f ∈ E) ∧ ∀ z ∈ E, dividedFrobenius M v ι z ∈ E}

/-- Paper: Complete III.4.2.1.1, p. 309. Common submonoid generated by all `d_{v,j}` (`j ≥ 1`). -/
@[expose] def allDenoms (ι : Type) : Submonoid P[ι] :=
  ⨆ v : HeightOneSpectrum (𝓞 F), primeDenoms M v ι

/-- Paper: Complete III.4.2.1.1, p. 309. Inclusion `P[1/d_{v,j}] → P[1/d_{u,j} : u, j ≥ 1]`. -/
@[expose] def includePrimeLoc (v : HeightOneSpectrum (𝓞 F)) (ι : Type) :
    Localization (primeDenoms M v ι) →ₐ[P[ι]] Localization (allDenoms M ι) where
  __ := IsLocalization.map (M := primeDenoms M v ι) (T := allDenoms M ι)
    (Localization (allDenoms M ι)) (RingHom.id P[ι])
    (fun _ hx ↦ le_iSup (fun u ↦ primeDenoms M u ι) v hx)
  commutes' p :=
    IsLocalization.map_eq (M := primeDenoms M v ι) (T := allDenoms M ι)
      (Q := Localization (allDenoms M ι)) (g := RingHom.id P[ι])
      (hy := fun _ hx ↦ le_iSup (fun u ↦ primeDenoms M u ι) v hx) p

/-- Paper: Complete III.4.2.1.1, p. 309. Global Adams envelope `E` generated by all `E_v`. -/
@[expose] def adamsEnvelope {ι : Type} (K : Ideal P[ι]) :
    Subalgebra P[ι] (Localization (allDenoms M ι)) :=
  Algebra.adjoin P[ι]
    (⋃ v : HeightOneSpectrum (𝓞 F), includePrimeLoc M v ι '' (primeEnvelope M v K : Set _))

/-- Paper: Complete III.4.2.1.1, (III.4.2.1.2), p. 309. Comparison map `⨂_{P,v} E_v → E`. -/
@[expose] def adamsEnvelopeTensorComparison {ι : Type} (K : Ideal P[ι]) :
    (∐ fun v : HeightOneSpectrum (𝓞 F) ↦ CommAlgCat.of P[ι] (primeEnvelope M v K)) ⟶
      CommAlgCat.of P[ι] (adamsEnvelope M K) :=
  Sigma.desc fun v ↦
    CommAlgCat.ofHom
      (((includePrimeLoc M v ι).comp (primeEnvelope M v K).val).codRestrict
        (adamsEnvelope M K) fun x ↦
          Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, x.val, x.property, rfl⟩))

section TensorComparisonHelpers

variable {R : Type} [CommRing R] {ι : Type} (T : ι → CommAlgCat.{0} R)

-- A subalgebra containing each summand contains the entire coproduct.
private theorem ae329_coproduct_mem (B : Subalgebra R ↥(∐ T : CommAlgCat.{0} R))
    (h : ∀ i x, (Sigma.ι T i).hom x ∈ B) (x : ↥(∐ T : CommAlgCat.{0} R)) : x ∈ B := by
  let d : ∐ T ⟶ CommAlgCat.of R B :=
    Sigma.desc fun i ↦ CommAlgCat.ofHom ((Sigma.ι T i).hom.codRestrict B (h i))
  have he : d ≫ CommAlgCat.ofHom B.val = 𝟙 (∐ T) := by
    apply Sigma.hom_ext
    intro i
    simp only [d, ← Category.assoc, Category.comp_id, Sigma.ι_comp_desc]
    rfl
  have hx : (d.hom x).val = x := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he) x
  exact hx ▸ (d.hom x).property

-- Clearing denominators away from a prime defines a subalgebra.
private def ae329_clear {A : Type} [CommRing A] [Algebra R A] (B : Subalgebra R A)
    (U : Submonoid R) : Subalgebra R A where
  carrier := {x | ∃ s : U, algebraMap R A s * x ∈ B}
  algebraMap_mem' r := ⟨1, B.mul_mem (B.algebraMap_mem _) (B.algebraMap_mem _)⟩
  zero_mem' := ⟨1, B.mul_mem (B.algebraMap_mem _) B.zero_mem⟩
  one_mem' := ⟨1, B.mul_mem (B.algebraMap_mem _) B.one_mem⟩
  add_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s * t, ?_⟩
    rw [Submonoid.coe_mul, map_mul, mul_add, mul_assoc, mul_left_comm, mul_assoc]
    exact B.add_mem (B.mul_mem (B.algebraMap_mem _) hs) (B.mul_mem (B.algebraMap_mem _) ht)
  mul_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s * t, ?_⟩
    rw [Submonoid.coe_mul, map_mul, mul_mul_mul_comm]
    exact B.mul_mem hs ht

private theorem ae329_coproduct_injective {D : CommAlgCat.{0} R} (f : ∐ T ⟶ D)
    (hinj : ∀ i, Function.Injective (Sigma.ι T i ≫ f).hom)
    (hclear : ∀ m : Ideal R, m.IsMaximal → ∃ i, ∀ j, j ≠ i → ∀ x : T j,
      ∃ s : R, s ∉ m ∧ ∃ a : R, x * algebraMap R (T j) s = algebraMap R (T j) a) :
    Function.Injective f.hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  have hproper : (Submodule.span R {x}).annihilator ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Submodule.mem_annihilator_span_singleton, one_smul]
    exact hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hproper
  obtain ⟨i, hi⟩ := hclear m hm
  let B := (Sigma.ι T i).hom.range
  have hmem : ∀ j y, (Sigma.ι T j).hom y ∈ ae329_clear B m.primeCompl := by
    intro j y
    by_cases hj : j = i
    · subst j
      exact ⟨1, B.mul_mem (B.algebraMap_mem _) ⟨y, rfl⟩⟩
    obtain ⟨s, hs, a, ha⟩ := hi j hj y
    refine ⟨⟨s, hs⟩, ?_⟩
    have he := congrArg (Sigma.ι T j).hom ha
    rw [map_mul, AlgHom.commutes, AlgHom.commutes, mul_comm] at he
    exact he.symm ▸ B.algebraMap_mem a
  obtain ⟨s, hs⟩ := ae329_coproduct_mem T (ae329_clear B m.primeCompl) hmem x
  obtain ⟨y, hy⟩ := (AlgHom.mem_range (Sigma.ι T i).hom).mp hs
  have hy0 : y = 0 := by
    apply hinj i
    rw [map_zero, CommAlgCat.hom_comp, AlgHom.comp_apply, hy, map_mul, hx, mul_zero]
  apply Ideal.mem_primeCompl_iff.mp s.property
  apply hle
  rw [Submodule.mem_annihilator_span_singleton, Algebra.smul_def, ← hy, hy0, map_zero]

private theorem ae329_loc_injective {U : Submonoid R} {A B : Type}
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [IsLocalization U A]
    (f : A →ₐ[R] B) (h : Function.Injective (algebraMap R B)) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj U x
  have ha := congrArg f hs
  rw [map_mul, hx, zero_mul, AlgHom.commutes, ← map_zero (algebraMap R B)] at ha
  exact IsLocalization.eq_zero_of_fst_eq_zero hs (h ha).symm

end TensorComparisonHelpers

section PrimeDenominatorHelpers

private theorem ae329_all_regular (ι : Type) : allDenoms M ι ≤ P[ι]⁰ := by
  apply iSup_le
  intro u
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  rw [MvPolynomial.C_ne_zero]
  intro h
  have hc := M.divisionFactor_constantCoeff u j
  rw [h, map_zero] at hc
  have hc := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal u) ^ j)).map_eq_zero_iff.mp hc.symm
  exact Ideal.map_ne_bot_of_ne_bot u.ne_bot
    ((c.generates u).symm.trans (Ideal.span_singleton_eq_bot.mpr hc))

-- Contract to S and take constant terms. A proper ideal of S has proper
-- constant-term ideal, so only one prime can have denominators in m.
private theorem ae329_one_prime {ι : Type} (m : Ideal P[ι]) (hm : m.IsMaximal) :
    ∃ v, ∀ u, u ≠ v → primeDenoms M u ι ≤ m.primeCompl := by
  let J := (m.comap MvPolynomial.C).map PowerSeries.constantCoeff
  have hJ : J ≠ ⊤ := by
    intro h
    obtain ⟨f, hf, hf1⟩ := (Ideal.mem_map_iff_of_surjective _
      PowerSeries.constantCoeff_surj).mp ((Ideal.eq_top_iff_one J).mp h)
    have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (hf1.symm ▸ isUnit_one)
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hf (hu.map MvPolynomial.C))
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ (Ideal.comap_ne_top
    (algebraMap (𝓞 F) (𝓞 H)) hJ)
  let v : HeightOneSpectrum (𝓞 F) := ⟨p, hp.isPrime, NeZero.ne p⟩
  refine ⟨v, fun u huv ↦ Submonoid.closure_le.mpr ?_⟩
  rintro _ ⟨j, rfl⟩
  apply Ideal.mem_primeCompl_iff.mpr
  intro hd
  have hc : (M.divisionFactor u (j + 1)).constantCoeff ∈ J :=
    Ideal.mem_map_of_mem PowerSeries.constantCoeff hd
  rw [M.divisionFactor_constantCoeff] at hc
  apply huv
  apply HeightOneSpectrum.ext
  apply u.isMaximal.eq_of_le hp.ne_top
  intro a ha
  apply hle
  let σ := RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal u) ^ j)
  have hdvd : c.pi u ∣ algebraMap (𝓞 F) (𝓞 H) a := by
    rw [← Ideal.mem_span_singleton, c.generates]
    exact Ideal.mem_map_of_mem _ ha
  have hσ := map_dvd σ hdvd
  rw [AlgEquiv.commutes] at hσ
  exact J.mem_of_dvd hσ hc

end PrimeDenominatorHelpers

/-- Paper: Complete III.4.2.1.1, (III.4.2.1.2), p. 309. `⨂_{P,v} E_v → E` is an isomorphism.
The comaximal-divisor argument applies to arbitrary ideals `K` and arbitrary variable sets. -/
theorem adamsEnvelope_tensor_iso {ι : Type} (K : Ideal P[ι]) :
    IsIso (adamsEnvelopeTensorComparison M K) := by
  let T := fun v ↦ CommAlgCat.of P[ι] (primeEnvelope M v K)
  let f := adamsEnvelopeTensorComparison M K
  have he (v) (x : primeEnvelope M v K) :
      ((Sigma.ι T v ≫ f).hom x).val = includePrimeLoc M v ι x.val := by
    dsimp only [f]
    rw [adamsEnvelopeTensorComparison, Sigma.ι_comp_desc]
    rfl
  suffices Function.Bijective f.hom from
    (CommAlgCat.isoMk (AlgEquiv.ofBijective f.hom this)).isIso_hom
  constructor
  · apply ae329_coproduct_injective T
    · intro v x y h
      apply Subtype.ext
      apply ae329_loc_injective (U := primeDenoms M v ι) (includePrimeLoc M v ι)
        (IsLocalization.injective _ (ae329_all_regular M ι))
      exact (he v x).symm.trans ((congrArg Subtype.val h).trans (he v y))
    · intro m hm
      obtain ⟨v, hv⟩ := ae329_one_prime M m hm
      refine ⟨v, ?_⟩
      intro u huv x
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (primeDenoms M u ι) x.val
      exact ⟨s, hv u huv s.property, a, Subtype.ext hs⟩
  · let e := (adamsEnvelope M K).val.comp f.hom
    have hle : adamsEnvelope M K ≤ e.range := by
      apply Algebra.adjoin_le
      intro x hx
      obtain ⟨v, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨(Sigma.ι T v).hom ⟨y, hy⟩, he v ⟨y, hy⟩⟩
    intro x
    obtain ⟨y, hy⟩ := (AlgHom.mem_range e).mp (hle x.property)
    exact ⟨y, Subtype.ext hy⟩

end AdamsEnvelopes

/-! ### §III.4.2.1.2: The scalar factorials and their valuations -/

section ScalarFactorials

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete III.4.2.1.2, (III.4.2.1.4), p. 310. The `Q`-adic factorial valuation
`w_Q(n) = ∑_{j ≥ 1} ⌊n / Q^j⌋` (for `Q ≥ 2`, every term with `j > n` vanishes). -/
@[expose] def qFactorialVal (Q n : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 n, n / Q ^ j

/-- Paper: Complete III.4.2.1.2, (III.4.2.1.3), p. 310. Formal group factorial `n!_G = ∏_{i=1}^n s_i(h)`. -/
@[expose] def formalFactorial (n : ℕ) : PowerSeries (𝓞 H) :=
  ∏ i ∈ Finset.Icc 1 n, M.intQuotient (i : ℤ)

/-- Paper: Complete III.4.2.1.2, (III.4.2.1.3), p. 310. Division-factor factorial
`b_n = ∏_v ∏_{j ≥ 1} d_{v,j}^{⌊n / Q_v^j⌋}` in `S = B⟦h⟧` (finite support in `v`). -/
@[expose] def factorialSeries (n : ℕ) : PowerSeries (𝓞 H) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    ∏ j ∈ Finset.Icc 1 n, M.divisionFactor v j ^ (n / v.asIdeal.absNorm ^ j)

/-- Paper: Complete III.4.2.1.2, (III.4.2.1.3), p. 310. Scalar factorial `c_n = b_n(0)` in `B`. -/
@[expose] def scalarFactorial (n : ℕ) : 𝓞 H := (factorialSeries M n).constantCoeff

section ScalarFactorialHelpers

private theorem factorialPrime_support_le (n : ℕ) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) ↦
      ∏ j ∈ Finset.Icc 1 n, M.divisionFactor v j ^ (n / v.asIdeal.absNorm ^ j)) ⊆
      {v | v.asIdeal.absNorm ≤ n} := by
  intro v hv
  change v.asIdeal.absNorm ≤ n
  by_contra! hn
  apply hv
  apply Finset.prod_eq_one
  intro j hj
  rw [Nat.div_eq_of_lt (hn.trans_le (le_self_pow₀ (by omega)
    (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1))), pow_zero]

private theorem divisionFactor_constantCoeff_span (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    Ideal.span {(M.divisionFactor v (j + 1)).constantCoeff} =
      v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) := by
  rw [M.divisionFactor_constantCoeff]
  let f := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).toAlgHom
  have hf : f.toRingHom.comp (algebraMap (𝓞 F) (𝓞 H)) = algebraMap (𝓞 F) (𝓞 H) :=
    RingHom.ext f.commutes
  change Ideal.span {f.toRingHom (c.pi v)} = _
  simpa only [Ideal.map_span, Set.image_singleton, Ideal.map_map, hf] using
    congrArg (Ideal.map f.toRingHom) (c.generates v)

private theorem divisionFactor_constantCoeff_ne_zero (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (M.divisionFactor v (j + 1)).constantCoeff ≠ 0 := by
  intro h
  have hspan := divisionFactor_constantCoeff_span M v j
  rw [h, Ideal.span_singleton_zero] at hspan
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm

open scoped Classical in
private theorem divisionFactor_constantCoeff_intValuation {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (u : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    w.intValuation (M.divisionFactor u (j + 1)).constantCoeff =
      if u = v then WithZero.exp (-1 : ℤ) else 1 := by
  classical
  let := hw
  by_cases huv : u = v
  · subst u
    let := g.unramified w
    rw [ite_eq_left rfl, w.intValuation_eq_exp_neg_multiplicity
      (divisionFactor_constantCoeff_ne_zero M v j), divisionFactor_constantCoeff_span,
      ← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity v.asIdeal w.asIdeal
        (Ideal.map_ne_bot_of_ne_bot v.ne_bot), Ideal.ramificationIdx_eq_one, Nat.cast_one]
  · rw [ite_eq_right huv, w.intValuation_eq_one_iff]
    intro hm
    apply huv
    apply HeightOneSpectrum.ext
    apply u.isMaximal.eq_of_le v.isPrime.ne_top
    rw [Ideal.over_def w.asIdeal v.asIdeal, Ideal.under, ← Ideal.map_le_iff_le_comap,
      ← divisionFactor_constantCoeff_span M u j, Ideal.span_singleton_le_iff_mem]
    exact hm

end ScalarFactorialHelpers

/-- Paper: Complete III.4.2.1.2, (III.4.2.1.3)–(III.4.2.1.4), p. 310. Finiteness of the product
defining `b_n`, and `v_w(c_n) = w_{Q_v}(n)` at `w ∣ v` (multiplicative convention). -/
theorem scalarFactorial_valuation {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (n : ℕ) :
    (Function.mulSupport fun u : HeightOneSpectrum (𝓞 F) ↦
      ∏ j ∈ Finset.Icc 1 n, M.divisionFactor u j ^ (n / u.asIdeal.absNorm ^ j)).Finite ∧
    w.valuation H (algebraMap (𝓞 H) H (scalarFactorial M n)) =
      WithZero.exp (-(qFactorialVal v.asIdeal.absNorm n : ℤ)) := by
  classical
  have hs := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le
    (S := 𝓞 F) n).subset (factorialPrime_support_le M n)
  refine ⟨hs, ?_⟩
  rw [w.valuation_of_algebraMap, scalarFactorial, factorialSeries]
  let val := w.intValuation.toMonoidHom.comp PowerSeries.constantCoeff.toMonoidHom
  change val (∏ᶠ u, ∏ j ∈ Finset.Icc 1 n,
    M.divisionFactor u j ^ (n / u.asIdeal.absNorm ^ j)) = _
  rw [map_finprod val hs, finprod_eq_single _ v]
  · change w.intValuation (PowerSeries.constantCoeff (∏ j ∈ Finset.Icc 1 n,
      M.divisionFactor v j ^ (n / v.asIdeal.absNorm ^ j))) = _
    simp only [map_prod, map_pow]
    rw [qFactorialVal, Nat.cast_sum, ← Finset.sum_neg_distrib]
    have hex (s : Finset ℕ) :
        WithZero.exp (∑ j ∈ s, -(↑(n / v.asIdeal.absNorm ^ j) : ℤ)) =
          ∏ j ∈ s, WithZero.exp (-(↑(n / v.asIdeal.absNorm ^ j) : ℤ)) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.prod_empty, WithZero.exp_zero]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.prod_insert hj, WithZero.exp_add, ih]
    rw [hex]
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
    simp only [divisionFactor_constantCoeff_intValuation M hw, eq_self, ite_true,
      ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
  · intro u huv
    change w.intValuation (PowerSeries.constantCoeff (∏ j ∈ Finset.Icc 1 n,
      M.divisionFactor u j ^ (n / u.asIdeal.absNorm ^ j))) = 1
    simp only [map_prod, map_pow]
    apply Finset.prod_eq_one
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
    simp only [divisionFactor_constantCoeff_intValuation M hw, ite_eq_right huv,
      one_pow]

/-- Paper: Complete III.4.2.1.2, (III.4.2.1.4), p. 310. Valuation of `n!` at `w ∣ v` in the
unramified Hilbert class field `g`: `v_w(n!) = e_v ∑_{j ≥ 1} ⌊n / p^j⌋`. -/
theorem natFactorial_valuation (g : Ground F H) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (n : ℕ) :
    w.valuation H (algebraMap (𝓞 H) H (n.factorial : 𝓞 H)) =
      WithZero.exp
        (-((v.asIdeal.ramificationIdx ℤ * qFactorialVal (residueChar v) n : ℕ) : ℤ)) := by
  let p := residueChar v
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let J : Ideal ℤ := Ideal.span {(n.factorial : ℤ)}
  have : v.asIdeal.LiesOver I := by
    constructor
    ext a
    rw [Ideal.mem_span_singleton, Ideal.under, Ideal.mem_comap, eq_intCast,
      ← Ideal.Quotient.eq_zero_iff_mem, map_intCast, CharP.intCast_eq_zero_iff]
    rfl
  let := hw
  let := g.unramified w
  let : Fact p.Prime := ⟨residueChar_prime v⟩
  have hm : multiplicity p n.factorial = qFactorialVal p n := by
    rw [qFactorialVal, ← Finset.Ico_succ_right_eq_Icc, multiplicity_factorial
      (Nat.lt_succ_of_le (Nat.log_le_self p n))]
    rfl
  have hJ : J.map (algebraMap ℤ (𝓞 F)) = Ideal.span {(n.factorial : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hJ' : (J.map (algebraMap ℤ (𝓞 F))).map (algebraMap (𝓞 F) (𝓞 H)) =
      Ideal.span {(n.factorial : 𝓞 H)} := by
    rw [hJ, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [w.valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), ← hJ',
    Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul v.asIdeal w.asIdeal w.ne_bot,
    Ideal.ramificationIdx_eq_one, one_mul,
    Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul I v.asIdeal v.ne_bot]
  dsimp only [I, J]
  rw [Ideal.multiplicity_span_eq_multiplicity, Int.natCast_multiplicity, hm]

section PrimeCalculations

local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

private theorem prime_pi_ne (v : HeightOneSpectrum (𝓞 F)) : c.pi v ≠ 0 := by
  intro h
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot
    ((c.generates v).symm.trans (Ideal.span_singleton_eq_bot.mpr h))

private theorem prime_residue_dvd (v : HeightOneSpectrum (𝓞 F)) :
    c.pi v ∣ (residueChar v : 𝓞 H) := by
  rw [← Ideal.mem_span_singleton, c.generates, ← map_natCast (algebraMap (𝓞 F) (𝓞 H))]
  apply Ideal.mem_map_of_mem
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, residueChar, CharP.cast_eq_zero]

include M in
private theorem prime_psi_pi (v : HeightOneSpectrum (𝓞 F)) :
    ∃ u : (𝓞 H)ˣ, RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) (c.pi v) =
      c.pi v * u := by
  have h := divisionFactor_constantCoeff_span M v 1
  rw [M.divisionFactor_constantCoeff, pow_one] at h
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp ((c.generates v).trans h.symm)
  exact ⟨u, hu.symm⟩

private theorem prime_series_div (v : HeightOneSpectrum (𝓞 F)) (f : PowerSeries (𝓞 H)) :
    PowerSeries.C (c.pi v) ∣ M.globalFrobenius v f - f ^ v.asIdeal.absNorm := by
  have h := formalAdams_frobenius M v f
  rwa [IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 H), ← Ideal.map_map, ← c.generates,
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h

private theorem prime_poly_div (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (f : P[ι]) :
    algebraMap (𝓞 H) P[ι] (c.pi v) ∣ polyFrobenius M v ι f - f ^ v.asIdeal.absNorm := by
  have h := polyFrobenius_frobenius M v ι f
  rwa [IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 H), ← Ideal.map_map, ← c.generates,
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h

private theorem prime_delta_base (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (f : P[ι]) :
    let l := algebraMap P[ι] (Localization (primeDenoms M v ι))
    dividedFrobenius M v ι (l f) ∈ l.range := by
  intro l
  obtain ⟨x, hx⟩ := prime_poly_div M v f
  refine ⟨x, (ae329_pi_regular M v ι).left ?_⟩
  dsimp only
  rw [show algebraMap (𝓞 H) (Localization (primeDenoms M v ι)) (c.pi v) *
      dividedFrobenius M v ι (l f) = _ from
      (existsUnique_dividedFrobenius M v ι _).exists.choose_spec,
    locFrobenius, IsLocalization.map_eq, ← map_pow, ← map_sub, hx, map_mul,
    IsScalarTower.algebraMap_apply (𝓞 H) P[ι]]

private theorem prime_fraction_eq (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (x : P[ι]) :
    let l := algebraMap P[ι] (Localization (primeDenoms M v ι))
    locFrobenius M v ι (l x) = l (MvPolynomial.C (M.divisionFactor v 1)) * primeFraction M v x := by
  intro l
  rw [locFrobenius, IsLocalization.map_eq, primeFraction, Localization.mk_eq_mk'_apply]
  exact (IsLocalization.mk'_spec' _ _ _).symm

end PrimeCalculations

section LineReduction

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

-- Extend both finite products to the same bounds before adding the exponents.
private theorem factorialSeries_mul_dvd (m n : ℕ) :
    factorialSeries M m * factorialSeries M n ∣ factorialSeries M (m + n) := by
  classical
  let hs : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ m + n}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le _
  let B (k : ℕ) (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :=
    M.divisionFactor v j ^ (k / v.asIdeal.absNorm ^ j)
  have extend (k : ℕ) (hk : k ≤ m + n) :
      factorialSeries M k ∣ ∏ v ∈ hs.toFinset, ∏ j ∈ Finset.Icc 1 (m + n), B k v j := by
    rw [factorialSeries, finprod_eq_finsetProd_of_mulSupport_subset _ (s := hs.toFinset)
      (fun v hv ↦ hs.mem_toFinset.mpr (Nat.le_trans (factorialPrime_support_le M k hv) hk))]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ ↦
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hk)
  refine (mul_dvd_mul (extend m (Nat.le_add_right _ _)) (extend n (Nat.le_add_left _ _))).trans ?_
  rw [factorialSeries, finprod_eq_finsetProd_of_mulSupport_subset _ (s := hs.toFinset)
    (fun v hv ↦ hs.mem_toFinset.mpr (factorialPrime_support_le M _ hv)), ← Finset.prod_mul_distrib]
  apply Finset.prod_dvd_prod_of_dvd
  intro v _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_dvd_prod_of_dvd
  intro j _
  dsimp only [B]
  rw [← pow_add]
  apply pow_dvd_pow
  apply (Nat.le_div_iff_mul_le (pow_pos (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)) j)).mpr
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)


private theorem line_indep {A T : Type} [CommRing A] [IsDomain A]
    [AddCommGroup T] [Module A T] (d : ℕ → A) (hd : ∀ i, d i ≠ 0)
    (z : ℕ → T) (h : LinearIndependent A (fun i ↦ d i • z i)) : LinearIndependent A z := by
  apply linearIndependent_iff'.mpr
  intro s f hf i hi
  let g (j : ℕ) := f j * ∏ k ∈ s.erase j, d k
  have he : ∑ j ∈ s, g j • (d j • z j) = 0 := by
    rw [← smul_zero (∏ j ∈ s, d j), ← hf, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [smul_smul, smul_smul]
    dsimp only [g]
    rw [mul_assoc, Finset.prod_erase_mul _ _ hj, mul_comm]
  have hi' : f i * ∏ k ∈ s.erase i, d k = 0 := linearIndependent_iff'.mp h s g he i hi
  exact (mul_eq_zero.mp hi').resolve_right (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd j)

private theorem line_mul_closed {A T : Type} [CommRing A] [CommRing T] [Algebra A T]
    (d : ℕ → A) (hd : ∀ i, IsUnit (algebraMap A T (d i)))
    (hm : ∀ i j, d i * d j ∣ d (i + j))
    (z : ℕ → T) (t : T) (hz : ∀ i, d i • z i = t ^ i)
    {x y : T} (hx : x ∈ Submodule.span A (Set.range z)) (hy : y ∈ Submodule.span A (Set.range z)) :
    x * y ∈ Submodule.span A (Set.range z) := by
  let L := Submodule.span A (Set.range z)
  refine Submodule.span_induction₂ (p := fun a b _ _ ↦ a * b ∈ L) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := hm i j
    suffices z i * z j = c • z (i + j) from this.symm ▸ L.smul_mem c (Submodule.subset_span ⟨i + j, rfl⟩)
    apply ((hd i).mul (hd j)).mul_left_cancel
    rw [mul_mul_mul_comm, ← Algebra.smul_def, ← Algebra.smul_def, hz, hz, ← pow_add, ← hz, hc,
      mul_smul, Algebra.smul_def (d i * d j), map_mul]
  · intro b _
    rw [zero_mul]
    exact L.zero_mem
  · intro a _
    rw [mul_zero]
    exact L.zero_mem
  · intro a b c _ _ _ ha hb
    rw [add_mul]
    exact L.add_mem ha hb
  · intro a b c _ _ _ hb hc
    rw [mul_add]
    exact L.add_mem hb hc
  · intro a b c _ _ h
    rw [smul_mul_assoc]
    exact L.smul_mem a h
  · intro a b c _ _ h
    rw [mul_smul_comm]
    exact L.smul_mem a h

-- The contribution of v to the factorial series, used also for scalar denominators.
private def primeFactorialSeries (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) : S :=
  ∏ j ∈ Finset.Icc 1 n, M.divisionFactor v j ^ (n / v.asIdeal.absNorm ^ j)

local notation "T" => Localization (allDenoms M Unit)
local notation "X₁" => (MvPolynomial.X () : P[Unit])
local notation "K₁" => (Ideal.span {MvPolynomial.C PowerSeries.X, X₁} : Ideal P[Unit])

private theorem primeFactorialSeries_mem (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    MvPolynomial.C (primeFactorialSeries M n v) ∈ primeDenoms M v Unit := by
  rw [primeFactorialSeries, map_prod]
  apply prod_mem
  intro j hj
  rw [map_pow]
  apply pow_mem
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  exact Submonoid.subset_closure ⟨k, rfl⟩

private theorem primeFactorialSeries_split (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ t : S, factorialSeries M n = primeFactorialSeries M n v * t ∧
      ∀ (m : Ideal P[Unit]) [m.IsPrime], (∀ u, u ≠ v → primeDenoms M u Unit ≤ m.primeCompl) →
        MvPolynomial.C t ∈ m.primeCompl := by
  classical
  let h : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ n}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n
  let s := insert v h.toFinset
  refine ⟨∏ u ∈ s.erase v, primeFactorialSeries M n u, ?_, ?_⟩
  · rw [factorialSeries, finprod_eq_finsetProd_of_mulSupport_subset _ (s := s)
      (fun u hu ↦ Finset.mem_insert_of_mem (h.mem_toFinset.mpr (factorialPrime_support_le M _ hu)))]
    exact (Finset.mul_prod_erase s (primeFactorialSeries M n) (Finset.mem_insert_self _ _)).symm
  · intro m _ hm
    rw [map_prod]
    exact prod_mem fun u hu ↦ hm u (Finset.mem_erase.mp hu).1 (primeFactorialSeries_mem M n u)

private theorem primeFactorialSeries_units (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    IsUnit (algebraMap S T (primeFactorialSeries M n v)) := by
  rw [IsScalarTower.algebraMap_apply S P[Unit] T]
  exact IsLocalization.map_units T (⟨_, le_iSup (fun u ↦ primeDenoms M u Unit) v
    (primeFactorialSeries_mem M n v)⟩ : allDenoms M Unit)

private theorem line_units (n : ℕ) : IsUnit (algebraMap S T (factorialSeries M n)) := by
  classical
  let h : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ n}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n
  rw [factorialSeries, finprod_eq_finsetProd_of_mulSupport_subset _ (s := h.toFinset)
    (fun u hu ↦ h.mem_toFinset.mpr (factorialPrime_support_le M _ hu)), map_prod]
  change (∏ v ∈ h.toFinset, algebraMap S T (primeFactorialSeries M n v)) ∈ IsUnit.submonoid T
  exact prod_mem fun v _ ↦ primeFactorialSeries_units M n v

-- At each maximal ideal at most one place contributes a nonunit denominator.
-- Test membership of the global monomial by clearing all the other factors.
private theorem line_global_mem (z : HeightOneSpectrum (𝓞 F) → ℕ → T)
    (he : adamsEnvelope M K₁ = Algebra.adjoin P[Unit] (⋃ v, Set.range (z v)))
    (hz : ∀ v n, primeFactorialSeries M n v • z v n = algebraMap P[Unit] T (X₁ ^ n))
    (n : ℕ) (w : T) (hw : factorialSeries M n • w = algebraMap P[Unit] T (X₁ ^ n)) :
    w ∈ adamsEnvelope M K₁ := by
  let E := adamsEnvelope M K₁
  by_contra hn
  have hne : E.toSubmodule.colon {w} ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    exact hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨v, hv⟩ := ae329_one_prime M m hm
  obtain ⟨t, ht, ht'⟩ := primeFactorialSeries_split M n v
  have htw : t • w = z v n := by
    apply (primeFactorialSeries_units M n v).mul_left_cancel
    rw [← Algebra.smul_def, ← Algebra.smul_def, ← mul_smul, ← ht, hw, hz]
  apply Ideal.mem_primeCompl_iff.mp (ht' m hv)
  apply hle
  rw [Submodule.mem_colon_singleton]
  have hs : MvPolynomial.C t • w = t • w :=
    IsScalarTower.algebraMap_smul P[Unit] t w
  rw [hs, htw]
  suffices z v n ∈ adamsEnvelope M K₁ from this
  rw [he]
  exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, n, rfl⟩)

private theorem line_spans (z : HeightOneSpectrum (𝓞 F) → ℕ → T)
    (he : adamsEnvelope M K₁ = Algebra.adjoin P[Unit] (⋃ v, Set.range (z v)))
    (hz : ∀ v n, primeFactorialSeries M n v • z v n = algebraMap P[Unit] T (X₁ ^ n))
    (w : ℕ → T) (hw : ∀ n, factorialSeries M n • w n = algebraMap P[Unit] T (X₁ ^ n))
    (x : T) (hx : x ∈ adamsEnvelope M K₁) : x ∈ Submodule.span S (Set.range w) := by
  let L := Submodule.span S (Set.range w)
  let f := algebraMap P[Unit] T
  have hmul {a b : T} (ha : a ∈ L) (hb : b ∈ L) : a * b ∈ L :=
    line_mul_closed (factorialSeries M) (line_units M) (factorialSeries_mul_dvd M) w (f X₁)
      (fun n ↦ (hw n).trans (map_pow f X₁ n)) ha hb
  have hs (n : ℕ) : w n ∈ L := Submodule.subset_span ⟨n, rfl⟩
  have hp (n : ℕ) : f (X₁ ^ n) ∈ L := (hw n) ▸ L.smul_mem _ (hs n)
  rw [he] at hx
  refine Algebra.adjoin_induction (p := fun a _ ↦ a ∈ L) ?_ ?_
    (fun _ _ _ _ ↦ L.add_mem) (fun _ _ _ _ ↦ hmul) hx
  · intro y hy
    obtain ⟨v, n, rfl⟩ := Set.mem_iUnion.mp hy
    obtain ⟨t, ht, _⟩ := primeFactorialSeries_split M n v
    have ht' : z v n = t • w n := by
      apply (primeFactorialSeries_units M n v).mul_left_cancel
      rw [← Algebra.smul_def, ← Algebra.smul_def, ← mul_smul, ← ht, hw, hz]
    rw [ht']
    exact L.smul_mem _ (hs n)
  · intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h1 := hp 0
      rw [pow_zero, map_one] at h1
      have hC : f (MvPolynomial.C a) = a • (1 : T) := by
        rw [Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply S P[Unit] T]
        rfl
      exact hC.symm ▸ L.smul_mem a h1
    | add p q h₁ h₂ =>
      rw [map_add]
      exact L.add_mem h₁ h₂
    | mul_X p i h =>
      cases i
      rw [map_mul]
      apply hmul h
      simpa only [pow_one] using hp 1

private theorem line_basis_of_prime_monomials (z : HeightOneSpectrum (𝓞 F) → ℕ → T)
    (he : adamsEnvelope M K₁ = Algebra.adjoin P[Unit] (⋃ v, Set.range (z v)))
    (hz : ∀ v n, primeFactorialSeries M n v • z v n = algebraMap P[Unit] T (X₁ ^ n)) :
    ∃ b : Module.Basis ℕ S (adamsEnvelope M K₁), ∀ n : ℕ,
      algebraMap S T (factorialSeries M n) * (b n).val =
        algebraMap P[Unit] T (X₁ ^ n) := by
  let f := IsScalarTower.toAlgHom S P[Unit] T
  have hfi : Function.Injective f := IsLocalization.injective T (ae329_all_regular M Unit)
  have h0 : LinearIndependent S (fun n : ℕ ↦ X₁ ^ n) := by
    have h := (MvPolynomial.basisMonomials Unit S).linearIndependent.comp
      (fun n : ℕ ↦ Finsupp.single () n) (Finsupp.single_injective ())
    simpa only [MvPolynomial.coe_basisMonomials, Function.comp_def, MvPolynomial.X_pow_eq_monomial] using h
  have hne (n : ℕ) : factorialSeries M n ≠ 0 := by
    intro h
    have hu := line_units M n
    rw [h, map_zero] at hu
    have hz' : f 0 = f 1 := (map_zero f).trans
      ((hu.mul_right_cancel (by rw [zero_mul, one_mul]) : (0 : T) = 1).trans (map_one f).symm)
    exact zero_ne_one (hfi hz')
  have hw (n : ℕ) : ∃ x : T, factorialSeries M n • x = algebraMap P[Unit] T (X₁ ^ n) := by
    obtain ⟨y, hy⟩ := (line_units M n).exists_right_inv
    exact ⟨y * algebraMap P[Unit] T (X₁ ^ n), by rw [Algebra.smul_def, ← mul_assoc, hy, one_mul]⟩
  choose w hw using hw
  let b : ℕ → adamsEnvelope M K₁ := fun n ↦ ⟨w n, line_global_mem M z he hz n _ (hw n)⟩
  let i : adamsEnvelope M K₁ →ₗ[S] T :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hi : LinearIndependent S b := by
    apply LinearIndependent.of_comp i
    apply line_indep (factorialSeries M) hne
    have he' : (fun j ↦ factorialSeries M j • (i ∘ b) j) =
        f.toLinearMap ∘ (fun n : ℕ ↦ X₁ ^ n) := funext hw
    rw [he']
    exact h0.map' _ (LinearMap.ker_eq_bot.mpr hfi)
  have hspan : ⊤ ≤ Submodule.span S (Set.range b) := by
    intro x _
    have h : i x ∈ (Submodule.span S (Set.range b)).map i := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact line_spans M z he hz w hw x.val x.property
    obtain ⟨a, ha, he⟩ := Submodule.mem_map.mp h
    exact (Subtype.ext he : a = x) ▸ ha
  refine ⟨Module.Basis.mk hi hspan, fun n ↦ ?_⟩
  rw [Module.Basis.mk_apply, ← Algebra.smul_def]
  exact hw n

private theorem division_next (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    M.globalFrobenius v (M.divisionFactor v (j + 1)) = M.divisionFactor v (j + 2) := by
  change M.globalFrobenius v ((M.globalFrobenius v ^ j) (M.firstDivisionFactor v)) =
    (M.globalFrobenius v ^ (j + 1)) (M.firstDivisionFactor v)
  rw [pow_succ']
  rfl

private theorem division_congr (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    PowerSeries.C (c.pi v) ∣ M.divisionFactor v 1 ^ (v.asIdeal.absNorm ^ n) -
      M.divisionFactor v (n + 1) := by
  induction n with
  | zero => rw [pow_zero, pow_one, zero_add, sub_self]; exact dvd_zero _
  | succ n ih =>
    have he := prime_series_div M v (M.divisionFactor v (n + 1))
    rw [pow_succ, pow_mul, ← division_next]
    simpa only [sub_sub_sub_cancel_right] using
      dvd_sub (ih.trans (sub_dvd_pow_sub_pow _ _ v.asIdeal.absNorm)) he

-- For positive n the two coefficients of the next tower element, obtained by
-- taking the Q-th power and by applying δ, generate the unit ideal.
private theorem division_coprime (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (hn : 0 < n) :
    ∃ k : S, M.divisionFactor v 1 ^ (v.asIdeal.absNorm ^ n) -
        M.divisionFactor v (n + 1) = PowerSeries.C (c.pi v) * k ∧
      IsCoprime (M.divisionFactor v (n + 1)) k := by
  obtain ⟨k, hk⟩ := division_congr M v n
  refine ⟨k, hk, ?_⟩
  let D := M.divisionFactor v (n + 1)
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
    ((c.generates v).trans (divisionFactor_constantCoeff_span M v n).symm)
  have hD : D.constantCoeff = c.pi v * u := hu.symm
  have h := congrArg PowerSeries.constantCoeff hk
  have h1 : (M.divisionFactor v 1).constantCoeff = c.pi v := M.firstDivisionFactor_constantCoeff v
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ v.asIdeal.absNorm ^ n from
    (NumberField.HeightOneSpectrum.one_lt_absNorm v).trans_le
      (le_self_pow₀ (NumberField.HeightOneSpectrum.one_lt_absNorm v).le hn.ne'))
  rw [map_sub, map_pow, h1, hD, map_mul, PowerSeries.constantCoeff_C, hm,
    show 2 + m = (m + 1) + 1 by omega, pow_succ', ← mul_sub] at h
  have hc := mul_left_cancel₀ (prime_pi_ne v) h
  let t := (c.pi v) ^ m * (↑u⁻¹ : 𝓞 H)
  have ht : IsUnit (PowerSeries.C t * D - k) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_mul, PowerSeries.constantCoeff_C,
      hD, ← hc, show t * (c.pi v * u.val) = c.pi v ^ (m + 1) by
        dsimp only [t]; rw [mul_mul_mul_comm, Units.inv_mul, mul_one, pow_succ], sub_sub_cancel]
    exact u.isUnit
  obtain ⟨z, hz⟩ := ht.exists_left_inv
  exact ⟨z * PowerSeries.C t, -z, by rw [← hz]; ring⟩

private theorem line_prime (v : HeightOneSpectrum (𝓞 F)) :
    let L := Localization (primeDenoms M v Unit)
    ∃ z : ℕ → L, primeEnvelope M v K₁ = Algebra.adjoin P[Unit] (Set.range z) ∧
      ∀ n, algebraMap P[Unit] L (MvPolynomial.C (primeFactorialSeries M n v)) * z n =
        algebraMap P[Unit] L (X₁ ^ n) := by
  intro L
  let a := algebraMap (𝓞 H) P[Unit]
  let i := algebraMap P[Unit] L
  have hp : a (c.pi v) ∣ (residueChar v : P[Unit]) := by
    simpa only [map_natCast] using map_dvd a (prime_residue_dvd (c := c) v)
  let d (j) : P[Unit] := MvPolynomial.C (M.divisionFactor v j)
  have hd (n) : IsUnit (i (d (n + 1))) :=
    IsLocalization.map_units L (⟨_, Submonoid.subset_closure ⟨n, rfl⟩⟩ : primeDenoms M v Unit)
  have ht (n : ℕ) (hn : 0 < n) : ∃ k, d 1 ^ (v.asIdeal.absNorm ^ n) - d (n + 1) =
      a (c.pi v) * k ∧ IsCoprime (d (n + 1)) k := by
    obtain ⟨k, hk, hc⟩ := division_coprime M v n hn
    exact ⟨MvPolynomial.C k, by dsimp only [d]; rw [← map_pow, ← map_sub, hk, map_mul]; rfl,
      hc.map MvPolynomial.C⟩
  obtain ⟨z, hz, hz'⟩ := AdamsFibre.line_monomials (π := a (c.pi v))
    (φ := locFrobenius M v Unit) (δ := dividedFrobenius M v Unit)
    (ae329_pi_regular M v Unit) (fun x ↦ (existsUnique_dividedFrobenius M v Unit x).exists.choose_spec)
    (residueChar_prime v) (absNorm_eq_residueChar_pow_inertiaDeg v)
    (NumberField.HeightOneSpectrum.one_lt_absNorm v) hp (prime_delta_base M v) d hd
    (fun n ↦ by dsimp only [d]; rw [locFrobenius, IsLocalization.map_eq, polyFrobenius_C, division_next])
    ht (MvPolynomial.C PowerSeries.X) X₁
    (by rw [locFrobenius, IsLocalization.map_eq, polyFrobenius_C, M.globalFrobenius_X,
          ← M.X_mul_firstDivisionFactor, map_mul, map_mul]; rfl)
    (by rw [locFrobenius, IsLocalization.map_eq, polyFrobenius_X, map_pow])
    (primeFraction M v) (prime_fraction_eq M v) (primeEnvelope M v K₁) rfl
  refine ⟨z, hz, fun n ↦ ?_⟩
  rw [primeFactorialSeries, map_prod]
  simp only [map_pow]
  exact (hz' n).trans (map_pow _ _ _)


/-- Paper: Complete III.4.2.1.2, p. 310. For `P = S[T]`, `K = (h, T)`, `E` is free over `S` on
the basis `T^n / b_n` (`n ≥ 0`). -/
theorem line_adamsEnvelope_free_basis :
    let P := MvPolynomial Unit (PowerSeries (𝓞 H))
    let K : Ideal P := Ideal.span {MvPolynomial.C PowerSeries.X, MvPolynomial.X ()}
    ∃ b : Module.Basis ℕ (PowerSeries (𝓞 H)) (adamsEnvelope M K), ∀ n : ℕ,
      algebraMap (PowerSeries (𝓞 H)) (Localization (allDenoms M Unit)) (factorialSeries M n) *
        (b n).val = algebraMap P (Localization (allDenoms M Unit)) (MvPolynomial.X () ^ n) := by
  choose z he hz using line_prime M
  let w v n := includePrimeLoc M v Unit (z v n)
  refine line_basis_of_prime_monomials M w ?_ ?_
  · apply le_antisymm
    · apply Algebra.adjoin_le
      intro x hx
      obtain ⟨v, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      rw [he] at hy
      apply (show Algebra.adjoin P[Unit] (Set.range (z v)) ≤
        (Algebra.adjoin P[Unit] (⋃ u, Set.range (w u))).comap (includePrimeLoc M v Unit) from ?_) hy
      apply Algebra.adjoin_le
      rintro _ ⟨n, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, n, rfl⟩)
    · apply Algebra.adjoin_le
      intro x hx
      obtain ⟨v, n, rfl⟩ := Set.mem_iUnion.mp hx
      have hm : z v n ∈ primeEnvelope M v K₁ := by rw [he]; exact Algebra.subset_adjoin ⟨n, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, _, hm, rfl⟩)
  · intro v n
    have h := congrArg (includePrimeLoc M v Unit) (hz v n)
    rw [map_mul, AlgHom.commutes, AlgHom.commutes] at h
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply S P[Unit]]
    exact h

end LineReduction

end ScalarFactorials

/-! ### §III.4.2.1.3: The `h`-factorial filtration, Lemma III.4.2.1.1, and Lemma III.4.2.1.2 -/

section FactorialFiltration

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

section DenominatorUnitHelpers

private theorem allDenoms_units_of_nilpotent_h {ι A : Type} [CommRing A]
    (f : P[ι] →+* A) (hh : IsNilpotent (f (MvPolynomial.C PowerSeries.X)))
    (hc : ∀ b : 𝓞 H, b ≠ 0 → IsUnit (f (MvPolynomial.C (PowerSeries.C b))))
    (s : allDenoms M ι) : IsUnit (f s.val) := by
  refine (iSup_le fun v ↦ ?_ : allDenoms M ι ≤ (IsUnit.submonoid A).comap f) s.property
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  let d := M.divisionFactor v (j + 1)
  change IsUnit (f (MvPolynomial.C d))
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ d - PowerSeries.C d.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  rw [sub_eq_iff_eq_add, add_comm] at hu
  rw [hu, map_add, map_mul, map_add, map_mul]
  apply IsNilpotent.isUnit_add_left_of_commute _ (hc _ (divisionFactor_constantCoeff_ne_zero M v j))
    (Commute.all _ _)
  obtain ⟨n, hn⟩ := hh
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

end DenominatorUnitHelpers

private theorem allDenoms_units_mod_pow {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (s : allDenoms M ι) :
    IsUnit ((Algebra.TensorProduct.includeLeft :
        (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H).toRingHom.comp
      (Ideal.Quotient.mk (K ^ r)) s.val) := by
  let A := TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H
  let l : (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] A := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  let f := l.toRingHom.comp (Ideal.Quotient.mk (K ^ r))
  apply allDenoms_units_of_nilpotent_h M f _ _ s
  · refine ⟨r, ?_⟩
    rw [← map_pow]
    change l (Ideal.Quotient.mk (K ^ r) (MvPolynomial.C PowerSeries.X ^ r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hh r), map_zero]
  · intro b hb
    have he : f (MvPolynomial.C (PowerSeries.C b)) = t (algebraMap (𝓞 H) H b) :=
      (l.commutes b).trans (t.commutes b).symm
    rw [he]
    have hb' : algebraMap (𝓞 H) H b ≠ 0 := fun h ↦
      hb ((FaithfulSMul.algebraMap_injective (𝓞 H) H) (h.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hb').map t

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. Evaluation map `E → (P / K^r) ⊗_B H`. -/
def evalOrderMap {ι : Type} (K : Ideal P[ι]) (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) :
    adamsEnvelope M K →+* TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H :=
  (IsLocalization.lift (allDenoms_units_mod_pow M K hh r)).comp (adamsEnvelope M K).val.toRingHom

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. On elements of `P`, `evalOrderMap` agrees
with the canonical map `P → P / K^r → (P / K^r) ⊗_B H`. -/
theorem evalOrderMap_algebraMap {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (p : P[ι]) :
    evalOrderMap M K hh r (algebraMap P[ι] (adamsEnvelope M K) p) =
      (Algebra.TensorProduct.includeLeft :
        (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H)
        (Ideal.Quotient.mk (K ^ r) p) := by
  change IsLocalization.lift (allDenoms_units_mod_pow M K hh r)
      (algebraMap P[ι] (Localization (allDenoms M ι)) p) = _
  exact IsLocalization.lift_eq (allDenoms_units_mod_pow M K hh r) p

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. Rational order ideal
`M_r = ker(E → (P / K^r) ⊗_B H)`. -/
@[expose] def orderIdeal {ι : Type} (K : Ideal P[ι]) (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (r : ℕ) : Ideal (adamsEnvelope M K) :=
  RingHom.ker (evalOrderMap M K hh r)

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. The `h`-factorial filtration `G_r = b_r M_r`. -/
@[expose] def hFactorialFiltration {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) : Ideal (adamsEnvelope M K) :=
  Ideal.span {algebraMap S (adamsEnvelope M K) (factorialSeries M r)} * orderIdeal M K hh r

section FactorialFiltrationHelpers

private theorem factorialSeries_dvd {i j : ℕ} (hij : i ≤ j) :
    factorialSeries M i ∣ factorialSeries M j := by
  classical
  let hs : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ j}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le j
  rw [factorialSeries, factorialSeries,
    finprod_eq_finsetProd_of_mulSupport_subset _ (s := hs.toFinset)
      (fun v hv ↦ hs.mem_toFinset.mpr (Nat.le_trans (factorialPrime_support_le M i hv) hij)),
    finprod_eq_finsetProd_of_mulSupport_subset _ (s := hs.toFinset)
      (fun v hv ↦ hs.mem_toFinset.mpr (factorialPrime_support_le M j hv))]
  apply Finset.prod_dvd_prod_of_dvd
  intro v _
  refine (Finset.prod_dvd_prod_of_dvd _ _ (fun k _ ↦
    pow_dvd_pow _ (Nat.div_le_div_right hij))).trans ?_
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hij)

private theorem orderIdeal_antitone {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Antitone (orderIdeal M K hh) := by
  intro i j hij x hx
  let q := Ideal.Quotient.factorₐ (𝓞 H) (Ideal.pow_le_pow_right (I := K) hij)
  let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
  let fi : Localization (allDenoms M ι) →+* TensorProduct (𝓞 H) (P[ι] ⧸ K ^ i) H :=
    IsLocalization.lift (allDenoms_units_mod_pow M K hh i)
  let fj : Localization (allDenoms M ι) →+* TensorProduct (𝓞 H) (P[ι] ⧸ K ^ j) H :=
    IsLocalization.lift (allDenoms_units_mod_pow M K hh j)
  have he : fi = f.toRingHom.comp fj := by
    apply IsLocalization.ringHom_ext (allDenoms M ι)
    apply RingHom.ext
    intro p
    dsimp only [fi, fj]
    simp only [RingHom.comp_apply, IsLocalization.lift_eq]
    rfl
  change fi x.val = 0
  change fj x.val = 0 at hx
  rw [he, RingHom.comp_apply, hx, map_zero]

end FactorialFiltrationHelpers

private theorem hFactorialFiltration_antitone {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Antitone (hFactorialFiltration M K hh) := by
  intro i j hij
  apply Ideal.mul_mono
  · rw [Ideal.span_singleton_le_span_singleton]
    exact map_dvd _ (factorialSeries_dvd M hij)
  · exact orderIdeal_antitone M K hh hij

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. The `h`-factorial filtration as a
`Masullo.System` on `E`. -/
def hFactorialSystem {ι : Type} (K : Ideal P[ι]) (hh : MvPolynomial.C PowerSeries.X ∈ K) :
    Masullo.System (adamsEnvelope M K) where
  level := hFactorialFiltration M K hh
  anti := hFactorialFiltration_antitone M K hh

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. Level `r` of `hFactorialSystem` is
`hFactorialFiltration M K hh r = b_r M_r`. -/
theorem hFactorialSystem_level {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) :
    (hFactorialSystem M K hh).level r = hFactorialFiltration M K hh r := by rfl

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. The `h`-factorial completion
`Ê = lim_r E / G_r` as a structured type (`CommRing` and `S`-algebra via `inferInstanceAs`). -/
@[expose] def factorialCompletion {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Type := (hFactorialSystem M K hh).limit
instance instCommRingFactorialCompletionLubinTate {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : CommRing (factorialCompletion M K hh) :=
  inferInstanceAs (CommRing (hFactorialSystem M K hh).limit)
instance instAlgebraSFactorialCompletionLubinTate {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Algebra S (factorialCompletion M K hh) :=
  ((hFactorialSystem M K hh).of.comp (algebraMap S (adamsEnvelope M K))).toAlgebra

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. Canonical `S`-algebra map `E → Ê`. -/
def toFactorialCompletion {ι : Type} (K : Ideal P[ι]) (hh : MvPolynomial.C PowerSeries.X ∈ K) :
    adamsEnvelope M K →ₐ[S] factorialCompletion M K hh where
  __ := (hFactorialSystem M K hh).of
  commutes' _ := rfl

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. Underlying map of
`toFactorialCompletion` is `(hFactorialSystem M K hh).of`. -/
theorem toFactorialCompletion_apply {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (x : adamsEnvelope M K) :
    toFactorialCompletion M K hh x = (hFactorialSystem M K hh).of x := by rfl

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. The `S`-algebra map on `Ê` factors
through `E → Ê`. -/
theorem factorialCompletion_algebraMap {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (s : S) :
    algebraMap S (factorialCompletion M K hh) s =
      (hFactorialSystem M K hh).of (algebraMap S (adamsEnvelope M K) s) := rfl

private theorem baseFactorialSystem_anti :
    Antitone (fun r : ℕ ↦ Ideal.span {PowerSeries.X ^ r * factorialSeries M r}) := by
  intro i j hij
  rw [Ideal.span_singleton_le_span_singleton]
  exact mul_dvd_mul (pow_dvd_pow _ hij) (factorialSeries_dvd M hij)
/-- Paper: Complete III.4.2.1.3, p. 310. The system of ideals `(h^r b_r)` on `S = B⟦h⟧`. -/
def baseFactorialSystem : Masullo.System S where
  level r := Ideal.span {PowerSeries.X ^ r * factorialSeries M r}
  anti := baseFactorialSystem_anti M

/-- Paper: Complete III.4.2.1.3, p. 310. Level `r` of `baseFactorialSystem` is `(h^r b_r)`. -/
theorem baseFactorialSystem_level (r : ℕ) :
    (baseFactorialSystem M).level r = Ideal.span {PowerSeries.X ^ r * factorialSeries M r} := by rfl

section BaseFactorialCompletionHelpers

private theorem system_of_bijective_of_le_pow {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [IsAdicComplete I A] (hI : I ≤ Ring.jacobson A) (D : Masullo.System A)
    (hD : ∀ n, D.level n ≤ I ^ n) : Function.Bijective D.of := by
  constructor
  · intro a b hab
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    exact hD n (Ideal.Quotient.eq.mp (congrArg (fun x : D.limit ↦ x.val n) hab))
  · intro x
    choose a ha using fun n ↦ Ideal.Quotient.mk_surjective (x.val n)
    have ha' {m n : ℕ} (hmn : m ≤ n) : a n ≡ a m [SMOD D.level m] := by
      apply SModEq.sub_mem.mpr
      apply Ideal.Quotient.eq.mp
      rw [← Ideal.Quotient.factor_mk (D.anti hmn), ha, D.compat x hmn, ha]
    have hc {m n : ℕ} (hmn : m ≤ n) : a m ≡ a n [SMOD (I ^ m • ⊤ : Submodule A A)] := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      exact (ha' hmn).symm.mono (hD m)
    obtain ⟨b, hb⟩ := IsPrecomplete.prec (I := I) (M := A) inferInstance @hc
    refine ⟨b, Subtype.ext (funext fun r ↦ ?_)⟩
    let q := Ideal.Quotient.mk (D.level r)
    change q b = x.val r
    rw [← ha r]
    let : IsHausdorff I (A ⧸ D.level r) := IsHausdorff.of_le_jacobson _ _ hI
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    have hbr : a (max r n) ≡ b [SMOD (I ^ n • ⊤ : Submodule A A)] :=
      (hb _).mono (by
        rw [Ideal.smul_eq_mul, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mul_top]
        exact Ideal.pow_le_pow_right (le_max_right _ _))
    have hq : q (a (max r n)) = q (a r) :=
      Ideal.Quotient.eq.mpr (SModEq.sub_mem.mp (ha' (le_max_left _ _)))
    rw [← hq]
    apply SModEq.sub_mem.mpr
    rw [← map_sub]
    have hm : b - a (max r n) ∈ (I ^ n : Ideal A) := by
      simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using SModEq.sub_mem.mp hbr.symm
    exact Submodule.map_le_smul_top (I ^ n) (Ideal.Quotient.mkₐ A (D.level r)).toLinearMap
      ⟨b - a (max r n), hm, rfl⟩

end BaseFactorialCompletionHelpers

/-- Paper: Complete III.4.2.1.3, p. 310. For `h ∈ K`, `h^r b_r E ⊆ G_r`, and the completion of
`S` for `(h^r b_r)` is already `S`. -/
theorem baseFactorialSystem_limit_equiv {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) :
    (∀ r : ℕ, Ideal.span
        {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ r * factorialSeries M r)} ≤
        hFactorialFiltration M K hh r) ∧
      Function.Bijective (baseFactorialSystem M).of := by
  constructor
  · intro r
    have hpow : algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ r) ∈ orderIdeal M K hh r := by
      have h : algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ r) =
          algebraMap P[ι] (adamsEnvelope M K) (MvPolynomial.C PowerSeries.X ^ r) := by
        rw [map_pow, map_pow]
        rfl
      rw [orderIdeal, RingHom.mem_ker, h, evalOrderMap_algebraMap,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hh r), map_zero]
    rw [Ideal.span_singleton_le_iff_mem, hFactorialFiltration, map_mul]
    exact Ideal.mem_span_singleton_mul.mpr ⟨_, hpow, mul_comm _ _⟩
  · let I : Ideal S := Ideal.span {PowerSeries.X}
    apply system_of_bijective_of_le_pow I
    · rw [Ideal.span_singleton_le_iff_mem, Ring.mem_jacobson_iff]
      intro y
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, PowerSeries.constantCoeff_X,
        zero_mul, map_one, zero_add]
      exact isUnit_one
    · intro r
      dsimp only [I]
      rw [baseFactorialSystem_level, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
      exact dvd_mul_right _ _

/-! #### The special fibre `E_0 = E / h` and Lemma III.4.2.1.1 -/

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The special-fibre polynomial ring `P_0 = P / h`. -/
@[expose] def specialFibrePoly (H : Type) [Field H] [NumberField H] (ι : Type) : Type :=
  MvPolynomial ι (PowerSeries (𝓞 H)) ⧸
    Ideal.span {(MvPolynomial.C PowerSeries.X : MvPolynomial ι (PowerSeries (𝓞 H)))}
instance instCommRingSpecialFibrePolyLubinTate (ι : Type) : CommRing (specialFibrePoly H ι) :=
  inferInstanceAs (CommRing (P[ι] ⧸ Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])}))
instance instAlgebraBSpecialFibrePolyLubinTate (ι : Type) :
    Algebra (𝓞 H) (specialFibrePoly H ι) :=
  inferInstanceAs (Algebra (𝓞 H) (P[ι] ⧸ Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])}))

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The quotient projection `P → P_0 = P / h`. -/
@[expose] def toSpecialFibrePoly (H : Type) [Field H] [NumberField H] (ι : Type) :
    MvPolynomial ι (PowerSeries (𝓞 H)) →+* specialFibrePoly H ι :=
  Ideal.Quotient.mk (Ideal.span {(MvPolynomial.C PowerSeries.X : MvPolynomial ι (PowerSeries (𝓞 H)))})

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The special-fibre ideal `K_0 = K / hP` in `P_0`. -/
@[expose] def specialFibreIdeal {ι : Type} (K : Ideal P[ι]) : Ideal (specialFibrePoly H ι) :=
  K.map (toSpecialFibrePoly H ι)

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The special-fibre algebra `E_0 = E / h`. -/
@[expose] def specialFibreEnvelope {ι : Type} (K : Ideal P[ι]) : Type :=
  adamsEnvelope M K ⧸ Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}
instance instCommRingSpecialFibreEnvelopeLubinTate {ι : Type} (K : Ideal P[ι]) :
    CommRing (specialFibreEnvelope M K) :=
  inferInstanceAs (CommRing (adamsEnvelope M K ⧸
    Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}))
instance instAlgebraBSpecialFibreEnvelopeLubinTate {ι : Type} (K : Ideal P[ι]) :
    Algebra (𝓞 H) (specialFibreEnvelope M K) :=
  inferInstanceAs (Algebra (𝓞 H) (adamsEnvelope M K ⧸
    Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}))

/-- Paper: Complete Lemma III.4.2.1.1 and (III.4.2.1.8), pp. 310–311. Reduction `ρ : E → E_0`. -/
@[expose] def toSpecialFibreEnvelope {ι : Type} (K : Ideal P[ι]) :
    adamsEnvelope M K →+* specialFibreEnvelope M K :=
  Ideal.Quotient.mk (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})

private theorem polyToSpecialFibreEnvelope_kills_h {ι : Type} (K : Ideal P[ι]) (x : P[ι])
    (hx : x ∈ Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])}) :
    ((toSpecialFibreEnvelope M K).comp (algebraMap P[ι] (adamsEnvelope M K))) x = 0 := by
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  have hz : toSpecialFibreEnvelope M K
      (algebraMap P[ι] (adamsEnvelope M K) (MvPolynomial.C PowerSeries.X)) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
      (algebraMap S (adamsEnvelope M K) PowerSeries.X) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_mul, RingHom.comp_apply, hz, zero_mul]
/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The canonical map `P_0 → E_0`. -/
def polyToSpecialFibreEnvelope {ι : Type} (K : Ideal P[ι]) :
    specialFibrePoly H ι →+* specialFibreEnvelope M K :=
  Ideal.Quotient.lift (Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])})
    ((toSpecialFibreEnvelope M K).comp (algebraMap P[ι] (adamsEnvelope M K)))
    (polyToSpecialFibreEnvelope_kills_h M K)

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. Compatibility of `P_0 → E_0` with `P → E → E_0`. -/
theorem polyToSpecialFibreEnvelope_comp {ι : Type} (K : Ideal P[ι]) :
    (polyToSpecialFibreEnvelope M K).comp (toSpecialFibrePoly H ι) =
      (toSpecialFibreEnvelope M K).comp (algebraMap P[ι] (adamsEnvelope M K)) := by
  exact RingHom.ext fun _ ↦ rfl

private theorem allDenoms_units_specialRat (ι : Type) (s : allDenoms M ι) :
    IsUnit ((Algebra.TensorProduct.includeLeft :
        specialFibrePoly H ι →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H).toRingHom.comp
      (toSpecialFibrePoly H ι) s.val) := by
  let A := TensorProduct (𝓞 H) (specialFibrePoly H ι) H
  let l : specialFibrePoly H ι →ₐ[𝓞 H] A := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  let f := l.toRingHom.comp (toSpecialFibrePoly H ι)
  apply allDenoms_units_of_nilpotent_h M f _ _ s
  · refine ⟨1, ?_⟩
    rw [pow_one]
    have hz : toSpecialFibrePoly H ι (MvPolynomial.C PowerSeries.X) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    change l (toSpecialFibrePoly H ι (MvPolynomial.C PowerSeries.X)) = 0
    rw [hz, map_zero]
  · intro b hb
    have he : f (MvPolynomial.C (PowerSeries.C b)) = t (algebraMap (𝓞 H) H b) :=
      (l.commutes b).trans (t.commutes b).symm
    rw [he]
    have hb' : algebraMap (𝓞 H) H b ≠ 0 := fun h ↦
      hb ((FaithfulSMul.algebraMap_injective (𝓞 H) H) (h.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hb').map t
private theorem specialFibreToRat_kills_h {ι : Type} (K : Ideal P[ι]) (x : adamsEnvelope M K)
    (hx : x ∈ Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) :
    ((IsLocalization.lift (allDenoms_units_specialRat M ι)).comp
      (adamsEnvelope M K).val.toRingHom) x = 0 := by
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [map_mul, RingHom.comp_apply]
  change IsLocalization.lift (allDenoms_units_specialRat M ι)
    (algebraMap P[ι] (Localization (allDenoms M ι)) (MvPolynomial.C PowerSeries.X)) * _ = 0
  have hz : toSpecialFibrePoly H ι (MvPolynomial.C PowerSeries.X) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [IsLocalization.lift_eq, RingHom.comp_apply, hz, map_zero, zero_mul]
/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The canonical homomorphism `E_0 → P_0 ⊗_B H`. -/
def specialFibreToRat {ι : Type} (K : Ideal P[ι]) :
    specialFibreEnvelope M K →+* TensorProduct (𝓞 H) (specialFibrePoly H ι) H :=
  Ideal.Quotient.lift (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
    ((IsLocalization.lift (allDenoms_units_specialRat M ι)).comp (adamsEnvelope M K).val.toRingHom)
    (specialFibreToRat_kills_h M K)

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The homomorphism `E_0 → P_0 ⊗_B H` restricts along
`P_0 → E_0` to `includeLeft : P_0 → P_0 ⊗_B H`. -/
theorem specialFibreToRat_comp {ι : Type} (K : Ideal P[ι]) :
    (specialFibreToRat M K).comp (polyToSpecialFibreEnvelope M K) =
      (Algebra.TensorProduct.includeLeft :
        specialFibrePoly H ι →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H).toRingHom := by
  ext q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact IsLocalization.lift_eq (allDenoms_units_specialRat M ι) p

private theorem primeCompl_units_H (v : HeightOneSpectrum (𝓞 F))
    (s : v.asIdeal.primeCompl) : IsUnit (algebraMap (𝓞 F) H s.val) := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hs : (s : 𝓞 F) = 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 F) H) (hz.trans (map_zero _).symm)
  exact s.property (hs.symm ▸ v.asIdeal.zero_mem)
/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The canonical embedding `A_{(𝔭_v)} → H`. -/
def localRingToH (v : HeightOneSpectrum (𝓞 F)) : Localization.AtPrime v.asIdeal →+* H :=
  IsLocalization.lift (primeCompl_units_H (F := F) (H := H) v)

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. On `A = 𝓞 F`, `localRingToH` agrees with
`algebraMap (𝓞 F) H`. -/
theorem localRingToH_algebraMap (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) :
    localRingToH (F := F) (H := H) v (algebraMap (𝓞 F) (Localization.AtPrime v.asIdeal) a) =
      algebraMap (𝓞 F) H a := by
  exact IsLocalization.lift_eq (primeCompl_units_H (F := F) (H := H) v) a

section FlatReduction

private theorem prime_loc_injective (v : HeightOneSpectrum (𝓞 F)) (ι : Type) :
    Function.Injective (algebraMap P[ι] (Localization (primeDenoms M v ι))) :=
  IsLocalization.injective _ <|
    (le_iSup (fun u ↦ primeDenoms M u ι) v).trans (ae329_all_regular M ι)

private theorem prime_denoms_mod_h (v : HeightOneSpectrum (𝓞 F)) (ι : Type) :
    primeDenoms M v ι ≤ (nonZeroDivisors (MvPolynomial ι (𝓞 H))).comap
      (MvPolynomial.map PowerSeries.constantCoeff) := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  rw [MvPolynomial.map_C, MvPolynomial.C_ne_zero]
  exact divisionFactor_constantCoeff_ne_zero M v j

-- If π cancels modulo h, each division factor cancels there as well. Clearing
-- these factors reduces cancellation of any nonzero scalar to the polynomial ring.
private theorem prime_strict {ι : Type} (K : Ideal P[ι]) (v : HeightOneSpectrum (𝓞 F))
    (hp : ∀ y : primeEnvelope M v K,
      algebraMap S (primeEnvelope M v K) PowerSeries.X ∣
        algebraMap (𝓞 H) (primeEnvelope M v K) (c.pi v) * y →
      algebraMap S (primeEnvelope M v K) PowerSeries.X ∣ y)
    (b : 𝓞 H) (hb : b ≠ 0) (x : primeEnvelope M v K)
    (hx : algebraMap S (primeEnvelope M v K) PowerSeries.X ∣
      algebraMap (𝓞 H) (primeEnvelope M v K) b * x) :
    algebraMap S (primeEnvelope M v K) PowerSeries.X ∣ x := by
  let E := primeEnvelope M v K
  let a := algebraMap P[ι] E
  let h : P[ι] := MvPolynomial.C PowerSeries.X
  let l := algebraMap P[ι] (Localization (primeDenoms M v ι))
  let e : P[ι] →+* MvPolynomial ι (𝓞 H) := MvPolynomial.map PowerSeries.constantCoeff
  have hi := prime_loc_injective M v ι
  have hn := prime_denoms_mod_h M v ι
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (primeDenoms M v ι) x.val
  have hs' : x * a s.val = a p := Subtype.ext hs
  have hdiv : h ∣ p := by
    obtain ⟨y, hy⟩ := hx
    obtain ⟨⟨q, t⟩, ht⟩ := IsLocalization.surj (primeDenoms M v ι) y.val
    let b' : P[ι] := MvPolynomial.C (PowerSeries.C b)
    have hy' : l b' * x.val = l h * y.val := congrArg Subtype.val hy
    have he : b' * p * t.val = h * q * s.val := by
      apply hi
      simp only [map_mul]
      rw [← hs, ← ht, ← mul_assoc, hy', ← mul_assoc, mul_right_comm]
    rw [MvPolynomial.C_dvd_iff_map_hom_eq_zero PowerSeries.constantCoeff PowerSeries.X
      (fun _ ↦ PowerSeries.X_dvd_iff.symm)]
    have he' := congrArg e he
    have hz : e h = 0 := by rw [MvPolynomial.map_C, PowerSeries.constantCoeff_X, map_zero]
    have hb' : e b' ≠ 0 := by
      rw [MvPolynomial.map_C, PowerSeries.constantCoeff_C, MvPolynomial.C_ne_zero]
      exact hb
    rw [map_mul, map_mul, map_mul, map_mul, hz, zero_mul, zero_mul] at he'
    have ht' : e t.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (hn t.property)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he').resolve_right ht')).resolve_left hb'
  have cancel (d : P[ι]) (hd : d ∈ primeDenoms M v ι) :
      ∀ z : E, a h ∣ z * a d → a h ∣ z := by
    induction hd using Submonoid.closure_induction with
    | one => intro z hz; rwa [map_one, mul_one] at hz
    | mul d f _ _ hd hf =>
      intro z hz
      rw [map_mul, ← mul_assoc] at hz
      exact hd _ (hf _ hz)
    | mem d hd =>
      obtain ⟨j, rfl⟩ := hd
      intro z hz
      let D := M.divisionFactor v (j + 1)
      have hd : PowerSeries.X ∣ D - PowerSeries.C D.constantCoeff := by
        rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
      have hd' := map_dvd (a.comp MvPolynomial.C) hd
      rw [map_sub] at hd'
      have hd'' := dvd_sub hz (dvd_mul_of_dvd_right hd' z)
      dsimp only [D, RingHom.comp_apply] at hd''
      rw [mul_sub, sub_sub_cancel] at hd''
      obtain ⟨u, hu⟩ : D.constantCoeff ∣ c.pi v := by
        rw [← Ideal.mem_span_singleton, divisionFactor_constantCoeff_span, ← c.generates]
        exact Ideal.mem_span_singleton_self _
      apply hp
      rw [hu, map_mul, mul_comm, ← mul_assoc]
      exact dvd_mul_of_dvd_left hd'' _
  exact cancel _ s.property x (hs'.symm ▸ map_dvd a hdiv)

private def toGlobal {ι : Type} (K : Ideal P[ι]) (v : HeightOneSpectrum (𝓞 F)) :
    primeEnvelope M v K →ₐ[P[ι]] adamsEnvelope M K :=
  ((includePrimeLoc M v ι).comp (primeEnvelope M v K).val).codRestrict
    (adamsEnvelope M K) fun x ↦
      Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, x.val, x.property, rfl⟩)

-- Clear all but one place at a maximal ideal. This works both for testing
-- torsion modulo h and for gluing the bounds on truncated denominators.
private theorem clearToPrime {ι : Type} (K : Ideal P[ι]) (m : Ideal P[ι]) (hm : m.IsMaximal) :
    ∃ v, ∀ x : adamsEnvelope M K, ∃ s : m.primeCompl, ∃ y : primeEnvelope M v K,
      toGlobal M K v y = algebraMap P[ι] (adamsEnvelope M K) s.val * x := by
  obtain ⟨v, hv⟩ := ae329_one_prime M m hm
  let i := (includePrimeLoc M v ι).comp (primeEnvelope M v K).val
  have h : adamsEnvelope M K ≤ ae329_clear i.range m.primeCompl := by
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨u, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
    by_cases huv : u = v
    · subst u
      exact ⟨1, i.range.mul_mem (i.range.algebraMap_mem _) ⟨⟨y, hy⟩, rfl⟩⟩
    obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (primeDenoms M u ι) y
    refine ⟨⟨s.val, hv u huv s.property⟩, ?_⟩
    have he := congrArg (includePrimeLoc M u ι) hs
    rw [map_mul, AlgHom.commutes, AlgHom.commutes, mul_comm] at he
    exact he.symm ▸ i.range.algebraMap_mem p
  refine ⟨v, fun x ↦ ?_⟩
  obtain ⟨s, hs⟩ := h x.property
  obtain ⟨y, hy⟩ := (AlgHom.mem_range i).mp hs
  exact ⟨s, y, Subtype.ext hy⟩

private theorem flat_of_prime_strict {ι : Type} (K : Ideal P[ι])
    (hp : ∀ (v : HeightOneSpectrum (𝓞 F)) (y : primeEnvelope M v K),
      algebraMap S (primeEnvelope M v K) PowerSeries.X ∣
        algebraMap (𝓞 H) (primeEnvelope M v K) (c.pi v) * y →
      algebraMap S (primeEnvelope M v K) PowerSeries.X ∣ y) :
    Module.Flat (𝓞 H) (specialFibreEnvelope M K) := by
  let E := adamsEnvelope M K
  let h : P[ι] := MvPolynomial.C PowerSeries.X
  let a := algebraMap P[ι] E
  let q := toSpecialFibreEnvelope M K
  have : Module.IsTorsionFree (𝓞 H) (specialFibreEnvelope M K) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro b z hz
    refine or_iff_not_imp_left.mpr fun hb ↦ ?_
    rw [Algebra.smul_def] at hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {a h}) z
    let b' : P[ι] := MvPolynomial.C (PowerSeries.C b)
    have hd : a h ∣ a b' * x := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (show q (a b' * x) = 0 by rw [map_mul]; exact hz))
    obtain ⟨y, hy⟩ := hd
    by_contra hne
    let I := (Ideal.span {a h} : Ideal E).colon (Ideal.span {x})
    have hproper : I ≠ ⊤ := by
      intro he
      have hx := Ideal.mem_colon_span_singleton.mp ((Ideal.eq_top_iff_one I).mp he)
      rw [one_mul] at hx
      exact hne (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (Ideal.comap_ne_top a hproper)
    obtain ⟨v, hv⟩ := clearToPrime M K m hm
    obtain ⟨s, u, hu⟩ := hv x
    obtain ⟨t, w, hw⟩ := hv y
    let i := toGlobal M K v
    let d := algebraMap P[ι] (primeEnvelope M v K)
    have hi : Function.Injective i := fun _ _ he ↦ Subtype.ext
      (ae329_loc_injective (U := primeDenoms M v ι) (includePrimeLoc M v ι)
        (IsLocalization.injective _ (ae329_all_regular M ι)) (congrArg Subtype.val he))
    have he : d b' * (d t.val * u) = d h * (d s.val * w) := by
      apply hi
      simp only [map_mul, d, AlgHom.commutes, i, hu, hw]
      rw [mul_left_comm, mul_left_comm (a b'), hy]
      ac_rfl
    obtain ⟨r, hr⟩ := prime_strict M K v (hp v) b hb (d t.val * u) ⟨_, he⟩
    apply Ideal.mem_primeCompl_iff.mp (t * s).property
    apply hle
    apply Ideal.mem_colon_span_singleton.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨i r, ?_⟩
    have hr' : i (d t.val * u) = i (d h * r) := congrArg i hr
    rw [map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, hu, ← mul_assoc, ← map_mul] at hr'
    exact hr'
  infer_instance

end FlatReduction

section PrimeFibre

-- Specialize the coordinate argument to P → B[Xᵢ] → R. It gives cancellation
-- of π on the fibre and, at the same time, generators with wₙ^Q = π wₙ₊₁.
private theorem prime_towers {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (v : HeightOneSpectrum (𝓞 F)) :
    let K := RingHom.ker (presentationMap H u)
    let A := primeEnvelope M v K
    let l := algebraMap P[ι] A
    let r := Ideal.Quotient.mk (Ideal.span {algebraMap S A PowerSeries.X})
    IsRegular (r (algebraMap (𝓞 H) A (c.pi v))) ∧
      ∃ w : K → ℕ → A ⧸ Ideal.span {algebraMap S A PowerSeries.X}, (∀ x, w x 0 = r (l x.val)) ∧
        (∀ x n, w x n ^ v.asIdeal.absNorm = r (algebraMap (𝓞 H) A (c.pi v)) * w x (n + 1)) ∧
        ∀ H' : Subring (A ⧸ Ideal.span {algebraMap S A PowerSeries.X}), (∀ x, r (l x) ∈ H') →
          (∀ x n, w x n ∈ H') → H' = ⊤ := by
  intro K A l r
  let q := MvPolynomial.map (σ := ι) (PowerSeries.constantCoeff (R := 𝓞 H))
  let f : MvPolynomial ι (𝓞 H) →ₐ[𝓞 H] R := MvPolynomial.aeval u
  have he (x : P[ι]) : f (q x) = presentationMap H u x :=
    MvPolynomial.eval₂Hom_map_hom _ _ _ _
  have hf : Function.Surjective f := fun x ↦ by
    obtain ⟨y, hy⟩ := hu x
    exact ⟨q y, (he y).trans hy⟩
  have hK : K = (RingHom.ker f.toRingHom).comap q := by
    ext x
    exact (congrArg (· = 0) (he x)).symm.to_iff
  let L := Localization (primeDenoms M v ι)
  let a := algebraMap (𝓞 H) P[ι]
  let i := algebraMap P[ι] L
  have hi := prime_loc_injective M v ι
  have hn := prime_denoms_mod_h M v ι
  obtain ⟨e, he'⟩ := prime_psi_pi M v
  have hp : a (c.pi v) ∣ (residueChar v : P[ι]) := by
    simpa only [map_natCast] using map_dvd a (prime_residue_dvd (c := c) v)
  refine AdamsFibre.fractions q (MvPolynomial.map_surjective _ PowerSeries.constantCoeff_surj)
    f hf K hK (primeDenoms M v ι) hi (fun s ↦ isRegular_iff_mem_nonZeroDivisors.mpr (hn s.property))
    (MvPolynomial.C PowerSeries.X) ?_ (c.pi v)
    (isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero (prime_pi_ne v)))
    (a (c.pi v)) (MvPolynomial.C (M.divisionFactor v 1)) ?_ ?_ (ae329_pi_regular M v ι)
    (IsLocalization.map_units L (⟨_, Submonoid.subset_closure ⟨0, rfl⟩⟩ : primeDenoms M v ι))
    (NumberField.HeightOneSpectrum.one_lt_absNorm v) (residueChar_prime v)
    (absNorm_eq_residueChar_pow_inertiaDeg v) hp (Units.map a.toMonoidHom e)
    (locFrobenius M v ι) (dividedFrobenius M v ι)
    (fun x ↦ (existsUnique_dividedFrobenius M v ι x).exists.choose_spec)
    ?_ ?_ (prime_delta_base M v) (primeFraction M v) (prime_fraction_eq M v) A rfl
  · intro x
    dsimp only [q]
    rw [MvPolynomial.C_dvd_iff_map_hom_eq_zero PowerSeries.constantCoeff PowerSeries.X
      (fun _ ↦ PowerSeries.X_dvd_iff.symm)]
  · change q (MvPolynomial.C (PowerSeries.C (c.pi v))) = MvPolynomial.C _
    rw [MvPolynomial.map_C, PowerSeries.constantCoeff_C]
  · change _ = q (MvPolynomial.C (PowerSeries.C (c.pi v)))
    rw [MvPolynomial.map_C, MvPolynomial.map_C, PowerSeries.constantCoeff_C,
      show M.divisionFactor v 1 = M.firstDivisionFactor v from rfl, M.firstDivisionFactor_constantCoeff]
  · change locFrobenius M v ι (i (MvPolynomial.C (PowerSeries.C (c.pi v)))) =
      i (MvPolynomial.C (PowerSeries.C (c.pi v))) * i (MvPolynomial.C (PowerSeries.C e.val))
    rw [locFrobenius, IsLocalization.map_eq, polyFrobenius_C, M.globalFrobenius_C,
      he', map_mul, map_mul, map_mul]
  · rw [locFrobenius, IsLocalization.map_eq, polyFrobenius_C, M.globalFrobenius_X,
      ← M.X_mul_firstDivisionFactor, map_mul, map_mul]
    rfl

end PrimeFibre

/-- Paper: Complete Lemma III.4.2.1.1 (flatness), p. 310. For smooth `R` with finite presentation
`P = S[X_1,…,X_l] ↠ R` and kernel `K`, `E_0 = E / h` is `B`-flat. -/
theorem specialFibreEnvelope_flat {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    Module.Flat (𝓞 H) (specialFibreEnvelope M (RingHom.ker (presentationMap H u))) := by
  apply flat_of_prime_strict
  intro v x hx
  have hr := (prime_towers M hR u hu v).1
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hr.left.mul_left_eq_zero_iff.mp
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton.mpr hx

section SpecialFibreEmbedding

-- Two maps out of the envelope agree once they agree on polynomials and the
-- denominators become units in the target.
private theorem rel343_00_ext {ι A : Type} [CommRing A] (K : Ideal P[ι])
    (f g : adamsEnvelope M K →+* A)
    (he : ∀ p, f (algebraMap P[ι] (adamsEnvelope M K) p) =
      g (algebraMap P[ι] (adamsEnvelope M K) p))
    (hu : ∀ s : allDenoms M ι, IsUnit (f (algebraMap P[ι] (adamsEnvelope M K) s.val))) :
    f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (allDenoms M ι) x.val
  have h : x * algebraMap P[ι] (adamsEnvelope M K) s.val =
      algebraMap P[ι] (adamsEnvelope M K) a := Subtype.ext hs
  apply (hu s).mul_right_cancel
  rw [← map_mul, h, he, he, ← map_mul, h]

private theorem rel343_00_injective_of_flat {ι : Type} (K : Ideal P[ι])
    [Module.Flat (𝓞 H) (specialFibreEnvelope M K)] : Function.Injective (specialFibreToRat M K) := by
  let q : specialFibrePoly H ι →ₐ[𝓞 H] specialFibreEnvelope M K :=
    { __ := polyToSpecialFibreEnvelope M K
      commutes' := fun _ ↦ rfl }
  let t := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
  let l : specialFibreEnvelope M K →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibreEnvelope M K) H :=
    Algebra.TensorProduct.includeLeft
  let ρ := toSpecialFibreEnvelope M K
  let f := t.toRingHom.comp ((specialFibreToRat M K).comp ρ)
  let i : specialFibrePoly H ι →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H :=
    Algebra.TensorProduct.includeLeft
  have hp (p : P[ι]) : f (algebraMap P[ι] (adamsEnvelope M K) p) =
      t (i (toSpecialFibrePoly H ι p)) :=
    congrArg t (RingHom.congr_fun (specialFibreToRat_comp M K) (toSpecialFibrePoly H ι p))
  have he : f = l.toRingHom.comp ρ := by
    apply rel343_00_ext M K
    · intro p
      exact (hp p).trans (DFunLike.congr_fun
        (Algebra.TensorProduct.map_comp_includeLeft q (AlgHom.id (𝓞 H) H)) (toSpecialFibrePoly H ι p))
    · intro s
      rw [hp]
      exact (allDenoms_units_specialRat M ι s).map t
  have hi : Function.Injective l := Algebra.TensorProduct.includeLeft_injective
    (FaithfulSMul.algebraMap_injective (𝓞 H) H)
  intro x y h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) y
  have hab : f a = f b := congrArg t h
  rw [he] at hab
  exact hi hab

end SpecialFibreEmbedding

/-- Paper: Complete Lemma III.4.2.1.1 (embedding), p. 310. `E_0 = E / h` embeds into `P_0 ⊗_B H`. -/
theorem specialFibreToRat_injective {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    Function.Injective (specialFibreToRat M (RingHom.ker (presentationMap H u))) := by
  let := specialFibreEnvelope_flat M hR u hu
  exact rel343_00_injective_of_flat M _

section Weights

private theorem weight_extend {Q n b : ℕ} (hQ : 1 < Q) (hn : n ≤ b) :
    qFactorialVal Q n = ∑ j ∈ Finset.Icc 1 b, n / Q ^ j := by
  rw [qFactorialVal]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hn) fun j hj hjn ↦ ?_
  have hnj : n < j := by simp only [Finset.mem_Icc] at hj hjn; omega
  exact Nat.div_eq_of_lt (hnj.trans (Nat.lt_pow_self hQ))

private theorem weight_step {Q : ℕ} (hQ : 1 < Q) (n : ℕ) :
    qFactorialVal Q n = n / Q + qFactorialVal Q (n / Q) := by
  have hback (f : ℕ → ℕ) (b : ℕ) :
      (∑ j ∈ Finset.range b, f (j + 1)) = ∑ j ∈ Finset.Icc 1 b, f j := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_add' f 0 b (c := 1), zero_add]
    exact congrArg (fun s : Finset ℕ ↦ ∑ j ∈ s, f j) (Finset.Ico_succ_right_eq_Icc 1 b)
  rw [weight_extend hQ (Nat.le_succ n), weight_extend hQ (Nat.div_le_self n Q),
    ← hback (fun j ↦ n / Q ^ j), ← hback (fun j ↦ n / Q / Q ^ j),
    Finset.sum_range_succ']
  simp only [Nat.div_div_eq_div_mul, pow_succ', pow_zero, mul_one]
  rw [add_comm]

private theorem weight_pow {Q : ℕ} (hQ : 1 < Q) (j : ℕ) :
    qFactorialVal Q (Q ^ (j + 1)) = qFactorialVal Q (Q ^ j) * Q + 1 := by
  have hm (n : ℕ) : qFactorialVal Q (Q ^ (n + 1)) = Q ^ n + qFactorialVal Q (Q ^ n) := by
    rw [weight_step hQ, pow_succ, Nat.mul_div_cancel _ (by omega : 0 < Q)]
  induction j with
  | zero =>
    rw [hm, pow_zero, weight_step hQ 1, Nat.div_eq_of_lt hQ]
    simp [qFactorialVal]
  | succ j ih =>
    rw [hm (j + 1), hm j, pow_succ]
    rw [hm j] at ih
    refine Eq.trans (congrArg (Q ^ j * Q + ·) ih) ?_
    ring

-- Base-Q expansion converts towers into the full family of divided powers.
-- For the converse it suffices to take exponents Q^j.
private theorem tower_mem_iff {T : Type} [CommRing T] {Q : ℕ} (hQ : 1 < Q)
    (U : Subring T) (a b : T) (ha : IsUnit a)
    (hab : ∃ k ∈ U, b = a * k) (hba : ∃ k ∈ U, a = b * k)
    (w z : ℕ → T) (hw : ∀ n, w n ^ Q = a * w (n + 1))
    (hz : ∀ n, b ^ qFactorialVal Q n * z n = w 0 ^ n) :
    (∀ n, w n ∈ U) ↔ ∀ n, 1 ≤ n → z n ∈ U := by
  constructor
  · intro h n _
    obtain ⟨k, hk, he⟩ := hba
    have hb : IsUnit b := isUnit_of_dvd_unit ⟨k, he⟩ ha
    suffices ∀ n j, ∃ x ∈ U, b ^ qFactorialVal Q n * x = w j ^ n by
      obtain ⟨x, hx, he⟩ := this n 0
      exact (show x = z n from (hb.pow _).mul_left_cancel (he.trans (hz n).symm)) ▸ hx
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j
      by_cases hm : m = 0
      · subst m
        exact ⟨1, U.one_mem, by simp [qFactorialVal]⟩
      obtain ⟨x, hx, hx'⟩ := ih (m / Q) (Nat.div_lt_self (by omega) hQ) (j + 1)
      refine ⟨k ^ (m / Q) * x * w j ^ (m % Q),
        U.mul_mem (U.mul_mem (U.pow_mem hk _) hx) (U.pow_mem (h _) _), ?_⟩
      rw [weight_step hQ, pow_add, ← mul_assoc, mul_mul_mul_comm _ _ (k ^ _),
        ← mul_pow, ← he, hx', ← mul_pow, ← hw, ← pow_mul, ← pow_add, Nat.div_add_mod]
  · intro h j
    obtain ⟨k, hk, he⟩ := hab
    have he' (n : ℕ) : a ^ qFactorialVal Q (Q ^ n) * w n = w 0 ^ (Q ^ n) := by
      induction n with
      | zero =>
        rw [pow_zero, weight_step hQ, Nat.div_eq_of_lt hQ]
        simp [qFactorialVal]
      | succ n ih =>
        rw [weight_pow hQ, pow_add, pow_one, mul_assoc, ← hw, pow_mul, ← mul_pow, ih, pow_succ, pow_mul]
    have hj : k ^ qFactorialVal Q (Q ^ j) * z (Q ^ j) = w j := by
      apply (ha.pow (qFactorialVal Q (Q ^ j))).mul_left_cancel
      rw [← mul_assoc, ← mul_pow, ← he, hz, he']
    rw [← hj]
    exact U.mul_mem (U.pow_mem hk _) (h _ (Nat.one_le_pow _ _ (by omega)))

end Weights

section LocalGenerators

-- In a subring containing both coefficient rings, π and the local uniformizer
-- generate the same ideal. The generators at all other places become units.
private theorem local_scalars (v : HeightOneSpectrum (𝓞 F))
    (ϖ : Localization.AtPrime v.asIdeal) (hϖ : Irreducible ϖ)
    {T : Type} [CommRing T] (j : 𝓞 H →+* T) (l : Localization.AtPrime v.asIdeal →+* T)
    (hj : j.comp (algebraMap (𝓞 F) (𝓞 H)) = l.comp (algebraMap (𝓞 F) _))
    (U : Subring T) (hU : j.range ≤ U) (hV : l.range ≤ U) :
    (∃ k ∈ U, l ϖ = j (c.pi v) * k) ∧ (∃ k ∈ U, j (c.pi v) = l ϖ * k) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → ∀ d : 𝓞 H,
        Ideal.span {d} = w.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) →
        ∃ k ∈ U, j d * k = 1 := by
  let i := j.codRestrict U (fun x ↦ hU ⟨x, rfl⟩)
  let t := l.codRestrict U (fun x ↦ hV ⟨x, rfl⟩)
  have he : i.comp (algebraMap (𝓞 F) (𝓞 H)) = t.comp (algebraMap (𝓞 F) _) :=
    RingHom.ext fun x ↦ Subtype.ext (RingHom.congr_fun hj x)
  let : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F) v.ne_bot _
  have hspan : Ideal.span {i (c.pi v)} = Ideal.span {t ϖ} := by
    have hh := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
    have h := congrArg (Ideal.map i) (c.generates v)
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_map, he, ← Ideal.map_map,
      Localization.AtPrime.map_eq_maximalIdeal, hh, Ideal.map_span, Set.image_singleton] at h
    exact h
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp (show t ϖ ∈ Ideal.span {i (c.pi v)} by
    rw [hspan]; exact Ideal.mem_span_singleton_self _)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (show i (c.pi v) ∈ Ideal.span {t ϖ} by
    rw [← hspan]; exact Ideal.mem_span_singleton_self _)
  refine ⟨⟨x, x.property, congrArg Subtype.val hx⟩, ⟨y, y.property, congrArg Subtype.val hy⟩, ?_⟩
  intro w hw d hd
  have hne : ¬w.asIdeal ≤ v.asIdeal :=
    fun h ↦ hw (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isMaximal.ne_top h))
  obtain ⟨a, ha, hav⟩ := Set.not_subset.mp hne
  have hu := (IsLocalization.map_units (Localization.AtPrime v.asIdeal)
    (⟨a, hav⟩ : v.asIdeal.primeCompl)).map t
  have hdiv : i d ∣ t (algebraMap (𝓞 F) _ a) := by
    rw [← RingHom.comp_apply, ← he, RingHom.comp_apply]
    apply map_dvd
    rw [← Ideal.mem_span_singleton, hd]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨k, hk⟩ := (isUnit_of_dvd_unit hdiv hu).exists_right_inv
  exact ⟨k, k.property, congrArg Subtype.val hk⟩

private theorem tower_image {B T : Type} [CommRing B] [CommRing T]
    {Q : ℕ} (hQ : 1 < Q) (g : B →+* T) (U : Subring T)
    (π : B) (a b : T) (ha : g π = a) (ha' : IsUnit a)
    (hab : ∃ k ∈ U, b = a * k) (hba : ∃ k ∈ U, a = b * k)
    (w : ℕ → B) (z : ℕ → T) (hw : ∀ n, w n ^ Q = π * w (n + 1))
    (hz : ∀ n, b ^ qFactorialVal Q n * z n = g (w 0) ^ n) :
    (∀ n, g (w n) ∈ U) ↔ ∀ n, 1 ≤ n → z n ∈ U :=
  tower_mem_iff hQ U a b ha' hab hba (fun n ↦ g (w n)) z
    (fun n ↦ by rw [← map_pow, hw, map_mul, ha]) hz

private theorem prime_image {R ι T : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (v : HeightOneSpectrum (𝓞 F)) [CommRing T] :
    let K := RingHom.ker (presentationMap H u)
    let A := primeEnvelope M v K
    let i := algebraMap P[ι] A
    ∀ (f : A →+* T), f (algebraMap S A PowerSeries.X) = 0 →
    ∀ (U : Subring T), (∀ x, f (i x) ∈ U) →
    ∀ (a b : T), f (algebraMap (𝓞 H) A (c.pi v)) = a → IsUnit a →
    (∃ k ∈ U, b = a * k) → (∃ k ∈ U, a = b * k) →
    ∀ z : K → ℕ → T, (∀ x n, b ^ qFactorialVal v.asIdeal.absNorm n * z x n = f (i x.val) ^ n) →
      ((∀ x, f x ∈ U) ↔ ∀ x n, 1 ≤ n → z x n ∈ U) := by
  intro K A i f hf U hU a b ha ha' hab hba z hz
  let I := Ideal.span {algebraMap S A PowerSeries.X}
  let q := Ideal.Quotient.mk I
  let g := Ideal.Quotient.lift I f (fun x hx ↦ by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, hf, zero_mul])
  have hg (x : A) : g (q x) = f x := rfl
  obtain ⟨w, h0, hs, hgen⟩ := (prime_towers M hR u hu v).2
  have he (x : K) := tower_image (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    g U (q (algebraMap (𝓞 H) A (c.pi v))) a b ha ha' hab hba (w x) (z x) (hs x)
    (fun n ↦ by rw [h0, hg, hz])
  constructor
  · intro h x
    apply (he x).mp
    intro n
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (w x n)
    rw [← hy]
    exact h y
  · intro h x
    have htop := hgen (U.comap g) hU (fun y ↦ (he y).mpr (h y))
    exact (show q x ∈ U.comap g from htop ▸ trivial)

private theorem global_image {ι T : Type} [CommRing T] (K : Ideal P[ι])
    (v : HeightOneSpectrum (𝓞 F)) (f : adamsEnvelope M K →+* T)
    (U : Subring T) (hU : ∀ p, f (algebraMap P[ι] _ p) ∈ U)
    (hw : ∀ w, w ≠ v → ∀ j : ℕ, ∃ k ∈ U,
      f (algebraMap P[ι] _ (MvPolynomial.C (M.divisionFactor w (j + 1)))) * k = 1)
    (hv : ∀ x, f (toGlobal M K v x) ∈ U) : ∀ x, f x ∈ U := by
  rintro ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨w, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    let y : primeEnvelope M w K := ⟨z, hz⟩
    by_cases he : w = v
    · subst w
      exact hv y
    let a := algebraMap P[ι] (adamsEnvelope M K)
    obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (primeDenoms M w ι) z
    have he' : toGlobal M K w y * a s.val = a p := by
      have H := congrArg (includePrimeLoc M w ι) hs
      rw [map_mul, AlgHom.commutes, AlgHom.commutes] at H
      exact Subtype.ext H
    have hinv : ∀ t ∈ primeDenoms M w ι, ∃ k ∈ U, f (a t) * k = 1 := by
      intro t ht
      induction ht using Submonoid.closure_induction with
      | mem t ht => obtain ⟨j, rfl⟩ := ht; exact hw _ he j
      | one => exact ⟨1, U.one_mem, by rw [map_one, map_one, one_mul]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨k, hk, hk'⟩ := hx
        obtain ⟨l, hl, hl'⟩ := hy
        exact ⟨_, U.mul_mem hk hl, by rw [map_mul, map_mul, mul_mul_mul_comm, hk', hl', one_mul]⟩
    obtain ⟨k, hk, hk'⟩ := hinv _ s.property
    have hh := U.mul_mem (hU p) hk
    change f (a p) * k ∈ U at hh
    rw [← he', map_mul, mul_assoc, hk', mul_one] at hh
    exact hh
  | algebraMap r => exact hU r
  | add x y hx hy ih jh =>
    exact (map_add f (⟨x, hx⟩ : adamsEnvelope M K) (⟨y, hy⟩ : adamsEnvelope M K)).symm ▸
      U.add_mem ih jh
  | mul x y hx hy ih jh => exact (map_mul f ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ U.mul_mem ih jh

private theorem fibre_C {ι : Type} (y : S) :
    toSpecialFibrePoly H ι (MvPolynomial.C y) =
      algebraMap (𝓞 H) (specialFibrePoly H ι) y.constantCoeff := by
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  change MvPolynomial.C PowerSeries.X ∣ MvPolynomial.C y -
    (MvPolynomial.C (PowerSeries.C y.constantCoeff) : P[ι])
  rw [← map_sub]
  exact map_dvd MvPolynomial.C (PowerSeries.X_dvd_iff.mpr (by
    rw [map_sub, PowerSeries.constantCoeff_C, sub_self]))

private theorem local_image_iff {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (v : HeightOneSpectrum (𝓞 F)) (ϖ : Localization.AtPrime v.asIdeal) (hϖ : Irreducible ϖ) :
    let K := RingHom.ker (presentationMap H u)
    let B := specialFibrePoly H ι
    let T := TensorProduct (𝓞 H) B H
    let i : B →ₐ[𝓞 H] T := Algebra.TensorProduct.includeLeft
    let j : H →ₐ[𝓞 H] T := Algebra.TensorProduct.includeRight
    let d := localRingToH (F := F) (H := H) v
    ∀ (U : Subring T), (∀ x, i x ∈ U) → (∀ x, j (d x) ∈ U) →
      ((∀ x, specialFibreToRat M K x ∈ U) ↔ ∀ y ∈ specialFibreIdeal K, ∀ n : ℕ, 1 ≤ n →
        ((y ^ n : B) ⊗ₜ[𝓞 H] ((d ϖ) ^ qFactorialVal v.asIdeal.absNorm n)⁻¹) ∈ U) := by
  intro K B T i j d U hi hj
  let ρ := toSpecialFibreEnvelope M K
  let f := (specialFibreToRat M K).comp ρ
  let l := j.toRingHom.comp d
  let a := algebraMap (𝓞 H) T
  let q := toSpecialFibrePoly H ι
  let p := algebraMap P[ι] (adamsEnvelope M K)
  have hf (x : P[ι]) : f (p x) = i (q x) :=
    RingHom.congr_fun (specialFibreToRat_comp M K) (q x)
  have hc (x : S) : f (p (MvPolynomial.C x)) = a x.constantCoeff := by
    rw [hf, fibre_C]
    exact i.commutes _
  have ha : a.comp (algebraMap (𝓞 F) (𝓞 H)) = l.comp (algebraMap (𝓞 F) _) := by
    ext x
    exact (j.commutes _).symm.trans (congrArg j
      ((IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 H) H x).symm.trans
        (localRingToH_algebraMap (H := H) v x).symm))
  obtain ⟨hab, hba, hw⟩ := local_scalars (c := c) v ϖ hϖ a l ha U
    (by rintro _ ⟨x, rfl⟩; exact (i.commutes x) ▸ hi _) (by rintro _ ⟨x, rfl⟩; exact hj x)
  have hunit : IsUnit (a (c.pi v)) := (j.commutes _).symm ▸
    ((isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
      (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr (prime_pi_ne v))).map j)
  have hne : d ϖ ≠ 0 := by
    apply (map_ne_zero_iff d _).mpr hϖ.ne_zero
    apply (IsLocalization.injective_iff_map_algebraMap_eq v.asIdeal.primeCompl d).mpr
    intro x y
    rw [localRingToH_algebraMap, localRingToH_algebraMap,
      (FaithfulSMul.algebraMap_injective (𝓞 F) H).eq_iff,
      (IsLocalization.injective (Localization.AtPrime v.asIdeal)
        v.asIdeal.primeCompl_le_nonZeroDivisors).eq_iff]
  let Fv := f.comp (toGlobal M K v).toRingHom
  have hF (x : P[ι]) : Fv (algebraMap P[ι] _ x) = f (p x) :=
    congrArg f ((toGlobal M K v).commutes x)
  have hFC (x : S) : Fv (algebraMap S _ x) = a x.constantCoeff :=
    (hF (MvPolynomial.C x)).trans (hc x)
  let z (x : K) (n : ℕ) : T :=
    (q x.val ^ n : B) ⊗ₜ[𝓞 H] (d ϖ ^ qFactorialVal v.asIdeal.absNorm n)⁻¹
  have hz (x : K) (n : ℕ) : l ϖ ^ qFactorialVal v.asIdeal.absNorm n * z x n =
      Fv (algebraMap P[ι] _ x.val) ^ n := by
    let m := qFactorialVal v.asIdeal.absNorm n
    rw [hF, hf, ← map_pow i, show l ϖ = j (d ϖ) from rfl, ← map_pow j]
    change ((1 : B) ⊗ₜ[𝓞 H] (d ϖ ^ m)) * ((q x.val ^ n : B) ⊗ₜ[𝓞 H] ((d ϖ ^ m)⁻¹)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ (pow_ne_zero m hne)]
    rfl
  have he := prime_image M hR u hu v Fv
    (by rw [hFC, PowerSeries.constantCoeff_X, map_zero]) U
    (fun x ↦ by rw [hF, hf]; exact hi _) _ _ ((hFC (PowerSeries.C (c.pi v))).trans
      (congrArg a (PowerSeries.constantCoeff_C _))) hunit hab hba z hz
  constructor
  · intro h y hy n hn
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hy
    exact he.mp (fun t ↦ h (ρ (toGlobal M K v t))) ⟨x, hx⟩ n hn
  · intro h y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective
      (I := Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) y
    refine global_image M K v f U (fun t ↦ by rw [hf]; exact hi _) ?_
      (he.mpr (fun y ↦ h _ (Ideal.mem_map_of_mem q y.property))) x
    intro w hwv m
    rw [hc]
    exact hw w hwv _ (divisionFactor_constantCoeff_span M w m)

end LocalGenerators

/-- Paper: Complete Lemma III.4.2.1.1 (local generators), (III.4.2.1.6), p. 310. Locally at `v`
with uniformizer `ϖ ∈ A_{(𝔭_v)}`, `E_0` is generated over `P_0` by `f^n / ϖ^{w_Q(n)}` (`f ∈ K_0`,
`n ≥ 1`). -/
theorem specialFibreEnvelope_local_generators {R ι : Type} [CommRing R] [Algebra (𝓞 H) R]
    [Finite ι] (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (presentationMap H u)) (v : HeightOneSpectrum (𝓞 F))
    (ϖ : Localization.AtPrime v.asIdeal) (hϖ : Irreducible ϖ) :
    let K := RingHom.ker (presentationMap H u)
    let K₀ := specialFibreIdeal K
    letI : Algebra (Localization.AtPrime v.asIdeal)
        (TensorProduct (𝓞 H) (specialFibrePoly H ι) H) :=
      (Algebra.TensorProduct.includeRight.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
    Algebra.adjoin (Localization.AtPrime v.asIdeal) (Set.range (specialFibreToRat M K)) =
      Algebra.adjoin (Localization.AtPrime v.asIdeal)
        (Set.range (Algebra.TensorProduct.includeLeft :
            specialFibrePoly H ι →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H) ∪
          {z | ∃ f ∈ K₀, ∃ n : ℕ, 1 ≤ n ∧
            z = (f ^ n : specialFibrePoly H ι) ⊗ₜ[𝓞 H]
              ((localRingToH (F := F) (H := H) v ϖ) ^ qFactorialVal v.asIdeal.absNorm n)⁻¹}) := by
  intro K K₀
  let A := Localization.AtPrime v.asIdeal
  let T := TensorProduct (𝓞 H) (specialFibrePoly H ι) H
  let : Algebra A T :=
    (Algebra.TensorProduct.includeRight.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
  let i : specialFibrePoly H ι →ₐ[𝓞 H] T := Algebra.TensorProduct.includeLeft
  let f := specialFibreToRat M K
  let z (x : specialFibrePoly H ι) (n : ℕ) : T :=
    (x ^ n : specialFibrePoly H ι) ⊗ₜ[𝓞 H]
      ((localRingToH (F := F) (H := H) v ϖ) ^ qFactorialVal v.asIdeal.absNorm n)⁻¹
  let U := Algebra.adjoin A (Set.range f)
  let V := Algebra.adjoin A (Set.range i ∪ {t | ∃ x ∈ K₀, ∃ n : ℕ, 1 ≤ n ∧ t = z x n})
  have hiU (x) : i x ∈ U := Algebra.subset_adjoin ⟨polyToSpecialFibreEnvelope M K x,
    RingHom.congr_fun (specialFibreToRat_comp M K) x⟩
  have hiV (x) : i x ∈ V := Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)
  have h := local_image_iff M hR u hu v ϖ hϖ
  change U = V
  apply le_antisymm
  · have hv := (h V.toSubring hiV (fun x ↦ V.algebraMap_mem x)).mpr
      (fun x hx n hn ↦ Algebra.subset_adjoin (Or.inr ⟨x, hx, n, hn, rfl⟩))
    apply Algebra.adjoin_le
    rintro _ ⟨x, rfl⟩
    exact hv x
  · have hu' := (h U.toSubring hiU (fun x ↦ U.algebraMap_mem x)).mp
      (fun x ↦ Algebra.subset_adjoin ⟨x, rfl⟩)
    apply Algebra.adjoin_le
    rintro _ (⟨x, rfl⟩ | ⟨x, hx, n, hn, rfl⟩)
    · exact hiU x
    · exact hu' x hx n hn

section FibreSubstitutionHelpers

local notation "Rat₀[" ι "]" => TensorProduct (𝓞 H) (specialFibrePoly H ι) H

private def fibreEmbedding {ι : Type} (K : Ideal P[ι]) :
    specialFibreEnvelope M K →ₐ[𝓞 H] Rat₀[ι] where
  __ := specialFibreToRat M K
  commutes' b := by
    let i : specialFibrePoly H ι →ₐ[𝓞 H] Rat₀[ι] := Algebra.TensorProduct.includeLeft
    exact (RingHom.congr_fun (specialFibreToRat_comp M K)
      (algebraMap (𝓞 H) (specialFibrePoly H ι) b)).trans (i.commutes b)

-- Test membership in the image over A by clearing a denominator at every maximal ideal.
private theorem fibre_mem_of_local {D T : Type} [CommRing D] [CommRing T]
    [Algebra (𝓞 H) D] [Algebra (𝓞 H) T] (f : D →ₐ[𝓞 H] T) (i : H →ₐ[𝓞 H] T)
    (x : T) (h : ∀ v : HeightOneSpectrum (𝓞 F),
      letI : Algebra (Localization.AtPrime v.asIdeal) T :=
        (i.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
      x ∈ Algebra.adjoin (Localization.AtPrime v.asIdeal) (Set.range f)) :
    x ∈ f.range := by
  let : Algebra (𝓞 F) T := (i.toRingHom.comp (algebraMap (𝓞 F) H)).toAlgebra
  let B : Subalgebra (𝓞 F) T :=
    { f.range.toSubsemiring with
      algebraMap_mem' := fun a ↦ by
        have he : algebraMap (𝓞 F) T a = algebraMap (𝓞 H) T (algebraMap (𝓞 F) (𝓞 H) a) :=
          (congrArg i (IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 H) H a)).trans (i.commutes _)
        rw [he]
        exact f.range.algebraMap_mem _ }
  have hle : Algebra.adjoin (𝓞 F) (Set.range f) ≤ B := Algebra.adjoin_le fun _ hx ↦ hx
  suffices x ∈ B from this
  by_contra hx
  have hne : B.toSubmodule.colon {x} ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    exact hx
  obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal _ hne
  let v : HeightOneSpectrum (𝓞 F) := ⟨m, hm.isPrime, NeZero.ne m⟩
  let L := Localization.AtPrime m
  let : Algebra L T := (i.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
  have : IsScalarTower (𝓞 F) L T := IsScalarTower.of_algebraMap_eq fun a ↦
    congrArg i (localRingToH_algebraMap (H := H) v a).symm
  obtain ⟨s, hs⟩ := multiple_mem_adjoin_of_mem_localization_adjoin m.primeCompl L
    (Set.range f) x (h v)
  exact Ideal.mem_primeCompl_iff.mp s.property (hm' (Submodule.mem_colon_singleton.mpr (hle hs)))

private theorem fibre_map_local {R R' ι κ : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] [Finite ι] [Finite κ]
    (hR : Algebra.Smooth (𝓞 H) R) (hR' : Algebra.Smooth (𝓞 H) R')
    (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (u' : κ → R') (hu' : Function.Surjective (presentationMap H u'))
    (φ : specialFibrePoly H ι →ₐ[𝓞 H] specialFibrePoly H κ)
    (hφ : (specialFibreIdeal (RingHom.ker (presentationMap H u))).map φ.toRingHom ≤
      specialFibreIdeal (RingHom.ker (presentationMap H u')))
    (v : HeightOneSpectrum (𝓞 F)) :
    let K := RingHom.ker (presentationMap H u)
    let L := RingHom.ker (presentationMap H u')
    let A := Localization.AtPrime v.asIdeal
    letI : Algebra A Rat₀[κ] :=
      (Algebra.TensorProduct.includeRight.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
    ∀ x : specialFibreEnvelope M K,
      Algebra.TensorProduct.map φ (AlgHom.id (𝓞 H) H) (specialFibreToRat M K x) ∈
        Algebra.adjoin A (Set.range (specialFibreToRat M L)) := by
  intro K L A x
  let : Algebra A Rat₀[κ] :=
    (Algebra.TensorProduct.includeRight.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
  let : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F) v.ne_bot _
  let : Algebra A Rat₀[ι] :=
    (Algebra.TensorProduct.includeRight.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
  let t : Rat₀[ι] →ₐ[A] Rat₀[κ] :=
    { __ := (Algebra.TensorProduct.map φ (AlgHom.id (𝓞 H) H)).toRingHom
      commutes' a := DFunLike.congr_fun
        (Algebra.TensorProduct.map_comp_includeRight φ (AlgHom.id (𝓞 H) H))
        (localRingToH (F := F) (H := H) v a) }
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  suffices Algebra.adjoin A (Set.range (specialFibreToRat M K)) ≤
      (Algebra.adjoin A (Set.range (specialFibreToRat M L))).comap t from
    this (Algebra.subset_adjoin ⟨x, rfl⟩)
  dsimp only [K, L, A]
  rw [specialFibreEnvelope_local_generators M hR u hu v π hπ,
    specialFibreEnvelope_local_generators M hR' u' hu' v π hπ]
  apply Algebra.adjoin_le
  rintro _ (⟨p, rfl⟩ | ⟨p, hp, n, hn, rfl⟩)
  · apply (Subalgebra.mem_comap _ _ _).mpr
    apply Algebra.subset_adjoin
    exact Or.inl ⟨φ p, (DFunLike.congr_fun
      (Algebra.TensorProduct.map_comp_includeLeft φ (AlgHom.id (𝓞 H) H)) p).symm⟩
  · apply (Subalgebra.mem_comap _ _ _).mpr
    apply Algebra.subset_adjoin
    refine Or.inr ⟨φ p, Ideal.map_le_iff_le_comap.mp hφ hp, n, hn, ?_⟩
    let b := (localRingToH (F := F) (H := H) v π ^ qFactorialVal v.asIdeal.absNorm n)⁻¹
    exact (Algebra.TensorProduct.map_tmul φ (AlgHom.id (𝓞 H) H) (p ^ n) b).trans
      (congrArg (fun z : specialFibrePoly H κ ↦ z ⊗ₜ[𝓞 H] b) (map_pow φ p n))

private theorem fibre_substitution_range {R R' ι κ : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] [Finite ι] [Finite κ]
    (hR : Algebra.Smooth (𝓞 H) R) (hR' : Algebra.Smooth (𝓞 H) R')
    (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (u' : κ → R') (hu' : Function.Surjective (presentationMap H u'))
    (φ : specialFibrePoly H ι →ₐ[𝓞 H] specialFibrePoly H κ)
    (hφ : (specialFibreIdeal (RingHom.ker (presentationMap H u))).map φ.toRingHom ≤
      specialFibreIdeal (RingHom.ker (presentationMap H u'))) :
    let K := RingHom.ker (presentationMap H u)
    let L := RingHom.ker (presentationMap H u')
    ∀ x : specialFibreEnvelope M K,
      Algebra.TensorProduct.map φ (AlgHom.id (𝓞 H) H) (fibreEmbedding M K x) ∈
        (fibreEmbedding M L).range := by
  intro K L x
  exact fibre_mem_of_local (F := F) (H := H) (fibreEmbedding M L)
    Algebra.TensorProduct.includeRight _
    (fun v ↦ fibre_map_local M hR hR' u hu u' hu' φ hφ v x)

-- In the rational target all Adams denominators are units, so a substitution is forced.
private theorem fibre_substitution_ext {ι κ : Type} (K : Ideal P[ι]) (L : Ideal P[κ])
    (φ : specialFibrePoly H ι →ₐ[𝓞 H] specialFibrePoly H κ)
    (ψ : specialFibreEnvelope M K →ₐ[𝓞 H] specialFibreEnvelope M L)
    (he : ψ.toRingHom.comp (polyToSpecialFibreEnvelope M K) =
      (polyToSpecialFibreEnvelope M L).comp φ.toRingHom)
    (x : specialFibreEnvelope M K) :
    fibreEmbedding M L (ψ x) =
      Algebra.TensorProduct.map φ (AlgHom.id (𝓞 H) H) (fibreEmbedding M K x) := by
  let t := Algebra.TensorProduct.map φ (AlgHom.id (𝓞 H) H)
  let ρ := toSpecialFibreEnvelope M K
  let f := t.toRingHom.comp ((specialFibreToRat M K).comp ρ)
  let g := (specialFibreToRat M L).comp (ψ.toRingHom.comp ρ)
  have hf (p : P[ι]) : f (algebraMap P[ι] (adamsEnvelope M K) p) =
      t (Algebra.TensorProduct.includeLeft (toSpecialFibrePoly H ι p)) :=
    congrArg t (RingHom.congr_fun (specialFibreToRat_comp M K) (toSpecialFibrePoly H ι p))
  have hfg : f = g := by
    apply rel343_00_ext M K
    · intro p
      rw [hf]
      let y := toSpecialFibrePoly H ι p
      exact (DFunLike.congr_fun
        (Algebra.TensorProduct.map_comp_includeLeft φ (AlgHom.id (𝓞 H) H)) y).trans
        (((congrArg (specialFibreToRat M L) (RingHom.congr_fun he y)).trans
          (RingHom.congr_fun (specialFibreToRat_comp M L) (φ y))).symm)
    · intro s
      rw [hf]
      exact (allDenoms_units_specialRat M ι s).map t
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) x
  exact (RingHom.congr_fun hfg y).symm

end FibreSubstitutionHelpers

/-- Paper: Complete Lemma III.4.2.1.1 (functoriality), p. 310. Every ordinary `B`-algebra
substitution `φ_0 : P_0 → P'_0` sending `K_0` into `K'_0` induces a unique map `E_0 → E'_0`. -/
theorem specialFibreEnvelope_functorial {R R' ι κ : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] [Finite ι] [Finite κ]
    (hR : Algebra.Smooth (𝓞 H) R) (hR' : Algebra.Smooth (𝓞 H) R')
    (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (u' : κ → R') (hu' : Function.Surjective (presentationMap H u'))
    (φ₀ : specialFibrePoly H ι →ₐ[𝓞 H] specialFibrePoly H κ)
    (hφ : (specialFibreIdeal (RingHom.ker (presentationMap H u))).map φ₀.toRingHom ≤
      specialFibreIdeal (RingHom.ker (presentationMap H u'))) :
    ∃! ψ : specialFibreEnvelope M (RingHom.ker (presentationMap H u)) →ₐ[𝓞 H]
        specialFibreEnvelope M (RingHom.ker (presentationMap H u')),
      ψ.toRingHom.comp (polyToSpecialFibreEnvelope M _) =
        (polyToSpecialFibreEnvelope M _).comp φ₀.toRingHom := by
  let K := RingHom.ker (presentationMap H u)
  let L := RingHom.ker (presentationMap H u')
  let t := Algebra.TensorProduct.map φ₀ (AlgHom.id (𝓞 H) H)
  let f := fibreEmbedding M L
  have hi : Function.Injective f := specialFibreToRat_injective M hR' u' hu'
  let e := AlgEquiv.ofInjective f hi
  let a := (t.comp (fibreEmbedding M K)).codRestrict f.range
    (fibre_substitution_range M hR hR' u hu u' hu' φ₀ hφ)
  let ψ := e.symm.toAlgHom.comp a
  have hψ (x : specialFibreEnvelope M K) : f (ψ x) = t (fibreEmbedding M K x) :=
    congrArg Subtype.val (e.apply_symm_apply (a x))
  refine ⟨ψ, ?_, fun ψ' he ↦ ?_⟩
  · apply RingHom.ext
    intro p
    apply hi
    refine (hψ (polyToSpecialFibreEnvelope M K p)).trans ?_
    exact (congrArg t (RingHom.congr_fun (specialFibreToRat_comp M K) p)).trans
      ((DFunLike.congr_fun (Algebra.TensorProduct.map_comp_includeLeft φ₀ (AlgHom.id (𝓞 H) H)) p).trans
        (RingHom.congr_fun (specialFibreToRat_comp M L) (φ₀ p)).symm)
  · apply AlgHom.ext
    intro x
    exact hi ((fibre_substitution_ext M K L φ₀ ψ' he x).trans (hψ x).symm)

/-! #### Lemma III.4.2.1.2: Reduction of the factorial completion -/

/-- Paper: Complete (III.4.2.1.8), p. 311. Special-fibre order ideal `N_r = E_0 ∩ K_0^r (P_0 ⊗_B H)`. -/
@[expose] def specialOrderIdeal {ι : Type} (K : Ideal P[ι]) (r : ℕ) :
    Ideal (specialFibreEnvelope M K) :=
  ((specialFibreIdeal K ^ r).map
    (Algebra.TensorProduct.includeLeft :
      specialFibrePoly H ι →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H).toRingHom).comap
    (specialFibreToRat M K)

private theorem specialFactorialSystem_anti {ι : Type} (K : Ideal P[ι]) :
    Antitone (fun r : ℕ ↦
      Ideal.span {algebraMap (𝓞 H) (specialFibreEnvelope M K) (scalarFactorial M r)} *
        specialOrderIdeal M K r) := by
  intro i j hij
  apply Ideal.mul_mono
  · rw [Ideal.span_singleton_le_span_singleton]
    exact map_dvd (algebraMap (𝓞 H) (specialFibreEnvelope M K))
      (map_dvd PowerSeries.constantCoeff (factorialSeries_dvd M hij))
  · exact Ideal.comap_mono (Ideal.map_mono (Ideal.pow_le_pow_right hij))

/-- Paper: Complete (III.4.2.1.8)–(III.4.2.1.9), p. 311. System `(c_r N_r)` on `E_0`. -/
def specialFactorialSystem {ι : Type} (K : Ideal P[ι]) :
    Masullo.System (specialFibreEnvelope M K) where
  level r := Ideal.span {algebraMap (𝓞 H) (specialFibreEnvelope M K) (scalarFactorial M r)} *
    specialOrderIdeal M K r
  anti := specialFactorialSystem_anti M K

/-- Paper: Complete (III.4.2.1.8)–(III.4.2.1.9), p. 311. Level `r` of `specialFactorialSystem`
is `c_r N_r`. -/
theorem specialFactorialSystem_level {ι : Type} (K : Ideal P[ι]) (r : ℕ) :
    (specialFactorialSystem M K).level r =
      Ideal.span {algebraMap (𝓞 H) (specialFibreEnvelope M K) (scalarFactorial M r)} *
        specialOrderIdeal M K r := by rfl

/-- Paper: Complete (III.4.2.1.9), p. 311. Special-fibre completion `lim_r E_0 / (c_r N_r)`. -/
@[expose] def specialFactorialCompletion {ι : Type} (K : Ideal P[ι]) : Type :=
  (specialFactorialSystem M K).limit
instance instCommRingSpecialFactorialCompletionLubinTate {ι : Type} (K : Ideal P[ι]) :
    CommRing (specialFactorialCompletion M K) :=
  inferInstanceAs (CommRing (specialFactorialSystem M K).limit)
instance instAlgebraBSpecialFactorialCompletionLubinTate {ι : Type} (K : Ideal P[ι]) :
    Algebra (𝓞 H) (specialFactorialCompletion M K) :=
  ((specialFactorialSystem M K).of.comp (algebraMap (𝓞 H) (specialFibreEnvelope M K))).toAlgebra

/-- Paper: Complete (III.4.2.1.9), p. 311. Canonical `B`-algebra map `E_0 → lim_r E_0 / (c_r N_r)`. -/
def toSpecialFactorialCompletion {ι : Type} (K : Ideal P[ι]) :
    specialFibreEnvelope M K →ₐ[𝓞 H] specialFactorialCompletion M K where
  __ := (specialFactorialSystem M K).of
  commutes' _ := rfl

/-- Paper: Complete (III.4.2.1.9), p. 311. Underlying map of `toSpecialFactorialCompletion` is
`(specialFactorialSystem M K).of`. -/
theorem toSpecialFactorialCompletion_apply {ι : Type} (K : Ideal P[ι])
    (x : specialFibreEnvelope M K) :
    toSpecialFactorialCompletion M K x = (specialFactorialSystem M K).of x := by rfl

/-- Paper: Complete (III.4.2.1.9), p. 311. The `B`-algebra map on `specialFactorialCompletion`
factors through `E_0 → lim_r E_0 / (c_r N_r)`. -/
theorem specialFactorialCompletion_algebraMap {ι : Type} (K : Ideal P[ι]) (b : 𝓞 H) :
    algebraMap (𝓞 H) (specialFactorialCompletion M K) b =
      (specialFactorialSystem M K).of (algebraMap (𝓞 H) (specialFibreEnvelope M K) b) := rfl

/-- Paper: Complete Lemma III.4.2.1.2, p. 311. The ideal `(w, h)` of `S = B⟦h⟧`. -/
@[expose] def idealWH (w : HeightOneSpectrum (𝓞 H)) : Ideal S :=
  w.asIdeal.map PowerSeries.C ⊔ Ideal.span {PowerSeries.X}

section Truncation

open Crystalline

private theorem truncation_flat_aux {A : Type} [CommRing A] [Algebra (𝓞 H) A]
    [IsAddTorsionFree A] : Module.Flat (𝓞 H) A := by
  have : Module.IsTorsionFree (𝓞 H) A := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro b x hx
    refine or_iff_not_imp_left.mpr fun hb ↦ ?_
    let I := Ideal.span {b}
    have hn : I.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors
      ⟨I, mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mp hb)⟩
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp I.absNorm_mem
    apply (nsmul_eq_zero_iff_right hn).mp
    rw [← Nat.cast_smul_eq_nsmul (R := 𝓞 H), hy, mul_comm, mul_smul, hx, smul_zero]
  infer_instance

-- Apply the ordinary polynomial case of the Part II flat-coordinate argument
-- by equipping the base ring with the zero divided power ideal.
private theorem polynomial_truncation {D : DividedPowerRing.{0}} [IsAddTorsionFree D]
    (hD : D.ideal = ⊥) {ι R : Type} [Finite ι] [CommRing R] (k : D →+* R) (hk : k.Smooth)
    (u : ι → R) (hsur : Function.Surjective (MvPolynomial.eval₂Hom k u)) (r : ℕ) :
    IsAddTorsionFree (MvPolynomial ι D ⧸ RingHom.ker (MvPolynomial.eval₂Hom k u) ^ r) := by
  let := k.toAlgebra
  let e := (Ideal.quotEquivOfEq hD).trans (RingEquiv.quotientBot D)
  let := (k.comp e.toRingHom).toAlgebra
  let : IsScalarTower D (D ⧸ D.ideal) R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.Smooth (D ⧸ D.ideal) R := (RingHom.Smooth.of_bijective e.bijective).comp hk
  let ev : MvPolynomial ι D →ₐ[D] R := MvPolynomial.aeval u
  exact Masullo.ADIV.AllOrders.quotient_pow_isAddTorsionFree hD _
    (hasLocalFlatCoordinates_ker_of_smooth (A := D) ev hsur) r

private theorem truncation_flat {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (r : ℕ) :
    let K := RingHom.ker (presentationMap H u)
    Module.Flat (𝓞 H) (specialFibrePoly H ι ⧸ specialFibreIdeal K ^ r) := by
  intro K
  let B := MvPolynomial ι (𝓞 H)
  let e := MvPolynomial.map (σ := ι) (PowerSeries.constantCoeff (R := 𝓞 H))
  let q := toSpecialFibrePoly H ι
  let J := specialFibreIdeal K ^ r
  let f : B →ₐ[𝓞 H] R := MvPolynomial.aeval u
  have he (x : P[ι]) : f (e x) = presentationMap H u x :=
    MvPolynomial.eval₂Hom_map_hom _ _ _ _
  have hf : Function.Surjective f := fun x ↦ by
    obtain ⟨y, hy⟩ := hu x
    exact ⟨e y, (he y).trans hy⟩
  let L := botDPRing (𝓞 H)
  let : IsAddTorsionFree L := inferInstanceAs (IsAddTorsionFree (𝓞 H))
  let I := RingHom.ker f.toRingHom ^ r
  have ht : IsAddTorsionFree (B ⧸ I) := polynomial_truncation (D := L) rfl
    (algebraMap (𝓞 H) R) (show (algebraMap (𝓞 H) R).Smooth from RingHom.smooth_algebraMap.mpr hR) u hf r
  have hK : K.map e = RingHom.ker f.toRingHom := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective e
      (MvPolynomial.map_surjective _ PowerSeries.constantCoeff_surj)]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (he y).trans (RingHom.mem_ker.mp hy)
    · intro hx
      obtain ⟨y, rfl⟩ := (MvPolynomial.map_surjective (σ := ι) _ PowerSeries.constantCoeff_surj) x
      exact ⟨y, (he y).symm.trans hx, rfl⟩
  have hi : (K ^ r).map e = I := by rw [Ideal.map_pow, hK]
  have hj : (K ^ r).map q = J := Ideal.map_pow _ _ _
  have heq (x y : P[ι]) : e x = e y ↔ q x = q y := by
    have hq : q x = q y ↔ x - y ∈ Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])} :=
      Ideal.Quotient.eq
    dsimp only [e]
    rw [← sub_eq_zero, ← map_sub, hq, Ideal.mem_span_singleton,
      MvPolynomial.C_dvd_iff_map_hom_eq_zero PowerSeries.constantCoeff PowerSeries.X
        (fun _ ↦ PowerSeries.X_dvd_iff.symm)]
  have hmem (x : P[ι]) : e x ∈ I ↔ q x ∈ J := by
    have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
    rw [← hi, ← hj, Ideal.mem_map_iff_of_surjective e
      (MvPolynomial.map_surjective _ PowerSeries.constantCoeff_surj),
      Ideal.mem_map_iff_of_surjective q hq]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ heq y x
  have : HasUniqueDiv (specialFibrePoly H ι ⧸ J) := hasUniqueDiv_iff_isSMulRegular.mpr fun n hn ↦ by
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro z hz
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective
      (I := Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])}) y
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (hmem x).mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (nsmul_eq_zero_iff_right hn).mp
    rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, ← map_nsmul, hmem, map_nsmul]
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_nsmul (Ideal.Quotient.mk J) n (q x)).trans hz)
  let : IsAddTorsionFree (specialFibrePoly H ι ⧸ J) := inferInstance
  exact truncation_flat_aux

end Truncation

section TruncatedBound

private theorem weight_super {Q : ℕ} (hQ : 1 < Q) (n m : ℕ) :
    qFactorialVal Q n + qFactorialVal Q m ≤ qFactorialVal Q (n + m) := by
  rw [weight_extend hQ (Nat.le_add_right n m), weight_extend hQ (Nat.le_add_left m n),
    qFactorialVal, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ Nat.div_add_div_le_add_div

private theorem weight_mono {Q : ℕ} (hQ : 1 < Q) : Monotone (qFactorialVal Q) := by
  intro n m h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (Nat.le_add_right _ _).trans (weight_super hQ n k)

private theorem weight_growth {Q : ℕ} (hQ : 1 < Q) (n : ℕ) (hn : 0 < n) :
    qFactorialVal Q n * Q + 1 ≤ qFactorialVal Q (n * Q) := by
  rw [weight_step hQ (n * Q), Nat.mul_div_cancel _ (by omega : 0 < Q)]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [weight_step hQ n, Nat.add_mul]
    have h := Nat.div_mul_le_self n Q
    by_cases hd : n / Q = 0
    · rw [hd, show qFactorialVal Q 0 = 0 by simp [qFactorialVal]]
      omega
    have h' := ih (n / Q) (Nat.div_lt_self hn hQ) (Nat.pos_of_ne_zero hd)
    omega

private theorem weight_first {Q : ℕ} (hQ : 1 < Q) : 1 ≤ qFactorialVal Q (2 * (Q - 1)) := by
  refine le_trans ?_ (weight_mono hQ (show Q ≤ 2 * (Q - 1) by omega))
  rw [weight_step hQ, Nat.div_self (by omega : 0 < Q)]
  exact Nat.le_add_right _ _

private theorem first_division_congr (v : HeightOneSpectrum (𝓞 F)) :
    PowerSeries.C (c.pi v) ∣ M.divisionFactor v 1 - PowerSeries.X ^ (v.asIdeal.absNorm - 1) := by
  have hQ := NumberField.HeightOneSpectrum.one_lt_absNorm v
  obtain ⟨y, hy⟩ := prime_series_div M v PowerSeries.X
  rw [M.globalFrobenius_X, ← M.X_mul_firstDivisionFactor,
    show PowerSeries.X ^ v.asIdeal.absNorm = (PowerSeries.X : S) *
        PowerSeries.X ^ (v.asIdeal.absNorm - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
    ← mul_sub] at hy
  have he := congrArg PowerSeries.constantCoeff hy
  rw [map_mul, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, zero_mul] at he
  obtain ⟨z, hz⟩ := PowerSeries.X_dvd_iff.mpr
    ((mul_eq_zero.mp he.symm).resolve_left (prime_pi_ne v))
  rw [hz, mul_left_comm (PowerSeries.C _)] at hy
  exact ⟨z, mul_left_cancel₀ PowerSeries.X_ne_zero hy⟩

private theorem pi_pow_dvd_scalar (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    c.pi v ^ qFactorialVal v.asIdeal.absNorm n ∣ scalarFactorial M n := by
  obtain ⟨t, ht, _⟩ := primeFactorialSeries_split M n v
  rw [scalarFactorial, ht, map_mul]
  apply dvd_mul_of_dvd_left
  rw [primeFactorialSeries, map_prod, qFactorialVal, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  rw [map_pow]
  apply pow_dvd_pow_of_dvd
  rw [← Ideal.mem_span_singleton, c.generates, ← divisionFactor_constantCoeff_span M v k]
  exact Ideal.mem_span_singleton_self _

private theorem prime_bound {ι R : Type} [CommRing R] (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (f : Localization (primeDenoms M v ι) →+* R) :
    let i := algebraMap P[ι] (Localization (primeDenoms M v ι))
    let a := algebraMap (𝓞 H) P[ι]
    (∀ x ∈ K ^ r, f (i x) = 0) → IsUnit (f (i (a (c.pi v)))) →
    ∀ x : primeEnvelope M v K, ∃ y, f (i (a (scalarFactorial M (2 * r - 2)))) * f x.val = f (i y) := by
  intro i a hf hπ x
  let h : P[ι] := MvPolynomial.C PowerSeries.X
  let d : P[ι] := MvPolynomial.C (M.divisionFactor v 1)
  have hp : a (c.pi v) ∣ (residueChar v : P[ι]) := by
    simpa only [map_natCast] using map_dvd a (prime_residue_dvd (c := c) v)
  have hd : a (c.pi v) ∣ d - h ^ (v.asIdeal.absNorm - 1) := by
    have h := map_dvd (MvPolynomial.C (σ := ι)) (first_division_congr M v)
    rw [map_sub, map_pow] at h
    exact h
  have hd' : h ∣ d - a (c.pi v) := by
    have hd : PowerSeries.X ∣ M.divisionFactor v 1 - PowerSeries.C (c.pi v) := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
        show M.divisionFactor v 1 = M.firstDivisionFactor v from rfl,
        M.firstDivisionFactor_constantCoeff, sub_self]
    have he := map_dvd (MvPolynomial.C (σ := ι)) hd
    rw [map_sub] at he
    exact he
  obtain ⟨u, hu⟩ := prime_psi_pi M v
  have hψ : polyFrobenius M v ι h = h * d := by
    rw [polyFrobenius_C, M.globalFrobenius_X, ← M.X_mul_firstDivisionFactor, map_mul]
    rfl
  have hu' : polyFrobenius M v ι (a (c.pi v)) = a (c.pi v) * a u.val := by
    change polyFrobenius M v ι (MvPolynomial.C (PowerSeries.C (c.pi v))) = _
    rw [polyFrobenius_C, M.globalFrobenius_C, hu, map_mul, map_mul]
    rfl
  have hQ := NumberField.HeightOneSpectrum.one_lt_absNorm v
  obtain ⟨y, hy⟩ := AdamsEstimate.bound (residueChar_prime v)
    (absNorm_eq_residueChar_pow_inertiaDeg v) hQ K h d (a (c.pi v)) hh hp hd hd'
    (Units.map a.toMonoidHom u) (polyFrobenius M v ι) hψ hu' (locFrobenius M v ι)
    (fun _ ↦ by rw [locFrobenius, IsLocalization.map_eq]) (dividedFrobenius M v ι)
    (fun x ↦ (existsUnique_dividedFrobenius M v ι x).exists.choose_spec) (prime_delta_base M v)
    (primeFraction M v) (prime_fraction_eq M v) (primeEnvelope M v K) rfl
    (qFactorialVal v.asIdeal.absNorm) (weight_mono hQ) (weight_super hQ)
    (weight_first hQ) (weight_growth hQ) f r hf hπ x.val x.property
  obtain ⟨t, ht⟩ := pi_pow_dvd_scalar M v (2 * r - 2)
  refine ⟨a t * y, ?_⟩
  rw [ht, mul_comm _ t, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, mul_assoc, hy,
    map_mul, map_mul]

-- Multipliers clearing the value of x form an ideal. If it lay in a maximal
-- ideal, the one-place bound there would supply a multiplier outside it.
private theorem global_bound {ι R : Type} [CommRing R] (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ)
    (f : Localization (allDenoms M ι) →+* R) :
    let i := algebraMap P[ι] (Localization (allDenoms M ι))
    let a := algebraMap (𝓞 H) P[ι]
    (∀ x ∈ K ^ r, f (i x) = 0) → (∀ v, IsUnit (f (i (a (c.pi v))))) →
    ∀ x : adamsEnvelope M K, ∃ y, f (i (a (scalarFactorial M (2 * r - 2)))) * f x.val = f (i y) := by
  intro i a hf hπ x
  let b := a (scalarFactorial M (2 * r - 2))
  let z := f (i b) * f x.val
  let I : Ideal P[ι] :=
    { carrier := {t | ∃ y, f (i t) * z = f (i y)}
      zero_mem' := ⟨0, by rw [map_zero, map_zero, zero_mul]⟩
      add_mem' := by
        rintro s t ⟨y, hy⟩ ⟨w, hw⟩
        exact ⟨y + w, by rw [map_add, map_add, add_mul, hy, hw, map_add, map_add]⟩
      smul_mem' := by
        rintro s t ⟨y, hy⟩
        exact ⟨s * y, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, hy, map_mul, map_mul]⟩ }
  have htop : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨v, hv⟩ := clearToPrime M K m hm
    obtain ⟨s, y, hy⟩ := hv x
    let j := algebraMap P[ι] (Localization (primeDenoms M v ι))
    let g := f.comp (includePrimeLoc M v ι).toRingHom
    have he (t : P[ι]) : g (j t) = f (i t) := congrArg f ((includePrimeLoc M v ι).commutes t)
    obtain ⟨t, ht⟩ := prime_bound M K hh r v g (fun t ht ↦ (he t).trans (hf _ ht))
      (by rw [he]; exact hπ v) y
    have hy' : g y.val = f (i s.val) * f x.val := by
      rw [← map_mul]
      exact congrArg f (congrArg Subtype.val hy)
    rw [he, he, hy', mul_left_comm] at ht
    exact Ideal.mem_primeCompl_iff.mp s.property (hle (show s.val ∈ I from ⟨t, ht⟩))
  obtain ⟨y, hy⟩ := (Ideal.eq_top_iff_one I).mp htop
  rw [map_one, map_one, one_mul] at hy
  exact ⟨y, hy⟩

private theorem truncated_bound {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (x : adamsEnvelope M K) :
    ∃ p : P[ι],
      algebraMap (𝓞 H) (adamsEnvelope M K) (scalarFactorial M (2 * r - 2)) * x -
        algebraMap P[ι] (adamsEnvelope M K) p ∈ orderIdeal M K hh r := by
  let A := TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H
  let l : (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] A := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  let f : Localization (allDenoms M ι) →+* A := IsLocalization.lift (allDenoms_units_mod_pow M K hh r)
  let i := algebraMap P[ι] (Localization (allDenoms M ι))
  have he (p : P[ι]) : f (i p) = l (Ideal.Quotient.mk (K ^ r) p) :=
    IsLocalization.lift_eq (allDenoms_units_mod_pow M K hh r) p
  have hf (p : P[ι]) (hp : p ∈ K ^ r) : f (i p) = 0 := by
    rw [he, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  have hπ (v) : IsUnit (f (i (algebraMap (𝓞 H) P[ι] (c.pi v)))) := by
    have ha : f (i (algebraMap (𝓞 H) P[ι] (c.pi v))) = t (algebraMap (𝓞 H) H (c.pi v)) :=
      (he _).trans ((l.commutes _).trans (t.commutes _).symm)
    rw [ha]
    exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
      (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr (prime_pi_ne v))).map t
  obtain ⟨p, hp⟩ := global_bound M K hh r f hf hπ x
  refine ⟨p, RingHom.mem_ker.mpr ?_⟩
  change f (i (algebraMap (𝓞 H) P[ι] (scalarFactorial M (2 * r - 2))) * x.val - i p) = 0
  rw [map_sub, map_mul, sub_eq_zero]
  exact hp

end TruncatedBound

section CofinalReduction

-- Rational vanishing amounts to clearing a single scalar denominator.
private theorem fibre_rational_zero {A : Type} [CommRing A] [Algebra (𝓞 H) A] (I : Ideal A)
    (a : A) :
    (Ideal.Quotient.mk I a) ⊗ₜ[𝓞 H] (1 : H) = 0 ↔
      ∃ s : nonZeroDivisors (𝓞 H), s.val • a ∈ I := by
  have h := IsLocalizedModule.eq_zero_iff (nonZeroDivisors (𝓞 H))
    (TensorProduct.mk (𝓞 H) H (A ⧸ I) 1) (m := Ideal.Quotient.mk I a)
  rw [← (TensorProduct.comm (𝓞 H) (A ⧸ I) H).injective.eq_iff, map_zero,
    TensorProduct.comm_tmul]
  refine h.trans (exists_congr fun s ↦ ?_)
  exact Ideal.Quotient.eq_zero_iff_mem


private theorem special_order_upper {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) :
    (orderIdeal M K hh r).map (toSpecialFibreEnvelope M K) ≤ specialOrderIdeal M K r := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  let ρ := toSpecialFibreEnvelope M K
  let a := algebraMap P[ι] (adamsEnvelope M K)
  let q := toSpecialFibrePoly H ι
  let l : specialFibrePoly H ι →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H :=
    Algebra.TensorProduct.includeLeft
  let f := (specialFibreToRat M K).comp ρ
  have h (p : P[ι]) : f (a p) = l (q p) :=
    RingHom.congr_fun (specialFibreToRat_comp M K) (q p)
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (allDenoms M ι) x.val
  have he : x * a s.val = a p := Subtype.ext hs
  have hz : evalOrderMap M K hh r (a p) = 0 := by
    rw [← he, map_mul, RingHom.mem_ker.mp hx, zero_mul]
  rw [evalOrderMap_algebraMap] at hz
  obtain ⟨b, hb⟩ := (fibre_rational_zero (K ^ r) p).mp hz
  let u := algebraMap (𝓞 H) P[ι] b.val
  have hu : IsUnit (f (a u)) := by
    rw [h]
    let t : H →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H := Algebra.TensorProduct.includeRight
    have hq : l (q u) = t (algebraMap (𝓞 H) H b.val) :=
      (l.commutes b.val).trans (t.commutes b.val).symm
    rw [hq]
    exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property))).map t
  have hs' : IsUnit (f (a s.val)) := by
    rw [h]
    exact allDenoms_units_specialRat M ι s
  let I := (specialFibreIdeal K ^ r).map l.toRingHom
  suffices f x * (f (a s.val) * f (a u)) ∈ I by
    obtain ⟨w, hw⟩ := (hs'.mul hu).exists_right_inv
    have hw' := I.mul_mem_right w this
    rw [mul_assoc, hw, mul_one] at hw'
    exact hw'
  rw [← mul_assoc, ← map_mul, he, ← map_mul, ← map_mul, h, mul_comm p u]
  apply Ideal.mem_map_of_mem l.toRingHom
  rw [specialFibreIdeal, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ ((Algebra.smul_def b.val p) ▸ hb : u * p ∈ K ^ r)

-- Flatness of the truncated special fibre lets us contract the rational
-- order condition on polynomials to K₀^r before lifting to K^r.
private theorem special_order_contract {ι : Type} (K : Ideal P[ι]) (r : ℕ)
    [Module.Flat (𝓞 H) (specialFibrePoly H ι ⧸ specialFibreIdeal K ^ r)]
    (p : P[ι]) (hp : toSpecialFibreEnvelope M K (algebraMap P[ι] (adamsEnvelope M K) p) ∈
      specialOrderIdeal M K r) :
    ∃ k ∈ K ^ r, toSpecialFibrePoly H ι k = toSpecialFibrePoly H ι p := by
  let I := specialFibreIdeal K ^ r
  let q := toSpecialFibrePoly H ι
  let l : specialFibrePoly H ι →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H :=
    Algebra.TensorProduct.includeLeft
  let a := Ideal.Quotient.mkₐ (𝓞 H) I
  let t := Algebra.TensorProduct.map a (AlgHom.id (𝓞 H) H)
  let i : (specialFibrePoly H ι ⧸ I) →ₐ[𝓞 H]
      TensorProduct (𝓞 H) (specialFibrePoly H ι ⧸ I) H := Algebra.TensorProduct.includeLeft
  have he (x : specialFibrePoly H ι) : t (l x) = i (a x) :=
    DFunLike.congr_fun (Algebra.TensorProduct.map_comp_includeLeft a (AlgHom.id (𝓞 H) H)) x
  have hle : I.map l.toRingHom ≤ RingHom.ker t := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact RingHom.mem_ker.mpr ((he x).trans ((congrArg i
      (Ideal.Quotient.eq_zero_iff_mem.mpr hx : a x = 0)).trans (map_zero i)))
  have hq : l (q p) ∈ I.map l.toRingHom := by
    rw [← show specialFibreToRat M K (polyToSpecialFibreEnvelope M K (q p)) = l (q p) from
      RingHom.congr_fun (specialFibreToRat_comp M K) (q p)]
    exact hp
  have hi : Function.Injective i := Algebra.TensorProduct.includeLeft_injective
    (FaithfulSMul.algebraMap_injective (𝓞 H) H)
  have hm : q p ∈ specialFibreIdeal K ^ r := Ideal.Quotient.eq_zero_iff_mem.mp
    (hi ((he _).symm.trans ((RingHom.mem_ker.mp (hle hq)).trans (map_zero i).symm)) : a (q p) = 0)
  rw [specialFibreIdeal, ← Ideal.map_pow] at hm
  exact (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hm

-- Specialize the map laws to ring homomorphisms to keep instance search
-- independent of the presentation of the envelope.
private theorem cf_sub {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x y : A) :
    f (x - y) = f x - f y := map_sub f x y

private theorem cf_add {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x y : A) :
    f (x + y) = f x + f y := map_add f x y

-- After multiplying a lift by c_{2r-2}, replace it modulo the order ideal
-- by a polynomial. Subtract its lift from K^r to retain the required fibre.
private theorem special_order_lower {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ)
    [Module.Flat (𝓞 H) (specialFibrePoly H ι ⧸ specialFibreIdeal K ^ r)]
    (bound : ∀ x : adamsEnvelope M K, ∃ p : P[ι],
      algebraMap (𝓞 H) (adamsEnvelope M K) (scalarFactorial M (2 * r - 2)) * x -
        algebraMap P[ι] (adamsEnvelope M K) p ∈ orderIdeal M K hh r)
    (y : specialFibreEnvelope M K) (hy : y ∈ specialOrderIdeal M K r) :
    algebraMap (𝓞 H) (specialFibreEnvelope M K) (scalarFactorial M (2 * r - 2)) * y ∈
      (orderIdeal M K hh r).map (toSpecialFibreEnvelope M K) := by
  let a := algebraMap P[ι] (adamsEnvelope M K)
  let ρ := toSpecialFibreEnvelope M K
  let c := algebraMap (𝓞 H) (adamsEnvelope M K) (scalarFactorial M (2 * r - 2))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) y
  obtain ⟨p, hp⟩ := bound x
  have h : ρ (c * x - a p) ∈ specialOrderIdeal M K r :=
    special_order_upper M K hh r (Ideal.mem_map_of_mem _ hp)
  have hsub (z w : adamsEnvelope M K) : ρ (z - w) = ρ z - ρ w :=
    cf_sub ρ z w
  rw [hsub, map_mul ρ c x] at h
  have h' : ρ (a p) ∈ specialOrderIdeal M K r := by
    have hs := (specialOrderIdeal M K r).sub_mem
      (show ρ c * ρ x ∈ specialOrderIdeal M K r from Ideal.mul_mem_left _ _ hy) h
    rwa [sub_sub_cancel] at hs
  obtain ⟨k, hk, he⟩ := special_order_contract M K r p h'
  have hz : a k ∈ orderIdeal M K hh r := by
    rw [orderIdeal, RingHom.mem_ker, evalOrderMap_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem.mpr hk, map_zero]
  have hpoly (t : P[ι]) : ρ (a t) = polyToSpecialFibreEnvelope M K (toSpecialFibrePoly H ι t) :=
    (RingHom.congr_fun (polyToSpecialFibreEnvelope_comp M K) t).symm
  have hh' : ρ (a k) = ρ (a p) := by rw [hpoly, hpoly, he]
  have hm : ρ (c * x - a p + a k) ∈ (orderIdeal M K hh r).map ρ :=
    Ideal.mem_map_of_mem ρ ((orderIdeal M K hh r).add_mem hp hz)
  have hadd (z w : adamsEnvelope M K) : ρ (z + w) = ρ z + ρ w :=
    cf_add ρ z w
  rw [hadd, hsub, hh', sub_add_cancel, map_mul ρ c x] at hm
  exact hm

private theorem cofinal_of_truncated_bound {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (hr : 1 ≤ r)
    [Module.Flat (𝓞 H) (specialFibrePoly H ι ⧸ specialFibreIdeal K ^ r)]
    (bound : ∀ x : adamsEnvelope M K, ∃ p : P[ι],
      algebraMap (𝓞 H) (adamsEnvelope M K) (scalarFactorial M (2 * r - 2)) * x -
        algebraMap P[ι] (adamsEnvelope M K) p ∈ orderIdeal M K hh r) :
    (specialFactorialSystem M K).level (3 * r - 2) ≤
        (hFactorialFiltration M K hh r).map (toSpecialFibreEnvelope M K) ∧
      (hFactorialFiltration M K hh r).map (toSpecialFibreEnvelope M K) ≤
        (specialFactorialSystem M K).level r := by
  let q := toSpecialFibreEnvelope M K
  let a := algebraMap S (adamsEnvelope M K)
  let b := algebraMap (𝓞 H) (specialFibreEnvelope M K)
  have he : q (a (factorialSeries M r)) = b (scalarFactorial M r) := by
    have hd : PowerSeries.X ∣ factorialSeries M r - PowerSeries.C (scalarFactorial M r) := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, scalarFactorial, sub_self]
    suffices q (a (factorialSeries M r)) = q (a (PowerSeries.C (scalarFactorial M r))) from this
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub, Ideal.mem_span_singleton]
    exact map_dvd a hd
  rw [specialFactorialSystem_level, specialFactorialSystem_level, hFactorialFiltration,
    Ideal.map_mul, Ideal.map_span, Set.image_singleton, he]
  refine ⟨?_, Ideal.mul_mono le_rfl (special_order_upper M K hh r)⟩
  have hd : scalarFactorial M r * scalarFactorial M (2 * r - 2) ∣ scalarFactorial M (3 * r - 2) := by
    have hc := map_dvd PowerSeries.constantCoeff (factorialSeries_mul_dvd M r (2 * r - 2))
    rw [map_mul, show r + (2 * r - 2) = 3 * r - 2 by omega] at hc
    exact hc
  have hle : specialOrderIdeal M K (3 * r - 2) ≤ specialOrderIdeal M K r :=
    Ideal.comap_mono (Ideal.map_mono (Ideal.pow_le_pow_right (by omega)))
  have hs : Ideal.span {b (scalarFactorial M (3 * r - 2))} ≤
      Ideal.span {b (scalarFactorial M r) * b (scalarFactorial M (2 * r - 2))} :=
    Ideal.span_singleton_le_span_singleton.mpr (by rw [← map_mul]; exact map_dvd b hd)
  refine (Ideal.mul_mono hs hle).trans ?_
  rw [← Ideal.span_singleton_mul_span_singleton, mul_assoc]
  refine Ideal.mul_mono le_rfl ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
  exact special_order_lower M K hh r bound y hy

end CofinalReduction

/-- Paper: Complete Lemma III.4.2.1.2, (III.4.2.1.9), p. 311. Cofinality for `r ≥ 1`:
`c_{3r-2} N_{3r-2} ⊆ ρ(G_r) ⊆ c_r N_r`. -/
theorem hFactorialFiltration_cofinal {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (presentationMap H u)) (r : ℕ) (hr : 1 ≤ r) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    (specialFactorialSystem M K).level (3 * r - 2) ≤
        (hFactorialFiltration M K hh r).map (toSpecialFibreEnvelope M K) ∧
      (hFactorialFiltration M K hh r).map (toSpecialFibreEnvelope M K) ≤
        (specialFactorialSystem M K).level r := by
  intro K hh
  let : Module.Flat (𝓞 H) (specialFibrePoly H ι ⧸ specialFibreIdeal K ^ r) :=
    truncation_flat hR u hu r
  exact cofinal_of_truncated_bound M K hh r hr (truncated_bound M K hh r)

section DerivedReductionStatements

attribute [local instance] HasDerivedCategory.standard

/-- Derived base change `K ↦ K ⊗ᴸ_R T` along a ring homomorphism `f : R →+* T`. -/
@[expose] def derivedBaseChangeFunctor {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂]
    (f : A₁ →+* A₂) : DerivedCategory (ModuleCat.{0} A₁) ⥤ DerivedCategory (ModuleCat.{0} A₂) :=
  (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0, 0, 0} f).functor

local notation "single₀[" A "]" => DerivedCategory.singleFunctor (ModuleCat A) 0

section DivisionReductionHelpers

private theorem divisionFactor_pow_dvd_factorial (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+)
    (m : ℕ) : ∃ n, M.divisionFactor v j.val ^ m ∣ factorialSeries M n := by
  classical
  let n := m * v.asIdeal.absNorm ^ j.val + j.val + v.asIdeal.absNorm
  let hs : {u : HeightOneSpectrum (𝓞 F) | u.asIdeal.absNorm ≤ n}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le _
  have hv : v ∈ hs.toFinset := hs.mem_toFinset.mpr (Nat.le_add_left _ _)
  have hj : j.val ∈ Finset.Icc 1 n :=
    Finset.mem_Icc.mpr ⟨j.pos, (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)⟩
  refine ⟨n, ?_⟩
  rw [factorialSeries, finprod_eq_finsetProd_of_mulSupport_subset _ (s := hs.toFinset)
    (fun u hu ↦ hs.mem_toFinset.mpr (factorialPrime_support_le M n hu))]
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hv)
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hj)
  apply pow_dvd_pow
  exact (Nat.le_div_iff_mul_le (pow_pos (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)) _)).mpr
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

private theorem factorial_shrinks_of_dvd {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (t : S) (ht : ∃ m, t ∣ factorialSeries M m) :
    (hFactorialSystem M K hh).Shrinks (algebraMap S (adamsEnvelope M K) t) := by
  obtain ⟨m, hm⟩ := ht
  intro n
  refine ⟨m + n, Nat.le_add_left _ _, fun x hx ↦ ?_⟩
  rw [hFactorialSystem_level, hFactorialFiltration, Ideal.mem_span_singleton_mul] at hx
  obtain ⟨y, hy, he⟩ := hx
  obtain ⟨z, hz⟩ := (mul_dvd_mul_right hm (factorialSeries M n)).trans
    (factorialSeries_mul_dvd M m n)
  let a := algebraMap S (adamsEnvelope M K)
  refine ⟨a (factorialSeries M n) * (a z * y), ?_, ?_⟩
  · rw [hFactorialSystem_level, hFactorialFiltration, Ideal.mem_span_singleton_mul]
    exact ⟨_, Ideal.mul_mem_left _ _ (orderIdeal_antitone M K hh (Nat.le_add_left _ _) hy), rfl⟩
  · rw [← he, hz, map_mul, map_mul, mul_assoc, mul_assoc]

private theorem adams_scalar_regular {ι : Type} (K : Ideal P[ι]) (t : S) (ht : t ≠ 0) :
    IsLeftRegular (algebraMap S (adamsEnvelope M K) t) := by
  have h : IsRegular (algebraMap P[ι] (Localization (allDenoms M ι)) (MvPolynomial.C t)) := by
    rw [isRegular_iff_mem_nonZeroDivisors]
    exact IsLocalization.map_nonZeroDivisors_le (allDenoms M ι) _
      ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr ht), rfl⟩
  intro x y hxy
  exact Subtype.ext (h.left (congrArg Subtype.val hxy))

open CochainComplex.DerivedExtensionScalars
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

-- On a complex in degree zero, regularity identifies the derived and ordinary quotients.
private theorem regular_single_comparison (t : A) (ht : IsRegular t) (X : ModuleCat.{0} A)
    (hX : IsSMulRegular X t) :
    IsIso ((derivedExtensionScalarsGeneral.{0,0,0} (Ideal.Quotient.mk (Ideal.span {t}))).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat A) 0).obj X)) := by
  apply Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ht
  intro i
  by_cases hi : i = 0
  · subst i
    let e := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective hX
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X i hi)
    exact fun _ _ _ ↦ Subsingleton.elim _ _

private theorem regular_derived_map (t : A) (ht : IsRegular t) {X Y : ModuleCat.{0} A}
    (u : X ⟶ Y) (hX : IsSMulRegular X t) (hY : IsSMulRegular Y t)
    (hu : IsIso ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {t}))).map u)) :
    IsIso ((derivedBaseChangeFunctor (Ideal.Quotient.mk (Ideal.span {t}))).map
      (single₀[A].map u)) := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  let U := ModuleCat.extendScalars q
  let J := CochainComplex.singleFunctor (ModuleCat.{0} A) 0
  let D := derivedExtensionScalarsGeneral.{0,0,0} q
  have hx : IsIso (D.comparison.app (J.obj X)) := regular_single_comparison t ht X hX
  have hy : IsIso (D.comparison.app (J.obj Y)) := regular_single_comparison t ht Y hY
  have hu' : IsIso ((U.mapHomologicalComplex (.up ℤ)).map (J.map u)) :=
    (NatIso.isIso_map_iff (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0) u).mpr
      ((HomologicalComplex.single _ (.up ℤ) 0).map_isIso (U.map u))
  rw [← DerivedCategory.Q_map_single_map]
  change IsIso ((DerivedCategory.Q ⋙ D.functor).map (J.map u))
  rw [← isIso_comp_right_iff _ (D.comparison.app (J.obj Y)), D.comparison.naturality]
  exact IsIso.comp_isIso' hx (DerivedCategory.Q.map_isIso _)

private def principalTensor (B : Type) [CommRing B] [Algebra A B] (t : A) :
    (B ⧸ Ideal.span {algebraMap A B t}) ≃+* (A ⧸ Ideal.span {t}) ⊗[A] B :=
  (Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton] :
    Ideal.span {algebraMap A B t} = (Ideal.span {t}).map (algebraMap A B))).trans
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (Ideal.span {t})).toRingEquiv

private theorem principal_baseChange_iso (t : A) (f : B →ₐ[A] C)
    (g : (B ⧸ Ideal.span {algebraMap A B t}) →+* C ⧸ Ideal.span {algebraMap A C t})
    (hg : Function.Bijective g)
    (he : ∀ b, g (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (f b)) :
    IsIso ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {t}))).map
      (ModuleCat.ofHom f.toLinearMap)) := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  let u := ModuleCat.ofHom f.toLinearMap
  let m := (ModuleCat.extendScalars q).map u
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (Function.Bijective.of_comp_iff m (principalTensor B t).bijective).mp
  have h : m ∘ (principalTensor B t) = (principalTensor C t) ∘ g := by
    funext x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (ModuleCat.ExtendScalars.map_tmul q u 1 b).trans
      (congrArg (principalTensor C t) (he b).symm)
  rw [h]
  exact (principalTensor C t).bijective.comp hg

private theorem regular_derived_quotient (t : A) (ht : IsRegular t) (hB : IsSMulRegular B t)
    [Algebra (A ⧸ Ideal.span {t}) (B ⧸ Ideal.span {algebraMap A B t})]
    (hc : ∀ a, algebraMap (A ⧸ Ideal.span {t}) (B ⧸ Ideal.span {algebraMap A B t})
      (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a)) :
    Nonempty ((derivedBaseChangeFunctor (Ideal.Quotient.mk (Ideal.span {t}))).obj
        (single₀[A].obj (ModuleCat.of A B)) ≅
      single₀[A ⧸ Ideal.span {t}].obj (ModuleCat.of (A ⧸ Ideal.span {t})
        (B ⧸ Ideal.span {algebraMap A B t}))) := by
  let I := Ideal.span {t}
  let q := Ideal.Quotient.mk I
  let D := derivedExtensionScalarsGeneral.{0,0,0} q
  let X := ModuleCat.of A B
  let U := ModuleCat.extendScalars q
  let K := (CochainComplex.singleFunctor (ModuleCat A) 0).obj X
  have hi : IsIso (D.comparison.app K) := regular_single_comparison t ht X hB
  let j := @asIso _ _ _ _ (D.comparison.app K) hi
  let e : (B ⧸ Ideal.span {algebraMap A B t}) ≃ₐ[A ⧸ I] (A ⧸ I) ⊗[A] B :=
    AlgEquiv.ofCommutes (principalTensor B t) fun r ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [hc]
      exact (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).commutes (q a)
  let i := (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).app X
  let l : U.obj X ≅ ModuleCat.of (A ⧸ I) (B ⧸ Ideal.span {algebraMap A B t}) :=
    e.symm.toLinearEquiv.toModuleIso
  exact ⟨j ≪≫ DerivedCategory.Q.mapIso i ≪≫ single₀[A ⧸ I].mapIso l⟩

end DivisionReductionHelpers

section SpecialReductionHelpers

-- Removing the constant term and dividing by h lowers the order by at most one.
private theorem fibre_difference {A : Type} [CommRing A] (K : Ideal A) (h : A)
    (hh : h ∈ K) (f : A →+* A) (hf : ∀ a, h ∣ a - f a) (n : ℕ) (p : A)
    (hp : p ∈ K ^ (n + 1)) : p - f p ∈ Ideal.span {h} * K ^ n := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top, Ideal.mem_span_singleton]
    exact hf p
  | succ n ih =>
    rw [pow_succ'] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      have hd := Ideal.mem_span_singleton.mpr (hf a)
      have hfa := K.sub_mem ha (((Ideal.span_singleton_le_iff_mem K).mpr hh) hd)
      rw [sub_sub_cancel] at hfa
      rw [map_mul, ← sub_add_sub_cancel (a * b) (f a * b), ← sub_mul, ← mul_sub]
      apply Ideal.add_mem _ (Ideal.mul_mem_mul hd hb)
      have hm := Ideal.mul_mem_mul hfa (ih b hb)
      rwa [← mul_assoc, mul_comm K, mul_assoc, ← pow_succ'] at hm
    · intro a b ha hb
      rw [map_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

private theorem fibre_poly_shift {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (n : ℕ) (p : P[ι]) :
    MvPolynomial.C PowerSeries.X * p ∈ K ^ (n + 1) ↔ p ∈ K ^ n := by
  let f : P[ι] →+* P[ι] := MvPolynomial.map (PowerSeries.C.comp PowerSeries.constantCoeff)
  have hf (a : P[ι]) : MvPolynomial.C PowerSeries.X ∣ a - f a := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro i
    simp only [PowerSeries.X_dvd_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, f,
      MvPolynomial.coeff_map, RingHom.comp_apply, map_sub, PowerSeries.constantCoeff_C, sub_self]
  constructor
  · intro hx
    have hd := fibre_difference K _ hh f hf n _ hx
    have hz : f (MvPolynomial.C PowerSeries.X) = 0 := by
      simp only [f, MvPolynomial.map_C, RingHom.comp_apply, PowerSeries.constantCoeff_X, map_zero]
    rw [map_mul, hz, zero_mul, sub_zero, Ideal.mem_span_singleton_mul] at hd
    obtain ⟨q, hq, he⟩ := hd
    exact mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr PowerSeries.X_ne_zero) he ▸ hq
  · rw [pow_succ']
    exact Ideal.mul_mem_mul hh

-- Clear the Adams denominator first, then the scalar denominator from tensoring with H.
private theorem fibre_order_step {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (n : ℕ) (x : adamsEnvelope M K) :
    algebraMap S (adamsEnvelope M K) PowerSeries.X * x ∈ orderIdeal M K hh (n + 1) ↔
      x ∈ orderIdeal M K hh n := by
  let a := algebraMap P[ι] (adamsEnvelope M K)
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (allDenoms M ι) x.val
  have he : x * a s.val = a p := Subtype.ext hs
  have clearDen (r : ℕ) (y : adamsEnvelope M K) (q : P[ι]) (hy : y * a s.val = a q) :
      y ∈ orderIdeal M K hh r ↔ ∃ b : nonZeroDivisors (𝓞 H), b.val • q ∈ K ^ r := by
    have hu : IsUnit (evalOrderMap M K hh r (a s.val)) := by
      rw [evalOrderMap_algebraMap]
      exact allDenoms_units_mod_pow M K hh r s
    rw [orderIdeal, RingHom.mem_ker, ← hu.mul_left_inj,
      zero_mul, ← map_mul, hy, evalOrderMap_algebraMap]
    exact fibre_rational_zero (K ^ r) q
  have he' : algebraMap S (adamsEnvelope M K) PowerSeries.X * x * a s.val =
      a (MvPolynomial.C PowerSeries.X * p) := by
    rw [mul_assoc, he, map_mul]
    rfl
  rw [clearDen _ _ _ he', clearDen _ _ _ he]
  exact exists_congr fun b ↦ by rw [← mul_smul_comm, fibre_poly_shift K hh]

private theorem fibre_scalar_ne_zero (n : ℕ) : scalarFactorial M n ≠ 0 := by
  obtain ⟨w, _⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists
    (RingOfIntegers.not_isField H) (⊥ : Ideal (𝓞 H))).mp bot_ne_top
  have hw : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have hval := (scalarFactorial_valuation M hw n).2
  intro h
  rw [h, map_zero, map_zero] at hval
  exact WithZero.exp_ne_zero hval.symm

-- The special fibre is flat, so the nonzero constant term of bᵣ acts injectively there.
private theorem fibre_strict {ι : Type} (K : Ideal P[ι])
    [Module.Flat (𝓞 H) (specialFibreEnvelope M K)] (r : ℕ) (y : adamsEnvelope M K)
    (hy : algebraMap S (adamsEnvelope M K) PowerSeries.X ∣
      algebraMap S (adamsEnvelope M K) (factorialSeries M r) * y) :
    algebraMap S (adamsEnvelope M K) PowerSeries.X ∣ y := by
  let q := toSpecialFibreEnvelope M K
  let a := algebraMap S (adamsEnvelope M K)
  have he : q (a (factorialSeries M r)) = algebraMap (𝓞 H) (specialFibreEnvelope M K)
      (scalarFactorial M r) := by
    have hd : PowerSeries.X ∣ factorialSeries M r - PowerSeries.C (scalarFactorial M r) := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, scalarFactorial, sub_self]
    suffices q (a (factorialSeries M r)) = q (a (PowerSeries.C (scalarFactorial M r))) from this
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub, Ideal.mem_span_singleton]
    exact map_dvd a hd
  have hz : q (a (factorialSeries M r) * y) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hy)
  rw [map_mul, he, ← Algebra.smul_def] at hz
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (show q y = 0 from (smul_eq_zero.mp hz).resolve_left (fibre_scalar_ne_zero M r)))

private theorem fibre_limit_bijective {R D : Type*} [CommRing R] [CommRing D]
    (B : Masullo.System R) (H : Masullo.System D) (ρ : R →+* D)
    (h : ∀ n, B.level n ≤ (H.level n).comap ρ)
    (e : ∀ n, Function.Bijective (Ideal.quotientMap _ ρ (h n))) :
    Function.Bijective (B.map H ρ id monotone_id h) := by
  constructor
  · intro x y hxy
    exact Subtype.ext (funext fun n => (e n).1
      (congrArg (fun z : H.limit => z.val n) hxy))
  · intro y
    choose x hx using fun n => (e n).2 (y.val n)
    refine ⟨⟨x, ?_⟩, Subtype.ext (funext hx)⟩
    rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    apply (e n).1
    rw [hx n, ← H.compat y (Nat.le_succ n), ← hx (n + 1)]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x (n + 1))
    rw [← ha]
    rfl

private theorem fibre_colon {ι : Type} (K : Ideal P[ι]) (hh : MvPolynomial.C PowerSeries.X ∈ K)
    [Module.Flat (𝓞 H) (specialFibreEnvelope M K)] :
    (hFactorialSystem M K hh).ColonShrinks
      (algebraMap S (adamsEnvelope M K) PowerSeries.X) := by
  intro n
  refine ⟨n + 1, Nat.le_succ _, fun x hx ↦ ?_⟩
  rw [hFactorialSystem_level, hFactorialFiltration, Ideal.mem_span_singleton_mul] at hx
  obtain ⟨y, hy, he⟩ := hx
  obtain ⟨z, rfl⟩ := fibre_strict M K (n + 1) y ⟨x, he⟩
  rw [mul_left_comm] at he
  have hz := (fibre_order_step M K hh n z).mp hy
  rw [hFactorialSystem_level, hFactorialFiltration]
  have hle : Ideal.span {algebraMap S (adamsEnvelope M K) (factorialSeries M (n + 1))} ≤
      Ideal.span {algebraMap S (adamsEnvelope M K) (factorialSeries M n)} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact map_dvd _ (factorialSeries_dvd M (Nat.le_succ _))
  exact Ideal.mul_mono hle le_rfl (Ideal.mem_span_singleton_mul.mpr
    ⟨z, hz, adams_scalar_regular M K PowerSeries.X PowerSeries.X_ne_zero he⟩)

-- Compare the two towers after adding the kernel of the reduction.
private theorem fibre_quotient_limit {A B : Type} [CommRing A] [CommRing B]
    (T : Masullo.System A) (U : Masullo.System B) (a : A) (hc : T.ColonShrinks a)
    (ρ : A →+* B) (hs : Function.Surjective ρ) (hk : RingHom.ker ρ = Ideal.span {a})
    (h : ∀ n : ℕ, 1 ≤ n → U.level (3 * n - 2) ≤ (T.level n).map ρ ∧
        (T.level n).map ρ ≤ U.level n) :
    ∃ e : (T.limit ⧸ Ideal.span {T.of a}) ≃+* U.limit,
      ∀ x, e (Ideal.Quotient.mk _ (T.of x)) = U.of (ρ x) := by
  let V : Masullo.System B :=
    ⟨fun n ↦ (T.level n).map ρ, fun _ _ h ↦ Ideal.map_mono (T.anti h)⟩
  let W := T.addIdeal (Ideal.span {a})
  have he (n : ℕ) : W.level n = (V.level n).comap ρ := by
    dsimp only [V, W]
    rw [Masullo.System.addIdeal_level, Ideal.comap_map_of_surjective _ hs,
      ← RingHom.ker_eq_comap_bot, hk]
  let i := W.map V ρ id monotone_id (fun n ↦ (he n).le)
  have hi : Function.Bijective i :=
    fibre_limit_bijective W V ρ (fun n ↦ (he n).le) fun n ↦
      ⟨Ideal.quotientMap_injective' (he n).ge, Ideal.quotientMap_surjective hs⟩
  let j := V.cofinal U (fun n ↦ n + 1) (fun n ↦ 3 * (n + 1) - 2)
    (fun _ _ h ↦ Nat.succ_le_succ h) (fun _ _ h ↦ Nat.sub_le_sub_right
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)) _)
    (fun n ↦ (h (n + 1) (Nat.succ_pos _)).2.trans (U.anti (Nat.le_succ n)))
    (fun n ↦ (h (n + 1) (Nat.succ_pos _)).1.trans (V.anti (Nat.le_succ n)))
    (fun _ ↦ by omega) (fun _ ↦ by omega)
  refine ⟨((T.quotientAddIdealEquiv a hc).trans (RingEquiv.ofBijective i hi)).trans j, fun x ↦ ?_⟩
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, Masullo.System.quotientAddIdealEquiv_mk,
    Masullo.System.addIdealMap_of]
  apply Subtype.ext
  funext n
  rfl

open CochainComplex.DerivedExtensionScalars

private theorem fibre_derived_equiv {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) (X : ModuleCat.{0} B) :
    Nonempty ((derivedBaseChangeFunctor e.toRingHom).obj
      (single₀[A].obj ((ModuleCat.restrictScalars e.toRingHom).obj X)) ≅ single₀[B].obj X) := by
  let D := totalDerivedExtensionScalars.{0,0,0} e.toRingHom
  let V := (ModuleCat.restrictScalars e.toRingHom).obj X
  let K := (CochainComplex.singleFunctor (ModuleCat A) 0).obj V
  let U := ModuleCat.extendScalars e.toRingHom
  have : IsIso D.comparison := by
    let hf := RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective
    let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    let : U.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj e.toRingHom).isLeftAdjoint
    let : U.Additive := (ModuleCat.extendRestrictScalarsAdj e.toRingHom).left_adjoint_additive
    have : U.PreservesHomology := Functor.preservesHomologyOfExact _
    have hinv : (HomologicalComplex.quasiIso (ModuleCat.{0} A) (ComplexShape.up ℤ)).IsInvertedBy
        (extensionOfScalarsComplexGeneral.{0,0,0} e.toRingHom) := by
      intro Y Z p hp
      have : QuasiIso p := hp
      exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
        (HomologicalComplex.quasiIso_map_of_preservesHomology p U)
    exact Functor.isIso_of_isLeftDerivedFunctor_of_inverts D.functor D.comparison hinv
  let i := (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).app V
  let j := asIso (D.comparison.app K)
  exact ⟨j ≪≫ DerivedCategory.Q.mapIso i ≪≫
    single₀[B].mapIso ((ModuleCat.restrictExtendScalarsSelfIso e).app X)⟩

-- Factor a surjection with regular principal kernel through the corresponding quotient.
private theorem fibre_derived_surjection {A B D E : Type} [CommRing A] [CommRing B]
    [CommRing D] [CommRing E] [Algebra A D] [Algebra B E] (f : A →+* B)
    (hf : Function.Surjective f) (t : A) (ht : IsRegular t)
    (hk : RingHom.ker f = Ideal.span {t}) (hd : IsSMulRegular D t)
    (e : (D ⧸ Ideal.span {algebraMap A D t}) ≃+* E)
    (he : ∀ x, e (Ideal.Quotient.mk _ (algebraMap A D x)) = algebraMap B E (f x)) :
    Nonempty ((derivedBaseChangeFunctor f).obj (single₀[A].obj (ModuleCat.of A D)) ≅
      single₀[B].obj (ModuleCat.of B E)) := by
  let I := Ideal.span {t}
  let J := Ideal.span {algebraMap A D t}
  let q := Ideal.Quotient.mk I
  let g := (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hf)
  have hg (x : A) : g (q x) = f x := by
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  let : Algebra (A ⧸ I) (D ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_comap.mpr
      (Ideal.mem_span_singleton_self _))))
  obtain ⟨d⟩ := regular_derived_quotient t ht hd (fun _ ↦ rfl)
  have sm (r : A ⧸ I) (x : D ⧸ J) : e (r • x) = g r • e x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    exact congrArg (· * e x) ((he b).trans (congrArg (algebraMap B E) (hg b).symm))
  let X := ModuleCat.of B E
  let i : ModuleCat.of (A ⧸ I) (D ⧸ J) ≅ (ModuleCat.restrictScalars g.toRingHom).obj X :=
    let : Module (A ⧸ I) E := Module.compHom E g.toRingHom
    LinearEquiv.toModuleIso (R := A ⧸ I) (X₁ := D ⧸ J) (X₂ := E)
      { __ := e.toAddEquiv, map_smul' := sm }
  obtain ⟨r⟩ := fibre_derived_equiv g X
  have heq : f = g.toRingHom.comp q := RingHom.ext fun x ↦ (hg x).symm
  rw [heq]
  exact ⟨(totalDerivedExtensionScalarsComp.{0,0} q g.toRingHom).symm.app _ ≪≫
    (derivedBaseChangeFunctor g.toRingHom).mapIso (d ≪≫ single₀[A ⧸ I].mapIso i) ≪≫ r⟩

end SpecialReductionHelpers

/-- Paper: Complete Lemma III.4.2.1.2, (III.4.2.1.9), p. 311. Derived special fibre:
`Ê /ᴸ h ≃ lim_r E_0 / (c_r N_r)` in `D(B)`. -/
theorem factorialCompletion_derivedMod_h {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    Nonempty ((derivedBaseChangeFunctor (PowerSeries.constantCoeff (R := 𝓞 H))).obj
        (single₀[S].obj (ModuleCat.of S (factorialCompletion M K hh))) ≅
      single₀[𝓞 H].obj (ModuleCat.of (𝓞 H) (specialFactorialCompletion M K))) := by
  intro K hh
  let T := hFactorialSystem M K hh
  let U := specialFactorialSystem M K
  let a := algebraMap S (adamsEnvelope M K) PowerSeries.X
  let ρ := toSpecialFibreEnvelope M K
  let : Module.Flat (𝓞 H) (specialFibreEnvelope M K) := specialFibreEnvelope_flat M hR u hu
  have hc : T.ColonShrinks a := fibre_colon M K hh
  have hd : IsSMulRegular (factorialCompletion M K hh) (PowerSeries.X : S) := by
    intro x y hxy
    simp only [Algebra.smul_def, factorialCompletion_algebraMap] at hxy
    exact T.regular_of_colonShrinks a hc hxy
  obtain ⟨e, he⟩ := fibre_quotient_limit T U a hc ρ Ideal.Quotient.mk_surjective Ideal.mk_ker
    (hFactorialFiltration_cofinal M hR u hu)
  refine fibre_derived_surjection (D := factorialCompletion M K hh)
    (E := specialFactorialCompletion M K) PowerSeries.constantCoeff PowerSeries.constantCoeff_surj
    PowerSeries.X (IsRegular.of_ne_zero PowerSeries.X_ne_zero) ?_ hd e ?_
  · ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  · intro x
    refine (he (algebraMap S (adamsEnvelope M K) x)).trans (congrArg U.of ?_)
    have hx : PowerSeries.X ∣ x - PowerSeries.C x.constantCoeff := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
    apply Ideal.Quotient.eq.mpr
    exact Ideal.mem_span_singleton.mpr (by
      have h := map_dvd (algebraMap S (adamsEnvelope M K)) hx
      rw [map_sub] at h
      exact h)

/-- Paper: Complete Lemma III.4.2.1.2, p. 311. Quotient `E / t^m` (`t = d_{v,j}`, `j ≥ 1`). -/
@[expose] def adamsEnvelopeModPow {ι : Type} (K : Ideal P[ι]) (v : HeightOneSpectrum (𝓞 F))
    (j : ℕ+) (m : ℕ) : Type :=
  adamsEnvelope M K ⧸ Ideal.span {algebraMap S (adamsEnvelope M K) (M.divisionFactor v j.val ^ m)}
instance instCommRingAdamsEnvelopeModPowLubinTate {ι : Type} (K : Ideal P[ι])
    (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+) (m : ℕ) : CommRing (adamsEnvelopeModPow M K v j m) :=
  inferInstanceAs (CommRing (adamsEnvelope M K ⧸
    Ideal.span {algebraMap S (adamsEnvelope M K) (M.divisionFactor v j.val ^ m)}))
instance instAlgebraModPowAdamsEnvelopeLubinTate {ι : Type} (K : Ideal P[ι])
    (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+) (m : ℕ) :
    Algebra (S ⧸ Ideal.span {M.divisionFactor v j.val ^ m}) (adamsEnvelopeModPow M K v j m) :=
  Ideal.Quotient.algebraQuotientOfLEComap (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_comap.mpr (Ideal.subset_span (Set.mem_singleton _)))))

/-- Paper: Complete Lemma III.4.2.1.2, p. 311. For `t = d_{v,j}` (`j : ℕ+`) and `m ≥ 1`,
`Ê /ᴸ t^m ≃ E / t^m` via `E → Ê`. -/
theorem factorialCompletion_derivedMod_divisionFactor_pow {R ι : Type} [CommRing R]
    [Algebra (𝓞 H) R] [Finite ι] (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (presentationMap H u))
    (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+) (m : ℕ) (hm : 1 ≤ m) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let t := M.divisionFactor v j.val
    let q := Ideal.Quotient.mk (Ideal.span {t ^ m})
    IsIso ((derivedBaseChangeFunctor q).map
        (single₀[S].map (ModuleCat.ofHom (toFactorialCompletion M K hh).toLinearMap))) ∧
      Nonempty ((derivedBaseChangeFunctor q).obj
          (single₀[S].obj (ModuleCat.of S (factorialCompletion M K hh))) ≅
        single₀[S ⧸ Ideal.span {t ^ m}].obj
          (ModuleCat.of (S ⧸ Ideal.span {t ^ m}) (adamsEnvelopeModPow M K v j m))) := by
  intro K hh t q
  -- Regularity and shrinking work for every presentation and also for the zeroth power.
  let T := hFactorialSystem M K hh
  let E := adamsEnvelope M K
  let a := algebraMap S E (t ^ m)
  have ht : IsRegular (t ^ m) := by
    apply IsRegular.of_ne_zero
    apply pow_ne_zero
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
    intro h
    have h₀ : M.divisionFactor v (k + 1) = 0 := (congrArg (M.divisionFactor v) hk.symm).trans h
    exact divisionFactor_constantCoeff_ne_zero M v k (by rw [h₀, map_zero])
  have ha : IsLeftRegular a := adams_scalar_regular M K _ ht.ne_zero
  have hs : T.Shrinks a :=
    factorial_shrinks_of_dvd M K hh _ (divisionFactor_pow_dvd_factorial M v j m)
  have hr : IsSMulRegular E (t ^ m) := by
    intro x y hxy
    simp only [Algebra.smul_def] at hxy
    exact ha hxy
  have hr' : IsSMulRegular (factorialCompletion M K hh) (t ^ m) := by
    intro x y hxy
    simp only [Algebra.smul_def, factorialCompletion_algebraMap] at hxy
    exact T.regular a ha hs hxy
  let u₀ := ModuleCat.ofHom (toFactorialCompletion M K hh).toLinearMap
  have hmap : IsIso ((derivedBaseChangeFunctor q).map (single₀[S].map u₀)) := by
    apply regular_derived_map _ ht _ hr hr'
    exact principal_baseChange_iso _ (toFactorialCompletion M K hh) (T.reduce a)
      ⟨T.reduce_injective a hs, T.reduce_surjective a ha hs⟩ (fun _ ↦ rfl)
  let : Algebra (S ⧸ Ideal.span {t ^ m}) (E ⧸ Ideal.span {a}) :=
    instAlgebraModPowAdamsEnvelopeLubinTate M K v j m
  obtain ⟨e⟩ := regular_derived_quotient _ ht hr (fun _ ↦ rfl)
  let i := asIso ((derivedBaseChangeFunctor q).map (single₀[S].map u₀))
  exact ⟨hmap, ⟨i.symm ≪≫ e⟩⟩

section AdicReductionHelpers

open CochainComplex.DerivedExtensionScalars

variable {A B C : Type} [CommRing A] [AddCommGroup B] [AddCommGroup C]
  [Module A B] [Module A C]

-- Both comparisons pass to any further quotient by composition of scalar extensions.
private theorem derived_map_larger_ideal {I J : Ideal A} (h : I ≤ J)
    {X Y : DerivedCategory (ModuleCat.{0} A)} (u : X ⟶ Y)
    (hu : IsIso ((derivedBaseChangeFunctor (Ideal.Quotient.mk I)).map u)) :
    IsIso ((derivedBaseChangeFunctor (Ideal.Quotient.mk J)).map u) := by
  let q := Ideal.Quotient.mk I
  let g := Ideal.Quotient.factor h
  have he : Ideal.Quotient.mk J = g.comp q := RingHom.ext fun _ ↦ rfl
  rw [he]
  exact (NatIso.isIso_map_iff (totalDerivedExtensionScalarsComp.{0,0} q g) u).mp
    ((derivedBaseChangeFunctor g).map_isIso ((derivedBaseChangeFunctor q).map u))

private theorem extend_map_larger_ideal {I J : Ideal A} (h : I ≤ J)
    {X Y : ModuleCat.{0} A} (u : X ⟶ Y)
    (hu : IsIso ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).map u)) :
    IsIso ((ModuleCat.extendScalars (Ideal.Quotient.mk J)).map u) := by
  let q := Ideal.Quotient.mk I
  let g := Ideal.Quotient.factor h
  have he : Ideal.Quotient.mk J = g.comp q := RingHom.ext fun _ ↦ rfl
  rw [he]
  exact (NatIso.isIso_map_iff (ModuleCat.extendScalarsComp q g) u).mpr
    ((ModuleCat.extendScalars g).map_isIso ((ModuleCat.extendScalars q).map u))

private theorem bijective_reduce_of_iso (I : Ideal A) (f : B →ₗ[A] C)
    (hf : IsIso ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).map (ModuleCat.ofHom f))) :
    Function.Bijective (f.reduceModIdeal I) := by
  let q := Ideal.Quotient.mk I
  let u := ModuleCat.ofHom f
  let v := (ModuleCat.extendScalars q).map u
  let e := TensorProduct.quotTensorEquivQuotSMul B I
  let d := TensorProduct.quotTensorEquivQuotSMul C I
  have hv : Function.Bijective v := (ConcreteCategory.isIso_iff_bijective _).mp hf
  have he : ⇑(f.reduceModIdeal I) = d ∘ v ∘ e.symm := by
    funext x
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
    have hb : e.symm ((I • (⊤ : Submodule A B)).mkQ b) = (1 : A ⧸ I) ⊗ₜ[A] b :=
      e.symm_apply_eq.mpr (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I b).symm
    exact ((congrArg d ((congrArg v hb).trans (ModuleCat.ExtendScalars.map_tmul q u 1 b))).trans
      (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I (f b))).symm
  rw [he]
  exact d.bijective.comp (hv.comp e.symm.bijective)

private theorem adic_bijective_of_levels (I : Ideal A) (f : B →ₗ[A] C)
    (hf : ∀ n : ℕ, Function.Bijective (f.reduceModIdeal (I ^ n))) :
    Function.Bijective (AdicCompletion.map I f) := by
  constructor
  · intro x y h
    apply AdicCompletion.ext
    intro n
    exact (hf n).1 (congrArg (fun z : AdicCompletion I C ↦ z.val n) h)
  · intro y
    choose x hx using fun n ↦ (hf n).2 (y.val n)
    have hcompat {m n : ℕ} (h : m ≤ n) :
        AdicCompletion.transitionMap I B h (x n) = x m := by
      apply (hf m).1
      have he := DFunLike.congr_fun (AdicCompletion.transitionMap_comp_reduceModIdeal I f h) (x n)
      exact he.symm.trans ((congrArg (AdicCompletion.transitionMap I C h) (hx n)).trans
        ((y.property h).trans (hx m).symm))
    exact ⟨⟨x, hcompat⟩, AdicCompletion.ext hx⟩

private theorem firstDivision_mem_wh (w : HeightOneSpectrum (𝓞 H)) :
    M.divisionFactor (w.under (𝓞 F)) 1 ∈ idealWH w := by
  let v := w.under (𝓞 F)
  let t := M.divisionFactor v 1
  have hc : t.constantCoeff ∈ w.asIdeal := by
    rw [← Ideal.span_singleton_le_iff_mem, divisionFactor_constantCoeff_span M v 0]
    exact Ideal.map_comap_le
  have hd : t - PowerSeries.C t.constantCoeff ∈ Ideal.span {PowerSeries.X} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
      PowerSeries.constantCoeff_C, sub_self]
  have ht := (idealWH w).add_mem (Ideal.mem_sup_right hd)
    (Ideal.mem_sup_left (Ideal.mem_map_of_mem PowerSeries.C hc))
  rw [sub_add_cancel] at ht
  exact ht

private theorem divisionFactor_extend_iso {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    IsIso ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {M.divisionFactor v 1 ^ m}))).map
      (ModuleCat.ofHom (toFactorialCompletion M K hh).toLinearMap)) := by
  let T := hFactorialSystem M K hh
  let a := algebraMap S (adamsEnvelope M K) (M.divisionFactor v 1 ^ m)
  have ht : M.divisionFactor v 1 ≠ 0 := fun he ↦
    divisionFactor_constantCoeff_ne_zero M v 0 ((congrArg PowerSeries.constantCoeff he).trans
      (map_zero _))
  have ha : IsLeftRegular a := adams_scalar_regular M K _ (pow_ne_zero _ ht)
  have hs : T.Shrinks a :=
    factorial_shrinks_of_dvd M K hh _ (divisionFactor_pow_dvd_factorial M v 1 m)
  exact principal_baseChange_iso _ (toFactorialCompletion M K hh) (T.reduce a)
    ⟨T.reduce_injective a hs, T.reduce_surjective a ha hs⟩ (fun _ ↦ rfl)

end AdicReductionHelpers

/-- Paper: Complete Lemma III.4.2.1.2, p. 311. `(w, h)`-adic completion agrees on `E` and `Ê`,
and `E → Ê` induces an isomorphism on derived reductions modulo `(w, h)^m` (`m ≥ 1`).
The proof on p. 312 uses the ideals `(w^m, h^m)`. The derived comparison at `(w,h)^m` uses
further derived base change along the quotient map, since `(w^m,h^m) ⊆ (w,h)^m`. -/
theorem factorialCompletion_adicCompletion_wh {R ι : Type} [CommRing R] [Algebra (𝓞 H) R]
    [Finite ι] (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (presentationMap H u)) (w : HeightOneSpectrum (𝓞 H)) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let f : adamsEnvelope M K →ₗ[S] factorialCompletion M K hh :=
      (toFactorialCompletion M K hh).toLinearMap
    Function.Bijective (AdicCompletion.map (idealWH w) f) ∧
      ∀ m : ℕ, 1 ≤ m → IsIso
        ((derivedBaseChangeFunctor (Ideal.Quotient.mk (idealWH w ^ m))).map
          (single₀[S].map (ModuleCat.ofHom f))) := by
  intro K hh f
  -- The first division factor lies in (w,h), so both comparisons descend by base change.
  let v := w.under (𝓞 F)
  have hle (m : ℕ) : Ideal.span {M.divisionFactor v 1 ^ m} ≤ idealWH w ^ m :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow (firstDivision_mem_wh M w) m)
  constructor
  · apply adic_bijective_of_levels
    intro n
    exact bijective_reduce_of_iso _ f
      (extend_map_larger_ideal (hle n) _ (divisionFactor_extend_iso M K hh v n))
  · intro m hm
    exact derived_map_larger_ideal (hle m) _
      (factorialCompletion_derivedMod_divisionFactor_pow M hR u hu v 1 m hm).1

/-- Paper: Complete Lemma III.4.2.1.2, p. 312. The colon condition by `h`
for the factorial filtration of a smooth affine presentation. -/
theorem hFactorialSystem_colonShrinks_h {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    ∀ r, ∃ r', r ≤ r' ∧ ∀ x : adamsEnvelope M K,
      algebraMap S (adamsEnvelope M K) PowerSeries.X * x ∈ (hFactorialSystem M K hh).level r' →
        x ∈ (hFactorialSystem M K hh).level r := by
  intro K hh
  let : Module.Flat (𝓞 H) (specialFibreEnvelope M K) := specialFibreEnvelope_flat M hR u hu
  exact fibre_colon M K hh

end DerivedReductionStatements

/-! #### Functoriality of Adams envelopes and completions under variable reindexing -/

section RenameFunctoriality

section RenameDenominatorHelpers

private theorem rename_primeDenoms_le {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) :
    primeDenoms M v ι ≤ (primeDenoms M v κ).comap (MvPolynomial.rename φ).toRingHom := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  change MvPolynomial.rename φ (MvPolynomial.C (M.divisionFactor v (j + 1))) ∈
    primeDenoms M v κ
  rw [MvPolynomial.rename_C]
  exact Submonoid.subset_closure ⟨j, rfl⟩

end RenameDenominatorHelpers

private theorem rename_allDenoms_le {ι κ : Type} (φ : ι → κ) :
    allDenoms M ι ≤ (allDenoms M κ).comap (MvPolynomial.rename φ).toRingHom := by
  apply iSup_le
  intro v p hp
  exact le_iSup (fun u ↦ primeDenoms M u κ) v (rename_primeDenoms_le M φ v hp)

section RenameFrobeniusHelpers

private theorem rename_polyFrobenius {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (p : P[ι]) :
    MvPolynomial.rename φ (polyFrobenius M v ι p) =
      polyFrobenius M v κ (MvPolynomial.rename φ p) := by
  have he : (MvPolynomial.rename φ).toRingHom.comp (polyFrobenius M v ι) =
      (polyFrobenius M v κ).comp (MvPolynomial.rename φ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        polyFrobenius, MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        polyFrobenius, MvPolynomial.eval₂Hom_X', map_pow, MvPolynomial.rename_X]
  exact DFunLike.congr_fun he p

private def primeRename {ι κ : Type} (φ : ι → κ) (v : HeightOneSpectrum (𝓞 F)) :
    Localization (primeDenoms M v ι) →+* Localization (primeDenoms M v κ) :=
  IsLocalization.map _ (MvPolynomial.rename φ).toRingHom (rename_primeDenoms_le M φ v)

private theorem primeRename_divided {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (z : Localization (primeDenoms M v ι)) :
    primeRename M φ v (dividedFrobenius M v ι z) =
      dividedFrobenius M v κ (primeRename M φ v z) := by
  have hf : (primeRename M φ v).comp (locFrobenius M v ι) =
      (locFrobenius M v κ).comp (primeRename M φ v) := by
    apply IsLocalization.ringHom_ext (primeDenoms M v ι)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, primeRename, locFrobenius, IsLocalization.map_eq,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_polyFrobenius]
  have hπ : primeRename M φ v (algebraMap (𝓞 H) _ (c.pi v)) =
      algebraMap (𝓞 H) _ (c.pi v) := by
    change primeRename M φ v (algebraMap P[ι] _ (MvPolynomial.C (PowerSeries.C (c.pi v)))) =
      algebraMap P[κ] _ (MvPolynomial.C (PowerSeries.C (c.pi v)))
    simp only [primeRename, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.rename_C]
  apply (existsUnique_dividedFrobenius M v κ (primeRename M φ v z)).unique _
    (existsUnique_dividedFrobenius M v κ _).exists.choose_spec
  have hz := congrArg (primeRename M φ v) (existsUnique_dividedFrobenius M v ι z).exists.choose_spec
  rw [map_mul, hπ, map_sub, map_pow, ← RingHom.comp_apply, hf, RingHom.comp_apply] at hz
  exact hz

private theorem primeRename_fraction {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (p : P[ι]) :
    primeRename M φ v (primeFraction M v p) = primeFraction M v (MvPolynomial.rename φ p) := by
  rw [primeRename, primeFraction, primeFraction, Localization.mk_eq_mk'_apply,
    Localization.mk_eq_mk'_apply, IsLocalization.map_mk']
  congr 1
  · exact rename_polyFrobenius M φ v p
  · exact Subtype.ext (MvPolynomial.rename_C φ _)

private theorem primeRename_mem {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (v : HeightOneSpectrum (𝓞 F))
    {z : Localization (primeDenoms M v ι)} (hz : z ∈ primeEnvelope M v K) :
    primeRename M φ v z ∈ primeEnvelope M v L := by
  rw [primeEnvelope, Algebra.mem_sInf] at hz ⊢
  rintro E ⟨hfrac, hdiv⟩
  let T : Subalgebra P[ι] (Localization (primeDenoms M v ι)) :=
    { E.toSubsemiring.comap (primeRename M φ v) with
      algebraMap_mem' := fun p ↦ by
        change primeRename M φ v (algebraMap P[ι] _ p) ∈ E
        rw [primeRename, IsLocalization.map_eq]
        exact E.algebraMap_mem _ }
  apply hz T
  constructor
  · intro p hp
    change primeRename M φ v (primeFraction M v p) ∈ E
    rw [primeRename_fraction]
    exact hfrac _ (Ideal.map_le_iff_le_comap.mp hKL hp)
  · intro y hy
    change primeRename M φ v (dividedFrobenius M v ι y) ∈ E
    rw [primeRename_divided]
    exact hdiv _ hy

private theorem rename_includePrimeLoc {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (z : Localization (primeDenoms M v ι)) :
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (rename_allDenoms_le M φ) (includePrimeLoc M v ι z) =
      includePrimeLoc M v κ (primeRename M φ v z) := by
  let f : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map _ (MvPolynomial.rename φ).toRingHom (rename_allDenoms_le M φ)
  have he : f.comp (includePrimeLoc M v ι).toRingHom =
      (includePrimeLoc M v κ).toRingHom.comp (primeRename M φ v) := by
    apply IsLocalization.ringHom_ext (primeDenoms M v ι)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, f, primeRename, IsLocalization.map_eq]
  exact DFunLike.congr_fun he z

end RenameFrobeniusHelpers

private theorem rename_adamsEnvelope_mem {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (x : adamsEnvelope M K) :
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (rename_allDenoms_le M φ) x.val ∈ adamsEnvelope M L := by
  let f : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map _ (MvPolynomial.rename φ).toRingHom (rename_allDenoms_le M φ)
  let T : Subalgebra P[ι] (Localization (allDenoms M ι)) :=
    { (adamsEnvelope M L).toSubsemiring.comap f with
      algebraMap_mem' := fun p ↦ by
        change IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
          (rename_allDenoms_le M φ) (algebraMap P[ι] (Localization (allDenoms M ι)) p) ∈
            adamsEnvelope M L
        rw [IsLocalization.map_eq]
        exact (adamsEnvelope M L).algebraMap_mem _ }
  have hle : adamsEnvelope M K ≤ T := by
    rw [adamsEnvelope]
    apply Algebra.adjoin_le
    intro y hy
    obtain ⟨v, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    change IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (rename_allDenoms_le M φ) (includePrimeLoc M v ι z) ∈ adamsEnvelope M L
    rw [rename_includePrimeLoc]
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr
      ⟨v, _, primeRename_mem M φ hKL v hz, rfl⟩)
  exact hle x.property

private theorem adamsEnvelopeMap_commutes {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (s : S) :
    (⟨IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (rename_allDenoms_le M φ) (algebraMap S (adamsEnvelope M K) s).val,
      rename_adamsEnvelope_mem M φ hKL _⟩ : adamsEnvelope M L) =
      algebraMap S (adamsEnvelope M L) s := by
  apply Subtype.ext
  change IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (rename_allDenoms_le M φ)
      (algebraMap P[ι] (Localization (allDenoms M ι)) (MvPolynomial.C s)) =
    algebraMap P[κ] (Localization (allDenoms M κ)) (MvPolynomial.C s)
  rw [IsLocalization.map_eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_C]
private def adamsEnvelopeMap {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    adamsEnvelope M K →ₐ[S] adamsEnvelope M L where
  toFun x := ⟨_, rename_adamsEnvelope_mem M φ hKL x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' s := adamsEnvelopeMap_commutes M φ hKL s
section RenameOrderHelpers

private theorem adamsEnvelopeMap_algebraMap {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (p : P[ι]) :
    adamsEnvelopeMap M φ hKL (algebraMap P[ι] (adamsEnvelope M K) p) =
      algebraMap P[κ] (adamsEnvelope M L) (MvPolynomial.rename φ p) := by
  apply Subtype.ext
  exact IsLocalization.map_eq _ p

private theorem adamsEnvelopeMap_order_le {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    orderIdeal M K hh r ≤ (orderIdeal M L hh' r).comap (adamsEnvelopeMap M φ hKL).toRingHom := by
  let a := (MvPolynomial.rename (R := S) φ).restrictScalars (𝓞 H)
  have hq : K ^ r ≤ (L ^ r).comap a.toRingHom :=
    Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact pow_le_pow_left' hKL r)
  let q := Ideal.quotientMapₐ (L ^ r) a hq
  let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
  let li : Localization (allDenoms M ι) →+* TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H :=
    IsLocalization.lift (allDenoms_units_mod_pow M K hh r)
  let lk : Localization (allDenoms M κ) →+* TensorProduct (𝓞 H) (P[κ] ⧸ L ^ r) H :=
    IsLocalization.lift (allDenoms_units_mod_pow M L hh' r)
  let ren : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (rename_allDenoms_le M φ)
  have he : lk.comp ren = f.toRingHom.comp li := by
    apply IsLocalization.ringHom_ext (allDenoms M ι)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, li, lk, ren, IsLocalization.map_eq, IsLocalization.lift_eq]
    rfl
  intro x hx
  change li x.val = 0 at hx
  change (lk.comp ren) x.val = 0
  rw [he, RingHom.comp_apply, hx, map_zero]

end RenameOrderHelpers

private theorem adamsEnvelopeMap_hFactorial_le {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    (hFactorialSystem M K hh).level r ≤
      ((hFactorialSystem M L hh').level r).comap (adamsEnvelopeMap M φ hKL).toRingHom := by
  rw [hFactorialSystem_level, hFactorialSystem_level, ← Ideal.map_le_iff_le_comap,
    hFactorialFiltration, hFactorialFiltration, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  exact Ideal.mul_mono le_rfl (Ideal.map_le_iff_le_comap.mpr
    (adamsEnvelopeMap_order_le M φ hh hh' hKL r))
private theorem factorialCompletionRename_commutes {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (s : S) :
    (hFactorialSystem M K hh).map (hFactorialSystem M L hh')
        (adamsEnvelopeMap M φ hKL).toRingHom id monotone_id
        (adamsEnvelopeMap_hFactorial_le M φ hh hh' hKL)
        (algebraMap S (factorialCompletion M K hh) s) =
      algebraMap S (factorialCompletion M L hh') s := by
  rw [factorialCompletion_algebraMap, factorialCompletion_algebraMap, Masullo.System.map_of,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]

/-- Paper: Complete §§III.4.2.1–III.4.2.2, pp. 310–312. Induced `S`-algebra map `Ê(P, K) → Ê(P', L)`
from a variable reindexing `φ : ι → κ` carrying `K` into `L`. -/
def factorialCompletionRename {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    factorialCompletion M K hh →ₐ[S] factorialCompletion M L hh' where
  __ := (hFactorialSystem M K hh).map (hFactorialSystem M L hh')
    (adamsEnvelopeMap M φ hKL).toRingHom id monotone_id
    (adamsEnvelopeMap_hFactorial_le M φ hh hh' hKL)
  commutes' s := factorialCompletionRename_commutes M φ hh hh' hKL s

/-- Paper: Complete §§III.4.2.1–III.4.2.2, pp. 310–312. On polynomials,
`factorialCompletionRename` acts by `MvPolynomial.rename φ`. -/
theorem factorialCompletionRename_toFactorialCompletion {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (p : P[ι]) :
    factorialCompletionRename M φ hh hh' hKL
        (toFactorialCompletion M K hh (algebraMap P[ι] (adamsEnvelope M K) p)) =
      toFactorialCompletion M L hh'
        (algebraMap P[κ] (adamsEnvelope M L) (MvPolynomial.rename φ p)) := by
  rw [toFactorialCompletion_apply, toFactorialCompletion_apply]
  change (hFactorialSystem M K hh).map (hFactorialSystem M L hh')
      (adamsEnvelopeMap M φ hKL).toRingHom id monotone_id
      (adamsEnvelopeMap_hFactorial_le M φ hh hh' hKL) ((hFactorialSystem M K hh).of _) = _
  rw [Masullo.System.map_of, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, adamsEnvelopeMap_algebraMap]

section RenameFunctorHelpers

private theorem system_map_id_apply {A : Type*} [CommRing A] (D : Masullo.System A)
    (f : A →+* A) (hf : ∀ a, f a = a) (h : ∀ n, D.level n ≤ (D.level n).comap f)
    (x : D.limit) : D.map D f id monotone_id h x = x := by
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.quotientMap (D.level n) f (h n) (x.val n) = x.val n
  rw [← ha, Ideal.quotientMap_mk, hf]

private theorem system_map_comp_apply {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : Masullo.System A) (E : Masullo.System B) (G : Masullo.System C)
    (f : A →+* B) (g : B →+* C) (f' : A →+* C) (hf : ∀ a, f' a = g (f a))
    (hDE : ∀ n, D.level n ≤ (E.level n).comap f)
    (hEG : ∀ n, E.level n ≤ (G.level n).comap g)
    (hDG : ∀ n, D.level n ≤ (G.level n).comap f') (x : D.limit) :
    D.map G f' id monotone_id hDG x =
      E.map G g id monotone_id hEG (D.map E f id monotone_id hDE x) := by
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.quotientMap (G.level n) f' (hDG n) (x.val n) =
    Ideal.quotientMap (G.level n) g (hEG n) (Ideal.quotientMap (E.level n) f (hDE n) (x.val n))
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, hf]

private theorem adamsEnvelopeMap_id_apply {ι : Type} {K : Ideal P[ι]}
    (hKL : K.map (MvPolynomial.rename id).toRingHom ≤ K) (x : adamsEnvelope M K) :
    adamsEnvelopeMap M id hKL x = x := by
  apply Subtype.ext
  change IsLocalization.map (Localization (allDenoms M ι)) (MvPolynomial.rename (id : ι → ι)).toRingHom
    (rename_allDenoms_le M (id : ι → ι)) x.val = _
  have he : IsLocalization.map (Localization (allDenoms M ι)) (MvPolynomial.rename (id : ι → ι)).toRingHom
      (rename_allDenoms_le M (id : ι → ι)) = RingHom.id (Localization (allDenoms M ι)) := by
    apply IsLocalization.map_unique
    intro p
    simp only [RingHom.id_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_id_apply]
  rw [he, RingHom.id_apply]

private theorem adamsEnvelopeMap_comp_apply {ι κ μ : Type} {K : Ideal P[ι]} {L : Ideal P[κ]}
    {N : Ideal P[μ]} (φ : ι → κ) (ψ : κ → μ)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (hLN : L.map (MvPolynomial.rename ψ).toRingHom ≤ N)
    (hKN : K.map (MvPolynomial.rename (ψ ∘ φ)).toRingHom ≤ N) (x : adamsEnvelope M K) :
    adamsEnvelopeMap M (ψ ∘ φ) hKN x = adamsEnvelopeMap M ψ hLN (adamsEnvelopeMap M φ hKL x) := by
  apply Subtype.ext
  let f : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (rename_allDenoms_le M φ)
  let q : Localization (allDenoms M κ) →+* Localization (allDenoms M μ) :=
    IsLocalization.map (Localization (allDenoms M μ)) (MvPolynomial.rename ψ).toRingHom
      (rename_allDenoms_le M ψ)
  change IsLocalization.map (Localization (allDenoms M μ)) (MvPolynomial.rename (ψ ∘ φ)).toRingHom
    (rename_allDenoms_le M (ψ ∘ φ)) x.val = (q.comp f) x.val
  apply RingHom.congr_fun
  apply IsLocalization.map_unique
  intro p
  simp only [RingHom.comp_apply, f, q, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.rename_rename]

end RenameFunctorHelpers

/-- Functoriality of `factorialCompletionRename` on the identity reindexing. -/
theorem factorialCompletionRename_id {ι : Type} {K : Ideal P[ι]}
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (hKL : K.map (MvPolynomial.rename id).toRingHom ≤ K) :
    factorialCompletionRename M id hh hh hKL = AlgHom.id S (factorialCompletion M K hh) := by
  apply AlgHom.ext
  intro x
  exact system_map_id_apply (hFactorialSystem M K hh) _
    (adamsEnvelopeMap_id_apply M hKL) _ x

/-- Functoriality of `factorialCompletionRename` on composite reindexings. -/
theorem factorialCompletionRename_comp {ι κ μ : Type} {K : Ideal P[ι]} {L : Ideal P[κ]}
    {N : Ideal P[μ]} (φ : ι → κ) (ψ : κ → μ) (hhK : MvPolynomial.C PowerSeries.X ∈ K)
    (hhL : MvPolynomial.C PowerSeries.X ∈ L) (hhN : MvPolynomial.C PowerSeries.X ∈ N)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (hLN : L.map (MvPolynomial.rename ψ).toRingHom ≤ N)
    (hKN : K.map (MvPolynomial.rename (ψ ∘ φ)).toRingHom ≤ N) :
    factorialCompletionRename M (ψ ∘ φ) hhK hhN hKN =
      (factorialCompletionRename M ψ hhL hhN hLN).comp
        (factorialCompletionRename M φ hhK hhL hKL) := by
  apply AlgHom.ext
  intro x
  exact system_map_comp_apply (hFactorialSystem M K hhK) (hFactorialSystem M L hhL)
    (hFactorialSystem M N hhN) _ _ _ (adamsEnvelopeMap_comp_apply M φ ψ hKL hLN hKN) _ _ _ x

private theorem specialFibreEnvelopeMap_kills_h {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (x : adamsEnvelope M K)
    (hx : x ∈ Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) :
    ((toSpecialFibreEnvelope M L).comp (adamsEnvelopeMap M φ hKL).toRingHom) x = 0 := by
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  have hz : toSpecialFibreEnvelope M L (algebraMap S (adamsEnvelope M L) PowerSeries.X) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_mul, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, hz, zero_mul]
private theorem specialFibreEnvelopeMap_commutes {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (b : 𝓞 H) :
    Ideal.Quotient.lift (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
        ((toSpecialFibreEnvelope M L).comp (adamsEnvelopeMap M φ hKL).toRingHom)
        (specialFibreEnvelopeMap_kills_h M φ hKL) (algebraMap (𝓞 H) (specialFibreEnvelope M K) b) =
      algebraMap (𝓞 H) (specialFibreEnvelope M L) b := by
  let B := 𝓞 H
  let f := adamsEnvelopeMap M φ hKL
  change toSpecialFibreEnvelope M L (f (algebraMap B (adamsEnvelope M K) b)) =
    toSpecialFibreEnvelope M L (algebraMap B (adamsEnvelope M L) b)
  rw [IsScalarTower.algebraMap_apply B S (adamsEnvelope M K),
    IsScalarTower.algebraMap_apply B S (adamsEnvelope M L), AlgHom.commutes]
private def specialFibreEnvelopeMap {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    specialFibreEnvelope M K →ₐ[𝓞 H] specialFibreEnvelope M L where
  __ := Ideal.Quotient.lift (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
    ((toSpecialFibreEnvelope M L).comp (adamsEnvelopeMap M φ hKL).toRingHom)
    (specialFibreEnvelopeMap_kills_h M φ hKL)
  commutes' b := specialFibreEnvelopeMap_commutes M φ hKL b
section RenameSpecialOrderHelpers

private theorem specialFibreEnvelopeMap_toSpecialFibreEnvelope {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (x : adamsEnvelope M K) :
    specialFibreEnvelopeMap M φ hKL (toSpecialFibreEnvelope M K x) =
      toSpecialFibreEnvelope M L (adamsEnvelopeMap M φ hKL x) := rfl

private theorem specialFibreEnvelopeMap_order_le {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (r : ℕ) :
    specialOrderIdeal M K r ≤ (specialOrderIdeal M L r).comap
      (specialFibreEnvelopeMap M φ hKL).toRingHom := by
  let a := (MvPolynomial.rename (R := S) φ).restrictScalars (𝓞 H)
  let I : Ideal P[ι] := Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])}
  let J : Ideal P[κ] := Ideal.span {(MvPolynomial.C PowerSeries.X : P[κ])}
  have hIJ : I ≤ J.comap a.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    change MvPolynomial.rename φ (MvPolynomial.C PowerSeries.X) ∈ J
    rw [MvPolynomial.rename_C]
    exact Ideal.mem_span_singleton_self _
  let q : specialFibrePoly H ι →ₐ[𝓞 H] specialFibrePoly H κ := Ideal.quotientMapₐ J a hIJ
  let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
  let li : Localization (allDenoms M ι) →+* TensorProduct (𝓞 H) (specialFibrePoly H ι) H :=
    IsLocalization.lift (allDenoms_units_specialRat M ι)
  let lk : Localization (allDenoms M κ) →+* TensorProduct (𝓞 H) (specialFibrePoly H κ) H :=
    IsLocalization.lift (allDenoms_units_specialRat M κ)
  let ren : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (rename_allDenoms_le M φ)
  have he : lk.comp ren = f.toRingHom.comp li := by
    apply IsLocalization.ringHom_ext (allDenoms M ι)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, li, lk, ren, IsLocalization.map_eq, IsLocalization.lift_eq]
    rfl
  have hq : q.toRingHom.comp (toSpecialFibrePoly H ι) =
      (toSpecialFibrePoly H κ).comp (MvPolynomial.rename φ).toRingHom :=
    RingHom.ext (fun _ ↦ rfl)
  have hK : (specialFibreIdeal K).map q.toRingHom ≤ specialFibreIdeal L := by
    rw [specialFibreIdeal, specialFibreIdeal, Ideal.map_map, hq, ← Ideal.map_map]
    exact Ideal.map_mono hKL
  have hK' : (specialFibreIdeal K ^ r).map q.toRingHom ≤ specialFibreIdeal L ^ r := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' hK r
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span
    {algebraMap S (adamsEnvelope M K) PowerSeries.X}) x
  let lι : specialFibrePoly H ι →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H :=
    Algebra.TensorProduct.includeLeft
  let lκ : specialFibrePoly H κ →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H κ) H :=
    Algebra.TensorProduct.includeLeft
  change li y.val ∈ (specialFibreIdeal K ^ r).map lι.toRingHom at hx
  change (lk.comp ren) y.val ∈ (specialFibreIdeal L ^ r).map lκ.toRingHom
  rw [he, RingHom.comp_apply]
  have hf : f.toRingHom.comp lι.toRingHom = lκ.toRingHom.comp q.toRingHom := by
    exact congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_comp_includeLeft q (AlgHom.id (𝓞 H) H))
  have hmap : ((specialFibreIdeal K ^ r).map lι.toRingHom).map f.toRingHom ≤
      (specialFibreIdeal L ^ r).map lκ.toRingHom := by
    rw [Ideal.map_map, hf, ← Ideal.map_map]
    exact Ideal.map_mono hK'
  exact hmap (Ideal.mem_map_of_mem f.toRingHom hx)

end RenameSpecialOrderHelpers

private theorem specialFibreEnvelopeMap_level_le {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    (specialFactorialSystem M K).level r ≤
      ((specialFactorialSystem M L).level r).comap (specialFibreEnvelopeMap M φ hKL).toRingHom := by
  rw [specialFactorialSystem_level, specialFactorialSystem_level, ← Ideal.map_le_iff_le_comap,
    Ideal.map_mul, Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  exact Ideal.mul_mono le_rfl (Ideal.map_le_iff_le_comap.mpr
    (specialFibreEnvelopeMap_order_le M φ hKL r))
private theorem specialFactorialCompletionRename_commutes {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (b : 𝓞 H) :
    (specialFactorialSystem M K).map (specialFactorialSystem M L)
        (specialFibreEnvelopeMap M φ hKL).toRingHom id monotone_id
        (specialFibreEnvelopeMap_level_le M φ hKL)
        (algebraMap (𝓞 H) (specialFactorialCompletion M K) b) =
      algebraMap (𝓞 H) (specialFactorialCompletion M L) b := by
  rw [specialFactorialCompletion_algebraMap, specialFactorialCompletion_algebraMap,
    Masullo.System.map_of, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]

/-- Paper: Complete §§III.4.2.1–III.4.2.2, pp. 311–312. Induced `B`-algebra map on special-fibre
factorial completions from a variable reindexing `φ : ι → κ` carrying `K` into `L`. -/
def specialFactorialCompletionRename {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    specialFactorialCompletion M K →ₐ[𝓞 H] specialFactorialCompletion M L where
  __ := (specialFactorialSystem M K).map (specialFactorialSystem M L)
    (specialFibreEnvelopeMap M φ hKL).toRingHom id monotone_id
    (specialFibreEnvelopeMap_level_le M φ hKL)
  commutes' b := specialFactorialCompletionRename_commutes M φ hKL b

/-- Paper: Complete §§III.4.2.1–III.4.2.2, pp. 311–312. On polynomials,
`specialFactorialCompletionRename` acts by `MvPolynomial.rename φ`. -/
theorem specialFactorialCompletionRename_toSpecialFactorialCompletion {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (p : P[ι]) :
    specialFactorialCompletionRename M φ hKL
        (toSpecialFactorialCompletion M K
          (toSpecialFibreEnvelope M K (algebraMap P[ι] (adamsEnvelope M K) p))) =
      toSpecialFactorialCompletion M L
        (toSpecialFibreEnvelope M L
          (algebraMap P[κ] (adamsEnvelope M L) (MvPolynomial.rename φ p))) := by
  rw [toSpecialFactorialCompletion_apply, toSpecialFactorialCompletion_apply]
  change (specialFactorialSystem M K).map (specialFactorialSystem M L)
      (specialFibreEnvelopeMap M φ hKL).toRingHom id monotone_id
      (specialFibreEnvelopeMap_level_le M φ hKL) ((specialFactorialSystem M K).of _) = _
  rw [Masullo.System.map_of, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, specialFibreEnvelopeMap_toSpecialFibreEnvelope,
    adamsEnvelopeMap_algebraMap]

/-- Functoriality of `specialFactorialCompletionRename` on the identity reindexing. -/
theorem specialFactorialCompletionRename_id {ι : Type} {K : Ideal P[ι]}
    (hKL : K.map (MvPolynomial.rename id).toRingHom ≤ K) :
    specialFactorialCompletionRename M id hKL = AlgHom.id (𝓞 H) (specialFactorialCompletion M K) := by
  apply AlgHom.ext
  intro x
  apply system_map_id_apply
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) y
  change specialFibreEnvelopeMap M id hKL (toSpecialFibreEnvelope M K a) =
    toSpecialFibreEnvelope M K a
  rw [specialFibreEnvelopeMap_toSpecialFibreEnvelope, adamsEnvelopeMap_id_apply]

/-- Functoriality of `specialFactorialCompletionRename` on composite reindexings. -/
theorem specialFactorialCompletionRename_comp {ι κ μ : Type} {K : Ideal P[ι]} {L : Ideal P[κ]}
    {N : Ideal P[μ]} (φ : ι → κ) (ψ : κ → μ)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (hLN : L.map (MvPolynomial.rename ψ).toRingHom ≤ N)
    (hKN : K.map (MvPolynomial.rename (ψ ∘ φ)).toRingHom ≤ N) :
    specialFactorialCompletionRename M (ψ ∘ φ) hKN =
      (specialFactorialCompletionRename M ψ hLN).comp
        (specialFactorialCompletionRename M φ hKL) := by
  apply AlgHom.ext
  intro x
  apply system_map_comp_apply
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) y
  change specialFibreEnvelopeMap M (ψ ∘ φ) hKN (toSpecialFibreEnvelope M K a) =
    specialFibreEnvelopeMap M ψ hLN (specialFibreEnvelopeMap M φ hKL (toSpecialFibreEnvelope M K a))
  rw [specialFibreEnvelopeMap_toSpecialFibreEnvelope, specialFibreEnvelopeMap_toSpecialFibreEnvelope,
    specialFibreEnvelopeMap_toSpecialFibreEnvelope, adamsEnvelopeMap_comp_apply]

/-- Paper: Complete §§III.4.2.1–III.4.2.2, pp. 311–313. A reindexing of
special-fibre completions is the levelwise map of the special-fibre envelopes,
whose action on polynomials is ordinary variable reindexing. -/
theorem specialFactorialCompletionRename_map_spec {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    ∃ (ψ : specialFibreEnvelope M K →ₐ[𝓞 H] specialFibreEnvelope M L)
      (hle : ∀ r, (specialFactorialSystem M K).level r ≤
        ((specialFactorialSystem M L).level r).comap ψ.toRingHom),
      (∀ p : P[ι], ψ (polyToSpecialFibreEnvelope M K (toSpecialFibrePoly H ι p)) =
        polyToSpecialFibreEnvelope M L (toSpecialFibrePoly H κ (MvPolynomial.rename φ p))) ∧
      (specialFactorialCompletionRename M φ hKL).toRingHom =
        (specialFactorialSystem M K).map (specialFactorialSystem M L) ψ.toRingHom id monotone_id hle := by
  refine ⟨specialFibreEnvelopeMap M φ hKL, specialFibreEnvelopeMap_level_le M φ hKL, ?_, rfl⟩
  intro p
  rw [show polyToSpecialFibreEnvelope M K (toSpecialFibrePoly H ι p) =
    toSpecialFibreEnvelope M K (algebraMap P[ι] (adamsEnvelope M K) p) from
      RingHom.congr_fun (polyToSpecialFibreEnvelope_comp M K) p,
    specialFibreEnvelopeMap_toSpecialFibreEnvelope, adamsEnvelopeMap_algebraMap]
  exact (RingHom.congr_fun (polyToSpecialFibreEnvelope_comp M L) (MvPolynomial.rename φ p)).symm

/-- Paper: Complete §§III.4.2.1–III.4.2.2, pp. 310–312. The substitution of completed
Adams envelopes commutes with every quotient projection. The envelope map `ρ` is characterized
by the corresponding substitution of the ambient localizations. -/
theorem factorialCompletionRename_projection {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (ρ : adamsEnvelope M K →ₐ[S] adamsEnvelope M L)
    (hd : allDenoms M ι ≤ (allDenoms M κ).comap (MvPolynomial.rename φ).toRingHom)
    (hval : ∀ y : adamsEnvelope M K,
      (ρ y).val = IsLocalization.map _ (MvPolynomial.rename φ).toRingHom hd y.val)
    (hG : ∀ n, (hFactorialSystem M K hh).level n ≤
      ((hFactorialSystem M L hh').level n).comap ρ.toRingHom)
    (x : factorialCompletion M K hh) (n : ℕ) :
    (factorialCompletionRename M φ hh hh' hKL x).val n =
      Ideal.quotientMap ((hFactorialSystem M L hh').level n) ρ.toRingHom (hG n) (x.val n) := by
  have he : ρ = adamsEnvelopeMap M φ hKL := by
    apply AlgHom.ext
    intro y
    exact Subtype.ext (hval y)
  subst ρ
  rfl

/-- Paper: Complete Theorem III.4.2.2.1, pp. 312–313. On compatible families,
reindexing commutes with reduction to the special fibre in each coordinate. -/
theorem factorialCompletionRename_reduce_spec {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (hh' : MvPolynomial.C PowerSeries.X ∈ L) (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (hK : ∀ n, (hFactorialSystem M K hh).level n ≤
      ((specialFactorialSystem M K).level n).comap (toSpecialFibreEnvelope M K))
    (hL : ∀ n, (hFactorialSystem M L hh').level n ≤
      ((specialFactorialSystem M L).level n).comap (toSpecialFibreEnvelope M L))
    (x : factorialCompletion M K hh) :
    (hFactorialSystem M L hh').map (specialFactorialSystem M L) (toSpecialFibreEnvelope M L)
      id monotone_id hL (factorialCompletionRename M φ hh hh' hKL x) =
    specialFactorialCompletionRename M φ hKL
      ((hFactorialSystem M K hh).map (specialFactorialSystem M K) (toSpecialFibreEnvelope M K)
        id monotone_id hK x) := by
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ _ (hL n)
      (Ideal.quotientMap _ _ (adamsEnvelopeMap_hFactorial_le M φ hh hh' hKL n) (x.val n)) =
    Ideal.quotientMap _ _ (specialFibreEnvelopeMap_level_le M φ hKL n)
      (Ideal.quotientMap _ _ (hK n) (x.val n))
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  rfl

/-- Paper: Complete §§III.4.2.1–III.4.2.2, pp. 310–312. Reindexing a factorial
completion applies the localized polynomial reindexing at each quotient level. -/
theorem factorialCompletionRename_map_spec {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (hh' : MvPolynomial.C PowerSeries.X ∈ L) (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    ∃ (ρ : adamsEnvelope M K →ₐ[S] adamsEnvelope M L)
      (hle : ∀ n, (hFactorialSystem M K hh).level n ≤
        ((hFactorialSystem M L hh').level n).comap ρ.toRingHom)
      (hd : allDenoms M ι ≤ (allDenoms M κ).comap (MvPolynomial.rename φ).toRingHom),
      (∀ x, (ρ x).val = IsLocalization.map _ (MvPolynomial.rename φ).toRingHom hd x.val) ∧
      (factorialCompletionRename M φ hh hh' hKL).toRingHom =
        (hFactorialSystem M K hh).map (hFactorialSystem M L hh') ρ.toRingHom id monotone_id hle :=
  ⟨adamsEnvelopeMap M φ hKL, adamsEnvelopeMap_hFactorial_le M φ hh hh' hKL,
    rename_allDenoms_le M φ, fun _ ↦ rfl, rfl⟩

end RenameFunctoriality

end FactorialFiltration

end Masullo.ADIII
