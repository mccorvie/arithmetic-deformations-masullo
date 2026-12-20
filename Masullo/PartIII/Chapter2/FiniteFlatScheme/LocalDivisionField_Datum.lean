module

public import Masullo.PartIII.Chapter2.GaloisRealization.OrbitFields

/-! Complete, Part III, Chapter 2, §6.1, p. 273. The local Artin map and relative
Lubin–Tate datum used in the division-field calculation. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

universe uF uH

section LocalArtin

variable {F : Type uF} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {Ω : Type*} [Field Ω] [Algebra (v.adicCompletion F) Ω]

local notation "Kv" => v.adicCompletion F

/-- Paper: Complete §III.2.6.2. y ∈ Ω is integral over 𝒪_K. -/
@[expose] def IsLocalIntegral (y : Ω) : Prop :=
  ((algebraMap Kv Ω).comp (v.adicCompletionIntegers F).subtype).IsIntegralElem y

/-- Paper: Complete §III.2.6.2. y lies in the maximal ideal of the integral closure of 𝒪_K in Ω: it
is integral over 𝒪_K and has no inverse integral over 𝒪_K. -/
@[expose] def IsLocalNonunit (y : Ω) : Prop :=
  IsLocalIntegral v y ∧ ∀ t : Ω, t * y = 1 → ¬ IsLocalIntegral v t

/-- Paper: Complete §III.2.6.2. σ ∈ Gal(Ω/K) acts on the residue field of the integral closure of
𝒪_K as the n-th power of arithmetic Frobenius x ↦ x^q, q = #(𝒪_K/𝔭): for n ≥ 0,
σ(y) ≡ y^{q^n}, and for n < 0, y ≡ σ(y)^{q^{-n}}, modulo the maximal ideal. -/
@[expose] def IsResidueFrobeniusPower (σ : Ω ≃ₐ[Kv] Ω) (n : ℤ) : Prop :=
  ∀ y : Ω, IsLocalIntegral v y →
    IsLocalNonunit v (if 0 ≤ n then σ y - y ^ (v.asIdeal.absNorm ^ n.toNat)
      else y - σ y ^ (v.asIdeal.absNorm ^ (-n).toNat))

/-- Paper: Complete §III.2.6.2. Sanity check: the identity acts as the zeroth power of Frobenius. -/
theorem isResidueFrobeniusPower_one_zero : IsResidueFrobeniusPower v (1 : Ω ≃ₐ[Kv] Ω) 0 := by
  intro y _
  simp only [le_refl, ↓reduceIte, Int.toNat_zero, pow_zero, pow_one, AlgEquiv.one_apply, sub_self]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · exact ⟨Polynomial.X, Polynomial.monic_X, by simp only [Polynomial.eval₂_X]⟩
  · simp only [mul_zero, zero_ne_one] at ht

/-- Paper: Complete §III.2.6.1 (III.2.6.1.3) and §III.2.6.2, p. 273 (local reciprocity rec_K). A local Artin map for K:
for every x ∈ K^× a lift rec(x) ∈ Gal(Ω/K) of the reciprocity symbol, such that
(i) at every uniformizer π, rec(π) acts on the residue field as arithmetic Frobenius;
(ii) on every finite abelian subextension E/K, x ↦ rec(x)|_E is multiplicative and kills the
norms N_{E/K}(E^×). These conditions determine every restriction rec(x)|_E. -/
@[expose] def IsLocalArtinMap (rec : Kvˣ → (Ω ≃ₐ[Kv] Ω)) : Prop :=
  (∀ π : Kvˣ, adicOrd v (π : Kv) = 1 → IsResidueFrobeniusPower v (rec π) 1) ∧
  ∀ E : IntermediateField Kv Ω, FiniteDimensional Kv E → IsAbelianGalois Kv E →
    (∀ (x y : Kvˣ), ∀ z ∈ E, rec (x * y) z = rec x (rec y z)) ∧
    ∀ (y : E) (hy : Algebra.norm Kv y ≠ 0), ∀ z ∈ E, rec (Units.mk0 _ hy) z = z

end LocalArtin

section RelativeLubinTate

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]

local notation "Kv" => HeightOneSpectrum.adicCompletion F
local notation "Lw" => HeightOneSpectrum.adicCompletion H
local notation "Ov" => HeightOneSpectrum.adicCompletionIntegers F
local notation "Rw" => HeightOneSpectrum.adicCompletionIntegers H

/-- Paper: Complete §III.2.6.1, (III.2.6.1.3), p. 273 (the relative Lubin–Tate input, cited there as
[12, Proposition IX.3]; de Shalit [9] is cited for the construction in §1).
An abstract relative Lubin–Tate datum over a finite unramified extension L = H_w of K = F_v
(de Shalit, Relative Lubin–Tate groups, Proc. Amer. Math. Soc. 95 (1985), 1–4): an algebra
structure K → L extending an unramified inclusion 𝒪_K → 𝒪_L, a lift τ ∈ Aut(𝒪_L/𝒪_K) of
arithmetic residue Frobenius, a formal 𝒪_K-module G over 𝒪_L, and a relative Frobenius
homomorphism φ : G → G^τ with φ ≡ X^q mod 𝔪_L (q = #(𝒪_K/𝔭)), intertwining the 𝒪_K-action,
whose linear coefficient π = φ'(0) is a uniformizer of L with N_{L/K}(π) = ξ.
It mentions none of the global objects of the paper. -/
structure RelativeLubinTateDatum (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [Algebra (Kv v) (Lw w)] [Algebra (Ov v) (Rw w)] where
  finite : FiniteDimensional (Kv v) (Lw w)
  compat : ∀ a : Ov v, algebraMap (Kv v) (Lw w) (a : Kv v) = (algebraMap (Ov v) (Rw w) a : Lw w)
  unramified : (IsLocalRing.maximalIdeal (Ov v)).map (algebraMap (Ov v) (Rw w)) =
    IsLocalRing.maximalIdeal (Rw w)
  tau : Rw w ≃+* Rw w
  tau_fix : ∀ a : Ov v, tau (algebraMap (Ov v) (Rw w) a) = algebraMap (Ov v) (Rw w) a
  tau_frob : ∀ x : Rw w,
    IsLocalRing.residue (Rw w) (tau x) = IsLocalRing.residue (Rw w) x ^ v.asIdeal.absNorm
  law : FormalGroup (Rw w)
  action : TauCeti.FormalModule (Ov v) law
  frobHom : TauCeti.FormalGroupHom law (law.map tau.toRingHom)
  frob_ord : adicOrd w ((PowerSeries.coeff 1 frobHom.toPowerSeries : Rw w) : Lw w) = 1
  frob_reduction : frobHom.toPowerSeries.map (IsLocalRing.residue (Rw w)) =
    PowerSeries.X ^ v.asIdeal.absNorm
  frob_intertwine : ∀ a : Ov v,
    frobHom.toPowerSeries.subst (action.act a).toPowerSeries =
      ((action.act a).toPowerSeries.map tau.toRingHom).subst frobHom.toPowerSeries
  xi : (Kv v)ˣ
  xi_norm : (xi : Kv v) =
    Algebra.norm (Kv v) ((PowerSeries.coeff 1 frobHom.toPowerSeries : Rw w) : Lw w)

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable [Algebra (v.adicCompletion F) (w.adicCompletion H)]
  [Algebra (v.adicCompletionIntegers F) (w.adicCompletionIntegers H)]

/-- Paper: Complete §III.2.6.1, (III.2.6.1.2), p. 273 (abstract form). The n-fold relative Frobenius
φ^{(n)} = φ^{τ^{n-1}} ∘ ⋯ ∘ φ^τ ∘ φ : G → G^{τ^n}, whose kernel is the 𝔭^n-division group;
for n = f it is the endomorphism [ξ]. -/
@[expose] def RelativeLubinTateDatum.iterate (D : RelativeLubinTateDatum v w) :
    ℕ → PowerSeries (Rw w)
  | 0 => PowerSeries.X
  | n + 1 => ((D.iterate n).map D.tau.toRingHom).subst D.frobHom.toPowerSeries

/-- Paper: Complete §III.2.6.1. φ^{(0)} = X. -/
theorem RelativeLubinTateDatum.iterate_zero (D : RelativeLubinTateDatum v w) :
    D.iterate 0 = PowerSeries.X :=
  rfl

/-- Paper: Complete §III.2.6.1. φ^{(n+1)} = (φ^{(n)})^τ ∘ φ. -/
theorem RelativeLubinTateDatum.iterate_succ (D : RelativeLubinTateDatum v w) (n : ℕ) :
    D.iterate (n + 1) = ((D.iterate n).map D.tau.toRingHom).subst D.frobHom.toPowerSeries :=
  rfl

end RelativeLubinTate

end Masullo.ADIII
