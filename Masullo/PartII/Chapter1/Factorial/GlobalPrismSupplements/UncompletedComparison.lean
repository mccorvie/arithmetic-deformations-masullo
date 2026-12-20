module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedFibre
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Witnesses

import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FactorialLimit.Kernel
import Mathlib.RingTheory.Localization.BaseChange
import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.SmoothFlat
import TauCeti.RingTheory.Flat.NonZeroDivisors

/-! Complete, Part II, Chapter 1.

Theorem II.1.5.3.2, p. 154 (`2:thm:diag-fibre`, AD-IV 3.2.3): reduction of the completed diagonal
envelope, over the unified uncompleted base `Masullo.ADIV.AllOrders.Prism` and `Normalized`. No
`I`-adic completeness of the base is assumed. Both Adams algebras are covered at once through
`ch : Choice`, `.primePower` being `F` and `.all` being `F⁺`.

For a normalized `I`-crystalline global prism and a smooth presentation `U`, write
`D(P, K) = lim_r F/G_r` for the `h`-factorial completion (`(U.system N ch).limit`) and
`𝒟 = lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})` for the factorial completion of the ordinary divided power
envelope (`U.pdLevels.limit`). The theorem says

```
D(P, K) ⊗ᴸ_A A₀ ≃ 𝒟,   concentrated in degree 0,   naturally in the presentation.
```

The proof follows the paper. Taking `s = 1` in Proposition II.1.5.3.1 reduces the limit term by
term (`Presentation.fac_reductionEquiv`, `fac_reductionDerived`). The reduction `ρ : F → D_{K₀}(P₀)`
of Lemma II.1.3.3.1 identifies `F/(G_r + IF)` with `D_{K₀}(P₀)/ρ(G_r)`
(`Reduction.reduced_level_eq`), and Theorem II.1.4.3.2 gives cofinality of `ρ(G_r)` with
`r! 𝒥^{[r]}` (`Reduction.imageSystem_cofinal`).

The reduction `ρ` is an explicit argument. Every `ρ`-version below depends only on the standard
axioms and on no existence statement; the clauses `c1`, `c2` and the existential forms use
`Presentation.exists_reduction`, the single upstream existence input of Lemma II.1.3.3.1. Since a
reduction is unique (`Reduction.eq`), the comparison does not depend on the choice of `ρ`.

| clause | content | Lean |
| --- | --- | --- |
| c1 | derived and ordinary reduction for `F` | `diagComparison_c1`, `Reduction.diagComparison` |
| c2 | the same for `F⁺` | `diagComparison_c2`, `Reduction.diagComparison` |
| c3 | naturality in the presentation | `diagComparison_c3`, `Substitution.derivedComparison_natural` |
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti CategoryTheory CategoryTheory.Limits Crystalline
open scoped TensorProduct Pointwise
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Towers

/-- An isomorphism at each quotient induces an isomorphism on compatible families. -/
private theorem p28ii1532_limit_bijective {R S : Type*} [CommRing R] [CommRing S]
    (B : Masullo.System R) (H : Masullo.System S) (ρ : R →+* S)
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

/-- Cofinal indices can be chosen increasing. -/
private theorem p28ii1532_exists_order {R : Type*} [CommRing R] (H J : Masullo.System R)
    (hJH : ∀ n, ∃ s, n ≤ s ∧ J.level s ≤ H.level n) :
    ∃ v : ℕ → ℕ, Monotone v ∧ (∀ n, n ≤ v n) ∧ ∀ n, J.level (v n) ≤ H.level n := by
  choose f hf1 hf2 using hJH
  refine ⟨fun n => (Finset.range (n + 1)).sup f, ?_, ?_, ?_⟩
  · intro a b hab
    exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hab))
  · intro n
    exact (hf1 n).trans (Finset.le_sup (f := f) (Finset.self_mem_range_succ n))
  · intro n
    exact (J.anti (Finset.le_sup (f := f) (Finset.self_mem_range_succ n))).trans (hf2 n)

/-- Mutually cofinal towers have the same limit, through the identity map of the ring. -/
private theorem p28ii1532_map_bijective {R : Type*} [CommRing R] (H J : Masullo.System R)
    (hHJ : ∀ n, H.level n ≤ J.level n)
    (hJH : ∀ n, ∃ s, n ≤ s ∧ J.level s ≤ H.level n) :
    Function.Bijective (H.map J (RingHom.id R) id monotone_id (fun n => hHJ n)) := by
  obtain ⟨v, hv, hn, hk⟩ := p28ii1532_exists_order H J hJH
  exact (H.cofinal J id v monotone_id hv hHJ hk (fun _ => le_rfl) hn).bijective

end Towers

section Comparison

variable {A : Type u} [CommRing A] {G : Prism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u}
variable (U : Presentation G R σ) (N : Normalized G) (ch : Choice)
local notation "F" => adams N σ ch U.K

section Colon

/-- The smooth special fibre has local flat coordinates at the equations. -/
private theorem p28ii1532_coordinates {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {σ R : Type u} [Finite σ] [CommRing R] (k : K →+* R) (hk : k.Smooth) (x : σ → R)
    (hsur : Function.Surjective (MvPolynomial.eval₂Hom k x)) :
    HasLocalFlatCoordinates (A := K) (RingHom.ker (MvPolynomial.eval₂Hom k x)) := by
  let := k.toAlgebra
  let e := (Ideal.quotEquivOfEq hK).trans (RingEquiv.quotientBot K)
  let := (k.comp e.toRingHom).toAlgebra
  let : IsScalarTower K (K ⧸ K.ideal) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth (K ⧸ K.ideal) R := (RingHom.Smooth.of_bijective e.bijective).comp hk
  let ev : MvPolynomial σ K →ₐ[K] R := MvPolynomial.aeval x
  exact hasLocalFlatCoordinates_ker_of_smooth (A := K) ev hsur

/-- On coordinate opens use flatness. On the complementary opens the divided
power identity makes each positive integer a unit. -/
private theorem p28ii1532_pd_regular {K : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    [Algebra K B] {J : Ideal B} {hJ : K.ideal.map (algebraMap K B) ≤ J}
    (D : DividedPowerEnvelope K (algebraMap K B) J hJ)
    (hc : HasLocalFlatCoordinates (A := K) J) (hf : Module.Flat ℤ K)
    (n : ℕ) (hn : 0 < n) : IsRegular (n : D.object) := by
  apply isLeftRegular_iff_isRegular.mp
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro z hz
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem (⊥ : Ideal D.object)
    (D.algebraMap.toRingHom '' (flatCoordinateElements (A := K) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top])
  rintro ⟨_, b, hb, rfl⟩
  rcases hb with ⟨c, t, ht, hj⟩ | hb
  · let B' := Localization.Away b
    let D' := dividedPowerEnvelope K (algebraMap K B') (J.map (algebraMap B B'))
      (map_algebraMap_localization_le hJ b)
    let : Algebra D.object D'.object := (envelopeMapOfAlgebra le_rfl D D').toRingHom.toAlgebra
    have := isLocalization_away_envelopeMapOfAlgebra b rfl D D'
    obtain ⟨ht', hr⟩ := exists_ulift_coordinates t ht
    have hflat := flat_structureMap_of_coordinates (t ∘ ULift.down) ht' (by rwa [hr]) D'
    have hf' : (D'.structureMap.toRingHom.comp (algebraMap ℤ K)).Flat :=
      RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr hf) hflat
    have hreg := RingHom.Flat.map_mem_nonZeroDivisors hf'
      (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne' : (n : ℤ) ≠ 0))
    rw [map_natCast, ← isRegular_iff_mem_nonZeroDivisors] at hreg
    have he := congrArg (algebraMap D.object D'.object) hz
    rw [map_mul, map_natCast, map_zero] at he
    have hzero := (isLeftRegular_iff_right_eq_zero_of_mul.mp hreg.left) _ he
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (D.algebraMap.toRingHom b)) D'.object z).mp hzero
    exact ⟨m, hm⟩
  · have hmem := D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hb)
    have hd : (n : D.object) ∣ D.algebraMap.toRingHom b ^ n := by
      rw [← D.object.dividedPowers.factorial_mul_dpow_eq_pow hmem]
      exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (Nat.dvd_factorial hn le_rfl)) _
    obtain ⟨y, hy⟩ := hd
    exact ⟨n, show D.algebraMap.toRingHom b ^ n * z = 0 by
      rw [hy, mul_comm (n : D.object) y, mul_assoc, hz, mul_zero]⟩

include N in
private theorem p28ii1532_special_regular (n : ℕ) (hn : 0 < n) :
    IsRegular (n : U.pdEnvelope.object) := by
  have := U.finite
  have hs : Function.Surjective U.baseEval := fun y =>
    (Algebra.adjoin_range_eq_range_aeval (A ⧸ G.I) U.gen ▸ U.adjoin ▸
      Algebra.mem_top : y ∈ (MvPolynomial.aeval (R := A ⧸ G.I) U.gen).range)
  have hk : (algebraMap (A ⧸ G.I) R).Smooth := RingHom.smooth_algebraMap.mpr U.smooth
  have hc := p28ii1532_coordinates (K := botDPRing (A ⧸ G.I)) rfl
    (algebraMap (A ⧸ G.I) R) hk U.gen hs
  exact p28ii1532_pd_regular (K := botDPRing (A ⧸ G.I))
    (B := MvPolynomial σ (botDPRing (A ⧸ G.I))) U.pdEnvelope hc N.flat n hn

private theorem p28ii1532_weight_regular (ρ : U.Reduction N ch) (r : ℕ) :
    IsRegular (ρ.hom (algebraMap A F (N.b r))) := by
  let f := ρ.hom.comp (algebraMap A F)
  let g := Ideal.Quotient.lift G.I f fun a ha =>
    RingHom.mem_ker.mp (ρ.ker.ge (Ideal.mem_map_of_mem _ ha))
  suffices IsRegular (g (Ideal.Quotient.mk G.I (MixedOrders.weight N.d r))) from this
  rw [MixedOrders.weight_residue N.residue_mixed, MixedOrders.primeWeight, map_prod, map_prod]
  refine IsRegular.prod fun i hi => ?_
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff i).mp (Finset.mem_filter.mp hi).2
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [map_pow, N.residue_primePow ⟨p, hp⟩ a, map_pow, map_natCast]
  exact (p28ii1532_special_regular U N p hp.pos).pow _

/-- Clearing positive integer denominators tests vanishing in the rational jet. -/
private theorem p28ii1532_rational_zero_iff {B : Type*} [CommRing B] (K : Ideal B) (p : B) :
    (1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk K p = 0 ↔
      ∃ n : ℤ, 0 < n ∧ (n : B) * p ∈ K := by
  let Q := B ⧸ K
  let W := ℚ ⊗[ℤ] Q
  let M := Algebra.algebraMapSubmonoid Q (Submonoid.pos ℤ)
  let : Algebra Q W := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization M W := IsLocalization.tensorRight _ _
  change algebraMap Q W (Ideal.Quotient.mk K p) = 0 ↔ _
  rw [IsLocalization.map_eq_zero_iff M]
  constructor
  · rintro ⟨⟨_, n, hn, rfl⟩, he⟩
    refine ⟨n, hn, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_mul, map_intCast]
    exact he
  · rintro ⟨n, hn, he⟩
    refine ⟨⟨_, n, hn, rfl⟩, ?_⟩
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr he
    rw [map_mul, map_intCast] at hm
    exact hm

local notation "P" => MvPolynomial σ A
local notation "S" => Algebra.algebraMapSubmonoid P N.denoms
local notation "L" => Localization S

private theorem p28ii1532_numerator (r : ℕ) (x : F) (p : P) (s : S)
    (he : x.val * algebraMap P L s.val = algebraMap P L p) :
    U.eta N ch r x = 0 ↔ ∃ n : ℤ, 0 < n ∧ (n : P) * p ∈ U.K ^ r := by
  have hp : U.polyJet r p = U.eta N ch r x * U.polyJet r s.val := by
    rw [← U.tau_algebraMap N r p, ← he, map_mul, U.tau_algebraMap]
    rfl
  rw [← (U.polyJet_isUnit N r s).mul_left_eq_zero, ← hp]
  exact p28ii1532_rational_zero_iff (U.K ^ r) p

/-- Clear the localization and integer denominators, then divide by h in the
polynomial presentation before rationalizing again. -/
private theorem p28ii1532_order (h : A) (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h})
    (r : ℕ) (x : F) (hx : U.eta N ch (r + 1) (algebraMap A F h * x) = 0) :
    U.eta N ch r x = 0 := by
  obtain ⟨⟨p, s⟩, he⟩ := IsLocalization.surj S x.val
  have hp : x.val * algebraMap P L s.val = algebraMap P L p := he
  have hhp : (algebraMap A F h * x).val * algebraMap P L s.val =
      algebraMap P L (algebraMap A P h * p) := by
    rw [Subalgebra.coe_mul, mul_assoc, hp, map_mul]
    rfl
  obtain ⟨n, hn, hn'⟩ := (p28ii1532_numerator U N ch _ _ _ s hhp).mp hx
  apply (p28ii1532_numerator U N ch _ _ _ s hp).mpr
  have := N.noetherian
  have := U.finite
  have := U.smooth
  refine ⟨n, hn, FactorialLimit.polynomial_colon (I := G.I) U.eval U.eval_surjective
    (fun a => MvPolynomial.eval₂Hom_C _ _ a) h hh hI r _ ?_⟩
  rw [mul_left_comm]
  exact hn'

private theorem p28ii1532_regular (h : A) (hh : IsLeftRegular h) :
    IsLeftRegular (algebraMap A F h) := by
  have hs := Module.Flat.isSMulRegular_of_isRegular (M := L) (isLeftRegular_iff_isRegular.mp hh)
  have hf : IsSMulRegular F h := fun _ _ hxy => Subtype.ext (hs (congrArg Subtype.val hxy))
  intro x y hxy
  apply hf
  simpa only [Algebra.smul_def] using hxy

private theorem p28ii1532_step (ρ : U.Reduction N ch) (h : A) (hh : IsLeftRegular h)
    (hI : G.I = Ideal.span {h}) (r : ℕ) (x : F)
    (hx : algebraMap A F h * x ∈ U.weighted N ch (r + 1)) :
    x ∈ U.weighted N ch r := by
  obtain ⟨w, hw, he⟩ := (mem_weightedKernel_iff _ _ _).mp hx
  have hm : w ∈ G.I.map (algebraMap A F) := by
    rw [← ρ.ker, RingHom.mem_ker]
    apply isLeftRegular_iff_right_eq_zero_of_mul.mp (p28ii1532_weight_regular U N ch ρ (r + 1)).left
    rw [← map_mul, he, ← RingHom.mem_ker, ρ.ker]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hI.symm ▸ Ideal.subset_span rfl))
  rw [hI, Ideal.map_span, Set.image_singleton] at hm
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hm
  have hxy : x = algebraMap A F (N.b (r + 1)) * y :=
    p28ii1532_regular U N ch h hh (he.symm.trans (mul_left_comm _ _ _))
  rw [hxy, U.weighted_eq]
  refine Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ?_) (p28ii1532_order U N ch h hh hI r y hw)
  apply Prism.factorialIdeal_antitone G (Nat.le_succ r)
  rw [N.factorialIdeal_eq]
  exact Ideal.subset_span rfl

end Colon

namespace Presentation

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The `A₀`-algebra structure on the factorial
completion `lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})` of the envelope of the special fibre: the structure map
`A₀ → D_{K₀}(P₀)` followed by the constant families. -/
@[expose, instance_reducible] def pdLimitAlgebra : Algebra (A ⧸ G.I) U.pdLevels.limit :=
  (U.pdLevels.of.comp U.pdEnvelope.structureMap.toRingHom).toAlgebra

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The structure map of `pdLimitAlgebra` sends `a` to
the constant family of its image in the envelope. -/
theorem pdLimitAlgebra_apply (a : A ⧸ G.I) :
    letI := U.pdLimitAlgebra
    algebraMap (A ⧸ G.I) U.pdLevels.limit a =
      U.pdLevels.of (U.pdEnvelope.structureMap.toRingHom a) := by rfl

end Presentation

namespace Presentation.Reduction
variable {U N ch} (ρ : U.Reduction N ch)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The system of images `ρ(G_r)` on the ordinary
divided power envelope, indexed so that coordinate `n` is the order `r = n + 1`. -/
@[expose] def imageSystem : Masullo.System U.pdEnvelope.object where
  level n := (U.weighted N ch (n + 1)).map ρ.hom
  anti _ _ h := Ideal.map_mono (U.weighted_antitone N ch (Nat.succ_le_succ h))

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Level `n` of the image system is `ρ(G_{n+1})`. -/
theorem imageSystem_level (n : ℕ) :
    ρ.imageSystem.level n = (U.weighted N ch (n + 1)).map ρ.hom := by rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Reduction identifies the level `G_{n+1} + IF` of the
reduced tower with the preimage of `ρ(G_{n+1})`, since `ρ` is onto with kernel `IF`. -/
theorem reduced_level_eq (n : ℕ) :
    ((U.system N ch).addIdeal (G.I.map (algebraMap A F))).level n =
      (ρ.imageSystem.level n).comap ρ.hom := by
  rw [Masullo.System.addIdeal_level, imageSystem_level,
    Ideal.comap_map_of_surjective _ ρ.surjective, ← RingHom.ker_eq_comap_bot, ρ.ker]
  rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The upper estimate `ρ(G_r) ⊆ r! 𝒥^{[r]}` of
Theorem II.1.4.3.2, in the indexing of the image system. -/
theorem imageSystem_le_pd (n : ℕ) : ρ.imageSystem.level n ≤ U.pdLevels.level n :=
  (ρ.uniform_upper n.succPNat).trans (U.pdLevels.anti (Nat.le_succ n))

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Uniform cofinality (Theorem II.1.4.3.2): for an
`I`-crystalline prism every `ρ(G_{n+1})` contains some `s! 𝒥^{[s]}` with `s ≥ n`. -/
theorem imageSystem_cofinal (hG : G.IsICrystalline) (n : ℕ) :
    ∃ s, n ≤ s ∧ U.pdLevels.level s ≤ ρ.imageSystem.level n := by
  obtain ⟨s, hrs, hd⟩ := exists_uniform_order hG n.succPNat
  exact ⟨s.val, (Nat.le_succ n).trans hrs, ρ.uniform_cofinal hG n.succPNat s hrs hd⟩

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The reduced levels map into the levels
`r! 𝒥^{[r]}` through `ρ`. -/
theorem reduced_le_pd (n : ℕ) :
    ((U.system N ch).addIdeal (G.I.map (algebraMap A F))).level n ≤
      (U.pdLevels.level n).comap ρ.hom :=
  (ρ.reduced_level_eq n).le.trans (Ideal.comap_mono (ρ.imageSystem_le_pd n))

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The levels `G_{n+1}` map into the levels
`n! 𝒥^{[n]}` through `ρ`. -/
theorem factorial_le_pd (n : ℕ) :
    (U.system N ch).level n ≤ (U.pdLevels.level n).comap ρ.hom :=
  le_sup_left.trans (ρ.reduced_le_pd n)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The map `D(P, K) → lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})`
induced by `ρ` coordinatewise. It uses no cofinality choice. -/
@[expose] def factorialToPD : (U.system N ch).limit →+* U.pdLevels.limit :=
  (U.system N ch).map U.pdLevels ρ.hom id monotone_id ρ.factorial_le_pd

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Constant families go to the constant families of
the reductions. -/
theorem factorialToPD_of (x : F) :
    ρ.factorialToPD ((U.system N ch).of x) = U.pdLevels.of (ρ.hom x) :=
  (U.system N ch).map_of U.pdLevels ρ.hom id monotone_id ρ.factorial_le_pd x

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The coordinates of `factorialToPD`. -/
theorem factorialToPD_val (x : (U.system N ch).limit) (n : ℕ) :
    (ρ.factorialToPD x).val n = Ideal.quotientMap _ ρ.hom (ρ.factorial_le_pd n) (x.val n) := by
  rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The comparison from the limit of the reduced tower
`F/(G_r + IF)` to the limit `lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})`, induced by `ρ` on every coordinate,
as a map of `A₀`-algebras. -/
@[expose] def reducedToPD :
    letI := FactorialLimit.reducedAlgebra (U.system N ch) G.I
    letI := U.pdLimitAlgebra
    ((U.system N ch).addIdeal (G.I.map (algebraMap A F))).limit →ₐ[A ⧸ G.I]
      U.pdLevels.limit := by
  letI := FactorialLimit.reducedAlgebra (U.system N ch) G.I
  letI := U.pdLimitAlgebra
  refine { ((U.system N ch).addIdeal (G.I.map (algebraMap A F))).map U.pdLevels ρ.hom id
      monotone_id ρ.reduced_le_pd with commutes' := ?_ }
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (((U.system N ch).addIdeal (G.I.map (algebraMap A F))).map_of U.pdLevels ρ.hom id
    monotone_id ρ.reduced_le_pd (algebraMap A F x)).trans
    (congrArg U.pdLevels.of (ρ.hom_algebraMap N ch x))

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The coordinates of `reducedToPD`. -/
theorem reducedToPD_val
    (x : ((U.system N ch).addIdeal (G.I.map (algebraMap A F))).limit) (n : ℕ) :
    letI := FactorialLimit.reducedAlgebra (U.system N ch) G.I
    letI := U.pdLimitAlgebra
    (ρ.reducedToPD x).val n = Ideal.quotientMap _ ρ.hom (ρ.reduced_le_pd n) (x.val n) := by
  rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The upper-bound map is bijective: finite quotient
identifications through `ρ`, and uniform cofinality (Theorem II.1.4.3.2) on the divided power
side. -/
theorem reducedToPD_bijective (hG : G.IsICrystalline) :
    Function.Bijective ρ.reducedToPD := by
  let B := (U.system N ch).addIdeal (G.I.map (algebraMap A F))
  have h1 : Function.Bijective (B.map ρ.imageSystem ρ.hom id monotone_id
      (fun n => (ρ.reduced_level_eq n).le)) :=
    p28ii1532_limit_bijective B ρ.imageSystem ρ.hom (fun n => (ρ.reduced_level_eq n).le)
      fun n => ⟨Ideal.quotientMap_injective' (ρ.reduced_level_eq n).ge,
        Ideal.quotientMap_surjective ρ.surjective⟩
  have h2 : Function.Bijective (ρ.imageSystem.map U.pdLevels (RingHom.id _) id monotone_id
      (fun n => ρ.imageSystem_le_pd n)) :=
    p28ii1532_map_bijective ρ.imageSystem U.pdLevels ρ.imageSystem_le_pd
      (ρ.imageSystem_cofinal hG)
  have he : ⇑ρ.reducedToPD = (ρ.imageSystem.map U.pdLevels (RingHom.id _) id monotone_id
      (fun n => ρ.imageSystem_le_pd n)) ∘ (B.map ρ.imageSystem ρ.hom id monotone_id
      (fun n => (ρ.reduced_level_eq n).le)) := by
    funext x
    apply Subtype.ext
    funext n
    rw [reducedToPD_val]
    change _ = Ideal.quotientMap _ (RingHom.id _) (ρ.imageSystem_le_pd n)
      (Ideal.quotientMap _ ρ.hom (ρ.reduced_level_eq n).le (x.val n))
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
    rw [← hy]
    rfl
  rw [he]
  exact h2.comp h1

include ρ in
/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The reduction hypotheses of Proposition II.1.5.3.1
for the tower `(G_r)_{r ≥ 1}` of `F` and the ideal `I` itself, the case `s = 1`: for `I = 0` there is
nothing to prove, and for `I = (h)` the colon bound `(G_{r+1} : h) ⊆ G_r` holds. The bound is proved
from the reduction `ρ` as in Proposition II.1.5.3.1, whose argument is repeated here because the
steps are private upstream; this version does not use the existence of a reduction. -/
theorem completedHypotheses : FactorialLimit.ReductionHypotheses (U.system N ch) G.I := by
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · exact Or.inl hI
  · refine Or.inr ⟨h, hh, hI, fun n => ⟨n + 1, Nat.le_succ n, fun x hx => ?_⟩⟩
    exact p28ii1532_step U N ch ρ h hh hI (n + 1) x hx

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The `A₀`-algebra identification of the limit of
`F/(G_r + IF)` with `lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})`, for an `I`-crystalline prism. -/
@[expose] def reducedEquiv (hG : G.IsICrystalline) :
    letI := FactorialLimit.reducedAlgebra (U.system N ch) G.I
    letI := U.pdLimitAlgebra
    ((U.system N ch).addIdeal (G.I.map (algebraMap A F))).limit ≃ₐ[A ⧸ G.I]
      U.pdLevels.limit :=
  letI := FactorialLimit.reducedAlgebra (U.system N ch) G.I
  letI := U.pdLimitAlgebra
  AlgEquiv.ofBijective ρ.reducedToPD (ρ.reducedToPD_bijective hG)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The coordinates of `reducedEquiv` are induced by `ρ`,
independently of the indices used for cofinality. -/
theorem reducedEquiv_val (hG : G.IsICrystalline)
    (x : ((U.system N ch).addIdeal (G.I.map (algebraMap A F))).limit) (n : ℕ) :
    letI := FactorialLimit.reducedAlgebra (U.system N ch) G.I
    letI := U.pdLimitAlgebra
    (ρ.reducedEquiv hG x).val n =
      Ideal.quotientMap _ ρ.hom (ρ.reduced_le_pd n) (x.val n) := by
  rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The ordinary reduction `D(P, K)/I D(P, K)` of the
`h`-factorial completion is `lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})`, as an `A₀`-algebra isomorphism: the
isomorphism `D/ID ≃ lim_r F/(G_r + IF)` of Proposition II.1.5.3.1 (`s = 1`) followed by
`reducedEquiv`. -/
@[expose] def quotientComparison (hG : G.IsICrystalline) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := U.pdLimitAlgebra
    letI : SMul (A ⧸ G.I)
        ((U.system N ch).limit ⧸ G.I.map (algebraMap A (U.system N ch).limit)) :=
      (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
    ((U.system N ch).limit ⧸ G.I.map (algebraMap A (U.system N ch).limit)) ≃ₐ[A ⧸ G.I]
      U.pdLevels.limit :=
  letI := FactorialLimit.limitAlgebra (U.system N ch) A
  letI := FactorialLimit.reducedAlgebra (U.system N ch) G.I
  letI := U.pdLimitAlgebra
  letI : SMul (A ⧸ G.I)
      ((U.system N ch).limit ⧸ G.I.map (algebraMap A (U.system N ch).limit)) :=
    (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
  (FactorialLimit.quotientEquiv _ _ ρ.completedHypotheses).trans (ρ.reducedEquiv hG)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The class of a compatible family `x` modulo `I` goes
to the family obtained by reducing every coordinate of `x` through `ρ`. -/
theorem quotientComparison_mk (hG : G.IsICrystalline) (x : (U.system N ch).limit) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := U.pdLimitAlgebra
    letI : SMul (A ⧸ G.I)
        ((U.system N ch).limit ⧸ G.I.map (algebraMap A (U.system N ch).limit)) :=
      (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
    ρ.quotientComparison hG (Ideal.Quotient.mk _ x) = ρ.factorialToPD x := by
  let := FactorialLimit.limitAlgebra (U.system N ch) A
  let := FactorialLimit.reducedAlgebra (U.system N ch) G.I
  let := U.pdLimitAlgebra
  let : SMul (A ⧸ G.I)
      ((U.system N ch).limit ⧸ G.I.map (algebraMap A (U.system N ch).limit)) :=
    (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
  apply Subtype.ext
  funext n
  change (ρ.reducedEquiv hG (FactorialLimit.quotientEquiv (U.system N ch) G.I
    ρ.completedHypotheses (Ideal.Quotient.mk _ x))).val n = _
  rw [reducedEquiv_val, FactorialLimit.quotientEquiv_apply, factorialToPD_val]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy]
  rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The ordinary base change
`A₀ ⊗_A D(P, K) ≃ lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})` as an `A₀`-algebra isomorphism. -/
@[expose] def tensorComparison (hG : G.IsICrystalline) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := U.pdLimitAlgebra
    ((A ⧸ G.I) ⊗[A] (U.system N ch).limit) ≃ₐ[A ⧸ G.I] U.pdLevels.limit :=
  letI := FactorialLimit.limitAlgebra (U.system N ch) A
  letI := FactorialLimit.reducedAlgebra (U.system N ch) G.I
  letI := U.pdLimitAlgebra
  (FactorialLimit.tensorEquiv _ _ ρ.completedHypotheses).trans (ρ.reducedEquiv hG)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The tensor comparison sends `1 ⊗ x` to the
reduction of the compatible family `x` through `ρ`. -/
theorem tensorComparison_one_tmul (hG : G.IsICrystalline) (x : (U.system N ch).limit) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := U.pdLimitAlgebra
    ρ.tensorComparison hG (1 ⊗ₜ[A] x) = ρ.factorialToPD x := by
  let := FactorialLimit.limitAlgebra (U.system N ch) A
  let := FactorialLimit.reducedAlgebra (U.system N ch) G.I
  let := U.pdLimitAlgebra
  apply Subtype.ext
  funext n
  change (ρ.reducedEquiv hG (FactorialLimit.tensorEquiv (U.system N ch) G.I
    ρ.completedHypotheses (1 ⊗ₜ[A] x))).val n = _
  rw [reducedEquiv_val, FactorialLimit.tensorEquiv_apply, factorialToPD_val]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy]
  rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The derived reduction `D(P, K) ⊗ᴸ_A A₀` of the
`h`-factorial completion is isomorphic in `D(A₀)` to `lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})` placed in
degree zero: the isomorphism of Proposition II.1.5.3.1 (`s = 1`) followed by `reducedEquiv`. -/
@[expose] def derivedComparison (hG : G.IsICrystalline) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := U.pdLimitAlgebra
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
        (Ideal.Quotient.mk G.I)).functor.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (U.system N ch).limit)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).obj
        (ModuleCat.of (A ⧸ G.I) U.pdLevels.limit) :=
  letI := FactorialLimit.limitAlgebra (U.system N ch) A
  letI := FactorialLimit.reducedAlgebra (U.system N ch) G.I
  letI := U.pdLimitAlgebra
  FactorialLimit.derivedEquiv _ _ ρ.completedHypotheses ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).mapIso
      (ρ.reducedEquiv hG).toLinearEquiv.toModuleIso

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The derived comparison is the derived equivalence of
Proposition II.1.5.3.1 followed by the reduced algebra identification. -/
theorem derivedComparison_hom (hG : G.IsICrystalline) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := FactorialLimit.reducedAlgebra (U.system N ch) G.I
    letI := U.pdLimitAlgebra
    (ρ.derivedComparison hG).hom =
      (FactorialLimit.derivedEquiv _ _ ρ.completedHypotheses).hom ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).map
          (ModuleCat.ofHom (ρ.reducedEquiv hG).toLinearMap) := by
  rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. A reduction is unique, so the derived comparison
does not depend on the choice of `ρ`. -/
theorem derivedComparison_eq (ρ' : U.Reduction N ch) (hG : G.IsICrystalline) :
    ρ.derivedComparison hG = ρ'.derivedComparison hG := by
  cases Presentation.Reduction.eq N ch ρ ρ'
  rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. For an `I`-crystalline normalized prism and a
reduction `ρ`, the derived reduction of the `h`-factorial completion modulo `I`: the comparison
with the ordinary base change is invertible, the homology vanishes outside degree zero, the
`A₀`-algebra isomorphisms of degree zero are induced by `ρ` on every compatible family, and there
is a canonical isomorphism with `lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})` in `D(A₀)`. -/
@[expose] def DiagComparison (hG : G.IsICrystalline) : Prop :=
  (letI := FactorialLimit.limitAlgebra (U.system N ch) A
   IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
      (Ideal.Quotient.mk G.I)).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (U.system N ch).limit)))) ∧
  (letI := FactorialLimit.limitAlgebra (U.system N ch) A
   ∀ n : ℤ, n ≠ 0 →
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (A ⧸ G.I)) n).obj
      ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
        (Ideal.Quotient.mk G.I)).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A (U.system N ch).limit))))) ∧
  (letI := FactorialLimit.limitAlgebra (U.system N ch) A
   letI := U.pdLimitAlgebra
   Nonempty ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
        (Ideal.Quotient.mk G.I)).functor.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (U.system N ch).limit)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).obj
        (ModuleCat.of (A ⧸ G.I) U.pdLevels.limit))) ∧
  (letI := FactorialLimit.limitAlgebra (U.system N ch) A
   letI := U.pdLimitAlgebra
   letI : SMul (A ⧸ G.I)
       ((U.system N ch).limit ⧸ G.I.map (algebraMap A (U.system N ch).limit)) :=
     (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
   ∀ x : (U.system N ch).limit,
    ρ.quotientComparison hG (Ideal.Quotient.mk _ x) = ρ.factorialToPD x) ∧
  (letI := FactorialLimit.limitAlgebra (U.system N ch) A
   letI := U.pdLimitAlgebra
   ∀ x : (U.system N ch).limit,
    ρ.tensorComparison hG (1 ⊗ₜ[A] x) = ρ.factorialToPD x) ∧
  ∀ x : F, ρ.factorialToPD ((U.system N ch).of x) = U.pdLevels.of (ρ.hom x)

end Presentation.Reduction

namespace Presentation
variable {N ch}

section Implicit
variable {U}

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The derived reduction of `D(P, K)` modulo `I` is
concentrated in degree zero: the comparison from the derived to the ordinary extension of scalars
along `A → A₀` is invertible at `D(P, K)`. This needs no crystallinity: it is the colon bound of
Proposition II.1.5.3.1 with `s = 1`. -/
theorem Reduction.completed_derived_discrete (ρ : U.Reduction N ch) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
      (Ideal.Quotient.mk G.I)).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (U.system N ch).limit))) :=
  FactorialLimit.derived_discrete _ _ ρ.completedHypotheses

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The homology of the derived reduction of `D(P, K)`
modulo `I` vanishes outside degree zero, for an `I`-crystalline prism and a reduction `ρ`. -/
theorem Reduction.derived_homology_isZero (ρ : U.Reduction N ch) (hG : G.IsICrystalline)
    (n : ℤ) (hn : n ≠ 0) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (A ⧸ G.I)) n).obj
      ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
        (Ideal.Quotient.mk G.I)).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A (U.system N ch).limit)))) := by
  let := FactorialLimit.limitAlgebra (U.system N ch) A
  let := U.pdLimitAlgebra
  have i1 : DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0 ≅
      CochainComplex.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0 ⋙ DerivedCategory.Q :=
    (SingleFunctors.evaluation _ _ 0).mapIso
      (DerivedCategory.singleFunctorsPostcompQIso (ModuleCat.{u} (A ⧸ G.I)))
  have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (A ⧸ G.I)) n).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).obj
        (ModuleCat.of (A ⧸ G.I) U.pdLevels.limit))) := by
    refine IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0
      (ModuleCat.of (A ⧸ G.I) U.pdLevels.limit) n hn) ?_
    exact ((DerivedCategory.homologyFunctor _ n).mapIso
      (i1.app (ModuleCat.of (A ⧸ G.I) U.pdLevels.limit))).trans
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (A ⧸ G.I)) n).app
        ((CochainComplex.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).obj
          (ModuleCat.of (A ⧸ G.I) U.pdLevels.limit)))
  exact IsZero.of_iso hz ((DerivedCategory.homologyFunctor _ n).mapIso (ρ.derivedComparison hG))

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Reduction of the completed diagonal envelope, in
the form of a reduction `ρ`: the derived reduction of `D(P, K) = lim_r F/G_r` modulo `I` is
concentrated in degree zero and is canonically `lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})`, both as an
`A₀`-algebra in degree zero and in `D(A₀)`. This holds for either Adams algebra, `ch` being
`.primePower` for `F` and `.all` for `F⁺`. The proof uses only Proposition II.1.5.3.1 and
Theorem II.1.4.3.2, with no existence statement. -/
theorem Reduction.diagComparison (ρ : U.Reduction N ch) (hG : G.IsICrystalline) :
    ρ.DiagComparison hG :=
  ⟨ρ.completed_derived_discrete, ρ.derived_homology_isZero hG, ⟨ρ.derivedComparison hG⟩,
    ρ.quotientComparison_mk hG, ρ.tensorComparison_one_tmul hG, ρ.factorialToPD_of⟩

end Implicit

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The derived reduction of `D(P, K)` modulo `I` is
concentrated in degree zero, for every smooth presentation, using the existence of a reduction
(`Presentation.exists_reduction`) only to have one at hand. -/
theorem completed_derived_discrete :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
      (Ideal.Quotient.mk G.I)).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (U.system N ch).limit))) := by
  obtain ⟨ρ⟩ := U.exists_reduction N ch
  exact ρ.completed_derived_discrete

end Presentation

namespace Substitution
variable {U} {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R'] {σ' : Type u}
  {U' : Presentation G R' σ'} (s : Substitution U U')
local notation "F₁" => adams N σ ch U.K
local notation "F₂" => adams N σ' ch U'.K

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. A substitution of presentations preserves the levels
`G_r` of the `h`-factorial filtration, in the indexing of the towers. -/
theorem system_level_le (n : ℕ) :
    (U.system N ch).level n ≤ ((U'.system N ch).level n).comap (s.map N ch).toRingHom :=
  s.weighted_le_comap N ch (n + 1)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The map `D(P, K) → D(P', K')` of `h`-factorial
completions induced by a substitution of presentations, acting coordinatewise. -/
@[expose] def completedMap :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := FactorialLimit.limitAlgebra (U'.system N ch) A
    (U.system N ch).limit →ₐ[A] (U'.system N ch).limit :=
  FactorialLimit.limitMap (U.system N ch) (U'.system N ch) (s.map N ch) (s.system_level_le N ch)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The map `lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})` of the
factorial completions of the envelopes of the special fibres, induced by the divided power map
`D → D'` of a substitution of presentations (Lemma II.1.3.3.1), as a map of `A₀`-algebras. -/
@[expose] def pdLimitMap :
    letI := U.pdLimitAlgebra
    letI := U'.pdLimitAlgebra
    U.pdLevels.limit →ₐ[A ⧸ G.I] U'.pdLevels.limit :=
  letI := U.pdLimitAlgebra
  letI := U'.pdLimitAlgebra
  { U.pdLevels.map U'.pdLevels s.pdMap id monotone_id
      (fun n => pd_le s.pdMap_isDPMorphism n) with
    commutes' := fun a =>
      (U.pdLevels.map_of U'.pdLevels s.pdMap id monotone_id
        (fun n => pd_le s.pdMap_isDPMorphism n)
        (U.pdEnvelope.structureMap.toRingHom a)).trans
        (congrArg U'.pdLevels.of (s.pdMap_structureMap a)) }

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The coordinates of `pdLimitMap`. -/
theorem pdLimitMap_val (x : U.pdLevels.limit) (n : ℕ) :
    letI := U.pdLimitAlgebra
    letI := U'.pdLimitAlgebra
    (s.pdLimitMap x).val n =
      Ideal.quotientMap _ s.pdMap (pd_le s.pdMap_isDPMorphism n) (x.val n) := by
  rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The coordinates of `completedMap`. -/
theorem completedMap_val (x : (U.system N ch).limit) (n : ℕ) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := FactorialLimit.limitAlgebra (U'.system N ch) A
    (s.completedMap N ch x).val n =
      Ideal.quotientMap _ (s.map N ch).toRingHom (s.system_level_le N ch n) (x.val n) :=
  FactorialLimit.limitMap_apply (U.system N ch) (U'.system N ch) (s.map N ch)
    (s.system_level_le N ch) x n

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The map `factorialToPD` is natural for every
substitution of presentations, on every compatible family. -/
theorem factorialToPD_natural (ρ : U.Reduction N ch) (ρ' : U'.Reduction N ch)
    (x : (U.system N ch).limit) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := FactorialLimit.limitAlgebra (U'.system N ch) A
    ρ'.factorialToPD (s.completedMap N ch x) = s.pdLimitMap (ρ.factorialToPD x) := by
  let := FactorialLimit.limitAlgebra (U.system N ch) A
  let := FactorialLimit.limitAlgebra (U'.system N ch) A
  apply Subtype.ext
  funext n
  rw [Presentation.Reduction.factorialToPD_val, completedMap_val, pdLimitMap_val,
    Presentation.Reduction.factorialToPD_val]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (s.pdMap_comp_reduction N ch ρ ρ' y)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The identification of the limit of the reduced
tower with `lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})` is natural for every substitution of presentations,
the left map being induced coordinatewise by the substitution on the Adams algebras. -/
theorem reducedEquiv_natural (ρ : U.Reduction N ch) (ρ' : U'.Reduction N ch)
    (hG : G.IsICrystalline)
    (x : ((U.system N ch).addIdeal (G.I.map (algebraMap A F₁))).limit) :
    letI := FactorialLimit.reducedAlgebra (U.system N ch) G.I
    letI := FactorialLimit.reducedAlgebra (U'.system N ch) G.I
    letI := U.pdLimitAlgebra
    letI := U'.pdLimitAlgebra
    ρ'.reducedEquiv hG (FactorialLimit.reducedMap (U.system N ch) G.I (U'.system N ch)
        (s.map N ch) (s.system_level_le N ch) x) = s.pdLimitMap (ρ.reducedEquiv hG x) := by
  let := FactorialLimit.reducedAlgebra (U.system N ch) G.I
  let := FactorialLimit.reducedAlgebra (U'.system N ch) G.I
  apply Subtype.ext
  funext n
  rw [Presentation.Reduction.reducedEquiv_val, FactorialLimit.reducedMap_apply, pdLimitMap_val,
    Presentation.Reduction.reducedEquiv_val]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (s.pdMap_comp_reduction N ch ρ ρ' y)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Naturality of the degree-zero `A₀`-algebra
isomorphism `D(P, K)/I D(P, K) ≃ lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})` for every substitution of
presentations (changes of generators, refinements of charts, simplicial operators). -/
theorem quotientComparison_natural (ρ : U.Reduction N ch) (ρ' : U'.Reduction N ch)
    (hG : G.IsICrystalline) (x : (U.system N ch).limit) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := FactorialLimit.limitAlgebra (U'.system N ch) A
    letI := U.pdLimitAlgebra
    letI := U'.pdLimitAlgebra
    letI : SMul (A ⧸ G.I)
        ((U.system N ch).limit ⧸ G.I.map (algebraMap A (U.system N ch).limit)) :=
      (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
    letI : SMul (A ⧸ G.I)
        ((U'.system N ch).limit ⧸ G.I.map (algebraMap A (U'.system N ch).limit)) :=
      (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
    ρ'.quotientComparison hG (Ideal.Quotient.mk _ (s.completedMap N ch x)) =
      s.pdLimitMap (ρ.quotientComparison hG (Ideal.Quotient.mk _ x)) := by
  let := FactorialLimit.limitAlgebra (U.system N ch) A
  let := FactorialLimit.limitAlgebra (U'.system N ch) A
  let := U.pdLimitAlgebra
  let := U'.pdLimitAlgebra
  let : SMul (A ⧸ G.I)
      ((U.system N ch).limit ⧸ G.I.map (algebraMap A (U.system N ch).limit)) :=
    (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
  let : SMul (A ⧸ G.I)
      ((U'.system N ch).limit ⧸ G.I.map (algebraMap A (U'.system N ch).limit)) :=
    (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
  rw [Presentation.Reduction.quotientComparison_mk, Presentation.Reduction.quotientComparison_mk]
  exact s.factorialToPD_natural N ch ρ ρ' x

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Naturality of the ordinary base change
`A₀ ⊗_A D(P, K) ≃ lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})` on pure tensors. -/
theorem tensorComparison_natural (ρ : U.Reduction N ch) (ρ' : U'.Reduction N ch)
    (hG : G.IsICrystalline) (x : (U.system N ch).limit) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := FactorialLimit.limitAlgebra (U'.system N ch) A
    letI := U.pdLimitAlgebra
    letI := U'.pdLimitAlgebra
    ρ'.tensorComparison hG (1 ⊗ₜ[A] s.completedMap N ch x) =
      s.pdLimitMap (ρ.tensorComparison hG (1 ⊗ₜ[A] x)) := by
  let := FactorialLimit.limitAlgebra (U.system N ch) A
  let := FactorialLimit.limitAlgebra (U'.system N ch) A
  let := U.pdLimitAlgebra
  let := U'.pdLimitAlgebra
  rw [Presentation.Reduction.tensorComparison_one_tmul,
    Presentation.Reduction.tensorComparison_one_tmul]
  exact s.factorialToPD_natural N ch ρ ρ' x

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Naturality of the derived comparison in `D(A₀)`
for every substitution of presentations: the derived extension of scalars of the substitution
`D(P, K) → D(P', K')` of `h`-factorial completions, followed by the comparison for `U'`, is the
comparison for `U` followed by the map `lim_r D/(r! 𝒥^{[r]}) → lim_r D'/(r! 𝒥'^{[r]})` induced by
the divided power map of the envelopes. -/
theorem derivedComparison_natural (ρ : U.Reduction N ch) (ρ' : U'.Reduction N ch)
    (hG : G.IsICrystalline) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := FactorialLimit.limitAlgebra (U'.system N ch) A
    letI := U.pdLimitAlgebra
    letI := U'.pdLimitAlgebra
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let S' := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
        (Ideal.Quotient.mk G.I)).functor.map
        (S.map (ModuleCat.ofHom (s.completedMap N ch).toLinearMap)) ≫
        (ρ'.derivedComparison hG).hom =
      (ρ.derivedComparison hG).hom ≫ S'.map (ModuleCat.ofHom s.pdLimitMap.toLinearMap) := by
  let := FactorialLimit.limitAlgebra (U.system N ch) A
  let := FactorialLimit.limitAlgebra (U'.system N ch) A
  let := FactorialLimit.reducedAlgebra (U.system N ch) G.I
  let := FactorialLimit.reducedAlgebra (U'.system N ch) G.I
  let := U.pdLimitAlgebra
  let := U'.pdLimitAlgebra
  let S' := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0
  have h1 := FactorialLimit.derivedEquiv_natural (U.system N ch) G.I (U'.system N ch)
    (s.map N ch) (s.system_level_le N ch) ρ.completedHypotheses ρ'.completedHypotheses
  have h2 : ModuleCat.ofHom (FactorialLimit.reducedMap (U.system N ch) G.I (U'.system N ch)
        (s.map N ch) (s.system_level_le N ch)).toLinearMap ≫
      ModuleCat.ofHom (ρ'.reducedEquiv hG).toLinearMap =
      ModuleCat.ofHom (ρ.reducedEquiv hG).toLinearMap ≫
        ModuleCat.ofHom s.pdLimitMap.toLinearMap := by
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
    exact congrArg ModuleCat.ofHom
      (LinearMap.ext fun x => s.reducedEquiv_natural N ch ρ ρ' hG x)
  change _ ≫ ((FactorialLimit.derivedEquiv _ _ ρ'.completedHypotheses).hom ≫
    S'.map (ModuleCat.ofHom (ρ'.reducedEquiv hG).toLinearMap)) = _ ≫ S'.map _
  rw [← Category.assoc]
  refine (congrArg (· ≫ S'.map (ModuleCat.ofHom (ρ'.reducedEquiv hG).toLinearMap)) h1).trans ?_
  rw [Category.assoc, ← S'.map_comp, Presentation.Reduction.derivedComparison_hom,
    Category.assoc, ← S'.map_comp, h2]

end Substitution

namespace Presentation

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, clauses `c1` (`ch = .primePower`, the algebra `F` of
prime-power fractions) and `c2` (`ch = .all`, its enlargement `F⁺` by the fractions of all orders):
over a normalized `I`-crystalline global prism, every smooth polynomial presentation has a unique
reduction `ρ`, and for it the derived reduction of `D(P, K) = lim_r F/G_r` modulo `I` is
concentrated in degree zero and canonically isomorphic, as an `A₀`-algebra in degree zero and in
`D(A₀)`, to `lim_r D_{K₀}(P₀)/(r! 𝒥^{[r]})`. Existence of `ρ` is the upstream
`Presentation.exists_reduction`. -/
theorem diagComparison (hG : G.IsICrystalline) :
    Nonempty (U.Reduction N ch) ∧ ∀ ρ : U.Reduction N ch, ρ.DiagComparison hG :=
  ⟨U.exists_reduction N ch, fun ρ => ρ.diagComparison hG⟩

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, clause `c1`. The prime-power Adams algebra `F`. -/
theorem diagComparison_c1 (hG : G.IsICrystalline) :
    Nonempty (U.Reduction N Choice.primePower) ∧
      ∀ ρ : U.Reduction N Choice.primePower, ρ.DiagComparison hG :=
  U.diagComparison N Choice.primePower hG

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, clause `c2`. The enlargement `F⁺` by the fractions
of mixed order. -/
theorem diagComparison_c2 (hG : G.IsICrystalline) :
    Nonempty (U.Reduction N Choice.all) ∧ ∀ ρ : U.Reduction N Choice.all, ρ.DiagComparison hG :=
  U.diagComparison N Choice.all hG

end Presentation

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, clause `c3`. The comparison commutes with the maps
of presentations (changes of positions and variables, enlargement of the generators, refinements of
charts and simplicial operators), for both Adams algebras, `ch` being `.primePower` for `F` and
`.all` for `F⁺`: for every substitution `s : U → U'` and every pair of reductions, the degree-zero
`A₀`-algebra isomorphisms are intertwined by the map `D(P, K) → D(P', K')` and by the divided
power map of the envelopes, and so are the derived isomorphisms in `D(A₀)`. -/
theorem diagComparison_c3 (N : Normalized G) (ch : Choice) (hG : G.IsICrystalline)
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u} {U : Presentation G R σ}
    {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R'] {σ' : Type u} {U' : Presentation G R' σ'}
    (s : Substitution U U') (ρ : U.Reduction N ch) (ρ' : U'.Reduction N ch) :
    (letI := FactorialLimit.limitAlgebra (U.system N ch) A
     letI := FactorialLimit.limitAlgebra (U'.system N ch) A
     letI := U.pdLimitAlgebra
     letI := U'.pdLimitAlgebra
     letI : SMul (A ⧸ G.I)
         ((U.system N ch).limit ⧸ G.I.map (algebraMap A (U.system N ch).limit)) :=
       (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
     letI : SMul (A ⧸ G.I)
         ((U'.system N ch).limit ⧸ G.I.map (algebraMap A (U'.system N ch).limit)) :=
       (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
     (∀ x : (U.system N ch).limit,
        ρ'.quotientComparison hG (Ideal.Quotient.mk _ (s.completedMap N ch x)) =
          s.pdLimitMap (ρ.quotientComparison hG (Ideal.Quotient.mk _ x))) ∧
      (∀ x : (U.system N ch).limit,
        ρ'.tensorComparison hG (1 ⊗ₜ[A] s.completedMap N ch x) =
          s.pdLimitMap (ρ.tensorComparison hG (1 ⊗ₜ[A] x))) ∧
      (let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
       let S' := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0
       (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
          (Ideal.Quotient.mk G.I)).functor.map
          (S.map (ModuleCat.ofHom (s.completedMap N ch).toLinearMap)) ≫
          (ρ'.derivedComparison hG).hom =
        (ρ.derivedComparison hG).hom ≫ S'.map (ModuleCat.ofHom s.pdLimitMap.toLinearMap))) :=
  ⟨fun x => s.quotientComparison_natural N ch ρ ρ' hG x,
    fun x => s.tensorComparison_natural N ch ρ ρ' hG x,
    s.derivedComparison_natural N ch ρ ρ' hG⟩

end Comparison

/-! ### Non-vacuity -/

section Witness

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Joint non-vacuity over the integral prism: for the
line presentation `ℤ[X, T] → ℤ[X]` of `intPrism` with the normalization `intNormalized`, which is
`I`-crystalline, and for either Adams algebra, a reduction exists, it is unique, the derived
reduction of `D(P, K)` is `lim_r D/(r! 𝒥^{[r]})` in degree zero, and the identity substitution of
the presentation is naturally compatible with the comparison. All hypotheses are jointly
satisfiable. -/
theorem diagComparison_witness (ch : Choice) :
    Nonempty ((linePresentation intPrism).Reduction intNormalized ch) ∧
      (∀ ρ : (linePresentation intPrism).Reduction intNormalized ch,
        ρ.DiagComparison intPrism_isICrystalline) ∧
      ∃ s : Substitution (linePresentation intPrism) (linePresentation intPrism),
        ∀ ρ ρ' : (linePresentation intPrism).Reduction intNormalized ch,
          letI := FactorialLimit.limitAlgebra
            ((linePresentation intPrism).system intNormalized ch) ℤ
          letI := (linePresentation intPrism).pdLimitAlgebra
          ∀ x : ((linePresentation intPrism).system intNormalized ch).limit,
            ρ'.factorialToPD (s.completedMap intNormalized ch x) =
              s.pdLimitMap (ρ.factorialToPD x) := by
  let s : Substitution (linePresentation intPrism) (linePresentation intPrism) :=
    Substitution.rename (AlgHom.id _ _) id (fun _ => rfl)
  refine ⟨(linePresentation intPrism).exists_reduction intNormalized ch,
    fun ρ => ρ.diagComparison intPrism_isICrystalline, s, fun ρ ρ' x => ?_⟩
  exact s.factorialToPD_natural intNormalized ch ρ ρ' x

end Witness

end Masullo.ADIV.AllOrders
