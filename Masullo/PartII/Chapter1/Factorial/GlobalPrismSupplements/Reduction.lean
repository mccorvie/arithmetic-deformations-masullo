module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Presentations
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Bridge
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Witnesses
public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FactorialLimit.Reduction

import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FactorialLimit.Kernel
import Mathlib.RingTheory.Localization.BaseChange
import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.SmoothFlat
import TauCeti.RingTheory.Flat.NonZeroDivisors

/-! Complete, Part II, Chapter 1.

Proposition II.1.5.3.1, pp. 153–154 (`2:prop:new-h`): reduction of the `h`-factorial completion
modulo `Iˢ`, over the unified uncompleted base `Masullo.ADIV.AllOrders`. Both Adams algebras are
covered at once through `ch : Choice`, `.primePower` being `F` and `.all` being `F⁺`.

The six clauses of the printed statement are:

1. the colon bound `(G_{r+s} : hˢ) ⊆ G_r` (`Presentation.fac_colon_h`);
2. injectivity of `h` on `D` (`Presentation.fac_regular_h`);
3. `D ⊗ᴸ_A A/Iˢ ≃ D/IˢD` (`Presentation.fac_reduction_discrete`, `Presentation.fac_reductionDerived`);
4. `D/IˢD ≃ lim_r F/(IˢF + G_r)` (`Presentation.fac_reductionEquiv`), whose input is the
   hypothesis `FactorialLimit.ReductionHypotheses` (`Presentation.fac_reduction_hypotheses`);
5. the coefficient ring: `H_A ⊗ᴸ_A A/Iˢ ≃ A/Iˢ` (`Normalized.coefficient_reduction_hypotheses`,
   `Normalized.coefficient_reductionDerived`);
6. the same statements for `F⁺`, which is the case `ch = .all` of every declaration of 1–4.

Clause 1 is the only analytic input; the remaining clauses are derived from it by name.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti CategoryTheory CategoryTheory.Limits Crystalline
open scoped TensorProduct Pointwise
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : Prism A}

section Reduction
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u}
variable (U : Presentation G R σ) (N : Normalized G) (ch : Choice)
local notation "F" => adams N σ ch U.K

section

/-- The smooth special fibre has local flat coordinates at the equations. -/
private theorem ii1531_coordinates {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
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
private theorem ii1531_pd_regular {K : DividedPowerRing.{u}} {B : Type u} [CommRing B]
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
private theorem ii1531_special_regular (n : ℕ) (hn : 0 < n) :
    IsRegular (n : U.pdEnvelope.object) := by
  have := U.finite
  have hs : Function.Surjective U.baseEval := fun y =>
    (Algebra.adjoin_range_eq_range_aeval (A ⧸ G.I) U.gen ▸ U.adjoin ▸
      Algebra.mem_top : y ∈ (MvPolynomial.aeval (R := A ⧸ G.I) U.gen).range)
  have hk : (algebraMap (A ⧸ G.I) R).Smooth := RingHom.smooth_algebraMap.mpr U.smooth
  have hc := ii1531_coordinates (K := botDPRing (A ⧸ G.I)) rfl
    (algebraMap (A ⧸ G.I) R) hk U.gen hs
  exact ii1531_pd_regular (K := botDPRing (A ⧸ G.I))
    (B := MvPolynomial σ (botDPRing (A ⧸ G.I))) U.pdEnvelope hc N.flat n hn

private theorem ii1531_weight_regular (ρ : U.Reduction N ch) (r : ℕ) :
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
  exact (ii1531_special_regular U N p hp.pos).pow _

/-- Clearing positive integer denominators tests vanishing in the rational jet. -/
private theorem ii1531_rational_zero_iff {B : Type*} [CommRing B] (K : Ideal B) (p : B) :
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

private theorem ii1531_numerator (r : ℕ) (x : F) (p : P) (s : S)
    (he : x.val * algebraMap P L s.val = algebraMap P L p) :
    U.eta N ch r x = 0 ↔ ∃ n : ℤ, 0 < n ∧ (n : P) * p ∈ U.K ^ r := by
  have hp : U.polyJet r p = U.eta N ch r x * U.polyJet r s.val := by
    rw [← U.tau_algebraMap N r p, ← he, map_mul, U.tau_algebraMap]
    rfl
  rw [← (U.polyJet_isUnit N r s).mul_left_eq_zero, ← hp]
  exact ii1531_rational_zero_iff (U.K ^ r) p

/-- Clear the localization and integer denominators, then divide by h in the
polynomial presentation before rationalizing again. -/
private theorem ii1531_order (h : A) (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h})
    (r : ℕ) (x : F) (hx : U.eta N ch (r + 1) (algebraMap A F h * x) = 0) :
    U.eta N ch r x = 0 := by
  obtain ⟨⟨p, s⟩, he⟩ := IsLocalization.surj S x.val
  have hp : x.val * algebraMap P L s.val = algebraMap P L p := he
  have hhp : (algebraMap A F h * x).val * algebraMap P L s.val =
      algebraMap P L (algebraMap A P h * p) := by
    rw [Subalgebra.coe_mul, mul_assoc, hp, map_mul]
    rfl
  obtain ⟨n, hn, hn'⟩ := (ii1531_numerator U N ch _ _ _ s hhp).mp hx
  apply (ii1531_numerator U N ch _ _ _ s hp).mpr
  have := N.noetherian
  have := U.finite
  have := U.smooth
  refine ⟨n, hn, FactorialLimit.polynomial_colon (I := G.I) U.eval U.eval_surjective
    (fun a => MvPolynomial.eval₂Hom_C _ _ a) h hh hI r _ ?_⟩
  rw [mul_left_comm]
  exact hn'

private theorem ii1531_regular (h : A) (hh : IsLeftRegular h) :
    IsLeftRegular (algebraMap A F h) := by
  have hs := Module.Flat.isSMulRegular_of_isRegular (M := L) (isLeftRegular_iff_isRegular.mp hh)
  have hf : IsSMulRegular F h := fun _ _ hxy => Subtype.ext (hs (congrArg Subtype.val hxy))
  intro x y hxy
  apply hf
  simpa only [Algebra.smul_def] using hxy

private theorem ii1531_step (ρ : U.Reduction N ch) (h : A) (hh : IsLeftRegular h)
    (hI : G.I = Ideal.span {h}) (r : ℕ) (x : F)
    (hx : algebraMap A F h * x ∈ U.weighted N ch (r + 1)) :
    x ∈ U.weighted N ch r := by
  obtain ⟨w, hw, he⟩ := (mem_weightedKernel_iff _ _ _).mp hx
  have hm : w ∈ G.I.map (algebraMap A F) := by
    rw [← ρ.ker, RingHom.mem_ker]
    apply isLeftRegular_iff_right_eq_zero_of_mul.mp (ii1531_weight_regular U N ch ρ (r + 1)).left
    rw [← map_mul, he, ← RingHom.mem_ker, ρ.ker]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hI.symm ▸ Ideal.subset_span rfl))
  rw [hI, Ideal.map_span, Set.image_singleton] at hm
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hm
  have hxy : x = algebraMap A F (N.b (r + 1)) * y :=
    ii1531_regular U N ch h hh (he.symm.trans (mul_left_comm _ _ _))
  rw [hxy, U.weighted_eq]
  refine Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ?_) (ii1531_order U N ch h hh hI r y hw)
  apply Prism.factorialIdeal_antitone G (Nat.le_succ r)
  rw [N.factorialIdeal_eq]
  exact Ideal.subset_span rfl

end

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. If `I = (h)` with `h` regular then
`(G_{r+s} : hˢ) ⊆ G_r` for `r, s ≥ 1` in the ring `F` of fractions (equation (II.1.5.3.1)). Here
`G_r = b_r M_r` is `U.weighted N ch r`, and the colon ideal of `G_{r+s}` by the single element
`hˢ` consists of the `x ∈ F` with `hˢ x ∈ G_{r+s}`. This holds for both Adams algebras `F` and
`F⁺`, according to `ch`. -/
theorem Presentation.fac_colon_h (h : A) (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h})
    (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (U.weighted N ch (r + s)).colon {algebraMap A F (h ^ s)} ≤ U.weighted N ch r := by
  obtain ⟨ρ⟩ := U.exists_reduction N ch
  intro x hx
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, map_pow] at hx
  exact FactorialLimit.colon_powers (fun k => U.weighted N ch k.val) (algebraMap A F h)
    (fun k => ii1531_step U N ch ρ h hh hI k.val) ⟨r, hr⟩ ⟨s, hs⟩ x hx

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. Elementwise form of the colon bound
(II.1.5.3.1): `hˢ x ∈ G_{r+s}` implies `x ∈ G_r`. -/
theorem Presentation.fac_colon_h_mem (h : A) (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h})
    (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (x : F)
    (hx : algebraMap A F (h ^ s) * x ∈ U.weighted N ch (r + s)) : x ∈ U.weighted N ch r := by
  refine U.fac_colon_h N ch h hh hI r s hr hs ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  exact hx

/-- The tower `U.system N ch` has the colon property for `hˢ`, at every level and for every
`s ≥ 1`, with the deeper index `n + s`. This is the form consumed by the reduction criterion of
`FactorialLimit`. -/
theorem Presentation.fac_colonShrinks (h : A) (hh : IsLeftRegular h)
    (hI : G.I = Ideal.span {h}) (s : ℕ) (hs : 1 ≤ s) :
    (U.system N ch).ColonShrinks (algebraMap A F (h ^ s)) := by
  intro n
  refine ⟨n + s, Nat.le_add_right _ _, fun x hx => ?_⟩
  exact U.fac_colon_h_mem N ch h hh hI (n + 1) s (Nat.succ_pos n) hs x
    (by rw [show n + 1 + s = n + s + 1 by omega]; exact hx)

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. If `I = (h)` with `h` regular then `h` acts
injectively on the factorial completion `D = lim_r F/G_r`. This holds for both choices of Adams
algebra. The statement is the left regularity of the image of `h` under the structure map
`A → D` of `FactorialLimit.limitAlgebra`. -/
theorem Presentation.fac_regular_h (h : A) (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h}) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    IsLeftRegular (algebraMap A (U.system N ch).limit h) := by
  let := FactorialLimit.limitAlgebra (U.system N ch) A
  exact (U.system N ch).regular_of_colonShrinks _
    (by simpa using U.fac_colonShrinks N ch h hh hI 1 le_rfl)

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. The hypotheses of the reduction criterion
`FactorialLimit.ReductionHypotheses` hold for the factorial tower `(G_r)_{r ≥ 1}` of `F` (or
`F⁺`) and the ideal `Iˢ`, `s ≥ 1`: for `I = 0` the ideal is zero, and for `I = (h)` with `h`
regular the colon bound (II.1.5.3.1) is available. This is the uniform input for (II.1.5.3.2),
including the case `I = 0`. -/
theorem Presentation.fac_reduction_hypotheses (s : ℕ+) :
    FactorialLimit.ReductionHypotheses (U.system N ch) (G.I ^ s.val) := by
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · exact Or.inl (by rw [hI, Ideal.bot_pow s.ne_zero])
  · refine Or.inr ⟨h ^ s.val, hh.pow _, by rw [hI, Ideal.span_singleton_pow], ?_⟩
    exact U.fac_colonShrinks N ch h hh hI s.val s.pos

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. The canonical comparison from the derived
base change `D ⊗ᴸ_A A/Iˢ` to the ordinary one is an isomorphism, that is, the derived tensor
product is discrete. This includes `I = 0` and both Adams algebras. -/
theorem Presentation.fac_reduction_discrete (s : ℕ+) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
        (Ideal.Quotient.mk (G.I ^ s.val))).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (U.system N ch).limit))) :=
  FactorialLimit.derived_discrete _ _ (U.fac_reduction_hypotheses N ch s)

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. The ordinary comparison
`D/IˢD ≃ lim_r F/(IˢF + G_r)` of (II.1.5.3.2), as an `A/Iˢ`-algebra isomorphism. The right
hand side is the limit of the tower `G_r + IˢF` obtained by `System.addIdeal`. -/
@[expose] def Presentation.fac_reductionEquiv (s : ℕ+) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := FactorialLimit.reducedAlgebra (U.system N ch) (G.I ^ s.val)
    letI : SMul (A ⧸ G.I ^ s.val)
        ((U.system N ch).limit ⧸ (G.I ^ s.val).map (algebraMap A (U.system N ch).limit)) :=
      (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
    ((U.system N ch).limit ⧸ (G.I ^ s.val).map (algebraMap A (U.system N ch).limit)) ≃ₐ[A ⧸ G.I ^ s.val]
      Masullo.System.limit ((U.system N ch).addIdeal ((G.I ^ s.val).map (algebraMap A F))) :=
  FactorialLimit.quotientEquiv _ _ (U.fac_reduction_hypotheses N ch s)

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. The class of a compatible family `x` is sent
to the family whose component at order `n + 1` is the reduction of `x`'s component modulo
`G_{n+1} + IˢF`. -/
theorem Presentation.fac_reductionEquiv_apply (s : ℕ+) (x : (U.system N ch).limit) (n : ℕ) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := FactorialLimit.reducedAlgebra (U.system N ch) (G.I ^ s.val)
    (Presentation.fac_reductionEquiv U N ch s (Ideal.Quotient.mk _ x)).val n =
      Ideal.Quotient.factor
        (show (U.system N ch).level n ≤
            (U.system N ch).level n ⊔ (G.I ^ s.val).map (algebraMap A F) from le_sup_left)
        (x.val n) :=
  FactorialLimit.quotientEquiv_apply _ _ (U.fac_reduction_hypotheses N ch s) x n

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. Derived reduction `D ⊗ᴸ_A A/Iˢ` of the
factorial completion is the limit of the ordinary reduced levels `F/(IˢF + G_r)`, concentrated
in degree zero. -/
@[expose] def Presentation.fac_reductionDerived (s : ℕ+) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    letI := FactorialLimit.reducedAlgebra (U.system N ch) (G.I ^ s.val)
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
        (Ideal.Quotient.mk (G.I ^ s.val))).functor.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (U.system N ch).limit)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I ^ s.val)) 0).obj
        (ModuleCat.of (A ⧸ G.I ^ s.val)
          (Masullo.System.limit ((U.system N ch).addIdeal ((G.I ^ s.val).map (algebraMap A F))))) :=
  FactorialLimit.derivedEquiv _ _ (U.fac_reduction_hypotheses N ch s)

end Reduction

section Coefficients
variable (N : Normalized G)

section
private theorem ii153_coefficient_shrinks (h : A) (hI : G.I = Ideal.span {h}) (s : ℕ+) :
    N.coefficients.Shrinks (h ^ s.val) := by
  intro n
  refine ⟨n + s.val, Nat.le_add_right _ _, fun x hx => ?_⟩
  apply Ideal.mem_span_singleton_mul.mp
  change x ∈ G.I ^ (n + s.val + 1) * factorialIdeal G (n + s.val + 1) at hx
  change x ∈ Ideal.span {h ^ s.val} * (G.I ^ (n + 1) * factorialIdeal G (n + 1))
  rw [← Ideal.span_singleton_pow, ← hI, ← mul_assoc, ← pow_add,
    show s.val + (n + 1) = n + s.val + 1 by omega]
  exact Ideal.mul_mono le_rfl (Prism.factorialIdeal_antitone G (by omega)) hx
end

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. The hypotheses of the reduction criterion
hold for the coefficient tower `(Iʳ𝔣ᵣ)_{r ≥ 1}` whose limit is `H_A`, and the ideal `Iˢ`: for
`I = 0` the ideal is zero, and for `I = (h)` the level `n + s` lies in `hˢ` times level `n`. -/
theorem Normalized.coefficient_reduction_hypotheses (s : ℕ+) :
    FactorialLimit.ReductionHypotheses N.coefficients (G.I ^ s.val) := by
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · exact Or.inl (by rw [hI, Ideal.bot_pow s.ne_zero])
  · refine Or.inr ⟨h ^ s.val, hh.pow _, by rw [hI, Ideal.span_singleton_pow], ?_⟩
    exact N.coefficients.colonShrinks_of_shrinks _ (hh.pow _) (ii153_coefficient_shrinks N h hI s)

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. The ordinary comparison
`H_A/IˢH_A ≃ lim_r A/(Iˢ + Iʳ𝔣ᵣ)` of (II.1.5.3.2) for the coefficient ring, as an
`A/Iˢ`-algebra isomorphism. -/
@[expose] def Normalized.coefficient_reductionEquiv (s : ℕ+) :
    letI := FactorialLimit.limitAlgebra N.coefficients A
    letI := FactorialLimit.reducedAlgebra N.coefficients (G.I ^ s.val)
    letI : SMul (A ⧸ G.I ^ s.val)
        (N.coefficients.limit ⧸ (G.I ^ s.val).map (algebraMap A N.coefficients.limit)) :=
      (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
    (N.coefficients.limit ⧸ (G.I ^ s.val).map (algebraMap A N.coefficients.limit)) ≃ₐ[A ⧸ G.I ^ s.val]
      Masullo.System.limit (N.coefficients.addIdeal ((G.I ^ s.val).map (algebraMap A A))) :=
  FactorialLimit.quotientEquiv _ _ (N.coefficient_reduction_hypotheses s)

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. If a level of a tower of ideals of `A` lies
in `J`, then the tower reduced modulo `J` is constant from that level on: the structure map
`A/J → lim_r A/(J + level r)` is bijective. -/
theorem coefficient_constant_bijective (T : Masullo.System A) (I : Ideal A) (i : ℕ)
    (hi : T.level i ≤ I) :
    letI := FactorialLimit.reducedAlgebra T I
    Function.Bijective (algebraMap (A ⧸ I) (T.addIdeal (I.map (algebraMap A A))).limit) := by
  let := FactorialLimit.reducedAlgebra T I
  have hU (n : ℕ) : (T.addIdeal (I.map (algebraMap A A))).level n = T.level n ⊔ I := by
    rw [Masullo.System.addIdeal_level, Algebra.algebraMap_self, Ideal.map_id]
  have he : (T.addIdeal (I.map (algebraMap A A))).level i = I :=
    (hU i).trans (sup_eq_right.mpr hi)
  constructor
  · intro x y hxy
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    have e : Ideal.Quotient.mk ((T.addIdeal (I.map (algebraMap A A))).level i) b =
        Ideal.Quotient.mk _ c :=
      congrArg (fun z : (T.addIdeal (I.map (algebraMap A A))).limit => z.val i) hxy
    rwa [he] at e
  · intro x
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val i)
    refine ⟨Ideal.Quotient.mk I b, Subtype.ext ?_⟩
    funext n
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (x.val (max n i))
    have e : c - b ∈ I := by
      have ec := (T.addIdeal (I.map (algebraMap A A))).compat x (le_max_right n i)
      rwa [← hc, ← hb, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, he] at ec
    change Ideal.Quotient.mk ((T.addIdeal (I.map (algebraMap A A))).level n) b = x.val n
    rw [← (T.addIdeal (I.map (algebraMap A A))).compat x (le_max_left n i), ← hc,
      Ideal.Quotient.factor_mk, eq_comm, Ideal.Quotient.eq, hU]
    exact Ideal.mem_sup_right e

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. The reduced coefficient tower is constant
from order `s` on, because `Iˢ𝔣ₛ ⊆ Iˢ`: its limit is `A/Iˢ`. -/
@[expose] def Normalized.coefficientTail (s : ℕ+) :
    letI := FactorialLimit.reducedAlgebra N.coefficients (G.I ^ s.val)
    (N.coefficients.addIdeal ((G.I ^ s.val).map (algebraMap A A))).limit ≃ₐ[A ⧸ G.I ^ s.val]
      (A ⧸ G.I ^ s.val) :=
  letI := FactorialLimit.reducedAlgebra N.coefficients (G.I ^ s.val)
  (AlgEquiv.ofBijective (Algebra.ofId (A ⧸ G.I ^ s.val)
      (N.coefficients.addIdeal ((G.I ^ s.val).map (algebraMap A A))).limit)
    (coefficient_constant_bijective N.coefficients (G.I ^ s.val) s.natPred (by
      change G.I ^ (s.natPred + 1) * factorialIdeal G (s.natPred + 1) ≤ G.I ^ s.val
      rw [s.natPred_add_one]
      exact Ideal.mul_le_left))).symm

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. The inverse of the identification sends a
residue class to the constant family it defines. -/
theorem Normalized.coefficientTail_symm_apply (s : ℕ+) (a : A ⧸ G.I ^ s.val) :
    letI := FactorialLimit.reducedAlgebra N.coefficients (G.I ^ s.val)
    (N.coefficientTail s).symm a = algebraMap (A ⧸ G.I ^ s.val) _ a := by rfl

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. In particular `H_A ⊗ᴸ_A A/Iˢ ≃ A/Iˢ`: the
derived reduction of the coefficient ring `H_A = lim_r A/(Iʳ𝔣ᵣ)` is `A/Iˢ` in degree zero, since
the reduced tower is constant from order `s` on. -/
@[expose] def Normalized.coefficient_reductionDerived (s : ℕ+) :
    letI := FactorialLimit.limitAlgebra N.coefficients A
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
        (Ideal.Quotient.mk (G.I ^ s.val))).functor.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A N.coefficients.limit)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I ^ s.val)) 0).obj
        (ModuleCat.of (A ⧸ G.I ^ s.val) (A ⧸ G.I ^ s.val)) := by
  letI := FactorialLimit.limitAlgebra N.coefficients A
  letI := FactorialLimit.reducedAlgebra N.coefficients (G.I ^ s.val)
  exact FactorialLimit.derivedEquiv _ _ (N.coefficient_reduction_hypotheses s) ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I ^ s.val)) 0).mapIso
      (N.coefficientTail s).toLinearEquiv.toModuleIso

end Coefficients

/-! ### Non-vacuity -/

section Witness

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. Joint non-vacuity for `I = 0`: over the
integral prism, the line presentation (with a proper ideal `K` of equations) satisfies the
reduction hypotheses of (II.1.5.3.2) for both Adams algebras `F` and `F⁺`, at every exponent
`s ≥ 1`, and so does the coefficient tower of `H_A`. In this case `Iˢ = 0`, so the hypotheses are
verified outright, without the colon bound of `Presentation.fac_colon_h`. -/
theorem fac_reduction_witness_zero (ch : Choice) (s : ℕ+) :
    ∃ U : Presentation intPrism (Polynomial (ℤ ⧸ intPrism.I)) (Fin 2),
      U.K ≠ ⊤ ∧
      FactorialLimit.ReductionHypotheses (U.system intNormalized ch) (intPrism.I ^ s.val) ∧
      FactorialLimit.ReductionHypotheses intNormalized.coefficients (intPrism.I ^ s.val) := by
  have hI : intPrism.I ^ s.val = ⊥ := by
    rw [intPrism_I, Ideal.bot_pow s.ne_zero]
  exact ⟨linePresentation intPrism, intLine_kernel_ne_top, Or.inl hI, Or.inl hI⟩

/-- The degenerate prism over the integers with `I = J₁ = Jₙ = ℤ` (so `A/I = 0`) and `dₙ = 1`.
It is used only to show that the standing hypotheses of the colon bound (`I = (h)` with `h`
regular, a normalized base) are satisfiable. -/
@[expose] def ii153_unitPrism : Prism ℤ where
  lambda := PreLambdaStructure.binomial ℤ
  special := PreLambdaStructure.isSpecial_binomial_int
  I := ⊤
  J _ := ⊤
  J_one := rfl
  locallyPrincipal := ⟨{1}, by simp, fun f _ => by
    rw [Ideal.map_top]
    exact ⟨⟨1, by simp⟩⟩⟩
  cartier n _ := by
    have := intSpan_cartier 1 one_ne_zero
    rwa [Ideal.span_singleton_one] at this
  map_I_le n _ := le_top
  orbit p a := by rw [Ideal.map_top]
  le_radical p := by
    rw [sup_top_eq, Ideal.radical_top]
  prime_mem p := by
    rw [top_sup_eq]; exact Submodule.mem_top

/-- The ideal of definition of the degenerate prism is the unit ideal. -/
theorem ii153_unitPrism_I : ii153_unitPrism.I = ⊤ := by rfl

/-- The degenerate prism is normalized, with `h = 1` a regular generator of `I = ℤ`. -/
@[expose] def ii153_unitNormalized : Normalized ii153_unitPrism where
  noetherian := inferInstance
  torsionFree := inferInstance
  flat := by
    have : Subsingleton (ℤ ⧸ ii153_unitPrism.I) :=
      Ideal.Quotient.subsingleton_iff.mpr ii153_unitPrism_I
    infer_instance
  principal := Or.inr ⟨1, isRegular_one.left, by rw [ii153_unitPrism_I, Ideal.span_singleton_one]⟩
  psi_I n hn := le_top
  d _ := 1
  generates n hn := Ideal.span_singleton_one
  regular n hn := isRegular_one.left
  residue_primePow p a := by
    have : Subsingleton (ℤ ⧸ ii153_unitPrism.I) :=
      Ideal.Quotient.subsingleton_iff.mpr ii153_unitPrism_I
    exact Subsingleton.elim _ _
  residue_mixed n hn := by
    have : Subsingleton (ℤ ⧸ ii153_unitPrism.I) :=
      Ideal.Quotient.subsingleton_iff.mpr ii153_unitPrism_I
    exact Subsingleton.elim _ _

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. The hypotheses of the colon bound
(`G.I = (h)` with `h` regular, over a normalized prism of all orders) are satisfiable. The witness
is the degenerate prism with `I = ℤ` and `h = 1`; a non-degenerate witness with `I = (q - 1)` on
`ℤ[q]` needs a cyclotomic prism, which this library does not yet construct. -/
theorem fac_colon_hypotheses_satisfiable :
    ∃ (G : Prism ℤ) (_ : Normalized G) (h : ℤ), IsLeftRegular h ∧ G.I = Ideal.span {h} :=
  ⟨ii153_unitPrism, ii153_unitNormalized, 1, isRegular_one.left,
    by rw [ii153_unitPrism_I, Ideal.span_singleton_one]⟩

end Witness

end Masullo.ADIV.AllOrders
