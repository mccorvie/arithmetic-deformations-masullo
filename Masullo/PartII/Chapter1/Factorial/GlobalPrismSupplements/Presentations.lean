module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Base
public import Mathlib.RingTheory.Smooth.Basic

/-! Complete, Part II, Chapter 1.

§§II.1.3.2–II.1.5.1, pp. 143–152. Polynomial presentations, the rational jets, the
`I`-factorial filtration `Gᵣ = 𝔣ᵣMᵣ` of Definition II.1.4.1.1 and the substitutions of
presentations preserving it.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti CategoryTheory CategoryTheory.Limits Crystalline
open scoped TensorProduct Pointwise
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u w
variable {A : Type u} [CommRing A] {G : Prism A}
/-- Paper: Complete §II.1.3.2, p. 143, with the standing smoothness of §II.1.3.1, p. 141 and
Lemma II.1.3.3.1, p. 145. A polynomial presentation of R over A₀ by finitely many variables: the
generators generate R as an A₀-algebra, and R is a smooth (in particular finitely presented)
A₀-algebra. Mathlib's `Algebra.Smooth` includes finite presentation. -/
structure Presentation (G : Prism A) (R : Type*) [CommRing R] [Algebra (A ⧸ G.I) R]
    (σ : Type w) where
  finite : Finite σ
  gen : σ → R
  adjoin : Algebra.adjoin (A ⧸ G.I) (Set.range gen) = ⊤
  smooth : Algebra.Smooth (A ⧸ G.I) R

namespace Presentation
variable {R : Type*} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type w} (U : Presentation G R σ)
local notation "P" => MvPolynomial σ A

/-- Paper: Complete §II.1.3.2, p. 143. Evaluation P → R of the presentation, through A₀. -/
@[expose] def eval : P →+* R :=
  MvPolynomial.eval₂Hom ((algebraMap (A ⧸ G.I) R).comp (Ideal.Quotient.mk G.I)) U.gen

/-- Paper: Complete §II.1.3.2, p. 143. The ideal K of all equations of the presentation. -/
@[expose] def K : Ideal P := RingHom.ker U.eval

/-- Paper: Complete §II.1.3.2, p. 143. The presentation is surjective. -/
theorem eval_surjective : Function.Surjective U.eval := by
  intro y
  obtain ⟨z, hz⟩ := (Algebra.adjoin_range_eq_range_aeval (A ⧸ G.I) U.gen ▸ U.adjoin ▸
    Algebra.mem_top : y ∈ (MvPolynomial.aeval (R := A ⧸ G.I) U.gen).range)
  obtain ⟨x, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective z
  exact ⟨x, (MvPolynomial.eval₂Hom_map_hom _ _ _ _).symm.trans hz⟩

/-- Paper: Complete §II.1.4.1, p. 146. The extended ideal IP is contained in K, so order along K
over ℚ counts the powers of I as well. -/
theorem base_le_K : G.I.map (algebraMap A P) ≤ U.K := by
  refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
  rw [Ideal.mem_comap, K, RingHom.mem_ker, eval, MvPolynomial.algebraMap_eq,
    MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

local notation "jet" r => ℚ ⊗[ℤ] (P ⧸ U.K ^ r)

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The rational jet P → (P/Kʳ)_ℚ of order r. -/
@[expose] def polyJet (r : ℕ) : P →+* jet r :=
  (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := P ⧸ U.K ^ r)).toRingHom.comp
    (Ideal.Quotient.mk (U.K ^ r))

variable (N : Normalized G)
local notation "S" => Algebra.algebraMapSubmonoid P N.denoms
local notation "L" => Localization S

section
private theorem int_isUnit {Q : Type*} [CommRing Q] (k : ℤ) (hk : k ≠ 0) :
    IsUnit (k : ℚ ⊗[ℤ] Q) := by
  rw [← map_intCast (algebraMap ℚ (ℚ ⊗[ℤ] Q))]
  exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hk)).map _

private theorem base_nilpotent (r : ℕ) (x : A) (hx : x ∈ G.I) :
    IsNilpotent (U.polyJet r (algebraMap A P x)) := by
  refine ⟨r, ?_⟩
  rw [← map_pow, polyJet, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr, map_zero]
  exact Ideal.pow_mem_pow (U.base_le_K (Ideal.mem_map_of_mem _ hx)) r

private theorem denom_residue (n : ℕ) (hn : 1 < n) :
    ∃ m : ℤ, m ≠ 0 ∧ N.d n - (m : A) ∈ G.I := by
  by_cases h : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    refine ⟨p, Int.natCast_ne_zero.mpr hp.ne_zero, Ideal.Quotient.eq.mp ?_⟩
    rw [Int.cast_natCast, map_natCast]
    exact N.residue_primePow ⟨p, hp⟩ k
  · exact ⟨1, one_ne_zero, Ideal.Quotient.eq.mp
      (by rw [Int.cast_one, map_one]; exact N.residue_mixed n ⟨hn, h⟩)⟩
end

/-- Paper: Complete Definition II.1.4.1.1, p. 146. Every denominator of S becomes a unit in the
rational jet: the image of I is nilpotent and each dₙ reduces to 1 or to a prime mod I. -/
theorem polyJet_isUnit (r : ℕ) (s : S) : IsUnit (U.polyJet r s.val) := by
  have h : N.denoms ≤ (IsUnit.submonoid (jet r)).comap
      ((U.polyJet r).comp (algebraMap A P)) := by
    refine Submonoid.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨k, hk, rfl⟩
      change IsUnit (((U.polyJet r).comp (algebraMap A P)) (k : A))
      rw [map_intCast]
      exact int_isUnit k hk
    · rintro _ ⟨n, hn, rfl⟩
      obtain ⟨m, hm, hI⟩ := denom_residue N n hn
      have hu := (U.base_nilpotent r _ hI).isUnit_add_left_of_commute (int_isUnit m hm)
        (Commute.all _ _)
      rw [map_sub, map_sub, map_intCast, map_intCast, add_sub_cancel] at hu
      exact hu
  obtain ⟨_, a, ha, rfl⟩ := s
  exact h ha

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The evaluation τᵣ of actual fractions in the
rational jet (P/Kʳ)_ℚ. -/
@[expose] def tau (r : ℕ) : L →+* jet r := IsLocalization.lift (M := S) (U.polyJet_isUnit N r)

/-- Paper: Complete Definition II.1.4.1.1, p. 146. On polynomials τᵣ is the rational jet. -/
theorem tau_algebraMap (r : ℕ) (x : P) : U.tau N r (algebraMap P L x) = U.polyJet r x :=
  IsLocalization.lift_eq (U.polyJet_isUnit N r) x

end Presentation

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The ideal b·ker(e) of (II.1.4.1.2). -/
@[expose] def weightedKernel {Q T : Type*} [CommRing Q] [CommRing T]
    (b : Q) (e : Q →+* T) : Ideal Q :=
  Ideal.span {b} * RingHom.ker e

/-- Paper: Complete Definition II.1.4.1.1, p. 146. Membership in b·ker(e) means being b times
an element killed by e. -/
theorem mem_weightedKernel_iff {Q T : Type*} [CommRing Q] [CommRing T]
    (b : Q) (e : Q →+* T) (x : Q) :
    x ∈ weightedKernel b e ↔ ∃ y, e y = 0 ∧ b * y = x :=
  Ideal.mem_span_singleton_mul

namespace Presentation
variable {R : Type*} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type w} (U : Presentation G R σ)
variable (N : Normalized G) (c : Choice)
local notation "F" => adams N σ c U.K

/-- Paper: Complete Definition II.1.4.1.1, p. 146. Evaluation of the chosen Adams algebra in the
rational jet of order r. -/
@[expose] def eta (r : ℕ) : F →+* ℚ ⊗[ℤ] (MvPolynomial σ A ⧸ U.K ^ r) :=
  (U.tau N r).comp (Subalgebra.val F).toRingHom

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The ideal Mᵣ of fractions vanishing to order r
along K over ℚ. -/
@[expose] def order (r : ℕ) : Ideal F := RingHom.ker (U.eta N c r)

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The I-factorial ideal Gᵣ = bᵣMᵣ of
(II.1.4.1.2). -/
@[expose] def weighted (r : ℕ) : Ideal F :=
  weightedKernel (algebraMap A F (N.b r)) (U.eta N c r)

/-- Paper: Complete Definition II.1.4.1.1, p. 146. Gᵣ = 𝔣ᵣMᵣ, written with the ideals Jₙ. -/
theorem weighted_eq (r : ℕ) :
    U.weighted N c r = (factorialIdeal G r).map (algebraMap A F) * U.order N c r := by
  rw [N.factorialIdeal_eq, Ideal.map_span, Set.image_singleton]
  rfl

section
private theorem tau_zero_of_le {r s : ℕ} (h : r ≤ s)
    (z : Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms))
    (hz : U.tau N s z = 0) : U.tau N r z = 0 := by
  let q := Algebra.TensorProduct.map (AlgHom.id ℤ ℚ)
    (Ideal.Quotient.factorₐ ℤ (Ideal.pow_le_pow_right h : U.K ^ s ≤ U.K ^ r))
  have he : q.toRingHom.comp (U.tau N s) = U.tau N r := by
    refine IsLocalization.ringHom_ext
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms) (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, tau_algebraMap]
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  rw [← he, RingHom.comp_apply, hz, map_zero]
end

/-- Paper: Complete Definition II.1.4.1.1, p. 146. Both factors of Gᵣ decrease with r. -/
theorem weighted_antitone : Antitone (U.weighted N c) := by
  intro r s h
  refine Ideal.mul_mono ?_ fun x hx => U.tau_zero_of_le N h x.val hx
  exact Ideal.span_singleton_le_span_singleton.mpr
    (map_dvd _ (MixedOrders.weight_dvd N.d h))

/-- Paper: Complete Equation (II.1.5.1.1), p. 152. The tower (Gᵣ)_{r≥1} of the I-factorial
filtration, indexed at n = r − 1. -/
@[expose] def system : Masullo.System F where
  level n := U.weighted N c (n + 1)
  anti := (U.weighted_antitone N c).comp_monotone fun _ _ h => Nat.succ_le_succ h

/-- Paper: Complete Equation (II.1.5.1.1), p. 152. Level n of the tower is G_{n+1}. -/
theorem system_level (n : ℕ) : (U.system N c).level n = U.weighted N c (n + 1) := by rfl

end Presentation

/-- Paper: Complete Equation (II.1.5.1.1), p. 152. The scalar ideals Iʳ𝔣ᵣ decrease with r. -/
theorem Normalized.scalar_antitone (N : Normalized G) :
    Antitone fun r : ℕ => G.I ^ r * factorialIdeal G r := fun r s h => by
  dsimp only
  rw [N.factorialIdeal_eq, N.factorialIdeal_eq]
  exact Ideal.mul_mono (Ideal.pow_le_pow_right h)
    (Ideal.span_singleton_le_span_singleton.mpr (MixedOrders.weight_dvd N.d h))

/-- Paper: Complete Equation (II.1.5.1.1), p. 152. The tower (Iʳ𝔣ᵣ)_{r≥1} whose limit is the
coefficient ring H_A. -/
@[expose] def Normalized.coefficients (N : Normalized G) : Masullo.System A where
  level n := G.I ^ (n + 1) * factorialIdeal G (n + 1)
  anti := N.scalar_antitone.comp_monotone fun _ _ h => Nat.succ_le_succ h

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. A substitution of presentations: an A-algebra map
commuting with every Adams operation and carrying the first kernel into the second. -/
structure Substitution {R R' : Type*} [CommRing R] [CommRing R'] [Algebra (A ⧸ G.I) R]
    [Algebra (A ⧸ G.I) R'] {σ σ' : Type*} (U : Presentation G R σ) (U' : Presentation G R' σ')
    where
  hom : MvPolynomial σ A →ₐ[A] MvPolynomial σ' A
  psi (n : ℕ) (hn : n ≠ 0) (x : MvPolynomial σ A) :
    hom (polyPsi G σ n hn x) = polyPsi G σ' n hn (hom x)
  kernel : U.K ≤ U'.K.comap hom

namespace Substitution
variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) R']
  {σ σ' : Type*} {U : Presentation G R σ} {U' : Presentation G R' σ'}

/-- Paper: Complete Definition II.1.6.1.1, p. 155. Renaming the variables along a map of index
sets compatible with the generators is such a substitution. -/
@[expose] def rename (g : R →ₐ[A ⧸ G.I] R') (e : σ → σ')
    (h : ∀ i, U'.gen (e i) = g (U.gen i)) : Substitution U U' where
  hom := MvPolynomial.rename e
  psi n hn x := by
    refine RingHom.congr_fun (f := (MvPolynomial.rename e).toRingHom.comp (polyPsi G σ n hn))
      (g := (polyPsi G σ' n hn).comp (MvPolynomial.rename e).toRingHom)
      (MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_) x
    · simp only [← MvPolynomial.algebraMap_eq, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, polyPsi_C, AlgHom.commutes]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polyPsi_X, map_pow,
        MvPolynomial.rename_X]
  kernel x hx := by
    have he : U'.eval.comp (MvPolynomial.rename e).toRingHom = g.toRingHom.comp U.eval := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
      · simp only [Presentation.eval, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C, AlgHom.commutes]
      · simp only [Presentation.eval, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', h]
    exact (RingHom.congr_fun he x).trans ((congrArg g hx).trans (map_zero g))

variable (N : Normalized G) (s : Substitution U U')

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. A substitution preserves the denominators coming
from the base. -/
theorem map_denoms (M : Submonoid A) :
    Algebra.algebraMapSubmonoid (MvPolynomial σ A) M ≤
      (Algebra.algebraMapSubmonoid (MvPolynomial σ' A) M).comap s.hom.toRingHom := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, ha, (s.hom.commutes a).symm⟩

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The induced map of the common localizations. -/
@[expose] def loc (M : Submonoid A) :
    Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) M) →ₐ[A]
      Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ' A) M) where
  __ := IsLocalization.map (Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ' A) M))
    s.hom.toRingHom (s.map_denoms M)
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply A (MvPolynomial σ A)
        (Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) M)),
      IsScalarTower.algebraMap_apply A (MvPolynomial σ' A)
        (Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ' A) M))]
    refine (IsLocalization.map_eq (s.map_denoms M) _).trans ?_
    exact congrArg _ (s.hom.commutes a)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. On polynomials the induced map is the substitution. -/
theorem loc_algebraMap (M : Submonoid A) (x : MvPolynomial σ A) :
    s.loc M (algebraMap _ _ x) = algebraMap _ _ (s.hom x) :=
  IsLocalization.map_eq (s.map_denoms M) x

section
private theorem map_inverse_natCast {B B' : Type*} [CommRing B] [CommRing B'] (f : B →+* B')
    {n : ℕ} (hn : IsUnit (n : B)) : f (Ring.inverse (n : B)) = Ring.inverse (n : B') := by
  have hn' : IsUnit (n : B') := by simpa only [map_natCast] using hn.map f
  refine hn'.mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ hn', ← map_natCast f, ← map_mul, Ring.mul_inverse_cancel _ hn,
    map_one]

variable (p : Nat.Primes)
private theorem loc_phi (z : Localization
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))) :
    s.loc _ (primePhi N σ p z) = primePhi N σ' p (s.loc _ z) := by
  refine RingHom.congr_fun (f := (s.loc (N.primeDenoms p)).toRingHom.comp (primePhi N σ p))
    (g := (primePhi N σ' p).comp (s.loc (N.primeDenoms p)).toRingHom)
    (IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))
      (RingHom.ext fun x => ?_)) z
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, primePhi_algebraMap,
    loc_algebraMap, s.psi]

private theorem loc_delta (z : Localization
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))) :
    s.loc _ (primeDelta N σ p z) = primeDelta N σ' p (s.loc _ z) := by
  have hp : IsUnit (p.val : Localization
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))) := by
    have := IsLocalization.map_units (Localization
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))) (⟨_, (p.val : A),
      Submonoid.subset_closure (Or.inl rfl), rfl⟩ :
        Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))
    simpa only [map_natCast] using this
  rw [primeDelta, primeDelta, map_mul, map_sub, map_pow, loc_phi]
  exact congrArg (· * _) (map_inverse_natCast (s.loc (N.primeDenoms p)).toRingHom hp)

private theorem loc_fraction (x : MvPolynomial σ A) :
    s.loc _ (primeFraction N σ p x) = primeFraction N σ' p (s.hom x) := by
  refine (IsLocalization.map_units (Localization
    (Algebra.algebraMapSubmonoid (MvPolynomial σ' A) (N.primeDenoms p)))
    (⟨_, primeDenom_mem N σ' p⟩ :
      Algebra.algebraMapSubmonoid (MvPolynomial σ' A) (N.primeDenoms p))).mul_left_cancel ?_
  rw [mul_primeFraction, ← s.psi, ← loc_algebraMap, ← mul_primeFraction, map_mul,
    loc_algebraMap, s.hom.commutes]

private theorem loc_include (z : Localization
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))) :
    s.loc _ (primeInclude N σ p z) = primeInclude N σ' p (s.loc _ z) := by
  refine RingHom.congr_fun
    (f := (s.loc N.denoms).toRingHom.comp (primeInclude N σ p).toRingHom)
    (g := (primeInclude N σ' p).toRingHom.comp (s.loc (N.primeDenoms p)).toRingHom)
    (IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))
      (RingHom.ext fun x => ?_)) z
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, loc_algebraMap,
    AlgHom.commutes]
end

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. A substitution carries the fractions at p into the
fractions at p of the new presentation. -/
theorem mapsTo_primeFractions (p : Nat.Primes) : Set.MapsTo (s.loc (N.primeDenoms p))
    (primeFractions N σ p U.K) (primeFractions N σ' p U'.K) := by
  let B : Subalgebra (MvPolynomial σ A)
      (Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))) :=
    { (primeFractions N σ' p U'.K).toSubring.comap (s.loc (N.primeDenoms p)).toRingHom with
      algebraMap_mem' := fun x => by
        change s.loc (N.primeDenoms p) (algebraMap _ _ x) ∈ primeFractions N σ' p U'.K
        rw [loc_algebraMap]
        exact Subalgebra.algebraMap_mem _ _ }
  have hB : primeFractions N σ p U.K ≤ B := by
    refine sInf_le ⟨fun x hx => ?_, fun z hz => ?_⟩
    · change s.loc _ _ ∈ primeFractions N σ' p U'.K
      rw [loc_fraction]
      exact Algebra.mem_sInf.mpr fun C hC => hC.1 _ (s.kernel hx)
    · change s.loc _ _ ∈ primeFractions N σ' p U'.K
      rw [loc_delta]
      exact Algebra.mem_sInf.mpr fun C hC => hC.2 _ (Algebra.mem_sInf.mp hz C hC)
  exact fun z hz => hB hz

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. A substitution respects the fractions, for either
choice of Adams algebra. -/
theorem mapsTo_adams (c : Choice) :
    Set.MapsTo (s.loc N.denoms) (adams N σ c U.K) (adams N σ' c U'.K) := by
  have hF : Set.MapsTo (s.loc N.denoms) (fractions N σ U.K) (fractions N σ' U'.K) := by
    let B : Subalgebra (MvPolynomial σ A)
        (Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)) :=
      { (fractions N σ' U'.K).toSubring.comap (s.loc N.denoms).toRingHom with
        algebraMap_mem' := fun x => by
          change s.loc N.denoms (algebraMap _ _ x) ∈ fractions N σ' U'.K
          rw [loc_algebraMap]
          exact Subalgebra.algebraMap_mem _ _ }
    have hB : fractions N σ U.K ≤ B := by
      refine Algebra.adjoin_le (Set.iUnion_subset fun p => ?_)
      rintro _ ⟨z, hz, rfl⟩
      change s.loc _ _ ∈ fractions N σ' U'.K
      rw [loc_include]
      exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _, s.mapsTo_primeFractions N p hz, rfl⟩)
    exact fun z hz => hB hz
  cases c with
  | primePower => exact hF
  | all =>
    refine MixedOrders.mapsTo_fractions (mixed_isUnit N σ) (mixed_isUnit N σ') (s.loc N.denoms)
      s.hom (s.loc_algebraMap N.denoms) hF s.kernel fun n hn x => ?_
    have h0 : n ≠ 0 := Nat.ne_zero_of_lt hn.1
    rw [psiNat_of_ne G σ h0, psiNat_of_ne G σ' h0, s.psi]

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The induced map of Adams algebras. -/
@[expose] def map (c : Choice) : adams N σ c U.K →ₐ[A] adams N σ' c U'.K :=
  MixedOrders.restrict (s.loc N.denoms) (s.mapsTo_adams N c)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The induced map is the restriction of the map of
localizations. -/
theorem map_val (c : Choice) (x : adams N σ c U.K) :
    (s.map N c x).val = s.loc N.denoms x.val := by rfl

/-- Paper: Complete Definition II.1.4.1.1, p. 146. A substitution preserves the ideals Gᵣ, since
it preserves both the kernel over ℚ and the scalar factor. -/
theorem weighted_le_comap (c : Choice) (r : ℕ) :
    U.weighted N c r ≤ (U'.weighted N c r).comap (s.map N c).toRingHom := by
  have hK : U.K ^ r ≤ (U'.K ^ r).comap s.hom.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr s.kernel) r
  let q := Algebra.TensorProduct.map (AlgHom.id ℤ ℚ)
    (Ideal.quotientMap (U'.K ^ r) s.hom.toRingHom hK).toIntAlgHom
  have he : q.toRingHom.comp (U.tau N r) =
      (U'.tau N r).comp (s.loc N.denoms).toRingHom := by
    refine IsLocalization.ringHom_ext
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms) (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, Presentation.tau_algebraMap, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, loc_algebraMap]
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_weightedKernel_iff _ _ _).mp hx
  refine (mem_weightedKernel_iff _ _ _).mpr ⟨s.map N c y, ?_, ?_⟩
  · have := RingHom.congr_fun he y.val
    exact this.symm.trans ((congrArg q hy).trans (map_zero q))
  · exact ((map_mul (s.map N c) _ _).trans
      (congrArg (· * s.map N c y) ((s.map N c).commutes _))).symm

end Substitution

end Masullo.ADIV.AllOrders
