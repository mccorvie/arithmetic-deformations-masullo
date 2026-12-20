module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality.Defs
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality.Jets
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality.EstimateFlat
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality.Estimate

/-! Complete, Part II, Chapter 1.

Lemma II.1.4.3.1, p. 150 and Theorem II.1.4.3.2, pp. 150–151. Uniform cofinality of the diagonal
ideals `ρ(Gᵣ)` against the divided power filtration `r! 𝒥^{[r]}` on an `I`-crystalline normalized
prism of all orders. No `I`-adic completeness of the base is assumed, and every statement holds for
both choices `F` and `F⁺` of the Adams algebra (`Choice.primePower` and `Choice.all`).

The reduction `ρ : F → D = D_{K₀}(P₀)` is the bundled `Presentation.Reduction` of Equation
(II.1.4.3.9); the bounds are universally quantified over it, and over every presentation, so
uniformity in the scheme, the affine chart, the generating set and the cosimplicial degree is the
independence of the constants from `U` and `ρ`.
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

namespace Presentation
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u} (U : Presentation G R σ)
  (N : Normalized G) (ch : Choice)

section
private theorem p28ii143_level_le_smul (r c s : ℕ) (hrs : r ≤ s)
    (hd : r.factorial * c ∣ s.factorial) :
    U.pdLevels.level s ≤ (c : U.pdEnvelope.object) • U.pdLevels.level r := by
  obtain ⟨k, hk⟩ := hd
  rw [pdLevels_level, pdLevels_level]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have h : (c : U.pdEnvelope.object) • ((r.factorial : U.pdEnvelope.object) • y) ∈
      (c : U.pdEnvelope.object) • ((r.factorial : U.pdEnvelope.object) •
        U.pdEnvelope.object.dividedPowers.pdFiltration r) :=
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨y, U.pdEnvelope.object.dividedPowers.pdFiltration_antitone hrs hy, rfl⟩, rfl⟩
  rw [hk, Nat.cast_mul, Nat.cast_mul, smul_eq_mul, mul_comm _ (k : U.pdEnvelope.object),
    mul_comm (r.factorial : U.pdEnvelope.object), mul_assoc, mul_assoc]
  exact Ideal.mul_mem_left _ _ h
end

namespace Reduction
variable {U N ch}

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. If the integer `c` clears every rational jet of `F`
of order `r` into the polynomial image, as in (II.1.4.3.3), then `r! c 𝒥^{[r]} ⊆ ρ(Gᵣ)`. -/
theorem lemma_lower (ρ : U.Reduction N ch) {r c : ℕ} (hr : 0 < r) (hc : U.ClearsJets N ch r c) :
    (c : U.pdEnvelope.object) • U.pdLevels.level r ≤ (U.weighted N ch r).map ρ.hom :=
  ρ.lower_of_clearsJets r c hr hc

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. In particular `s! 𝒥^{[s]} ⊆ ρ(Gᵣ)` whenever
`s ≥ r` and `r! c ∣ s!`, which is (II.1.4.3.2). -/
theorem lemma_cofinal (ρ : U.Reduction N ch) {r c : ℕ} (hr : 0 < r) (hc : U.ClearsJets N ch r c)
    {s : ℕ} (hrs : r ≤ s) (hd : r.factorial * c ∣ s.factorial) :
    U.pdLevels.level s ≤ (U.weighted N ch r).map ρ.hom :=
  (p28ii143_level_le_smul U r c s hrs hd).trans (ρ.lemma_lower hr hc)

/-- Paper: Complete Theorem II.1.4.3.2, p. 150, lower half of (II.1.4.3.5). On an `I`-crystalline
normalized prism, `r! c_r 𝒥^{[r]} ⊆ ρ(Gᵣ)` with `c_r = (r-1)! ∏_{p ∈ S_r} p^{r-1}`, for every
presentation, either choice of Adams algebra, and every reduction `ρ`. -/
theorem uniform_lower (h : G.IsICrystalline) (ρ : U.Reduction N ch) (r : ℕ+) :
    (cofinalConstant h r : U.pdEnvelope.object) • U.pdLevels.level r.val ≤
      (U.weighted N ch r.val).map ρ.hom :=
  ρ.lemma_lower r.pos (U.clearsJets_cofinalConstant N ch h r)

/-- Paper: Complete Theorem II.1.4.3.2, p. 150, upper half of (II.1.4.3.5): `ρ(Gᵣ) ⊆ r! 𝒥^{[r]}`.
No crystallinity is needed. -/
theorem uniform_upper (ρ : U.Reduction N ch) (r : ℕ+) :
    (U.weighted N ch r.val).map ρ.hom ≤ U.pdLevels.level r.val :=
  ρ.upper r.val r.pos

/-- Paper: Complete Theorem II.1.4.3.2, p. 150, (II.1.4.3.5). Both inclusions at once. -/
theorem uniform_bounds (h : G.IsICrystalline) (ρ : U.Reduction N ch) (r : ℕ+) :
    (cofinalConstant h r : U.pdEnvelope.object) • U.pdLevels.level r.val ≤
        (U.weighted N ch r.val).map ρ.hom ∧
      (U.weighted N ch r.val).map ρ.hom ≤ U.pdLevels.level r.val :=
  ⟨ρ.uniform_lower h r, ρ.uniform_upper r⟩

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. For every `s ≥ r` with `r! c_r ∣ s!` we get
`s! 𝒥^{[s]} ⊆ ρ(Gᵣ)`, which is (II.1.4.3.2). -/
theorem uniform_cofinal (h : G.IsICrystalline) (ρ : U.Reduction N ch) (r s : ℕ+) (hrs : r ≤ s)
    (hd : r.val.factorial * cofinalConstant h r ∣ s.val.factorial) :
    U.pdLevels.level s.val ≤ (U.weighted N ch r.val).map ρ.hom :=
  ρ.lemma_cofinal r.pos (U.clearsJets_cofinalConstant N ch h r) hrs hd

/-- Paper: Complete Theorem II.1.4.3.2, p. 151. If `φ_p(I)A = I J_p` at every prime, then
`(2r-2)! 𝒥^{[r]}` replaces `c_r` in the lower bound: `r! (2r-2)! 𝒥^{[r]} ⊆ ρ(Gᵣ)`. -/
theorem factorization_lower
    (hf : ∀ p : Nat.Primes, G.I.map (G.psi p.val p.property.ne_zero) = G.I * G.J p.val)
    (ρ : U.Reduction N ch) (r : ℕ+) :
    ((2 * r.val - 2).factorial : U.pdEnvelope.object) • U.pdLevels.level r.val ≤
      (U.weighted N ch r.val).map ρ.hom :=
  ρ.lemma_lower r.pos (U.clearsJets_factorization N ch hf r)

/-- Paper: Complete Theorem II.1.4.3.2, p. 151. Under `φ_p(I)A = I J_p` at every prime, every
`s ≥ r` with `r! (2r-2)! ∣ s!` has `s! 𝒥^{[s]} ⊆ ρ(Gᵣ)`. -/
theorem factorization_cofinal
    (hf : ∀ p : Nat.Primes, G.I.map (G.psi p.val p.property.ne_zero) = G.I * G.J p.val)
    (ρ : U.Reduction N ch) (r s : ℕ+) (hrs : r ≤ s)
    (hd : r.val.factorial * (2 * r.val - 2).factorial ∣ s.val.factorial) :
    U.pdLevels.level s.val ≤ (U.weighted N ch r.val).map ρ.hom :=
  ρ.lemma_cofinal r.pos (U.clearsJets_factorization N ch hf r) hrs hd

/-- Paper: Complete Theorem II.1.4.3.2, p. 151. Under `φ_p(I)A = I J_p` at every prime, the single
index `s = 3r - 2` works: `(3r-2)! 𝒥^{[3r-2]} ⊆ ρ(Gᵣ)`. -/
theorem factorization_three_mul_sub_two
    (hf : ∀ p : Nat.Primes, G.I.map (G.psi p.val p.property.ne_zero) = G.I * G.J p.val)
    (ρ : U.Reduction N ch) (r : ℕ+) :
    U.pdLevels.level (3 * r.val - 2) ≤ (U.weighted N ch r.val).map ρ.hom := by
  have hr : 1 ≤ r.val := r.pos
  have hadd : r.val + (2 * r.val - 2) = 3 * r.val - 2 := by omega
  refine ρ.lemma_cofinal r.pos (U.clearsJets_factorization N ch hf r) (by omega) ?_
  rw [← hadd]
  exact Nat.factorial_mul_factorial_dvd_factorial_add r.val (2 * r.val - 2)

end Reduction
end Presentation

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. The index `s = r! c_r` is an admissible order, fixed
by the base alone: `r ≤ s` and `r! c_r ∣ s!`. -/
theorem exists_uniform_order (h : G.IsICrystalline) (r : ℕ+) :
    ∃ s : ℕ+, r ≤ s ∧ r.val.factorial * cofinalConstant h r ∣ s.val.factorial := by
  let m := r.val.factorial * cofinalConstant h r
  have hm : 0 < m := Nat.mul_pos (Nat.factorial_pos _) (cofinalConstant_pos h r)
  refine ⟨⟨m, hm⟩, ?_, Nat.dvd_factorial hm le_rfl⟩
  exact (Nat.self_le_factorial r.val).trans (Nat.le_mul_of_pos_right _ (cofinalConstant_pos h r))

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. Uniform cofinality: one admissible `s` chosen from
the base and `r` alone works simultaneously for every presentation (every affine chart, generating
set and cosimplicial degree), every reduction `ρ`, and both choices of the Adams algebra. -/
theorem uniform_cofinality (N : Normalized G) (h : G.IsICrystalline) (r s : ℕ+) (hrs : r ≤ s)
    (hd : r.val.factorial * cofinalConstant h r ∣ s.val.factorial) (ch : Choice)
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u} (U : Presentation G R σ)
    (ρ : U.Reduction N ch) :
    U.pdLevels.level s.val ≤ (U.weighted N ch r.val).map ρ.hom :=
  ρ.uniform_cofinal h r s hrs hd

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. Both inclusions of (II.1.4.3.5) and the cofinality
(II.1.4.3.2) with constants fixed before the presentation is chosen. -/
theorem uniform_order (N : Normalized G) (h : G.IsICrystalline) (r : ℕ+) :
    ∃ s : ℕ+, r ≤ s ∧ r.val.factorial * cofinalConstant h r ∣ s.val.factorial ∧
      ∀ (ch : Choice) {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u}
        (U : Presentation G R σ) (ρ : U.Reduction N ch),
        (cofinalConstant h r : U.pdEnvelope.object) • U.pdLevels.level r.val ≤
            (U.weighted N ch r.val).map ρ.hom ∧
          (U.weighted N ch r.val).map ρ.hom ≤ U.pdLevels.level r.val ∧
          U.pdLevels.level s.val ≤ (U.weighted N ch r.val).map ρ.hom := by
  obtain ⟨s, hrs, hd⟩ := exists_uniform_order h r
  exact ⟨s, hrs, hd, fun ch _ _ _ _ U ρ =>
    ⟨ρ.uniform_lower h r, ρ.uniform_upper r, ρ.uniform_cofinal h r s hrs hd⟩⟩

/-- Paper: Complete Theorem II.1.4.3.2, p. 151. Under `φ_p(I)A = I J_p` at every prime: the same
statement with `c_r = (2r-2)!`, and the single index `s = 3r - 2`, for every presentation, both
choices of the Adams algebra and every reduction. -/
theorem uniform_order_factorization (N : Normalized G)
    (hf : ∀ p : Nat.Primes, G.I.map (G.psi p.val p.property.ne_zero) = G.I * G.J p.val)
    (r : ℕ+) (ch : Choice) {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u}
    (U : Presentation G R σ) (ρ : U.Reduction N ch) :
    ((2 * r.val - 2).factorial : U.pdEnvelope.object) • U.pdLevels.level r.val ≤
        (U.weighted N ch r.val).map ρ.hom ∧
      (U.weighted N ch r.val).map ρ.hom ≤ U.pdLevels.level r.val ∧
      U.pdLevels.level (3 * r.val - 2) ≤ (U.weighted N ch r.val).map ρ.hom :=
  ⟨ρ.factorization_lower hf r, ρ.uniform_upper r, ρ.factorization_three_mul_sub_two hf r⟩

end Masullo.ADIV.AllOrders
