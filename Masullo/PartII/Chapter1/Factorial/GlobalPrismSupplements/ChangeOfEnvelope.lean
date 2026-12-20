module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Presentations
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Generators

/-! Complete, Part II, Chapter 1.

Corollary II.1.4.1.3, p. 147. Change of envelope on a global prism: the tensor product of the
primewise envelopes, its `S`-torsion, and the filtered identification with the prime-power
Adams algebra, compatibly with substitutions.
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
namespace Presentation
variable {R : Type*} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type w} (U : Presentation G R σ)
variable (N : Normalized G)
local notation "Pol" => MvPolynomial σ A
local notation "F₁" => adams N σ Choice.primePower U.K

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The image of the fraction algebra at p lies in
the prime-power Adams algebra. -/
theorem primeInclude_mem (p : Nat.Primes) (z : primeFractions N σ p U.K) :
    primeInclude N σ p z.val ∈ F₁ :=
  Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, z.val, z.property, rfl⟩)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The pth factor of the multiplication map
μ : D → F. -/
@[expose] def primeInclusion (p : Nat.Primes) : primeFractions N σ p U.K →ₐ[Pol] F₁ :=
  ((primeInclude N σ p).comp (primeFractions N σ p U.K).val).codRestrict _
    (U.primeInclude_mem N p)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The pth tensor factor F_p as a P-algebra object. -/
@[expose] def primeObj (p : Nat.Primes) : CommAlgCat.{max u w} Pol :=
  CommAlgCat.of Pol (primeFractions N σ p U.K)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The tensor product D = ⨂_{P, p} F_p of the
primewise envelopes, formed as the coproduct of P-algebras. -/
@[expose] def tensor : CommAlgCat.{max u w} Pol := ∐ U.primeObj N

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The inclusion of the pth tensor factor. -/
@[expose] def tensorInclusion (p : Nat.Primes) :
    primeFractions N σ p U.K →ₐ[Pol] U.tensor N :=
  (Sigma.ι (U.primeObj N) p).hom

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Multiplication of fractions μ : D → F. -/
@[expose] def tensorMul : U.tensor N →ₐ[Pol] F₁ :=
  (Sigma.desc fun p : Nat.Primes => CommAlgCat.ofHom (U.primeInclusion N p)).hom

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. On the pth factor μ is the inclusion of the
fractions at p. -/
theorem tensorMul_inclusion (p : Nat.Primes) (z : primeFractions N σ p U.K) :
    U.tensorMul N (U.tensorInclusion N p z) = U.primeInclusion N p z :=
  ConcreteCategory.congr_hom
    (Sigma.ι_comp_desc (fun p : Nat.Primes => CommAlgCat.ofHom (U.primeInclusion N p)) p) z

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The S-torsion D[S-tors] = {z : sz = 0 for some
s ∈ S}. -/
@[expose] def torsion : Ideal (U.tensor N) :=
  Submodule.torsion' (U.tensor N) (U.tensor N) (Algebra.algebraMapSubmonoid Pol N.denoms)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Membership in the S-torsion, written with the
denominators of the base. -/
theorem mem_torsion_iff (z : U.tensor N) : z ∈ U.torsion N ↔
    ∃ a ∈ N.denoms, algebraMap Pol (U.tensor N) (algebraMap A Pol a) * z = 0 := by
  constructor
  · rintro ⟨⟨_, a, ha, rfl⟩, hz⟩
    exact ⟨a, ha, (Algebra.smul_def _ _).symm.trans hz⟩
  · rintro ⟨a, ha, hz⟩
    exact ⟨⟨_, a, ha, rfl⟩, (Algebra.smul_def _ _).trans hz⟩

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The rational jet of order r as a P-algebra. -/
@[expose, instance_reducible] def jetAlgebra (r : ℕ) :
    Algebra Pol (ℚ ⊗[ℤ] (Pol ⧸ U.K ^ r)) := (U.polyJet r).toAlgebra

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Evaluation of the fractions at p in the rational
jet of order r. -/
@[expose] def primeEval (p : Nat.Primes) (r : ℕ) :
    letI := U.jetAlgebra r
    primeFractions N σ p U.K →ₐ[Pol] ℚ ⊗[ℤ] (Pol ⧸ U.K ^ r) :=
  letI := U.jetAlgebra r
  { ((U.tau N r).comp (primeInclude N σ p).toRingHom).comp
      (primeFractions N σ p U.K).val.toRingHom with
    commutes' := fun x =>
      (congrArg (U.tau N r) ((primeInclude N σ p).commutes x)).trans (U.tau_algebraMap N r x) }

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Evaluation D → (P/Kʳ)_ℚ, defined factorwise and
so without reference to μ. -/
@[expose] def tensorEval (r : ℕ) : U.tensor N →+* ℚ ⊗[ℤ] (Pol ⧸ U.K ^ r) :=
  letI := U.jetAlgebra r
  (Sigma.desc fun p : Nat.Primes => CommAlgCat.ofHom (U.primeEval N p r)).hom.toRingHom

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Factorwise evaluation agrees with evaluation
through μ, so the two definitions of Mᵣ on D coincide. -/
theorem tensorEval_eq (r : ℕ) :
    U.tensorEval N r = (U.eta N .primePower r).comp (U.tensorMul N).toRingHom := by
  let := U.jetAlgebra r
  let e : F₁ →ₐ[Pol] ℚ ⊗[ℤ] (Pol ⧸ U.K ^ r) :=
    { U.eta N .primePower r with commutes' := fun x => U.tau_algebraMap N r x }
  have h : (Sigma.desc fun p : Nat.Primes => CommAlgCat.ofHom (U.primeEval N p r)) =
      (Sigma.desc fun p : Nat.Primes => CommAlgCat.ofHom (U.primeInclusion N p)) ≫
        CommAlgCat.ofHom e := by
    refine Sigma.hom_ext _ _ fun p => ?_
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
    rfl
  exact RingHom.ext fun z => ConcreteCategory.congr_hom h z

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Evaluation in the rational jet kills the
S-torsion, since S maps to units. -/
theorem torsion_le_ker (r : ℕ) : U.torsion N ≤ RingHom.ker (U.tensorEval N r) := by
  intro z hz
  obtain ⟨a, ha, h⟩ := (U.mem_torsion_iff N z).mp hz
  have hu : IsUnit (U.tensorEval N r (algebraMap Pol (U.tensor N) (algebraMap A Pol a))) := by
    rw [tensorEval_eq, RingHom.comp_apply]
    have he : (U.tensorMul N).toRingHom (algebraMap Pol (U.tensor N) (algebraMap A Pol a)) =
        algebraMap Pol F₁ (algebraMap A Pol a) := (U.tensorMul N).commutes _
    rw [he]
    have hv := U.polyJet_isUnit N r ⟨_, a, ha, rfl⟩
    rw [← U.tau_algebraMap N r] at hv
    exact hv
  refine hu.mul_left_cancel ?_
  rw [← map_mul, h, map_zero, mul_zero]

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The quotient D → D/D[S-tors]. -/
@[expose] def reduce : U.tensor N →ₐ[Pol] U.tensor N ⧸ U.torsion N :=
  Ideal.Quotient.mkₐ Pol (U.torsion N)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Evaluation descends to the quotient by the
S-torsion. -/
@[expose] def reducedEval (r : ℕ) :
    (U.tensor N ⧸ U.torsion N) →+* ℚ ⊗[ℤ] (Pol ⧸ U.K ^ r) :=
  Ideal.Quotient.lift (U.torsion N) (U.tensorEval N r) fun _ hz => U.torsion_le_ker N r hz

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The descended evaluation computes the same
values. -/
theorem reducedEval_reduce (r : ℕ) (z : U.tensor N) :
    U.reducedEval N r (U.reduce N z) = U.tensorEval N r z := by rfl

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The filtration bᵣMᵣ formed on D itself. -/
@[expose] def tensorWeighted (r : ℕ) : Ideal (U.tensor N) :=
  weightedKernel (algebraMap Pol (U.tensor N) (algebraMap A Pol (N.b r))) (U.tensorEval N r)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The filtration bᵣMᵣ formed on D/D[S-tors]. -/
@[expose] def reducedWeighted (r : ℕ) : Ideal (U.tensor N ⧸ U.torsion N) :=
  weightedKernel (U.reduce N (algebraMap Pol (U.tensor N) (algebraMap A Pol (N.b r))))
    (U.reducedEval N r)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Multiplication of fractions is surjective: the
prime-power Adams algebra is generated by the primewise fractions. -/
theorem tensorMul_surjective : Function.Surjective (U.tensorMul N) := by
  have h : fractions N σ U.K ≤ ((Subalgebra.val F₁).comp (U.tensorMul N)).range := by
    refine Algebra.adjoin_le (Set.iUnion_subset fun p => ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨U.tensorInclusion N p ⟨z, hz⟩,
      congrArg Subtype.val (U.tensorMul_inclusion N p ⟨z, hz⟩)⟩
  intro y
  obtain ⟨z, hz⟩ := h y.property
  exact ⟨z, Subtype.ext hz⟩

section

private theorem sw339_28_tensor_mem (B : Subalgebra Pol (U.tensor N))
    (hB : ∀ p z, U.tensorInclusion N p z ∈ B) (z : U.tensor N) : z ∈ B := by
  let f (p : Nat.Primes) : U.primeObj N p ⟶ CommAlgCat.of Pol B :=
    CommAlgCat.ofHom ((U.tensorInclusion N p).codRestrict B (hB p))
  let i : CommAlgCat.of Pol B ⟶ U.tensor N := CommAlgCat.ofHom B.val
  have h : Sigma.desc f ≫ i = 𝟙 (U.tensor N) := by
    refine Sigma.hom_ext _ _ fun p => ?_
    rw [Sigma.ι_comp_desc_assoc]
    exact (show f p ≫ i = Sigma.ι (U.primeObj N) p from rfl).trans
      (Category.comp_id (Sigma.ι (U.primeObj N) p)).symm
  have hz : ((Sigma.desc f).hom z : U.tensor N) = z := ConcreteCategory.congr_hom h z
  exact hz ▸ ((Sigma.desc f).hom z).property

private theorem sw339_28_tensor_clear (z : U.tensor N) :
    ∃ d ∈ Algebra.algebraMapSubmonoid Pol N.denoms, ∃ x : Pol,
      algebraMap Pol (U.tensor N) d * z = algebraMap Pol (U.tensor N) x := by
  let B : Subalgebra Pol (U.tensor N) := ⊥
  let M := Algebra.algebraMapSubmonoid Pol N.denoms
  let hM : M.map (algebraMap Pol (U.tensor N)) ≤ B.toSubmonoid := by
    rintro _ ⟨d, _, rfl⟩
    exact B.algebraMap_mem d
  have h := U.sw339_28_tensor_mem N (B.saturation _ hM) (fun p y => ?_) z
  · obtain ⟨_, ⟨d, hd, rfl⟩, x, hx⟩ := h
    exact ⟨d, hd, x, hx.symm⟩
  · obtain ⟨⟨x, d⟩, hx⟩ := IsLocalization.surj
      (Algebra.algebraMapSubmonoid Pol (N.primeDenoms p)) y.val
    refine ⟨_, ⟨d.val, algebraMapSubmonoid_le N σ p d.property, rfl⟩, x, ?_⟩
    have hy : algebraMap Pol (primeFractions N σ p U.K) d.val * y =
        algebraMap Pol (primeFractions N σ p U.K) x :=
      Subtype.ext ((mul_comm _ _).trans hx)
    change algebraMap Pol (U.tensor N) x =
      algebraMap Pol (U.tensor N) d.val * U.tensorInclusion N p y
    simpa only [map_mul, AlgHom.commutes] using
      (congrArg (U.tensorInclusion N p) hy).symm

end

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The kernel of μ is precisely the S-torsion. -/
theorem ker_tensorMul : RingHom.ker (U.tensorMul N) = U.torsion N := by
  let M := Algebra.algebraMapSubmonoid Pol N.denoms
  let L := Localization M
  let f : U.tensor N →ₐ[Pol] L := (Subalgebra.val F₁).comp (U.tensorMul N)
  ext z
  constructor
  · intro hz
    have hz' : f z = 0 := congrArg Subtype.val (RingHom.mem_ker.mp hz)
    obtain ⟨d, hd, x, hx⟩ := U.sw339_28_tensor_clear N z
    have hx' : algebraMap Pol L x = 0 := by
      rw [← f.commutes, ← hx, map_mul, hz', mul_zero]
    obtain ⟨e, he⟩ := (IsLocalization.map_eq_zero_iff M L x).mp hx'
    obtain ⟨a, ha, ha'⟩ := M.mul_mem e.property hd
    refine (U.mem_torsion_iff N z).mpr ⟨a, ha, ?_⟩
    rw [ha', map_mul, mul_assoc, hx, ← map_mul, he, map_zero]
  · intro hz
    obtain ⟨a, ha, hz⟩ := (U.mem_torsion_iff N z).mp hz
    have hu : IsUnit (algebraMap Pol L (algebraMap A Pol a)) :=
      IsLocalization.map_units L (⟨_, a, ha, rfl⟩ : M)
    apply RingHom.mem_ker.mpr
    apply Subtype.ext
    have h := congrArg f hz
    rw [map_mul, f.commutes, map_zero] at h
    exact hu.mul_left_cancel (h.trans (mul_zero _).symm)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Change of envelope: D/D[S-tors] ≅ F. -/
@[expose] def changeEnvelope : (U.tensor N ⧸ U.torsion N) ≃ₐ[Pol] F₁ :=
  (Ideal.quotientEquivAlgOfEq Pol (U.ker_tensorMul N).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (U.tensorMul_surjective N))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The comparison is induced by multiplication of
fractions. -/
theorem changeEnvelope_reduce (z : U.tensor N) :
    U.changeEnvelope N (U.reduce N z) = U.tensorMul N z := by rfl

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The comparison matches the filtrations at every
index, so the two filtered algebras agree. -/
theorem changeEnvelope_weighted (r : ℕ) :
    (U.weighted N .primePower r).comap (U.changeEnvelope N) = U.reducedWeighted N r := by
  have hb : U.changeEnvelope N (U.reduce N (algebraMap Pol (U.tensor N) (algebraMap A Pol (N.b r)))) =
      algebraMap A F₁ (N.b r) := by
    rw [U.changeEnvelope_reduce N]
    refine (U.tensorMul N).commutes (algebraMap A Pol (N.b r)) |>.trans ?_
    exact Subtype.ext (IsScalarTower.algebraMap_apply A Pol _ _).symm
  have hη : ∀ x, U.eta N .primePower r (U.changeEnvelope N x) = U.reducedEval N r x := by
    intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    change U.eta N .primePower r (U.changeEnvelope N (U.reduce N z)) = _
    rw [U.changeEnvelope_reduce N]
    exact (RingHom.congr_fun (U.tensorEval_eq N r) z).symm
  ext x
  rw [Ideal.mem_comap]
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := (mem_weightedKernel_iff _ _ _).mp hx
    obtain ⟨x', hx'⟩ := (U.changeEnvelope N).surjective y
    refine (mem_weightedKernel_iff _ _ _).mpr ⟨x', ?_, ?_⟩
    · rw [← hη, hx', hy]
    · apply (U.changeEnvelope N).injective
      rw [map_mul, hb, hx', hxy]
  · intro hx
    obtain ⟨y, hy, rfl⟩ := (mem_weightedKernel_iff _ _ _).mp hx
    refine (mem_weightedKernel_iff _ _ _).mpr ⟨U.changeEnvelope N y, ?_, ?_⟩
    · rw [hη, hy]
    · rw [map_mul, hb]

section

/-- The denominators from the divisors at p, which suffice even for the δ-iterates. -/
private def sw339_28_powerDenoms (N : Normalized G) (p : Nat.Primes) : Submonoid A :=
  Submonoid.closure (Set.range fun a : ℕ => N.d (p.val ^ (a + 1)))

private theorem sw339_28_psi_dvd (p : Nat.Primes) {a : A}
    (ha : a ∈ sw339_28_powerDenoms N p) :
    ∃ b ∈ sw339_28_powerDenoms N p, G.psi p.val p.property.ne_zero a ∣ b := by
  let M := sw339_28_powerDenoms N p
  have h : M ≤ M.saturation.toSubmonoid.comap (G.psi p.val p.property.ne_zero).toMonoidHom := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submonoid.mem_saturation_iff_exists_dvd.mpr
      ⟨_, Submonoid.subset_closure ⟨j + 1, rfl⟩, psi_denom N p j⟩
  exact Submonoid.mem_saturation_iff_exists_dvd.mp (h ha)

private theorem sw339_28_delta_clear {L : Type*} [CommRing L] {p : ℕ} [Fact p.Prime] [DeltaRing p L]
    {u v z r x : L} (hv : v = DeltaRing.frobenius p L u * r) (hx : u * z = x) :
    u ^ p * v * DeltaRing.delta p z =
      r * (u ^ p * DeltaRing.delta p x - x ^ p * DeltaRing.delta p u) := by
  have h : DeltaRing.delta p x =
      DeltaRing.frobenius p L u * DeltaRing.delta p z + z ^ p * DeltaRing.delta p u := by
    rw [← hx, DeltaRing.delta_mul, DeltaRing.frobenius_apply]
    ring
  have hxpow : x ^ p = u ^ p * z ^ p := by rw [← hx, mul_pow]
  rw [hv, h, hxpow]
  ring

/-- Clear a primewise fraction using only the prime-power divisors. -/
private theorem sw339_28_prime_clear (p : Nat.Primes) (z : primeFractions N σ p U.K) :
    let L := Localization (Algebra.algebraMapSubmonoid Pol (N.primeDenoms p))
    ∃ a ∈ sw339_28_powerDenoms N p, ∃ x : Pol,
      algebraMap Pol L (algebraMap A Pol a) * z.val = algebraMap Pol L x := by
  intro L
  let i := algebraMap Pol L
  let j := i.comp (algebraMap A Pol)
  let M := sw339_28_powerDenoms N p
  let B : Subalgebra Pol L := ⊥
  let hM : M.map j ≤ B.toSubmonoid := by
    rintro _ ⟨a, _, rfl⟩
    exact B.algebraMap_mem (algebraMap A Pol a)
  let C := B.saturation (M.map j) hM
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨D, hφ, hδ, hpoly⟩ := PrimeReduction.localizedDelta_spec N σ p
  let := D
  have hC : primeFractions N σ p U.K ≤ C := by
    refine sInf_le ⟨fun x _ => ?_, ?_⟩
    · refine ⟨_, ⟨N.d p.val, Submonoid.subset_closure ⟨0, by simp only [zero_add, pow_one]⟩,
        rfl⟩, _, (mul_primeFraction N σ p x).symm⟩
    · rintro y ⟨_, ⟨a, ha, rfl⟩, x, hx⟩
      have hx' : i x = j a * y := hx
      obtain ⟨b, hb, c, hc⟩ := sw339_28_psi_dvd N p ha
      obtain ⟨dx, hdx⟩ := hpoly x
      obtain ⟨da, hda⟩ := hpoly (algebraMap A Pol a)
      have hdx' : DeltaRing.delta p.val (i x) = i dx := hdx
      have hda' : DeltaRing.delta p.val (j a) = i da := hda
      have hfa : DeltaRing.frobenius p.val L (j a) = j (G.psi p.val p.property.ne_zero a) := by
        have h := primePhi_algebraMap N σ p (algebraMap A Pol a)
        rw [polyPsi_C] at h
        exact (RingHom.congr_fun hφ (j a)).trans h
      have hv : j b = DeltaRing.frobenius p.val L (j a) * j c := by
        rw [hfa, ← map_mul, ← hc]
      let num := algebraMap A Pol c * ((algebraMap A Pol a) ^ p.val * dx - x ^ p.val * da)
      refine ⟨_, ⟨a ^ p.val * b, M.mul_mem (M.pow_mem ha _) hb, rfl⟩, num, ?_⟩
      change i num = j (a ^ p.val * b) * primeDelta N σ p y
      rw [← hδ y, map_mul j, map_pow j,
        sw339_28_delta_clear hv hx'.symm, hdx', hda']
      simp only [num, j, map_mul, map_sub, map_pow, RingHom.comp_apply]
  obtain ⟨_, ⟨a, ha, rfl⟩, x, hx⟩ := hC z.property
  exact ⟨a, ha, x, hx.symm⟩

private theorem sw339_28_primeInclusion_injective (p : Nat.Primes) :
    Function.Injective (U.primeInclusion N p) := by
  let := N.torsionFree
  have hreg : N.denoms ≤ nonZeroDivisors A := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ (⟨k, hk, rfl⟩ | ⟨n, hn, rfl⟩)
    · refine mem_nonZeroDivisors_iff_left.mpr fun x hx => ?_
      exact (IsAddTorsionFree.zsmul_eq_zero_iff_right hk).mp
        (by simpa only [zsmul_eq_mul] using hx)
    · exact (isLeftRegular_iff_isRegular.mp (N.regular n hn)).mem_nonZeroDivisors
  let M := Algebra.algebraMapSubmonoid Pol N.denoms
  have hi : Function.Injective (algebraMap Pol (Localization M)) := by
    apply IsLocalization.injective (M := M)
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    ext m
    apply mem_nonZeroDivisors_iff_left.mp (hreg ha)
    simpa only [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using congrArg (fun f : Pol => f.coeff m) hx
  have h : Function.Injective (primeInclude N σ p) := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq
      (Algebra.algebraMapSubmonoid Pol (N.primeDenoms p)) (primeInclude N σ p).toRingHom).mpr ?_
    intro x y
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
    exact ⟨fun h => ((primeInclude N σ p).commutes x).symm.trans
      ((congrArg (primeInclude N σ p) h).trans ((primeInclude N σ p).commutes y)),
      fun h => congrArg _ (hi h)⟩
  intro x y hxy
  exact Subtype.ext (h (congrArg Subtype.val hxy))

private theorem sw339_28_other_denoms (hs : G.Separated) (m : Ideal A) [m.IsPrime] :
    ∃ p : Nat.Primes, ∀ q : Nat.Primes, q ≠ p → sw339_28_powerDenoms N q ≤ m.primeCompl := by
  classical
  by_cases h : ∃ p : Nat.Primes, ∃ a : ℕ, N.d (p.val ^ (a + 1)) ∈ m
  · obtain ⟨p, a, ha⟩ := h
    refine ⟨p, fun q hqp => Submonoid.closure_le.mpr ?_⟩
    rintro _ ⟨b, rfl⟩ hb
    have hle (q : Nat.Primes) (j : ℕ) (hj : N.d (q.val ^ (j + 1)) ∈ m) :
        G.J (q.val ^ (j + 1)) ≤ m := by
      rw [← N.generates _ (Nat.one_lt_pow (Nat.succ_ne_zero j) q.property.one_lt),
        Ideal.span_singleton_le_iff_mem]
      exact hj
    apply Ideal.IsPrime.ne_top' (I := m)
    apply top_unique
    rw [← hs p q hqp.symm a b]
    exact sup_le (hle p a ha) (hle q b hb)
  · exact ⟨⟨2, Nat.prime_two⟩, fun q _ => Submonoid.closure_le.mpr
      (by rintro _ ⟨a, rfl⟩ ha; exact h ⟨q, a, ha⟩)⟩

private theorem sw339_28_clear_at_prime (hs : G.Separated) (m : Ideal Pol) [m.IsPrime]
    (z : U.tensor N) (hz : U.tensorMul N z = 0) :
    ∃ d ∉ m, algebraMap Pol (U.tensor N) d * z = 0 := by
  let mA := m.comap (algebraMap A Pol)
  have : mA.IsPrime := Ideal.comap_isPrime _ m
  obtain ⟨p, hp⟩ := sw339_28_other_denoms N hs mA
  let B := (U.tensorInclusion N p).range
  let M := m.primeCompl.map (algebraMap Pol (U.tensor N))
  let hM : M ≤ B.toSubmonoid := by
    rintro _ ⟨d, _, rfl⟩
    exact B.algebraMap_mem d
  have hq (q : Nat.Primes) (y : primeFractions N σ q U.K) :
      U.tensorInclusion N q y ∈ B.saturation M hM := by
    by_cases e : q = p
    · subst q
      exact Subalgebra.le_saturation ⟨y, rfl⟩
    · obtain ⟨a, ha, x, hx⟩ := U.sw339_28_prime_clear N q y
      refine ⟨_, ⟨algebraMap A Pol a, hp q e ha, rfl⟩, ?_⟩
      have he : algebraMap Pol (primeFractions N σ q U.K) (algebraMap A Pol a) * y =
          algebraMap Pol (primeFractions N σ q U.K) x := Subtype.ext hx
      have h := congrArg (U.tensorInclusion N q) he
      rw [map_mul, AlgHom.commutes, AlgHom.commutes] at h
      exact h.symm ▸ B.algebraMap_mem x
  obtain ⟨_, ⟨d, hd, rfl⟩, y, hy⟩ := U.sw339_28_tensor_mem N _ hq z
  have he : U.tensorInclusion N p y = algebraMap Pol (U.tensor N) d * z := hy
  have hg : U.primeInclusion N p y = 0 := by
    rw [← U.tensorMul_inclusion N p, he, map_mul, hz, mul_zero]
  have hy0 := U.sw339_28_primeInclusion_injective N p (hg.trans (map_zero _).symm)
  exact ⟨d, hd, hy.symm.trans (hy0 ▸ map_zero _)⟩

end

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. If the divisors belonging to distinct primes are
disjoint, multiplication of fractions is already bijective and D itself may be used. -/
theorem tensorMul_bijective (hs : G.Separated) : Function.Bijective (U.tensorMul N) := by
  refine ⟨(injective_iff_map_eq_zero (U.tensorMul N)).mpr ?_, U.tensorMul_surjective N⟩
  intro z hz
  let J := (⊥ : Submodule Pol (U.tensor N)).colon {z}
  have hJ : J = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hmJ⟩ := Ideal.exists_le_maximal J h
    have := hm.isPrime
    obtain ⟨d, hd, hz'⟩ := U.sw339_28_clear_at_prime N hs m z hz
    exact hd (hmJ (Submodule.mem_colon_singleton.mpr ((Submodule.mem_bot Pol).mpr
      ((Algebra.smul_def d z).trans hz'))))
  have hone : 1 ∈ J := (Ideal.eq_top_iff_one J).mp hJ
  simpa only [J, Submodule.mem_colon_singleton, Submodule.mem_bot, one_smul] using hone

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. In the disjoint case the filtration of F pulls
back to the filtration formed on D. -/
theorem tensorMul_weighted (hs : G.Separated) (r : ℕ) :
    (U.weighted N .primePower r).comap (U.tensorMul N) = U.tensorWeighted N r := by
  have hb : U.tensorMul N (algebraMap Pol (U.tensor N) (algebraMap A Pol (N.b r))) =
      algebraMap A F₁ (N.b r) :=
    ((U.tensorMul N).commutes _).trans
      (Subtype.ext (IsScalarTower.algebraMap_apply A Pol _ _).symm)
  have hη (z : U.tensor N) : U.eta N .primePower r (U.tensorMul N z) = U.tensorEval N r z :=
    (RingHom.congr_fun (U.tensorEval_eq N r) z).symm
  ext z
  rw [Ideal.mem_comap]
  constructor
  · intro hz
    obtain ⟨y, hy, hzy⟩ := (mem_weightedKernel_iff _ _ _).mp hz
    obtain ⟨x, hx⟩ := U.tensorMul_surjective N y
    refine (mem_weightedKernel_iff _ _ _).mpr ⟨x, ?_, ?_⟩
    · rw [← hη, hx, hy]
    · apply (U.tensorMul_bijective N hs).injective
      rw [map_mul, hb, hx, hzy]
  · intro hz
    obtain ⟨x, hx, rfl⟩ := (mem_weightedKernel_iff _ _ _).mp hz
    refine (mem_weightedKernel_iff _ _ _).mpr ⟨U.tensorMul N x, ?_, ?_⟩
    · rw [hη, hx]
    · rw [map_mul, hb]

end Presentation

section LocIncludeHelper
variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) R']
  {σ σ' : Type w} {U : Presentation G R σ} {U' : Presentation G R' σ'}

private theorem loc_include' (s : Substitution U U') (N : Normalized G) (p : Nat.Primes)
    (z : Localization
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))) :
    s.loc N.denoms (primeInclude N σ p z) = primeInclude N σ' p (s.loc (N.primeDenoms p) z) := by
  refine RingHom.congr_fun
    (f := (s.loc N.denoms).toRingHom.comp (primeInclude N σ p).toRingHom)
    (g := (primeInclude N σ' p).toRingHom.comp (s.loc (N.primeDenoms p)).toRingHom)
    (IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))
      (RingHom.ext fun x => ?_)) z
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Substitution.loc_algebraMap,
    AlgHom.commutes]

end LocIncludeHelper

namespace Substitution
variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) R']
  {σ σ' : Type w} {U : Presentation G R σ} {U' : Presentation G R' σ'}
  (N : Normalized G) (s : Substitution U U')
local notation "Pol" => MvPolynomial σ A

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The target tensor algebra viewed over the
source polynomial ring along the substitution. -/
@[expose, instance_reducible] def tensorAlgebra : Algebra Pol (U'.tensor N) :=
  ((algebraMap (MvPolynomial σ' A) (U'.tensor N)).comp s.hom.toRingHom).toAlgebra

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The pth factor of the map of tensor products
induced by a substitution. -/
@[expose] def primeMap (p : Nat.Primes) :
    letI := s.tensorAlgebra N
    primeFractions N σ p U.K →ₐ[Pol] U'.tensor N :=
  letI := s.tensorAlgebra N
  { (U'.tensorInclusion N p).toRingHom.comp
      (MixedOrders.restrict (s.loc (N.primeDenoms p))
        (s.mapsTo_primeFractions N p)).toRingHom with
    commutes' := fun x => by
      change U'.tensorInclusion N p ⟨s.loc (N.primeDenoms p) (algebraMap Pol _ x), _⟩ = _
      refine Eq.trans (congrArg (U'.tensorInclusion N p) (Subtype.ext ?_))
        ((U'.tensorInclusion N p).commutes (s.hom x))
      exact s.loc_algebraMap (N.primeDenoms p) x }

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The map of tensor products induced by a
substitution. -/
@[expose] def tensorMap : U.tensor N →+* U'.tensor N :=
  letI := s.tensorAlgebra N
  (Sigma.desc fun p : Nat.Primes => CommAlgCat.ofHom (s.primeMap N p)).hom.toRingHom

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. On the pth factor the induced map is the map of
fractions at p. -/
theorem tensorMap_inclusion (p : Nat.Primes) (z : primeFractions N σ p U.K) :
    s.tensorMap N (U.tensorInclusion N p z) = U'.tensorInclusion N p
      ⟨s.loc (N.primeDenoms p) z.val, s.mapsTo_primeFractions N p z.property⟩ := by
  let := s.tensorAlgebra N
  exact ConcreteCategory.congr_hom
    (Sigma.ι_comp_desc (fun p : Nat.Primes => CommAlgCat.ofHom (s.primeMap N p)) p) z

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Multiplication of fractions commutes with
substitutions. -/
theorem tensorMul_map (z : U.tensor N) :
    U'.tensorMul N (s.tensorMap N z) = s.map N .primePower (U.tensorMul N z) := by
  let := s.tensorAlgebra N
  let : Algebra (MvPolynomial σ A) (adams N σ' .primePower U'.K) :=
    ((algebraMap (MvPolynomial σ' A) (adams N σ' .primePower U'.K)).comp
      s.hom.toRingHom).toAlgebra
  let g' : U'.tensor N →ₐ[MvPolynomial σ A] adams N σ' .primePower U'.K :=
    { (U'.tensorMul N).toRingHom with
      commutes' := fun x => (U'.tensorMul N).commutes (s.hom x) }
  let gA : adams N σ .primePower U.K →ₐ[MvPolynomial σ A] adams N σ' .primePower U'.K :=
    { (s.map N .primePower).toRingHom with
      commutes' := fun x => Subtype.ext (s.loc_algebraMap N.denoms x) }
  have h : (Sigma.desc fun p : Nat.Primes => CommAlgCat.ofHom (s.primeMap N p)) ≫
        CommAlgCat.ofHom g' =
      (Sigma.desc fun p : Nat.Primes => CommAlgCat.ofHom (U.primeInclusion N p)) ≫
        CommAlgCat.ofHom gA := by
    refine Sigma.hom_ext _ _ fun p => ?_
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    apply Subtype.ext
    change (U'.tensorMul N (s.primeMap N p z)).val = (s.map N .primePower
      (U.primeInclusion N p z)).val
    have e1 : s.primeMap N p z = U'.tensorInclusion N p
        ⟨s.loc (N.primeDenoms p) z.val, s.mapsTo_primeFractions N p z.property⟩ := rfl
    rw [e1, U'.tensorMul_inclusion]
    change primeInclude N σ' p (s.loc (N.primeDenoms p) z.val) =
      s.loc N.denoms (primeInclude N σ p z.val)
    exact (loc_include' s N p z.val).symm
  exact ConcreteCategory.congr_hom h z

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. A substitution carries the S-torsion into the
S-torsion. -/
theorem torsion_le_comap : U.torsion N ≤ (U'.torsion N).comap (s.tensorMap N) := by
  intro z hz
  obtain ⟨a, ha, hz⟩ := (U.mem_torsion_iff N z).mp hz
  refine (U'.mem_torsion_iff N _).mpr ⟨a, ha, ?_⟩
  have hc : s.tensorMap N (algebraMap Pol (U.tensor N) (algebraMap A Pol a)) =
      algebraMap (MvPolynomial σ' A) (U'.tensor N) (algebraMap A (MvPolynomial σ' A) a) := by
    let := s.tensorAlgebra N
    have h1 := (Sigma.desc fun p : Nat.Primes => CommAlgCat.ofHom (s.primeMap N p)).hom.commutes
      (algebraMap A Pol a)
    refine h1.trans ?_
    exact congrArg (algebraMap (MvPolynomial σ' A) (U'.tensor N)) (s.hom.commutes a)
  rw [← hc, ← map_mul, hz, map_zero]

section WeightedHelpers
variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) R']
  {σ σ' : Type w} {U : Presentation G R σ} {U' : Presentation G R' σ'}

private theorem tensorMap_algebraMapA (s : Substitution U U') (N : Normalized G) (a : A) :
    s.tensorMap N (algebraMap (MvPolynomial σ A) (U.tensor N) (algebraMap A (MvPolynomial σ A) a)) =
      algebraMap (MvPolynomial σ' A) (U'.tensor N) (algebraMap A (MvPolynomial σ' A) a) := by
  let := s.tensorAlgebra N
  have h1 := (Sigma.desc fun p : Nat.Primes => CommAlgCat.ofHom (s.primeMap N p)).hom.commutes
    (algebraMap A (MvPolynomial σ A) a)
  refine h1.trans ?_
  exact congrArg (algebraMap (MvPolynomial σ' A) (U'.tensor N)) (s.hom.commutes a)

private theorem kernel_pow_le (s : Substitution U U') (r : ℕ) :
    U.K ^ r ≤ (U'.K ^ r).comap s.hom.toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr s.kernel) r

/-- The map of rational jets induced by a substitution. -/
private def jetMapAux (s : Substitution U U') (r : ℕ) :
    ℚ ⊗[ℤ] (MvPolynomial σ A ⧸ U.K ^ r) →+* ℚ ⊗[ℤ] (MvPolynomial σ' A ⧸ U'.K ^ r) :=
  (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ)
    (Ideal.quotientMapₐ (U'.K ^ r) (s.hom.restrictScalars ℤ) (kernel_pow_le s r))).toRingHom

private theorem tau_loc_aux (s : Substitution U U') (N : Normalized G) (r : ℕ)
    (z : Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)) :
    U'.tau N r (s.loc N.denoms z) = jetMapAux s r (U.tau N r z) := by
  refine RingHom.congr_fun
    (f := (U'.tau N r).comp (s.loc N.denoms).toRingHom)
    (g := (jetMapAux s r).comp (U.tau N r))
    (IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)
      (RingHom.ext fun x => ?_)) z
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Substitution.loc_algebraMap, Presentation.tau_algebraMap]
  simp only [Presentation.polyJet, jetMapAux, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.coe_id, id_eq]
  rfl

private theorem tensorEval_map_aux (s : Substitution U U') (N : Normalized G) (r : ℕ)
    (y : U.tensor N) :
    U'.tensorEval N r (s.tensorMap N y) = jetMapAux s r (U.tensorEval N r y) := by
  rw [U'.tensorEval_eq N r, U.tensorEval_eq N r]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [s.tensorMul_map N y]
  exact tau_loc_aux s N r _

end WeightedHelpers

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. A substitution preserves the filtration formed
on the tensor product. -/
theorem tensorWeighted_le_comap (r : ℕ) :
    U.tensorWeighted N r ≤ (U'.tensorWeighted N r).comap (s.tensorMap N) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_weightedKernel_iff _ _ _).mp hx
  refine (mem_weightedKernel_iff _ _ _).mpr ⟨s.tensorMap N y, ?_, ?_⟩
  · rw [tensorEval_map_aux s N r y, hy, map_zero]
  · rw [map_mul, tensorMap_algebraMapA s N (N.b r)]

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The induced map of the quotients by the
S-torsion. -/
@[expose] def reducedMap :
    (U.tensor N ⧸ U.torsion N) →+* (U'.tensor N ⧸ U'.torsion N) :=
  Ideal.quotientMap (U'.torsion N) (s.tensorMap N) (s.torsion_le_comap N)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The induced map commutes with the quotient maps. -/
theorem reducedMap_reduce (z : U.tensor N) :
    s.reducedMap N (U.reduce N z) = U'.reduce N (s.tensorMap N z) := by rfl

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The identifications are compatible with
substitutions, including those between the successive diagonals.
-- TODO(later): needs §II.2 for the assertion that they give the same site, crystals and
-- comparison maps. -/
theorem changeEnvelope_map (z : U.tensor N ⧸ U.torsion N) :
    U'.changeEnvelope N (s.reducedMap N z) = s.map N .primePower (U.changeEnvelope N z) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact s.tensorMul_map N z

end Substitution

end Masullo.ADIV.AllOrders
