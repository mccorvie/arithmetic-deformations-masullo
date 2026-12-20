module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Bridge
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Witnesses
import Masullo.PartII.Chapter2.UncompletedSite_Imports

/-! # Substitution of variables on the uncompleted Adams algebras

Complete, Part II, §II.1.6.2, p. 155. A map `ρ : σ → τ` of variables, with `T_i ↦ T_{ρ(i)}`, acts
on the algebras `ADIV.AllOrders.adams N σ c K` and their ideals `G_r` whenever it carries `K` into
`K'`. Only the ideals enter, so no smoothness or finiteness of a presentation is assumed, in
contrast to `ADIV.AllOrders.Substitution`. The declarations live in the namespace of the canonical
base `Masullo.ADIV.AllOrders`. -/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders

open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A]

section Substitution

variable {G : Prism A} (N : Normalized G) {σ τ υ : Type u}

/-- A substitution of variables commutes with the `ψⁿ`. -/
theorem rename_polyPsi (ρ : σ → τ) (n : ℕ) (hn : n ≠ 0) (x : MvPolynomial σ A) :
    MvPolynomial.rename ρ (polyPsi G σ n hn x) =
      polyPsi G τ n hn (MvPolynomial.rename ρ x) := by
  have h : (MvPolynomial.rename (R := A) ρ).toRingHom.comp (polyPsi G σ n hn) =
      (polyPsi G τ n hn).comp (MvPolynomial.rename ρ).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [← MvPolynomial.algebraMap_eq, RingHom.comp_apply, polyPsi_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    · simp only [RingHom.comp_apply, polyPsi_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X, map_pow]
  exact RingHom.congr_fun h x

namespace Normalized

/-- A substitution of variables preserves the denominators `S`. -/
theorem denoms_le_comap (ρ : σ → τ) :
    Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms ≤
      (Algebra.algebraMapSubmonoid (MvPolynomial τ A) N.denoms).comap
        (MvPolynomial.rename (R := A) ρ).toRingHom := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, ((MvPolynomial.rename ρ).commutes x).symm⟩

/-- A substitution of variables preserves the denominators at `p`. -/
theorem primeDenoms_le_comap (ρ : σ → τ) (p : Nat.Primes) :
    Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p) ≤
      (Algebra.algebraMapSubmonoid (MvPolynomial τ A) (N.primeDenoms p)).comap
        (MvPolynomial.rename (R := A) ρ).toRingHom := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, ((MvPolynomial.rename ρ).commutes x).symm⟩

/-- Paper: Complete §II.1.6.2, p. 155. The map `S⁻¹P → S⁻¹P'` given by a substitution of
variables. -/
@[expose] def renameLocalization (ρ : σ → τ) :
    Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms) →+*
      Localization (Algebra.algebraMapSubmonoid (MvPolynomial τ A) N.denoms) :=
  IsLocalization.map _ (MvPolynomial.rename (R := A) ρ).toRingHom (N.denoms_le_comap ρ)

/-- On polynomials the localized substitution is the substitution. -/
theorem renameLocalization_algebraMap (ρ : σ → τ) (x : MvPolynomial σ A) :
    N.renameLocalization ρ (algebraMap _ _ x) = algebraMap _ _ (MvPolynomial.rename ρ x) :=
  IsLocalization.map_eq (N.denoms_le_comap ρ) x

private def renamePrime (ρ : σ → τ) (p : Nat.Primes) :
    Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p)) →+*
      Localization (Algebra.algebraMapSubmonoid (MvPolynomial τ A) (N.primeDenoms p)) :=
  IsLocalization.map _ (MvPolynomial.rename (R := A) ρ).toRingHom (N.primeDenoms_le_comap ρ p)

private theorem renamePrime_algebraMap (ρ : σ → τ) (p : Nat.Primes) (x : MvPolynomial σ A) :
    N.renamePrime ρ p (algebraMap _ _ x) = algebraMap _ _ (MvPolynomial.rename ρ x) :=
  IsLocalization.map_eq (N.primeDenoms_le_comap ρ p) x

private theorem renamePrime_fraction (ρ : σ → τ) (p : Nat.Primes) (x : MvPolynomial σ A) :
    N.renamePrime ρ p (primeFraction N σ p x) =
      primeFraction N τ p (MvPolynomial.rename ρ x) := by
  rw [primeFraction, primeFraction, renamePrime, IsLocalization.map_mk']
  exact congrArg₂ (IsLocalization.mk' _) (rename_polyPsi ρ p.val _ x)
    (Subtype.ext ((MvPolynomial.rename ρ).commutes (N.d p.val)))

private theorem renamePrime_phi (ρ : σ → τ) (p : Nat.Primes) (z) :
    N.renamePrime ρ p (primePhi N σ p z) = primePhi N τ p (N.renamePrime ρ p z) := by
  have h : (N.renamePrime ρ p).comp (primePhi N σ p) =
      (primePhi N τ p).comp (N.renamePrime ρ p) := by
    apply IsLocalization.ringHom_ext
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, primePhi_algebraMap, renamePrime_algebraMap, rename_polyPsi]
  exact RingHom.congr_fun h z

private theorem renamePrime_delta (ρ : σ → τ) (p : Nat.Primes) (z) :
    N.renamePrime ρ p (primeDelta N σ p z) = primeDelta N τ p (N.renamePrime ρ p z) := by
  have hp : IsUnit (p.val : Localization
      (Algebra.algebraMapSubmonoid (MvPolynomial τ A) (N.primeDenoms p))) := by
    have := IsLocalization.map_units (Localization
      (Algebra.algebraMapSubmonoid (MvPolynomial τ A) (N.primeDenoms p))) (⟨_, (p.val : A),
      Submonoid.subset_closure (Or.inl rfl), rfl⟩ :
        Algebra.algebraMapSubmonoid (MvPolynomial τ A) (N.primeDenoms p))
    simpa only [map_natCast] using this
  have h := N.renamePrime_phi ρ p z
  rw [primePhi_eq, primePhi_eq, map_add, map_pow, map_mul, map_natCast] at h
  exact hp.mul_left_cancel (add_left_cancel h)

private theorem renamePrime_mem {K : Ideal (MvPolynomial σ A)} {K' : Ideal (MvPolynomial τ A)}
    {ρ : σ → τ} (hρ : K ≤ K'.comap (MvPolynomial.rename (R := A) ρ)) (p : Nat.Primes)
    {z} (hz : z ∈ primeFractions N σ p K) : N.renamePrime ρ p z ∈ primeFractions N τ p K' := by
  let B : Subalgebra (MvPolynomial σ A)
      (Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))) :=
    { (primeFractions N τ p K').toSubring.comap (N.renamePrime ρ p) with
      algebraMap_mem' := fun x => by
        change N.renamePrime ρ p (algebraMap _ _ x) ∈ primeFractions N τ p K'
        rw [renamePrime_algebraMap]
        exact Subalgebra.algebraMap_mem _ _ }
  refine (sInf_le ⟨fun x hx => ?_, fun y hy => ?_⟩ : primeFractions N σ p K ≤ B) hz
  · change N.renamePrime ρ p (primeFraction N σ p x) ∈ primeFractions N τ p K'
    rw [renamePrime_fraction]
    exact Algebra.mem_sInf.mpr fun T hT => hT.1 _ (hρ hx)
  · change N.renamePrime ρ p (primeDelta N σ p y) ∈ primeFractions N τ p K'
    rw [renamePrime_delta]
    exact Algebra.mem_sInf.mpr fun T hT => hT.2 _ (Algebra.mem_sInf.mp hy T hT)

private theorem rename_include (ρ : σ → τ) (p : Nat.Primes) (z) :
    N.renameLocalization ρ (primeInclude N σ p z) =
      primeInclude N τ p (N.renamePrime ρ p z) := by
  have h : (N.renameLocalization ρ).comp (primeInclude N σ p).toRingHom =
      (primeInclude N τ p).toRingHom.comp (N.renamePrime ρ p) := by
    apply IsLocalization.ringHom_ext
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      renamePrime_algebraMap, renameLocalization_algebraMap]
  exact RingHom.congr_fun h z

private theorem fractions_mapsTo {K : Ideal (MvPolynomial σ A)} {K' : Ideal (MvPolynomial τ A)}
    {ρ : σ → τ} (hρ : K ≤ K'.comap (MvPolynomial.rename (R := A) ρ)) {z}
    (hz : z ∈ fractions N σ K) : N.renameLocalization ρ z ∈ fractions N τ K' := by
  let B : Subalgebra (MvPolynomial σ A)
      (Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)) :=
    { (fractions N τ K').toSubring.comap (N.renameLocalization ρ) with
      algebraMap_mem' := fun x => by
        change N.renameLocalization ρ (algebraMap _ _ x) ∈ fractions N τ K'
        rw [renameLocalization_algebraMap]
        exact Subalgebra.algebraMap_mem _ _ }
  refine (Algebra.adjoin_le (Set.iUnion_subset fun p => ?_) : fractions N σ K ≤ B) hz
  rintro _ ⟨w, hw, rfl⟩
  change N.renameLocalization ρ (primeInclude N σ p w) ∈ fractions N τ K'
  rw [rename_include]
  exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _, N.renamePrime_mem hρ p hw, rfl⟩)

/-- The localized substitution is `A`-linear. -/
theorem renameLocalization_scalar (ρ : σ → τ) (x : A) :
    N.renameLocalization ρ (algebraMap A _ x) = algebraMap A _ x :=
  (N.renameLocalization_algebraMap ρ (algebraMap A _ x)).trans
    (congrArg (algebraMap _ _) ((MvPolynomial.rename ρ).commutes x))

/-- Paper: Complete §II.1.6.2, p. 155. A substitution carrying `K` into `K'` carries the Adams
algebra of `K` into that of `K'`, since it commutes with the Adams operations. -/
theorem renameLocalization_mem (k : Choice) {K : Ideal (MvPolynomial σ A)}
    {K' : Ideal (MvPolynomial τ A)} {ρ : σ → τ}
    (hρ : K ≤ K'.comap (MvPolynomial.rename (R := A) ρ))
    {z} (hz : z ∈ adams N σ k K) : N.renameLocalization ρ z ∈ adams N τ k K' := by
  cases k with
  | primePower => exact N.fractions_mapsTo hρ hz
  | all =>
    refine MixedOrders.mapsTo_fractions (mixed_isUnit N σ) (mixed_isUnit N τ)
      { N.renameLocalization ρ with commutes' := N.renameLocalization_scalar ρ }
      (MvPolynomial.rename ρ) (N.renameLocalization_algebraMap ρ)
      (fun _ => N.fractions_mapsTo hρ) hρ (fun n hn x => ?_) hz
    rw [psiNat_of_ne G σ (Nat.ne_zero_of_lt hn.1), psiNat_of_ne G τ (Nat.ne_zero_of_lt hn.1),
      rename_polyPsi]

/-- Paper: Complete §II.1.6.2, p. 155. The map of Adams algebras given by a substitution of
variables that carries `K` into `K'`. -/
@[expose] def adamsMap (k : Choice) {K : Ideal (MvPolynomial σ A)}
    {K' : Ideal (MvPolynomial τ A)} (ρ : σ → τ)
    (hρ : K ≤ K'.comap (MvPolynomial.rename (R := A) ρ)) :
    adams N σ k K →ₐ[A] adams N τ k K' where
  toFun z := ⟨N.renameLocalization ρ z.val, N.renameLocalization_mem k hρ z.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)
  commutes' x := Subtype.ext (N.renameLocalization_scalar ρ x)

/-- Characterizing lemma for `adamsMap`: it is the localized substitution. -/
theorem adamsMap_val (k : Choice) {K : Ideal (MvPolynomial σ A)}
    {K' : Ideal (MvPolynomial τ A)} (ρ : σ → τ)
    (hρ : K ≤ K'.comap (MvPolynomial.rename (R := A) ρ)) (z : adams N σ k K) :
    (N.adamsMap k ρ hρ z).val = N.renameLocalization ρ z.val := by rfl

/-- The identity substitution induces the identity. -/
theorem renameLocalization_id :
    N.renameLocalization (id : σ → σ) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, renameLocalization_algebraMap, MvPolynomial.rename_id_apply,
    RingHom.id_apply]

/-- Substitutions compose strictly. -/
theorem renameLocalization_comp (ρ : σ → τ) (ρ' : τ → υ) :
    N.renameLocalization (ρ' ∘ ρ) =
      (N.renameLocalization ρ').comp (N.renameLocalization ρ) := by
  apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, renameLocalization_algebraMap, MvPolynomial.rename_rename]

private theorem jet_rename {K : Ideal (MvPolynomial σ A)} {K' : Ideal (MvPolynomial τ A)}
    (hK : G.I.map (algebraMap A _) ≤ K) (hK' : G.I.map (algebraMap A _) ≤ K') {ρ : σ → τ}
    (hρ : K ≤ K'.comap (MvPolynomial.rename (R := A) ρ)) {r s : ℕ+} (h : s ≤ r) (z)
    (hz : N.evaluateJet hK r z = 0) : N.evaluateJet hK' s (N.renameLocalization ρ z) = 0 := by
  have hp : K ^ r.val ≤ (K' ^ s.val).comap (MvPolynomial.rename (R := A) ρ).toRingHom :=
    (Ideal.pow_right_mono hρ _).trans ((Ideal.le_comap_pow _ _).trans
      (Ideal.comap_mono (Ideal.pow_le_pow_right h)))
  let q := Ideal.quotientMap _ (MvPolynomial.rename (R := A) ρ).toRingHom hp
  let t := (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) q.toIntAlgHom).toRingHom
  have he : (N.evaluateJet hK' s).comp (N.renameLocalization ρ) =
      t.comp (N.evaluateJet hK r) := by
    apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, renameLocalization_algebraMap, evaluateJet_algebraMap]
    change _ = (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) q.toIntAlgHom) (1 ⊗ₜ _)
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  exact (RingHom.congr_fun he z).trans ((congrArg t hz).trans (map_zero t))

/-- Paper: Complete §II.1.6.2, p. 155. Substitutions preserve the filtration by order over `ℚ`,
hence carry `G_r` into `G_s` for `s ≤ r`. -/
theorem adamsMap_level (k : Choice) {K : Ideal (MvPolynomial σ A)}
    {K' : Ideal (MvPolynomial τ A)} (hK : G.I.map (algebraMap A _) ≤ K)
    (hK' : G.I.map (algebraMap A _) ≤ K') (ρ : σ → τ)
    (hρ : K ≤ K'.comap (MvPolynomial.rename (R := A) ρ)) {r s : ℕ+} (h : s ≤ r) :
    N.factorialLevel k hK r ≤
      (N.factorialLevel k hK' s).comap (N.adamsMap k ρ hρ).toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, factorialLevel, factorialLevel, Ideal.map_mul, Ideal.map_map]
  refine Ideal.mul_mono ?_ (Ideal.map_le_iff_le_comap.mpr fun z hz => ?_)
  · rw [show (N.adamsMap k ρ hρ).toRingHom.comp (algebraMap A _) = algebraMap A _ from
      (N.adamsMap k ρ hρ).comp_algebraMap]
    exact Ideal.map_mono (G.factorialIdeal_antitone h)
  · exact N.jet_rename hK hK' hρ h z.val hz

end Normalized

end Substitution

end Masullo.ADIV.AllOrders
