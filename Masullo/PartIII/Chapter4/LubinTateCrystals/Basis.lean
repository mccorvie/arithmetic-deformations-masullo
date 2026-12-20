module

public import Masullo.PartIII.Chapter4.AdamsEnvelopes
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Masullo.PartIII.Chapter4.LubinTateCrystals.Basis_Imports

/-! Complete, Part III, Chapter 4, §III.4.3.2 and the first half of §III.4.3.3 (PDF pp. 327–329;
TeX lines 29425–29661), with the structure constants of §III.4.3.4 (p. 331, TeX 29818–29832).

* `DividedBasis`, `exists_dividedBasis`: Lemma III.4.3.2.1.
* `edgeMonomial`: the products `W_ν` on an edge (III.4.3.3.1).
* `envelope_direct`, `coefficient_extraction`, `tail_mem_orderIdeal`: Lemma III.4.3.3.1.
* `productCoeff`, `additionCoeff`: the coefficients `A^γ_{αβ}` and `C^ν_{αβ}`. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals

open NumberField IsDedekindDomain

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

/-! ### Substitution of variables on the envelopes -/

section EnvelopeMap

/-- The denominators `d_{v,j}` are preserved by a substitution of variables. -/
theorem allDenoms_rename_le {ι κ : Type} (φ : ι → κ) :
    allDenoms M ι ≤ (allDenoms M κ).comap (MvPolynomial.rename φ).toRingHom := by
  refine iSup_le fun v ↦ Submonoid.closure_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  change MvPolynomial.rename φ (MvPolynomial.C (M.divisionFactor v (j + 1))) ∈ allDenoms M κ
  rw [MvPolynomial.rename_C]
  exact le_iSup (fun u ↦ primeDenoms M u κ) v (Submonoid.subset_closure ⟨j, rfl⟩)

section EnvelopeMapHelpers

private theorem fkB_rename_primeDenoms_le {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) :
    primeDenoms M v ι ≤ (primeDenoms M v κ).comap (MvPolynomial.rename φ).toRingHom := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  change MvPolynomial.rename φ (MvPolynomial.C (M.divisionFactor v (j + 1))) ∈
    primeDenoms M v κ
  rw [MvPolynomial.rename_C]
  exact Submonoid.subset_closure ⟨j, rfl⟩

private theorem fkB_rename_polyFrobenius {ι κ : Type} (φ : ι → κ)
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

private def fkB_primeRename {ι κ : Type} (φ : ι → κ) (v : HeightOneSpectrum (𝓞 F)) :
    Localization (primeDenoms M v ι) →+* Localization (primeDenoms M v κ) :=
  IsLocalization.map _ (MvPolynomial.rename φ).toRingHom (fkB_rename_primeDenoms_le M φ v)

private theorem fkB_primeRename_divided {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (z : Localization (primeDenoms M v ι)) :
    fkB_primeRename M φ v (dividedFrobenius M v ι z) =
      dividedFrobenius M v κ (fkB_primeRename M φ v z) := by
  have hf : (fkB_primeRename M φ v).comp (locFrobenius M v ι) =
      (locFrobenius M v κ).comp (fkB_primeRename M φ v) := by
    apply IsLocalization.ringHom_ext (primeDenoms M v ι)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, fkB_primeRename, locFrobenius, IsLocalization.map_eq,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, fkB_rename_polyFrobenius]
  have hπ : fkB_primeRename M φ v (algebraMap (𝓞 H) _ (c.pi v)) =
      algebraMap (𝓞 H) _ (c.pi v) := by
    change fkB_primeRename M φ v (algebraMap P[ι] _ (MvPolynomial.C (PowerSeries.C (c.pi v)))) =
      algebraMap P[κ] _ (MvPolynomial.C (PowerSeries.C (c.pi v)))
    simp only [fkB_primeRename, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.rename_C]
  apply (existsUnique_dividedFrobenius M v κ (fkB_primeRename M φ v z)).unique _
    (existsUnique_dividedFrobenius M v κ _).exists.choose_spec
  have hz := congrArg (fkB_primeRename M φ v) (existsUnique_dividedFrobenius M v ι z).exists.choose_spec
  rw [map_mul, hπ, map_sub, map_pow, ← RingHom.comp_apply, hf, RingHom.comp_apply] at hz
  exact hz

private theorem fkB_primeRename_fraction {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (p : P[ι]) :
    fkB_primeRename M φ v (primeFraction M v p) = primeFraction M v (MvPolynomial.rename φ p) := by
  rw [fkB_primeRename, primeFraction, primeFraction, Localization.mk_eq_mk'_apply,
    Localization.mk_eq_mk'_apply, IsLocalization.map_mk']
  congr 1
  · exact fkB_rename_polyFrobenius M φ v p
  · exact Subtype.ext (MvPolynomial.rename_C φ _)

private theorem fkB_primeRename_mem {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (v : HeightOneSpectrum (𝓞 F))
    {z : Localization (primeDenoms M v ι)} (hz : z ∈ primeEnvelope M v K) :
    fkB_primeRename M φ v z ∈ primeEnvelope M v L := by
  rw [primeEnvelope, Algebra.mem_sInf] at hz ⊢
  rintro E ⟨hfrac, hdiv⟩
  let T : Subalgebra P[ι] (Localization (primeDenoms M v ι)) :=
    { E.toSubsemiring.comap (fkB_primeRename M φ v) with
      algebraMap_mem' := fun p ↦ by
        change fkB_primeRename M φ v (algebraMap P[ι] _ p) ∈ E
        rw [fkB_primeRename, IsLocalization.map_eq]
        exact E.algebraMap_mem _ }
  apply hz T
  constructor
  · intro p hp
    change fkB_primeRename M φ v (primeFraction M v p) ∈ E
    rw [fkB_primeRename_fraction]
    exact hfrac _ (Ideal.map_le_iff_le_comap.mp hKL hp)
  · intro y hy
    change fkB_primeRename M φ v (dividedFrobenius M v ι y) ∈ E
    rw [fkB_primeRename_divided]
    exact hdiv _ hy

private theorem fkB_rename_includePrimeLoc {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (z : Localization (primeDenoms M v ι)) :
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (allDenoms_rename_le M φ) (includePrimeLoc M v ι z) =
      includePrimeLoc M v κ (fkB_primeRename M φ v z) := by
  let f : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map _ (MvPolynomial.rename φ).toRingHom (allDenoms_rename_le M φ)
  have he : f.comp (includePrimeLoc M v ι).toRingHom =
      (includePrimeLoc M v κ).toRingHom.comp (fkB_primeRename M φ v) := by
    apply IsLocalization.ringHom_ext (primeDenoms M v ι)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, f, fkB_primeRename, IsLocalization.map_eq]
  exact DFunLike.congr_fun he z

private theorem fkB_rename_adamsEnvelope_mem {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (x : adamsEnvelope M K) :
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (allDenoms_rename_le M φ) x.val ∈ adamsEnvelope M L := by
  let f : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map _ (MvPolynomial.rename φ).toRingHom (allDenoms_rename_le M φ)
  let T : Subalgebra P[ι] (Localization (allDenoms M ι)) :=
    { (adamsEnvelope M L).toSubsemiring.comap f with
      algebraMap_mem' := fun p ↦ by
        change IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
          (allDenoms_rename_le M φ) (algebraMap P[ι] (Localization (allDenoms M ι)) p) ∈
            adamsEnvelope M L
        rw [IsLocalization.map_eq]
        exact (adamsEnvelope M L).algebraMap_mem _ }
  have hle : adamsEnvelope M K ≤ T := by
    rw [adamsEnvelope]
    apply Algebra.adjoin_le
    intro y hy
    obtain ⟨v, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    change IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (allDenoms_rename_le M φ) (includePrimeLoc M v ι z) ∈ adamsEnvelope M L
    rw [fkB_rename_includePrimeLoc]
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr
      ⟨v, _, fkB_primeRename_mem M φ hKL v hz, rfl⟩)
  exact hle x.property

end EnvelopeMapHelpers

/-- Paper: Complete §III.4.2.1, p. 310. A substitution of variables carrying `K` into `L` carries
the envelope `E(P, K)` into `E(P', L)`, since it commutes with every `ψ_v`. -/
theorem envelopeMap_mem {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (x : adamsEnvelope M K) :
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (allDenoms_rename_le M φ) x.val ∈ adamsEnvelope M L :=
  fkB_rename_adamsEnvelope_mem M φ hKL x

/-- Paper: Complete §III.4.2.1, p. 310. The map of envelopes `E(P, K) → E(P', L)` induced by a
substitution of variables. -/
def envelopeMap {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) : adamsEnvelope M K →+* adamsEnvelope M L :=
  ((IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
    (allDenoms_rename_le M φ)).comp (adamsEnvelope M K).val.toRingHom).codRestrict
      (adamsEnvelope M L).toSubring (envelopeMap_mem M φ hKL)

theorem envelopeMap_val {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (x : adamsEnvelope M K) :
    (envelopeMap M φ hKL x).val =
      IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (allDenoms_rename_le M φ) x.val := by rfl

theorem envelopeMap_algebraMap {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (p : P[ι]) :
    envelopeMap M φ hKL (algebraMap P[ι] (adamsEnvelope M K) p) =
      algebraMap P[κ] (adamsEnvelope M L) (MvPolynomial.rename φ p) := by
  apply Subtype.ext
  rw [envelopeMap_val]
  have h : (algebraMap P[ι] (adamsEnvelope M K) p).val =
      algebraMap P[ι] (Localization (allDenoms M ι)) p := rfl
  rw [h]
  exact IsLocalization.map_eq (allDenoms_rename_le M φ) p

section OrderHelpers

private theorem fkB_divisionFactor_constantCoeff_ne_zero (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (M.divisionFactor v (j + 1)).constantCoeff ≠ 0 := by
  rw [M.divisionFactor_constantCoeff]
  apply (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).injective).mpr
  intro h
  have hspan := c.generates v
  rw [h, Ideal.span_singleton_zero] at hspan
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm

private theorem fkB_allDenoms_units_of_nilpotent_h {ι A : Type} [CommRing A]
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
  apply IsNilpotent.isUnit_add_left_of_commute _ (hc _ (fkB_divisionFactor_constantCoeff_ne_zero M v j))
    (Commute.all _ _)
  obtain ⟨n, hn⟩ := hh
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

private theorem fkB_allDenoms_units_mod_pow {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (s : allDenoms M ι) :
    IsUnit ((Algebra.TensorProduct.includeLeft :
        (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H).toRingHom.comp
      (Ideal.Quotient.mk (K ^ r)) s.val) := by
  let A := TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H
  let l : (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] A := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  let f := l.toRingHom.comp (Ideal.Quotient.mk (K ^ r))
  apply fkB_allDenoms_units_of_nilpotent_h M f _ _ s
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

private theorem fkB_orderIdeal_le_ker {ι A : Type} [CommRing A] (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (u : adamsEnvelope M K →+* A)
    (f : TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H →+* A)
    (hf : ∀ p : P[ι], u (algebraMap _ _ p) = f (evalOrderMap M K hh r (algebraMap _ _ p))) :
    orderIdeal M K hh r ≤ RingHom.ker u := by
  intro x hx
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (allDenoms M ι) x.val
  have he : x * algebraMap P[ι] (adamsEnvelope M K) s.val = algebraMap _ _ p := Subtype.ext hs
  have hu : IsUnit (u (algebraMap _ _ s.val)) := by
    rw [hf, evalOrderMap_algebraMap]
    exact (fkB_allDenoms_units_mod_pow M K hh r s).map f
  rw [RingHom.mem_ker, ← hu.mul_left_inj, ← map_mul, he, hf, ← he, map_mul,
    (RingHom.mem_ker.mp hx : evalOrderMap M K hh r x = 0), zero_mul, map_zero, zero_mul]

private theorem fkB_envelopeMap_order_le {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    orderIdeal M K hh r ≤ (orderIdeal M L hh' r).comap (envelopeMap M φ hKL) := by
  let a := (MvPolynomial.rename (R := S) φ).restrictScalars (𝓞 H)
  have hq : K ^ r ≤ (L ^ r).comap a.toRingHom :=
    Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact pow_le_pow_left' hKL r)
  let q := Ideal.quotientMapₐ (L ^ r) a hq
  let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
  refine fkB_orderIdeal_le_ker M K hh r
    ((evalOrderMap M L hh' r).comp (envelopeMap M φ hKL)) f.toRingHom ?_
  intro p
  rw [RingHom.comp_apply, envelopeMap_algebraMap, evalOrderMap_algebraMap, evalOrderMap_algebraMap]
  rfl

end OrderHelpers

end EnvelopeMap

section PrimeGenerationHelpers

private theorem rel342_02_divided_spec (v : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (z : Localization (primeDenoms M v ι)) :
    algebraMap (𝓞 H) _ (c.pi v) * dividedFrobenius M v ι z =
      locFrobenius M v ι z - z ^ v.asIdeal.absNorm :=
  (existsUnique_dividedFrobenius M v ι z).exists.choose_spec

private theorem rel342_02_polyDivided (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (p : P[ι]) :
    ∃ q : P[ι], polyFrobenius M v ι p - p ^ v.asIdeal.absNorm =
      algebraMap (𝓞 H) P[ι] (c.pi v) * q := by
  have h := polyFrobenius_frobenius M v ι p
  rw [IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 H), ← Ideal.map_map, ← c.generates,
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h
  exact h

private theorem rel342_02_divided_algebraMap (v : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (B : Subalgebra P[ι] (Localization (primeDenoms M v ι))) (p : P[ι]) :
    dividedFrobenius M v ι (algebraMap _ _ p) ∈ B := by
  obtain ⟨q, hq⟩ := rel342_02_polyDivided M v p
  have he : dividedFrobenius M v ι (algebraMap _ _ p) = algebraMap P[ι] _ q := by
    apply (existsUnique_dividedFrobenius M v ι _).unique (rel342_02_divided_spec M v _) _
    rw [locFrobenius, IsLocalization.map_eq, ← map_pow, ← map_sub, hq, map_mul,
      ← IsScalarTower.algebraMap_apply]
  exact he.symm ▸ B.algebraMap_mem q

private theorem rel342_02_divided_add_mem (v : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (B : Subalgebra P[ι] (Localization (primeDenoms M v ι))) {x y : Localization (primeDenoms M v ι)}
    (hx : x ∈ B) (hy : y ∈ B) (hdx : dividedFrobenius M v ι x ∈ B)
    (hdy : dividedFrobenius M v ι y ∈ B) :
    dividedFrobenius M v ι (x + y) ∈ B := by
  let Q := v.asIdeal.absNorm
  let L := Localization (primeDenoms M v ι)
  let e := MvPolynomial.eval₂Hom (algebraMap S L) (![x, y] : Fin 2 → L)
  obtain ⟨q, hq⟩ := rel342_02_polyDivided M v (MvPolynomial.X 0 + MvPolynomial.X 1 : P[Fin 2])
  have he : x ^ Q + y ^ Q - (x + y) ^ Q = algebraMap (𝓞 H) L (c.pi v) * e q := by
    have hi : e (algebraMap (𝓞 H) P[Fin 2] (c.pi v)) = algebraMap (𝓞 H) L (c.pi v) := by
      rw [IsScalarTower.algebraMap_apply (𝓞 H) S P[Fin 2], MvPolynomial.algebraMap_eq]
      exact (MvPolynomial.eval₂Hom_C _ _ _).trans
        (IsScalarTower.algebraMap_apply (𝓞 H) S L _).symm
    have h := congrArg e hq
    simpa only [polyFrobenius, map_add, map_mul, map_sub, map_pow,
      MvPolynomial.eval₂Hom_X', hi, e, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hqmem : e q ∈ B := by
    let val : Fin 2 → B := ![⟨x, hx⟩, ⟨y, hy⟩]
    let g := MvPolynomial.eval₂Hom (algebraMap S B) val
    have hh : B.val.toRingHom.comp g = e := by
      apply MvPolynomial.ringHom_ext
      · intro s
        rw [RingHom.comp_apply]
        change B.val (MvPolynomial.eval₂Hom _ val (MvPolynomial.C s)) =
          MvPolynomial.eval₂Hom _ (![x, y] : Fin 2 → L) (MvPolynomial.C s)
        rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
        rfl
      · intro j
        fin_cases j <;> simp only [e, g, val, RingHom.comp_apply, MvPolynomial.eval₂Hom_X'] <;> rfl
    exact (DFunLike.congr_fun hh q) ▸ (g q).property
  have hadd : dividedFrobenius M v ι (x + y) =
      dividedFrobenius M v ι x + dividedFrobenius M v ι y + e q := by
    apply (existsUnique_dividedFrobenius M v ι (x + y)).unique (rel342_02_divided_spec M v _) _
    rw [mul_add, mul_add, rel342_02_divided_spec, rel342_02_divided_spec, ← he, map_add]
    ring
  rw [hadd]
  exact B.add_mem (B.add_mem hdx hdy) hqmem

private theorem rel342_02_divided_mul_mem (v : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (B : Subalgebra P[ι] (Localization (primeDenoms M v ι))) {x y : Localization (primeDenoms M v ι)}
    (hx : x ∈ B) (hy : y ∈ B) (hdx : dividedFrobenius M v ι x ∈ B)
    (hdy : dividedFrobenius M v ι y ∈ B) :
    dividedFrobenius M v ι (x * y) ∈ B := by
  have hψ : locFrobenius M v ι x ∈ B := by
    rw [← sub_add_cancel (locFrobenius M v ι x) (x ^ v.asIdeal.absNorm),
      ← rel342_02_divided_spec]
    refine B.add_mem (B.mul_mem ?_ hdx) (B.pow_mem hx _)
    rw [IsScalarTower.algebraMap_apply (𝓞 H) P[ι]]
    exact B.algebraMap_mem _
  have he : dividedFrobenius M v ι (x * y) =
      dividedFrobenius M v ι x * y ^ v.asIdeal.absNorm +
        locFrobenius M v ι x * dividedFrobenius M v ι y := by
    apply (existsUnique_dividedFrobenius M v ι (x * y)).unique (rel342_02_divided_spec M v _) _
    rw [mul_add, ← mul_assoc, rel342_02_divided_spec, mul_left_comm,
      rel342_02_divided_spec, map_mul, mul_pow]
    ring
  rw [he]
  exact B.add_mem (B.mul_mem hdx (B.pow_mem hy _)) (B.mul_mem hψ hdy)

private theorem rel342_02_divided_adjoin (v : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (s : Set (Localization (primeDenoms M v ι)))
    (hs : ∀ z ∈ s, dividedFrobenius M v ι z ∈ Algebra.adjoin P[ι] s)
    {z : Localization (primeDenoms M v ι)} (hz : z ∈ Algebra.adjoin P[ι] s) :
    dividedFrobenius M v ι z ∈ Algebra.adjoin P[ι] s := by
  refine Algebra.adjoin_induction (p := fun z _ ↦
    dividedFrobenius M v ι z ∈ Algebra.adjoin P[ι] s) hs
    (rel342_02_divided_algebraMap M v _) ?_ ?_ hz
  · intro x y hx hy hdx hdy
    exact rel342_02_divided_add_mem M v _ hx hy hdx hdy
  · intro x y hx hy hdx hdy
    exact rel342_02_divided_mul_mem M v _ hx hy hdx hdy

private theorem rel342_02_fraction_mem_span (v : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (s : Set P[ι]) (B : Subalgebra P[ι] (Localization (primeDenoms M v ι)))
    (hs : ∀ p ∈ s, primeFraction M v p ∈ B) {p : P[ι]} (hp : p ∈ Ideal.span s) :
    primeFraction M v p ∈ B := by
  let L := Localization (primeDenoms M v ι)
  let d : primeDenoms M v ι := ⟨MvPolynomial.C (M.divisionFactor v 1),
    Submonoid.subset_closure ⟨0, rfl⟩⟩
  have he (q : P[ι]) : primeFraction M v q =
      algebraMap P[ι] L (polyFrobenius M v ι q) * IsLocalization.mk' L 1 d := by
    rw [primeFraction, Localization.mk_eq_mk'_apply, IsLocalization.mk'_eq_mul_mk'_one]
  refine Submodule.span_induction (p := fun q _ ↦ primeFraction M v q ∈ B) hs ?_ ?_ ?_ hp
  · rw [he, map_zero, map_zero, zero_mul]
    exact B.zero_mem
  · intro q r _ _ hq hr
    rw [he, map_add, map_add, add_mul, ← he, ← he]
    exact B.add_mem hq hr
  · intro r q _ hq
    rw [smul_eq_mul, he, map_mul, map_mul, mul_assoc, ← he]
    exact B.mul_mem (B.algebraMap_mem _) hq

end PrimeGenerationHelpers

section EnvelopeGenerationHelpers

private theorem rel342_02_primeEnvelope_fraction (v : HeightOneSpectrum (𝓞 F)) {ι : Type}
    {K : Ideal P[ι]} {p : P[ι]} (hp : p ∈ K) : primeFraction M v p ∈ primeEnvelope M v K := by
  rw [primeEnvelope, Algebra.mem_sInf]
  exact fun _ ⟨h, _⟩ ↦ h p hp

private theorem rel342_02_primeEnvelope_divided (v : HeightOneSpectrum (𝓞 F)) {ι : Type}
    {K : Ideal P[ι]} {z : Localization (primeDenoms M v ι)} (hz : z ∈ primeEnvelope M v K) :
    dividedFrobenius M v ι z ∈ primeEnvelope M v K := by
  rw [primeEnvelope, Algebra.mem_sInf] at hz ⊢
  exact fun B hB ↦ hB.2 _ (hz B hB)

private theorem rel342_02_primeEnvelope_le_adjoin {κ J : Type} (σ : J → Type)
    (φ : (j : J) → σ j → κ) (K : (j : J) → Ideal P[σ j]) (L : Ideal P[κ])
    (hL : L ≤ Ideal.span (⋃ j, MvPolynomial.rename (φ j) '' (K j : Set P[σ j])))
    (v : HeightOneSpectrum (𝓞 F)) :
    primeEnvelope M v L ≤ Algebra.adjoin P[κ]
      (⋃ j, fkB_primeRename M (φ j) v '' (primeEnvelope M v (K j) : Set _)) := by
  let s := ⋃ j, fkB_primeRename M (φ j) v '' (primeEnvelope M v (K j) : Set _)
  rw [primeEnvelope]
  refine sInf_le (show Algebra.adjoin P[κ] s ∈ _ from ⟨?_, ?_⟩)
  · intro f hf
    refine rel342_02_fraction_mem_span M v _ _ ?_ (hL hf)
    intro p hp
    obtain ⟨j, q, hq, rfl⟩ := Set.mem_iUnion.mp hp
    rw [← fkB_primeRename_fraction]
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr
      ⟨j, primeFraction M v q, rel342_02_primeEnvelope_fraction M v hq, rfl⟩)
  · intro z hz
    refine rel342_02_divided_adjoin M v s ?_ hz
    intro y hy
    obtain ⟨j, q, hq, rfl⟩ := Set.mem_iUnion.mp hy
    rw [← fkB_primeRename_divided]
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr
      ⟨j, _, rel342_02_primeEnvelope_divided M v hq, rfl⟩)

private theorem rel342_02_envelope_le_of_generators {κ J : Type} (σ : J → Type)
    (φ : (j : J) → σ j → κ) (K : (j : J) → Ideal P[σ j]) (L : Ideal P[κ])
    (hKL : ∀ j, (K j).map (MvPolynomial.rename (φ j)).toRingHom ≤ L)
    (hL : L ≤ Ideal.span (⋃ j, MvPolynomial.rename (φ j) '' (K j : Set P[σ j])))
    (U : Subalgebra P[κ] (Localization (allDenoms M κ)))
    (hU : ∀ j z, (envelopeMap M (φ j) (hKL j) z).val ∈ U) :
    adamsEnvelope M L ≤ U := by
  rw [adamsEnvelope]
  refine Algebra.adjoin_le ?_
  intro y hy
  obtain ⟨v, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
  refine Algebra.adjoin_induction
    (p := fun q _ ↦ includePrimeLoc M v κ q ∈ U) ?_ ?_ ?_ ?_
    (rel342_02_primeEnvelope_le_adjoin M σ φ K L hL v hz)
  · intro q hq
    obtain ⟨j, p, hp, rfl⟩ := Set.mem_iUnion.mp hq
    let t : adamsEnvelope M (K j) := ⟨includePrimeLoc M v (σ j) p,
      Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, p, hp, rfl⟩)⟩
    have ht := hU j t
    rw [envelopeMap_val] at ht
    change IsLocalization.map _ (MvPolynomial.rename (φ j)).toRingHom
      (allDenoms_rename_le M (φ j)) (includePrimeLoc M v (σ j) p) ∈ U at ht
    rwa [fkB_rename_includePrimeLoc] at ht
  · intro p
    rw [AlgHom.commutes]
    exact U.algebraMap_mem p
  · intro x y _ _ hx hy
    rw [map_add]
    exact U.add_mem hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact U.mul_mem hx hy

end EnvelopeGenerationHelpers

/-! ### Lemma III.4.3.2.1: a basis of the divided diagonal -/

section Line

/-- Paper: Complete §III.4.3.2, p. 327. The ideal `(h, Z)` of `S[X, Y]`, with `Z = Y - X`. The
variable `0` is `X` and the variable `1` is `Y`. -/
@[expose] def lineIdeal (H : Type) [Field H] [NumberField H] :
    Ideal (MvPolynomial (Fin 2) (PowerSeries (𝓞 H))) :=
  Ideal.span {MvPolynomial.C PowerSeries.X, MvPolynomial.X 1 - MvPolynomial.X 0}

theorem lineIdeal_mem_h : MvPolynomial.C PowerSeries.X ∈ lineIdeal H :=
  Ideal.subset_span (Set.mem_insert _ _)

/-- Paper: Complete Lemma III.4.3.2.1, (III.4.3.2.2), p. 327. A basis of divided polynomials
`W_n(X, Y)` of the algebra of fractions `E(X, Y)` of the ideal `(h, Y - X)`.

The polynomial `W_n` is homogeneous of degree `n` with coefficients in `S[1/b_n]`. It is recorded by
the element `W n` of `E(X, Y)` and the numerator `num n = b_n W_n` in `S[X, Y]`. That `b_n` itself
clears the denominators is shown in the proof of the lemma. In terms of `num n` the conditions
`[Y^n] W_n = 1 / b_n`, `W_n(X, X) = 0` and `W_n ≡ Z^n / c_n (mod h)` are `lead`, `diagonal` and
`special`, since `b_n` and `c_n = b_n(0)` are not zero divisors. -/
structure DividedBasis where
  W : ℕ → adamsEnvelope M (lineIdeal H)
  num : ℕ → P[Fin 2]
  clear (n : ℕ) : algebraMap S (adamsEnvelope M (lineIdeal H)) (factorialSeries M n) * W n =
    algebraMap P[Fin 2] (adamsEnvelope M (lineIdeal H)) (num n)
  homogeneous (n : ℕ) : (num n).IsHomogeneous n
  W_zero : W 0 = 1
  W_one : W 1 = algebraMap P[Fin 2] (adamsEnvelope M (lineIdeal H))
    (MvPolynomial.X 1 - MvPolynomial.X 0)
  lead (n : ℕ) : (num n).coeff (Finsupp.single 1 n) = 1
  diagonal (n : ℕ) (_ : 0 < n) : MvPolynomial.rename (fun _ : Fin 2 ↦ ()) (num n) = 0
  special (n : ℕ) : (num n).map PowerSeries.constantCoeff =
    (MvPolynomial.X 1 - MvPolynomial.X 0) ^ n
  /-- The orders in `(h, Z)` tend to infinity with `n`. -/
  order (r : ℕ) : ∃ n₀, ∀ n, n₀ ≤ n → W n ∈ orderIdeal M (lineIdeal H) lineIdeal_mem_h r
  /-- The `W_n` form a basis of `E(X, Y)` over `S[X]`. -/
  basis : Function.Bijective fun f : ℕ →₀ P[Unit] ↦
    f.sum fun n a ↦ algebraMap P[Fin 2] (adamsEnvelope M (lineIdeal H))
      (MvPolynomial.rename (fun _ ↦ 0) a) * W n

/-- Paper: Complete Lemma III.4.3.2.1 (A basis of the divided diagonal), p. 327. Divided
polynomials with the properties of `DividedBasis` exist. -/
theorem exists_dividedBasis : Nonempty (DividedBasis M) := by
  obtain ⟨w, p, hc, hh, h₀, h₁, hl, hd, hs, ho, hb⟩ := DividedLine.assemble M
  exact ⟨⟨w, p, hc, hh, h₀, h₁, hl, hd, hs, ho, hb⟩⟩

end Line

section

variable {A : Type} [CommRing A] {κ J : Type}

/-- A finite relation among series whose constant terms are distinct scalar monomials
detects every coefficient of the series multiplying them. -/
private theorem rel342_02_series_independent
    (s : Finset J) (d : J → κ →₀ ℕ) (hd : Function.Injective d)
    (w : J → PowerSeries (MvPolynomial κ A)) (b : J → A)
    (hb : ∀ j, IsUnit (b j))
    (hw : ∀ j, (w j).constantCoeff = MvPolynomial.monomial (d j) (b j))
    (f : J → PowerSeries A)
    (hf : ∑ j ∈ s, PowerSeries.map MvPolynomial.C (f j) * w j = 0) :
    ∀ j ∈ s, f j = 0 := by
  classical
  have hc (n : ℕ) : ∀ j ∈ s, PowerSeries.coeff n (f j) = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hmul (j : J) (hj : j ∈ s) :
          PowerSeries.coeff n (PowerSeries.map MvPolynomial.C (f j) * w j) =
            MvPolynomial.monomial (d j) (PowerSeries.coeff n (f j) * b j) := by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
        · rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hw,
            MvPolynomial.C_mul_monomial]
        · intro i hi hne
          have hlt : i.1 < n := by
            have he := Finset.mem_antidiagonal.mp hi
            by_contra! hn
            apply hne
            exact Prod.ext (by omega) (by omega)
          rw [PowerSeries.coeff_map, ih i.1 hlt j hj, map_zero, zero_mul]
        · intro hn
          exact (hn (Finset.mem_antidiagonal.mpr (Nat.add_zero n))).elim
      have hcoeff := congrArg (PowerSeries.coeff n) hf
      simp only [map_sum, map_zero] at hcoeff
      rw [Finset.sum_congr rfl hmul] at hcoeff
      intro j hj
      have he := congrArg (fun p : MvPolynomial κ A ↦ p.coeff (d j)) hcoeff
      simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at he
      rw [Finset.sum_eq_single_of_mem j hj, MvPolynomial.coeff_monomial,
        ite_eq_left rfl, (hb j).mul_left_eq_zero] at he
      · exact he
      · intro k _ hkj
        rw [MvPolynomial.coeff_monomial, ite_eq_right (fun heq ↦ hkj (hd heq))]
  intro j hj
  exact PowerSeries.ext fun n ↦ (hc n j hj).trans (map_zero _).symm

end

section

variable {A : Type} [CommRing A] {σ : Type}

private def rel342_02_toSeries : MvPolynomial σ (PowerSeries A) →+*
    PowerSeries (MvPolynomial σ A) :=
  MvPolynomial.eval₂Hom (PowerSeries.map MvPolynomial.C)
    fun i ↦ PowerSeries.C (MvPolynomial.X i)

private theorem rel342_02_toSeries_coeff (p : MvPolynomial σ (PowerSeries A)) (n : ℕ) (d : σ →₀ ℕ) :
    (PowerSeries.coeff n (rel342_02_toSeries p)).coeff d =
      PowerSeries.coeff n (p.coeff d) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    have he : (e.prod fun i k ↦ PowerSeries.C (MvPolynomial.X (R := A) i) ^ k) =
        PowerSeries.C (MvPolynomial.monomial e 1) := by
      rw [MvPolynomial.monic_monomial_eq, Finsupp.prod, Finsupp.prod, map_prod]
      simp only [map_pow]
    rw [rel342_02_toSeries, MvPolynomial.eval₂Hom_monomial, he,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_map,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    split <;> simp only [map_zero]
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]

private theorem rel342_02_toSeries_injective :
    Function.Injective (rel342_02_toSeries (A := A) (σ := σ)) := by
  intro p q h
  apply MvPolynomial.ext
  intro d
  apply PowerSeries.ext
  intro n
  rw [← rel342_02_toSeries_coeff, ← rel342_02_toSeries_coeff, h]

end

section

private theorem rel342_02_scalarFactorial_ne_zero (n : ℕ) : scalarFactorial M n ≠ 0 := by
  let f := fun v : HeightOneSpectrum (𝓞 F) ↦
    ∏ j ∈ Finset.Icc 1 n, M.divisionFactor v j ^ (n / v.asIdeal.absNorm ^ j)
  have hs : (Function.mulSupport f).Finite := by
    apply (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n :
      {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ n}.Finite).subset
    intro v hv
    change v.asIdeal.absNorm ≤ n
    by_contra! hn
    apply hv
    apply Finset.prod_eq_one
    intro j hj
    rw [Nat.div_eq_of_lt (hn.trans_le (le_self_pow₀ (by omega)
      (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1))), pow_zero]
  rw [scalarFactorial, factorialSeries]
  change PowerSeries.constantCoeff.toMonoidHom (∏ᶠ v, f v) ≠ 0
  rw [map_finprod PowerSeries.constantCoeff.toMonoidHom hs]
  apply finprod_ne_zero
  intro v
  change PowerSeries.constantCoeff (f v) ≠ 0
  simp only [f, map_prod, map_pow]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  exact fkB_divisionFactor_constantCoeff_ne_zero M v k

variable {ι T : Type} [CommRing T] [Algebra H T]

private theorem rel342_02_constantCoeff_map {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (r : PowerSeries A) :
    (PowerSeries.map f r).constantCoeff = f r.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

private def rel342_02_seriesEval (x : ι → T) : P[ι] →+* PowerSeries T :=
  MvPolynomial.eval₂Hom (PowerSeries.map ((algebraMap H T).comp (algebraMap (𝓞 H) H)))
    (fun i ↦ PowerSeries.C (x i))

private theorem rel342_02_seriesEval_units (x : ι → T) (d : allDenoms M ι) :
    IsUnit (rel342_02_seriesEval (H := H) x d.val) := by
  refine (iSup_le fun v ↦ ?_ : allDenoms M ι ≤
    (IsUnit.submonoid (PowerSeries T)).comap (rel342_02_seriesEval (H := H) x)) d.property
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  change IsUnit (rel342_02_seriesEval (H := H) x (MvPolynomial.C (M.divisionFactor v (j + 1))))
  rw [rel342_02_seriesEval, MvPolynomial.eval₂Hom_C, PowerSeries.isUnit_iff_constantCoeff,
    rel342_02_constantCoeff_map, RingHom.comp_apply]
  apply IsUnit.map (algebraMap H T) (isUnit_iff_ne_zero.mpr ?_)
  exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr
    (fkB_divisionFactor_constantCoeff_ne_zero M v j)

private def rel342_02_envelopeSeries (x : ι → T) (K : Ideal P[ι]) :
    adamsEnvelope M K →+* PowerSeries T :=
  (IsLocalization.lift (rel342_02_seriesEval_units M x)).comp (adamsEnvelope M K).val.toRingHom

private theorem rel342_02_envelopeSeries_algebraMap (x : ι → T) (K : Ideal P[ι]) (p : P[ι]) :
    rel342_02_envelopeSeries M x K (algebraMap P[ι] (adamsEnvelope M K) p) =
      rel342_02_seriesEval (H := H) x p := by
  have hv : ((algebraMap P[ι] (adamsEnvelope M K)) p).val =
      algebraMap P[ι] (Localization (allDenoms M ι)) p := by rfl
  rw [rel342_02_envelopeSeries, RingHom.comp_apply]
  change IsLocalization.lift (rel342_02_seriesEval_units M x)
    ((algebraMap P[ι] (adamsEnvelope M K) p).val) = _
  rw [hv, IsLocalization.lift_eq]

private theorem rel342_02_seriesEval_map {U : Type} [CommRing U] [Algebra H U]
    (x : ι → T) (φ : T →ₐ[H] U) (p : P[ι]) :
    PowerSeries.map φ.toRingHom (rel342_02_seriesEval (H := H) x p) =
      rel342_02_seriesEval (H := H) (φ ∘ x) p := by
  have he := MvPolynomial.map_eval₂Hom
    (PowerSeries.map ((algebraMap H T).comp (algebraMap (𝓞 H) H)))
    (fun i ↦ PowerSeries.C (x i)) (PowerSeries.map φ.toRingHom) p
  rw [rel342_02_seriesEval, rel342_02_seriesEval, he]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    apply PowerSeries.ext
    intro n
    simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, PowerSeries.coeff_map]
    exact φ.commutes _
  · intro i
    simp only [MvPolynomial.eval₂Hom_X', PowerSeries.map_C, Function.comp_apply]
    rfl

private theorem rel342_02_envelopeSeries_rename {κ : Type} (x : κ → T) (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (z : adamsEnvelope M K) :
    rel342_02_envelopeSeries M x L (envelopeMap M φ hKL z) =
      rel342_02_envelopeSeries M (x ∘ φ) K z := by
  obtain ⟨⟨p, d⟩, hd⟩ := IsLocalization.surj (allDenoms M ι) z.val
  have hfrac : z * algebraMap P[ι] (adamsEnvelope M K) d.val =
      algebraMap P[ι] (adamsEnvelope M K) p := Subtype.ext hd
  have hr := congrArg ((rel342_02_envelopeSeries M x L).comp (envelopeMap M φ hKL)) hfrac
  have hs := congrArg (rel342_02_envelopeSeries M (x ∘ φ) K) hfrac
  simp only [RingHom.comp_apply, map_mul, envelopeMap_algebraMap, rel342_02_envelopeSeries_algebraMap,
    rel342_02_seriesEval, MvPolynomial.eval₂Hom_rename] at hr hs
  exact (rel342_02_seriesEval_units M (x ∘ φ) d).mul_left_inj.mp (hr.trans hs.symm)

private theorem rel342_02_seriesEval_X_injective :
    Function.Injective (rel342_02_seriesEval (H := H) (MvPolynomial.X (R := H) (σ := ι))) := by
  have he : rel342_02_seriesEval (H := H) (MvPolynomial.X (R := H) (σ := ι)) =
      rel342_02_toSeries.comp (MvPolynomial.map (PowerSeries.map (algebraMap (𝓞 H) H))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [rel342_02_seriesEval, rel342_02_toSeries, MvPolynomial.eval₂Hom_C,
        RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.algebraMap_eq]
      ext n d
      simp only [PowerSeries.coeff_map, RingHom.comp_apply]
    · intro i
      simp only [rel342_02_seriesEval, rel342_02_toSeries, RingHom.comp_apply, MvPolynomial.map_X,
        MvPolynomial.eval₂Hom_X']
  rw [he]
  exact rel342_02_toSeries_injective.comp (MvPolynomial.map_injective _
    (PowerSeries.map_injective _ (FaithfulSMul.algebraMap_injective _ _)))

private theorem rel342_02_lineSeries_special (W : DividedBasis M) (x : Fin 2 → T) (n : ℕ) :
    (rel342_02_envelopeSeries M x (lineIdeal H) (W.W n)).constantCoeff =
      algebraMap H T ((algebraMap (𝓞 H) H (scalarFactorial M n))⁻¹) * (x 1 - x 0) ^ n := by
  let Cₕ := (algebraMap H T).comp (algebraMap (𝓞 H) H)
  let l := rel342_02_envelopeSeries M x (lineIdeal H)
  have hclear := congrArg (PowerSeries.constantCoeff.comp l) (W.clear n)
  have hC (r : S) : l (algebraMap S _ r) = PowerSeries.map Cₕ r :=
    (rel342_02_envelopeSeries_algebraMap M x (lineIdeal H) (MvPolynomial.C r)).trans
      (MvPolynomial.eval₂Hom_C ..)
  have hl (p : P[Fin 2]) : l (algebraMap P[Fin 2] _ p) =
      rel342_02_seriesEval (H := H) x p := rel342_02_envelopeSeries_algebraMap M x _ p
  have hnum (p : P[Fin 2]) : (rel342_02_seriesEval (H := H) x p).constantCoeff =
      MvPolynomial.eval₂Hom Cₕ x (p.map PowerSeries.constantCoeff) := by
    rw [rel342_02_seriesEval, MvPolynomial.map_eval₂Hom, MvPolynomial.eval₂Hom_map_hom]
    congr 1
  simp only [RingHom.comp_apply, map_mul, hC, rel342_02_constantCoeff_map,
    hl, hnum, W.special, map_pow, map_sub,
    MvPolynomial.eval₂Hom_X'] at hclear
  change Cₕ (scalarFactorial M n) * (l (W.W n)).constantCoeff = _ at hclear
  have hu : IsUnit (Cₕ (scalarFactorial M n)) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
      (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr
      (rel342_02_scalarFactorial_ne_zero M n))).map (algebraMap H T)
  apply hu.mul_right_inj.mp
  rw [hclear, ← mul_assoc]
  change _ = (algebraMap H T _ * algebraMap H T _) * _
  rw [← map_mul]
  have hn := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr
    (rel342_02_scalarFactorial_ne_zero M n)
  rw [mul_inv_cancel₀ hn, map_one, one_mul]

end


section

variable {I J B A : Type} [Fintype I] [CommRing B] [CommRing A]

private theorem rel342_02_map_sum_mul {X Y I P : Type} [CommRing X] [CommRing Y] [Zero P]
    (f : X →+* Y) (v : I → P → X) (w : I → X) (a : I →₀ P) :
    f (a.sum fun i p ↦ v i p * w i) = a.sum fun i p ↦ f (v i p) * f (w i) := by
  simp only [Finsupp.sum, map_sum, map_mul]

private theorem rel342_02_series_sum_injective {B E A J κ : Type}
    [CommRing B] [CommRing E] [CommRing A]
    (base : B →+* E) (eval : E →+* PowerSeries (MvPolynomial κ A))
    (φ : B →+* PowerSeries A) (hφ : Function.Injective φ)
    (w : J → E) (d : J → κ →₀ ℕ) (hd : Function.Injective d) (b : J → A)
    (hcoeff : ∀ p, eval (base p) = PowerSeries.map MvPolynomial.C (φ p))
    (hb : ∀ j, IsUnit (b j))
    (hs : ∀ j, (eval (w j)).constantCoeff = MvPolynomial.monomial (d j) (b j)) :
    Function.Injective fun f : J →₀ B ↦ f.sum fun j p ↦ base p * w j := by
  intro f g hfg
  have hr : (f - g).sum (fun j p ↦ base p * w j) = 0 := by
    dsimp only at hfg
    rw [Finsupp.sum_sub_index, hfg, sub_self]
    intro j p q
    rw [map_sub, sub_mul]
  have hseries := congrArg eval hr
  rw [rel342_02_map_sum_mul, map_zero] at hseries
  simp only [Finsupp.sum, hcoeff] at hseries
  have he := rel342_02_series_independent (f - g).support d hd (fun j ↦ eval (w j)) b hb hs
    (fun j ↦ φ ((f - g) j)) hseries
  apply sub_eq_zero.mp
  apply Finsupp.ext
  intro j
  by_cases hj : j ∈ (f - g).support
  · exact hφ ((he j hj).trans (map_zero φ).symm)
  · exact Finsupp.notMem_support_iff.mp hj
private theorem rel342_02_prod_sums (f : B →+* A) (w : I → J → A) (a : I → J →₀ B) :
    ∃ b : (I → J) →₀ B, (∏ i, (a i).sum fun j c ↦ f c * w i j) =
      b.sum fun q c ↦ f c * ∏ i, w i (q i) := by
  classical
  let s := Fintype.piFinset fun i ↦ (a i).support
  let coeff (q : I → J) := if q ∈ s then ∏ i, a i (q i) else 0
  refine ⟨Finsupp.onFinset s coeff (fun q hq ↦ by
    by_contra hn
    exact hq (ite_eq_right hn)), ?_⟩
  rw [Finsupp.sum_onFinset _ _ _ _ (fun _ _ ↦ by rw [map_zero, zero_mul])]
  rw [show (∏ i, (a i).sum fun j c ↦ f c * w i j) =
    ∏ i, ∑ j ∈ (a i).support, f (a i j) * w i j from rfl, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  simp only [coeff, ite_eq_left hq, map_prod, Finset.prod_mul_distrib]

end

/-! ### The envelopes on `a + 1` vertices and the products `W_ν` -/

section Vertices

variable {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] (u : ι → R)

/-- Paper: Complete §III.4.3.1, (III.4.3.1.1), p. 325. The kernel `K^a` of `P^a → R`, where
`P^a = S[X_{j,x}]` for the vertices `0 ≤ j ≤ a`. The same generators `u` are used at each vertex. -/
@[expose] def vertexIdeal (a : ℕ) : Ideal P[Fin (a + 1) × ι] :=
  RingHom.ker (presentationMap H fun p : Fin (a + 1) × ι ↦ u p.2)

theorem vertexIdeal_mem_h (a : ℕ) : MvPolynomial.C PowerSeries.X ∈ vertexIdeal (H := H) u a :=
  presentationMap_ker_mem_h _

/-- A simplicial operator on the vertices carries `K^a` into `K^b`. -/
theorem vertexIdeal_map_le {a b : ℕ} (θ : Fin (a + 1) → Fin (b + 1)) :
    (vertexIdeal (H := H) u a).map
      (MvPolynomial.rename fun p : Fin (a + 1) × ι ↦ (θ p.1, p.2)).toRingHom ≤
        vertexIdeal (H := H) u b := by
  refine Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_
  rw [vertexIdeal, RingHom.mem_ker] at hp
  rw [Ideal.mem_comap, vertexIdeal, RingHom.mem_ker, ← hp]
  exact MvPolynomial.eval₂Hom_rename _ _ _ p

/-- The map of envelopes `E^a → E^b` induced by a map of vertices. -/
@[expose] def vertexEnvelopeMap {a b : ℕ} (θ : Fin (a + 1) → Fin (b + 1)) :
    adamsEnvelope M (vertexIdeal (H := H) u a) →+* adamsEnvelope M (vertexIdeal (H := H) u b) :=
  envelopeMap M (K := vertexIdeal (H := H) u a) (L := vertexIdeal (H := H) u b)
    (fun p : Fin (a + 1) × ι ↦ (θ p.1, p.2)) (vertexIdeal_map_le u θ)

/-- The pair of variables `(X_{j,x}, X_{k,x})` satisfies the equations of the line. -/
theorem lineIdeal_map_le (a : ℕ) (j k : Fin (a + 1)) (x : ι) :
    (lineIdeal H).map (MvPolynomial.rename fun l : Fin 2 ↦ (![j, k] l, x)).toRingHom ≤
      vertexIdeal (H := H) u a := by
  rw [lineIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨q, rfl | rfl, rfl⟩
  · change MvPolynomial.rename _ (MvPolynomial.C PowerSeries.X) ∈ vertexIdeal (H := H) u a
    rw [MvPolynomial.rename_C]
    exact vertexIdeal_mem_h u a
  · change MvPolynomial.rename _ (MvPolynomial.X 1 - MvPolynomial.X 0) ∈ vertexIdeal (H := H) u a
    rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X, vertexIdeal, RingHom.mem_ker,
      map_sub, presentationMap, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', sub_self]

section VertexGenerationHelpers

private def rel342_02_vertexSource (a : ℕ) : Option ι → Type
  | none => Fin (a + 1) × ι
  | some _ => Fin 2

private def rel342_02_vertexInclusion (a : ℕ) :
    (j : Option ι) → rel342_02_vertexSource a j → Fin (a + 2) × ι
  | none => fun p ↦ (p.1.castSucc, p.2)
  | some x => fun l ↦ (![(Fin.last a).castSucc, Fin.last (a + 1)] l, x)

private def rel342_02_vertexEquation (a : ℕ) :
    (j : Option ι) → Ideal P[rel342_02_vertexSource a j]
  | none => vertexIdeal u a
  | some _ => lineIdeal H

private theorem rel342_02_vertexInclusion_ideal (a : ℕ) (j : Option ι) :
    (rel342_02_vertexEquation (H := H) u a j).map
      (MvPolynomial.rename (rel342_02_vertexInclusion a j)).toRingHom ≤ vertexIdeal (H := H) u (a + 1) := by
  cases j with
  | none => exact vertexIdeal_map_le u Fin.castSucc
  | some x => exact lineIdeal_map_le u (a + 1) _ _ x

private theorem rel342_02_vertexIdeal_le_span (a : ℕ) :
    vertexIdeal (H := H) u (a + 1) ≤ Ideal.span
      (⋃ j, MvPolynomial.rename (rel342_02_vertexInclusion a j) ''
        (rel342_02_vertexEquation (H := H) u a j : Set _)) := by
  let i (p : Fin (a + 1) × ι) : Fin (a + 2) × ι := (p.1.castSucc, p.2)
  let r (p : Fin (a + 2) × ι) : Fin (a + 1) × ι := (Fin.lastCases (Fin.last a) id p.1, p.2)
  let J : Ideal P[Fin (a + 2) × ι] := Ideal.span
    (⋃ j, MvPolynomial.rename (rel342_02_vertexInclusion a j) ''
      (rel342_02_vertexEquation (H := H) u a j : Set _))
  let q := Ideal.Quotient.mk J
  have hq : q.comp ((MvPolynomial.rename i).comp (MvPolynomial.rename r)).toRingHom = q := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.comp_apply, MvPolynomial.rename_C]
    · rintro ⟨k, x⟩
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.comp_apply, MvPolynomial.rename_X]
      induction k using Fin.lastCases with
      | cast j =>
        rw [show i (r (j.castSucc, x)) = (j.castSucc, x) from by
          simp only [i, r, Fin.lastCases_castSucc, id_eq]]
      | last =>
        apply Eq.symm
        apply Ideal.Quotient.eq.mpr
        apply Ideal.subset_span
        refine Set.mem_iUnion.mpr ⟨some x, MvPolynomial.X 1 - MvPolynomial.X 0,
          Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)), ?_⟩
        change MvPolynomial.rename (fun l : Fin 2 ↦ (![(Fin.last a).castSucc, Fin.last (a + 1)] l, x))
          (MvPolynomial.X 1 - MvPolynomial.X 0) = _
        rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X]
        simp only [i, r, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.lastCases_last]
  intro p hp
  have hpr : MvPolynomial.rename r p ∈ vertexIdeal (H := H) u a := by
    rw [vertexIdeal, RingHom.mem_ker, presentationMap, MvPolynomial.eval₂Hom_rename]
    exact hp
  have hp' : MvPolynomial.rename i (MvPolynomial.rename r p) ∈ J :=
    Ideal.subset_span (Set.mem_iUnion.mpr ⟨none, _, hpr, rfl⟩)
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((DFunLike.congr_fun hq p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr hp'))

end VertexGenerationHelpers

variable {M} [Fintype ι] (W : DividedBasis M)

/-- Paper: Complete §III.4.3.3, (III.4.3.3.1), p. 329. The product
`W_ν(𝐗_j, 𝐗_k) = ∏_x W_{ν_x}(X_{j,x}, X_{k,x})` on the edge with vertices `j` and `k`. -/
def edgeMonomial (a : ℕ) (j k : Fin (a + 1)) (ν : ι → ℕ) :
    adamsEnvelope M (vertexIdeal (H := H) u a) :=
  ∏ x, envelopeMap M (fun l : Fin 2 ↦ (![j, k] l, x)) (lineIdeal_map_le u a j k x) (W.W (ν x))

theorem edgeMonomial_def (a : ℕ) (j k : Fin (a + 1)) (ν : ι → ℕ) :
    edgeMonomial u W a j k ν = ∏ x, envelopeMap M (fun l : Fin 2 ↦ (![j, k] l, x))
      (lineIdeal_map_le u a j k x) (W.W (ν x)) := by rfl

/-- The product of index zero is `1`. -/
theorem edgeMonomial_zero (a : ℕ) (j k : Fin (a + 1)) : edgeMonomial u W a j k 0 = 1 := by
  rw [edgeMonomial_def]
  refine Finset.prod_eq_one fun x _ ↦ ?_
  rw [Pi.zero_apply, W.W_zero, map_one]

/-- Paper: Complete §III.4.3.3, (III.4.3.3.1), p. 329. The total degree `|ν| = ∑_x ν_x`. -/
@[expose] def totalDegree (ν : ι → ℕ) : ℕ := ∑ x, ν x

/-- A coefficient at the preceding vertices times `W_ν` on the last edge. -/
@[expose] def lastEdgeTerm (a : ℕ) (ν : ι → ℕ) (z : adamsEnvelope M (vertexIdeal (H := H) u a)) :
    adamsEnvelope M (vertexIdeal (H := H) u (a + 1)) :=
  vertexEnvelopeMap M u Fin.castSucc z *
    edgeMonomial u W (a + 1) (Fin.last a).castSucc (Fin.last (a + 1)) ν

section EdgeExpansionHelpers

private theorem rel342_02_product_expansion (a : ℕ) (j k : Fin (a + 1)) (α β : ι → ℕ) :
    ∃ A : (ι → ℕ) →₀ P[ι], edgeMonomial u W a j k α * edgeMonomial u W a j k β =
      A.sum fun γ p ↦
        algebraMap P[Fin (a + 1) × ι] (adamsEnvelope M (vertexIdeal u a))
          (MvPolynomial.rename (fun x ↦ (j, x)) p) * edgeMonomial u W a j k γ := by
  let E := adamsEnvelope M (vertexIdeal u a)
  let f : P[ι] →+* E := (algebraMap P[Fin (a + 1) × ι] E).comp
    (MvPolynomial.rename fun x ↦ (j, x)).toRingHom
  let e (x : ι) := envelopeMap M (fun l : Fin 2 ↦ (![j, k] l, x)) (lineIdeal_map_le u a j k x)
  choose A hA using fun x : ι ↦ W.basis.surjective (W.W (α x) * W.W (β x))
  let B (x : ι) := (A x).mapRange (MvPolynomial.rename (fun _ : Unit ↦ x)) (map_zero _)
  obtain ⟨b, hb⟩ := rel342_02_prod_sums f (fun x n ↦ e x (W.W n)) B
  refine ⟨b, ?_⟩
  simp only [edgeMonomial_def]
  rw [← Finset.prod_mul_distrib]
  change (∏ x, e x (W.W (α x)) * e x (W.W (β x))) =
    b.sum fun γ p ↦ f p * ∏ x, e x (W.W (γ x))
  rw [← hb]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [← map_mul, ← hA x, Finsupp.sum_mapRange_index (fun _ ↦ by rw [map_zero, zero_mul])]
  rw [rel342_02_map_sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have he (p : P[Fin 2]) : e x (algebraMap P[Fin 2] (adamsEnvelope M (lineIdeal H)) p) =
      algebraMap P[Fin (a + 1) × ι] E (MvPolynomial.rename (fun l ↦ (![j, k] l, x)) p) :=
    envelopeMap_algebraMap M _ _ p
  dsimp only
  rw [he]
  simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.rename_rename]
  rfl

private theorem rel342_02_edgeSeries_special {a : ℕ} (j k : Fin (a + 1))
    {T : Type} [CommRing T] [Algebra H T] (x : Fin (a + 1) × ι → T) (ν : ι → ℕ) :
    (rel342_02_envelopeSeries M x (vertexIdeal u a) (edgeMonomial u W a j k ν)).constantCoeff =
      algebraMap H T (∏ i, (algebraMap (𝓞 H) H (scalarFactorial M (ν i)))⁻¹) *
        ∏ i, (x (k, i) - x (j, i)) ^ ν i := by
  rw [edgeMonomial_def, map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [rel342_02_envelopeSeries_rename, rel342_02_lineSeries_special]
  rfl

private theorem rel342_02_monomial_prod {D : Type} [CommRing D] (ν : ι → ℕ) (b : D) :
    MvPolynomial.C b * (∏ i, MvPolynomial.X i ^ ν i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) b := by
  classical
  rw [MvPolynomial.monomial_eq, Finsupp.prod]
  congr 1
  refine (Finset.prod_subset (Finset.subset_univ _) (fun i _ hi ↦ ?_)).symm
  have h : ν i = 0 := Finsupp.notMem_support_iff.mp hi
  rw [h, pow_zero]

private theorem rel342_02_inverseFactorial_isUnit (n : ℕ) :
    IsUnit ((algebraMap (𝓞 H) H (scalarFactorial M n))⁻¹) :=
  isUnit_iff_ne_zero.mpr (inv_ne_zero ((map_ne_zero_iff _
    (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr (rel342_02_scalarFactorial_ne_zero M n)))

end EdgeExpansionHelpers

section ExpansionSpanHelpers

private def rel342_02_spanSubalgebra {B A J : Type} [CommRing B] [CommRing A] [Algebra B A]
    (w : J → A) (h1 : 1 ∈ Set.range w)
    (hw : ∀ i j, w i * w j ∈ Submodule.span B (Set.range w)) : Subalgebra B A := by
  let U := Submodule.span B (Set.range w)
  refine { U.toAddSubmonoid with
    mul_mem' := ?_
    algebraMap_mem' := ?_
    one_mem' := Submodule.subset_span h1 }
  · intro x y hx hy
    refine Submodule.span_induction₂ (p := fun x y _ _ ↦ x * y ∈ U) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      exact hw i j
    · intro y _
      rw [zero_mul]
      exact U.zero_mem
    · intro x _
      rw [mul_zero]
      exact U.zero_mem
    · intro x y z _ _ _ hx hy
      rw [add_mul]
      exact U.add_mem hx hy
    · intro x y z _ _ _ hx hy
      rw [mul_add]
      exact U.add_mem hx hy
    · intro r x y _ _ h
      rw [smul_mul_assoc]
      exact U.smul_mem r h
    · intro r x y _ _ h
      rw [mul_smul_comm]
      exact U.smul_mem r h
  · intro b
    rw [Algebra.algebraMap_eq_smul_one]
    exact U.smul_mem b (Submodule.subset_span h1)

private theorem rel342_02_edgeMonomial_single [DecidableEq ι] (a : ℕ) (j k : Fin (a + 1)) (x : ι) (n : ℕ) :
    edgeMonomial u W a j k (Pi.single x n) =
      envelopeMap M (fun l : Fin 2 ↦ (![j, k] l, x)) (lineIdeal_map_le u a j k x) (W.W n) := by
  rw [edgeMonomial_def, Finset.prod_eq_single x]
  · rw [Pi.single_eq_same]
  · intro y _ hy
    rw [Pi.single_eq_of_ne hy, W.W_zero, map_one]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem rel342_02_expansionSurjective (a : ℕ) :
    Function.Surjective fun f : (ι → ℕ) →₀ adamsEnvelope M (vertexIdeal u a) ↦
      f.sum (lastEdgeTerm u W a) := by
  classical
  let E₀ := adamsEnvelope M (vertexIdeal u a)
  let E₁ := adamsEnvelope M (vertexIdeal u (a + 1))
  let f : E₀ →+* E₁ := vertexEnvelopeMap M u Fin.castSucc
  let : Algebra E₀ E₁ := f.toAlgebra
  let j : Fin (a + 2) := (Fin.last a).castSucc
  let k := Fin.last (a + 1)
  let w := edgeMonomial u W (a + 1) j k
  let e (x : ι) := envelopeMap M (fun l : Fin 2 ↦ (![j, k] l, x))
    (lineIdeal_map_le u (a + 1) j k x)
  have he (p : P[ι]) :
      algebraMap P[Fin (a + 2) × ι] E₁ (MvPolynomial.rename (fun x ↦ (j, x)) p) =
        f (algebraMap P[Fin (a + 1) × ι] E₀ (MvPolynomial.rename (fun x ↦ (Fin.last a, x)) p)) := by
    change _ = envelopeMap M _ (vertexIdeal_map_le u Fin.castSucc) _
    rw [envelopeMap_algebraMap, MvPolynomial.rename_rename]
    rfl
  have hMul (α β : ι → ℕ) : w α * w β ∈ Submodule.span E₀ (Set.range w) := by
    obtain ⟨A, hA⟩ := rel342_02_product_expansion u W (a + 1) j k α β
    rw [show w α * w β = _ from hA, Finsupp.sum]
    refine Submodule.sum_mem _ fun γ _ ↦ ?_
    rw [he, ← show algebraMap E₀ E₁ = f from rfl, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)
  let B : Subalgebra E₀ E₁ := rel342_02_spanSubalgebra w ⟨0, edgeMonomial_zero u W _ _ _⟩ hMul
  have hW (ν : ι → ℕ) : w ν ∈ B := (Submodule.subset_span (R := E₀) ⟨ν, rfl⟩)
  have hOld (z : E₀) : f z ∈ B := B.algebraMap_mem z
  have hEdge (x : ι) (n : ℕ) : e x (W.W n) ∈ B :=
    (rel342_02_edgeMonomial_single u W (a + 1) j k x n) ▸ hW _
  have hLine (x : ι) (z : adamsEnvelope M (lineIdeal H)) : e x z ∈ B := by
    obtain ⟨A, hA⟩ := W.basis.surjective z
    rw [← hA, rel342_02_map_sum_mul, Finsupp.sum]
    refine B.sum_mem fun n _ ↦ B.mul_mem ?_ (hEdge x n)
    have hp (p : P[Unit]) : e x
        (algebraMap P[Fin 2] (adamsEnvelope M (lineIdeal H)) (MvPolynomial.rename (fun _ ↦ 0) p)) =
        algebraMap P[Fin (a + 2) × ι] E₁
          (MvPolynomial.rename (fun y ↦ (j, y)) (MvPolynomial.rename (fun _ ↦ x) p)) := by
      rw [show e x _ = _ from envelopeMap_algebraMap M _ _ _, MvPolynomial.rename_rename,
        MvPolynomial.rename_rename]
      rfl
    rw [hp, he]
    exact hOld _
  have hPoly (p : P[Fin (a + 2) × ι]) : algebraMap P[Fin (a + 2) × ι] E₁ p ∈ B := by
    have hOldPoly (p : P[Fin (a + 1) × ι]) :
        algebraMap P[Fin (a + 2) × ι] E₁
          (MvPolynomial.rename (fun z : Fin (a + 1) × ι ↦ (z.1.castSucc, z.2)) p) ∈ B := by
      rw [← envelopeMap_algebraMap M _ (vertexIdeal_map_le u Fin.castSucc)]
      exact hOld _
    have hX (i : Fin (a + 2)) (x : ι) :
        algebraMap P[Fin (a + 2) × ι] E₁ (MvPolynomial.X (i, x)) ∈ B := by
      induction i using Fin.lastCases with
      | cast i =>
        simpa only [MvPolynomial.rename_X] using hOldPoly (MvPolynomial.X (i, x))
      | last =>
        have hh := hEdge x 1
        rw [W.W_one] at hh
        change envelopeMap M _ (lineIdeal_map_le u (a + 1) j k x) _ ∈ B at hh
        rw [envelopeMap_algebraMap, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X] at hh
        have hsub : algebraMap P[Fin (a + 2) × ι] E₁ (MvPolynomial.X (k, x)) -
            algebraMap P[Fin (a + 2) × ι] E₁ (MvPolynomial.X (j, x)) ∈ B := by
          simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub] using hh
        have hprev : algebraMap P[Fin (a + 2) × ι] E₁ (MvPolynomial.X (j, x)) ∈ B := by
          simpa only [MvPolynomial.rename_X] using hOldPoly (MvPolynomial.X (Fin.last a, x))
        simpa only [sub_add_cancel] using B.add_mem hsub hprev
    induction p using MvPolynomial.induction_on with
    | C s => simpa only [MvPolynomial.rename_C] using hOldPoly (MvPolynomial.C s)
    | add p q hp hq =>
      rw [map_add]
      exact B.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact B.mul_mem hp (hX i.1 i.2)
  let U : Subalgebra P[Fin (a + 2) × ι] (Localization (allDenoms M (Fin (a + 2) × ι))) :=
    { B.toSubsemiring.map E₁.val.toRingHom with
      algebraMap_mem' := fun p ↦ ⟨algebraMap P[Fin (a + 2) × ι] E₁ p, hPoly p, rfl⟩ }
  have hU : E₁ ≤ U := by
    refine rel342_02_envelope_le_of_generators M (rel342_02_vertexSource a)
      (rel342_02_vertexInclusion a) (rel342_02_vertexEquation (H := H) u a) _
      (rel342_02_vertexInclusion_ideal u a) (rel342_02_vertexIdeal_le_span u a) U ?_
    intro i z
    cases i with
    | none => exact ⟨f z, hOld z, rfl⟩
    | some x => exact ⟨e x z, hLine x z, rfl⟩
  intro z
  obtain ⟨y, hy, hzy⟩ := hU z.property
  have hz : z ∈ B := (Subtype.ext hzy : y = z) ▸ hy
  have hSpan : z ∈ Submodule.span E₀ (Set.range w) := hz
  obtain ⟨A, hA⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hSpan
  exact ⟨A, hA⟩

end ExpansionSpanHelpers

section LastEdgeIndependenceHelpers

private theorem rel342_02_envelopeSeries_map {ι T U : Type} [CommRing T] [Algebra H T]
    [CommRing U] [Algebra H U] (x : ι → T) (φ : T →ₐ[H] U) (K : Ideal P[ι])
    (z : adamsEnvelope M K) :
    PowerSeries.map φ.toRingHom (rel342_02_envelopeSeries M x K z) =
      rel342_02_envelopeSeries M (φ ∘ x) K z := by
  obtain ⟨⟨p, d⟩, hd⟩ := IsLocalization.surj (allDenoms M ι) z.val
  have hfrac : z * algebraMap P[ι] (adamsEnvelope M K) d.val =
      algebraMap P[ι] (adamsEnvelope M K) p := Subtype.ext hd
  have hr := congrArg ((PowerSeries.map φ.toRingHom).comp (rel342_02_envelopeSeries M x K)) hfrac
  have hs := congrArg (rel342_02_envelopeSeries M (φ ∘ x) K) hfrac
  simp only [RingHom.comp_apply, map_mul, rel342_02_envelopeSeries_algebraMap,
    rel342_02_seriesEval_map] at hr hs
  exact (rel342_02_seriesEval_units M (φ ∘ x) d).mul_left_inj.mp (hr.trans hs.symm)

private theorem rel342_02_envelopeSeries_X_injective {ι : Type} (K : Ideal P[ι]) :
    Function.Injective (rel342_02_envelopeSeries M (MvPolynomial.X (R := H)) K) := by
  let x : ι → MvPolynomial ι H := MvPolynomial.X
  let l : Localization (allDenoms M ι) →+* PowerSeries (MvPolynomial ι H) :=
    IsLocalization.lift (rel342_02_seriesEval_units M x)
  have he (p : P[ι]) : l (algebraMap P[ι] (Localization (allDenoms M ι)) p) =
      rel342_02_seriesEval (H := H) x p := IsLocalization.lift_eq (rel342_02_seriesEval_units M x) p
  have hl : Function.Injective l := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (allDenoms M ι) l).mpr
    intro p q
    rw [he, he]
    exact ⟨fun hpq ↦ (he p).symm.trans ((congrArg l hpq).trans (he q)),
      fun hpq ↦ congrArg (algebraMap P[ι] _) (rel342_02_seriesEval_X_injective hpq)⟩
  exact hl.comp Subtype.val_injective

private theorem rel342_02_lastTerms_injective (a : ℕ) :
    Function.Injective fun f : (ι → ℕ) →₀ adamsEnvelope M (vertexIdeal u a) ↦
      f.sum (lastEdgeTerm u W a) := by
  classical
  let E₀ := adamsEnvelope M (vertexIdeal u a)
  let E₁ := adamsEnvelope M (vertexIdeal u (a + 1))
  let T := MvPolynomial (Fin (a + 1) × ι) H
  let Cₐ : T →ₐ[H] MvPolynomial ι T := IsScalarTower.toAlgHom H T (MvPolynomial ι T)
  let coords (p : Fin (a + 2) × ι) : MvPolynomial ι T :=
    Fin.lastCases (MvPolynomial.C (MvPolynomial.X (Fin.last a, p.2)) + MvPolynomial.X p.2)
      (fun j ↦ MvPolynomial.C (MvPolynomial.X (j, p.2))) p.1
  let old : E₀ →+* PowerSeries T :=
    rel342_02_envelopeSeries M (MvPolynomial.X (R := H)) (vertexIdeal u a)
  let new : E₁ →+* PowerSeries (MvPolynomial ι T) :=
    rel342_02_envelopeSeries M coords (vertexIdeal u (a + 1))
  let f : E₀ →+* E₁ := vertexEnvelopeMap M u Fin.castSucc
  let j : Fin (a + 2) := (Fin.last a).castSucc
  let k := Fin.last (a + 1)
  let w := edgeMonomial u W (a + 1) j k
  let d : (ι → ℕ) ≃ (ι →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  let b (ν : ι → ℕ) : T :=
    algebraMap H T (∏ i, (algebraMap (𝓞 H) H (scalarFactorial M (ν i)))⁻¹)
  refine rel342_02_series_sum_injective f new old (rel342_02_envelopeSeries_X_injective (M := M) _)
    w d d.injective b ?_ ?_ ?_
  · intro z
    have hx : coords ∘ (rel342_02_vertexInclusion (ι := ι) a none) =
        Cₐ ∘ (MvPolynomial.X (R := H) (σ := Fin (a + 1) × ι)) := by
      funext p
      simp only [Function.comp_def, coords, rel342_02_vertexInclusion, Fin.lastCases_castSucc]
      rfl
    calc
      new (f z) = rel342_02_envelopeSeries M
          (coords ∘ rel342_02_vertexInclusion (ι := ι) a none) (vertexIdeal u a) z :=
        rel342_02_envelopeSeries_rename M coords _ (vertexIdeal_map_le u Fin.castSucc) z
      _ = PowerSeries.map MvPolynomial.C (old z) := by
        rw [hx]
        exact (rel342_02_envelopeSeries_map (M := M) MvPolynomial.X Cₐ _ z).symm
  · intro ν
    exact IsUnit.map (algebraMap H T) (IsUnit.prod_iff.mpr fun i _ ↦
      rel342_02_inverseFactorial_isUnit (M := M) (ν i))
  · intro ν
    change (rel342_02_envelopeSeries M coords _ (edgeMonomial u W (a + 1) j k ν)).constantCoeff = _
    rw [rel342_02_edgeSeries_special]
    have hd (i : ι) : coords (k, i) - coords (j, i) = MvPolynomial.X i := by
      simp only [coords, j, k, Fin.lastCases_last, Fin.lastCases_castSucc, add_sub_cancel_left]
    simp only [hd]
    exact rel342_02_monomial_prod ν (b ν)

end LastEdgeIndependenceHelpers

/-- Paper: Complete Lemma III.4.3.3.1, (III.4.3.3.2), p. 329. On adding a vertex the envelope is
the direct sum `E^{a+1} = ⨁_ν E^a W_ν`, where the differences are taken from the preceding vertex.
For `a = 0` this is `E^1 = ⨁_ν E^0 W_ν`. -/
theorem envelope_direct (_hR : Algebra.Smooth (𝓞 H) R)
    (_hu : Function.Surjective (presentationMap H u)) (a : ℕ) :
    Function.Bijective fun f : (ι → ℕ) →₀ adamsEnvelope M (vertexIdeal (H := H) u a) ↦
      f.sum (lastEdgeTerm u W a) := by
  exact ⟨rel342_02_lastTerms_injective u W a, rel342_02_expansionSurjective u W a⟩

section CoefficientExtraction

open MvPolynomial

-- Implement (III.4.3.3.3) over a fixed rational jet of the old vertices.
-- For x h^(k+1) = 0, apply the induction hypothesis to x h on the finite
-- box supplied by htail. Each surviving x * old (f μ) then annihilates h,
-- so hw reduces its contribution to a single monomial.
private theorem ltb354_extract {A B : Type} [CommRing A] [CommRing B]
    (old : B →+* A) (h : A) (hnil : IsNilpotent h)
    (w : (ι → ℕ) → MvPolynomial ι A)
    (d : (ι → ℕ) ≃ (ι →₀ ℕ)) (b : (ι → ℕ) → A) (hb : ∀ μ, IsUnit (b μ))
    (hw : ∀ μ x, x * h = 0 → C x * w μ = monomial (d μ) (x * b μ))
    (htail : ∀ ν, ∃ N : ℕ, ∀ μ, ¬ μ ≤ (fun _ ↦ N) → (w μ).coeff (d ν) = 0)
    (P : ℕ → ((ι → ℕ) →₀ B) → Prop)
    (hz : ∀ ν, ∃ t, ∀ s, t ≤ s → ∀ f, P s f →
      ∑ μ ∈ f.support, old (f μ) * (w μ).coeff (d ν) = 0)
    (ν : ι → ℕ) : ∃ t, ∀ s, t ≤ s → ∀ f, P s f → old (f ν) = 0 := by
  classical
  have step (k : ℕ) (x : A) (hx : x * h ^ k = 0) (ν : ι → ℕ) :
      ∃ t, ∀ s, t ≤ s → ∀ f, P s f → x * old (f ν) = 0 := by
    induction k generalizing x ν with
    | zero =>
      rw [pow_zero, mul_one] at hx
      exact ⟨0, fun _ _ _ _ ↦ by rw [hx, zero_mul]⟩
    | succ k ih =>
      rw [pow_succ', ← mul_assoc] at hx
      choose t ht using ih (x * h) hx
      obtain ⟨N, hN⟩ := htail ν
      obtain ⟨l, hl⟩ := hz ν
      let D := insert ν (Fintype.piFinset (fun _ : ι ↦ Finset.Iic N))
      refine ⟨max l (D.sup t), fun s hs f hf ↦ ?_⟩
      have he := congrArg (x * ·) (hl s (le_trans (le_max_left _ _) hs) f hf)
      rw [Finset.mul_sum, mul_zero] at he
      by_cases hν : ν ∈ f.support
      · have hterm (μ : ι → ℕ) (hm : μ ∈ D) :
            x * (old (f μ) * (w μ).coeff (d ν)) =
              if d μ = d ν then x * old (f μ) * b μ else 0 := by
          have ht' : t μ ≤ s := (Finset.le_sup (f := t) hm).trans ((le_max_right _ _).trans hs)
          have ha : x * old (f μ) * h = 0 := by
            rw [mul_right_comm, ht μ s ht' f hf]
          rw [← mul_assoc, ← coeff_C_mul, hw μ _ ha, coeff_monomial]
        rw [Finset.sum_eq_single_of_mem ν hν, hterm ν (Finset.mem_insert_self ..), ite_eq_left rfl,
          (hb ν).mul_left_eq_zero] at he
        · exact he
        · intro μ _ hne
          by_cases hm : μ ≤ (fun _ ↦ N)
          · have hmem : μ ∈ D := Finset.mem_insert_of_mem (Fintype.mem_piFinset.mpr
              fun i ↦ Finset.mem_Iic.mpr (hm i))
            rw [hterm μ hmem, ite_eq_right (fun e ↦ hne (d.injective e))]
          · rw [hN μ hm, mul_zero, mul_zero]
      · rw [Finsupp.notMem_support_iff.mp hν, map_zero, mul_zero]
  obtain ⟨k, hk⟩ := hnil
  simpa only [one_mul] using step k 1 (by rw [one_mul, hk]) ν

-- An order condition can be tested by any map killing the corresponding
-- ideal power and extending the field of fractions on the constants.
private theorem ltb354_order_map {κ A : Type} [CommRing A] (K : Ideal P[κ])
    (hh : C PowerSeries.X ∈ K) (s : ℕ) (e : adamsEnvelope M K →+* A)
    (q : P[κ] →+* A) (he : ∀ p, e (algebraMap _ _ p) = q p)
    (t : H →+* A) (ht : ∀ b : 𝓞 H, q (C (PowerSeries.C b)) = t (algebraMap (𝓞 H) H b))
    (J : Ideal A) (hJ : (K ^ s).map q ≤ J) :
    orderIdeal M K hh s ≤ J.comap e := by
  let p := Ideal.Quotient.mk J
  let : Algebra (𝓞 H) (A ⧸ J) := ((p.comp t).comp (algebraMap (𝓞 H) H)).toAlgebra
  have hq : ∀ a ∈ K ^ s, (p.comp q) a = 0 := fun a ha ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.map_le_iff_le_comap.mp hJ ha)
  let l : (P[κ] ⧸ K ^ s) →ₐ[𝓞 H] A ⧸ J :=
    { __ := Ideal.Quotient.lift _ (p.comp q) hq
      commutes' := fun b ↦ congrArg p (ht b) }
  let m : H →ₐ[𝓞 H] A ⧸ J := { __ := p.comp t, commutes' := fun _ ↦ rfl }
  let f := Algebra.TensorProduct.lift l m (fun _ _ ↦ Commute.all _ _)
  have hk : orderIdeal M K hh s ≤ RingHom.ker (p.comp e) := by
    refine fkB_orderIdeal_le_ker M K hh s _ f.toRingHom ?_
    intro a
    rw [RingHom.comp_apply, he, evalOrderMap_algebraMap]
    exact (DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeLeft l m
      (fun _ _ ↦ Commute.all _ _)) (Ideal.Quotient.mk _ a)).symm
  intro x hx
  rw [Ideal.mem_comap]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hk hx)

private theorem ltb354_line_special {A : Type} [CommRing A]
    (e : adamsEnvelope M (lineIdeal H) →+* A) (t : H →+* A)
    (x : Fin 2 → A)
    (he : ∀ p, e (algebraMap P[Fin 2] _ p) =
      eval₂Hom ((t.comp (algebraMap (𝓞 H) H)).comp PowerSeries.constantCoeff) x p)
    (n : ℕ) : e (W.W n) =
      t ((algebraMap (𝓞 H) H (scalarFactorial M n))⁻¹) * (x 1 - x 0) ^ n := by
  have h := congrArg e (W.clear n)
  have hC : e (algebraMap S _ (factorialSeries M n)) =
      t (algebraMap (𝓞 H) H (scalarFactorial M n)) :=
    (he (C (factorialSeries M n))).trans (eval₂Hom_C ..)
  rw [map_mul, hC, he, ← eval₂Hom_map_hom, W.special, map_pow, map_sub,
    eval₂Hom_X', eval₂Hom_X'] at h
  have hn := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr
    (rel342_02_scalarFactorial_ne_zero M n)
  apply ((isUnit_iff_ne_zero.mpr hn).map t).mul_right_inj.mp
  rw [h, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]

local notation "V[" a "]" => Fin (a + 1) × ι
local notation "K[" a "]" => vertexIdeal (H := H) u a
local notation "E[" a "]" => adamsEnvelope M (vertexIdeal (H := H) u a)

variable {A : Type} [CommRing A]

-- Each new diagonal equation becomes a variable for the increment.
private theorem ltb354_jet_ideal (a : ℕ) (q : P[V[a]] →+* A)
    (p : P[V[a + 1]] →+* MvPolynomial ι A)
    (hp : ∀ f, p (rename (fun i : V[a] ↦ (i.1.castSucc, i.2)) f) = C (q f))
    (hC : ∀ z, p (C z) = C (q (C z)))
    (hX : ∀ i, p (X (Fin.last (a + 1), i)) - p (X ((Fin.last a).castSucc, i)) = X i) :
    K[a + 1].map p ≤ K[a].map (C.comp q) ⊔ idealOfVars ι A := by
  apply Ideal.map_le_iff_le_comap.mpr
  refine (rel342_02_vertexIdeal_le_span u a).trans (Ideal.span_le.mpr ?_)
  intro z hz
  obtain ⟨j, f, hf, rfl⟩ := Set.mem_iUnion.mp hz
  cases j with
  | none =>
    have hm (z : P[V[a]]) (hz : z ∈ K[a]) :
        p (rename (fun i : V[a] ↦ (i.1.castSucc, i.2)) z) ∈
          K[a].map (C.comp q) ⊔ idealOfVars ι A := by
      rw [hp]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem (C.comp q) hz)
    exact hm f hf
  | some i =>
    let φ := fun l : Fin 2 ↦ (![(Fin.last a).castSucc, Fin.last (a + 1)] l, i)
    suffices lineIdeal H ≤ (K[a].map (C.comp q) ⊔ idealOfVars ι A).comap
        (p.comp (rename φ).toRingHom) from this hf
    rw [lineIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · apply Ideal.mem_comap.mpr
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, rename_C, hC]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem (C.comp q) (vertexIdeal_mem_h u a))
    · apply Ideal.mem_comap.mpr
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, map_sub, rename_X, φ, Matrix.cons_val_one, Matrix.cons_val_zero, hX]
      exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))

-- Name the polynomial map to keep the algebra instances fixed through
-- the two specializations of the edge.
private def ltb354_poly {κ : Type} (K : Ideal P[κ]) : P[κ] →+* adamsEnvelope M K :=
  algebraMap P[κ] (adamsEnvelope M K)

private theorem ltb354_mod_edge (a : ℕ) (e : E[a + 1] →+* A) (t : H →+* A)
    (y : ι → A)
    (hC : ∀ z : S, e (ltb354_poly (M := M) K[a + 1] (C z)) =
      t (algebraMap (𝓞 H) H z.constantCoeff))
    (hX : ∀ i, e (ltb354_poly (M := M) K[a + 1] (X (Fin.last (a + 1), i))) -
      e (ltb354_poly (M := M) K[a + 1] (X ((Fin.last a).castSucc, i))) = y i)
    (μ : ι → ℕ) :
    e (edgeMonomial u W (a + 1) (Fin.last a).castSucc (Fin.last (a + 1)) μ) =
      t (∏ i, (algebraMap (𝓞 H) H (scalarFactorial M (μ i)))⁻¹) * ∏ i, y i ^ μ i := by
  let j := (Fin.last a).castSucc
  let k := Fin.last (a + 1)
  let L := e.comp (ltb354_poly (M := M) K[a + 1])
  rw [edgeMonomial_def, map_prod e, map_prod t, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let φ := fun l : Fin 2 ↦ (![j, k] l, i)
  let f := e.comp (envelopeMap M φ (lineIdeal_map_le u (a + 1) j k i))
  have hf : f.comp (ltb354_poly (M := M) (lineIdeal H)) =
      eval₂Hom ((t.comp (algebraMap (𝓞 H) H)).comp PowerSeries.constantCoeff)
        (fun l ↦ L (X (φ l))) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [f, ltb354_poly, RingHom.comp_apply, envelopeMap_algebraMap, rename_C, eval₂Hom_C]
      exact hC z
    · intro l
      simp only [f, L, ltb354_poly, RingHom.comp_apply, envelopeMap_algebraMap, rename_X, eval₂Hom_X']
  have hdiff : L (X (φ 1)) - L (X (φ 0)) = y i := hX i
  have hspec := ltb354_line_special W f t (fun l ↦ L (X (φ l)))
    (fun p ↦ DFunLike.congr_fun hf p) (μ i)
  rw [hdiff] at hspec
  exact hspec

-- Reduction of the edge polynomial modulo h. We state it after multiplication
-- by a scalar annihilating h to avoid dividing in a nonreduced jet ring.
private theorem ltb354_jet_special (a : ℕ) (e : E[a + 1] →+* MvPolynomial ι A)
    (t : H →+* A) (h : A)
    (hh : e (ltb354_poly (M := M) K[a + 1] (C PowerSeries.X)) = C h)
    (ht : ∀ b : 𝓞 H, e (ltb354_poly (M := M) K[a + 1] (C (PowerSeries.C b))) =
      C (t (algebraMap (𝓞 H) H b)))
    (hX : ∀ i, e (ltb354_poly (M := M) K[a + 1] (X (Fin.last (a + 1), i))) -
      e (ltb354_poly (M := M) K[a + 1] (X ((Fin.last a).castSucc, i))) = X i)
    (μ : ι → ℕ) (x : A) (hx : x * h = 0) :
    C x * e (edgeMonomial u W (a + 1) (Fin.last a).castSucc (Fin.last (a + 1)) μ) =
      monomial (Finsupp.equivFunOnFinite.symm μ)
        (x * t (∏ i, (algebraMap (𝓞 H) H (scalarFactorial M (μ i)))⁻¹)) := by
  let J : Ideal (MvPolynomial ι A) := Ideal.span {C h}
  let q := Ideal.Quotient.mk J
  let T := (q.comp C).comp t
  let L := (q.comp e).comp (ltb354_poly (M := M) K[a + 1])
  have hC (z : S) : L (C z) = T (algebraMap (𝓞 H) H z.constantCoeff) := by
    obtain ⟨y, hy⟩ : PowerSeries.X ∣ z - PowerSeries.C z.constantCoeff := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
    have hzero : L (C PowerSeries.X) = 0 := by
      simp only [L, RingHom.comp_apply, hh]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [sub_eq_iff_eq_add] at hy
    conv_lhs => rw [hy, map_add, map_mul, map_add, map_mul, hzero, zero_mul, zero_add]
    exact congrArg q (ht _)
  let j := (Fin.last a).castSucc
  let k := Fin.last (a + 1)
  have heq : q (e (edgeMonomial u W (a + 1) j k μ)) =
      q (monomial (Finsupp.equivFunOnFinite.symm μ)
        (t (∏ i, (algebraMap (𝓞 H) H (scalarFactorial M (μ i)))⁻¹))) := by
    rw [← rel342_02_monomial_prod, map_mul q, map_prod q]
    simp only [map_pow]
    exact ltb354_mod_edge u W a (q.comp e) T (fun i ↦ q (X i)) hC
      (fun i ↦ (map_sub q _ _).symm.trans (congrArg q (hX i))) μ
  have hdiv : C h ∣ e (edgeMonomial u W (a + 1) j k μ) -
      monomial (Finsupp.equivFunOnFinite.symm μ)
        (t (∏ i, (algebraMap (𝓞 H) H (scalarFactorial M (μ i)))⁻¹)) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq)
  obtain ⟨y, hy⟩ := hdiv
  rw [← C_mul_monomial, ← sub_eq_zero, ← mul_sub, hy, ← mul_assoc, ← map_mul, hx,
    map_zero, zero_mul]

-- On the old envelope the jet map is the constant polynomial map.
private theorem ltb354_old_jet (a : ℕ) (old : E[a] →+* A)
    (q : P[V[a]] →+* A) (hq : ∀ p, old (algebraMap _ _ p) = q p)
    (hu : ∀ d : allDenoms M (V[a]), IsUnit (q d.val))
    (e : E[a + 1] →+* MvPolynomial ι A)
    (he : ∀ p : P[V[a]], e (algebraMap P[V[a + 1]] _
      (rename (fun i : V[a] ↦ (i.1.castSucc, i.2)) p)) = C (q p))
    (z : E[a]) : e (vertexEnvelopeMap M u Fin.castSucc z) = C (old z) := by
  obtain ⟨⟨p, d⟩, hd⟩ := IsLocalization.surj (allDenoms M (V[a])) z.val
  have hfrac : z * algebraMap P[V[a]] E[a] d.val = algebraMap _ _ p := Subtype.ext hd
  have hr := congrArg (e.comp (vertexEnvelopeMap M u Fin.castSucc)) hfrac
  have hs := congrArg old hfrac
  simp only [RingHom.comp_apply, map_mul, vertexEnvelopeMap, envelopeMap_algebraMap, he] at hr
  rw [map_mul, hq, hq] at hs
  apply ((hu d).map (C (σ := ι))).mul_left_inj.mp
  rw [← map_mul, hs]
  exact hr

-- Introduce indeterminates for the increments of the last vertex, keeping
-- the preceding vertices in the rational quotient at level r.
private theorem ltb354_jet (a r : ℕ) (old : E[a] →+* A) (q : P[V[a]] →+* A)
    (hq : ∀ p, old (algebraMap _ _ p) = q p) (hr : K[a] ^ r ≤ RingHom.ker q)
    (t : H →+* A) (ht : ∀ b : 𝓞 H, q (C (PowerSeries.C b)) = t (algebraMap (𝓞 H) H b)) :
    ∃ e : E[a + 1] →+* MvPolynomial ι A,
      (∀ z, e (vertexEnvelopeMap M u Fin.castSucc z) = C (old z)) ∧
      (∀ z, e (algebraMap P[V[a + 1]] _ (C z)) = C (q (C z))) ∧
      (∀ i, e (algebraMap P[V[a + 1]] _ (X (Fin.last (a + 1), i))) -
        e (algebraMap P[V[a + 1]] _ (X ((Fin.last a).castSucc, i))) = X i) ∧
      ∀ (d : ι →₀ ℕ) s, r + (d.degree + 1) ≤ s → ∀ z,
        z ∈ orderIdeal M _ (vertexIdeal_mem_h u (a + 1)) s → (e z).coeff d = 0 := by
  let y (i : V[a + 1]) : MvPolynomial ι A :=
    Fin.lastCases (C (q (X (Fin.last a, i.2))) + X i.2)
      (fun j ↦ C (q (X (j, i.2)))) i.1
  let p := eval₂Hom (C.comp (q.comp C)) y
  have hC (z : S) : p (C z) = C (q (C z)) := eval₂Hom_C ..
  have hX (i : ι) : p (X (Fin.last (a + 1), i)) - p (X ((Fin.last a).castSucc, i)) = X i := by
    simp only [p, eval₂Hom_X', y, Fin.lastCases_last, Fin.lastCases_castSucc, add_sub_cancel_left]
  have hp : p.comp (rename (fun i : V[a] ↦ (i.1.castSucc, i.2))).toRingHom = C.comp q := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, hC]
    · intro i
      simp only [p, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        rename_X, eval₂Hom_X', y, Fin.lastCases_castSucc]
  have hnil : IsNilpotent (q (C PowerSeries.X)) :=
    ⟨r, by rw [← map_pow]; exact hr (Ideal.pow_mem_pow (vertexIdeal_mem_h u a) r)⟩
  have hu (b : 𝓞 H) (hb : b ≠ 0) : IsUnit (q (C (PowerSeries.C b))) := by
    rw [ht]
    exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
      (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr hb)).map t
  have hpunit := fkB_allDenoms_units_of_nilpotent_h M p (by rw [hC]; exact hnil.map C)
    (fun b hb ↦ by rw [hC]; exact (hu b hb).map C)
  let e : E[a + 1] →+* MvPolynomial ι A :=
    (IsLocalization.lift hpunit).comp (adamsEnvelope M K[a + 1]).val.toRingHom
  have he (z : P[V[a + 1]]) : e (algebraMap _ _ z) = p z :=
    IsLocalization.lift_eq («S» := Localization (allDenoms M (V[a + 1]))) hpunit z
  refine ⟨e, ltb354_old_jet u a old q hq (fkB_allDenoms_units_of_nilpotent_h M q hnil hu)
    e (fun z ↦ (he _).trans (DFunLike.congr_fun hp z)), fun z ↦ (he _).trans (hC z),
    fun i ↦ by rw [he, he, hX], ?_⟩
  intro d s hs z hz
  -- The r-th power of the old ideal vanishes, so every surviving product
  -- contains at least degree(d) + 1 factors from the ideal of increments.
  have hi := ltb354_jet_ideal u a q p (fun f ↦ DFunLike.congr_fun hp f) hC hX
  have hi0 : K[a].map ((C (σ := ι)).comp q) ^ r = ⊥ := by
    rw [← Ideal.map_pow, ← Ideal.map_map, (Ideal.map_eq_bot_iff_le_ker q).mpr hr, Ideal.map_bot]
  have hj : (K[a + 1] ^ s).map p ≤ idealOfVars ι A ^ (d.degree + 1) := by
    rw [Ideal.map_pow]
    refine (Ideal.pow_le_pow_right hs).trans ((pow_le_pow_left' hi _).trans
      (Ideal.sup_pow_add_le_pow_sup_pow.trans ?_))
    rw [hi0, bot_sup_eq]
  have hz' := ltb354_order_map K[a + 1] (vertexIdeal_mem_h u (a + 1)) s e p he (C.comp t)
    (fun b ↦ (hC _).trans (congrArg C (ht b))) _ hj hz
  exact (mem_pow_idealOfVars_iff' (d.degree + 1) (e z)).mp hz' d (Nat.lt_succ_self _)

-- Take the coefficient in abstract rings before specializing to the
-- two envelopes. This keeps the localization instances out of the sum.
private theorem ltb354_coeff_sum {B D : Type} [CommRing B] [CommRing D]
    (v : B →+* D) (e : D →+* MvPolynomial ι A) (old : B →+* A)
    (he : ∀ z, e (v z) = C (old z)) (w : (ι → ℕ) → D)
    (f : (ι → ℕ) →₀ B) (d : ι →₀ ℕ)
    (hz : (e (f.sum fun μ z ↦ v z * w μ)).coeff d = 0) :
    ∑ μ ∈ f.support, old (f μ) * (e (w μ)).coeff d = 0 := by
  simp only [Finsupp.sum, map_sum, map_mul, he, coeff_sum, coeff_C_mul] at hz
  exact hz

private theorem ltb354_last_coeff (a : ℕ) (old : E[a] →+* A)
    (e : E[a + 1] →+* MvPolynomial ι A)
    (he : ∀ z, e (vertexEnvelopeMap M u Fin.castSucc z) = C (old z))
    (f : (ι → ℕ) →₀ E[a]) (d : ι →₀ ℕ)
    (hz : (e (f.sum (lastEdgeTerm u W a))).coeff d = 0) :
    ∑ μ ∈ f.support, old (f μ) *
      (e (edgeMonomial u W (a + 1) (Fin.last a).castSucc (Fin.last (a + 1)) μ)).coeff d = 0 := by
  exact ltb354_coeff_sum (B := E[a]) (D := E[a + 1]) (ι := ι) (A := A)
    (vertexEnvelopeMap M u (a := a) (b := a + 1) Fin.castSucc) e old he
    (edgeMonomial u W (a + 1) (Fin.last a).castSucc (Fin.last (a + 1))) f d hz

private theorem ltb354_extract_jet (a r : ℕ) (old : E[a] →+* A) (q : P[V[a]] →+* A)
    (hq : ∀ p, old (algebraMap _ _ p) = q p) (hr : K[a] ^ r ≤ RingHom.ker q)
    (t : H →+* A) (ht : ∀ b : 𝓞 H, q (C (PowerSeries.C b)) = t (algebraMap (𝓞 H) H b))
    (ν : ι → ℕ) : ∃ s₀, ∀ s, s₀ ≤ s → ∀ f : (ι → ℕ) →₀ E[a],
      f.sum (lastEdgeTerm u W a) ∈ orderIdeal M _ (vertexIdeal_mem_h u (a + 1)) s →
        old (f ν) = 0 := by
  obtain ⟨e, he, hC, hX, hz⟩ := ltb354_jet u a r old q hq hr t ht
  let d : (ι → ℕ) ≃ (ι →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  let j := (Fin.last a).castSucc
  let k := Fin.last (a + 1)
  let w (μ : ι → ℕ) := e (edgeMonomial u W (a + 1) j k μ)
  let b (μ : ι → ℕ) := t (∏ i, (algebraMap (𝓞 H) H (scalarFactorial M (μ i)))⁻¹)
  have hnil : IsNilpotent (q (C PowerSeries.X)) :=
    ⟨r, by rw [← map_pow]; exact hr (Ideal.pow_mem_pow (vertexIdeal_mem_h u a) r)⟩
  refine ltb354_extract old _ hnil w d b (fun μ ↦ IsUnit.map t (IsUnit.prod_iff.mpr
    fun i _ ↦ rel342_02_inverseFactorial_isUnit (M := M) (μ i)))
    (ltb354_jet_special u W a e t (q (C PowerSeries.X)) (hC PowerSeries.X)
      (fun z ↦ (hC (PowerSeries.C z)).trans (congrArg C (ht z))) hX)
    ?_ (fun s f ↦ f.sum (lastEdgeTerm u W a) ∈ orderIdeal M _ (vertexIdeal_mem_h u (a + 1)) s)
    ?_ ν
  · intro β
    let l := r + ((d β).degree + 1)
    obtain ⟨N, hN⟩ := W.order l
    refine ⟨N, fun μ hm ↦ hz (d β) l le_rfl (edgeMonomial u W (a + 1) j k μ) ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, N ≤ μ i := by
      by_contra hh
      exact hm (fun i ↦ (not_le.mp fun h ↦ hh ⟨i, h⟩).le)
    rw [edgeMonomial_def]
    refine Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) ?_
    exact fkB_envelopeMap_order_le M _ lineIdeal_mem_h (vertexIdeal_mem_h u (a + 1))
      (lineIdeal_map_le u (a + 1) j k i) l (hN _ hi)
  · intro μ
    refine ⟨r + ((d μ).degree + 1), fun s hs f hf ↦ ?_⟩
    exact ltb354_last_coeff u W a old e he f (d μ)
      (hz (d μ) s hs (f.sum (lastEdgeTerm u W a)) hf)

end CoefficientExtraction

/-- Paper: Complete Lemma III.4.3.3.1 (Extraction of the coefficients), p. 329. For fixed `ν` and
`r`, extraction of the coefficient of `W_ν` takes `M_s^{a+1}` into `M_r^a` for all sufficiently
large `s`. -/
theorem coefficient_extraction (_hR : Algebra.Smooth (𝓞 H) R)
    (_hu : Function.Surjective (presentationMap H u)) (a : ℕ) (ν : ι → ℕ) (r : ℕ) :
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ f : (ι → ℕ) →₀ adamsEnvelope M (vertexIdeal (H := H) u a),
      f.sum (lastEdgeTerm u W a) ∈ orderIdeal M _ (vertexIdeal_mem_h u (a + 1)) s →
        f ν ∈ orderIdeal M _ (vertexIdeal_mem_h u a) r := by
  let K := vertexIdeal (H := H) u a
  let A := TensorProduct (𝓞 H) (P[Fin (a + 1) × ι] ⧸ K ^ r) H
  let l : (P[Fin (a + 1) × ι] ⧸ K ^ r) →ₐ[𝓞 H] A := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  let q := l.toRingHom.comp (Ideal.Quotient.mk (K ^ r))
  refine ltb354_extract_jet u W a r (evalOrderMap M K (vertexIdeal_mem_h u a) r) q
    (evalOrderMap_algebraMap M K (vertexIdeal_mem_h u a) r) ?_ t.toRingHom
    (fun b ↦ (l.commutes b).trans (t.commutes b).symm) ν
  intro p hp
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]

/-- Paper: Complete Lemma III.4.3.3.1, p. 329. For fixed `r` and sufficiently large `|ν|` one has
`E^a W_ν ⊆ M_r^{a+1}`. -/
theorem tail_mem_orderIdeal (_hR : Algebra.Smooth (𝓞 H) R)
    (_hu : Function.Surjective (presentationMap H u)) (a r : ℕ) :
    ∃ l, ∀ ν : ι → ℕ, l ≤ totalDegree ν → ∀ z,
      lastEdgeTerm u W a ν z ∈ orderIdeal M _ (vertexIdeal_mem_h u (a + 1)) r := by
  obtain ⟨n₀, hn⟩ := W.order r
  refine ⟨Fintype.card ι * n₀ + 1, fun ν hν z ↦ ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, n₀ ≤ ν x := by
    by_contra h
    have hlt : ∀ x, ν x ≤ n₀ := fun x ↦ (not_le.mp fun hx ↦ h ⟨x, hx⟩).le
    have hs : totalDegree ν ≤ Fintype.card ι * n₀ := by
      rw [totalDegree, ← smul_eq_mul]
      exact Finset.sum_le_card_nsmul Finset.univ ν n₀ fun x _ ↦ hlt x
    omega
  rw [lastEdgeTerm, edgeMonomial_def]
  refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ x)) ?_)
  exact fkB_envelopeMap_order_le M _ lineIdeal_mem_h (vertexIdeal_mem_h u (a + 1))
    (lineIdeal_map_le u (a + 1) _ _ x) r (hn (ν x) hx)


/-! ### The structure constants -/

/-- A polynomial over `S` in the variables at the first vertex, as an element of `E^a`. -/
@[expose] def firstVertexPoly (a : ℕ) : P[ι] →+* adamsEnvelope M (vertexIdeal (H := H) u a) :=
  (algebraMap P[Fin (a + 1) × ι] (adamsEnvelope M (vertexIdeal (H := H) u a))).comp
    (MvPolynomial.rename fun x ↦ (0, x)).toRingHom

section StructureCoeffHelpers

private theorem rel342_02_expansion_injective (a : ℕ) {κ J : Type}
    (coords : Fin (a + 1) × ι → MvPolynomial κ (MvPolynomial ι H))
    (hcoords : ∀ i, coords (0, i) = MvPolynomial.C (MvPolynomial.X i))
    (w : J → adamsEnvelope M (vertexIdeal u a))
    (d : J → κ →₀ ℕ) (hd : Function.Injective d) (b : J → MvPolynomial ι H)
    (hb : ∀ j, IsUnit (b j))
    (hs : ∀ j, (rel342_02_envelopeSeries M coords (vertexIdeal u a) (w j)).constantCoeff =
      MvPolynomial.monomial (d j) (b j)) :
    Function.Injective fun f : J →₀ P[ι] ↦
      f.sum fun j p ↦ firstVertexPoly (M := M) u a p * w j := by
  let eval := rel342_02_envelopeSeries M coords (vertexIdeal u a)
  let φ := rel342_02_seriesEval (H := H) (MvPolynomial.X (R := H) (σ := ι))
  have hcoeff (p : P[ι]) : eval (firstVertexPoly (M := M) u a p) =
      PowerSeries.map MvPolynomial.C (φ p) := by
    rw [show eval (firstVertexPoly (M := M) u a p) =
      rel342_02_seriesEval (H := H) coords (MvPolynomial.rename (fun i ↦ (0, i)) p)
      from rel342_02_envelopeSeries_algebraMap M coords _ _]
    let Cₐ : MvPolynomial ι H →ₐ[H] MvPolynomial κ (MvPolynomial ι H) :=
      IsScalarTower.toAlgHom H _ _
    rw [show MvPolynomial.C (σ := κ) = Cₐ.toRingHom from rfl]
    dsimp only [φ]
    rw [rel342_02_seriesEval_map]
    rw [rel342_02_seriesEval, rel342_02_seriesEval, MvPolynomial.eval₂Hom_rename]
    simp only [Function.comp_def, hcoords]
    rfl
  intro f g hfg
  have hr : (f - g).sum (fun j p ↦ firstVertexPoly (M := M) u a p * w j) = 0 := by
    dsimp only at hfg
    rw [Finsupp.sum_sub_index, hfg, sub_self]
    intro j p q
    rw [map_sub, sub_mul]
  have hseries := congrArg eval hr
  rw [rel342_02_map_sum_mul, map_zero] at hseries
  simp only [Finsupp.sum, hcoeff] at hseries
  have he := rel342_02_series_independent (f - g).support d hd (fun j ↦ eval (w j)) b hb hs
    (fun j ↦ φ ((f - g) j)) hseries
  apply sub_eq_zero.mp
  apply Finsupp.ext
  intro j
  by_cases hj : j ∈ (f - g).support
  · exact rel342_02_seriesEval_X_injective ((he j hj).trans (map_zero φ).symm)
  · exact Finsupp.notMem_support_iff.mp hj

private theorem rel342_02_product_injective :
    Function.Injective fun f : (ι → ℕ) →₀ P[ι] ↦
      f.sum fun γ p ↦ firstVertexPoly (M := M) u 1 p * edgeMonomial u W 1 0 1 γ := by
  let T := MvPolynomial ι H
  let coords (p : Fin 2 × ι) : MvPolynomial ι T :=
    ![MvPolynomial.C (MvPolynomial.X p.2), MvPolynomial.C (MvPolynomial.X p.2) +
      MvPolynomial.X p.2] p.1
  let d : (ι → ℕ) ≃ (ι →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  let b (ν : ι → ℕ) : T :=
    algebraMap H T (∏ i, (algebraMap (𝓞 H) H (scalarFactorial M (ν i)))⁻¹)
  apply rel342_02_expansion_injective u 1 coords (fun _ ↦ rfl) _ d d.injective b
  · intro ν
    exact IsUnit.map (algebraMap H T) (IsUnit.prod_iff.mpr fun i _ ↦
      rel342_02_inverseFactorial_isUnit (M := M) (ν i))
  · intro ν
    rw [rel342_02_edgeSeries_special]
    have hd (i : ι) : coords (1, i) - coords (0, i) = MvPolynomial.X i :=
      add_sub_cancel_left _ _
    simp only [hd]
    change MvPolynomial.C (b ν) * _ = MvPolynomial.monomial (d ν) (b ν)
    exact rel342_02_monomial_prod ν (b ν)

end StructureCoeffHelpers

/-- Paper: Complete §III.4.3.4, (III.4.3.4.2), p. 331. The product `W_α W_β` on one edge has a
unique finite expansion `∑_γ A^γ_{αβ} W_γ` with coefficients polynomials over `S` in the
variables at the first vertex. -/
theorem existsUnique_productCoeff (α β : ι → ℕ) :
    ∃! A : (ι → ℕ) →₀ P[ι], edgeMonomial u W 1 0 1 α * edgeMonomial u W 1 0 1 β =
      A.sum fun γ p ↦ firstVertexPoly (M := M) u 1 p * edgeMonomial u W 1 0 1 γ := by
  obtain ⟨A, hA⟩ := rel342_02_product_expansion u W 1 0 1 α β
  refine ⟨A, hA, fun B hB ↦ ?_⟩
  apply rel342_02_product_injective u W
  exact hB.symm.trans hA

section AdditionCoeffHelpers

private theorem rel342_02_hFraction (v : HeightOneSpectrum (𝓞 F)) {κ : Type} :
    primeFraction M v (MvPolynomial.C (σ := κ) PowerSeries.X) =
      algebraMap P[κ] (Localization (primeDenoms M v κ)) (MvPolynomial.C PowerSeries.X) := by
  let d : primeDenoms M v κ := ⟨MvPolynomial.C (M.divisionFactor v 1),
    Submonoid.subset_closure ⟨0, rfl⟩⟩
  have h : polyFrobenius M v κ (MvPolynomial.C PowerSeries.X) =
      MvPolynomial.C PowerSeries.X * d.val := by
    rw [polyFrobenius, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      M.globalFrobenius_X, ← M.X_mul_firstDivisionFactor, map_mul]
    rfl
  rw [primeFraction, Localization.mk_eq_mk'_apply, h]
  exact IsLocalization.mk'_mul_cancel_right _ d

private theorem rel342_02_hEnvelope_le_bot {κ : Type} (K : Ideal P[κ])
    (hK : K ≤ Ideal.span {MvPolynomial.C PowerSeries.X}) :
    adamsEnvelope M K ≤ ⊥ := by
  rw [adamsEnvelope]
  refine Algebra.adjoin_le ?_
  intro x hx
  obtain ⟨v, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
  let B : Subalgebra P[κ] (Localization (primeDenoms M v κ)) := ⊥
  have hle : primeEnvelope M v K ≤ B := by
    rw [primeEnvelope]
    refine sInf_le ⟨?_, ?_⟩
    · intro p hp
      refine rel342_02_fraction_mem_span M v _ B ?_ (hK hp)
      intro q hq
      rw [Set.mem_singleton_iff.mp hq, rel342_02_hFraction]
      exact B.algebraMap_mem _
    · intro z hz
      obtain ⟨q, rfl⟩ := Algebra.mem_bot.mp hz
      exact rel342_02_divided_algebraMap M v B q
  obtain ⟨p, rfl⟩ := Algebra.mem_bot.mp (hle hz)
  rw [AlgHom.commutes]
  exact (⊥ : Subalgebra P[κ] (Localization (allDenoms M κ))).algebraMap_mem p

private theorem rel342_02_freeVertex_zero_surj :
    Function.Surjective (firstVertexPoly (M := M) (MvPolynomial.X (R := 𝓞 H) (σ := ι)) 0) := by
  let free := MvPolynomial.X (R := 𝓞 H) (σ := ι)
  let K := vertexIdeal (H := H) free 0
  have hK : K ≤ Ideal.span {MvPolynomial.C PowerSeries.X} := by
    intro p hp
    rw [Ideal.mem_span_singleton, MvPolynomial.C_dvd_iff_map_hom_eq_zero PowerSeries.constantCoeff _
      (fun q ↦ PowerSeries.X_dvd_iff.symm)]
    have hmap : (MvPolynomial.rename (R := 𝓞 H) (Prod.snd : Fin 1 × ι → ι)).toRingHom.comp
        (MvPolynomial.map PowerSeries.constantCoeff) =
        presentationMap H (fun z : Fin 1 × ι ↦ free z.2) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.map_C, MvPolynomial.rename_C, presentationMap, MvPolynomial.eval₂Hom_C,
          MvPolynomial.algebraMap_eq]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.map_X, MvPolynomial.rename_X, presentationMap, MvPolynomial.eval₂Hom_X', free]
    have hp' : MvPolynomial.rename Prod.snd (MvPolynomial.map PowerSeries.constantCoeff p) = 0 :=
      (DFunLike.congr_fun hmap p).trans (RingHom.mem_ker.mp hp)
    exact (MvPolynomial.rename_injective (R := 𝓞 H) Prod.snd
      (fun p q h ↦ Prod.ext ((Fin.eq_zero p.1).trans (Fin.eq_zero q.1).symm) h))
      (hp'.trans (map_zero _).symm)
  intro z
  obtain ⟨p, hp⟩ := Algebra.mem_bot.mp (rel342_02_hEnvelope_le_bot K hK z.property)
  refine ⟨MvPolynomial.rename Prod.snd p, Subtype.ext ?_⟩
  change algebraMap P[Fin 1 × ι] (Localization (allDenoms M (Fin 1 × ι)))
    (MvPolynomial.rename (fun x ↦ (0, x)) (MvPolynomial.rename Prod.snd p)) = z.val
  rw [MvPolynomial.rename_rename]
  have hf : (fun x : ι ↦ ((0 : Fin 1), x)) ∘ Prod.snd = id := by
    funext x
    exact Prod.ext (Fin.eq_zero x.1).symm rfl
  rw [hf, MvPolynomial.rename_id_apply]
  exact hp

private theorem rel342_02_envelope_mono {κ : Type} {K L : Ideal P[κ]} (h : K ≤ L) :
    adamsEnvelope M K ≤ adamsEnvelope M L := by
  rw [adamsEnvelope, adamsEnvelope]
  refine Algebra.adjoin_mono ?_
  intro x hx
  obtain ⟨v, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨v, z, ?_, rfl⟩
  change z ∈ primeEnvelope M v L
  change z ∈ primeEnvelope M v K at hz
  rw [primeEnvelope, Algebra.mem_sInf] at hz ⊢
  exact fun B hB ↦ hz B ⟨fun p hp ↦ hB.1 p (h hp), hB.2⟩

private theorem rel342_02_freeVertex_le (a : ℕ) :
    vertexIdeal (H := H) (MvPolynomial.X (R := 𝓞 H) (σ := ι)) a ≤ vertexIdeal u a := by
  let f : MvPolynomial ι (𝓞 H) →ₐ[𝓞 H] R := MvPolynomial.aeval u
  have he : f.toRingHom.comp (presentationMap H (fun p : Fin (a + 1) × ι ↦ MvPolynomial.X p.2)) =
      presentationMap H (fun p : Fin (a + 1) × ι ↦ u p.2) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, presentationMap, MvPolynomial.eval₂Hom_C]
      exact f.commutes _
    · intro i
      simp only [RingHom.comp_apply, presentationMap, MvPolynomial.eval₂Hom_X',
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X, f]
  intro p hp
  change presentationMap H (fun p : Fin (a + 1) × ι ↦ u p.2) p = 0
  rw [← he, RingHom.comp_apply, (RingHom.mem_ker.mp hp), map_zero]

private theorem rel342_02_firstVertexPoly_castSucc (a : ℕ) (p : P[ι]) :
    vertexEnvelopeMap M u Fin.castSucc (firstVertexPoly (M := M) u a p) =
      firstVertexPoly (M := M) u (a + 1) p := by
  change envelopeMap M _ (vertexIdeal_map_le u Fin.castSucc)
    (algebraMap P[Fin (a + 1) × ι] (adamsEnvelope M (vertexIdeal u a))
      (MvPolynomial.rename (fun i ↦ (0, i)) p)) = _
  rw [envelopeMap_algebraMap, MvPolynomial.rename_rename]
  rfl

private theorem rel342_02_edgeMonomial_castSucc (a : ℕ) (j k : Fin (a + 1)) (ν : ι → ℕ) :
    vertexEnvelopeMap M u Fin.castSucc (edgeMonomial u W a j k ν) =
      edgeMonomial u W (a + 1) j.castSucc k.castSucc ν := by
  rw [edgeMonomial_def, edgeMonomial_def, map_prod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  apply Subtype.ext
  rw [vertexEnvelopeMap, envelopeMap_val, envelopeMap_val, envelopeMap_val,
    ← RingHom.comp_apply]
  apply DFunLike.congr_fun
  apply IsLocalization.ringHom_ext (allDenoms M (Fin 2))
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, MvPolynomial.rename_rename]
  have h : (fun p : Fin (a + 1) × ι ↦ (p.1.castSucc, p.2)) ∘
      (fun l : Fin 2 ↦ (![j, k] l, x)) = fun l ↦ (![j.castSucc, k.castSucc] l, x) := by
    funext l
    fin_cases l <;> rfl
  rw [h]

private theorem rel342_02_freeFirstEdge_expansion
    (z : adamsEnvelope M (vertexIdeal (H := H) (MvPolynomial.X (R := 𝓞 H) (σ := ι)) 1)) :
    ∃ A : (ι → ℕ) →₀ P[ι],
      A.sum (fun ν p ↦ firstVertexPoly (M := M) (MvPolynomial.X (R := 𝓞 H)) 1 p *
        edgeMonomial (MvPolynomial.X (R := 𝓞 H)) W 1 0 1 ν) = z := by
  let v := MvPolynomial.X (R := 𝓞 H) (σ := ι)
  let E₀ := adamsEnvelope M (vertexIdeal v 0)
  let fp : P[ι] →+* E₀ := firstVertexPoly v 0
  obtain ⟨A, hA⟩ := rel342_02_expansionSurjective v W 0 z
  obtain ⟨B, hB⟩ := Finsupp.mapRange_surjective fp (map_zero fp)
    (rel342_02_freeVertex_zero_surj (M := M) (ι := ι)) A
  dsimp only at hA
  have hzero (ν : ι → ℕ) : lastEdgeTerm v W 0 ν 0 = 0 := by
    rw [lastEdgeTerm, map_zero, zero_mul]
  rw [← hB, Finsupp.sum_mapRange_index hzero] at hA
  refine ⟨B, ?_⟩
  rw [← hA]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  dsimp only
  rw [lastEdgeTerm]
  congr 1
  exact (rel342_02_firstVertexPoly_castSucc v 0 (B ν)).symm

private theorem rel342_02_twoEdge_expansion_free
    (z : adamsEnvelope M (vertexIdeal (H := H) (MvPolynomial.X (R := 𝓞 H) (σ := ι)) 2)) :
    ∃ C : ((ι → ℕ) × (ι → ℕ)) →₀ P[ι], z =
      C.sum fun q p ↦ firstVertexPoly (M := M) (MvPolynomial.X (R := 𝓞 H)) 2 p *
        (edgeMonomial (MvPolynomial.X (R := 𝓞 H)) W 2 0 1 q.1 *
          edgeMonomial (MvPolynomial.X (R := 𝓞 H)) W 2 1 2 q.2) := by
  classical
  let v := MvPolynomial.X (R := 𝓞 H) (σ := ι)
  let E₁ := adamsEnvelope M (vertexIdeal v 1)
  choose B hB using fun z : E₁ ↦ rel342_02_freeFirstEdge_expansion W z
  let B₀ (x : E₁) := if x = 0 then 0 else B x
  have hB₀ (x : E₁) :
      (B₀ x).sum (fun ν p ↦ firstVertexPoly (M := M) v 1 p * edgeMonomial v W 1 0 1 ν) = x := by
    by_cases hx : x = 0
    · simp only [hx, B₀, ite_eq_left rfl, Finsupp.sum_zero_index]
    · simpa only [B₀, ite_eq_right hx] using hB x
  obtain ⟨A, hA⟩ := rel342_02_expansionSurjective v W 1 z
  refine ⟨(A.mapRange B₀ (ite_eq_left rfl)).uncurry.mapDomain Prod.swap, ?_⟩
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by rw [map_zero, zero_mul])
    (fun _ _ _ ↦ by rw [map_add, add_mul]), Finsupp.sum_uncurry_index]
  rw [Finsupp.sum_mapRange_index]
  swap
  · intro β
    rfl
  dsimp only at hA
  rw [← hA]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  dsimp only
  rw [lastEdgeTerm]
  conv_lhs => rw [← hB₀ (A β), rel342_02_map_sum_mul, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  dsimp only
  rw [rel342_02_firstVertexPoly_castSucc v 1, rel342_02_edgeMonomial_castSucc v W 1, mul_assoc]
  rfl

private theorem rel342_02_addition_expansion (ν : ι → ℕ) :
    ∃ C : ((ι → ℕ) × (ι → ℕ)) →₀ P[ι], edgeMonomial u W 2 0 2 ν =
      C.sum fun q p ↦ firstVertexPoly (M := M) u 2 p *
        (edgeMonomial u W 2 0 1 q.1 * edgeMonomial u W 2 1 2 q.2) := by
  let v := MvPolynomial.X (R := 𝓞 H) (σ := ι)
  let f : adamsEnvelope M (vertexIdeal v 2) →+* adamsEnvelope M (vertexIdeal u 2) :=
    (Subalgebra.inclusion (rel342_02_envelope_mono (M := M) (rel342_02_freeVertex_le u 2))).toRingHom
  have he (j k : Fin 3) (μ : ι → ℕ) : f (edgeMonomial v W 2 j k μ) = edgeMonomial u W 2 j k μ := by
    rw [edgeMonomial_def, edgeMonomial_def, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    apply Subtype.ext
    change (envelopeMap M _ (lineIdeal_map_le v 2 j k i) _).val = _
    rw [envelopeMap_val, envelopeMap_val]
  have hf (p : P[ι]) : f (firstVertexPoly (M := M) v 2 p) = firstVertexPoly u 2 p := by
    apply Subtype.ext
    rfl
  obtain ⟨C, hC⟩ := rel342_02_twoEdge_expansion_free W (edgeMonomial v W 2 0 2 ν)
  refine ⟨C, ?_⟩
  change edgeMonomial v W 2 0 2 ν =
    C.sum (fun q p ↦ firstVertexPoly (M := M) v 2 p *
      (edgeMonomial v W 2 0 1 q.1 * edgeMonomial v W 2 1 2 q.2)) at hC
  have hh := congrArg f hC
  rw [rel342_02_map_sum_mul, he] at hh
  refine hh.trans (Finset.sum_congr rfl (fun q _ ↦ ?_))
  dsimp only
  rw [hf, map_mul, he, he]

private theorem rel342_02_addition_injective :
    Function.Injective fun f : ((ι → ℕ) × (ι → ℕ)) →₀ P[ι] ↦
      f.sum fun q p ↦ firstVertexPoly (M := M) u 2 p *
        (edgeMonomial u W 2 0 1 q.1 * edgeMonomial u W 2 1 2 q.2) := by
  let T := MvPolynomial ι H
  let coords (p : Fin 3 × ι) : MvPolynomial (ι ⊕ ι) T :=
    let x := MvPolynomial.C (MvPolynomial.X p.2)
    let a := MvPolynomial.X (Sum.inl p.2)
    let b := MvPolynomial.X (Sum.inr p.2)
    ![x, x + a, (x + a) + b] p.1
  let d (q : (ι → ℕ) × (ι → ℕ)) : (ι ⊕ ι) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Sum.elim q.1 q.2)
  let b (q : (ι → ℕ) × (ι → ℕ)) : T :=
    algebraMap H T (∏ i, (algebraMap (𝓞 H) H (scalarFactorial M (q.1 i)))⁻¹) *
    algebraMap H T (∏ i, (algebraMap (𝓞 H) H (scalarFactorial M (q.2 i)))⁻¹)
  have hd : Function.Injective d := by
    intro q r h
    have h' := Finsupp.equivFunOnFinite.symm.injective h
    exact Prod.ext (funext fun i ↦ congrFun h' (Sum.inl i)) (funext fun i ↦ congrFun h' (Sum.inr i))
  apply rel342_02_expansion_injective u 2 coords (fun _ ↦ rfl) _ d hd b
  · intro q
    exact IsUnit.mul
      (IsUnit.map (algebraMap H T) (IsUnit.prod_iff.mpr fun i _ ↦
        rel342_02_inverseFactorial_isUnit (M := M) (q.1 i)))
      (IsUnit.map (algebraMap H T) (IsUnit.prod_iff.mpr fun i _ ↦
        rel342_02_inverseFactorial_isUnit (M := M) (q.2 i)))
  · intro q
    rw [map_mul, map_mul, rel342_02_edgeSeries_special, rel342_02_edgeSeries_special]
    have h₁ (i : ι) : coords (1, i) - coords (0, i) = MvPolynomial.X (Sum.inl i) :=
      add_sub_cancel_left _ _
    have h₂ (i : ι) : coords (2, i) - coords (1, i) = MvPolynomial.X (Sum.inr i) :=
      add_sub_cancel_left _ _
    rw [mul_mul_mul_comm]
    simp only [h₁, h₂]
    rw [← map_mul, IsScalarTower.algebraMap_apply H (MvPolynomial ι H)
      (MvPolynomial (ι ⊕ ι) (MvPolynomial ι H)), MvPolynomial.algebraMap_eq,
      (algebraMap H (MvPolynomial ι H)).map_mul]
    change MvPolynomial.C (b q) *
      ((∏ i, MvPolynomial.X (Sum.inl i) ^ q.1 i) * ∏ i, MvPolynomial.X (Sum.inr i) ^ q.2 i) = _
    have h := rel342_02_monomial_prod (Sum.elim q.1 q.2) (b q)
    rw [Fintype.prod_sum_type] at h
    exact h

end AdditionCoeffHelpers

/-- Paper: Complete §III.4.3.4, (III.4.3.4.3), p. 331. The difference of the last and the first
vertex in terms of two successive differences: `W_ν^{02}` has a unique finite expansion
`∑_{α,β} C^ν_{αβ} W_α^{01} W_β^{12}` with coefficients polynomials at the first vertex. -/
theorem existsUnique_additionCoeff (ν : ι → ℕ) :
    ∃! C : ((ι → ℕ) × (ι → ℕ)) →₀ P[ι], edgeMonomial u W 2 0 2 ν =
      C.sum fun q p ↦ firstVertexPoly (M := M) u 2 p *
        (edgeMonomial u W 2 0 1 q.1 * edgeMonomial u W 2 1 2 q.2) := by
  obtain ⟨C, hC⟩ := rel342_02_addition_expansion u W ν
  refine ⟨C, hC, fun D hD ↦ ?_⟩
  apply rel342_02_addition_injective u W
  exact hD.symm.trans hC

/-- Paper: Complete §III.4.3.4, (III.4.3.4.2), p. 331. The coefficients `A^γ_{αβ}`. -/
def productCoeff (α β γ : ι → ℕ) : P[ι] :=
  (existsUnique_productCoeff u W α β).exists.choose γ

/-- Paper: Complete §III.4.3.4, (III.4.3.4.3), p. 331. The coefficients `C^ν_{αβ}`. -/
def additionCoeff (ν α β : ι → ℕ) : P[ι] :=
  (existsUnique_additionCoeff u W ν).exists.choose (α, β)

/-- Characterization of `A^γ_{αβ}`. -/
theorem productCoeff_spec (α β : ι → ℕ) :
    ∃ A : (ι → ℕ) →₀ P[ι], (∀ γ, A γ = productCoeff u W α β γ) ∧
      edgeMonomial u W 1 0 1 α * edgeMonomial u W 1 0 1 β =
        A.sum fun γ p ↦ firstVertexPoly (M := M) u 1 p * edgeMonomial u W 1 0 1 γ :=
  ⟨_, fun _ ↦ rfl, (existsUnique_productCoeff u W α β).exists.choose_spec⟩

/-- Characterization of `C^ν_{αβ}`. -/
theorem additionCoeff_spec (ν : ι → ℕ) :
    ∃ C : ((ι → ℕ) × (ι → ℕ)) →₀ P[ι], (∀ α β, C (α, β) = additionCoeff u W ν α β) ∧
      edgeMonomial u W 2 0 2 ν = C.sum fun q p ↦ firstVertexPoly (M := M) u 2 p *
        (edgeMonomial u W 2 0 1 q.1 * edgeMonomial u W 2 1 2 q.2) :=
  ⟨_, fun _ _ ↦ rfl, (existsUnique_additionCoeff u W ν).exists.choose_spec⟩

end Vertices

end Masullo.ADIII.LTCrystals
