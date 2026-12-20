module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Charts
import Masullo.PartIII.Chapter4.LubinTateCrystals.Basic_Substitution_Imports

/-! Complete III.4.3.1.3, p. 326. Substitutions from a simplex to the edge,
including the two nonmonotone substitutions used to invert a stratification. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals

open NumberField IsDedekindDomain CategoryTheory AlgebraicGeometry
open scoped Simplicial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

section Filtration

-- Clear denominators in the rational quotient, as in CompletedDeformation.
private theorem divisionFactor_constantCoeff_ne_zero (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (M.divisionFactor v (j + 1)).constantCoeff ≠ 0 := by
  rw [M.divisionFactor_constantCoeff]
  apply (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).injective).mpr
  intro h
  have hspan := c.generates v
  rw [h, Ideal.span_singleton_zero] at hspan
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm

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

private theorem orderIdeal_le_ker {ι A : Type} [CommRing A] (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (u : adamsEnvelope M K →+* A)
    (f : TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H →+* A)
    (hf : ∀ p : P[ι], u (algebraMap _ _ p) = f (evalOrderMap M K hh r (algebraMap _ _ p))) :
    orderIdeal M K hh r ≤ RingHom.ker u := by
  intro x hx
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (allDenoms M ι) x.val
  have he : x * algebraMap P[ι] (adamsEnvelope M K) s.val = algebraMap _ _ p := Subtype.ext hs
  have hu : IsUnit (u (algebraMap _ _ s.val)) := by
    rw [hf, evalOrderMap_algebraMap]
    exact (allDenoms_units_mod_pow M K hh r s).map f
  rw [RingHom.mem_ker, ← hu.mul_left_inj, ← map_mul, he, hf, ← he, map_mul,
    (RingHom.mem_ker.mp hx : evalOrderMap M K hh r x = 0), zero_mul, map_zero, zero_mul]

private theorem envelopeMap_order_le {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    orderIdeal M K hh r ≤ (orderIdeal M L hh' r).comap (envelopeMap M φ hKL) := by
  let a := (MvPolynomial.rename (R := S) φ).restrictScalars (𝓞 H)
  have hq : K ^ r ≤ (L ^ r).comap a.toRingHom :=
    Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact pow_le_pow_left' hKL r)
  let q := Ideal.quotientMapₐ (L ^ r) a hq
  let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
  refine orderIdeal_le_ker M K hh r
    ((evalOrderMap M L hh' r).comp (envelopeMap M φ hKL)) f.toRingHom ?_
  intro p
  rw [RingHom.comp_apply, envelopeMap_algebraMap, evalOrderMap_algebraMap, evalOrderMap_algebraMap]
  rfl

private def substitution {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    adamsEnvelope M K →ₐ[S] adamsEnvelope M L where
  __ := envelopeMap M φ hKL
  commutes' s := (envelopeMap_algebraMap M φ hKL (MvPolynomial.C s)).trans
    (congrArg (algebraMap P[κ] (adamsEnvelope M L)) (MvPolynomial.rename_C φ s))

private theorem filtration_le {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    hFactorialFiltration M K hh r ≤
      (hFactorialFiltration M L hh' r).comap (substitution M φ hKL).toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, hFactorialFiltration, hFactorialFiltration,
    Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  exact Ideal.mul_mono le_rfl (Ideal.map_le_iff_le_comap.mpr
    (envelopeMap_order_le M φ hh hh' hKL r))

private theorem comp_envelopeMap {ι κ μ : Type} (φ : ι → κ) (ψ : κ → μ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} {N : Ideal P[μ]} (h1 : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (h2 : L.map (MvPolynomial.rename ψ).toRingHom ≤ N)
    (h3 : K.map (MvPolynomial.rename (ψ ∘ φ)).toRingHom ≤ N) (z : adamsEnvelope M K) :
    envelopeMap M ψ h2 (envelopeMap M φ h1 z) = envelopeMap M (ψ ∘ φ) h3 z := by
  apply Subtype.ext
  rw [envelopeMap_val, envelopeMap_val, envelopeMap_val, ← RingHom.comp_apply]
  congr 1
  apply IsLocalization.ringHom_ext (allDenoms M ι)
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, MvPolynomial.rename_rename]

end Filtration

section Substitution

variable {X : (smoothBSchemes H).FullSubcategory} (i : ConnIndex X)

local notation "K(" a ")" => deformationChartKer (i.chart ⦋a⦌)

private theorem memH (n : ℕ) : MvPolynomial.C PowerSeries.X ∈ K(n) := by
  let : Algebra (𝓞 H) i.Y.left.unop :=
    (Scheme.Spec.preimage (i.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  exact presentationMap_ker_mem_h (H := H) (fun p : Fin (n + 1) × i.U ↦ p.2.val)

private theorem reindex_le {a b : ℕ} (t : Fin (a + 1) → Fin (b + 1)) :
    K(a).map (MvPolynomial.rename (Prod.map t (id : i.U → i.U))).toRingHom ≤ K(b) := by
  let : Algebra (𝓞 H) i.Y.left.unop :=
    (Scheme.Spec.preimage (i.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  let π (n : ℕ) := presentationMap H fun p : Fin (n + 1) × i.U ↦ p.2.val
  have he : (π b).comp (MvPolynomial.rename (Prod.map t (id : i.U → i.U))).toRingHom = π a := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [π, presentationMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
    · intro p
      simp only [π, presentationMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
      rfl
  exact Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (DFunLike.congr_fun he x).trans hx

private def representative (a : ℕ) : adamsEnvelope M K(a) →+* ringAt M i a :=
  (deformationChartRingEquiv M (i.chart ⦋a⦌)).toRingEquiv.toRingHom.comp
    (Ideal.Quotient.mk (hFactorialFiltration M K(a) (memH i a) i.r.val))

private theorem representative_surjective (a : ℕ) : Function.Surjective (representative M i a) := by
  exact (deformationChartRingEquiv M (i.chart ⦋a⦌)).surjective.comp Ideal.Quotient.mk_surjective

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. Any function to the two vertices
induces a substitution on the chart rings, without a monotonicity hypothesis. -/
def subVertices {a : ℕ} (t : Fin (a + 1) → Fin 2) :
    ringAt M i a →+* ringAt M i 1 := by
  let φ := Prod.map t (id : i.U → i.U)
  let ρ := substitution M φ (reindex_le i t)
  let G := hFactorialFiltration M K(1) (memH i 1) i.r.val
  let q := Ideal.quotientMapₐ G ρ (filtration_le M φ (memH i a) (memH i 1) (reindex_le i t) i.r.val)
  exact ((deformationChartRingEquiv M (i.chart ⦋1⦌)).toAlgHom.comp
    (q.comp (deformationChartRingEquiv M (i.chart ⦋a⦌)).symm.toAlgHom)).toRingHom

private theorem subVertices_rep {a : ℕ} (t : Fin (a + 1) → Fin 2) (x : adamsEnvelope M K(a)) :
    subVertices M i t (representative M i a x) =
      representative M i 1 (envelopeMap M _ (reindex_le i t) x) := by
  let φ := Prod.map t (id : i.U → i.U)
  let ρ := substitution M φ (reindex_le i t)
  let G := hFactorialFiltration M K(1) (memH i 1) i.r.val
  let q := Ideal.quotientMapₐ G ρ (filtration_le M φ (memH i a) (memH i 1) (reindex_le i t) i.r.val)
  exact congrArg (deformationChartRingEquiv M (i.chart ⦋1⦌)) (congrArg q
    ((deformationChartRingEquiv M (i.chart ⦋a⦌)).symm_apply_apply (Ideal.Quotient.mk _ x)))

private theorem spec_of_choice {α : Type} {p : α → Prop} {x : α} {h : ∃ y, p y}
    (e : x = h.choose) : p x := e.symm ▸ h.choose_spec

private theorem ringMap_rep {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (x : adamsEnvelope M K(a)) :
    ringMap M (𝟙 i) θ (representative M i a x) =
      representative M i b (envelopeMap M _ (reindex_le i θ.toOrderHom) x) := by
  obtain ⟨ρ, hρ, hd, hv, _, hq⟩ := spec_of_choice
    (deformationChartRingHom_def M (ConnIndex.chartHom (𝟙 i) θ))
  have hx : ρ x = envelopeMap M _ (reindex_le i θ.toOrderHom) x :=
    Subtype.ext ((hv x).trans (envelopeMap_val M _ (reindex_le i θ.toOrderHom) x).symm)
  rw [ringMap, hq]
  have he := (deformationChartRingEquiv M (i.chart ⦋a⦌)).symm_apply_apply (Ideal.Quotient.mk _ x)
  exact congrArg (deformationChartRingEquiv M (i.chart ⦋b⦌))
    ((congrArg (Ideal.quotientMapₐ _ ρ hρ) he).trans (congrArg (Ideal.Quotient.mk _) hx))

/-- On simplicial operators substitution agrees with the chart arrow. -/
theorem subVertices_mono {a : ℕ} (θ : ⦋a⦌ ⟶ ⦋1⦌) (x : ringAt M i a) :
    subVertices M i θ.toOrderHom x = ringMap M (𝟙 i) θ x := by
  obtain ⟨y, rfl⟩ := representative_surjective M i a x
  rw [subVertices_rep, ringMap_rep]

/-- Substitution commutes with selecting faces and repeating vertices. -/
theorem subVertices_map {a b : ℕ} (t : Fin (b + 1) → Fin 2) (θ : ⦋a⦌ ⟶ ⦋b⦌)
    (x : ringAt M i a) :
    subVertices M i t (ringMap M (𝟙 i) θ x) = subVertices M i (t ∘ θ.toOrderHom) x := by
  obtain ⟨y, rfl⟩ := representative_surjective M i a x
  refine (congrArg (subVertices M i t) (ringMap_rep M i θ y)).trans ?_
  refine (subVertices_rep M i t _).trans (Eq.trans ?_ (subVertices_rep M i (t ∘ θ.toOrderHom) y).symm)
  apply congrArg (representative M i 1)
  exact comp_envelopeMap M (Prod.map θ.toOrderHom (id : i.U → i.U)) (Prod.map t id)
    (reindex_le i θ.toOrderHom) (reindex_le i t) (reindex_le i (t ∘ θ.toOrderHom)) y

end Substitution

end Masullo.ADIII.LTCrystals
