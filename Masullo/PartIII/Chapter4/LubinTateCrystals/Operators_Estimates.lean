module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Completions

/-! Complete, Proposition III.4.3.3.2 and Theorem III.4.3.4.2, pp. 330–332.
Order estimates, projective lifting and coefficient extraction at finite levels.
These calculations take place before summing the Taylor series. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals.Taylor

open NumberField IsDedekindDomain CategoryTheory Opposite AlgebraicGeometry
open scoped Simplicial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory}

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

variable {P : Presentation X} {N : VertexModules M X}

section SeriesHelpers

-- The substitution argument of Basis.OrderHelpers, needed here for arbitrary edges.
variable (M)

private theorem sw339_42_divisionFactor_constantCoeff_ne_zero (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (M.divisionFactor v (j + 1)).constantCoeff ≠ 0 := by
  rw [M.divisionFactor_constantCoeff]
  apply (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).injective).mpr
  intro h
  have hspan := c.generates v
  rw [h, Ideal.span_singleton_zero] at hspan
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm

private theorem sw339_42_allDenoms_units_of_nilpotent_h {ι A : Type} [CommRing A]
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
  apply IsNilpotent.isUnit_add_left_of_commute _ (hc _ (sw339_42_divisionFactor_constantCoeff_ne_zero M v j))
    (Commute.all _ _)
  obtain ⟨n, hn⟩ := hh
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

private theorem sw339_42_allDenoms_units_mod_pow {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (s : allDenoms M ι) :
    IsUnit ((Algebra.TensorProduct.includeLeft :
        (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H).toRingHom.comp
      (Ideal.Quotient.mk (K ^ r)) s.val) := by
  let A := TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H
  let l : (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] A := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  let f := l.toRingHom.comp (Ideal.Quotient.mk (K ^ r))
  apply sw339_42_allDenoms_units_of_nilpotent_h M f _ _ s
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

private theorem sw339_42_orderIdeal_le_ker {ι A : Type} [CommRing A] (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (u : adamsEnvelope M K →+* A)
    (f : TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H →+* A)
    (hf : ∀ p : P[ι], u (algebraMap _ _ p) = f (evalOrderMap M K hh r (algebraMap _ _ p))) :
    orderIdeal M K hh r ≤ RingHom.ker u := by
  intro x hx
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (allDenoms M ι) x.val
  have he : x * algebraMap P[ι] (adamsEnvelope M K) s.val = algebraMap _ _ p := Subtype.ext hs
  have hu : IsUnit (u (algebraMap _ _ s.val)) := by
    rw [hf, evalOrderMap_algebraMap]
    exact (sw339_42_allDenoms_units_mod_pow M K hh r s).map f
  rw [RingHom.mem_ker, ← hu.mul_left_inj, ← map_mul, he, hf, ← he, map_mul,
    (RingHom.mem_ker.mp hx : evalOrderMap M K hh r x = 0), zero_mul, map_zero, zero_mul]

/-- A substitution that preserves the presenting ideal respects the order filtration. -/
theorem envelopeMap_order_le {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    orderIdeal M K hh r ≤ (orderIdeal M L hh' r).comap (envelopeMap M φ hKL) := by
  let a := (MvPolynomial.rename (R := S) φ).restrictScalars (𝓞 H)
  have hq : K ^ r ≤ (L ^ r).comap a.toRingHom :=
    Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact pow_le_pow_left' hKL r)
  let q := Ideal.quotientMapₐ (L ^ r) a hq
  let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
  refine sw339_42_orderIdeal_le_ker M K hh r
    ((evalOrderMap M L hh' r).comp (envelopeMap M φ hKL)) f.toRingHom ?_
  intro p
  rw [RingHom.comp_apply, envelopeMap_algebraMap, evalOrderMap_algebraMap, evalOrderMap_algebraMap]
  rfl

/-- Reduction of an envelope to a chart preserves the base scalars. -/
theorem toRing_alg (P : Presentation X) (a : ℕ) (r : ℕ+) (s : S) :
    P.toRing M a r (algebraMap S _ s) = algebraMap S (ringAt M (P.index r) a) s := by
  rw [Presentation.toRing_def]
  exact (deformationChartRingEquiv M ((P.index r).chart ⦋a⦌)).commutes s

end SeriesHelpers

section FactorialHelpers

open scoped TensorProduct

private theorem sw339_42_unit_surj {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Surjective φ) (V : ModuleCat.{0} A) :
    Function.Surjective ((ModuleCat.extendRestrictScalarsAdj φ).unit.app V) := by
  let := φ.toAlgebra
  suffices Function.Surjective (TensorProduct.mk A B V 1) from this
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    obtain ⟨a, rfl⟩ := hφ b
    refine ⟨a • x, ?_⟩
    rw [TensorProduct.mk_apply, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  | add _ _ h k =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨y, rfl⟩ := k
    exact ⟨x + y, map_add _ x y⟩

/-- A vector that vanishes after base change has every linear coordinate in the kernel. -/
private theorem sw339_42_unit_ker {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (V : ModuleCat.{0} A) (x : V) (hx : (ModuleCat.extendRestrictScalarsAdj φ).unit.app V x = 0)
    (f : V →ₗ[A] A) : φ (f x) = 0 := by
  let := φ.toAlgebra
  have hz : (1 : B) ⊗ₜ[A] x = 0 := hx
  let l := (Algebra.linearMap A B).comp f
  exact (LinearMap.liftBaseChange_one_tmul B l x).symm.trans
    ((congrArg (l.liftBaseChange B) hz).trans (map_zero _))

private theorem sw339_42_projective_sum {A : Type} [CommRing A] {V : Type}
    [AddCommGroup V] [Module A V] (hp : Module.Projective A V) (x : V) :
    ∃ (s : Finset V) (f : V → V →ₗ[A] A), x = ∑ i ∈ s, f i x • i := by
  obtain ⟨l, hl⟩ := hp.out
  exact ⟨(l x).support, fun i ↦ (Finsupp.lapply i).comp l, (hl x).symm⟩

private theorem sw339_42_change_surj (hN : IsProjectiveCartesian M X N)
    {r t : ℕ+} (h : r ≤ t) : Function.Surjective (Value.change N (P.idHom.atLevel h)) := by
  let f := (P.idHom.atLevel h).op
  let R := vertexRings M X
  have hs : Function.Surjective (R.map f).hom := by
    intro x
    obtain ⟨z, hz⟩ := (P.toRing_surjective_ker M 0 r).1 x
    exact ⟨P.toRing M 0 t z, (P.toRing_compatible M 0 z h).trans hz⟩
  have := hN.2 f
  let e := asIso (Masullo.ADIV.chartPullback R N f)
  intro y
  obtain ⟨x, hx⟩ := sw339_42_unit_surj _ hs (N.obj (op (P.index t)))
    (e.inv (valueEquiv N _ y))
  refine ⟨(valueEquiv N _).symm x, (valueEquiv N _).injective ?_⟩
  rw [Value.change_def, AddEquiv.apply_symm_apply]
  exact (Masullo.ADIV.chartPullback_one_tmul R N f x).symm.trans
    ((congrArg (fun w ↦ e.hom w) hx).trans (ConcreteCategory.congr_hom e.inv_hom_id _))

private theorem sw339_42_unit_div {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (V : ModuleCat.{0} A) (hp : Module.Projective A V) (x : V)
    (hx : (ModuleCat.extendRestrictScalarsAdj φ).unit.app V x = 0)
    (b : A) (hd : ∀ z, φ z = 0 → b ∣ z) : ∃ y : V, x = b • y := by
  obtain ⟨s, l, hl⟩ := sw339_42_projective_sum hp x
  have h (i : V) : ∃ c, l i x = b * c := hd _ (sw339_42_unit_ker φ V x hx (l i))
  choose c hc using h
  exact ⟨∑ i ∈ s, c i • i, hl.trans (by simp only [Finset.smul_sum, hc, mul_smul])⟩

/-- Each coordinate of a vector in the transition kernel lifts to an element of
`G_r = b_r M_r`. Recombine the coordinates using projectivity. -/
private theorem sw339_42_ker_div (hN : IsProjectiveCartesian M X N)
    {r t : ℕ+} (h : r ≤ t) (x : Value N (P.index t))
    (hx : Value.change N (P.idHom.atLevel h) x = 0) :
    ∃ y, x = factorialSeries M r • (y : Value N (P.index t)) := by
  let f := (P.idHom.atLevel h).op
  let R := vertexRings M X
  let a := valueEquiv N (P.index t) x
  have := hN.2 f
  let e := asIso (Masullo.ADIV.chartPullback R N f)
  have hz : (ModuleCat.extendRestrictScalarsAdj (R.map f).hom).unit.app _ a = 0 := by
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    have ha := Value.change_def N (P.idHom.atLevel h) x
    rw [hx, map_zero] at ha
    exact (Masullo.ADIV.chartPullback_one_tmul R N f a).trans
      (ha.symm.trans (map_zero e.hom.hom).symm)
  let b := algebraMap S (ringAt M (P.index t) 0) (factorialSeries M r)
  have hd (u : ringAt M (P.index t) 0) (hu : (R.map f).hom u = 0) : b ∣ u := by
    obtain ⟨z, rfl⟩ := (P.toRing_surjective_ker M 0 t).1 u
    have hk : z ∈ RingHom.ker (P.toRing M 0 r) :=
      RingHom.mem_ker.mpr ((P.toRing_compatible M 0 z h).symm.trans hu)
    rw [(P.toRing_surjective_ker M 0 r).2, hFactorialFiltration, Ideal.mem_span_singleton_mul] at hk
    obtain ⟨w, _, rfl⟩ := hk
    exact ⟨P.toRing M 0 t w, by rw [map_mul, toRing_alg]⟩
  obtain ⟨y, hy⟩ := sw339_42_unit_div (R.map f).hom _ (hN.1 (op (P.index t))).2 a hz b hd
  refine ⟨(valueEquiv N _).symm y, (valueEquiv N _).injective ?_⟩
  rw [scalar_smul_value]
  refine hy.trans ?_
  let b' : (vertexRings M X).obj (op (P.index t)) := b
  exact ((valueEquiv_smul N (P.index t) b ((valueEquiv N _).symm y)).trans
    (congrArg (b' • ·) ((valueEquiv N (P.index t)).apply_symm_apply y))).symm

variable (M)

private theorem sw339_42_factorial_prod {n m : ℕ} (hn : n ≤ m)
    (s : Finset (HeightOneSpectrum (𝓞 F))) (hs : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal.absNorm ≤ m → v ∈ s) :
    factorialSeries M n = ∏ v ∈ s, ∏ j ∈ Finset.Icc 1 m,
      M.divisionFactor v j ^ (n / v.asIdeal.absNorm ^ j) := by
  rw [factorialSeries]
  refine (finprod_eq_finsetProd_of_mulSupport_subset _ (s := s) ?_).trans ?_
  · intro v hv
    apply hs
    by_contra! h
    apply hv
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [Nat.div_eq_of_lt ((hn.trans_lt h).trans_le (le_self_pow₀ (by omega)
      (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1))), pow_zero]
  · refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_subset (Finset.Icc_subset_Icc_right hn) ?_
    intro j hj hjn
    have hnj : n < j := by simp only [Finset.mem_Icc] at hj hjn; omega
    rw [Nat.div_eq_of_lt (hnj.trans (Nat.lt_pow_self (HeightOneSpectrum.one_lt_absNorm v))), pow_zero]

private theorem sw339_42_factorial_dvd (r t : ℕ) :
    factorialSeries M r * factorialSeries M t ∣ factorialSeries M (t + r) := by
  classical
  let hs : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ t + r}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (t + r)
  have h : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal.absNorm ≤ t + r → v ∈ hs.toFinset :=
    fun _ hv ↦ hs.mem_toFinset.mpr hv
  rw [mul_comm, sw339_42_factorial_prod M (Nat.le_add_right t r) _ h,
    sw339_42_factorial_prod M (Nat.le_add_left r t) _ h, sw339_42_factorial_prod M le_rfl _ h,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun v _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ ?_
  rw [← pow_add]
  exact pow_dvd_pow _ Nat.div_add_div_le_add_div

private theorem sw339_42_factorial_cancel {ι : Type} (K : Ideal P[ι]) (r : ℕ)
    (x y : adamsEnvelope M K)
    (h : algebraMap S (adamsEnvelope M K) (factorialSeries M r) * x =
      algebraMap S (adamsEnvelope M K) (factorialSeries M r) * y) : x = y := by
  classical
  have hd : MvPolynomial.C (factorialSeries M r) ∈ allDenoms M ι := by
    let hs : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ r}.Finite :=
      Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le r
    rw [sw339_42_factorial_prod M (le_refl r) hs.toFinset (fun _ hv ↦ hs.mem_toFinset.mpr hv),
      map_prod]
    refine Submonoid.prod_mem _ fun v _ ↦ ?_
    rw [map_prod]
    refine Submonoid.prod_mem _ fun j hj ↦ ?_
    rw [map_pow]
    apply Submonoid.pow_mem
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
    rw [hk]
    exact le_iSup (fun u ↦ primeDenoms M u ι) v (Submonoid.subset_closure ⟨k, rfl⟩)
  apply Subtype.ext
  exact (IsLocalization.map_units (Localization (allDenoms M ι)) ⟨_, hd⟩).mul_right_inj.mp
    (congrArg Subtype.val h)

/-- The floor exponents give `G_{t+r} ⊆ b_r G_t`. Cancel `b_r` in the localization before reducing. -/
private theorem sw339_42_ring_torsion (P : Presentation X) (t r : ℕ+)
    (z : ringAt M (P.index (t + r)) 0)
    (hz : algebraMap S _ (factorialSeries M r) * z = 0) :
    ringMap M (P.idHom.atLevel (PNat.lt_add_right t r).le) (𝟙 ⦋0⦌) z = 0 := by
  obtain ⟨x, rfl⟩ := (P.toRing_surjective_ker M 0 (t + r)).1 z
  rw [← toRing_alg M P 0 (t + r), ← map_mul, ← RingHom.mem_ker,
    (P.toRing_surjective_ker M 0 (t + r)).2, hFactorialFiltration, Ideal.mem_span_singleton_mul] at hz
  obtain ⟨w, hw, he⟩ := hz
  rw [Presentation.toRing_compatible, ← RingHom.mem_ker, (P.toRing_surjective_ker M 0 t).2,
    hFactorialFiltration]
  let K := vertexIdeal (H := H) P.coord 0
  have ha : orderIdeal M K (vertexIdeal_mem_h P.coord 0) (t + r : ℕ+) ≤
      orderIdeal M K (vertexIdeal_mem_h P.coord 0) t := by
    let q := Ideal.Quotient.factorₐ (𝓞 H) (Ideal.pow_le_pow_right (I := K) (Nat.le_add_right t r))
    let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
    refine sw339_42_orderIdeal_le_ker M K _ _ _ f.toRingHom ?_
    intro p
    rw [evalOrderMap_algebraMap, evalOrderMap_algebraMap]
    rfl
  obtain ⟨d, hd⟩ := sw339_42_factorial_dvd M r t
  rw [PNat.add_coe, hd, map_mul, map_mul, mul_assoc, mul_assoc] at he
  rw [← sw339_42_factorial_cancel M K r _ _ he]
  exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
    (Ideal.mul_mem_left _ _ (ha hw))

variable {M}

private theorem sw339_42_torsion (hN : IsProjectiveCartesian M X N) (t r : ℕ+)
    (x : Value N (P.index (t + r))) (hx : factorialSeries M r • x = 0) :
    Value.change N (P.idHom.atLevel (PNat.lt_add_right t r).le) x = 0 := by
  let i := P.index (t + r)
  let a := valueEquiv N i x
  obtain ⟨s, f, hf⟩ := sw339_42_projective_sum (hN.1 (op i)).2 a
  have hz := congrArg (valueEquiv N i) hx
  rw [scalar_smul_value, map_zero] at hz
  let b : (vertexRings M X).obj (op i) := algebraMap S (ringAt M i 0) (factorialSeries M r)
  have hv := (valueEquiv_smul N i b x).symm.trans hz
  let g := (P.idHom.atLevel (PNat.lt_add_right t r).le).op
  apply (valueEquiv N (P.index t)).injective
  rw [Value.change_def, map_zero]
  refine (congrArg (fun z ↦ N.map g z) hf).trans ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj := congrArg (f j) hv
  rw [map_smul, map_zero] at hj
  have hk : ((vertexRings M X).map g).hom (f j a) = 0 :=
    sw339_42_ring_torsion M P t r (f j a) hj
  exact (PresheafOfModules.map_smul N g (f j a) j).trans
    ((congrArg (fun u : (vertexRings M X).obj (op (P.index t)) ↦
      u • (N.map g j : N.obj (op (P.index t)))) hk).trans (zero_smul _ _))

private theorem sw339_42_trans {s t r : ℕ+} (h : s ≤ t) (k : t ≤ r) (x : Value N (P.index r)) :
    Value.change N (P.idHom.atLevel h) (Value.change N (P.idHom.atLevel k) x) =
      Value.change N (P.idHom.atLevel (h.trans k)) x := by
  rw [Value.change_comp]
  exact congrArg (fun f ↦ Value.change N f x) (ConnIndexHom.ext (Category.id_comp _))

private theorem sw339_42_change_smul {s t : ℕ+} (h : s ≤ t) (b : S) (x : Value N (P.index t)) :
    Value.change N (P.idHom.atLevel h) (b • x) = b • Value.change N (P.idHom.atLevel h) x :=
  ((Value.change N _).map_smulₛₗ _ x).trans
    (congrArg (· • Value.change N (P.idHom.atLevel h) x)
      (AlgHom.commutes (ringMap M (P.idHom.atLevel h) (𝟙 ⦋0⦌)) b))

/-- Lift successively starting just above `r` and project from `t + r` to supply level `t`. -/
theorem extend (hN : IsProjectiveCartesian M X N) (r : ℕ+)
    (y : Value N (P.index r)) : ∃ m : completedModule P N, m.val r = y := by
  let h (t : ℕ+) : t + r ≤ t + 1 + r := Nat.add_le_add_right (Nat.le_succ t) r
  let V (t : ℕ+) := Value N (P.index (t + r))
  let z : ∀ t, V t := fun t ↦ PNat.recOn (p := V) t
    (sw339_42_change_surj hN (P := P) (PNat.lt_add_left r 1).le y).choose
    (fun i x ↦ (sw339_42_change_surj hN (P := P) (h i) x).choose)
  have hz (t : ℕ+) : Value.change N (P.idHom.atLevel (h t)) (z (t + 1)) = z t := by
    dsimp only [z]
    rw [PNat.recOn_succ]
    exact (sw339_42_change_surj hN (P := P) (h t) _).choose_spec
  let m := fun s ↦ Value.change N (P.idHom.atLevel (PNat.lt_add_right s r).le) (z s)
  have he (t : ℕ+) (s : ℕ+) (hst : s ≤ t) :
      Value.change N (P.idHom.atLevel (hst.trans (PNat.lt_add_right t r).le)) (z t) = m s := by
    induction t using PNat.recOn with
    | one =>
      obtain rfl := le_antisymm hst (show (1 : ℕ+) ≤ s from s.property)
      rfl
    | succ t ih =>
      rcases hst.eq_or_lt with he | he
      · subst s
        rfl
      · have hs := PNat.lt_add_one_iff.mp he
        rw [← sw339_42_trans (hs.trans (PNat.lt_add_right t r).le) (h t), hz]
        exact ih hs
  refine ⟨⟨m, fun s t hst ↦ (sw339_42_trans hst _ (z t)).trans (he t s hst)⟩, ?_⟩
  have hy (t : ℕ+) : Value.change N (P.idHom.atLevel (PNat.lt_add_left r t).le) (z t) = y := by
    induction t using PNat.recOn with
    | one => exact (sw339_42_change_surj hN (P := P) (PNat.lt_add_left r 1).le y).choose_spec
    | succ t ih => rw [← sw339_42_trans (PNat.lt_add_left r t).le (h t), hz, ih]
  exact hy r

/-- A multiple of the factorial at order `r` lifts to a multiple in the inverse limit. -/
theorem lift_multiple (_hN : IsProjectiveCartesian M X N) (r : ℕ+) (m : completedModule P N)
    (y : Value N (P.index r)) (hy : m.val r = factorialSeries M r • y) :
    ∃ n : completedModule P N, m = factorialSeries M r • n := by
  have hd (t : ℕ+) : ∃ z, m.val (t + r) = factorialSeries M r • z := by
    let h := (PNat.lt_add_left r t).le
    obtain ⟨x, hx⟩ := sw339_42_change_surj _hN (P := P) h y
    obtain ⟨w, hw⟩ := sw339_42_ker_div _hN (P := P) h
      (m.val (t + r) - factorialSeries M r • x) (by
        rw [map_sub, m.property h, sw339_42_change_smul, hx, hy, sub_self])
    exact ⟨w + x, (sub_eq_iff_eq_add.mp hw).trans (smul_add _ _ _).symm⟩
  choose z hz using hd
  let h (t : ℕ+) := (PNat.lt_add_right t r).le
  let n := fun t ↦ Value.change N (P.idHom.atLevel (h t)) (z t)
  have hn : n ∈ completedModule P N := by
    intro s t hst
    let k : s + r ≤ t + r := Nat.add_le_add_right hst r
    have he := sw339_42_torsion _hN (P := P) s r
      (Value.change N (P.idHom.atLevel k) (z t) - z s) (by
        rw [smul_sub, ← sw339_42_change_smul, ← hz, ← hz, m.property k, sub_self])
    rw [map_sub, sw339_42_trans, sub_eq_zero] at he
    exact (sw339_42_trans hst (h t) (z t)).trans he
  refine ⟨⟨n, hn⟩, Subtype.ext (funext fun t ↦ ?_)⟩
  exact (m.property (h t)).symm.trans
    ((congrArg (Value.change N (P.idHom.atLevel (h t))) (hz t)).trans
      (sw339_42_change_smul (h t) _ _))

end FactorialHelpers

section KernelCoordinates

private theorem unit_zero {K : Type 1} [Category.{0} K]
    (R : Kᵒᵖ ⥤ CommRingCat.{0}) (L : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat))
    {i j : Kᵒᵖ} (f : i ⟶ j) (h : IsIso (Masullo.ADIV.chartPullback R L f))
    (x : L.obj i) (hx : L.map f x = 0) :
    (ModuleCat.extendRestrictScalarsAdj (R.map f).hom).unit.app _ x = 0 := by
  let e := Masullo.ADIV.chartPullback R L f
  exact (ConcreteCategory.bijective_of_isIso e).injective
    ((Masullo.ADIV.chartPullback_one_tmul R L f x).trans (hx.trans (map_zero e.hom).symm))

private theorem kernel_coordinates {P : Presentation X} {N : VertexModules M X}
    (hN : IsProjectiveCartesian M X N) {r s : ℕ+} (h : r ≤ s)
    (x : Value N (P.index s)) (hx : Value.change N (P.idHom.atLevel h) x = 0) :
    ∃ (t : Finset (N.obj (op (P.index s))))
      (b : N.obj (op (P.index s)) → (vertexRings M X).obj (op (P.index s))),
      valueEquiv N (P.index s) x = ∑ j ∈ t, b j • j ∧
      ∀ j, ((vertexRings M X).map (P.idHom.atLevel h).op).hom (b j) = 0 := by
  let f := (P.idHom.atLevel h).op
  let R := vertexRings M X
  let a := valueEquiv N (P.index s) x
  have hx' : N.map f a = 0 := (Value.change_def N (P.idHom.atLevel h) x).symm.trans
    ((congrArg (valueEquiv N (P.index r)) hx).trans (map_zero _))
  have hz := unit_zero R N f (hN.2 f) a hx'
  obtain ⟨t, b, hb⟩ := sw339_42_projective_sum (hN.1 (op (P.index s))).2 a
  exact ⟨t, fun j ↦ b j a, hb, fun j ↦ sw339_42_unit_ker (R.map f).hom _ a hz (b j)⟩

private theorem lift_pair (hN : IsProjectiveCartesian M X N) {r s : ℕ+} (h : r ≤ s)
    (b : ringAt M (P.index s) 0) (hb : ringMap M (P.idHom.atLevel h) (𝟙 ⦋0⦌) b = 0)
    (x : Value N (P.index s)) :
    ∃ (u : completedRing M P 0) (w : completedModule P N), u.val r = 0 ∧
      (u • w).val s = b • x := by
  obtain ⟨z, rfl⟩ := (P.toRing_surjective_ker M 0 s).1 b
  obtain ⟨w, hw⟩ := extend (P := P) hN s x
  refine ⟨toCompletedRing M P 0 z, w, ?_, ?_⟩
  · exact (toCompletedRing_val M P 0 z r).trans ((P.toRing_compatible M 0 z h).symm.trans hb)
  · rw [completed_smul_val, toCompletedRing_val, hw]

/-- A continuous additive map which kills L_r N kills the whole projection kernel.
Use a projective decomposition at the order s witnessing continuity. -/
theorem density (hN : IsProjectiveCartesian M X N) {r s : ℕ+} (h : r ≤ s)
    {Z : Type} [AddCommGroup Z] (T : completedModule P N →+ Z)
    (hT : ∀ m, m.val s = 0 → T m = 0)
    (hL : ∀ f : completedRing M P 0, f.val r = 0 → ∀ m, T (f • m) = 0)
    (m : completedModule P N) (hm : m.val r = 0) : T m = 0 := by
  let i := P.index s
  obtain ⟨t, b, hb, hzero⟩ := kernel_coordinates hN h (m.val s) ((m.property h).trans hm)
  have hk (x : N.obj (op i)) : ∃ y : completedModule P N,
      valueEquiv N i (y.val s) = b x • x ∧ T y = 0 := by
    obtain ⟨u, w, hu, hw⟩ := lift_pair (P := P) hN h (b x) (hzero x) ((valueEquiv N i).symm x)
    refine ⟨u • w, (congrArg (valueEquiv N i) hw).trans ?_, hL u hu w⟩
    exact (valueEquiv_smul N i (b x) _).trans
      (congrArg (b x • ·) ((valueEquiv N i).apply_symm_apply x))
  choose y hy hTy using hk
  let ev : completedModule P N →+ N.obj (op i) :=
    AddMonoidHom.mk' (fun w ↦ valueEquiv N i (w.val s)) fun x y ↦
      map_add (valueEquiv N i) (x.val s) (y.val s)
  have he : ev m = ev (∑ x ∈ t, y x) :=
    hb.trans ((Finset.sum_congr rfl fun x _ ↦ (hy x).symm).trans (map_sum ev _ _).symm)
  have hsum := hT (m - ∑ x ∈ t, y x) ((valueEquiv N i).injective
    ((map_sub ev _ _).trans ((sub_eq_zero.mpr he).trans (map_zero (valueEquiv N i)).symm)))
  rw [map_sub, map_sum, Finset.sum_eq_zero (fun x _ ↦ hTy x), sub_zero] at hsum
  exact hsum

end KernelCoordinates

/-- Clear the denominator before restricting to equal vertices. Cancellation is
in the envelope, before passing to a finite quotient where it may fail. -/
theorem diagonal_line {ι : Type} {K : Ideal P[ι]} (W : DividedBasis M)
    (φ : Fin 2 → ι) (h : (lineIdeal H).map (MvPolynomial.rename φ).toRingHom ≤ K)
    (e : ∀ l, φ l = φ 0) (n : ℕ) (hn : 0 < n) :
    envelopeMap M φ h (W.W n) = 0 := by
  have hz : MvPolynomial.rename φ (W.num n) = 0 := by
    have eq : φ = (fun _ : Unit ↦ φ 0) ∘ (fun _ : Fin 2 ↦ ()) := funext e
    rw [eq, ← MvPolynomial.rename_rename, W.diagonal n hn, map_zero]
  have hs : envelopeMap M φ h (algebraMap S _ (factorialSeries M n)) =
      algebraMap S (adamsEnvelope M K) (factorialSeries M n) := by
    exact (envelopeMap_algebraMap M φ h (MvPolynomial.C (factorialSeries M n))).trans
      (congrArg (algebraMap P[ι] (adamsEnvelope M K)) (MvPolynomial.rename_C φ _))
  apply sw339_42_factorial_cancel M K n
  rw [← hs, ← map_mul, W.clear, envelopeMap_algebraMap, hz, map_zero, mul_zero]

section CoefficientHelpers

variable (P : Presentation X) (W : DividedBasis M)

private theorem sw339_42_smooth : Algebra.Smooth (𝓞 H) P.ring := by
  have hEt : Etale P.Y.hom := P.Y.prop
  have h1 : AlgebraicGeometry.Smooth P.Y.hom := by infer_instance
  have h2 : AlgebraicGeometry.Smooth X.obj.hom := X.property
  have h : AlgebraicGeometry.Smooth
      (Spec.map (Scheme.Spec.preimage (P.Y.hom ≫ X.obj.hom)).unop) := by
    show AlgebraicGeometry.Smooth (Scheme.Spec.map (Scheme.Spec.preimage (P.Y.hom ≫ X.obj.hom)))
    rw [Scheme.Spec.map_preimage]
    exact MorphismProperty.comp_mem _ _ _ h1 h2
  exact RingHom.Smooth.toAlgebra (HasRingHomProperty.Spec_iff.mp h)

private theorem sw339_42_surjective :
    Function.Surjective (presentationMap H P.coord) := by
  intro y
  have hy : y ∈ Algebra.adjoin (𝓞 H) {x : P.ring | x ∈ P.U} := by
    have h : Algebra.adjoin (𝓞 H) {x : P.ring | x ∈ P.U} = ⊤ := P.gen
    rw [h]
    exact Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨MvPolynomial.X ⟨x, hx⟩, by rw [presentationMap, MvPolynomial.eval₂Hom_X']; rfl⟩
  | algebraMap r =>
    refine ⟨MvPolynomial.C (PowerSeries.C r), ?_⟩
    rw [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, PowerSeries.constantCoeff_C]
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩

local notation "E[" a "]" => adamsEnvelope M (vertexIdeal (H := H) P.coord a)
local notation "I[" a "," r "]" => orderIdeal M (vertexIdeal (H := H) P.coord a)
  (vertexIdeal_mem_h P.coord a) r

private def sw339_42_basis (a : ℕ) : ((P.U → ℕ) →₀ E[a]) ≃+ E[a+1] :=
  AddEquiv.ofBijective (Finsupp.liftAddHom fun ν ↦
    (AddMonoidHom.mulRight (edgeMonomial P.coord W (a + 1) (Fin.last a).castSucc
      (Fin.last (a + 1)) ν)).comp (vertexEnvelopeMap M P.coord (Fin.castSucc (n := a + 1))).toAddMonoidHom)
    (envelope_direct P.coord W (sw339_42_smooth P) (sw339_42_surjective P) a)

private theorem sw339_42_basis_apply (a : ℕ) (f : (P.U → ℕ) →₀ E[a]) :
    sw339_42_basis P W a f = f.sum (lastEdgeTerm P.coord W a) := by rfl

private def sw339_42_extract {A B ι : Type} [CommRing A] [CommRing B]
    (e : (ι →₀ A) ≃+ B) (i : ι) : B →+ A :=
  AddMonoidHom.mk' (fun z ↦ e.symm z i) fun x y ↦ by rw [map_add, Finsupp.add_apply]

private theorem sw339_42_extract_spec {A B ι : Type} [CommRing A] [CommRing B] [DecidableEq ι]
    (e : (ι →₀ A) ≃+ B) (p : A →+* B) (w : ι → B)
    (he : ∀ f, e f = f.sum (fun j b ↦ p b * w j)) (i : ι) :
    (∀ b z, sw339_42_extract e i (p b * z) = b * sw339_42_extract e i z) ∧
    (∀ j b, sw339_42_extract e i (p b * w j) = if j = i then b else 0) := by
  constructor
  · intro b z
    obtain ⟨f, rfl⟩ := e.surjective z
    have h : p b * e f = e (f.mapRange (fun x ↦ b * x) (mul_zero _)) := by
      rw [he, he, Finsupp.sum_mapRange_index (fun _ ↦ by rw [map_zero, zero_mul]), Finsupp.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      rw [map_mul, mul_assoc]
    rw [h]
    simp only [sw339_42_extract, AddMonoidHom.mk'_apply, AddEquiv.symm_apply_apply,
      Finsupp.mapRange_apply]
  · intro j b
    have h : e (Finsupp.single j b) = p b * w j := by
      rw [he, Finsupp.sum_single_index (by rw [map_zero, zero_mul])]
    rw [← h, sw339_42_extract, AddMonoidHom.mk'_apply, AddEquiv.symm_apply_apply, Finsupp.single_apply]

private def sw339_42_last (a : ℕ) (ν : P.U → ℕ) : E[a+1] →+ E[a] :=
  sw339_42_extract (sw339_42_basis P W a) ν

private theorem sw339_42_last_mul (a : ℕ) (ν : P.U → ℕ) (b : E[a]) (z : E[a+1]) :
    sw339_42_last P W a ν (vertexEnvelopeMap M P.coord Fin.castSucc b * z) =
      b * sw339_42_last P W a ν z :=
  (sw339_42_extract_spec (sw339_42_basis P W a) (vertexEnvelopeMap M P.coord Fin.castSucc)
    (edgeMonomial P.coord W (a + 1) (Fin.last a).castSucc (Fin.last (a + 1)))
    (sw339_42_basis_apply P W a) ν).1 b z

private theorem sw339_42_last_eq (a : ℕ) (ν μ : P.U → ℕ) (b : E[a]) :
    sw339_42_last P W a ν (lastEdgeTerm P.coord W a μ b) = if μ = ν then b else 0 :=
  (sw339_42_extract_spec (sw339_42_basis P W a) (vertexEnvelopeMap M P.coord Fin.castSucc)
    (edgeMonomial P.coord W (a + 1) (Fin.last a).castSucc (Fin.last (a + 1)))
    (sw339_42_basis_apply P W a) ν).2 μ b

variable (M)

/-- Substitution in the envelope respects composition. -/
theorem envelopeMap_comp {ι κ μ : Type} {K : Ideal P[ι]} {L : Ideal P[κ]}
    {J : Ideal P[μ]} (φ : ι → κ) (ψ : κ → μ) (χ : ι → μ)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (hLJ : L.map (MvPolynomial.rename ψ).toRingHom ≤ J)
    (hKJ : K.map (MvPolynomial.rename χ).toRingHom ≤ J) (h : ψ ∘ φ = χ) (x : adamsEnvelope M K) :
    envelopeMap M ψ hLJ (envelopeMap M φ hKL x) = envelopeMap M χ hKJ x := by
  subst χ
  apply Subtype.ext
  rw [envelopeMap_val, envelopeMap_val, envelopeMap_val, ← RingHom.comp_apply]
  symm
  apply RingHom.congr_fun
  apply IsLocalization.map_unique
  intro p
  simp only [RingHom.comp_apply, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, MvPolynomial.rename_rename]

/-- Inclusion of the first vertex in the envelope with several edges. -/
@[expose] def front (a : ℕ) : E[0] →+* E[a] :=
  vertexEnvelopeMap M P.coord (fun _ ↦ 0)

private theorem sw339_42_front_zero (b : E[0]) : front M P 0 b = b := by
  apply Subtype.ext
  rw [front, vertexEnvelopeMap, envelopeMap_val]
  let φ : Fin 1 × P.U → Fin 1 × P.U := fun p ↦ (0, p.2)
  have h : φ = id := funext fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl
  have he : IsLocalization.map (Localization (allDenoms M (Fin 1 × P.U)))
      (MvPolynomial.rename φ).toRingHom (allDenoms_rename_le M φ) = RingHom.id _ := by
    apply IsLocalization.map_unique
    intro p
    simp only [h, RingHom.id_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_id_apply]
  exact RingHom.congr_fun he b.val

private theorem sw339_42_front_succ (a : ℕ) (b : E[0]) :
    vertexEnvelopeMap M P.coord Fin.castSucc (front M P a b) =
      front M P (a + 1) b :=
  envelopeMap_comp M _ _ _ (vertexIdeal_map_le P.coord (fun _ : Fin 1 ↦ (0 : Fin (a + 1))))
    (vertexIdeal_map_le P.coord Fin.castSucc) (vertexIdeal_map_le P.coord (fun _ ↦ 0)) rfl b

variable {M}

/-- Product of divided polynomials on consecutive edges of the envelope. -/
@[expose] def monomial (a : ℕ) (ν : Fin a → P.U → ℕ) : E[a] :=
  ∏ i, edgeMonomial P.coord W a i.castSucc i.succ (ν i)

private theorem sw339_42_monomial_succ (a : ℕ) (ν : Fin (a + 1) → P.U → ℕ) :
    monomial P W (a + 1) ν =
      lastEdgeTerm P.coord W a (ν (Fin.last a)) (monomial P W a (Fin.init ν)) := by
  rw [monomial, Fin.prod_univ_castSucc, lastEdgeTerm, monomial, map_prod]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [edgeMonomial_def, edgeMonomial_def, map_prod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  symm
  refine envelopeMap_comp M _ _ _ (lineIdeal_map_le P.coord a i.castSucc i.succ x)
    (vertexIdeal_map_le P.coord Fin.castSucc) (lineIdeal_map_le P.coord _ _ _ x) ?_ _
  funext j
  fin_cases j <;> rfl

/-- Extract the chosen coefficient one edge at a time, starting from the last edge. -/
private def sw339_42_coeff : (a : ℕ) → (Fin a → P.U → ℕ) → E[a] →+ E[0]
  | 0, _ => AddMonoidHom.id _
  | a + 1, ν => (sw339_42_coeff a (Fin.init ν)).comp (sw339_42_last P W a (ν (Fin.last a)))

private theorem sw339_42_coeff_mul (a : ℕ) (ν : Fin a → P.U → ℕ) (b : E[0]) (z : E[a]) :
    sw339_42_coeff P W a ν (front M P a b * z) =
      b * sw339_42_coeff P W a ν z := by
  induction a with
  | zero => rw [sw339_42_front_zero]; rfl
  | succ a ih =>
    rw [sw339_42_coeff, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      ← sw339_42_front_succ, sw339_42_last_mul, ih]

private theorem sw339_42_coeff_basis (a : ℕ) (ν μ : Fin a → P.U → ℕ) :
    sw339_42_coeff P W a ν (monomial P W a μ) = if μ = ν then 1 else 0 := by
  induction a with
  | zero =>
    rw [ite_eq_left (Subsingleton.elim μ ν), monomial, Fin.prod_univ_zero]
    rfl
  | succ a ih =>
    rw [sw339_42_coeff, AddMonoidHom.comp_apply, sw339_42_monomial_succ, sw339_42_last_eq]
    split_ifs with h k k
    · subst μ
      rw [ih, ite_eq_left rfl]
    · rw [ih, ite_eq_right]
      exact fun he ↦ k (by rw [← Fin.snoc_init_self μ, he, h, Fin.snoc_init_self])
    · exact (h (congrFun k _)).elim
    · exact map_zero _

private theorem sw339_42_coeff_order (a : ℕ) (ν : Fin a → P.U → ℕ) (r : ℕ) :
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ z ∈ I[a,s], sw339_42_coeff P W a ν z ∈ I[0,r] := by
  induction a with
  | zero =>
    refine ⟨r, fun s hs z hz ↦ ?_⟩
    let K := vertexIdeal (H := H) P.coord 0
    let q := Ideal.Quotient.factorₐ (𝓞 H) (Ideal.pow_le_pow_right (I := K) hs)
    let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
    refine sw339_42_orderIdeal_le_ker M K (vertexIdeal_mem_h P.coord 0) s
      (evalOrderMap M K (vertexIdeal_mem_h P.coord 0) r) f.toRingHom ?_ hz
    intro p
    rw [evalOrderMap_algebraMap, evalOrderMap_algebraMap]
    rfl
  | succ a ih =>
    obtain ⟨t, ht⟩ := ih (Fin.init ν)
    obtain ⟨s, hs⟩ := coefficient_extraction P.coord W (sw339_42_smooth P)
      (sw339_42_surjective P) a (ν (Fin.last a)) t
    refine ⟨s, fun n hn z hz ↦ ?_⟩
    rw [sw339_42_coeff, AddMonoidHom.comp_apply]
    refine ht t le_rfl _ (hs n hn ((sw339_42_basis P W a).symm z) ?_)
    rw [← sw339_42_basis_apply, AddEquiv.apply_symm_apply]
    exact hz

variable (M)

private theorem sw339_42_front_alg (a : ℕ) (b : S) :
    front M P a (algebraMap S E[0] b) = algebraMap S E[a] b := by
  have h (a : ℕ) : algebraMap S E[a] b =
      algebraMap P[Fin (a + 1) × P.U] E[a] (MvPolynomial.C b) := rfl
  rw [h, h, front, vertexEnvelopeMap, envelopeMap_algebraMap, MvPolynomial.rename_C]

/-- Reduction of the first vertex agrees with the vertex map. -/
theorem front_map (a : ℕ) (s : ℕ+) (b : E[0]) :
    vertexMap M (P.index s) a 0 (P.toRing M 0 s b) =
      P.toRing M a s (front M P a b) :=
  Presentation.ringMap_toRing M P.idHom (le_refl s) (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0) b

variable {M}

private theorem sw339_42_descend {A B C : Type} [CommRing A] [CommRing B] [AddCommGroup C]
    (p : A →+* B) (hp : Function.Surjective p) (f : A →+ C)
    (h : ∀ x, p x = 0 → f x = 0) : ∃ g : B →+ C, ∀ x, g (p x) = f x := by
  let u := p.toAddMonoidHom
  have hu : Function.Surjective u := hp
  let l : {g : A →+ C // u.ker ≤ g.ker} := ⟨f, fun {x} ↦ h x⟩
  exact ⟨u.liftOfSurjective hu l, AddMonoidHom.liftOfRightInverse_comp_apply u _
    (Function.rightInverse_surjInv hu) l⟩

/-- Descend coefficient extraction through the quotient and tensor with the module.
The map `q` allows both extraction into `N_r` from a higher order and extraction into
`N_r / b_r N_r` at order `r` itself. -/
private theorem sw339_42_tensor {T : Type} [AddCommGroup T] (a : ℕ) (ν : Fin a → P.U → ℕ)
    {r s : ℕ+} (h : r ≤ s) (q : Value N (P.index r) →+ T)
    (hq : ∀ z : E[a], P.toRing M a s z = 0 → ∀ y : Value N (P.index r),
      q (P.toRing M 0 r (sw339_42_coeff P W a ν z) • y) = 0) :
    ∃ g : VertexPullback N (P.index s) a 0 →+ T,
      ∀ (m : (Fin a → P.U → ℕ) → completedModule P N) μ,
        g (VertexPullback.tmul 0 (P.toRing M a s (monomial P W a μ)) ((m μ).val s)) =
          if μ = ν then q ((m μ).val r) else 0 := by
  let f := Value.change N (P.idHom.atLevel h)
  let c := (P.toRing M 0 r).toAddMonoidHom.comp (sw339_42_coeff P W a ν)
  let d : E[a] →+ Value N (P.index s) →+ T :=
    AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (fun y ↦ q (c x • f y))
      fun y z ↦ by rw [map_add, smul_add, map_add])
      fun x z ↦ AddMonoidHom.ext fun y ↦ by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_smul]
  obtain ⟨l, hl⟩ := sw339_42_descend (P.toRing M a s) (P.toRing_surjective_ker M a s).1 d
    fun x hx ↦ AddMonoidHom.ext fun y ↦ hq x hx (f y)
  have he (b : ringAt M (P.index s) 0) (x : ringAt M (P.index s) a) (y : Value N (P.index s)) :
      l ((vertexMap M (P.index s) a 0).toRingHom b • x) y = l x (b • y) := by
    obtain ⟨b, rfl⟩ := (P.toRing_surjective_ker M 0 s).1 b
    obtain ⟨x, rfl⟩ := (P.toRing_surjective_ker M a s).1 x
    rw [smul_eq_mul, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, front_map,
      ← map_mul, hl, hl]
    have hb : f (P.toRing M 0 s b • y) = P.toRing M 0 r b • f y :=
      (f.map_smulₛₗ _ _).trans (congrArg (· • f y) (P.toRing_compatible M 0 b h))
    suffices q (P.toRing M 0 r (sw339_42_coeff P W a ν (front M P a b * x)) • f y) =
        q (P.toRing M 0 r (sw339_42_coeff P W a ν x) • f (P.toRing M 0 s b • y)) from this
    rw [sw339_42_coeff_mul, map_mul, hb, mul_smul, smul_comm (P.toRing M 0 r b)]
  refine ⟨VertexTensor.lift _ l he, fun m μ ↦ ?_⟩
  refine (VertexTensor.lift_tmul _ l he _ _).trans ?_
  rw [hl]
  have hm : f ((m μ).val s) = (m μ).val r := (m μ).property h
  suffices q (P.toRing M 0 r (sw339_42_coeff P W a ν (monomial P W a μ)) •
      f ((m μ).val s)) = (if μ = ν then q ((m μ).val r) else 0) from this
  rw [hm, sw339_42_coeff_basis]
  split <;> simp only [map_one, map_zero, one_smul, zero_smul]

/-- Read a specified coefficient at order `r` from a sufficiently high order. -/
theorem read (N : VertexModules M X) (a : ℕ) (ν : Fin a → P.U → ℕ)
    (r : ℕ+) : ∃ s : ℕ+, r ≤ s ∧ ∃ g : VertexPullback N (P.index s) a 0 →+ Value N (P.index r),
      ∀ (m : (Fin a → P.U → ℕ) → completedModule P N) μ,
        g (VertexPullback.tmul 0 (P.toRing M a s (monomial P W a μ)) ((m μ).val s)) =
          if μ = ν then (m μ).val r else 0 := by
  obtain ⟨k, hk⟩ := sw339_42_coeff_order P W a ν r
  let s : ℕ+ := ⟨k + r, r.property.trans_le (Nat.le_add_left _ _)⟩
  have h : r ≤ s := Nat.le_add_left _ _
  refine ⟨s, h, sw339_42_tensor P W a ν h (AddMonoidHom.id (Value N (P.index r))) ?_⟩
  intro z hz y
  have he : P.toRing M 0 r (sw339_42_coeff P W a ν z) = 0 := by
    rw [← RingHom.mem_ker, (P.toRing_surjective_ker M 0 r).2, hFactorialFiltration]
    rw [← RingHom.mem_ker, (P.toRing_surjective_ker M a s).2, hFactorialFiltration,
      Ideal.mem_span_singleton_mul] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [← sw339_42_front_alg M P a, sw339_42_coeff_mul]
    refine Ideal.mul_mem_mul ?_ (hk s (Nat.le_add_right k r) _ hw)
    have hd := (dvd_mul_right (factorialSeries M r) (factorialSeries M k)).trans
      (sw339_42_factorial_dvd M r k)
    exact Ideal.mem_span_singleton.mpr (map_dvd _ hd)
  rw [he, zero_smul, map_zero]

/-- At order `r` itself we can extract coefficients modulo the factorial. -/
theorem residue {T : Type} [AddCommGroup T] (a : ℕ) (ν : Fin a → P.U → ℕ)
    (r : ℕ+) (q : Value N (P.index r) →+ T)
    (hq : ∀ y : Value N (P.index r), q (factorialSeries M r • y) = 0) :
    ∃ g : VertexPullback N (P.index r) a 0 →+ T,
      ∀ (m : (Fin a → P.U → ℕ) → completedModule P N) μ,
        g (VertexPullback.tmul 0 (P.toRing M a r (monomial P W a μ)) ((m μ).val r)) =
          if μ = ν then q ((m μ).val r) else 0 := by
  refine sw339_42_tensor P W a ν (le_refl r) q fun x hx y ↦ ?_
  rw [← RingHom.mem_ker, (P.toRing_surjective_ker M a r).2, hFactorialFiltration,
    Ideal.mem_span_singleton_mul] at hx
  obtain ⟨w, _, rfl⟩ := hx
  rw [← sw339_42_front_alg M P, sw339_42_coeff_mul, map_mul, toRing_alg, mul_smul]
  exact hq _

variable {P}

/-- Iterating the last-edge basis spans the envelope over the first vertex. -/
theorem span (a : ℕ) (Q : AddSubgroup E[a])
    (hb : ∀ (b : E[0]) (ν : Fin a → P.U → ℕ),
      front M P a b * monomial P W a ν ∈ Q) (z : E[a]) : z ∈ Q := by
  induction a with
  | zero =>
    have h := hb z 0
    rwa [sw339_42_front_zero, monomial, Fin.prod_univ_zero, mul_one] at h
  | succ a ih =>
    obtain ⟨f, rfl⟩ := (sw339_42_basis P W a).surjective z
    rw [sw339_42_basis_apply, Finsupp.sum]
    refine Q.sum_mem fun μ _ ↦ ?_
    let t : E[a] →+ E[a+1] := (AddMonoidHom.mulRight
      (edgeMonomial P.coord W (a + 1) (Fin.last a).castSucc (Fin.last (a + 1)) μ)).comp
      (vertexEnvelopeMap M P.coord Fin.castSucc).toAddMonoidHom
    refine ih (Q.comap t) (fun b ν ↦ ?_) (f μ)
    have h := hb b (Fin.snoc ν μ)
    rw [sw339_42_monomial_succ, Fin.init_snoc, Fin.snoc_last, lastEdgeTerm,
      ← sw339_42_front_succ, ← mul_assoc, ← map_mul] at h
    exact h

end CoefficientHelpers

end Masullo.ADIII.LTCrystals.Taylor
