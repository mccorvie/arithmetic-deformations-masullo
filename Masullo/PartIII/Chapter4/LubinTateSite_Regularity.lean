module

public import Masullo.PartIII.Chapter4.AdamsEnvelopes
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Basic
import Masullo.PartIII.Chapter4.LubinTateSite_Regularity_Imports

/-! Complete Theorem III.4.2.2.1, pp. 312–314.
Regularity of a division factor on each factorial completion, and auxiliary
filtered-colimit and finite-presentation arguments. -/

public section

noncomputable section

namespace Masullo.ADIII.LubinTateRegularity

open NumberField IsDedekindDomain CategoryTheory Limits Opposite
open scoped Classical nonZeroDivisors TensorProduct

section
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

section

private theorem factorialSeries_prod_bound {n b : ℕ} (hnb : n ≤ b) :
    factorialSeries M n =
      ∏ u ∈ (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le b).toFinset,
        ∏ k ∈ Finset.Icc 1 b, M.divisionFactor u k ^ (n / u.asIdeal.absNorm ^ k) := by
  classical
  rw [factorialSeries, finprod_eq_finsetProd_of_mulSupport_subset]
  · apply Finset.prod_congr rfl
    intro u _
    apply Finset.prod_subset (Finset.Icc_subset_Icc_right hnb)
    intro k hk hkn
    have hnk : n < k := by
      simp only [Finset.mem_Icc] at hk hkn
      omega
    rw [Nat.div_eq_of_lt (hnk.trans (Nat.lt_pow_self (HeightOneSpectrum.one_lt_absNorm u))), pow_zero]
  · intro u hu
    apply (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le b).mem_toFinset.mpr
    show u.asIdeal.absNorm ≤ b
    by_contra! hub
    apply hu
    apply Finset.prod_eq_one
    intro k hk
    rw [Nat.div_eq_of_lt, pow_zero]
    exact hnb.trans_lt (hub.trans_le
      (le_self_pow₀ (by have := HeightOneSpectrum.one_lt_absNorm u; omega)
        (by have := (Finset.mem_Icc.mp hk).1; omega)))

private theorem mul_prod_dvd_of_factor {A ι : Type*} [CommMonoid A] [DecidableEq ι]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (a : A) (f g : ι → A)
    (h : a * f i ∣ g i) (hrest : ∀ j ∈ s.erase i, f j ∣ g j) :
    a * (∏ j ∈ s, f j) ∣ ∏ j ∈ s, g j := by
  rw [← Finset.mul_prod_erase s f hi, ← Finset.mul_prod_erase s g hi, ← mul_assoc]
  exact mul_dvd_mul h (Finset.prod_dvd_prod_of_dvd _ _ hrest)

private theorem divisionFactor_mul_factorial_dvd (v : HeightOneSpectrum (𝓞 F))
    (j : ℕ+) (r : ℕ) :
    M.divisionFactor v j.val * factorialSeries M r ∣
      factorialSeries M (r + v.asIdeal.absNorm ^ j.val) := by
  classical
  let Q := v.asIdeal.absNorm
  let b := r + Q ^ j.val
  have hQ : 1 < Q := HeightOneSpectrum.one_lt_absNorm v
  have hpow : Q ≤ Q ^ j.val := le_self_pow₀ (by omega) j.ne_zero
  have hv : v ∈ (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le b).toFinset :=
      (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le b).mem_toFinset.mpr (by
        show Q ≤ b
        dsimp only [b]
        omega)
  have hj : j.val ∈ Finset.Icc 1 b := Finset.mem_Icc.mpr
    ⟨j.property, (Nat.lt_pow_self hQ).le.trans (Nat.le_add_left _ _)⟩
  have hr : r ≤ b := Nat.le_add_right _ _
  rw [factorialSeries_prod_bound M hr, factorialSeries_prod_bound M (le_refl b)]
  apply mul_prod_dvd_of_factor hv
  · apply mul_prod_dvd_of_factor hj
    · rw [← pow_succ', show b / Q ^ j.val = r / Q ^ j.val + 1 from by
        simpa only [mul_one] using Nat.add_mul_div_left r 1 (pow_pos (by omega) j.val)]
    · intro k _
      exact pow_dvd_pow _ (Nat.div_le_div_right hr)
  · intro u _
    exact Finset.prod_dvd_prod_of_dvd _ _ fun k _ ↦ pow_dvd_pow _ (Nat.div_le_div_right hr)

end

section

private theorem divisionFactor_unit_ambient (ι : Type)
    (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+) :
    IsUnit (algebraMap S (Localization (allDenoms M ι)) (M.divisionFactor v j.val)) := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero j.ne_zero
  have h : MvPolynomial.C (M.divisionFactor v j.val) ∈ allDenoms M ι :=
    (le_iSup (fun u ↦ primeDenoms M u ι) v)
      (Submonoid.subset_closure ⟨a, by rw [ha]⟩)
  rw [IsScalarTower.algebraMap_apply S P[ι] (Localization (allDenoms M ι))]
  exact IsLocalization.map_units _ ⟨_, h⟩

private theorem factorialSeries_unit_ambient (ι : Type) (r : ℕ) :
    IsUnit (algebraMap S (Localization (allDenoms M ι)) (factorialSeries M r)) := by
  rw [factorialSeries_prod_bound M (le_refl r), map_prod, IsUnit.prod_iff]
  intro v _
  rw [map_prod, IsUnit.prod_iff]
  intro j hj
  rw [map_pow]
  exact (divisionFactor_unit_ambient M ι v ⟨j, (Finset.mem_Icc.mp hj).1⟩).pow _

private theorem divisionFactor_unit_eval {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+) (r : ℕ) :
    IsUnit (evalOrderMap M K hh r (algebraMap S (adamsEnvelope M K) (M.divisionFactor v j.val))) := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero j.ne_zero
  let d := M.divisionFactor v j.val
  have hd : d.constantCoeff ≠ 0 := by
    intro h
    dsimp only [d] at h
    have hπ : c.pi v ≠ 0 := by
      intro hz
      have hs := c.generates v
      rw [hz, Ideal.span_singleton_zero] at hs
      exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hs.symm
    rw [ha, M.divisionFactor_constantCoeff] at h
    exact (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ a)).injective).mpr
      hπ h
  let l : (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] ((P[ι] ⧸ K ^ r) ⊗[𝓞 H] H) :=
    Algebra.TensorProduct.includeLeft
  let q := l.toRingHom.comp ((Ideal.Quotient.mk (K ^ r)).comp MvPolynomial.C)
  rw [IsScalarTower.algebraMap_apply S P[ι] (adamsEnvelope M K), evalOrderMap_algebraMap]
  change IsUnit (q d)
  obtain ⟨z, hz⟩ : PowerSeries.X ∣ d - PowerSeries.C d.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  rw [sub_eq_iff_eq_add, add_comm] at hz
  have hcoef : q (PowerSeries.C d.constantCoeff) =
      Algebra.TensorProduct.includeRight (algebraMap (𝓞 H) H d.constantCoeff) :=
    (l.commutes _).trans (Algebra.TensorProduct.includeRight.commutes _).symm
  have hnil : IsNilpotent (q PowerSeries.X) := ⟨r, by
    rw [← map_pow]
    change l (Ideal.Quotient.mk (K ^ r) (MvPolynomial.C (PowerSeries.X ^ r))) = 0
    rw [map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hh r), map_zero]⟩
  rw [hz, map_add, map_mul, hcoef]
  exact ((Commute.all _ _).isNilpotent_mul_right hnil).isUnit_add_left_of_commute
    ((isUnit_iff_ne_zero.mpr (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 H) H) |>.mpr hd)).map
      (Algebra.TensorProduct.includeRight : H →ₐ[𝓞 H] ((P[ι] ⧸ K ^ r) ⊗[𝓞 H] H))) (Commute.all _ _)

/-- Paper: Complete Lemma III.4.2.1.2 and Theorem III.4.2.2.1, p. 312.
Multiplication by a division factor is injective on a finite-presentation
factorial completion by cancellation after the filtration shift. -/
theorem factorialCompletion_divisionFactor_regular {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+) :
    IsSMulRegular (factorialCompletion M K hh) (M.divisionFactor v j.val) := by
  let E := adamsEnvelope M K
  let T := hFactorialSystem M K hh
  let t := M.divisionFactor v j.val
  let a := algebraMap S E t
  let b (r : ℕ) := algebraMap S E (factorialSeries M r)
  let L := Localization (allDenoms M ι)
  let f : E →ₐ[S] L := (adamsEnvelope M K).val.restrictScalars S
  have cancel (d : S) (hd : IsUnit (algebraMap S L d)) :
      Function.Injective (algebraMap S E d * ·) := by
    intro x y h
    apply (show Function.Injective f from Subtype.val_injective)
    apply hd.mul_right_injective
    simpa only [map_mul, AlgHom.commutes] using congrArg f h
  have ha := cancel t (divisionFactor_unit_ambient M ι v j)
  have hcolon : T.ColonShrinks a := by
    intro r
    let s := r + v.asIdeal.absNorm ^ j.val
    have hrs : r ≤ s := Nat.le_add_right _ _
    obtain ⟨k, hk⟩ := divisionFactor_mul_factorial_dvd M v j r
    have hb : b s = a * b r * algebraMap S E k := by
      change algebraMap S E (factorialSeries M s) = _
      rw [hk, map_mul, map_mul]
    refine ⟨s, hrs, fun x hx ↦ ?_⟩
    have hxr := T.anti hrs hx
    rw [hFactorialSystem_level, hFactorialFiltration, Ideal.mem_span_singleton_mul] at hx hxr ⊢
    obtain ⟨y, _, hy⟩ := hx
    obtain ⟨z, hz, he⟩ := hxr
    let y' := algebraMap S E k * y
    have hx' : b r * y' = x := ha (by
      change a * (b r * y') = a * x
      change b s * y = a * x at hy
      rw [← hy, hb]
      simp only [y', mul_assoc])
    have hz' : a * y' = z := (cancel _ (factorialSeries_unit_ambient M ι r))
      (by
        change b r * (a * y') = b r * z
        change b r * z = a * x at he
        rw [he, ← hx', mul_left_comm])
    refine ⟨y', ?_, hx'⟩
    change evalOrderMap M K hh r y' = 0
    have hzero : evalOrderMap M K hh r z = 0 := hz
    have hu := divisionFactor_unit_eval M K hh v j r
    rw [← hz', map_mul] at hzero
    exact hu.mul_right_eq_zero.mp hzero
  intro x y he
  simp only [Algebra.smul_def, factorialCompletion_algebraMap] at he
  exact T.regular_of_colonShrinks a hcolon he

end

section

/-- Regularity of a scalar is preserved by filtered colimits of commutative algebras. -/
theorem filteredColimit_regular {A J : Type} [CommRing A] [SmallCategory J]
    [IsFiltered J] (D : J ⥤ CommAlgCat.{0} A) (t : A)
    (h : ∀ j, IsSMulRegular (D.obj j) t) : IsSMulRegular (↑(colimit D : CommAlgCat.{0} A)) t := by
  let G := (commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat
  let T := G.mapCocone (colimit.cocone D)
  have hT : IsColimit T := isColimitOfPreserves G (colimit.isColimit D)
  intro x y he
  obtain ⟨i, x', rfl⟩ := Types.jointly_surjective_of_isColimit hT x
  obtain ⟨j, y', rfl⟩ := Types.jointly_surjective_of_isColimit hT y
  let xᵢ : D.obj i := x'
  let yⱼ : D.obj j := y'
  have hxy : T.ι.app i (t • xᵢ) = T.ι.app j (t • yⱼ) :=
    ((colimit.ι D i).hom.toLinearMap.map_smul t x').trans
      (he.trans ((colimit.ι D j).hom.toLinearMap.map_smul t y').symm)
  obtain ⟨k, f, g, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hT).mp hxy
  have hk' : t • (D.map f).hom x' = t • (D.map g).hom y' :=
    ((D.map f).hom.toLinearMap.map_smul t x').symm.trans
      (hk.trans ((D.map g).hom.toLinearMap.map_smul t y'))
  exact (Types.FilteredColimit.isColimit_eq_iff _ hT).mpr ⟨k, f, g, h k hk'⟩

end

end

section
variable {H : Type} [Field H] [NumberField H]

/-- Induction from single-generator enlargements to arbitrary finite inclusions. -/
theorem finiteSubset_inclusion_quasiIso {Λ R : Type} [CommRing Λ] [CommRing R]
    [Algebra (𝓞 H) R] (K : Finset R ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ)
    (U V : Finset R) (hU : Algebra.adjoin (𝓞 H) (U : Set R) = ⊤) (hUV : U ⊆ V)
    (hinsert : ∀ (W : Finset R) (a : R), a ∉ W →
      Algebra.adjoin (𝓞 H) (W : Set R) = ⊤ →
      QuasiIso (K.map (homOfLE (Finset.subset_insert a W)))) :
    QuasiIso (K.map (homOfLE hUV)) := by
  classical
  let P (W : Finset R) : Prop := ∀ h : U ⊆ W, QuasiIso (K.map (homOfLE h))
  have key (W : Finset R) : P (U ∪ W) := by
    induction W using Finset.induction_on with
    | empty =>
      rw [Finset.union_empty]
      intro h
      have he : homOfLE h = 𝟙 U := Subsingleton.elim _ _
      rw [he, K.map_id]
      infer_instance
    | @insert a W ha ih =>
      rw [Finset.union_insert]
      by_cases haU : a ∈ U ∪ W
      · rw [Finset.insert_eq_of_mem haU]
        exact ih
      · intro h
        let f : U ⟶ U ∪ W := homOfLE Finset.subset_union_left
        let g : U ∪ W ⟶ insert a (U ∪ W) := homOfLE (Finset.subset_insert _ _)
        have hgen : Algebra.adjoin (𝓞 H) (↑(U ∪ W) : Set R) = ⊤ := by
          apply top_unique
          rw [← hU]
          exact Algebra.adjoin_mono (show (U : Set R) ⊆ (↑(U ∪ W) : Set R)
            from Finset.subset_union_left)
        have hg : QuasiIso (K.map g) := hinsert (U ∪ W) a haU hgen
        have hf : QuasiIso (K.map f) := ih Finset.subset_union_left
        rw [Subsingleton.elim (homOfLE h) (f ≫ g), K.map_comp]
        infer_instance
  have h := key V
  rw [Finset.union_eq_right.mpr hUV] at h
  exact h hUV

end

section SmallPowers

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
local notation "B" => 𝓞 H

private theorem scalarFactorial_ne_zero_aux (n : ℕ) : scalarFactorial M n ≠ 0 := by
  obtain ⟨w, _⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists
    (RingOfIntegers.not_isField H) (⊥ : Ideal B)).mp bot_ne_top
  have hw : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have hval := (scalarFactorial_valuation M hw n).2
  intro h
  rw [h, map_zero, map_zero] at hval
  exact WithZero.exp_ne_zero hval.symm

private theorem scalarFactorial_dvd_cofinal (a : B) (ha : a ≠ 0) (r : ℕ) :
    ∃ n : ℕ, max r 1 ≤ n ∧ a ∣ scalarFactorial M n := by
  let J : Ideal B := Ideal.span {a}
  have hJ : J ≠ ⊥ := Submodule.span_singleton_eq_bot.mp.mt ha
  have hnorm : J.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors
    ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩
  let s := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le
    (S := B) J.absNorm).toFinset
  let b (w : HeightOneSpectrum B) := (w.under (𝓞 F)).asIdeal.absNorm * multiplicity w.asIdeal J
  let n := max (max r 1) (s.sup b)
  refine ⟨n, le_max_left _ _, ?_⟩
  have hinj := IsFractionRing.injective B H
  have ha' : algebraMap B H a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := B) H
    (algebraMap B H (scalarFactorial M n) / algebraMap B H a) (fun (w : HeightOneSpectrum B) ↦ by
      rw [Valuation.map_div, div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).2 ha'))]
      let v := w.under (𝓞 F)
      have hw : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
      by_cases hm : a ∈ w.asIdeal
      · have hs : w ∈ s := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le
          (S := B) J.absNorm).mem_toFinset.mpr
            (Nat.le_of_dvd (Nat.pos_of_ne_zero hnorm)
              (Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_iff_mem _ |>.mpr hm)))
        have hbn : b w ≤ n := (Finset.le_sup hs).trans (le_max_right _ _)
        have hQ : 0 < v.asIdeal.absNorm := Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)
        have hdiv : multiplicity w.asIdeal J ≤ n / v.asIdeal.absNorm :=
          (Nat.le_div_iff_mul_le hQ).mpr (by simpa only [b, v, Nat.mul_comm] using hbn)
        have hn : 1 ≤ n := (le_max_right r 1).trans (le_max_left _ _)
        have hval : n / v.asIdeal.absNorm ≤ qFactorialVal v.asIdeal.absNorm n := by
          rw [qFactorialVal]
          simpa only [pow_one] using (Finset.single_le_sum (f := fun j ↦ n / v.asIdeal.absNorm ^ j)
            (fun j _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
        rw [(scalarFactorial_valuation M hw n).2, w.valuation_of_algebraMap,
          w.intValuation_eq_exp_neg_multiplicity ha, WithZero.exp_le_exp]
        exact neg_le_neg (Int.ofNat_le.mpr (hdiv.trans hval))
      · rw [w.valuation_of_algebraMap, w.valuation_of_algebraMap, w.intValuation_eq_one_iff.mpr hm]
        exact w.intValuation_le_one _)
  exact ⟨x, hinj (by rw [map_mul, hx, mul_comm ((algebraMap B H) a), div_mul_cancel₀ _ ha'])⟩

private theorem finite_span_pow_le {A : Type} [CommRing A] (s : Finset A) (n : ℕ) :
    (Ideal.span (s : Set A)) ^ (n * s.card + 1) ≤ Ideal.span ((fun a : A ↦ a ^ n) '' (s : Set A)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.coe_insert, Ideal.span_insert,
      show n * (s.card + 1) + 1 = n + (n * s.card + 1) by rw [Nat.mul_succ]; omega,
      Set.image_insert_eq, Ideal.span_insert]
    exact (Ideal.sup_pow_add_le_pow_sup_pow).trans (sup_le_sup (by rw [Ideal.span_singleton_pow]) ih)

/-- Paper: Complete Proposition III.4.2.2.2, (III.4.2.2.4), p. 314.
The high powers of a finitely generated ideal, divided by a fixed nonzero
scalar, lie in the factorial filtration of any algebra containing its
ramified divided-power generators. -/
theorem small_pow_of_divided_generators {P : Type} [CommRing P] [Algebra B P]
    (J : Ideal P) (hJ : J.FG) (D : Subalgebra P (TensorProduct B P H))
    (hgen : ∀ f ∈ J, ∀ n : ℕ, 1 ≤ n →
      (f ^ n : P) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹ ∈ D)
    (r : ℕ) (c₀ : B) (hc₀ : c₀ ≠ 0) :
    let N : Ideal D :=
      ((J ^ r).map (Algebra.TensorProduct.includeLeft : P →ₐ[B] TensorProduct B P H).toRingHom).comap
        D.val.toRingHom
    let crNr : Submodule B (TensorProduct B P H) :=
      ((Ideal.span {algebraMap B D (scalarFactorial M r)} * N).restrictScalars B).map
        (D.val.toLinearMap.restrictScalars B)
    ∃ m : ℕ, ∀ x ∈ J ^ m, x ⊗ₜ[B] (algebraMap B H c₀)⁻¹ ∈ crNr := by
  intro N crNr
  let I : Ideal D := Ideal.span {algebraMap B D (scalarFactorial M r)} * N
  let t := (algebraMap B H c₀)⁻¹
  let L : Ideal P :=
    { carrier := {x | ∃ d : D, d ∈ I ∧ d.val = x ⊗ₜ[B] t}
      zero_mem' := ⟨0, I.zero_mem, by rw [TensorProduct.zero_tmul]; rfl⟩
      add_mem' := by
        rintro x y ⟨d, hd, hdx⟩ ⟨e, he, hey⟩
        refine ⟨d + e, I.add_mem hd he, ?_⟩
        change d.val + e.val = _
        rw [hdx, hey, TensorProduct.add_tmul]
      smul_mem' := by
        rintro x y ⟨d, hd, hdy⟩
        refine ⟨algebraMap P D x * d, I.mul_mem_left _ hd, ?_⟩
        change algebraMap P (TensorProduct B P H) x * d.val = _
        rw [hdy, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul]
        rfl }
  obtain ⟨n, hn, k, hk⟩ := scalarFactorial_dvd_cofinal M _ (mul_ne_zero hc₀ (scalarFactorial_ne_zero_aux M r)) r
  have hn₁ : 1 ≤ n := (le_max_right r 1).trans hn
  have hnr : r ≤ n := (le_max_left r 1).trans hn
  have hcn : algebraMap B H (scalarFactorial M n) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B H)).mpr (scalarFactorial_ne_zero_aux M n)
  have hc₀' : algebraMap B H c₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B H)).mpr hc₀
  have hc (a : B) : (algebraMap B D a : D).val = (1 : P) ⊗ₜ[B] algebraMap B H a := by
    exact ((D.val.restrictScalars B).commutes a).trans
      (Algebra.TensorProduct.includeRight.commutes a).symm
  have hscalar : algebraMap B H (scalarFactorial M r) *
      (algebraMap B H k * (algebraMap B H (scalarFactorial M n))⁻¹) = t := by
    apply mul_left_cancel₀ hc₀'
    calc
      _ = ((algebraMap B H c₀ * algebraMap B H (scalarFactorial M r)) * algebraMap B H k) *
          (algebraMap B H (scalarFactorial M n))⁻¹ := by simp only [mul_assoc]
      _ = algebraMap B H (scalarFactorial M n) * (algebraMap B H (scalarFactorial M n))⁻¹ := by
        rw [← map_mul, ← map_mul, ← hk]
      _ = 1 := mul_inv_cancel₀ hcn
      _ = _ := (mul_inv_cancel₀ hc₀').symm
  have hpow (f : P) (hf : f ∈ J) : f ^ n ∈ L := by
    let z : D := ⟨(f ^ n : P) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹,
      hgen f hf n hn₁⟩
    have hz : z ∈ N := by
      change z.val ∈ (J ^ r).map
        (Algebra.TensorProduct.includeLeft : P →ₐ[B] TensorProduct B P H).toRingHom
      have hfn : f ^ n ∈ J ^ r := (Ideal.pow_le_pow_right hnr) (Ideal.pow_mem_pow hf n)
      have hmem := Ideal.mem_map_of_mem
        (Algebra.TensorProduct.includeLeft : P →ₐ[B] TensorProduct B P H).toRingHom hfn
      have hmul := ((J ^ r).map (Algebra.TensorProduct.includeLeft : P →ₐ[B] TensorProduct B P H).toRingHom).mul_mem_left
        ((1 : P) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹) hmem
      simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] using hmul
    let w := algebraMap B D k * z
    have hw : w ∈ N := N.mul_mem_left _ hz
    refine ⟨algebraMap B D (scalarFactorial M r) * w,
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hw, ?_⟩
    change (algebraMap B D (scalarFactorial M r) : D).val * ((algebraMap B D k : D).val * z.val) = _
    rw [hc, hc]
    change (1 : P) ⊗ₜ[B] algebraMap B H (scalarFactorial M r) *
      ((1 : P) ⊗ₜ[B] algebraMap B H k * ((f ^ n : P) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, one_mul, hscalar]
  obtain ⟨s, hs⟩ := hJ
  have hm : J ^ (n * s.card + 1) ≤ L := by
    rw [← hs]
    refine (finite_span_pow_le s n).trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨f, hf, rfl⟩
    exact hpow f (hs ▸ Ideal.subset_span hf)
  refine ⟨n * s.card + 1, fun x hx ↦ ?_⟩
  obtain ⟨d, hd, hdx⟩ := hm hx
  exact ⟨d, hd, hdx⟩

end SmallPowers

section SpecialFibreRange

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
local notation "B" => 𝓞 H
local notation "A" => 𝓞 F

private theorem divisionFactor_const_span (u : HeightOneSpectrum A) (k : ℕ) (hk : 1 ≤ k) :
    Ideal.span {(M.divisionFactor u k).constantCoeff} = u.asIdeal.map (algebraMap A B) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [M.divisionFactor_constantCoeff]
  let f := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal u) ^ m)).toAlgHom
  have hf : f.toRingHom.comp (algebraMap A B) = algebraMap A B := RingHom.ext f.commutes
  change Ideal.span {f.toRingHom (c.pi u)} = _
  simpa only [Ideal.map_span, Set.image_singleton, Ideal.map_map, hf] using
    congrArg (Ideal.map f.toRingHom) (c.generates u)

private theorem local_factorial_span {T : Type} [CommRing T] (v : HeightOneSpectrum A)
    (ϖ : Localization.AtPrime v.asIdeal) (hϖ : Irreducible ϖ)
    (j : B →+* T) (l : Localization.AtPrime v.asIdeal →+* T)
    (h : j.comp (algebraMap A B) = l.comp (algebraMap A (Localization.AtPrime v.asIdeal))) (n : ℕ) :
    Ideal.span {j (scalarFactorial M n)} = Ideal.span {l ϖ ^ qFactorialVal v.asIdeal.absNorm n} := by
  let Q := v.asIdeal.absNorm
  let b := max n Q
  let s := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := A) b).toFinset
  have hspan (u : HeightOneSpectrum A) (k : ℕ) (hk : 1 ≤ k) :
      Ideal.span {j (M.divisionFactor u k).constantCoeff} =
        (u.asIdeal.map (algebraMap A (Localization.AtPrime v.asIdeal))).map l := by
    have h' := congrArg (Ideal.map j) (divisionFactor_const_span M u k hk)
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_map, h, ← Ideal.map_map] at h'
    exact h'
  let : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A v.ne_bot _
  have hself : (v.asIdeal.map (algebraMap A (Localization.AtPrime v.asIdeal))).map l =
      Ideal.span {l ϖ} := by
    rw [Localization.AtPrime.map_eq_maximalIdeal,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span, Set.image_singleton]
  have hother (u : HeightOneSpectrum A) (hu : u ≠ v) :
      (u.asIdeal.map (algebraMap A (Localization.AtPrime v.asIdeal))).map l = ⊤ := by
    have hne : ¬ u.asIdeal ≤ v.asIdeal :=
      fun hh ↦ hu (HeightOneSpectrum.ext (u.isMaximal.eq_of_le v.isMaximal.ne_top hh))
    obtain ⟨a, ha, hav⟩ := Set.not_subset.mp hne
    have hun := (IsLocalization.map_units (Localization.AtPrime v.asIdeal)
      (⟨a, hav⟩ : v.asIdeal.primeCompl)).map l
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem l
      (Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime v.asIdeal)) ha)) hun
  have hv : v ∈ s := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := A) b).mem_toFinset.mpr
    (le_max_right n Q)
  have hs : qFactorialVal Q n = ∑ k ∈ Finset.Icc 1 b, n / Q ^ k := by
    rw [qFactorialVal]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left n Q)) fun k hk hkn ↦ ?_
    have hnk : n < k := by simp only [Finset.mem_Icc] at hk hkn; omega
    exact Nat.div_eq_of_lt (hnk.trans (Nat.lt_pow_self (HeightOneSpectrum.one_lt_absNorm v)))
  rw [scalarFactorial, factorialSeries_prod_bound M (le_max_left n Q)]
  simp only [map_prod, map_pow]
  conv_lhs => rw [← Ideal.prod_span_singleton]
  have hprod (u : HeightOneSpectrum A) :
      Ideal.span {(∏ k ∈ Finset.Icc 1 b, j (M.divisionFactor u k).constantCoeff ^ (n / u.asIdeal.absNorm ^ k))} =
        ∏ k ∈ Finset.Icc 1 b, ((u.asIdeal.map (algebraMap A (Localization.AtPrime v.asIdeal))).map l) ^
          (n / u.asIdeal.absNorm ^ k) := by
    rw [← Ideal.prod_span_singleton]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [← Ideal.span_singleton_pow, hspan u k (Finset.mem_Icc.mp hk).1]
  change (∏ u ∈ s, Ideal.span {(∏ k ∈ Finset.Icc 1 b,
    j (M.divisionFactor u k).constantCoeff ^ (n / u.asIdeal.absNorm ^ k))}) = _
  simp only [hprod]
  rw [Finset.prod_eq_single_of_mem v hv (fun u _ hu ↦ by simp only [hother u hu, ← Ideal.one_eq_top, one_pow, Finset.prod_const_one]), hself]
  rw [Finset.prod_pow_eq_pow_sum, ← hs, Ideal.span_singleton_pow]

private theorem local_divided_mem_iff {P : Type} [CommRing P] [Algebra B P]
    (v : HeightOneSpectrum A) (ϖ : Localization.AtPrime v.asIdeal) (hϖ : Irreducible ϖ) :
    letI : Algebra (Localization.AtPrime v.asIdeal) (TensorProduct B P H) :=
      (Algebra.TensorProduct.includeRight.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
    ∀ (U : Subalgebra (Localization.AtPrime v.asIdeal) (TensorProduct B P H)),
      (∀ p : P, (Algebra.TensorProduct.includeLeft : P →ₐ[B] TensorProduct B P H) p ∈ U) →
      ∀ (f : P) (n : ℕ),
        ((f ^ n : P) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹ ∈ U) ↔
        ((f ^ n : P) ⊗ₜ[B] ((localRingToH (F := F) (H := H) v ϖ) ^ qFactorialVal v.asIdeal.absNorm n)⁻¹ ∈ U) := by
  intro U hU f n
  let T := TensorProduct B P H
  let i : P →ₐ[B] T := Algebra.TensorProduct.includeLeft
  let j : H →ₐ[B] T := Algebra.TensorProduct.includeRight
  let d := localRingToH (F := F) (H := H) v
  let L := Localization.AtPrime v.asIdeal
  let : Algebra L T := (j.toRingHom.comp d).toAlgebra
  let jU : B →+* U := (algebraMap B T).codRestrict U.toSubring (fun a ↦ i.commutes a ▸ hU (algebraMap B P a))
  let lU : L →+* U := algebraMap L U
  have hcomp : jU.comp (algebraMap A B) = lU.comp (algebraMap A L) := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    change algebraMap B T (algebraMap A B a) = j (d (algebraMap A L a))
    rw [← j.commutes, localRingToH_algebraMap, IsScalarTower.algebraMap_apply A B H]
  let q := qFactorialVal v.asIdeal.absNorm n
  have hspan := local_factorial_span M v ϖ hϖ jU lU hcomp n
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (show jU (scalarFactorial M n) ∈ Ideal.span {lU ϖ ^ q} from
    hspan ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨k', hk'⟩ := Ideal.mem_span_singleton.mp (show lU ϖ ^ q ∈ Ideal.span {jU (scalarFactorial M n)} from
    hspan.symm ▸ Ideal.mem_span_singleton_self _)
  let a := algebraMap B H (scalarFactorial M n)
  let b := d ϖ ^ q
  have ha : a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B H)).mpr
    (scalarFactorial_ne_zero_aux M n)
  have hdi : Function.Injective d := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq v.asIdeal.primeCompl d).mpr
    intro x y
    rw [localRingToH_algebraMap, localRingToH_algebraMap,
      (FaithfulSMul.algebraMap_injective A H).eq_iff,
      (IsLocalization.injective L v.asIdeal.primeCompl_le_nonZeroDivisors).eq_iff]
  have hb : b ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff d hdi).mpr hϖ.ne_zero)
  have hka : j a = j b * k.val := by
    have he := congrArg Subtype.val hk
    change algebraMap B T (scalarFactorial M n) = j (d ϖ) ^ q * k.val at he
    rw [← j.commutes, ← map_pow] at he
    exact he
  have hkb : j b = j a * k'.val := by
    have he := congrArg Subtype.val hk'
    change j (d ϖ) ^ q = algebraMap B T (scalarFactorial M n) * k'.val at he
    rw [← j.commutes, ← map_pow] at he
    exact he
  let x := (f ^ n : P) ⊗ₜ[B] a⁻¹
  let y := (f ^ n : P) ⊗ₜ[B] b⁻¹
  have hx : j a * x = i (f ^ n) := by
    change ((1 : P) ⊗ₜ[B] a) * ((f ^ n : P) ⊗ₜ[B] a⁻¹) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ ha]
    rfl
  have hy : j b * y = i (f ^ n) := by
    change ((1 : P) ⊗ₜ[B] b) * ((f ^ n : P) ⊗ₜ[B] b⁻¹) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ hb]
    rfl
  have hxy : y = k.val * x := ((isUnit_iff_ne_zero.mpr hb).map j).mul_left_cancel (by
    rw [hy, ← mul_assoc, ← hka, hx])
  have hyx : x = k'.val * y := ((isUnit_iff_ne_zero.mpr ha).map j).mul_left_cancel (by
    rw [hx, ← mul_assoc, ← hkb, hy])
  change x ∈ U ↔ y ∈ U
  exact ⟨fun hx ↦ hxy.symm ▸ U.mul_mem k.property hx, fun hy ↦ hyx.symm ▸ U.mul_mem k'.property hy⟩

private theorem subalgebra_mem_of_local {T : Type} [CommRing T] [Algebra B T]
    (D : Subalgebra B T) (i : H →ₐ[B] T) (x : T) (h : ∀ v : HeightOneSpectrum A,
      letI : Algebra (Localization.AtPrime v.asIdeal) T :=
        (i.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
      x ∈ Algebra.adjoin (Localization.AtPrime v.asIdeal) (D : Set T)) : x ∈ D := by
  let : Algebra A T := (i.toRingHom.comp (algebraMap A H)).toAlgebra
  let E : Subalgebra A T :=
    { D.toSubsemiring with
      algebraMap_mem' := fun a ↦ by
        have he : algebraMap A T a = algebraMap B T (algebraMap A B a) :=
          (congrArg i (IsScalarTower.algebraMap_apply A B H a)).trans (i.commutes _)
        rw [he]
        exact D.algebraMap_mem _ }
  have hle : Algebra.adjoin A (D : Set T) ≤ E := Algebra.adjoin_le fun _ hx ↦ hx
  suffices x ∈ E from this
  by_contra hx
  have hne : E.toSubmodule.colon {x} ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    exact hx
  obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal _ hne
  let v : HeightOneSpectrum A := ⟨m, hm.isPrime, NeZero.ne m⟩
  let L := Localization.AtPrime m
  let : Algebra L T := (i.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
  have : IsScalarTower A L T := IsScalarTower.of_algebraMap_eq fun a ↦
    congrArg i (localRingToH_algebraMap (H := H) v a).symm
  obtain ⟨s, hs⟩ := multiple_mem_adjoin_of_mem_localization_adjoin m.primeCompl L
    (D : Set T) x (h v)
  exact Ideal.mem_primeCompl_iff.mp s.property (hm' (Submodule.mem_colon_singleton.mpr (hle hs)))

/-- Paper: Complete Lemma III.4.2.1.1, p. 310, and III.4.2.2.1, p. 314.
The local uniformizer descriptions of the special-fibre envelope glue to
its global description by fractions with the scalar factorial denominator. -/
theorem specialFibreToRat_range_adjoin {R ι : Type} [CommRing R] [Algebra B R] [Finite ι]
    (hR : Algebra.Smooth B R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    let K := RingHom.ker (presentationMap H u)
    Set.range (specialFibreToRat M K) =
      (Algebra.adjoin (specialFibrePoly H ι)
        {z | ∃ f ∈ specialFibreIdeal K, ∃ n : ℕ, 1 ≤ n ∧
          z = (f ^ n : specialFibrePoly H ι) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹} : Set _) := by
  intro K
  let P := specialFibrePoly H ι
  let T := TensorProduct B P H
  let i : P →ₐ[B] T := Algebra.TensorProduct.includeLeft
  let j : H →ₐ[B] T := Algebra.TensorProduct.includeRight
  let f : specialFibreEnvelope M K →ₐ[B] T :=
    { __ := specialFibreToRat M K
      commutes' b := by
        have hp := RingHom.congr_fun (polyToSpecialFibreEnvelope_comp M K)
          (algebraMap B (MvPolynomial ι (PowerSeries B)) b)
        change polyToSpecialFibreEnvelope M K (algebraMap B P b) =
          toSpecialFibreEnvelope M K (algebraMap (MvPolynomial ι (PowerSeries B)) (adamsEnvelope M K)
            (algebraMap B (MvPolynomial ι (PowerSeries B)) b)) at hp
        rw [← IsScalarTower.algebraMap_apply B (MvPolynomial ι (PowerSeries B)) (adamsEnvelope M K)] at hp
        exact (congrArg (specialFibreToRat M K) hp.symm).trans
          ((RingHom.congr_fun (specialFibreToRat_comp M K) (algebraMap B P b)).trans (i.commutes b)) }
  let D : Subalgebra P T := Algebra.adjoin P
    {z | ∃ a ∈ specialFibreIdeal K, ∃ n : ℕ, 1 ≤ n ∧
      z = (a ^ n : P) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹}
  let D' := D.restrictScalars B
  have he (v : HeightOneSpectrum A) :
      letI : Algebra (Localization.AtPrime v.asIdeal) T :=
        (j.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
      Algebra.adjoin (Localization.AtPrime v.asIdeal) (f.range : Set T) =
        Algebra.adjoin (Localization.AtPrime v.asIdeal) (D' : Set T) := by
    have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A v.ne_bot
      (Localization.AtPrime v.asIdeal)
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime v.asIdeal)
    let L := Localization.AtPrime v.asIdeal
    let d := localRingToH (F := F) (H := H) v
    let : Algebra L T := (j.toRingHom.comp d).toAlgebra
    let U := Algebra.adjoin L (f.range : Set T)
    let V := Algebra.adjoin L (D' : Set T)
    have hpolyU (p : P) : i p ∈ U := Algebra.subset_adjoin ⟨polyToSpecialFibreEnvelope M K p,
      RingHom.congr_fun (specialFibreToRat_comp M K) p⟩
    have hpolyV (p : P) : i p ∈ V := Algebra.subset_adjoin (D.algebraMap_mem p)
    have hU : U = Algebra.adjoin L (Set.range i ∪
      {z | ∃ p ∈ specialFibreIdeal K, ∃ n : ℕ, 1 ≤ n ∧
        z = (p ^ n : P) ⊗ₜ[B] (d ϖ ^ qFactorialVal v.asIdeal.absNorm n)⁻¹}) :=
      specialFibreEnvelope_local_generators M hR u hu v ϖ hϖ
    change U = V
    apply le_antisymm
    · rw [hU]
      apply Algebra.adjoin_le
      rintro _ (⟨p, rfl⟩ | ⟨p, hp, n, hn, rfl⟩)
      · exact hpolyV p
      · apply (local_divided_mem_iff M v ϖ hϖ V hpolyV p n).mp
        exact Algebra.subset_adjoin (Algebra.subset_adjoin ⟨p, hp, n, hn, rfl⟩ :
          (p ^ n : P) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹ ∈ D)
    · apply Algebra.adjoin_le
      intro z hz
      change z ∈ D at hz
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        obtain ⟨p, hp, n, hn, rfl⟩ := hz
        apply (local_divided_mem_iff M v ϖ hϖ U hpolyU p n).mpr
        rw [hU]
        exact Algebra.subset_adjoin (Or.inr ⟨p, hp, n, hn, rfl⟩)
      | algebraMap p => exact hpolyU p
      | add x y _ _ hx hy => exact U.add_mem hx hy
      | mul x y _ _ hx hy => exact U.mul_mem hx hy
  ext x
  change x ∈ f.range ↔ x ∈ D'
  constructor
  · intro hx
    apply subalgebra_mem_of_local (F := F) (H := H) D' j x
    intro v
    let : Algebra (Localization.AtPrime v.asIdeal) T :=
      (j.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
    rw [← he v]
    exact Algebra.subset_adjoin hx
  · intro hx
    apply subalgebra_mem_of_local (F := F) (H := H) f.range j x
    intro v
    let : Algebra (Localization.AtPrime v.asIdeal) T :=
      (j.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
    rw [he v]
    exact Algebra.subset_adjoin hx

end SpecialFibreRange

end Masullo.ADIII.LubinTateRegularity
