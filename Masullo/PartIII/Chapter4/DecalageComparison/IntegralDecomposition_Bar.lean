module

public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Tower
public import Masullo.PartIII.Chapter4.DecalageComparison.SpecialFibreEpsilon
public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Algebra
import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Bar_Imports

/-! The ordinary reductions in Complete (III.4.5.2.3), p. 345.

The bar coefficients start with the factorial filtration. Truncation
modulo a global scalar and extension of scalars give density and detection
of divisibility in the restricted rows at the place. We compute both tower
limits with their projection kernels, then descend a single comparison
to the cokernels of the powers of the uniformizer. This ensures naturality
even though the Tate tower is given only by its coordinate properties.

The row and completion arguments adapt those in IntegralDecomposition_Retract
and IntegralDecomposition_Tower. -/

public section
noncomputable section
namespace Masullo.ADIII.IntegralTate

open CategoryTheory Limits Opposite NumberField IsDedekindDomain
open scoped TensorProduct

open scoped Classical

section Rows
variable {V A : Type 1} [CommRing V] [AddCommGroup A] [Module V A] {ι : Type}
local notation "Row" t:max => restrictedFamilies t (fun _ : ι => A)

private theorem row_dvd (t : V) (ht : IsSMulRegular A t) (n : ℕ) (x : Row t) :
    (∀ i, ∃ a, x.val i = t ^ n • a) ↔ ∃ z : Row t, t ^ n • z = x := by
  constructor
  · intro h
    choose y hy using h
    refine ⟨⟨y, fun r => (x.property (n+r)).subset ?_⟩, Subtype.ext (funext fun i => (hy i).symm)⟩
    intro i hi
    rintro ⟨b, hb⟩
    rw [hy, pow_add, mul_smul] at hb
    exact hi ⟨b, (ht.pow n) hb⟩
  rintro ⟨z, rfl⟩ i
  exact ⟨z.val i, rfl⟩

private theorem row_regular {t : V} (ht : IsSMulRegular A t) :
    IsSMulRegular (Row t) t :=
  fun _ _ h => Subtype.ext (funext fun i => ht (congrFun (congrArg Subtype.val h) i))

private theorem power_mem {V : Type*} [CommRing V] {E : Type*} [AddCommGroup E] [Module V E] (t : V) (r : ℕ) (x : E) :
    x ∈ (Ideal.span {t} ^ r • (⊤ : Submodule V E)) ↔ ∃ z, t ^ r • z = x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨z, _, h⟩ => ⟨z, h⟩, fun ⟨z, h⟩ => ⟨z, Submodule.mem_top, h⟩⟩

private theorem row_complete (t : V) [hc : IsAdicComplete (Ideal.span {t}) A]
    (ht : IsSMulRegular A t) : IsAdicComplete (Ideal.span {t}) (Row t) where
  haus' x hx := by
    refine Subtype.ext (funext fun i => hc.haus (x.val i) fun n => ?_)
    obtain ⟨z, hz⟩ := (power_mem _ _ _).mp (SModEq.sub_mem.mp (hx n))
    exact SModEq.sub_mem.mpr ((power_mem _ _ _).mpr ⟨z.val i,
      congrFun (congrArg Subtype.val hz) i⟩)
  prec' x hx := by
    have h (i : ι) : ∃ a : A, ∀ n, ∃ z, t ^ n • z = (x n).val i - a := by
      obtain ⟨a, ha⟩ := hc.prec (f := fun n => (x n).val i) (by
        intro m n hmn
        obtain ⟨z, hz⟩ := (power_mem _ _ _).mp (SModEq.sub_mem.mp (hx hmn))
        exact SModEq.sub_mem.mpr ((power_mem _ _ _).mpr ⟨z.val i,
          congrFun (congrArg Subtype.val hz) i⟩))
      exact ⟨a, fun n => (power_mem _ _ _).mp (SModEq.sub_mem.mp (ha n))⟩
    choose y hy using h
    have hy' : y ∈ Row t := by
      intro n
      apply ((x n).property n).subset
      intro i hi
      rintro ⟨z, hz⟩
      obtain ⟨u, hu⟩ := hy i n
      exact hi ⟨z - u, by rw [smul_sub, hu, ← hz, sub_sub_cancel]⟩
    refine ⟨⟨y, hy'⟩, fun n => SModEq.sub_mem.mpr ((power_mem _ _ _).mpr
      ((row_dvd _ ht _ _).mp fun i => ?_))⟩
    obtain ⟨z, hz⟩ := hy i n
    exact ⟨z, hz.symm⟩

variable {E : Type 1} [AddCommGroup E] [Module V E]

-- Simultaneously compute the coordinates and the kernel of each projection.
-- The representatives in E need only be dense in the restricted families.
private theorem towerRows {t : V} [IsAdicComplete (Ideal.span {t}) A] (ht : IsSMulRegular A t)
    (F : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} V) ℤ) (k : ℤ) (c : E →ₗ[V] Row t)
    (dense : ∀ r : ℕ, ∀ y : Row t, ∃ x z, t ^ r • z = c x - y)
    (q : ∀ r : ℕ, E →ₗ[V] (F.obj (op r)).X k)
    (surj : ∀ r, Function.Surjective (q r))
    (ker : ∀ r x, q r x = 0 ↔ ∃ z, t ^ (r+1) • z = c x)
    (tr : ∀ r s (h : r ≤ s) x, (F.map (homOfLE h).op).f k (q s x) = q r x) :
    ∃ e : (limit F).X k ≃ₗ[V] Row t,
      (∀ r, Function.Surjective ((limit.π F (op r)).f k)) ∧
      ∀ r a x, (limit.π F (op r)).f k a = q r x ↔ ∃ z, t ^ (r+1) • z = c x - e a := by
  let L := (limit F).X k
  let p (r : ℕ) := (limit.π F (op r)).f k
  let I := Ideal.span {t}
  let S (r : ℕ) := I ^ (r+1) • (⊤ : Submodule V (Row t))
  have eq (r x y) : q r x = q r y ↔ (S r).mkQ (c x) = (S r).mkQ (c y) := by
    rw [← sub_eq_zero, ← map_sub, ker, map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq, power_mem]
  have approx (r y) : ∃ x, (S r).mkQ (c x) = (S r).mkQ y := by
    obtain ⟨x, z, hz⟩ := dense (r+1) y
    exact ⟨x, (Submodule.Quotient.eq _).mpr ((power_mem _ _ _).mpr ⟨z, hz⟩)⟩
  choose u hu using approx
  let d (r : ℕ) : Row t →ₗ[V] (F.obj (op r)).X k := {
    toFun y := q r (u r y)
    map_add' x y := by rw [← map_add, eq, map_add, map_add, hu, hu, hu, map_add]
    map_smul' a x := by rw [RingHom.id_apply, ← map_smul, eq, map_smul, map_smul, hu, hu, map_smul] }
  have hd (r x) : d r (c x) = q r x := (eq r _ _).mpr (hu _ _)
  let G := F ⋙ HomologicalComplex.eval (ModuleCat.{1} V) (ComplexShape.up ℤ) k
  let C : Cone G := {
    pt := ModuleCat.of V (Row t)
    π := NatTrans.ofOpSequence (fun n => ModuleCat.ofHom (d n)) (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      change q n (u n y) = (F.map (homOfLE n.le_succ).op).f k (q (n+1) (u (n+1) y))
      rw [tr, eq, hu]
      have hm := (Submodule.Quotient.eq _).mp (hu (n+1) y)
      exact ((Submodule.Quotient.eq _).mpr
        ((Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (n+1)))) hm)).symm) }
  let hL := isLimitOfPreserves
    (HomologicalComplex.eval (ModuleCat.{1} V) (ComplexShape.up ℤ) k) (limit.isLimit F)
  let f : ModuleCat.of V (Row t) ⟶ L := hL.lift C
  have hp (n y) : p n (f y) = q n (u n y) := ConcreteCategory.congr_hom (hL.fac C (op n)) y
  have hf (r y x) : p r (f y) = q r x ↔ (S r).mkQ (c x) = (S r).mkQ y := by
    rw [hp, eq, hu, eq_comm]
  have hc := row_complete (ι := ι) t ht
  have hi : Function.Injective f.hom := by
    intro x y h
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    rintro (_|n)
    · rw [SModEq.sub_mem, power_mem]
      exact ⟨x-y, by rw [pow_zero, one_smul]⟩
    have e : p n (f x) = p n (f y) := congrArg (p n) h
    rw [hp, hp, eq, hu, hu] at e
    exact SModEq.sub_mem.mpr ((Submodule.Quotient.eq _).mp e)
  have hs : Function.Surjective f.hom := by
    intro a
    choose x hx using fun n => surj n (p n a)
    have hm (m n) (h : m ≤ n) : (S m).mkQ (c (x m)) = (S m).mkQ (c (x n)) := by
      rw [← eq, hx, ← tr m n h, hx]
      exact (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
        (limit.w F (homOfLE h).op) k) a).symm
    obtain ⟨y, hy⟩ := hc.prec (f := fun n => c (x (n-1))) (by
      rintro (_|m) n hmn <;> rw [SModEq.sub_mem]
      · rw [power_mem]
        exact ⟨_ - _, by rw [pow_zero, one_smul]⟩
      exact (Submodule.Quotient.eq _).mp (hm m (n-1) (by omega)))
    refine ⟨y, Concrete.isLimit_ext G hL _ _ ?_⟩
    intro j
    exact ((hf j.unop _ _).mpr ((Submodule.Quotient.eq _).mpr
      (SModEq.sub_mem.mp (hy (j.unop+1))))).trans (hx j.unop)
  let e := LinearEquiv.ofBijective f.hom ⟨hi, hs⟩
  refine ⟨e.symm, fun r y => ?_, fun r a x => ?_⟩
  · obtain ⟨x, rfl⟩ := surj r y
    exact ⟨f (c x), (hf r _ _).mpr rfl⟩
  · have h := hf r (e.symm a) x
    rw [show f (e.symm a) = a from e.apply_symm_apply a, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq, power_mem] at h
    exact h

end Rows

section Projections

variable {V A : Type 1} [CommRing V] [AddCommGroup A] [Module V A]
variable {F G : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} V) ℤ}

private def PowerProjection (t : V) (F : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} V) ℤ)
    (k : ℤ) : Prop :=
  IsSMulRegular ((limit F).X k) t ∧ ∀ r : ℕ,
    Function.Surjective ((limit.π F (op r)).f k) ∧
    Function.Exact (fun a : (limit F).X k => t ^ (r+1) • a) ((limit.π F (op r)).f k)

private theorem rowProjection {t : V} (ht : IsSMulRegular A t) {k : ℤ} {ι : Type}
    (e : (limit F).X k ≃ₗ[V] restrictedFamilies t (fun _ : ι => A))
    (hs : ∀ r, Function.Surjective ((limit.π F (op r)).f k))
    (hk : ∀ r a, (limit.π F (op r)).f k a = 0 ↔ ∃ z, t ^ (r+1) • z = 0 - e a) :
    PowerProjection t F k := by
  refine ⟨IsSMulRegular.of_injective e e.injective (row_regular ht), fun r => ⟨hs r, fun a => ?_⟩⟩
  rw [hk, zero_sub]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨e.symm (-z), e.injective (by rw [map_smul, LinearEquiv.apply_symm_apply, smul_neg, hz, neg_neg])⟩
  · rintro ⟨z, rfl⟩
    exact ⟨-e z, by rw [smul_neg, map_smul]⟩

private theorem projectionSES {t : V} (h : ∀ k, PowerProjection t F k) (r : ℕ) :
    ∃ w : ((t ^ (r+1)) • 𝟙 (limit F)) ≫ limit.π F (op r) = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  have w : ((t ^ (r+1)) • 𝟙 (limit F)) ≫ limit.π F (op r) = 0 := by
    apply HomologicalComplex.hom_ext
    intro k
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (( (h k).2 r).2 _).mpr ⟨x, rfl⟩)
  refine ⟨w, HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k => ?_⟩
  exact ModuleCat.shortComplex_shortExact _ ((h k).2 r).2 ((h k).1.pow (r+1)) ((h k).2 r).1

-- Descend by the cokernel property. Surjectivity of each projection
-- checks compatibility, and the long exact sequences give the quasi-isomorphisms.
private theorem ofLimitMap {t : V} (h : ∀ k, PowerProjection t F k)
    (h' : ∀ k, PowerProjection t G k) (f : limit F ⟶ limit G) (hf : QuasiIso f) :
    ∃ u : F ⟶ G, ∀ r : ℕ, QuasiIso (u.app (op r)) := by
  have hex (r : ℕ) : ∃ d : F.obj (op r) ⟶ G.obj (op r),
      limit.π F (op r) ≫ d = f ≫ limit.π G (op r) ∧ QuasiIso d := by
    obtain ⟨w, hs⟩ := projectionSES h r
    obtain ⟨w', hs'⟩ := projectionSES h' r
    have sq : ((t ^ (r+1)) • 𝟙 (limit F)) ≫ f = f ≫ ((t ^ (r+1)) • 𝟙 (limit G)) := by
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
    let c := CokernelCofork.ofπ (f ≫ limit.π G (op r))
      (by rw [← Category.assoc, sq, Category.assoc, w', comp_zero] :
        ((t ^ (r+1)) • 𝟙 (limit F)) ≫ _ = 0)
    let d := hs.gIsCokernel.desc c
    have hd : limit.π F (op r) ≫ d = f ≫ limit.π G (op r) :=
      hs.gIsCokernel.fac c WalkingParallelPair.one
    let u : ShortComplex.mk _ _ w ⟶ ShortComplex.mk _ _ w' := ⟨f, f, d, sq.symm, hd.symm⟩
    exact ⟨d, hd, HomologicalComplex.HomologySequence.quasiIso_τ₃ u hs hs' hf hf⟩
  choose d hd hq using hex
  refine ⟨NatTrans.ofOpSequence d ?_, hq⟩
  intro r
  obtain ⟨w, hs⟩ := projectionSES h (r+1)
  have : Epi (limit.π F (op (r+1))) := hs.epi_g
  rw [← cancel_epi (limit.π F (op (r+1))), ← Category.assoc, limit.w, hd,
    ← Category.assoc, hd, Category.assoc, limit.w]

end Projections

section Tate

variable {V A : Type 1} [CommRing V] [AddCommGroup A] [Module V A]
variable {l : ℕ} {P : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} V) ℤ}
local notation "Idx" => (Fin l × ℕ)
local notation "BasisAt" n => {b : Finset Idx × (Idx →₀ ℕ) // tateDegree b = n}

private theorem tateProjections {t : V} [IsAdicComplete (Ideal.span {t}) A]
    (ht : IsSMulRegular A t) {p : ℕ} {X : Idx → Module.End V A} {lam : ℕ → V}
    (h : TateReductions t p X lam P) :
    Nonempty (TateCoordinates t p X lam (limit P)) ∧ ∀ n, PowerProjection t P n := by
  have ex (n : ℤ) := towerRows ht P n
    (LinearMap.id (M := restrictedFamilies t (fun _ : BasisAt n => A)))
    (fun _ y => ⟨y, 0, by rw [smul_zero, LinearMap.id_apply, sub_self]⟩)
    (fun r => h.q r n) (fun r => h.surj r n) (by
      intro r x
      rw [← map_zero (h.q r n), h.congr, LinearMap.id_apply, ← row_dvd _ ht]
      simp only [Submodule.coe_zero, Pi.zero_apply, sub_zero])
    (fun r s hrs => h.transition r s hrs n)
  choose e hs he using ex
  refine ⟨⟨e, ?_⟩, fun n => rowProjection ht (e n) (hs n) fun r a => ?_⟩
  · have eq (r n a) : (limit.π P (op r)).f n a = h.q r n (e n a) :=
      (he n r a _).mpr ⟨0, by rw [smul_zero, LinearMap.id_apply, sub_self]⟩
    intro n a b
    apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {t})).mpr
    rintro (_|r) <;> rw [SModEq.sub_mem, power_mem]
    · exact ⟨_ - _, by rw [pow_zero, one_smul]⟩
    obtain ⟨z, hz⟩ := h.diff r n (e n a) (e (n+1) ((limit P).d n (n+1) a)) (by
      rw [← eq, ← eq]
      exact ConcreteCategory.congr_hom ((limit.π P (op r)).comm n (n+1)) a) b
    exact ⟨z, hz.symm⟩
  · simpa only [map_zero] using he n r a 0

end Tate

section Factorials
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
local notation "B" => 𝓞 H

-- Adapted from the valuation argument in LubinTateSite_Regularity.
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

variable {R E : Type} [AddCommGroup R] [Module (𝓞 H) R] [Module.IsTorsionFree (𝓞 H) R]
  [AddCommGroup E] [Module (𝓞 H) E] {l k : ℕ}
local notation "I" => (Fin k → NonzeroMultiIndex l)

-- Use cofinality first for N, then for N times each scalar factorial.
-- After dividing the tail by N the second application gives restriction
-- for the quotient, by cancellation in the torsion-free module.
private theorem factorialTruncate
    (e : E ≃ₗ[B] dividedDiffSubmodule M R l k)
    (N : B) (hN : N ≠ 0) :
    ∃ s : I → R →ₗ[B] E,
      (∀ i j a, (e (s i a)).val j = if j = i then a else 0) ∧
      ∀ x, ∃ S : Finset I, ∀ S' : Finset I, S ⊆ S' →
        ∃ z, N • z = x - ∑ i ∈ S', s i ((e x).val i) := by
  let s (i : I) : R →ₗ[B] E := e.symm.toLinearMap.comp
    ((LinearMap.single (R := B) (φ := fun _ : I => R) i).codRestrict _ fun a => by
      rw [mem_dividedDiffSubmodule_iff]
      intro r
      refine (Set.finite_singleton i).subset fun j hj => ?_
      by_contra h
      exact hj ⟨0, by rw [LinearMap.single_apply, Pi.single_eq_of_ne h, smul_zero]⟩)
  have hs (i j a) : (e (s i a)).val j = if j = i then a else 0 := by
    simp only [s, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.codRestrict_apply, LinearMap.single_apply, Pi.single_apply]
  refine ⟨s, hs, fun x => ?_⟩
  have fin (a : B) (ha : a ≠ 0) (x : E) :
      {i | ¬ ∃ z, (e x).val i = a • z}.Finite := by
    obtain ⟨r, _, d, hd⟩ := scalarFactorial_dvd_cofinal M a ha 0
    apply ((mem_dividedDiffSubmodule_iff M _).mp (e x).property r).subset
    rintro i hi ⟨z, hz⟩
    exact hi ⟨d • z, by rw [hz, hd, mul_smul]⟩
  refine ⟨(fin N hN x).toFinset, fun S hS => ?_⟩
  let y := x - ∑ i ∈ S, s i ((e x).val i)
  have he (j) : (e y).val j = if j ∈ S then 0 else (e x).val j := by
    dsimp only [y]
    rw [map_sub, map_sum]
    simp only [Submodule.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply, hs,
      Finset.sum_ite_eq]
    split <;> simp only [sub_self, sub_zero]
  have div (i) : ∃ z, (e y).val i = N • z := by
    rw [he]
    split
    · exact ⟨0, (smul_zero _).symm⟩
    rename_i h
    by_contra hn
    exact h (hS ((fin N hN x).mem_toFinset.mpr hn))
  choose z hz using div
  have hm : z ∈ dividedDiffSubmodule M R l k := by
    rw [mem_dividedDiffSubmodule_iff]
    intro r
    apply (fin _ (mul_ne_zero hN (scalarFactorial_ne_zero M r)) y).subset
    rintro i hi ⟨a, ha⟩
    rw [hz, mul_smul] at ha
    exact hi ⟨a, smul_right_injective R hN ha⟩
  refine ⟨e.symm ⟨z, hm⟩, e.injective ?_⟩
  rw [map_smul, LinearEquiv.apply_symm_apply]
  exact Subtype.ext (funext fun i => (hz i).symm)

end Factorials

section Tensors
variable {B V E R : Type} [CommRing B] [CommRing V] [Algebra B V]
  [AddCommGroup E] [Module B E] [AddCommGroup R] [Module B R] {ι : Type}
local notation "LV" => (ULift V : Type 1)
local notation "Ext" => ModuleCat.extendScalars (uliftRingHom (algebraMap B V))

private def unliftTensor (B V : Type) [CommRing B] [CommRing V] [Algebra B V]
    (E : ModuleCat.{0} B) :
    ((ModuleCat.extendScalars (uliftRingHom (algebraMap B V))).obj ((moduleCatLift B).obj E)) ≃ₗ[ULift.{1} V] ULift.{1} (V ⊗[B] E) := by
  let U := (ModuleCat.restrictScalars (uliftRingHom (algebraMap B V))).obj
    (ModuleCat.of (ULift.{1} V) (ULift.{1} V))
  let a : ULift.{1} V ≃ₗ[ULift.{1} B] U :=
    { toEquiv := Equiv.refl _
      map_add' := fun _ _ => rfl
      map_smul' := fun b v => congrArg ULift.up (Algebra.smul_def b.down v.down) }
  let e := TensorProduct.AlgebraTensorModule.uliftEquiv.{0, 0, 0, 0, 1, 1, 1, 1} B V V E
  let h := TensorProduct.congr a (LinearEquiv.refl (ULift.{1} B) (ULift.{1} E))
  apply LinearEquiv.symm
  refine { toEquiv := e.toEquiv.trans h.toEquiv
           map_add' := fun x y => (congrArg h (map_add e x y)).trans (map_add h _ _)
           map_smul' := ?_ }
  rintro b ⟨x⟩
  induction x using TensorProduct.inductionOn with
  | tmul r m => rfl
  | add x y hx hy =>
    let v : ULift.{1} (V ⊗[B] E) →
        (ModuleCat.extendScalars (uliftRingHom (algebraMap B V))).obj ((moduleCatLift B).obj E) :=
      fun z => h (e z)
    have add (x y) : v (x+y) = v x + v y :=
      (congrArg h (map_add e x y)).trans (map_add h _ _)
    change v (b • (ULift.up x + ULift.up y)) = b • v (ULift.up x + ULift.up y)
    rw [smul_add, add, add, smul_add]
    exact congrArg₂ (· + ·) hx hy

private theorem unlift_map {E D : ModuleCat.{0} B} (f : E ⟶ D)
    (x : ((Ext).obj ((moduleCatLift B).obj E))) :
    (unliftTensor B V D (((Ext).map ((moduleCatLift B).map f)) x)).down =
      f.hom.baseChange V (unliftTensor B V E x).down := by
  obtain ⟨x, rfl⟩ := (unliftTensor B V E).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  rcases x with ⟨x⟩
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy =>
    rw [show ULift.up (x + y) = (ULift.up x : ULift.{1} (V ⊗[B] E)) + ULift.up y from rfl,
      map_add, map_add, map_add, ULift.add_down, hx, hy]
    exact (map_add _ _ _).symm

private theorem tensor_truncate (t : V) (N : B) (hd : t ∣ algebraMap B V N)
    (p : ι → E →ₗ[B] R) (s : ι → R →ₗ[B] E)
    (h : ∀ x, ∃ S : Finset ι, ∀ S' : Finset ι, S ⊆ S' →
      ∃ z, N • z = x - ∑ i ∈ S', s i (p i x))
    (x : V ⊗[B] E) :
    ∃ S : Finset ι, ∀ S' : Finset ι, S ⊆ S' →
      ∃ z, t • z = x - ∑ i ∈ S', (s i).baseChange V ((p i).baseChange V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨S, hS⟩ := h x
    refine ⟨S, fun T hT => ?_⟩
    obtain ⟨z, hz⟩ := hS T hT
    obtain ⟨b, hb⟩ := hd
    refine ⟨b • (a ⊗ₜ[B] z), ?_⟩
    simp only [LinearMap.baseChange_tmul, ← TensorProduct.tmul_sum, ← TensorProduct.tmul_sub,
      ← hz, ← mul_smul, ← hb, IsScalarTower.algebraMap_smul, TensorProduct.tmul_smul]
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨T, hT⟩ := hy
    refine ⟨S ∪ T, fun U hU => ?_⟩
    obtain ⟨a, ha⟩ := hS U (Finset.subset_union_left.trans hU)
    obtain ⟨b, hb⟩ := hT U (Finset.subset_union_right.trans hU)
    refine ⟨a+b, ?_⟩
    simp only [map_add, Finset.sum_add_distrib, smul_add, ha, hb, add_sub_add_comm]

end Tensors

section RowAlgebra
variable {V D Y A : Type} [CommRing V] [AddCommGroup D] [AddCommGroup Y] [AddCommGroup A]
  [Module V D] [Module V Y] [Module V A] {ι : Type}

-- A truncation valid modulo t^n suffices for both finite support and reflection of
-- divisibility. This works for a tensor product even when its image in the full
-- product of the completed coefficient modules has a kernel.
private theorem rowEstimates (t : V) (p : ι → D →ₗ[V] Y)
    (inc : Y →ₗ[V] A)
    (reflects : ∀ n y, (∃ a, t ^ n • a = inc y) → ∃ b, t ^ n • b = y)
    (approx : ∀ n a, ∃ y b, t ^ n • b = inc y - a)
    (n : ℕ) (s : ι → Y →ₗ[V] D)
    (hs : ∀ i j y, p j (s i y) = if j = i then y else 0)
    (trunc : ∀ x, ∃ S : Finset ι, ∃ z, t ^ n • z = x - ∑ i ∈ S, s i (p i x)) :
    (∀ x, {i | ¬ ∃ a, inc (p i x) = t ^ n • a}.Finite) ∧
    (∀ x, (∀ i, ∃ a, t ^ n • a = inc (p i x)) → ∃ z, t ^ n • z = x) ∧
    ∀ f : ι → A, {i | ¬ ∃ a, f i = t ^ n • a}.Finite →
      ∃ x, ∀ i, ∃ a, t ^ n • a = inc (p i x) - f i := by
  refine ⟨fun x => ?_, fun x hx => ?_, fun f hf => ?_⟩
  · obtain ⟨S, z, hz⟩ := trunc x
    apply S.finite_toSet.subset
    intro j hj
    by_contra h
    have e := congrArg (p j) hz
    simp only [map_smul, map_sub, map_sum, hs, Finset.sum_ite_eq, ite_eq_right (show j ∉ S from h),
      sub_zero] at e
    exact hj ⟨inc (p j z), by rw [← map_smul, e]⟩
  · obtain ⟨S, z, hz⟩ := trunc x
    choose y hy using fun i => reflects n _ (hx i)
    exact ⟨z + ∑ i ∈ S, s i (y i), by
      simp only [smul_add, hz, Finset.smul_sum, ← map_smul, hy, sub_add_cancel]⟩
  · choose y b hb using fun i => approx n (f i)
    refine ⟨∑ i ∈ hf.toFinset, s i (y i), fun i => ?_⟩
    simp only [map_sum (p i), hs, Finset.sum_ite_eq]
    split
    · exact ⟨b i, hb i⟩
    rename_i hi
    obtain ⟨a, ha⟩ : ∃ a, f i = t ^ n • a :=
      by_contra fun h => hi (hf.mem_toFinset.mpr h)
    exact ⟨-a, by rw [map_zero, zero_sub, ha, smul_neg]⟩

end RowAlgebra

section Completion
variable {V Y : Type} [CommRing V] [AddCommGroup Y] [Module V Y]

private theorem completedCoeffs (t : V) (ht : IsSMulRegular Y t)
    {A : Type} [AddCommGroup A] [Module V A]
    (e : AdicCompletion (Ideal.span {t}) Y ≃ₗ[V] A) :
    IsSMulRegular A t ∧ ∃ inc : Y →ₗ[V] A,
      (∀ y, inc y = e (AdicCompletion.of _ _ y)) ∧
      (∀ n y, (∃ a, t ^ n • a = inc y) → ∃ b, t ^ n • b = y) ∧
      (∀ n a, ∃ y b, t ^ n • b = inc y - a) := by
  let I := Ideal.span {t}
  refine ⟨IsSMulRegular.of_injective e.symm e.symm.injective ht.adicCompletion,
    e.toLinearMap.comp (AdicCompletion.of I Y), fun _ => rfl, ?_, ?_⟩
  · rintro n y ⟨a, ha⟩
    have h : t ^ n • e.symm a = AdicCompletion.of I Y y :=
      e.injective (by rw [map_smul, LinearEquiv.apply_symm_apply]; exact ha)
    have hmem := (power_mem t n _).mpr ⟨e.symm a, h⟩
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
      LinearMap.mem_ker, AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      power_mem] at hmem
    exact hmem
  · intro n a
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I Y n (e.symm a))
    have hmem : AdicCompletion.of I Y y - e.symm a ∈
        I ^ n • (⊤ : Submodule V (AdicCompletion I Y)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
        LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, sub_eq_zero]
      exact hy
    obtain ⟨b, hb⟩ := (power_mem t n _).mp hmem
    exact ⟨y, e b, by rw [← map_smul, hb, map_sub, LinearEquiv.apply_symm_apply]; rfl⟩

end Completion

section Ordinary
variable {V : Type 1} [CommRing V] (t : V) (K : CochainComplex (ModuleCat.{1} V) ℤ)

private def classAt (r : ℕ) : K ⟶ (quotientTower t K).obj (op r) :=
  cokernel.π ((t ^ (r+1)) • 𝟙 K)

private theorem classAt_step (m n : ℕ) (h : m ≤ n) :
    classAt t K n ≫ (quotientTower t K).map (homOfLE h).op = classAt t K m := by
  induction h with
  | refl =>
    rw [show (homOfLE (show m ≤ m from le_rfl)).op = 𝟙 (op m) from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id, Category.comp_id]
  | @step n h ih =>
    rw [show (homOfLE (show m ≤ n+1 from Nat.le_succ_of_le h)).op =
      (homOfLE n.le_succ).op ≫ (homOfLE h).op from Subsingleton.elim _ _, Functor.map_comp,
      ← Category.assoc]
    have e : classAt t K (n+1) ≫ (quotientTower t K).map (homOfLE n.le_succ).op =
        classAt t K n := by
      unfold quotientTower
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      exact quotientStep_π t K n
    rw [e, ih]

private theorem classAt_exact (hK : ∀ k, IsSMulRegular (K.X k) t) (k : ℤ) (r : ℕ) :
    Function.Surjective ((classAt t K r).f k) ∧
    Function.Exact (fun x : K.X k => t^(r+1) • x) ((classAt t K r).f k) := by
  have h : (ShortComplex.cokernelSequence ((t ^ (r+1)) • 𝟙 K)).ShortExact := by
    refine ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
      (HomologicalComplex.mono_of_mono_f _ fun i =>
        (ModuleCat.mono_iff_injective _).mpr ((hK i).pow (r+1))) ?_
    exact inferInstanceAs (Epi (cokernel.π ((t ^ (r+1)) • 𝟙 K)))
  have hs := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp h k
  exact ⟨(ModuleCat.epi_iff_surjective _).mp hs.epi_g,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hs.exact⟩

end Ordinary

section LiftedRows
variable {V E D A : Type} [CommRing V]
  [AddCommGroup D] [Module V D] [AddCommGroup A] [Module V A] {ι : Type}

private theorem liftedEstimates (t : V) (ht : IsSMulRegular A t) (p : ι → D →ₗ[V] A)
    (fin : ∀ n x, {i | ¬ ∃ a, p i x = t ^ (n : ℕ) • a}.Finite)
    (ref : ∀ n x, (∀ i, ∃ a, t ^ (n : ℕ) • a = p i x) → ∃ z, t ^ n • z = x)
    (den : ∀ n (f : ι → A), {i | ¬ ∃ a, f i = t ^ (n : ℕ) • a}.Finite →
      ∃ x, ∀ i, ∃ a, t ^ n • a = p i x - f i) :
    ∃ c : ULift.{1} D →ₗ[ULift.{1} V]
        restrictedFamilies (ULift.up t) (fun _ : ι => ULift.{1} A),
      (∀ x i, (c x).val i = ULift.up (p i x.down)) ∧
      (∀ n : ℕ, ∀ x, (∃ z, (ULift.up t : ULift.{1} V) ^ n • z = c x) →
        ∃ z, (ULift.up t : ULift.{1} V) ^ n • z = x) ∧
      ∀ n : ℕ, ∀ y, ∃ x z, (ULift.up t : ULift.{1} V) ^ n • z = c x - y := by
  have ht' : IsSMulRegular (ULift.{1} A) (ULift.up t : ULift.{1} V) :=
    fun _ _ h => ULift.ext (ht (congrArg ULift.down h))
  let c : ULift.{1} D →ₗ[ULift.{1} V]
      restrictedFamilies (ULift.up t) (fun _ : ι => ULift.{1} A) := {
    toFun x := ⟨fun i => ULift.up (p i x.down), fun n => (fin n x.down).subset fun i hi => by
      rintro ⟨a, ha⟩
      exact hi ⟨ULift.up a, congrArg ULift.up ha⟩⟩
    map_add' x y := Subtype.ext (funext fun i => congrArg ULift.up (map_add (p i) x.down y.down))
    map_smul' a x := Subtype.ext (funext fun i => congrArg ULift.up (map_smul (p i) a.down x.down)) }
  refine ⟨c, fun _ _ => rfl, fun n x hx => ?_, fun n y => ?_⟩
  · have he (i) : ∃ a, t ^ n • a = p i x.down := by
      obtain ⟨a, ha⟩ := (row_dvd _ ht' _ _).mpr hx i
      exact ⟨a.down, congrArg ULift.down ha.symm⟩
    obtain ⟨z, hz⟩ := ref n x.down he
    exact ⟨ULift.up z, congrArg ULift.up hz⟩
  · obtain ⟨x, hx⟩ := den n (fun i => (y.val i).down)
      ((y.property n).subset (by
        rintro i hi ⟨a, ha⟩
        exact hi ⟨a.down, congrArg ULift.down ha⟩))
    refine ⟨ULift.up x, (row_dvd _ ht' _ _).mp fun i => ?_⟩
    obtain ⟨a, ha⟩ := hx i
    exact ⟨ULift.up a, congrArg ULift.up ha.symm⟩

end LiftedRows

section ChartRows
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {V : Type} [CommRing V] [Algebra (𝓞 H) V]
variable {R A : Type} [AddCommGroup R] [Module (𝓞 H) R] [Module.IsTorsionFree (𝓞 H) R]
  [AddCommGroup A] [Module V A] {l k : ℕ}
local notation "B" => 𝓞 H
local notation "I" => (Fin k → NonzeroMultiIndex l)
local notation "LV" => (ULift V : Type 1)
local notation "Ext" => ModuleCat.extendScalars (uliftRingHom (algebraMap B V))

private theorem chartRows (t : V) (ht : IsSMulRegular A t)
    (hN : ∀ r : ℕ, ∃ N : B, N ≠ 0 ∧ t ^ r ∣ algebraMap B V N)
    (inc : V ⊗[B] R →ₗ[V] A)
    (reflects : ∀ n y, (∃ a, t ^ n • a = inc y) → ∃ b, t ^ n • b = y)
    (approx : ∀ n a, ∃ y b, t ^ n • b = inc y - a)
    {E : ModuleCat.{0} B} (e : E ≃ₗ[B] dividedDiffSubmodule M R l k)
    (p : I → E →ₗ[B] R) (hp : ∀ i x, p i x = (e x).val i) :
    ∃ c : ((Ext).obj ((moduleCatLift B).obj E)) →ₗ[LV]
        restrictedFamilies (ULift.up t) (fun _ : I => ULift.{1} A),
      (∀ x i, (c x).val i =
        ULift.up (inc ((p i).baseChange V (unliftTensor B V E x).down))) ∧
      (∀ n : ℕ, ∀ x, (∃ z, (ULift.up t : LV) ^ n • z = c x) →
        ∃ z, (ULift.up t : LV) ^ n • z = x) ∧
      ∀ n : ℕ, ∀ y, ∃ x z, (ULift.up t : LV) ^ n • z = c x - y := by
  let f (i : I) := inc.comp ((p i).baseChange V)
  have est (n : ℕ) :
      (∀ x, {i | ¬ ∃ a, f i x = t ^ n • a}.Finite) ∧
      (∀ x, (∀ i, ∃ a, t ^ n • a = f i x) → ∃ z, t ^ n • z = x) ∧
      ∀ a : I → A, {i | ¬ ∃ b, a i = t ^ n • b}.Finite →
        ∃ x, ∀ i, ∃ b, t ^ n • b = f i x - a i := by
    obtain ⟨N, hN, hd⟩ := hN n
    obtain ⟨s, hs, h⟩ := factorialTruncate M e N hN
    refine rowEstimates t (fun i => (p i).baseChange V) inc reflects approx n
      (fun i => (s i).baseChange V) ?_ (fun x => ?_)
    · intro i j y
      induction y using TensorProduct.inductionOn with
      | tmul a y =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hp, hs]
        split <;> simp only [TensorProduct.tmul_zero]
      | add a b ha hb => rw [map_add, map_add, ha, hb]; split <;> simp only [add_zero]
    · have h' : ∀ x, ∃ S : Finset I, ∀ S' : Finset I, S ⊆ S' →
          ∃ z, N • z = x - ∑ i ∈ S', s i (p i x) := by
        simp only [hp]
        exact h
      obtain ⟨S, hS⟩ := tensor_truncate _ N hd p s h' x
      exact ⟨S, hS S le_rfl⟩
  obtain ⟨u, hu, hr, hd⟩ := liftedEstimates t ht f (fun n => (est n).1)
    (fun n => (est n).2.1) (fun n => (est n).2.2)
  let a := unliftTensor B V E
  refine ⟨u.comp a.toLinearMap, fun x i => hu (a x) i, fun n x hx => ?_, fun n y => ?_⟩
  · obtain ⟨z, hz⟩ := hr n (a x) hx
    exact ⟨a.symm z, a.injective (by rw [map_smul, LinearEquiv.apply_symm_apply, hz])⟩
  · obtain ⟨x, z, hz⟩ := hd n y
    exact ⟨a.symm x, z, by rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, hz]⟩

end ChartRows

section BarLimit

variable {V A : Type 1} [CommRing V] [AddCommGroup A] [Module V A] {l k : ℕ}
local notation "Bar" l:max k:max => (Fin k → NonzeroMultiIndex l)

/-- Merge the two consecutive increments in an interior face. -/
@[expose] def barMerge (j : Fin k) (xs : Bar l (k+1)) : Bar l k :=
  fun i => if _ : i.val < j.val then xs i.castSucc
    else if _ : i.val = j.val then
      ⟨(xs j.castSucc).1 + (xs j.succ).1, fun h =>
        (xs j.castSucc).2 (funext fun i => (Nat.add_eq_zero_iff.mp (congrFun h i)).1)⟩
    else xs i.succ

/-- Paper: Complete (III.4.2.3.6), p. 317. A coefficient of the normalized
bar differential, with the distribution action Y and multiplication constants m. -/
@[expose] def barFace (Y : (Fin l → ℕ) → Module.End V A)
    (m : (Fin l → ℕ) → (Fin l → ℕ) → V) (xs : Bar l (k+1)) :
    (Bar l k → A) →ₗ[V] A :=
  (Y (xs 0).1).comp (LinearMap.proj (fun i => xs i.succ)) +
    ∑ j : Fin k, ((-1 : ℤ) ^ (j.val + 1)) •
      (m (xs j.castSucc).1 (xs j.succ).1 • (LinearMap.proj (barMerge j xs) :
        (Bar l k → A) →ₗ[V] A))

/-- Paper: Complete (III.4.2.3.5)–(III.4.2.3.6), p. 317, and (III.4.5.2.3), p. 345.
The restricted bar rows over the complete coefficient module, extended by zero. -/
structure BarCoordinates (t : V) (Y : (Fin l → ℕ) → Module.End V A)
    (m : (Fin l → ℕ) → (Fin l → ℕ) → V)
    (C : CochainComplex (ModuleCat.{1} V) ℤ) where
  negative : ∀ n, n < 0 → IsZero (C.X n)
  equiv : ∀ k : ℕ, C.X k ≃ₗ[V] restrictedFamilies t (fun _ : Bar l k => A)
  differential : ∀ (k : ℕ) (x : C.X k) (xs : Bar l (k+1)),
    (equiv (k+1) (C.d k (k+1 : ℕ) x)).val xs = barFace Y m xs (equiv k x).val

variable {K : CochainComplex (ModuleCat.{1} V) ℤ}
local notation "L" t:max => limit (quotientTower t K)
local notation "RF" t:max k:max => restrictedFamilies t (fun _ : Bar l k => A)

private theorem ordinaryRow {t : V} [IsAdicComplete (Ideal.span {t}) A] (ht : IsSMulRegular A t)
    (hK : ∀ k, IsSMulRegular (K.X k) t) (c : K.X k →ₗ[V] RF t k)
    (ref : ∀ n : ℕ, ∀ x, (∃ z, t ^ n • z = c x) → ∃ z, t ^ n • z = x)
    (den : ∀ n : ℕ, ∀ y, ∃ x z, t ^ n • z = c x - y) :
    PowerProjection t (quotientTower t K) k ∧
    ∃ e : (L t).X k ≃ₗ[V] RF t k, ∀ r a x,
      (limit.π (quotientTower t K) (op r)).f k a = (classAt t K r).f k x ↔
      ∃ z, t ^ (r+1) • z = c x - e a := by
  obtain ⟨e, hs, he⟩ := towerRows ht (quotientTower t K) k c den
    (fun r => ((classAt t K r).f k).hom)
    (fun r => (classAt_exact t K hK k r).1) (by
      intro r x
      refine ((classAt_exact t K hK k r).2 x).trans ⟨?_, ref _ _⟩
      rintro ⟨z, rfl⟩
      exact ⟨c z, (map_smul _ _ _).symm⟩)
    (fun r s h x => ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (classAt_step t K r s h) k) x)
  refine ⟨rowProjection ht e hs ?_, e, he⟩
  intro r a
  simpa only [map_zero] using he r a 0

private theorem ordinaryNegative {t : V} (hK : ∀ k, IsSMulRegular (K.X k) t)
    (n : ℤ) (hn : IsZero (K.X n)) :
    PowerProjection t (quotientTower t K) n ∧ IsZero ((L t).X n) := by
  have hz (r : ℕ) : Subsingleton (((quotientTower t K).obj (op r)).X n) :=
    by
      have := ModuleCat.subsingleton_of_isZero hn
      exact (classAt_exact t K hK n r).1.subsingleton
  have h : Subsingleton ((L t).X n) := by
    let E := HomologicalComplex.eval (ModuleCat.{1} V) (ComplexShape.up ℤ) n
    refine ⟨fun x y => Concrete.isLimit_ext _ (isLimitOfPreserves E (limit.isLimit
      (quotientTower t K))) x y (fun j => (hz j.unop).elim _ _)⟩
  refine ⟨⟨fun _ _ _ => h.elim _ _, fun r => ⟨fun y => ⟨0, (hz r).elim _ _⟩, fun x => ?_⟩⟩,
    ModuleCat.isZero_of_subsingleton _⟩
  exact iff_of_true ((hz r).elim _ _) ⟨0, h.elim _ _⟩

private theorem ordinaryBar {t : V} [IsAdicComplete (Ideal.span {t}) A] (ht : IsSMulRegular A t)
    (hK : ∀ k, IsSMulRegular (K.X k) t) (hn : ∀ n, n < 0 → IsZero (K.X n))
    (Y : (Fin l → ℕ) → Module.End V A) (m : (Fin l → ℕ) → (Fin l → ℕ) → V)
    (c : ∀ k : ℕ, K.X k →ₗ[V] RF t k)
    (ref : ∀ k (n : ℕ) x, (∃ z, t ^ n • z = c k x) → ∃ z, t ^ n • z = x)
    (den : ∀ k (n : ℕ) y, ∃ x z, t ^ n • z = c k x - y)
    (diff : ∀ k x (xs : Bar l (k+1)), (c (k+1) (K.d k (k+1 : ℕ) x)).val xs =
      barFace Y m xs (c k x).val) :
    Nonempty (BarCoordinates t Y m (L t)) ∧ ∀ k, PowerProjection t (quotientTower t K) k := by
  have pos (k) := ordinaryRow ht hK (c k) (ref k) (den k)
  have neg (n) (h : n < 0) := ordinaryNegative hK n (hn n h)
  choose e he using fun k => (pos k).2
  refine ⟨⟨fun n h => (neg n h).2, e, ?_⟩, fun n => ?_⟩
  · intro k a xs
    apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {t})).mpr
    rintro (_|r) <;> rw [SModEq.sub_mem, power_mem]
    · exact ⟨_ - _, by rw [pow_zero, one_smul]⟩
    let p := limit.π (quotientTower t K) (op r)
    obtain ⟨x, hx⟩ := (classAt_exact t K hK k r).1 (p.f k a)
    obtain ⟨u, hu⟩ := (he k r _ _).mp hx.symm
    obtain ⟨v, hv⟩ := (he (k+1) r _ (K.d k (k+1 : ℕ) x)).mp (show
        p.f (k+1 : ℕ) ((L t).d k (k+1 : ℕ) a) = _ by
      rw [← ModuleCat.comp_apply, ← p.comm, ModuleCat.comp_apply, ← hx, ← ModuleCat.comp_apply,
        (classAt t K r).comm, ModuleCat.comp_apply])
    let g := (barFace Y m xs).comp (RF t k).subtype
    have hgu : t ^ (r+1) • g u = (c (k+1) (K.d k (k+1 : ℕ) x)).val xs - g (e k a) := by
      rw [← map_smul, hu, map_sub, diff]
      rfl
    have hv' : t ^ (r+1) • v.val xs =
        (c (k+1) (K.d k (k+1 : ℕ) x)).val xs -
        (e (k+1) ((L t).d k (k+1 : ℕ) a)).val xs :=
      congrFun (congrArg Subtype.val hv) xs
    refine ⟨g u - v.val xs, ?_⟩
    rw [smul_sub, hgu, hv', sub_sub_sub_cancel_left]
    rfl
  · cases n with
    | ofNat n => exact (pos n).1
    | negSucc n => exact (neg _ (Int.negSucc_lt_zero n)).1

end BarLimit

section Frame

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c) (ch : FramedChart H)
local notation "B" => 𝓞 H
local notation "R" => ch.ring.obj
local notation "I" k:max => (Fin k → NonzeroMultiIndex ch.dim)
local notation "K₀" => HomologicalComplex.extend (frameDividedComplex M ch) ComplexShape.embeddingUpNat

/-- Paper: Complete (III.4.2.3.2), p. 315. Structure constants for multiplying
two basis distributions in all chart directions. -/
@[expose] def barMul {l : ℕ} (a b : Fin l → ℕ) : B :=
  ∏ i, ramifiedAddCoeff M (a i) (b i)

private theorem frameCoefficients :
    ∃ p : ∀ k : ℕ, I k → (K₀).X k →ₗ[B] R,
      (∀ k : ℕ, ∃ e : (K₀).X k ≃ₗ[B] dividedDiffSubmodule M R ch.dim k,
        ∀ i x, p k i x = (e x).val i) ∧
      ∀ k x (xs : I (k+1)), p (k+1) xs ((K₀).d k (k+1 : ℕ) x) =
        (trivialConnectionOperators M ch.frame.ofFrameTaylor).op (xs 0).1
          (p k (fun i => xs i.succ) x) +
          ∑ j : Fin k, ((-1 : ℤ) ^ (j.val + 1)) •
            (barMul M (xs j.castSucc).1 (xs j.succ).1 • p k (barMerge j xs) x) := by
  let K := frameDividedComplex M ch
  let E := ComplexShape.embeddingUpNat
  let a (k : ℕ) := K.extendXIso E (show E.f k = (k : ℤ) from rfl)
  let b (k) := eqToIso (frameDividedComplex_X M ch k)
  choose e he using fun k => dividedDiffCochainsCoeff_equiv M (N := R) (l := ch.dim) (a := k)
  let u (k) := ((a k).toLinearEquiv.trans (b k).toLinearEquiv).trans (e k)
  let p (k) (i : I k) := (LinearMap.proj i).comp
    ((dividedDiffSubmodule M R ch.dim k).subtype.comp (u k).toLinearMap)
  have hp (k i x) : p k i x = dividedDiffCochainsCoeff M ((b k).hom ((a k).hom x)) i :=
    congrFun (he k _) i
  refine ⟨p, fun k => ⟨u k, fun _ _ => rfl⟩, fun k x xs => ?_⟩
  have hd : (a (k+1)).hom ((K₀).d k (k+1 : ℕ) x) = K.d k (k+1) ((a k).hom x) := by
    rw [K.extend_d_eq E (show E.f k = (k : ℤ) from rfl)
      (show E.f (k+1) = ((k+1 : ℕ) : ℤ) from rfl), ← ModuleCat.comp_apply,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ModuleCat.comp_apply]
  have hd' : (b (k+1)).hom (K.d k (k+1) ((a k).hom x)) =
      dividedDiffDifferential M (trivialConnectionOperators M ch.frame.ofFrameTaylor) k
        ((b k).hom ((a k).hom x)) := dividedDiffComplexWithConn_d_apply M _ k _
  simp only [hp, hd, hd', dividedDiffDifferential_coeff]
  rfl

end Frame

section Differential

variable {B V R A E D : Type} [CommRing B] [CommRing V] [Algebra B V]
variable [AddCommGroup R] [Module B R] [AddCommGroup A] [Module V A]
  [AddCommGroup E] [Module B E] [AddCommGroup D] [Module B D]
  {k l : ℕ}
local notation "I" k:max => (Fin k → NonzeroMultiIndex l)

/-- Transport the normalized bar formula through tensor extension and any linear
coefficient map intertwining the leading operators on pure tensors. -/
private theorem tensorFace (p : I k → E →ₗ[B] R) (p' : I (k+1) → D →ₗ[B] R)
    (d : E →ₗ[B] D) (Y : (Fin l → ℕ) → Module.End B R)
    (m : (Fin l → ℕ) → (Fin l → ℕ) → B)
    (hd : ∀ x (xs : I (k+1)), p' xs (d x) = Y (xs 0).1 (p (fun i => xs i.succ) x) +
      ∑ j : Fin k, ((-1 : ℤ) ^ (j.val + 1)) •
        (m (xs j.castSucc).1 (xs j.succ).1 • p (barMerge j xs) x))
    (inc : V ⊗[B] R →ₗ[V] A)
    (Z : (Fin l → ℕ) → Module.End V A)
    (hZ : ∀ a x, Z a (inc (1 ⊗ₜ[B] x)) = inc (1 ⊗ₜ[B] Y a x))
    (x : V ⊗[B] E) (xs : I (k+1)) :
    inc ((p' xs).baseChange V (d.baseChange V x)) =
      Z (xs 0).1 (inc ((p (fun i => xs i.succ)).baseChange V x)) +
        ∑ j : Fin k, ((-1 : ℤ) ^ (j.val + 1)) •
          (algebraMap B V (m (xs j.castSucc).1 (xs j.succ).1) •
            inc ((p (barMerge j xs)).baseChange V x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    have hz (i r) : Z i (inc (a ⊗ₜ[B] r)) = inc (a ⊗ₜ[B] Y i r) := by
      have hs (r : R) : a ⊗ₜ[B] r = a • (1 ⊗ₜ[B] r : V ⊗[B] R) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hs, hs, map_smul, map_smul, map_smul, hZ]
    simp only [LinearMap.baseChange_tmul, hz, hd, TensorProduct.tmul_add,
      TensorProduct.tmul_sum, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h (b : ℤ) (y : R) : a ⊗ₜ[B] (b • y) = b • (a ⊗ₜ[B] y) :=
      map_zsmul (TensorProduct.mk B V R a) _ _
    rw [h, map_zsmul, TensorProduct.tmul_smul,
      ← IsScalarTower.algebraMap_smul V (m _ _), map_smul]
  | add a b ha hb =>
    simp only [map_add, ha, hb, smul_add, Finset.sum_add_distrib, add_add_add_comm]

end Differential

section LiftFace

variable {V A : Type} [CommRing V] [AddCommGroup A] [Module V A] {l k : ℕ}
local notation "I" k:max => (Fin k → NonzeroMultiIndex l)

private theorem barFace_up (Y : (Fin l → ℕ) → Module.End V A)
    (m : (Fin l → ℕ) → (Fin l → ℕ) → V) (xs : I (k+1)) (x : I k → A) :
    barFace (endUp ∘ Y) (fun i j => ULift.up (m i j)) xs (fun i => ULift.up (x i)) =
      ULift.up (Y (xs 0).1 (x (fun i => xs i.succ)) +
        ∑ j : Fin k, ((-1 : ℤ) ^ (j.val + 1)) •
          (m (xs j.castSucc).1 (xs j.succ).1 • x (barMerge j xs))) := by
  let e : A ≃ₗ[V] ULift.{1} A := ULift.moduleEquiv.symm
  change _ = e _
  rw [barFace, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum]
  congr 1

end LiftFace

section Assembly

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c) (ch : FramedChart H)
variable {V : Type} [CommRing V] [Algebra (𝓞 H) V]
variable {A : Type} [AddCommGroup A] [Module V A]
local notation "B" => 𝓞 H
local notation "R" => ch.ring.obj
local notation "I" k:max => (Fin k → NonzeroMultiIndex ch.dim)
local notation "LV" => (ULift V : Type 1)
local notation "Ext" => ModuleCat.extendScalars (uliftRingHom (algebraMap B V))
local notation "K₀" => HomologicalComplex.extend (frameDividedComplex M ch) ComplexShape.embeddingUpNat
local notation "K" => CategoryTheory.Functor.obj
  (CategoryTheory.Functor.mapHomologicalComplex (Ext) (ComplexShape.up ℤ))
  (CategoryTheory.Functor.obj
    (CategoryTheory.Functor.mapHomologicalComplex (moduleCatLift B) (ComplexShape.up ℤ)) (K₀))
local notation "Y" => trivialConnectionOperators M ch.frame.ofFrameTaylor

private theorem chartBar (t : V) [IsAdicComplete (Ideal.span {t}) A] (ht : IsSMulRegular A t)
    (hN : ∀ r : ℕ, ∃ N : B, N ≠ 0 ∧ t ^ r ∣ algebraMap B V N)
    (inc : V ⊗[B] R →ₗ[V] A)
    (reflects : ∀ n y, (∃ a, t ^ n • a = inc y) → ∃ b, t ^ n • b = y)
    (approx : ∀ n a, ∃ y b, t ^ n • b = inc y - a)
    (Z : (Fin ch.dim → ℕ) → Module.End V A)
    (hZ : ∀ a x, Z a (inc (1 ⊗ₜ[B] x)) = inc (1 ⊗ₜ[B] (Y).op a x))
    (hK : ∀ n, IsSMulRegular ((K).X n) (ULift.up t : LV)) :
    Nonempty (BarCoordinates (ULift.up t) (endUp ∘ Z)
        (fun a b => ULift.up (algebraMap B V (barMul M a b)))
        (limit (quotientTower (ULift.up t) (K)))) ∧
      ∀ n, PowerProjection (ULift.up t) (quotientTower (ULift.up t) (K)) n := by
  have hr : Module.IsTorsionFree B R := Module.Flat.isTorsionFree
  obtain ⟨p, hp, hd⟩ := frameCoefficients M ch
  choose e he using hp
  choose u hu href hden using fun k =>
    chartRows M t ht hN inc reflects approx (e k) (p k) (he k)
  have ht' : IsSMulRegular (ULift.{1} A) (ULift.up t : LV) :=
    fun _ _ h => ULift.ext (ht (congrArg ULift.down h))
  have := completeUp (A := A) t inferInstance
  refine ordinaryBar ht' hK ?_ _ _ u href hden ?_
  · intro n hn
    have h := (frameDividedComplex M ch).isZero_extend_X ComplexShape.embeddingUpNat n
      (fun k => show (k : ℤ) ≠ n by omega)
    exact (Ext).map_isZero ((moduleCatLift B).map_isZero h)
  intro k x xs
  let d := (K₀).d k (k+1 : ℕ)
  have hd' : (K).d k (k+1 : ℕ) x = (Ext).map ((moduleCatLift B).map d) x := rfl
  have hc : (u k x).val = fun i =>
      ULift.up (inc ((p k i).baseChange V (unliftTensor B V ((K₀).X k) x).down)) :=
    funext (hu k x)
  rw [hu, hc, hd', unlift_map, barFace_up]
  exact congrArg ULift.up (tensorFace (p k) (p (k+1)) d.hom (Y).op
    (barMul M) (hd k) inc Z hZ _ xs)

/-- Paper: Complete (III.4.5.2.3), p. 345. A comparison on the two restricted
cochain complexes induces a compatible comparison at every positive power.
The bar side starts with factorially restricted global cochains. -/
theorem reductions_of_restricted [IsDomain V] (t : V) (ht : t ≠ 0)
    (hN : ∀ r : ℕ, ∃ N : B, N ≠ 0 ∧ t ^ r ∣ algebraMap B V N)
    (e : AdicCompletion (Ideal.span {t}) (V ⊗[B] R) ≃ₗ[V] A)
    (Z : (Fin ch.dim → ℕ) → Module.End V A)
    (hZ : ∀ a x, Z a (e (AdicCompletion.of _ _ (1 ⊗ₜ[B] x))) =
        e (AdicCompletion.of _ _ (1 ⊗ₜ[B] (Y).op a x)))
    (hK : ∀ n, IsSMulRegular ((K).X n) (ULift.up t : LV))
    {p : ℕ} {X : Fin ch.dim × ℕ → Module.End LV (ULift.{1} A)} {lam : ℕ → LV}
    {P : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} LV) ℤ}
    (hP : TateReductions (ULift.up t) p X lam P)
    (cmp : ∀ C T : CochainComplex (ModuleCat.{1} LV) ℤ,
      BarCoordinates (ULift.up t) (endUp ∘ Z)
        (fun a b => ULift.up (algebraMap B V (barMul M a b))) C →
      TateCoordinates (ULift.up t) p X lam T → ∃ f : C ⟶ T, QuasiIso f) :
    ∃ f : quotientTower (ULift.up t) (K) ⟶ P, ∀ r : ℕ, QuasiIso (f.app (op r)) := by
  have hreg : IsSMulRegular (V ⊗[B] R) t := smul_right_injective _ ht
  obtain ⟨hr, inc, hi, href, ha⟩ := completedCoeffs t hreg e
  have hc : IsAdicComplete (Ideal.span {t}) A := by
    have : IsAdicComplete (Ideal.span {t}) (AdicCompletion (Ideal.span {t}) (V ⊗[B] R)) := by
      exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
    exact IsAdicComplete.of_linearEquiv e
  have := completeUp t hc
  have hr' : IsSMulRegular (ULift.{1} A) (ULift.up t : LV) :=
    fun _ _ h => ULift.ext (hr (congrArg ULift.down h))
  obtain ⟨⟨u⟩, hu⟩ := chartBar M ch t hr hN inc href ha Z
    (fun a x => by rw [hi, hi, hZ]) hK
  obtain ⟨⟨v⟩, hv⟩ := tateProjections hr' hP
  obtain ⟨f, hf⟩ := cmp _ _ u v
  exact ofLimitMap hu hv f hf

end Assembly

section Extension
variable {V T : Type} [CommRing V] [CommRing T] [Algebra V T]

/-- Passage between the principal ideal on the scalars and its extension, with
the prescribed map of the uncompleted tensor algebra. -/
theorem extendedCompletion (t : V) (J : Ideal T)
    (hJ : J = (Ideal.span {t}).map (algebraMap V T)) :
    ∃ e : AdicCompletion (Ideal.span {t}) T ≃ₗ[V] AdicCompletion J T,
      ∀ x, e (AdicCompletion.of _ _ x) = algebraMap T _ x := by
  subst J
  exact ⟨AdicCompletion.mapAlgebraMapLinearEquiv _ T T,
    AdicCompletion.mapAlgebraMapLinearEquiv_of _ T T⟩

end Extension

section Dense
variable {B V R : Type} [CommRing B] [CommRing V] [CommRing R] [Algebra B V] [Algebra B R]
local notation "T" => (V ⊗[B] R)

/-- The completed tensor algebra remains regular. The frame map respects
scalars and detects equality of endomorphisms by adic density. -/
theorem completedTensorFacts (t : V) (J : Ideal T)
    (hJ : J = (Ideal.span {t}).map (algebraMap V T)) (ht : IsSMulRegular T t) :
    let φ := fun x : R => algebraMap T (AdicCompletion J T) (1 ⊗ₜ[B] x)
    IsSMulRegular (AdicCompletion J T) t ∧
    (∀ (a : B) x, φ (a • x) = algebraMap B V a • φ x) ∧
    ∀ f g : Module.End V (AdicCompletion J T), (∀ x, f (φ x) = g (φ x)) → f = g := by
  obtain ⟨e, he⟩ := extendedCompletion t J hJ
  obtain ⟨hr, inc, hi, _, approx⟩ := completedCoeffs t ht e
  have hinc (x : T) : inc x = algebraMap T (AdicCompletion J T) x := (hi x).trans (he x)
  dsimp only
  refine ⟨hr, fun a x => ?_, fun f g h => ?_⟩
  · rw [← hinc, ← hinc, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul V a, map_smul]
  have heq (y : T) : f (inc y) = g (inc y) := by
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | tmul a b =>
      have hm : a ⊗ₜ[B] b = a • (1 ⊗ₜ[B] b : T) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hm, map_smul, map_smul, map_smul, hinc, h]
  have := completeExtendedIdeal t J (by rw [hJ, Ideal.map_span, Set.image_singleton])
  refine LinearMap.ext fun a =>
    (IsHausdorff.eq_iff_smodEq (I := Ideal.span {t})).mpr fun n => ?_
  obtain ⟨y, z, hz⟩ := approx n a
  rw [SModEq.sub_mem, power_mem]
  refine ⟨g z - f z, ?_⟩
  rw [smul_sub, ← map_smul, ← map_smul, hz, map_sub, map_sub, heq]
  abel

end Dense

end Masullo.ADIII.IntegralTate
