module

public import Masullo.PartIII.Chapter1.Principalizers.FramedComplex
public import Masullo.PartIII.Chapter4.FormalGroupDerivative_Arithmetic
public import Masullo.PartIII.Chapter4.FormalGroupDerivative_GaugeEstimate
import Masullo.PartIII.Chapter4.FormalGroupDerivative_RationalGauge_Imports

/-! Characteristic-zero conjugation of the framed derivative complex
(Complete, III.4.1.2.1, equation (III.4.1.2.2), p. 305). -/

public section

noncomputable section
namespace Masullo.ADIII
open NumberField CategoryTheory HomologicalComplex
open scoped nonZeroDivisors TensorProduct

section ExtendMaps
universe u
variable {S B : Type u} [CommRing S] [CommRing B]
variable (F : ModuleCat.{u} S ⥤ ModuleCat.{u} B) [F.PreservesZeroMorphisms]
variable {K L : CochainComplex (ModuleCat.{u} S) ℕ}
local notation "emb" => ComplexShape.embeddingUpNat

private def extendBetweenMaps
    (a : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.extend emb) ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (L.extend emb) :=
  (mapHomologicalComplexExtendIso F K emb).inv ≫ extendMap a emb ≫
    (mapHomologicalComplexExtendIso F L emb).hom

private def unextendBetweenMaps
    (a : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.extend emb) ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (L.extend emb)) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L :=
  ((emb).extendFunctor (ModuleCat.{u} B)).preimage
    ((mapHomologicalComplexExtendIso F K emb).hom ≫ a ≫ (mapHomologicalComplexExtendIso F L emb).inv)

private theorem extend_unextendBetweenMaps
    (a : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.extend emb) ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (L.extend emb)) :
    extendBetweenMaps F (unextendBetweenMaps F a) = a := by
  have h : extendMap (unextendBetweenMaps F a) emb =
      (mapHomologicalComplexExtendIso F K emb).hom ≫ a ≫ (mapHomologicalComplexExtendIso F L emb).inv :=
    Functor.map_preimage ((emb).extendFunctor (ModuleCat.{u} B)) _
  rw [extendBetweenMaps, h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem extendIso_inv_f {K : CochainComplex (ModuleCat.{u} S) ℕ} (n : ℕ) :
    (mapHomologicalComplexExtendIso F K emb).inv.f (n : ℤ) =
      F.map (K.extendXIso emb (i := n) rfl).hom ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendXIso emb (i := n) rfl).inv := by
  let e := mapHomologicalComplexExtendIso F K emb
  let k := K.extendXIso emb (i := n) rfl
  let l := ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendXIso emb (i := n) rfl
  have hf : e.hom.f (n : ℤ) = l.hom ≫ F.map k.inv :=
    mapHomologicalComplexExtendIso_hom_f F K emb (ComplexShape.embeddingUpNat_f n)
  have he : e.inv.f (n : ℤ) ≫ e.hom.f (n : ℤ) = 𝟙 _ := by
    change (e.inv ≫ e.hom).f _ = _
    rw [Iso.inv_hom_id]
    rfl
  have : IsIso (e.hom.f (n : ℤ)) := by
    change IsIso ((eval _ (ComplexShape.up ℤ) (n : ℤ)).map e.hom)
    infer_instance
  apply (cancel_mono (e.hom.f (n : ℤ))).mp
  rw [he, hf, Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id]
  rfl

private theorem extendBetweenMaps_f
    (a : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L) (n : ℕ) :
    (extendBetweenMaps F a).f (n : ℤ) =
      F.map (K.extendXIso emb (i := n) rfl).hom ≫ a.f n ≫
        F.map (L.extendXIso emb (i := n) rfl).inv := by
  rw [extendBetweenMaps, comp_f, comp_f, extendIso_inv_f,
    extendMap_f _ _ (ComplexShape.embeddingUpNat_f n),
    mapHomologicalComplexExtendIso_hom_f _ _ _ (ComplexShape.embeddingUpNat_f n)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end ExtendMaps

section ExtendReduction
universe u
variable {S B : Type u} [CommRing S] [CommRing B]
variable (Q : ModuleCat.{u} S ⥤ ModuleCat.{u} S) [Q.PreservesZeroMorphisms]
variable (η : 𝟭 (ModuleCat.{u} S) ⟶ Q)
variable (E : ModuleCat.{u} S ⥤ ModuleCat.{u} B) [E.PreservesZeroMorphisms]
variable {K L : CochainComplex (ModuleCat.{u} S) ℕ}
variable (a : (Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶
    (Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj L)
variable (α : (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶
    (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj L)

private theorem extendReduction_f
    (h : ∀ n, E.map (η.app (K.X n) ≫ a.f n) =
      α.f n ≫ E.map (η.app (L.X n))) (i : ℤ) :
    E.map (η.app ((K.extend ComplexShape.embeddingUpNat).X i) ≫ (extendBetweenMaps Q a).f i) =
      (extendBetweenMaps E α).f i ≫ E.map (η.app ((L.extend ComplexShape.embeddingUpNat).X i)) := by
  let emb := ComplexShape.embeddingUpNat
  by_cases hi : 0 ≤ i
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [extendBetweenMaps_f, extendBetweenMaps_f]
    let k := K.extendXIso emb (i := n) rfl
    let l := L.extendXIso emb (i := n) rfl
    change E.map (η.app _ ≫ Q.map k.hom ≫ a.f n ≫ Q.map l.inv) =
      (E.map k.hom ≫ α.f n ≫ E.map l.inv) ≫ E.map (η.app _)
    calc
      _ = E.map (k.hom ≫ (η.app (K.X n) ≫ a.f n) ≫ Q.map l.inv) := by
        rw [← Category.assoc (η.app _), ← η.naturality k.hom, Functor.id_map]
        simp only [Category.assoc]
      _ = E.map k.hom ≫ α.f n ≫ E.map (η.app (L.X n) ≫ Q.map l.inv) := by
        rw [Functor.map_comp, Functor.map_comp, h, Category.assoc, Functor.map_comp]
      _ = _ := by
        rw [← η.naturality l.inv, Functor.id_map, Functor.map_comp]
        simp only [Category.assoc]
        rfl
  · exact (E.map_isZero (K.isZero_extend_X emb i (fun n hn ↦ hi (hn ▸ Int.natCast_nonneg n)))).eq_of_src _ _

end ExtendReduction

section ConstantFamily
universe u
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra B R]
variable {ι : Type}
local notation "PS" => PowerSeries B
local notation "q" => PowerSeries.constantCoeff (R := B)
local notation "E" => ModuleCat.extendScalars q
local notation "U" => ModuleCat.of PS (ι → PowerSeries R)
local notation "W" => ModuleCat.of B (ι → R)
local instance constantFamilyScalar : Algebra PS B := RingHom.toAlgebra q

private def constFamilyHom : U ⟶ (ModuleCat.restrictScalars.{u} q).obj W :=
  ModuleCat.ofHom (X := U) (Y := (ModuleCat.restrictScalars.{u} q).obj W)
    { toFun := fun a i ↦ PowerSeries.constantCoeff (a i)
      map_add' := fun a b ↦ funext fun i ↦ map_add _ _ _
      map_smul' := fun s a ↦ by
        funext i
        change PowerSeries.constantCoeff ((s • a) i) =
          (s • (show (ModuleCat.restrictScalars.{u} q).obj W from fun j ↦ PowerSeries.constantCoeff (a j))) i
        rw [ModuleCat.restrictScalars.smul_def]
        have hleft : (s • a) i = PowerSeries.map (algebraMap B R) s * a i := rfl
        have hright : (q s • (show W from fun j ↦ PowerSeries.constantCoeff (a j))) i =
            algebraMap B R (q s) * PowerSeries.constantCoeff (a i) := by
          change (q s) • PowerSeries.constantCoeff (a i) = _
          exact Algebra.smul_def _ _
        rw [hleft, hright, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
          PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] }

private def constFamilyReduction : (E).obj U ⟶ W :=
  ((ModuleCat.extendRestrictScalarsAdj.{u,u,u} q).homEquiv U W).symm constFamilyHom

private theorem constFamilyReduction_unit (x : U) :
    constFamilyReduction (B := B) ((1 : B) ⊗ₜ[PS] x) =
      fun i ↦ PowerSeries.constantCoeff (x i) := by
  rw [← ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  simp only [constFamilyReduction, Equiv.apply_symm_apply]
  rfl

private theorem constFamilyReduction_bijective : Function.Bijective (constFamilyReduction (B := B) (R := R) (ι := ι)) := by
  have hq : Function.Surjective (algebraMap PS B) :=
    fun x ↦ ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  constructor
  · apply (injective_iff_map_eq_zero (constFamilyReduction (B := B) (R := R) (ι := ι)).hom).2
    intro x hx
    obtain ⟨a, rfl⟩ := TensorProduct.mk_surjective PS (ι → PowerSeries R) B hq x
    have hcoeff (i : ι) : PowerSeries.constantCoeff (a i) = 0 :=
      congrFun ((constFamilyReduction_unit (B := B) a).symm.trans hx) i
    choose z hz using fun i ↦ PowerSeries.X_dvd_iff.mpr (hcoeff i)
    have hza : a = (PowerSeries.X : PS) • z := by
      funext i
      change a i = PowerSeries.map (algebraMap B R) PowerSeries.X * z i
      rw [PowerSeries.map_X]
      exact hz i
    change (1 : B) ⊗ₜ[PS] a = 0
    rw [hza, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    change (q PowerSeries.X) ⊗ₜ[PS] z = 0
    rw [PowerSeries.constantCoeff_X, TensorProduct.zero_tmul]
  · intro x
    refine ⟨(1 : B) ⊗ₜ[PS] (fun i ↦ PowerSeries.C (x i)), ?_⟩
    rw [constFamilyReduction_unit]
    funext i
    exact PowerSeries.constantCoeff_C _

private def constFamilyReductionIso : (E).obj U ≅ W :=
  (LinearEquiv.ofBijective (constFamilyReduction (B := B)).hom constFamilyReduction_bijective).toModuleIso

end ConstantFamily

section TaylorCoefficients

variable {H : Type*} [Field H] [NumberField H]
variable {d : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]

private theorem powerSeries_etale_hom_ext {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (hf : f.Etale) (l l' : B →+* PowerSeries C)
    (hcomp : l.comp f = l'.comp f)
    (h0 : PowerSeries.constantCoeff.comp l = PowerSeries.constantCoeff.comp l') : l = l' := by
  let : Algebra A B := f.toAlgebra
  let : Algebra A (PowerSeries C) := (l.comp f).toAlgebra
  let : Algebra.Etale A B := hf.toAlgebra
  let L : B →ₐ[A] PowerSeries C := { toRingHom := l, commutes' := fun _ ↦ rfl }
  let L' : B →ₐ[A] PowerSeries C :=
    { toRingHom := l', commutes' := fun x ↦ (RingHom.congr_fun hcomp x).symm }
  let J : Ideal (PowerSeries C) := Ideal.span {PowerSeries.X}
  have hsep : (⨅ n : ℕ, J ^ n) = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    have hm (n : ℕ) : a ∈ J ^ n := (iInf_le (fun n : ℕ ↦ J ^ n) n) ha
    rw [Ideal.mem_bot]
    apply PowerSeries.ext
    intro k
    have hk := hm (k + 1)
    dsimp only [J] at hk
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hk
    exact (hk k k.lt_succ_self).trans (map_zero _).symm
  have hL : L = L' := by
    apply Algebra.FormallyUnramified.ext_of_iInf J hsep
    intro b
    apply Ideal.Quotient.eq.mpr
    dsimp only [J]
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub]
    exact sub_eq_zero.mpr (RingHom.congr_fun h0 b)
  exact congrArg AlgHom.toRingHom hL

private def swapTaylorSeries {B : Type*} [CommRing B] :
    PowerSeries (PowerSeries B) →+* PowerSeries (PowerSeries B) where
  toFun f := PowerSeries.mk fun n ↦ PowerSeries.mk fun m ↦
    PowerSeries.coeff n (PowerSeries.coeff m f)
  map_zero' := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, map_zero]
  map_one' := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;>
      simp only [hn, hm, ite_true, ite_false, map_zero, PowerSeries.coeff_one]
  map_add' f g := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, map_add]
  map_mul' f g := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_comm

private theorem coeff_coeff_swapTaylor {B : Type*} [CommRing B]
    (f : PowerSeries (PowerSeries B)) (r s : ℕ) :
    PowerSeries.coeff r (PowerSeries.coeff s (swapTaylorSeries f)) =
      PowerSeries.coeff s (PowerSeries.coeff r f) := by
  simp only [swapTaylorSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]

private theorem swapTaylor_C {B : Type*} [CommRing B] (f : PowerSeries B) :
    swapTaylorSeries (PowerSeries.C f) = f.map PowerSeries.C := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro m
  rw [coeff_coeff_swapTaylor, PowerSeries.coeff_map]
  by_cases hm : m = 0 <;> simp only [PowerSeries.coeff_C, hm, ite_true, ite_false, map_zero]

private theorem swapTaylor_map_C {B : Type*} [CommRing B] (f : PowerSeries B) :
    swapTaylorSeries (f.map PowerSeries.C) = PowerSeries.C f := by
  rw [← swapTaylor_C]
  exact PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by rw [coeff_coeff_swapTaylor,
    coeff_coeff_swapTaylor]

private theorem swapTaylor_X {B : Type*} [CommRing B] :
    swapTaylorSeries (PowerSeries.X : PowerSeries (PowerSeries B)) =
      PowerSeries.C PowerSeries.X := by
  rw [← PowerSeries.map_X (PowerSeries.C (R := B)), swapTaylor_map_C]

/-- Paper: Complete (III.4.1.2.1), p. 305. Taylor coefficients in distinct
étale frame directions commute. -/
theorem taylor_coeff_commute {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R}
    (t : FrameTaylor f) (i j : Fin d) (r s : ℕ) (a : R) :
    PowerSeries.coeff r (t.lift i (PowerSeries.coeff s (t.lift j a))) =
      PowerSeries.coeff s (t.lift j (PowerSeries.coeff r (t.lift i a))) := by
  let U := PowerSeries (PowerSeries R)
  let swap : U →ₐ[𝓞 H] U :=
    { toRingHom := swapTaylorSeries
      commutes' := fun b ↦ by
        change swapTaylorSeries (algebraMap (𝓞 H) U b) = _
        simp only [U, PowerSeries.algebraMap_apply, swapTaylor_C, PowerSeries.map_C] }
  let G (l m : Fin d) : R →ₐ[𝓞 H] U :=
    (PowerSeries.mapAlgHom (t.lift l)).comp (t.lift m)
  have hG (l m k : Fin d) :
      G l m (f (MvPolynomial.X k)) =
        PowerSeries.C (PowerSeries.C (f (MvPolynomial.X k))) +
          (if l = k then PowerSeries.C PowerSeries.X else 0) +
          (if m = k then PowerSeries.X else 0) := by
    change (t.lift m (f (MvPolynomial.X k))).map (t.lift l).toRingHom = _
    rw [t.shift m, map_add, PowerSeries.map_C]
    change PowerSeries.C (t.lift l (f (MvPolynomial.X k))) +
      PowerSeries.map (t.lift l).toRingHom (if m = k then PowerSeries.X else 0) = _
    rw [t.shift l, map_add]
    by_cases hl : l = k <;> by_cases hm : m = k <;>
      simp only [hl, hm, ite_true, ite_false, PowerSeries.map_X, map_zero]
  have hcomp : (G i j).comp f = (swap.comp (G j i)).comp f := by
    apply MvPolynomial.algHom_ext
    intro k
    change G i j (f (MvPolynomial.X k)) = swapTaylorSeries (G j i (f (MvPolynomial.X k)))
    rw [hG i j k, hG j i k]
    simp only [map_add, swapTaylor_C, PowerSeries.map_C, swapTaylor_X,
      apply_ite swapTaylorSeries, map_zero, PowerSeries.map_X]
    ac_rfl
  have horigin : PowerSeries.constantCoeff.comp (G i j).toRingHom = (t.lift i).toRingHom := by
    apply RingHom.ext
    intro x
    change PowerSeries.constantCoeff (PowerSeries.map (t.lift i).toRingHom (t.lift j x)) =
      t.lift i x
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, t.origin]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  have hswap : PowerSeries.constantCoeff.comp (swap.comp (G j i)).toRingHom =
      (t.lift i).toRingHom := by
    apply RingHom.ext
    intro x
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (PowerSeries.constantCoeff
      (swapTaylorSeries (PowerSeries.map (t.lift j).toRingHom (t.lift i x)))) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_swapTaylor,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact t.origin _ _
  have heq := powerSeries_etale_hom_ext f.toRingHom t.etale (G i j).toRingHom
    (swap.comp (G j i)).toRingHom (congrArg AlgHom.toRingHom hcomp) (horigin.trans hswap.symm)
  have h := congrArg (fun v : U ↦ PowerSeries.coeff r (PowerSeries.coeff s v))
    (RingHom.congr_fun heq a)
  change PowerSeries.coeff r (PowerSeries.coeff s ((t.lift j a).map (t.lift i).toRingHom)) =
    PowerSeries.coeff r (PowerSeries.coeff s
      (swapTaylorSeries ((t.lift i a).map (t.lift j).toRingHom))) at h
  simp only [coeff_coeff_swapTaylor, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at h
  exact h

/-- A Taylor coefficient in one frame direction commutes with multiplication by a
power of a distinct coordinate and a scalar from the base. -/
theorem taylor_coeff_mul_weight {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R}
    (t : FrameTaylor f) {i j : Fin d} (hij : i ≠ j) (r n : ℕ) (b : 𝓞 H) (a : R) :
    PowerSeries.coeff r (t.lift i (algebraMap (𝓞 H) R b * f (MvPolynomial.X j)^n * a)) =
      algebraMap (𝓞 H) R b * f (MvPolynomial.X j)^n * PowerSeries.coeff r (t.lift i a) := by
  simp only [map_mul, map_pow, t.shift, ite_eq_right hij, add_zero, AlgHom.commutes,
    PowerSeries.algebraMap_apply]
  rw [← map_pow, ← map_mul, PowerSeries.coeff_C_mul]

/-- Exchange the summation indices of a finite triangular convolution. -/
theorem convolution_sum_swap {U : Type*} [AddCommMonoid U] (k : ℕ)
    (F : ℕ → ℕ → U) :
    (∑ j ∈ Finset.range (k+1), ∑ l ∈ Finset.range (k-j+1), F j l) =
      ∑ l ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k-l+1), F j l := by
  have h (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      Finset.range (k-j+1) = (Finset.range (k+1)).filter (fun l ↦ j+l ≤ k) := by
    rw [Finset.mem_range] at hj
    ext l
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  calc
    _ = ∑ j ∈ Finset.range (k+1), ∑ l ∈ Finset.range (k+1),
        if j+l ≤ k then F j l else 0 := by
      exact Finset.sum_congr rfl fun j hj ↦ by rw [h j hj, Finset.sum_filter]
    _ = ∑ l ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
        if l+j ≤ k then F j l else 0 := by
      rw [Finset.sum_comm]
      simp only [add_comm]
    _ = _ := Finset.sum_congr rfl fun l hl ↦ by rw [h l hl, Finset.sum_filter]

end TaylorCoefficients

section RationalGauge

universe u
variable {F : Type*} {H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {d : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R]
variable {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R}

/-- Paper: Complete (III.4.1.2.2), p. 305. The iterated first derivative
identity for Hasse Taylor coefficients used to factor the directional derivative. -/
private theorem taylor_first_then_coeff
    (t : FrameTaylor f) (i : Fin d) (a : R) (n : ℕ) :
    PowerSeries.coeff n (t.lift i (PowerSeries.coeff 1 (t.lift i a))) =
      PowerSeries.coeff (n + 1) (t.lift i a) * (n + 1) := by
  let B := 𝓞 H
  let A := MvPolynomial (Fin d) B
  let S := PowerSeries R
  let l := t.lift i
  let : Algebra A R := f.toRingHom.toAlgebra
  let : IsScalarTower B A R := IsScalarTower.of_algebraMap_eq fun b ↦ (f.commutes b).symm
  let : Algebra.Etale A R := t.etale.toAlgebra
  let b := ((KaehlerDifferential.mvPolynomialBasis B (Fin d)).baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale B A R)
  have hb (j : Fin d) : b j = KaehlerDifferential.D B R (f (MvPolynomial.X j)) := by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl
  let δ : Derivation B R R :=
    { toFun := fun x ↦ PowerSeries.coeff 1 (l x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [map_mul, l.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul]
      map_one_eq_zero' := by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, PowerSeries.coeff_one,
          ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      leibniz' := fun x y ↦ by
        simp only [l, LinearMap.coe_mk, AddHom.coe_mk, map_mul, PowerSeries.coeff_one_mul,
          t.origin, smul_eq_mul]
        ring }
  let dS : S → S := PowerSeries.derivative
  have hdMul (x y : S) : dS (x * y) = x * dS y + y * dS x := by
    simpa only [smul_eq_mul] using PowerSeries.derivative.leibniz x y
  have hdAdd (x y : S) : dS (x + y) = dS x + dS y := map_add PowerSeries.derivative x y
  have hdC (r : R) : dS (PowerSeries.C r) = 0 := PowerSeries.derivative_C
  have hdX : dS PowerSeries.X = 1 := PowerSeries.derivative_X
  have hdZero : dS 0 = 0 := map_zero PowerSeries.derivative
  have hdOne : dS 1 = 0 := PowerSeries.derivative_one
  let alg := l.toRingHom.toAlgebra
  let : Module R S := alg.toModule
  have hsmul (r : R) (x : S) : r • x = l r * x := by rfl
  have hBS (c : B) (x : S) : c • x = algebraMap B S c * x := Algebra.smul_def c x
  let : IsScalarTower B R S := ⟨fun c r s ↦ by
    rw [hsmul, hBS, hsmul, Algebra.smul_def, map_mul, l.commutes, mul_assoc]⟩
  let δ₁ : Derivation B R S :=
    { toFun := fun x ↦ dS (l x)
      map_add' := fun x y ↦ by rw [map_add, hdAdd]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, hBS, Algebra.smul_def]
        rw [map_mul, l.commutes, PowerSeries.algebraMap_apply, hdMul, hdC, mul_zero, add_zero]
      map_one_eq_zero' := by
        change dS (l 1) = _
        rw [map_one, hdOne]
      leibniz' := fun x y ↦ by
        change dS (l (x * y)) = x • dS (l y) + y • dS (l x)
        rw [map_mul, hdMul, hsmul, hsmul] }
  let mapL : R →ₗ[R] S :=
    { toFun := l
      map_add' := l.map_add
      map_smul' := fun r x ↦ by
        change l (r * x) = r • l x
        rw [map_mul, hsmul] }
  let δ₂ := mapL.compDer δ
  let e := KaehlerDifferential.linearMapEquivDerivation B R (M := S)
  have h : e.symm δ₁ = e.symm δ₂ := by
    apply b.ext
    intro j
    rw [hb]
    have happ (δ : Derivation B R S) :
        (e.symm δ) (KaehlerDifferential.D B R (f (MvPolynomial.X j))) =
          δ (f (MvPolynomial.X j)) := by
      rw [← KaehlerDifferential.linearMapEquivDerivation_apply_apply, LinearEquiv.apply_symm_apply]
    rw [happ, happ]
    show dS (l (f (MvPolynomial.X j))) = l (PowerSeries.coeff 1 (l (f (MvPolynomial.X j))))
    change dS (t.lift i (f (MvPolynomial.X j))) = l (PowerSeries.coeff 1 (t.lift i (f (MvPolynomial.X j))))
    rw [t.shift i j, hdAdd, map_add, hdC, PowerSeries.coeff_C,
      ite_eq_right (by decide : (1 : ℕ) ≠ 0), zero_add, zero_add]
    by_cases hij : i = j
    · rw [ite_eq_left hij, hdX, PowerSeries.coeff_one_X, map_one]
    · simp only [ite_eq_right hij, hdZero, map_zero]
  have ha := congrArg (fun D : Derivation B R S ↦ PowerSeries.coeff n (D a))
    (e.symm.injective h)
  exact ha.symm.trans (PowerSeries.coeff_derivative _ _)

private theorem coeff_series_smul {R U : Type*} [CommRing R] [CommRing U] [Algebra R U]
    (b : PowerSeries R) (a : PowerSeries U) (k : ℕ) :
    PowerSeries.coeff k (b • a) =
      ∑ l ∈ Finset.range (k+1), PowerSeries.coeff l b • PowerSeries.coeff (k-l) a := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply'', PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_map, ← Algebra.smul_def]

section SeriesFamilyMap

variable {B A C : Type*} [CommRing B] [CommRing A] [CommRing C] [Algebra B A] [Algebra B C]
variable {ι κ τ : Type*}

private def seriesFamilyMap (L : (ι → A) →ₗ[B] (κ → C)) :
    (ι → PowerSeries A) →ₗ[PowerSeries B] (κ → PowerSeries C) where
  toFun a j := PowerSeries.mk fun n ↦ L (fun i ↦ PowerSeries.coeff n (a i)) j
  map_add' a b := by
    funext j
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, Pi.add_apply, map_add]
    have he : (fun i ↦ PowerSeries.coeff n (a i) + PowerSeries.coeff n (b i)) =
        (fun i ↦ PowerSeries.coeff n (a i)) + (fun i ↦ PowerSeries.coeff n (b i)) := rfl
    rw [he, map_add, Pi.add_apply]
  map_smul' s a := by
    funext j
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (PowerSeries.mk fun k ↦
        L (fun i ↦ PowerSeries.coeff k (s • a i)) j) =
      PowerSeries.coeff n (s • (PowerSeries.mk fun k ↦ L (fun i ↦ PowerSeries.coeff k (a i)) j))
    rw [PowerSeries.coeff_mk, coeff_series_smul]
    have he : (fun i ↦ PowerSeries.coeff n (s • a i)) =
        ∑ l ∈ Finset.range (n+1), PowerSeries.coeff l s • (fun i ↦ PowerSeries.coeff (n-l) (a i)) := by
      funext i
      simp only [coeff_series_smul, Finset.sum_apply, Pi.smul_apply]
    rw [he, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, PowerSeries.coeff_mk]

private theorem seriesFamilyMap_coeff (L : (ι → A) →ₗ[B] (κ → C))
    (a : ι → PowerSeries A) (j : κ) (n : ℕ) :
    PowerSeries.coeff n (seriesFamilyMap L a j) = L (fun i ↦ PowerSeries.coeff n (a i)) j := by
  simp only [seriesFamilyMap, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]

private theorem seriesFamilyMap_comp {D : Type*} [CommRing D] [Algebra B D]
    (L : (ι → A) →ₗ[B] (κ → C)) (G : (κ → C) →ₗ[B] (τ → D)) :
    (seriesFamilyMap G).comp (seriesFamilyMap L) = seriesFamilyMap (G.comp L) := by
  apply LinearMap.ext
  intro a
  funext j
  apply PowerSeries.ext
  intro n
  simp only [LinearMap.comp_apply, seriesFamilyMap_coeff]

end SeriesFamilyMap

private def seriesConvolution {R U : Type*} [CommRing R] [CommRing U] [Algebra R U]
    (L : ℕ → U →ₗ[R] U) : PowerSeries U →ₗ[PowerSeries R] PowerSeries U where
  toFun a := PowerSeries.mk fun k ↦
    ∑ j ∈ Finset.range (k+1), L j (PowerSeries.coeff (k-j) a)
  map_add' a b := PowerSeries.ext fun k ↦ by
    simp only [PowerSeries.coeff_mk, map_add, Finset.sum_add_distrib]
  map_smul' b a := PowerSeries.ext fun k ↦ by
    simp only [RingHom.id_apply, PowerSeries.coeff_mk, coeff_series_smul, map_sum,
      map_smul, Finset.smul_sum]
    rw [convolution_sum_swap]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsub_right_comm]

private theorem coeff_seriesConvolution {B U : Type*} [CommRing B] [CommRing U] [Algebra B U]
    (L : ℕ → U →ₗ[B] U) (a : PowerSeries U) (k : ℕ) :
    PowerSeries.coeff k (seriesConvolution L a) =
      ∑ j ∈ Finset.range (k+1), L j (PowerSeries.coeff (k-j) a) := by
  simp only [seriesConvolution, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]

open FormalGroupDerivativeAux

local notation "OB" => 𝓞 H
local notation "T" => Localization (integerDenominators R)
local notation "φ" => LinearMap.restrictScalars OB (Algebra.linearMap R T)

private instance coefficientLocalized : IsLocalizedModule (integerDenominators OB) φ := by
  have he : (integerDenominators OB).map (algebraMap OB R).toMonoidHom = integerDenominators R := by
    unfold integerDenominators
    rw [Submonoid.map_map]
    congr 1
    ext n
    change algebraMap OB R (n : OB) = (n : R)
    exact map_natCast _ _
  have hh : IsLocalizedModule (integerDenominators R) (Algebra.linearMap R T) := inferInstance
  let : IsLocalizedModule (Algebra.algebraMapSubmonoid R (integerDenominators OB))
      (Algebra.linearMap R T) := by
    change IsLocalizedModule ((integerDenominators OB).map (algebraMap OB R).toMonoidHom) _
    rw [he]
    exact hh
  exact IsLocalizedModule.restrictScalars (integerDenominators OB) (Algebra.linearMap R T)

private def localizedEnd : Module.End OB R →ₗ[OB] Module.End OB T :=
  IsLocalizedModule.map (integerDenominators OB) φ φ

private theorem localizedEnd_apply (A : Module.End OB R) (x : R) :
    localizedEnd A (algebraMap R T x) = algebraMap R T (A x) :=
  IsLocalizedModule.map_apply _ _ _ _ _

private theorem localizedEnd_mul (A C : Module.End OB R) :
    localizedEnd (A * C) = localizedEnd A * localizedEnd C := by
  apply IsLocalizedModule.linearMap_ext (integerDenominators OB) φ φ
  ext x
  simp only [LinearMap.comp_apply, mul_apply_eq_comp]
  exact (localizedEnd_apply (A * C) x).trans
    ((congrArg (localizedEnd A) (localizedEnd_apply C x)).trans
      (localizedEnd_apply A (C x))).symm

private theorem localizedEnd_one :
    localizedEnd (1 : Module.End OB R) = 1 :=
  IsLocalizedModule.map_id _ _

private theorem map_nat_inverse (L : Module.End OB T) (n : ℕ) (hn : n ≠ 0) (x : T) :
    L (Ring.inverse (n : T) * x) = Ring.inverse (n : T) * L x := by
  have hunit := rational_nat_isUnit (A := R) hn
  have hsmul (y : T) : (n : T) * y = (n : OB) • y := by rw [Algebra.smul_def, map_natCast]
  apply hunit.mul_left_cancel
  rw [hsmul, ← map_smul, ← hsmul, Ring.mul_inverse_cancel_left _ _ hunit,
    Ring.mul_inverse_cancel_left _ _ hunit]

private def taylorOperator (t : FrameTaylor f) (i : Fin d) (r : ℕ) : Module.End OB R :=
  ((PowerSeries.coeff r).restrictScalars OB).comp (t.lift i).toLinearMap

private def weightedTaylor (t : FrameTaylor f) (i : Fin d) (b : OB) (n r : ℕ) : Module.End OB R :=
  (algebraMap OB R b * f (MvPolynomial.X i) ^ n) • taylorOperator t i r

private theorem weightedTaylor_commute (t : FrameTaylor f) {i j : Fin d} (hij : i ≠ j)
    (b b' : OB) (n n' r r' : ℕ) :
    Commute (weightedTaylor t i b n r) (weightedTaylor t j b' n' r') := by
  apply LinearMap.ext
  intro a
  simp only [mul_apply_eq_comp, weightedTaylor, LinearMap.smul_apply, smul_eq_mul,
    taylorOperator, LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply]
  rw [taylor_coeff_mul_weight t hij, taylor_coeff_mul_weight t hij.symm, taylor_coeff_commute t i j]
  ring

private theorem weightedTaylor_mul_first (t : FrameTaylor f) (i : Fin d) (b : OB) (n r : ℕ) :
    weightedTaylor t i b n r * taylorOperator t i 1 =
      ((r+1 : ℕ) : OB) • weightedTaylor t i b n (r+1) := by
  ext a
  simp only [mul_apply_eq_comp, weightedTaylor, LinearMap.smul_apply, smul_eq_mul,
    taylorOperator, LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
    taylor_first_then_coeff, Module.algebraMap_end_apply, Algebra.smul_def, Nat.cast_add, Nat.cast_one]
  rw [map_add, map_one, map_natCast]
  ring

private def rationalWeighted (t : FrameTaylor f) (i : Fin d) (b : OB) (n r : ℕ) : Module.End OB T :=
  localizedEnd (weightedTaylor t i b n r)

private theorem rationalWeighted_commute (t : FrameTaylor f) {i j : Fin d} (hij : i ≠ j)
    (b b' : OB) (n n' r r' : ℕ) :
    Commute (rationalWeighted t i b n r) (rationalWeighted t j b' n' r') := by
  change localizedEnd _ * localizedEnd _ = localizedEnd _ * localizedEnd _
  rw [← localizedEnd_mul, ← localizedEnd_mul, weightedTaylor_commute t hij b b' n n' r r']

/-- Paper: Complete (III.4.1.2.2), p. 305. Coefficient of the directional
gauge in the parameter, using localized integral Taylor operators. -/
private def gaugeCoefficient (t : FrameTaylor f) (i : Fin d) (j : ℕ) : Module.End OB T :=
  ∑ r ∈ Finset.Icc 1 (j + 1),
    Ring.inverse (r : T) • rationalWeighted t i (M.newtonCoeff j r) (r-1) (r-1)

private def rationalDerivativeCoefficient (t : FrameTaylor f) (i : Fin d) (j : ℕ) : Module.End OB T :=
  ∑ r ∈ Finset.Icc 1 (j + 1), rationalWeighted t i (M.newtonCoeff j r) (r-1) r

/-- Paper: Complete (III.4.1.2.2), p. 305. The directional gauge acting
by convolution on rational-coefficient series. -/
private def gaugeOperator (t : FrameTaylor f) (i : Fin d) :
    Module.End (PowerSeries OB) (PowerSeries T) :=
  seriesConvolution (gaugeCoefficient M t i)

private def ordinaryCoefficient (t : FrameTaylor f) (i : Fin d) : Module.End OB T :=
  localizedEnd (taylorOperator t i 1)

private def ordinaryDirection (t : FrameTaylor f) (i : Fin d) :
    Module.End (PowerSeries OB) (PowerSeries T) :=
  seriesConvolution (fun j ↦ if j = 0 then ordinaryCoefficient t i else 0)

private def rationalDerivative (t : FrameTaylor f) (i : Fin d) :
    Module.End (PowerSeries OB) (PowerSeries T) :=
  seriesConvolution (rationalDerivativeCoefficient M t i)

private theorem coeff_ordinaryDirection (t : FrameTaylor f) (i : Fin d)
    (a : PowerSeries T) (k : ℕ) :
    PowerSeries.coeff k (ordinaryDirection t i a) = ordinaryCoefficient t i (PowerSeries.coeff k a) := by
  rw [ordinaryDirection, coeff_seriesConvolution, Finset.sum_eq_single 0]
  · simp only [ite_true, Nat.sub_zero]
  · intro j _ hj
    rw [ite_eq_right hj, LinearMap.zero_apply]
  · simp only [Finset.mem_range, Nat.zero_lt_succ, not_true_eq_false, false_implies]

private theorem newton_zero_one : M.newtonCoeff 0 1 = 1 := by
  obtain ⟨_, _, _, hNewton⟩ := M.newtonInterpolation 0
  have h := (hNewton 1).2
  rw [PowerSeries.coeff_zero_eq_constantCoeff, (M.scalarQuotient_spec _).2] at h
  simpa only [Nat.cast_one, map_one, Finset.Icc_self, Finset.sum_singleton,
    Nat.choose_self, mul_one] using h.symm

private theorem gaugeCoefficient_zero (t : FrameTaylor f) (i : Fin d) :
    gaugeCoefficient M t i 0 = LinearMap.id := by
  have hw : weightedTaylor t i 1 0 0 = LinearMap.id := by
    ext a
    simp only [weightedTaylor, map_one, pow_zero, mul_one, one_smul, taylorOperator,
      LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
      PowerSeries.coeff_zero_eq_constantCoeff, t.origin, LinearMap.id_apply]
  rw [gaugeCoefficient, Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, newton_zero_one M,
    Nat.cast_one, Ring.inverse_one, one_smul, Nat.sub_self, rationalWeighted, hw]
  exact localizedEnd_one

private theorem gaugeCoefficient_mul_ordinary (t : FrameTaylor f) (i : Fin d) (k : ℕ) (a : T) :
    gaugeCoefficient M t i k (ordinaryCoefficient t i a) = rationalDerivativeCoefficient M t i k a := by
  simp only [gaugeCoefficient, rationalDerivativeCoefficient, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
  have hw : rationalWeighted t i (M.newtonCoeff k r) (r-1) (r-1) * ordinaryCoefficient t i =
      (r : OB) • rationalWeighted t i (M.newtonCoeff k r) (r-1) r := by
    change localizedEnd _ * localizedEnd _ = _ • localizedEnd _
    rw [← localizedEnd_mul, weightedTaylor_mul_first, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr'),
      map_smul]
  have hval := LinearMap.congr_fun hw a
  rw [mul_apply_eq_comp, LinearMap.smul_apply] at hval
  rw [hval, Algebra.smul_def, map_natCast, Ring.inverse_mul_cancel_left _ _ (rational_nat_isUnit hr')]

private theorem gaugeOperator_mul_ordinary (t : FrameTaylor f) (i : Fin d) (a : PowerSeries T) :
    gaugeOperator M t i (ordinaryDirection t i a) = rationalDerivative M t i a := by
  apply PowerSeries.ext
  intro k
  rw [gaugeOperator, rationalDerivative, coeff_seriesConvolution, coeff_seriesConvolution]
  simp only [coeff_ordinaryDirection, gaugeCoefficient_mul_ordinary]

private theorem ordinaryCoefficient_eq (t : FrameTaylor f) (i : Fin d) :
    ordinaryCoefficient t i = rationalWeighted t i 1 0 1 := by
  change localizedEnd _ = localizedEnd _
  congr 1
  simp only [weightedTaylor, map_one, pow_zero, mul_one, one_smul]

private theorem gaugeCoefficient_commute (t : FrameTaylor f)
    {i j : Fin d} (hij : i ≠ j) (p q : ℕ) (a : T) :
    gaugeCoefficient M t i p (gaugeCoefficient M t j q a) =
      gaugeCoefficient M t j q (gaugeCoefficient M t i p a) := by
  simp only [gaugeCoefficient, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  have hr' : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
  have hs' : s ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
  rw [map_nat_inverse _ _ hs', map_nat_inverse _ _ hr']
  have he := LinearMap.congr_fun (rationalWeighted_commute t hij
    (M.newtonCoeff p r) (M.newtonCoeff q s) (r-1) (s-1) (r-1) (s-1)) a
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at he
  rw [he]
  ring

private theorem ordinaryCoefficient_commute_gauge (t : FrameTaylor f)
    {i j : Fin d} (hij : i ≠ j) (q : ℕ) (a : T) :
    ordinaryCoefficient t i (gaugeCoefficient M t j q a) =
      gaugeCoefficient M t j q (ordinaryCoefficient t i a) := by
  simp only [ordinaryCoefficient_eq, gaugeCoefficient, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
  rw [map_nat_inverse _ _ hr']
  have he := LinearMap.congr_fun (rationalWeighted_commute t hij
    1 (M.newtonCoeff q r) 0 (r-1) 1 (r-1)) a
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at he
  rw [he]

private theorem gaugeOperator_commute (t : FrameTaylor f) {i j : Fin d} (hij : i ≠ j) :
    Commute (gaugeOperator M t i) (gaugeOperator M t j) := by
  apply LinearMap.ext
  intro a
  apply PowerSeries.ext
  intro k
  simp only [mul_apply_eq_comp, gaugeOperator, coeff_seriesConvolution, map_sum]
  rw [convolution_sum_swap]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [tsub_right_comm, gaugeCoefficient_commute M t hij]

private theorem ordinaryDirection_commute_gauge (t : FrameTaylor f) {i j : Fin d} (hij : i ≠ j) :
    Commute (ordinaryDirection t i) (gaugeOperator M t j) := by
  apply LinearMap.ext
  intro a
  apply PowerSeries.ext
  intro k
  simp only [mul_apply_eq_comp, coeff_ordinaryDirection, gaugeOperator,
    coeff_seriesConvolution, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ ordinaryCoefficient_commute_gauge M t hij r _

private theorem seriesConvolution_bijective {A U : Type*} [CommRing A] [CommRing U] [Algebra A U]
    (L : ℕ → U →ₗ[A] U) (h0 : L 0 = LinearMap.id) :
    Function.Bijective (seriesConvolution L) := by
  constructor
  · intro a b hab
    apply PowerSeries.ext
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have he := congrArg (PowerSeries.coeff n) hab
      simp only [coeff_seriesConvolution, Finset.sum_range_succ', h0, Nat.sub_zero, LinearMap.id_apply] at he
      have hs :
          (∑ k ∈ Finset.range n, L (k+1) (PowerSeries.coeff (n-(k+1)) a)) =
          ∑ k ∈ Finset.range n, L (k+1) (PowerSeries.coeff (n-(k+1)) b) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ih _ (by have := Finset.mem_range.mp hk; omega)]
      rw [hs] at he
      exact add_left_cancel he
  · intro y
    let b : ℕ → U := fun n ↦ Nat.strongRecOn n (fun n rec ↦
      PowerSeries.coeff n y - ∑ j : Fin n, L (j.val+1)
        (rec (n-(j.val+1)) (by have := j.isLt; omega)))
    have hb (n : ℕ) : b n = PowerSeries.coeff n y -
        ∑ j : Fin n, L (j.val + 1) (b (n-(j.val+1))) := by
      dsimp only [b]
      conv_lhs => rw [Nat.strongRecOn_eq]
    refine ⟨PowerSeries.mk b, PowerSeries.ext fun n ↦ ?_⟩
    rw [coeff_seriesConvolution, Finset.sum_range_succ', h0, Nat.sub_zero, LinearMap.id_apply]
    simp only [PowerSeries.coeff_mk]
    rw [← Fin.sum_univ_eq_sum_range, hb n]
    abel

private theorem gaugeOperator_isUnit (t : FrameTaylor f) (i : Fin d) :
    IsUnit (gaugeOperator M t i) := (Module.End.isUnit_iff _).mpr
  (seriesConvolution_bijective _ (gaugeCoefficient_zero M t i))

private theorem gaugePairwise (t : FrameTaylor f) (s : Finset (Fin d)) :
    (↑s : Set (Fin d)).Pairwise (Function.onFun Commute (gaugeOperator M t)) := by
  intro i _ j _ hij
  exact gaugeOperator_commute M t hij

private def gaugeOn (t : FrameTaylor f) (s : Finset (Fin d)) :
    Module.End (PowerSeries OB) (PowerSeries T) :=
  s.noncommProd (gaugeOperator M t) (gaugePairwise M t s)

private theorem gaugeOn_insert (t : FrameTaylor f) (s : Finset (Fin d)) {i : Fin d}
    (hi : i ∉ s) :
    gaugeOn M t (insert i s) = gaugeOperator M t i * gaugeOn M t s := by
  exact Finset.noncommProd_insert_of_notMem s i (gaugeOperator M t) (gaugePairwise M t _) hi

private theorem gaugeOn_isUnit (t : FrameTaylor f) (s : Finset (Fin d)) :
    IsUnit (gaugeOn M t s) := by
  induction s using Finset.induction_on with
  | empty =>
    change IsUnit ((∅ : Finset (Fin d)).noncommProd (gaugeOperator M t) (gaugePairwise M t _))
    rw [Finset.noncommProd_empty]
    exact isUnit_one
  | insert i s hi ih =>
    rw [gaugeOn_insert M t s hi]
    exact (gaugeOperator_isUnit M t i).mul ih

private theorem ordinaryDirection_commute_gaugeOn (t : FrameTaylor f) (s : Finset (Fin d))
    {i : Fin d} (hi : i ∉ s) :
    Commute (ordinaryDirection t i) (gaugeOn M t s) := by
  induction s using Finset.induction_on with
  | empty =>
    change Commute _ ((∅ : Finset (Fin d)).noncommProd (gaugeOperator M t) (gaugePairwise M t _))
    rw [Finset.noncommProd_empty]
    exact Commute.one_right _
  | insert j s hj ih =>
    rw [Finset.mem_insert, not_or] at hi
    rw [gaugeOn_insert M t s hj]
    exact (ordinaryDirection_commute_gauge M t hi.1).mul_right (ih hi.2)

private theorem gaugeOperator_constantCoeff (t : FrameTaylor f) (i : Fin d) (a : PowerSeries T) :
    PowerSeries.constantCoeff (gaugeOperator M t i a) = PowerSeries.constantCoeff a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, gaugeOperator, coeff_seriesConvolution]
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, gaugeCoefficient_zero,
    LinearMap.id_apply]

private theorem gaugeOn_constantCoeff (t : FrameTaylor f) (s : Finset (Fin d)) (a : PowerSeries T) :
    PowerSeries.constantCoeff (gaugeOn M t s a) = PowerSeries.constantCoeff a := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih =>
    rw [gaugeOn_insert M t s hj, mul_apply_eq_comp, gaugeOperator_constantCoeff, ih]

private def coords {k d : ℕ} (I : Fin k ↪o Fin d) : Finset (Fin d) := Finset.univ.image I

private theorem coords_delete {k d : ℕ} (I : Fin (k+1) ↪o Fin d) (j : Fin (k+1)) :
    coords (j.succAboveOrderEmb.trans I) = (coords I).erase (I j) := by
  ext x
  simp only [coords, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨fun he ↦ Fin.succAbove_ne j i (I.injective he), ⟨j.succAbove i,rfl⟩⟩
  · rintro ⟨hne, i, rfl⟩
    have hi : i ≠ j := fun he ↦ hne (congrArg I he)
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hi
    exact ⟨l, congrArg I hl⟩

/-- Paper: Complete (III.4.1.2.2), p. 305. On a framed exterior summand,
the gauge is the product over the coordinates that occur in that summand. -/
private def gaugeDegree (t : FrameTaylor f) (k : ℕ) :
    Module.End (PowerSeries OB) ((Fin k ↪o Fin d) → PowerSeries T) :=
  LinearMap.pi fun I ↦ (gaugeOn M t (coords I)).comp (LinearMap.proj I)

private def rationalTermDifferential (t : FrameTaylor f) (k : ℕ) :
    ((Fin k ↪o Fin d) → PowerSeries T) →ₗ[PowerSeries OB] ((Fin (k+1) ↪o Fin d) → PowerSeries T) :=
  LinearMap.pi fun I ↦ ∑ j : Fin (k+1), ((-1 : ℤ) ^ j.val) •
      ((rationalDerivative M t (I j)).comp (LinearMap.proj (j.succAboveOrderEmb.trans I)))

private def ordinaryTermDifferential (t : FrameTaylor f) (k : ℕ) :
    ((Fin k ↪o Fin d) → PowerSeries T) →ₗ[PowerSeries OB] ((Fin (k+1) ↪o Fin d) → PowerSeries T) :=
  LinearMap.pi fun I ↦ ∑ j : Fin (k+1), ((-1 : ℤ) ^ j.val) •
      ((ordinaryDirection t (I j)).comp (LinearMap.proj (j.succAboveOrderEmb.trans I)))

private theorem gaugeDegree_bijective (t : FrameTaylor f) (k : ℕ) :
    Function.Bijective (gaugeDegree M t k) := by
  constructor
  · intro a b he
    funext I
    exact ((Module.End.isUnit_iff _).mp (gaugeOn_isUnit M t (coords I))).injective (congrFun he I)
  · intro b
    choose a ha using fun I ↦ ((Module.End.isUnit_iff _).mp (gaugeOn_isUnit M t (coords I))).surjective (b I)
    exact ⟨a, funext ha⟩

private theorem gaugeDegree_constantCoeff (t : FrameTaylor f) (k : ℕ)
    (a : (Fin k ↪o Fin d) → PowerSeries T) (I : Fin k ↪o Fin d) :
    PowerSeries.constantCoeff (gaugeDegree M t k a I) = PowerSeries.constantCoeff (a I) :=
  gaugeOn_constantCoeff M t (coords I) (a I)

/-- Paper: Complete (III.4.1.2.2), p. 305. The degreewise gauge intertwines
the ordinary differential and the rational formal-group differential. -/
private theorem gaugeDegree_comm (t : FrameTaylor f) (k : ℕ) :
    (rationalTermDifferential M t k).comp (gaugeDegree M t k) =
      (gaugeDegree M t (k+1)).comp (ordinaryTermDifferential t k) := by
  apply LinearMap.ext
  intro a
  funext I
  simp only [rationalTermDifferential, gaugeDegree, ordinaryTermDifferential,
    LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun z ↦ (-1 : ℤ)^j.val • z) ?_
  let A := gaugeOn M t (coords (j.succAboveOrderEmb.trans I))
  let v := a (j.succAboveOrderEmb.trans I)
  have hi : I j ∈ coords I := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hdel : I j ∉ coords (j.succAboveOrderEmb.trans I) := by
    rw [coords_delete]
    exact Finset.notMem_erase _ _
  have hinsert : insert (I j) (coords (j.succAboveOrderEmb.trans I)) = coords I := by
    rw [coords_delete, Finset.insert_erase hi]
  rw [← hinsert, gaugeOn_insert M t _ hdel, mul_apply_eq_comp]
  change rationalDerivative M t (I j) (A v) =
    gaugeOperator M t (I j) (A (ordinaryDirection t (I j) v))
  rw [← gaugeOperator_mul_ordinary]
  congr 1
  exact LinearMap.congr_fun (ordinaryDirection_commute_gaugeOn M t _ hdel) v

private theorem rationalDerivative_map (t : FrameTaylor f) (i : Fin d) (a : PowerSeries R) :
    rationalDerivative M t i (PowerSeries.map (algebraMap R T) a) =
      PowerSeries.map (algebraMap R T) (M.framedDirection t i a) := by
  apply PowerSeries.ext
  intro k
  simp only [rationalDerivative, coeff_seriesConvolution, rationalDerivativeCoefficient,
    LinearMap.sum_apply, PowerSeries.coeff_map, rationalWeighted, localizedEnd_apply,
    weightedTaylor, LinearMap.smul_apply, smul_eq_mul, taylorOperator, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, IntegralModel.framedDirection,
    PowerSeries.coeff_mk, map_sum]

private theorem rationalTermDifferential_map (t : FrameTaylor f) (k : ℕ)
    (a : (Fin k ↪o Fin d) → PowerSeries R) :
    rationalTermDifferential M t k (seriesToRational (B := OB) a) =
      seriesToRational (B := OB) (M.framedDifferential t k a) := by
  funext I
  simp only [rationalTermDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, seriesToRational_apply]
  simp only [rationalDerivative_map, IntegralModel.framedDifferential, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    (M.exists_framedLinear t).choose_spec, map_sum, map_zsmul]

private theorem rationalTermEquiv_comm (t : FrameTaylor f)
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) (k : ℕ) :
    let Q := parameterRationalModules (PowerSeries OB) PowerSeries.X
    let W := M.framedComplex t
    (rationalSeriesEquiv (B := OB) (ι := Fin (k+1) ↪o Fin d) hR).toLinearMap.comp (Q.map (W.d k (k+1))).hom =
      (rationalTermDifferential M t k).comp (rationalSeriesEquiv (B := OB) (ι := Fin k ↪o Fin d) hR).toLinearMap := by
  let Q := parameterRationalModules (PowerSeries OB) PowerSeries.X
  let X := ModuleCat.of (PowerSeries OB) ((Fin k ↪o Fin d) → PowerSeries R)
  let Y := ModuleCat.of (PowerSeries OB) ((Fin (k+1) ↪o Fin d) → PowerSeries R)
  let Z := ModuleCat.of (PowerSeries OB) ((Fin (k+1) ↪o Fin d) → PowerSeries T)
  let η := parameterRationalUnit (PowerSeries OB) PowerSeries.X
  let e := rationalSeriesEquiv (B := OB) (ι := Fin k ↪o Fin d) hR
  let e' := rationalSeriesEquiv (B := OB) (ι := Fin (k+1) ↪o Fin d) hR
  let D : X ⟶ Y := ModuleCat.ofHom (M.framedDifferential t k)
  let D' : (ModuleCat.of (PowerSeries OB) ((Fin k ↪o Fin d) → PowerSeries T)) ⟶ Z :=
    ModuleCat.ofHom (rationalTermDifferential M t k)
  let a : Q.obj X ⟶ Z := Q.map D ≫ e'.toModuleIso.hom
  let b : Q.obj X ⟶ Z := e.toModuleIso.hom ≫ D'
  have hc : IsAdicComplete (Ideal.span {PowerSeries.X (R := OB)}) Z :=
    rationalSeries_complete
  have he : a = b := by
    have := hc.toIsHausdorff
    apply rationalCompletion_ext PowerSeries.X rationalSeries_units
    change η.app X ≫ Q.map D ≫ e'.toModuleIso.hom = η.app X ≫ e.toModuleIso.hom ≫ D'
    rw [← Category.assoc, ← η.naturality D, Functor.id_map]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change e' ((η.app Y) (D x)) = D' (e ((η.app X) x))
    rw [rationalSeriesEquiv_unit, rationalSeriesEquiv_unit]
    exact (rationalTermDifferential_map M t k x).symm
  have hd : (M.framedComplex t).d k (k+1) = D :=
    CochainComplex.of_d (fun n ↦ ModuleCat.of _ ((Fin n ↪o Fin d) → PowerSeries R))
      (fun n ↦ ModuleCat.ofHom (M.framedDifferential t n)) k
  dsimp only
  rw [hd]
  exact congrArg ModuleCat.Hom.hom he

private def coeffFamilyUnit (j : Type) : (j → R) →ₗ[OB] (j → T) :=
  LinearMap.pi fun i ↦ (φ).comp (LinearMap.proj i)

private instance coeffFamilyLocalized (j : Type) [Finite j] :
    IsLocalizedModule (integerDenominators OB) (coeffFamilyUnit (H := H) (R := R) j) :=
  IsLocalizedModule.pi _ (fun _ : j ↦ φ)

private def ordinaryCoeffDiff (t : FrameTaylor f) (k : ℕ) :
    ((Fin k ↪o Fin d) → R) →ₗ[OB] ((Fin (k+1) ↪o Fin d) → R) :=
  LinearMap.pi fun I ↦ ∑ j : Fin (k+1), ((-1 : ℤ)^j.val) •
    ((taylorOperator t (I j) 1).comp (LinearMap.proj (j.succAboveOrderEmb.trans I)))

private def rationalCoeffDiff (t : FrameTaylor f) (k : ℕ) :
    ((Fin k ↪o Fin d) → T) →ₗ[OB] ((Fin (k+1) ↪o Fin d) → T) :=
  LinearMap.pi fun I ↦ ∑ j : Fin (k+1), ((-1 : ℤ)^j.val) •
    ((ordinaryCoefficient t (I j)).comp (LinearMap.proj (j.succAboveOrderEmb.trans I)))

private theorem ordinaryCoeffDiff_map (t : FrameTaylor f) (k : ℕ) (a : (Fin k ↪o Fin d) → R) :
    rationalCoeffDiff t k (coeffFamilyUnit (H := H) (R := R) (Fin k ↪o Fin d) a) =
      coeffFamilyUnit (H := H) (R := R) (Fin (k+1) ↪o Fin d) (ordinaryCoeffDiff t k a) := by
  funext I
  simp only [rationalCoeffDiff, ordinaryCoeffDiff, coeffFamilyUnit, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    ordinaryCoefficient, LinearMap.restrictScalars_apply, Algebra.linearMap_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((-1 : ℤ)^j.val) • localizedEnd (taylorOperator t (I j) 1)
      (algebraMap R T (a (j.succAboveOrderEmb.trans I))) = _
  rw [localizedEnd_apply]

private theorem ordinaryTermDiff_seriesFamily (t : FrameTaylor f) (k : ℕ) :
    ordinaryTermDifferential t k = seriesFamilyMap (rationalCoeffDiff t k) := by
  apply LinearMap.ext
  intro a
  funext I
  apply PowerSeries.ext
  intro n
  simp only [ordinaryTermDifferential, rationalCoeffDiff, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul,
    coeff_ordinaryDirection, seriesFamilyMap_coeff]
  exact Finset.sum_congr rfl fun j _ ↦ rfl

private theorem ordinaryCoeffDiff_constant (t : FrameTaylor f) (k : ℕ) (a : (Fin k ↪o Fin d) → PowerSeries R) :
    (fun I ↦ PowerSeries.constantCoeff (M.framedDifferential t k a I)) =
      ordinaryCoeffDiff t k (fun I ↦ PowerSeries.constantCoeff (a I)) := by
  funext I
  simp only [ordinaryCoeffDiff, IntegralModel.framedDifferential, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_sum, map_zsmul, (M.exists_framedLinear t).choose_spec]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun z ↦ ((-1 : ℤ)^j.val) • z) ?_
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff, IntegralModel.framedDirection,
    PowerSeries.coeff_mk, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
    Finset.Icc_self, newton_zero_one M, map_one, pow_zero, one_mul, taylorOperator,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply]

private theorem constFamilyReduction_comm (t : FrameTaylor f) (k : ℕ) :
    let q := PowerSeries.constantCoeff (R := OB)
    let E := ModuleCat.extendScalars.{u,u,u} q
    let K := M.framedComplex t
    E.map (K.d k (k+1)) ≫ constFamilyReduction (B := OB) (R := R) (ι := Fin (k+1) ↪o Fin d) =
      constFamilyReduction (B := OB) (R := R) (ι := Fin k ↪o Fin d) ≫ ModuleCat.ofHom (ordinaryCoeffDiff t k) := by
  let q := PowerSeries.constantCoeff (R := OB)
  let E := ModuleCat.extendScalars.{u,u,u} q
  let K := M.framedComplex t
  let : Algebra (PowerSeries OB) OB := q.toAlgebra
  have hq : Function.Surjective (algebraMap (PowerSeries OB) OB) :=
    fun x ↦ ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  have hd : K.d k (k+1) = ModuleCat.ofHom (M.framedDifferential t k) :=
    CochainComplex.of_d (fun n ↦ ModuleCat.of _ ((Fin n ↪o Fin d) → PowerSeries R))
      (fun n ↦ ModuleCat.ofHom (M.framedDifferential t n)) k
  dsimp only
  rw [hd]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let A := (Fin k ↪o Fin d) → PowerSeries R
  let : Module (PowerSeries OB) A := inferInstance
  obtain ⟨a, ha⟩ := TensorProduct.mk_surjective (PowerSeries OB) A OB hq (show OB ⊗[PowerSeries OB] A from x)
  have hx : (1 : OB) ⊗ₜ[PowerSeries OB] a = x := ha
  rw [← hx]
  change constFamilyReduction (B := OB) ((1 : OB) ⊗ₜ[PowerSeries OB] (M.framedDifferential t k a)) =
    ordinaryCoeffDiff t k (constFamilyReduction (B := OB) ((1 : OB) ⊗ₜ[PowerSeries OB] a))
  rw [constFamilyReduction_unit, constFamilyReduction_unit]
  exact ordinaryCoeffDiff_constant M t k a

private def gaugeDegreeEquiv (t : FrameTaylor f) (k : ℕ) :
    ((Fin k ↪o Fin d) → PowerSeries T) ≃ₗ[PowerSeries OB] ((Fin k ↪o Fin d) → PowerSeries T) :=
  LinearEquiv.ofBijective (gaugeDegree M t k) (gaugeDegree_bijective M t k)

private def gaugeCoordinates (t : FrameTaylor f)
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) (k : ℕ) :
    (parameterRationalModules (PowerSeries OB) PowerSeries.X).obj ((M.framedComplex t).X k) ≃ₗ[PowerSeries OB]
      ((Fin k ↪o Fin d) → PowerSeries T) :=
  (rationalSeriesEquiv (B := OB) (ι := Fin k ↪o Fin d) hR).trans (gaugeDegreeEquiv M t k).symm

private theorem gaugeCoordinates_comm (t : FrameTaylor f)
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) (k : ℕ) :
    let Q := parameterRationalModules (PowerSeries OB) PowerSeries.X
    let K := M.framedComplex t
    (gaugeCoordinates M t hR (k+1)).toLinearMap.comp (Q.map (K.d k (k+1))).hom =
      (ordinaryTermDifferential t k).comp (gaugeCoordinates M t hR k).toLinearMap := by
  dsimp only
  apply LinearMap.ext
  intro x
  let Q := parameterRationalModules (PowerSeries OB) PowerSeries.X
  let K := M.framedComplex t
  let a := (Q.map (K.d k (k+1))).hom x
  let b := gaugeCoordinates M t hR k x
  let G := gaugeDegreeEquiv M t (k+1)
  let e := rationalSeriesEquiv (B := OB) (ι := Fin k ↪o Fin d) hR
  let e' := rationalSeriesEquiv (B := OB) (ι := Fin (k+1) ↪o Fin d) hR
  change G.symm (e' a) = ordinaryTermDifferential t k b
  apply G.injective
  rw [LinearEquiv.apply_symm_apply]
  have hx : e x = gaugeDegree M t k b :=
    (LinearEquiv.apply_symm_apply (gaugeDegreeEquiv M t k) (e x)).symm
  have h1 : e' a = rationalTermDifferential M t k (e x) :=
    LinearMap.congr_fun (rationalTermEquiv_comm M t hR k) x
  have h2 : rationalTermDifferential M t k (gaugeDegree M t k b) =
      G (ordinaryTermDifferential t k b) :=
    LinearMap.congr_fun (gaugeDegree_comm M t k) b
  exact h1.trans ((congrArg (rationalTermDifferential M t k) hx).trans h2)

private theorem gaugeCoordinates_unit_constant (t : FrameTaylor f)
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) (k : ℕ)
    (x : (Fin k ↪o Fin d) → PowerSeries R) (I : Fin k ↪o Fin d) :
    PowerSeries.constantCoeff (gaugeCoordinates M t hR k
      ((parameterRationalUnit (PowerSeries OB) PowerSeries.X).app
        (ModuleCat.of (PowerSeries OB) ((Fin k ↪o Fin d) → PowerSeries R)) x) I) =
      algebraMap R T (PowerSeries.constantCoeff (x I)) := by
  let e := rationalSeriesEquiv (B := OB) (ι := Fin k ↪o Fin d) hR
  let y := e ((parameterRationalUnit (PowerSeries OB) PowerSeries.X).app
        (ModuleCat.of (PowerSeries OB) ((Fin k ↪o Fin d) → PowerSeries R)) x)
  let G := gaugeDegreeEquiv M t k
  change PowerSeries.constantCoeff (G.symm y I) = _
  have he : gaugeDegree M t k (G.symm y) = y := G.apply_symm_apply y
  calc
    _ = PowerSeries.constantCoeff (y I) :=
      (gaugeDegree_constantCoeff M t k (G.symm y) I).symm.trans
        (congrArg (fun w ↦ PowerSeries.constantCoeff (w I)) he)
    _ = _ := by
      dsimp only [y, e]
      rw [rationalSeriesEquiv_unit, seriesToRational_apply, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]

section ComparisonMap
variable {d' : ℕ} {R' : Type u} [CommRing R'] [Algebra (𝓞 H) R']
variable {f' : MvPolynomial (Fin d') (𝓞 H) →ₐ[𝓞 H] R'}
local notation "T'" => Localization (integerDenominators R')
local notation "PS" => PowerSeries (𝓞 H)
local notation "QF" => parameterRationalModules (PowerSeries (𝓞 H)) PowerSeries.X
local notation "EF" => ModuleCat.extendScalars (PowerSeries.constantCoeff (R := 𝓞 H))
local notation "Qℕ" => Functor.mapHomologicalComplex (parameterRationalModules (PowerSeries (𝓞 H)) PowerSeries.X) (ComplexShape.up ℕ)
local notation "Eℕ" => Functor.mapHomologicalComplex (ModuleCat.extendScalars (PowerSeries.constantCoeff (R := 𝓞 H))) (ComplexShape.up ℕ)
variable (t : FrameTaylor f) (t' : FrameTaylor f')
variable (α : ((ModuleCat.extendScalars.{u,u,u} (PowerSeries.constantCoeff (R := 𝓞 H))).mapHomologicalComplex
  (ComplexShape.up ℕ)).obj (M.framedComplex t) ⟶
    ((ModuleCat.extendScalars.{u,u,u} (PowerSeries.constantCoeff (R := 𝓞 H))).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (M.framedComplex t'))

private def alphaCoeff (k : ℕ) :
    ModuleCat.of OB ((Fin k ↪o Fin d) → R) ⟶ ModuleCat.of OB ((Fin k ↪o Fin d') → R') :=
  (constFamilyReductionIso (B := OB) (R := R) (ι := Fin k ↪o Fin d)).inv ≫ α.f k ≫
    (constFamilyReductionIso (B := OB) (R := R') (ι := Fin k ↪o Fin d')).hom

private theorem alphaCoeff_comm (k : ℕ) :
    alphaCoeff M t t' α k ≫ ModuleCat.ofHom (ordinaryCoeffDiff t' k) =
      ModuleCat.ofHom (ordinaryCoeffDiff t k) ≫ alphaCoeff M t t' α (k+1) := by
  let K := M.framedComplex t
  let L := M.framedComplex t'
  let e := constFamilyReductionIso (B := OB) (R := R) (ι := Fin k ↪o Fin d)
  let e' := constFamilyReductionIso (B := OB) (R := R') (ι := Fin k ↪o Fin d')
  let en := constFamilyReductionIso (B := OB) (R := R) (ι := Fin (k+1) ↪o Fin d)
  let en' := constFamilyReductionIso (B := OB) (R := R') (ι := Fin (k+1) ↪o Fin d')
  have h1 : (EF).map (K.d k (k+1)) ≫ en.hom = e.hom ≫ ModuleCat.ofHom (ordinaryCoeffDiff t k) :=
    constFamilyReduction_comm M t k
  have h2 : (EF).map (L.d k (k+1)) ≫ en'.hom = e'.hom ≫ ModuleCat.ofHom (ordinaryCoeffDiff t' k) :=
    constFamilyReduction_comm M t' k
  have hα : α.f k ≫ (EF).map (L.d k (k+1)) =
      (EF).map (K.d k (k+1)) ≫ α.f (k+1) :=
    α.comm k (k+1)
  apply (cancel_epi e.hom).mp
  change e.hom ≫ (e.inv ≫ α.f k ≫ e'.hom) ≫ ModuleCat.ofHom (ordinaryCoeffDiff t' k) =
    e.hom ≫ ModuleCat.ofHom (ordinaryCoeffDiff t k) ≫ en.inv ≫ α.f (k+1) ≫ en'.hom
  erw [← Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, ← h2,
    ← Category.assoc (α.f k), hα, Category.assoc, ← Category.assoc e.hom,
    ← h1, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

private def alphaRationalCoeff (k : ℕ) :
    ((Fin k ↪o Fin d) → T) →ₗ[OB] ((Fin k ↪o Fin d') → T') :=
  IsLocalizedModule.map (integerDenominators OB) (coeffFamilyUnit (H := H) (R := R) (Fin k ↪o Fin d))
    (coeffFamilyUnit (H := H) (R := R') (Fin k ↪o Fin d')) (alphaCoeff M t t' α k).hom

private theorem alphaRationalCoeff_map (k : ℕ) (x : (Fin k ↪o Fin d) → R) :
    alphaRationalCoeff M t t' α k (coeffFamilyUnit (H := H) (R := R) _ x) =
      coeffFamilyUnit (H := H) (R := R') _ ((alphaCoeff M t t' α k).hom x) :=
  IsLocalizedModule.map_apply _ _ _ _ _

private theorem alphaRationalCoeff_comm (k : ℕ) :
    (rationalCoeffDiff t' k).comp (alphaRationalCoeff M t t' α k) =
      (alphaRationalCoeff M t t' α (k+1)).comp (rationalCoeffDiff t k) := by
  apply IsLocalizedModule.linearMap_ext (integerDenominators OB)
    (coeffFamilyUnit (H := H) (R := R) (Fin k ↪o Fin d))
    (coeffFamilyUnit (H := H) (R := R') (Fin (k+1) ↪o Fin d'))
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, alphaRationalCoeff_map, ordinaryCoeffDiff_map]
  exact congrArg (coeffFamilyUnit (H := H) (R := R') _) (congrArg
    (fun m : ModuleCat.of OB ((Fin k ↪o Fin d) → R) ⟶ ModuleCat.of OB ((Fin (k+1) ↪o Fin d') → R') ↦ m x)
    (alphaCoeff_comm M t t' α k))

private theorem alphaSeries_comm (k : ℕ) :
    (ordinaryTermDifferential t' k).comp (seriesFamilyMap (alphaRationalCoeff M t t' α k)) =
      (seriesFamilyMap (alphaRationalCoeff M t t' α (k+1))).comp (ordinaryTermDifferential t k) := by
  rw [ordinaryTermDiff_seriesFamily, ordinaryTermDiff_seriesFamily, seriesFamilyMap_comp,
    seriesFamilyMap_comp, alphaRationalCoeff_comm]

private def rationalComparisonNat
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (hR' : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R' (n : R')) :
    (Qℕ).obj (M.framedComplex t) ⟶ (Qℕ).obj (M.framedComplex t') where
  f k := (gaugeCoordinates M t hR k).toModuleIso.hom ≫
    ModuleCat.ofHom (seriesFamilyMap (alphaRationalCoeff M t t' α k)) ≫
      (gaugeCoordinates M t' hR' k).toModuleIso.inv
  comm' k l hkl := by
    change k+1 = l at hkl
    subst l
    let K := M.framedComplex t
    let L := M.framedComplex t'
    let e := (gaugeCoordinates M t hR k).toModuleIso
    let e' := (gaugeCoordinates M t' hR' k).toModuleIso
    let en := (gaugeCoordinates M t hR (k+1)).toModuleIso
    let en' := (gaugeCoordinates M t' hR' (k+1)).toModuleIso
    let a := ModuleCat.ofHom (seriesFamilyMap (alphaRationalCoeff M t t' α k))
    let an := ModuleCat.ofHom (seriesFamilyMap (alphaRationalCoeff M t t' α (k+1)))
    have hK : (QF).map (K.d k (k+1)) ≫ en.hom =
        e.hom ≫ ModuleCat.ofHom (ordinaryTermDifferential t k) :=
      congrArg ModuleCat.ofHom (gaugeCoordinates_comm M t hR k)
    have hL : (QF).map (L.d k (k+1)) ≫ en'.hom =
        e'.hom ≫ ModuleCat.ofHom (ordinaryTermDifferential t' k) :=
      congrArg ModuleCat.ofHom (gaugeCoordinates_comm M t' hR' k)
    have hA : a ≫ ModuleCat.ofHom (ordinaryTermDifferential t' k) =
        ModuleCat.ofHom (ordinaryTermDifferential t k) ≫ an :=
      congrArg ModuleCat.ofHom (alphaSeries_comm M t t' α k)
    apply (cancel_mono en'.hom).mp
    change (e.hom ≫ a ≫ e'.inv) ≫ (QF).map (L.d k (k+1)) ≫ en'.hom =
      ((QF).map (K.d k (k+1)) ≫ en.hom ≫ an ≫ en'.inv) ≫ en'.hom
    rw [Category.assoc, Category.assoc, hL, Iso.inv_hom_id_assoc,
      Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      hA, ← Category.assoc e.hom, ← hK, Category.assoc]

private theorem rationalComparisonNat_reduction
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (hR' : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R' (n : R')) (k : ℕ) :
    let η := parameterRationalUnit PS PowerSeries.X
    (EF).map (η.app ((M.framedComplex t).X k) ≫ (rationalComparisonNat M t t' α hR hR').f k) =
      α.f k ≫ (EF).map (η.app ((M.framedComplex t').X k)) := by
  let X := ModuleCat.of PS ((Fin k ↪o Fin d) → PowerSeries R)
  let Y := ModuleCat.of PS ((Fin k ↪o Fin d') → PowerSeries R')
  let η := parameterRationalUnit PS PowerSeries.X
  let E := ModuleCat.extendScalars.{u,u,u} (PowerSeries.constantCoeff (R := OB))
  let Q := parameterRationalModules PS PowerSeries.X
  let e : Q.obj X ≅ _ := (gaugeCoordinates M t hR k).toModuleIso
  let e' : Q.obj Y ≅ _ := (gaugeCoordinates M t' hR' k).toModuleIso
  let c := constFamilyReductionIso (B := OB) (R := R) (ι := Fin k ↪o Fin d)
  let c' := constFamilyReductionIso (B := OB) (R := R') (ι := Fin k ↪o Fin d')
  let cQ := constFamilyReductionIso (B := OB) (R := T') (ι := Fin k ↪o Fin d')
  let A := ModuleCat.ofHom (seriesFamilyMap (alphaRationalCoeff M t t' α k))
  let a : Q.obj X ⟶ Q.obj Y := (rationalComparisonNat M t t' α hR hR').f k
  let αk : E.obj X ⟶ E.obj Y := α.f k
  have ha : (η.app X ≫ a) ≫ e'.hom = η.app X ≫ e.hom ≫ A := by
    change (η.app X ≫ e.hom ≫ A ≫ e'.inv) ≫ e'.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change E.map (η.app X ≫ a) = αk ≫ E.map (η.app Y)
  apply (cancel_mono (E.map e'.hom ≫ cQ.hom)).mp
  rw [← Category.assoc, ← Functor.map_comp, ha, Category.assoc αk,
    ← Functor.map_comp_assoc E]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x₀
  let : Algebra PS OB := (PowerSeries.constantCoeff (R := OB)).toAlgebra
  have hq : Function.Surjective (algebraMap PS OB) :=
    fun x ↦ ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  obtain ⟨x,hx⟩ := TensorProduct.mk_surjective PS ((Fin k ↪o Fin d) → PowerSeries R) OB hq
    (show OB ⊗[PS] ((Fin k ↪o Fin d) → PowerSeries R) from x₀)
  obtain ⟨y,hy⟩ := TensorProduct.mk_surjective PS ((Fin k ↪o Fin d') → PowerSeries R') OB hq
    (show OB ⊗[PS] ((Fin k ↪o Fin d') → PowerSeries R') from αk x₀)
  have hx' : ((1 : OB) ⊗ₜ[PS] x : E.obj X) = x₀ := hx
  have hy' : ((1 : OB) ⊗ₜ[PS] y : E.obj Y) = αk x₀ := hy
  have hc : (alphaCoeff M t t' α k).hom (fun i ↦ PowerSeries.constantCoeff (x i)) =
      fun j ↦ PowerSeries.constantCoeff (y j) := by
    have hcomm : c.hom ≫ alphaCoeff M t t' α k = αk ≫ c'.hom := by
      change c.hom ≫ c.inv ≫ αk ≫ c'.hom = _
      rw [Iso.hom_inv_id_assoc]
    have hv := congrArg (fun m : E.obj X ⟶ ModuleCat.of OB ((Fin k ↪o Fin d') → R') ↦ m x₀) hcomm
    have hcx : c.hom x₀ = fun i ↦ PowerSeries.constantCoeff (x i) :=
      (congrArg c.hom hx'.symm).trans (constFamilyReduction_unit (B := OB) x)
    have hcy : c'.hom (αk x₀) = fun i ↦ PowerSeries.constantCoeff (y i) :=
      (congrArg c'.hom hy'.symm).trans (constFamilyReduction_unit (B := OB) y)
    exact (congrArg (alphaCoeff M t t' α k).hom hcx).symm.trans (hv.trans hcy)
  have hxx : cQ.hom (E.map (η.app X ≫ e.hom ≫ A) x₀) =
      fun j ↦ PowerSeries.constantCoeff (A (e.hom (η.app X x)) j) := by
    rw [← hx']
    change cQ.hom ((1 : OB) ⊗ₜ[PS] (A (e.hom (η.app X x)))) = _
    exact constFamilyReduction_unit _
  have hyy : cQ.hom (E.map (η.app Y ≫ e'.hom) (αk x₀)) =
      fun j ↦ PowerSeries.constantCoeff (e'.hom (η.app Y y) j) := by
    rw [← hy']
    change cQ.hom ((1 : OB) ⊗ₜ[PS] (e'.hom (η.app Y y))) = _
    exact constFamilyReduction_unit _
  change cQ.hom (E.map (η.app X ≫ e.hom ≫ A) x₀) =
    cQ.hom (E.map (η.app Y ≫ e'.hom) (αk x₀))
  rw [hxx, hyy]
  funext j
  change PowerSeries.constantCoeff (seriesFamilyMap (alphaRationalCoeff M t t' α k)
    (gaugeCoordinates M t hR k (η.app X x)) j) =
      PowerSeries.constantCoeff (gaugeCoordinates M t' hR' k (η.app Y y) j)
  have hcoe :
      PowerSeries.constantCoeff (seriesFamilyMap (alphaRationalCoeff M t t' α k)
        (gaugeCoordinates M t hR k (η.app X x)) j) =
      alphaRationalCoeff M t t' α k (fun i ↦ PowerSeries.constantCoeff
        (gaugeCoordinates M t hR k (η.app X x) i)) j := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using
      seriesFamilyMap_coeff (alphaRationalCoeff M t t' α k)
        (gaugeCoordinates M t hR k (η.app X x)) j 0
  have hconst : (fun i ↦ PowerSeries.constantCoeff (gaugeCoordinates M t hR k (η.app X x) i)) =
      coeffFamilyUnit (H := H) (R := R) (Fin k ↪o Fin d) (fun i ↦ PowerSeries.constantCoeff (x i)) := by
    funext i
    exact gaugeCoordinates_unit_constant M t hR k x i
  rw [hcoe, hconst, alphaRationalCoeff_map, hc]
  exact (gaugeCoordinates_unit_constant M t' hR' k y j).symm

section IntegerComplex

local notation "embZ" => ComplexShape.embeddingUpNat
variable (αZ :
    ((ModuleCat.extendScalars.{u,u,u} (PowerSeries.constantCoeff (R := 𝓞 H))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((M.framedComplex t).extend ComplexShape.embeddingUpNat) ⟶
    ((ModuleCat.extendScalars.{u,u,u} (PowerSeries.constantCoeff (R := 𝓞 H))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((M.framedComplex t').extend ComplexShape.embeddingUpNat))

/-- Paper: Complete (III.4.1.2.2), p. 305. The rational comparison of framed complexes
is the coefficientwise scalar extension of the prescribed special-fibre map, conjugated
by the products of the directional gauges. Localization of the Taylor operators uses
the integer denominator submonoid, and the comparison takes place after parameter completion. -/
def rationalComparison
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (hR' : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R' (n : R')) :
    arithmeticRational (PowerSeries.X (R := OB)) ((M.framedComplex t).extend embZ) ⟶
      arithmeticRational (PowerSeries.X (R := OB)) ((M.framedComplex t').extend embZ) :=
  extendBetweenMaps (QF) (rationalComparisonNat M t t'
    (unextendBetweenMaps (EF) αZ) hR hR')

/-- Paper: Complete (III.4.1.2.2), p. 305. The rational comparison induced by
conjugation with the characteristic-zero gauge agrees with the specified reduction modulo the parameter. -/
theorem rationalComparison_reduction
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (hR' : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R' (n : R')) :
    let Eℤ := (EF).mapHomologicalComplex (ComplexShape.up ℤ)
    Eℤ.map (arithmeticToRational (PowerSeries.X (R := OB)) ((M.framedComplex t).extend embZ) ≫
      rationalComparison M t t' αZ hR hR') =
      αZ ≫ Eℤ.map (arithmeticToRational (PowerSeries.X (R := OB)) ((M.framedComplex t').extend embZ)) := by
  let E := ModuleCat.extendScalars.{u,u,u} (PowerSeries.constantCoeff (R := OB))
  let Q := parameterRationalModules PS PowerSeries.X
  let K := M.framedComplex t
  let L := M.framedComplex t'
  let η := parameterRationalUnit PS PowerSeries.X
  let αN := unextendBetweenMaps E αZ
  let a := rationalComparisonNat M t t' αN hR hR'
  have hα : extendBetweenMaps E αN = αZ := extend_unextendBetweenMaps E αZ
  dsimp only
  ext i : 1
  change E.map (η.app ((K.extend embZ).X i) ≫ (extendBetweenMaps Q a).f i) =
      αZ.f i ≫ E.map (η.app ((L.extend embZ).X i))
  rw [← hα]
  exact extendReduction_f Q η E a αN (rationalComparisonNat_reduction M t t' αN hR hR') i

section SlotCoefficients

variable {k : ℕ}
local notation "J" => Fin k ↪o Fin d
local notation "J'" => Fin k ↪o Fin d'
local notation "A" => ModuleCat.of PS ((Fin k ↪o Fin d) → PowerSeries R)
local notation "A'" => ModuleCat.of PS ((Fin k ↪o Fin d') → PowerSeries R')
local notation "Y" => ModuleCat.of PS ((Fin k ↪o Fin d) → PowerSeries T)
local notation "Y'" => ModuleCat.of PS ((Fin k ↪o Fin d') → PowerSeries T')
local notation "z" => PowerSeries.X (R := OB)

private theorem localizedSeries_map
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (hR' : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R' (n : R'))
    (L : ((J) → R) →ₗ[OB] ((J') → R')) (L' : ((J) → T) →ₗ[OB] ((J') → T'))
    (he : ∀ x, L' (coeffFamilyUnit (H := H) (R := R) _ x) =
      coeffFamilyUnit (H := H) (R := R') _ (L x)) :
    (QF).map (ModuleCat.ofHom (seriesFamilyMap L)) ≫
      (rationalSeriesEquiv (B := OB) (ι := J') hR').toModuleIso.hom =
    (rationalSeriesEquiv (B := OB) (ι := J) hR).toModuleIso.hom ≫
      ModuleCat.ofHom (seriesFamilyMap L') := by
  let η := parameterRationalUnit PS z
  have hc : IsAdicComplete (Ideal.span {z}) (Y') := rationalSeries_complete
  have := hc.toIsHausdorff
  apply rationalCompletion_ext z rationalSeries_units
  rw [← Category.assoc, ← η.naturality, Functor.id_map]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change rationalSeriesEquiv (B := OB) hR' (η.app (A') (seriesFamilyMap L x)) =
    seriesFamilyMap L' (rationalSeriesEquiv (B := OB) hR (η.app (A) x))
  rw [rationalSeriesEquiv_unit, rationalSeriesEquiv_unit]
  funext i
  apply PowerSeries.ext
  intro n
  simp only [seriesToRational_apply, PowerSeries.coeff_map, seriesFamilyMap_coeff]
  exact congrFun (he (fun i ↦ PowerSeries.coeff n (x i))).symm i

/-- The weighted divided derivative on a specified slot of a basis form,
acting coefficientwise in the formal parameter. -/
def slotTaylor (k : ℕ) (l : Fin k) (j r : ℕ) :
    ModuleCat.of PS ((Fin k ↪o Fin d) → PowerSeries R) ⟶
      ModuleCat.of PS ((Fin k ↪o Fin d) → PowerSeries R) :=
  ModuleCat.ofHom (seriesFamilyMap (LinearMap.pi fun I : Fin k ↪o Fin d ↦
    (weightedTaylor t (I l) (M.newtonCoeff j r) (r-1) (r-1)).comp (LinearMap.proj I)))

theorem slotTaylor_coeff (l : Fin k) (j r : ℕ) (x : (A))
    (I : J) (n : ℕ) :
    PowerSeries.coeff n (slotTaylor M t k l j r x I) =
      (algebraMap OB R (M.newtonCoeff j r) * f (MvPolynomial.X (I l)) ^ (r-1)) *
        PowerSeries.coeff (r-1) (t.lift (I l) (PowerSeries.coeff n (x I))) := by
  rw [slotTaylor, ModuleCat.ofHom_apply, seriesFamilyMap_coeff]
  rfl

private def rationalSlot (W : (J) → Module.End OB T) : (Y) ⟶ (Y) :=
  ModuleCat.ofHom (seriesFamilyMap (LinearMap.pi fun I ↦ (W I).comp (LinearMap.proj I)))

private theorem rationalSlot_coeff (W : (J) → Module.End OB T)
    (x : (Y)) (I : J) (n : ℕ) :
    PowerSeries.coeff n ((rationalSlot W).hom x I) = W I (PowerSeries.coeff n (x I)) := by
  rw [rationalSlot, ModuleCat.hom_ofHom, seriesFamilyMap_coeff]
  rfl

private theorem slotTaylor_map (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (l : Fin k) (j r : ℕ) :
    let e := (rationalSeriesEquiv (B := OB) (ι := J) hR).toModuleIso
    (QF).map (slotTaylor M t k l j r) ≫ e.hom =
      e.hom ≫ rationalSlot (fun I : J ↦
        rationalWeighted t (I l) (M.newtonCoeff j r) (r-1) (r-1)) := by
  dsimp only [slotTaylor, rationalSlot]
  apply localizedSeries_map (H := H) hR hR
  intro x
  funext I
  exact localizedEnd_apply _ (x I)

/-- The weighted Taylor coefficient in a single direction, before the
coefficients of the different basis forms are assembled. -/
def directionTaylor (i : Fin d) (j r : ℕ) :
    ModuleCat.of PS (PowerSeries R) ⟶ ModuleCat.of PS (PowerSeries R) :=
  ModuleCat.ofHom (seriesConvolution fun n ↦
    if n = 0 then weightedTaylor t i (M.newtonCoeff j r) (r-1) (r-1) else 0)

theorem directionTaylor_coeff (i : Fin d) (j r : ℕ) (x : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (directionTaylor M t i j r x) =
      (algebraMap OB R (M.newtonCoeff j r) * f (MvPolynomial.X i) ^ (r-1)) *
        PowerSeries.coeff (r-1) (t.lift i (PowerSeries.coeff n x)) := by
  rw [directionTaylor, ModuleCat.ofHom_apply, coeff_seriesConvolution, Finset.sum_eq_single 0]
  · rw [ite_eq_left rfl, Nat.sub_zero]
    rfl
  · intro m _ hm
    rw [ite_eq_right hm, LinearMap.zero_apply]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.succ_pos n))).elim

theorem slotTaylor_proj (l : Fin k) (j r : ℕ) (I : J) :
    let π : (A) ⟶ ModuleCat.of PS (PowerSeries R) := ModuleCat.ofHom (LinearMap.proj I)
    slotTaylor M t k l j r ≫ π = π ≫ directionTaylor M t (I l) j r := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply PowerSeries.ext
  intro n
  exact (slotTaylor_coeff M t l j r x I n).trans
    (directionTaylor_coeff M t (I l) j r (x I) n).symm

/-- Extend a sequence of coefficient operators by convolution in the
parameter. The codomain still has integral coefficients. -/
def convolutionHom (L : ℕ → Module.End (𝓞 H) R) :
    ModuleCat.of PS (PowerSeries R) ⟶ ModuleCat.of PS (PowerSeries R) :=
  ModuleCat.ofHom (seriesConvolution L)

theorem convolutionHom_coeff (L : ℕ → Module.End (𝓞 H) R) (a : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (convolutionHom L a) =
      ∑ j ∈ Finset.range (k+1), L j (PowerSeries.coeff (k-j) a) :=
  coeff_seriesConvolution L a k

/-- Taking one ordinary derivative before a Taylor coefficient. -/
theorem taylorCoeff_after_first (i : Fin d) (a : R) (n : ℕ) :
    PowerSeries.coeff n (t.lift i (PowerSeries.coeff 1 (t.lift i a))) =
      PowerSeries.coeff (n+1) (t.lift i a) * (n+1) :=
  taylor_first_then_coeff t i a n

private theorem scalar_factorial {D j r : ℕ} (hr : 0 < r) (hd : r.factorial ∣ D ^ j)
    (a : T) :
    (D ^ j / r.factorial) • ((r-1).factorial • a) =
      D ^ j • (Ring.inverse (r : T) * a) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_sub_one, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  have h : D^j / (s+1).factorial * s.factorial * (s+1) = D^j := by
    rw [mul_assoc, mul_comm s.factorial, ← Nat.factorial_succ, Nat.div_mul_cancel hd]
  rw [← mul_assoc, ← Nat.cast_mul, ← mul_assoc]
  congr 1
  conv_rhs => lhs; rw [← h, Nat.cast_mul]
  rw [mul_assoc, Ring.mul_inverse_cancel _ (rational_nat_isUnit (Nat.succ_ne_zero s)),mul_one]

private def gaugeTerm (l : Fin k) (j : ℕ) : (Y) ⟶ (Y) :=
  rationalSlot (fun I : J ↦ gaugeCoefficient M t (I l) j)

private theorem gaugeTerm_clear {D N : ℕ} (hd : Clears N D) (l : Fin k)
    {j : ℕ} (hj : 0 < j) (hj' : j ≤ N) :
    (∑ r ∈ Finset.Icc 1 (j+1), ((D ^ j / r.factorial : ℕ) : PS) • (((r-1).factorial : PS) •
      rationalSlot (fun I : J ↦ rationalWeighted t (I l) (M.newtonCoeff j r) (r-1) (r-1)))) =
    (D : PS) ^ j • gaugeTerm M t l j := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  apply PowerSeries.ext
  intro n
  rw [← Nat.cast_pow]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, Nat.cast_smul_eq_nsmul, map_sum, map_nsmul, gaugeTerm]
  rw [rationalSlot_coeff (H := H) (R := R), gaugeCoefficient, LinearMap.sum_apply,
    nsmul_eq_mul (D^j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hr
  rw [rationalSlot_coeff (H := H) (R := R), LinearMap.smul_apply, smul_eq_mul, ← nsmul_eq_mul (D^j)]
  exact scalar_factorial (R := R) ha ((Nat.factorial_dvd_factorial hb).trans (hd j hj hj')) _

private theorem clearedSlot_map (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    {D N : ℕ} (hd : Clears N D) (l : Fin k) {j : ℕ} (hj : 0 < j) (hj' : j ≤ N) :
    let e := (rationalSeriesEquiv (B := OB) (ι := J) hR).toModuleIso
    (QF).map (clearedSlot D (slotTaylor M t k l) j) ≫ e.hom =
      e.hom ≫ ((D : PS) ^ j • gaugeTerm M t l j) := by
  have := parameterRational_linear z
  dsimp only
  rw [← gaugeTerm_clear M t hd l hj hj', clearedSlot, Functor.map_sum, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Functor.map_smul, Functor.map_smul, Linear.smul_comp, Linear.smul_comp,
    Linear.comp_smul, Linear.comp_smul, slotTaylor_map]

private def gaugeRest (l : Fin k) (m : ℕ) : (Y) ⟶ (Y) :=
  ModuleCat.ofHom (LinearMap.pi fun I : J ↦
    (seriesConvolution (fun j ↦ gaugeCoefficient M t (I l) (j+m))).comp (LinearMap.proj I))

private theorem gaugeRest_coeff (l : Fin k) (m : ℕ) (x : (Y)) (I : J) (n : ℕ) :
    PowerSeries.coeff n (gaugeRest M t l m x I) =
      ∑ j ∈ Finset.range (n+1), gaugeCoefficient M t (I l) (j+m)
        (PowerSeries.coeff (n-j) (x I)) :=
  coeff_seriesConvolution (fun j ↦ gaugeCoefficient M t (I l) (j+m)) (x I) n

private theorem gaugeRest_step (l : Fin k) (m : ℕ) :
    gaugeRest M t l m = gaugeTerm M t l m + z • gaugeRest M t l (m+1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (gaugeRest M t l m x I) =
    PowerSeries.coeff n ((gaugeTerm M t l m).hom x I +
      PowerSeries.map (algebraMap OB T) z * gaugeRest M t l (m+1) x I)
  rw [gaugeRest_coeff, gaugeTerm, map_add, rationalSlot_coeff, PowerSeries.map_X, mul_comm,
    Finset.sum_range_succ', add_comm]
  simp only [zero_add, Nat.sub_zero]
  congr 1
  cases n with
  | zero =>
    rw [Finset.sum_range_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, mul_zero]
  | succ n =>
    rw [← pow_one (PowerSeries.X (R := T)), PowerSeries.coeff_mul_X_pow, gaugeRest_coeff]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.add_right_comm _ 1 m, Nat.add_assoc]

private theorem gaugeTerm_zero (l : Fin k) : gaugeTerm M t l 0 = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n ((gaugeTerm M t l 0).hom x I) = PowerSeries.coeff n (x I)
  rw [gaugeTerm, rationalSlot_coeff, gaugeCoefficient_zero, LinearMap.id_apply]

private theorem gaugeRest_trunc (l : Fin k) (n : ℕ) :
    gaugeRest M t l 0 =
    (𝟙 _ + ∑ j ∈ Finset.range n, z ^ (j+1) • gaugeTerm M t l (j+1)) +
      z ^ (n+1) • gaugeRest M t l (n+1) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one, gaugeRest_step M t l 0, gaugeTerm_zero]
  | succ n ih =>
    rw [ih, gaugeRest_step M t l (n+1), smul_add, ← mul_smul, ← pow_succ,
      Finset.sum_range_succ, ← add_assoc, ← add_assoc]

local notation "eR" => (rationalSeriesEquiv (B := OB) (ι := J) (R := R))

private theorem gaugeTail_map (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    {D N : ℕ} (hd : Clears N D) (l : Fin k) (n : ℕ) (hn : n ≤ N) :
    let e := (eR hR).toModuleIso
    (QF).map (gaugeTail z (D : PS) (clearedSlot D (slotTaylor M t k l)) n) ≫ e.hom =
      e.hom ≫ ((D : PS) ^ n •
        (∑ j ∈ Finset.range n, z ^ (j+1) • gaugeTerm M t l (j+1))) := by
  have := parameterRational_linear z
  dsimp only
  rw [gaugeTail, Functor.map_sum, Preadditive.sum_comp, Finset.smul_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [Functor.map_smul, Functor.map_smul, Linear.smul_comp, Linear.smul_comp,
    clearedSlot_map M t hR hd l (Nat.succ_pos _) (by omega), Linear.comp_smul,
    Linear.comp_smul, Linear.comp_smul, ← mul_smul ((D : PS) ^ _), ← pow_add,
    Nat.sub_add_cancel hj, smul_comm]

private theorem gauge_expands (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    {D N : ℕ} (hd : Clears N D) (l : Fin k) :
    let e := (eR hR).toModuleIso
    Expands (QF) z (D : PS) N (clearedSlot D (slotTaylor M t k l))
      (e.hom ≫ gaugeRest M t l 0 ≫ e.inv) := by
  have := parameterRational_linear z
  intro e n hn
  refine ⟨(D : PS) ^ n • (e.hom ≫ gaugeRest M t l (n+1) ≫ e.inv), ?_⟩
  apply (cancel_mono e.hom).mp
  rw [Preadditive.sub_comp, Linear.smul_comp, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Functor.map_add, Preadditive.add_comp,
    Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp,
    gaugeTail_map M t hR hd l n hn, Linear.smul_comp, Linear.smul_comp, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, gaugeRest_trunc M t l n]
  simp only [Preadditive.comp_add, Category.comp_id, Linear.comp_smul, smul_add]
  rw [add_sub_cancel_left, smul_comm]

private def gaugePartial (s : Finset (Fin k)) : (Y) ≅ (Y) := by
  let g : Module.End PS ((J) → PowerSeries T) := LinearMap.pi fun I ↦
    (gaugeOn M t (s.image I)).comp (LinearMap.proj I)
  have hg : Function.Bijective g := by
    constructor
    · intro a b he
      funext I
      exact ((Module.End.isUnit_iff _).mp
        (gaugeOn_isUnit M t (s.image I))).injective (congrFun he I)
    · intro b
      choose a ha using fun I : J ↦ ((Module.End.isUnit_iff _).mp
        (gaugeOn_isUnit M t (s.image I))).surjective (b I)
      exact ⟨a, funext ha⟩
  exact (LinearEquiv.ofBijective g hg).toModuleIso

private theorem gaugePartial_empty : gaugePartial M t (∅ : Finset (Fin k)) = Iso.refl _ := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  change gaugeOn M t ((∅ : Finset (Fin k)).image I) (x I) = x I
  rw [Finset.image_empty, gaugeOn, Finset.noncommProd_empty]
  rfl

private theorem gaugePartial_insert (s : Finset (Fin k)) (i : Fin k) (hi : i ∉ s) :
    (gaugePartial M t (insert i s)).hom =
      (gaugePartial M t s).hom ≫ gaugeRest M t i 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  change gaugeOn M t ((insert i s).image I) (x I) =
    gaugeOperator M t (I i) (gaugeOn M t (s.image I) (x I))
  have hn : I i ∉ s.image I := by
    intro h
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp h
    exact hi (I.injective hji ▸ hj)
  rw [Finset.image_insert, gaugeOn_insert M t _ hn]
  rfl

private def partialCoordinates (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (s : Finset (Fin k)) : (QF).obj (A) ≅ (QF).obj (A) :=
  let e := (eR hR).toModuleIso
  e ≪≫ gaugePartial M t s ≪≫ e.symm

private theorem partialCoordinates_slots
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) {D N : ℕ} (hd : Clears N D) :
    SlotProduct (QF) z D N (slotTaylor M t k) (partialCoordinates M t hR) := by
  constructor
  · apply Iso.ext
    simp only [partialCoordinates, gaugePartial_empty, Iso.trans_hom, Iso.refl_hom,
      Iso.symm_hom, Category.id_comp, Iso.hom_inv_id]
  intro s i hi
  refine ⟨_,?_,gauge_expands M t hR hd i⟩
  simp only [partialCoordinates, Iso.trans_hom, Iso.symm_hom, gaugePartial_insert M t s i hi,
    Category.assoc, Iso.inv_hom_id_assoc]

private theorem partialCoordinates_inv
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) :
    (partialCoordinates M t hR (Finset.univ : Finset (Fin k))).inv ≫
      (eR hR).toModuleIso.hom = (gaugeCoordinates M t hR k).toModuleIso.hom := by
  simp only [partialCoordinates, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

private theorem partialCoordinates_hom
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) :
    (eR hR).toModuleIso.inv ≫ (partialCoordinates M t hR (Finset.univ : Finset (Fin k))).hom =
      (gaugeCoordinates M t hR k).toModuleIso.inv := by
  simp only [partialCoordinates, Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc]
  rfl

private theorem rationalComparisonNat_formula
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (hR' : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R' (n : R')) (n : ℕ) :
    (rationalComparisonNat M t t' α hR hR').f n =
      (partialCoordinates M t hR (Finset.univ : Finset (Fin n))).inv ≫
      (QF).map (ModuleCat.ofHom (seriesFamilyMap (alphaCoeff M t t' α n).hom)) ≫
      (partialCoordinates M t' hR' (Finset.univ : Finset (Fin n))).hom := by
  have he := localizedSeries_map hR hR' _ _ (alphaRationalCoeff_map M t t' α n)
  have he' := (Iso.eq_comp_inv _).mpr he
  dsimp only [rationalComparisonNat]
  rw [he']
  simp only [Category.assoc, partialCoordinates_hom]
  rw [← Category.assoc (partialCoordinates M t hR
    (Finset.univ : Finset (Fin n))).inv, partialCoordinates_inv]
  rfl

end SlotCoefficients

/-- Paper: Complete (III.4.1.2.2), p. 305. In each nonnegative degree the
comparison is a product of slot gauges around the integral coefficient map.
The numerator of every slot has the given finite Taylor expansion. -/
theorem rationalComparison_presentation
    (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (hR' : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R' (n : R')) (k : ℕ) :
    GaugePresentation (QF) PowerSeries.X
      ((M.framedComplex t).extendXIso embZ (i := k) rfl).hom
      ((M.framedComplex t').extendXIso embZ (i := k) rfl).inv
      (slotTaylor M t k) (slotTaylor M t' k) ((rationalComparison M t t' αZ hR hR').f k) := by
  intro D N hd
  let β := unextendBetweenMaps (EF) αZ
  refine ⟨ModuleCat.ofHom (seriesFamilyMap (alphaCoeff M t t' β k).hom),
    partialCoordinates M t hR,partialCoordinates M t' hR',
    partialCoordinates_slots M t hR hd, partialCoordinates_slots M t' hR' hd, ?_⟩
  rw [rationalComparison, extendBetweenMaps_f, rationalComparisonNat_formula]
  rfl

end IntegerComplex

end ComparisonMap

end RationalGauge
end Masullo.ADIII
