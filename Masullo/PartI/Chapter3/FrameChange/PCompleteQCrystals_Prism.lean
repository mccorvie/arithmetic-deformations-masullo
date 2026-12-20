module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TripleRegular
public import Masullo.AppendixA.Comparisons.ChartPresentationsExact
import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_Prism_Imports

/-! # Prism conditions for the completed mixed tests

Complete, I.3.5.6–7, pp. 110–113. Verify the additional conditions imposed
by the Appendix A site on the mixed tests used for Taylor expansion. -/

noncomputable section
namespace Masullo.ADII.Scholze.PComplete
open CategoryTheory TauCeti TaylorCrystal TaylorCrystal.Relative

section Tor
open StacksDraft.Perfect StacksDraft.TorAmplitude
attribute [local instance] HasDerivedCategory.standard

private theorem regularPerfect (A : Type) [CommRing A] :
    IsPerfect ((DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj (ModuleCat.of A A)) := by
  let P := (HomologicalComplex.single (ModuleCat.{0} A) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of A A)
  have hX (i : ℤ) : Module.Finite A (P.X i) ∧ Module.Projective A (P.X i) := by
    by_cases hi : i = 0
    · subst i
      let e := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of A A)).symm
      exact ⟨Module.Finite.equiv e.toLinearEquiv, Module.Projective.of_equiv e.toLinearEquiv⟩
    · have : Subsingleton (P.X i) := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)
      exact ⟨inferInstance, Module.Projective.of_free⟩
  exact ⟨P, 0, 0, inferInstance, inferInstance, fun i => (hX i).1, fun i => (hX i).2,
    ⟨(DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} A) 0).app _⟩⟩

private theorem quotientPerfect {A : Type} [CommRing A] {x : A} (hx : IsLeftRegular x) :
    IsPerfect ((DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj
      (ModuleCat.of A (A ⧸ Ideal.span {x}))) := by
  let J := Ideal.span {x}
  let u := ModuleCat.ofHom (LinearMap.mul A A x)
  let v := ModuleCat.ofHom (Ideal.Quotient.mkₐ A J).toLinearMap
  let S := ShortComplex.mk u v (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right x z)))
  have hs : S.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S (fun y => ?_) hx Ideal.Quotient.mk_surjective
    rw [show S.g y = Ideal.Quotient.mk J y from rfl, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    exact ⟨fun ⟨t,ht⟩ => ⟨t,ht.symm⟩, fun ⟨t,ht⟩ => ⟨t,ht.symm⟩⟩
  exact (isPerfect_of_distinguished _ hs.singleTriangle_distinguished).1
    (regularPerfect A) (regularPerfect A)

/-- Derived reduction of a regular principal quotient has finite Tor dimension. -/
public theorem quotientTor {A B : Type} [CommRing A] [CommRing B] {x : A}
    (hx : IsLeftRegular x) (f : A →+* B) :
    HasFiniteTorDimensionCanonical B
      ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} f).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj
          (ModuleCat.of A (A ⧸ Ideal.span {x})))) := by
  have h := isPerfect_derivedExtensionScalars.{0,0,0} f _ (quotientPerfect hx)
  obtain ⟨a,b,hab⟩ :=
    ((isPerfect_iff_pseudoCoherent_and_finiteTorDimension.{0,0} _).1.mp h).2
  exact (hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical _ _).mpr
    ⟨a,b,(hasTorAmplitudeCanonical_iff_hasFlatRepresentative _ _ _ _).mpr hab⟩

end Tor

section Regular
open RingTheory.Sequence
open scoped TensorProduct Pointwise
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

private theorem pair_iff {A : Type} [CommRing A] (a b : A) :
    IsWeaklyRegular A [a,b] ↔
      IsLeftRegular a ∧ (∀ z, b * z ∈ Ideal.span {a} → z ∈ Ideal.span {a}) := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top]
  rfl

private theorem pair_congr {A B : Type} [CommRing A] [CommRing B]
    (j : A ≃+* B) (a b : A) (hr : IsWeaklyRegular A [a,b]) :
    IsWeaklyRegular B [j a, j b] := by
  rw [pair_iff] at hr ⊢
  constructor
  · rintro x y h
    obtain ⟨x,rfl⟩ := j.surjective x
    obtain ⟨y,rfl⟩ := j.surjective y
    exact congrArg j (hr.1 (j.injective ((map_mul j a x).trans
      (h.trans (map_mul j a y).symm))))
  · intro z
    obtain ⟨z,rfl⟩ := j.surjective z
    rw [← map_mul, ← Set.image_singleton, ← Ideal.map_span,
      Ideal.apply_mem_of_equiv_iff, Ideal.apply_mem_of_equiv_iff]
    exact hr.2 z

local notation "S" => Polynomial ℤ
local notation "D(" R ")" => S ⊗[ℤ] R
local notation "B(" R ")" => AdicCompletion (Ideal.span {(p : D(R)), algebraMap S D(R) h}) D(R)

/-- Regularity of h,p on the one-frame completion. -/
public theorem chart_regular (C : Chart G p) :
    IsWeaklyRegular C.T.B [C.T.q - 1,(p : C.T.B)] := by
  have : Module.Flat ℤ R := by
    let : Algebra (MvPolynomial (Fin e) ℤ) R := G.x.toRingHom.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin e) ℤ) R := G.etale
    exact Module.Flat.trans ℤ (MvPolynomial (Fin e) ℤ) R
  have : IsNoetherianRing D(R) := sec9h_chart_noetherian G.lift
  have : Module.Flat S B(R) := Module.Flat.trans S D(R) B(R)
  have hr : IsWeaklyRegular B(R) ([h,(p : S)].map (algebraMap S B(R))) :=
    (FramedCompletion.base_regular ⟨p,Fact.out⟩).of_flat
  rw [List.map_cons, List.map_singleton, map_natCast] at hr
  have he : C.ring (algebraMap S B(R) h) = C.T.q - 1 := by
    rw [IsScalarTower.algebraMap_apply S D(R) B(R), ← C.coeff, ← IsScalarTower.algebraMap_apply]
    change C.a (algebraMap S _ (Polynomial.X - 1)) = _
    rw [map_sub, map_one, map_sub, map_one, C.point.first]
  simpa only [he,map_natCast] using pair_congr C.ring _ _ hr

private theorem cancel_mod {A : Type} [CommRing A] {t r : A} (hr : IsWeaklyRegular A [t,r])
    (n : ℕ) (x y : A) (hxy : r*x - t*y ∈ Ideal.span {r,t} ^ (n+1+1)) :
    x ∈ Ideal.span {t} ⊔ Ideal.span {r,t} ^ n := by
  have hm := Ideal.span_pair_pow_add_le_span_pow_pair r t (n+1) 1 hxy
  rw [pow_one, Ideal.mem_span_pair] at hm
  obtain ⟨a,b,he⟩ := hm
  have ht : x - a*r^n ∈ Ideal.span {t} := by
    apply ((pair_iff _ _).mp hr).2
    rw [Ideal.mem_span_singleton]
    refine ⟨y+b, ?_⟩
    rw [pow_succ] at he
    linear_combination -he
  exact Submodule.mem_sup.mpr ⟨_,ht,_,Ideal.mul_mem_left _ a
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert ..)) n),sub_add_cancel _ _⟩

open MvPolynomial

local notation "P(" T ")" => MvPolynomial (Fin d × ℕ) (PDTest.B T)
local notation "L(" T "," c ")" => integral (PDTest.preg T) (PDTest.q T) c
local notation "Q(" T "," c ")" => P(T) ⧸ L(T,c)
local notation "E(" T "," c ")" => AdicCompletion (joint T c) (Q(T,c))

private theorem poly_cancel {A W : Type} [CommRing A] [CommRing W]
    {t r : A} (hr : IsWeaklyRegular A [t,r]) (I : Ideal A) (hI : I = Ideal.span {r,t})
    (J : Ideal W) (f : MvPolynomial (Fin d × ℕ) A →+* W)
    (L : Ideal (MvPolynomial (Fin d × ℕ) A)) (hL : L ≤ RingHom.ker f)
    (hf : I.map (f.comp C) ≤ J)
    (u : MvPolynomial (Fin d × ℕ) A →ₗ[A] MvPolynomial (Fin d × ℕ) A)
    (hs : ∀ x, u x - x ∈ L) (hc : ∀ x ∈ L, u x ∈ I.map C * L)
    (n : ℕ) (x y : MvPolynomial (Fin d × ℕ) A)
    (hxy : C r * x - C t * y ∈ (I ^ (n+1+1)).map C ⊔ L) :
    f x ∈ Ideal.span {f (C t)} ⊔ J ^ n := by
  let m := n+1+1
  have hv := iterate_reduce I L u hc m _ hxy
  rw [map_sub, ← MvPolynomial.algebraMap_eq,
    ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul,
    Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq] at hv
  have he : f ((u ^ m) x) = f x := by
    rw [← sub_eq_zero, ← map_sub]
    exact hL (iterate_sub L u hs _ _)
  have hw : (u ^ m) x ∈ (Ideal.span {t} ⊔ I ^ n).map C := by
    apply mem_map_C_iff.mpr
    intro i
    have hh := mem_map_C_iff.mp hv i
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C_mul, coeff_C_mul, hI] at hh
    rw [hI]
    exact cancel_mod hr n _ _ hh
  have hz := Ideal.mem_map_of_mem f hw
  rw [Ideal.map_map, Ideal.map_sup, Ideal.map_span, Set.image_singleton, RingHom.comp_apply,
    Ideal.map_pow, he] at hz
  exact (sup_le_sup le_rfl (Ideal.pow_right_mono hf n)) hz

private theorem relative_regular {T U : PDTest p} (c : Fin d → T.B)
    (e : E(T,c) ≃+* U.B) (hq : e (base T c T.q) = U.q)
    (hr : IsWeaklyRegular T.B [T.q-1,(p : T.B)]) (hb : DivisionBound (I(T)) (T.q-1)) :
    IsWeaklyRegular U.B [U.q-1,(p : U.B)] ∧ DivisionBound (I(U)) (U.q-1) := by
  let f := e.toRingHom.comp (poly T c)
  have ht : f (C (T.q-1)) = U.q-1 := by
    change e (base T c (T.q - 1)) = _
    rw [map_sub,map_one,map_sub,map_one,hq]
  have hp : f (C (p : T.B)) = (p : U.B) := by rw [map_natCast,map_natCast]
  have hj : (I(T)).map (f.comp C) = I(U) := by
    rw [Ideal.map_span,Set.image_pair,RingHom.comp_apply,hp,RingHom.comp_apply,ht]
  have hj' (n : ℕ) : ((joint T c ^ n).map (algebraMap _ E(T,c))).map e = I(U) ^ n := by
    rw [Ideal.map_pow,map_joint,Ideal.map_pow,Ideal.map_span,Set.image_pair,
      map_natCast,map_sub,map_one,hq]
  have hd : DivisionBound (I(U)) (U.q-1) := by
    obtain ⟨l,hl⟩ := divisionBound_base T c _ hb
    refine ⟨l,fun n x hx => ?_⟩
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [← hj', ← ht, show f (C (T.q-1)) = e (base T c (T.q-1)) from rfl, ← map_mul,
      Ideal.apply_mem_of_equiv_iff, Ideal.map_pow,map_joint] at hx
    rw [← hj',Ideal.apply_mem_of_equiv_iff,Ideal.map_pow,map_joint]
    exact hl _ _ hx
  refine ⟨(pair_iff _ _).mpr ⟨?_,?_⟩,hd⟩
  · have h := regular_base T c _ (isLeftRegular_iff_isRegular.mp ((pair_iff _ _).mp hr).1)
    rw [← ht]
    exact (regular_equiv e h).left
  intro x hx
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hx
  have := U.complete
  rw [← closed_of_divisionBound _ _ hd]
  apply Ideal.mem_iInf.mpr
  intro n
  let m := n+1+1
  have dense (v : U.B) : ∃ z, v - f z ∈ I(U) ^ m := by
    obtain ⟨v,rfl⟩ := e.surjective v
    obtain ⟨z,hz⟩ := dense_poly T c m v
    refine ⟨z,?_⟩
    change e v - e (poly T c z) ∈ _
    rw [← map_sub,← hj',Ideal.apply_mem_of_equiv_iff, Ideal.map_pow,map_joint]
    exact hz
  obtain ⟨a,ha⟩ := dense x
  obtain ⟨b,hb'⟩ := dense y
  have hxy : f (C (p : T.B) * a - C (T.q-1) * b) ∈ I(U) ^ m := by
    rw [map_sub,map_mul,map_mul,hp,ht]
    have h := Ideal.sub_mem _ (Ideal.mul_mem_left _ (U.q-1) hb')
      (Ideal.mul_mem_left _ (p : U.B) ha)
    rwa [mul_sub,mul_sub,hy,sub_sub_sub_cancel_left] at h
  change e (algebraMap Q(T,c) E(T,c) (Ideal.Quotient.mk _ _)) ∈ _ at hxy
  rw [← hj',Ideal.apply_mem_of_equiv_iff,AdicCompletion.algebraMap_mem_map_pow_iff,
    joint, ← Ideal.map_pow, ← Ideal.map_pow, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    show Ideal.comap (Ideal.Quotient.mk (L(T,c))) ⊥ = L(T,c) from Ideal.mk_ker] at hxy
  have hL : L(T,c) ≤ RingHom.ker f := by
    intro z hz
    change e (algebraMap Q(T,c) E(T,c) (Ideal.Quotient.mk _ z)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz,map_zero,map_zero]
  obtain ⟨u,hs,hc⟩ := contract T.preg T.q T.toric c
  have hw := poly_cancel hr _ rfl _ f _ hL hj.le u hs hc n a b hxy
  rw [ht] at hw
  simpa only [sub_add_cancel] using Ideal.add_mem _
    (Ideal.mem_sup_right (Ideal.pow_le_pow_right (show n ≤ m by unfold m; omega) ha)) hw

/-- Regularity of the parameter and its special fibre on a double envelope. -/
public theorem pair_regular (A : MixedTest F G p) :
    IsWeaklyRegular A.test.B [A.test.q-1,(p : A.test.B)] ∧
    DivisionBound (I(A.test)) (A.test.q-1) := by
  obtain ⟨C⟩ := chart_exists (p := p) G
  obtain ⟨f,hf,hfa⟩ := C.exists_map A.right A.endpoints.second A.endpoints.y
  obtain ⟨j,hj⟩ := C.pair_iso A f hf hfa
  have := C.noeth
  have hr := chart_regular C
  apply relative_regular (fun i => C.a (F.lift.t i)) j _ hr
    (divisionBound_noetherian _ _ (isLeftRegular_iff_isRegular.mp ((pair_iff _ _).mp hr).1))
  exact (RingHom.congr_fun hj (MvPolynomial.C C.T.q)).trans
    ((evaluate_coeff _ _ _ _).trans (C.right_q A hfa))

/-- The third toric point preserves the regular sequence as well. -/
public theorem triple_regular (A : MixedTest G H p) (E : MixedTriple F G H p) :
    IsWeaklyRegular E.test.B [E.test.q-1,(p : E.test.B)] := by
  obtain ⟨j,hj⟩ := triple_iso A E
  obtain ⟨hr,hb⟩ := pair_regular A
  have hq : j (base A.test (fun i => A.left (F.lift.t i)) A.test.q) = E.test.q :=
    (RingHom.congr_fun hj (MvPolynomial.C A.test.q)).trans
      ((evaluate_coeff _ _ _ _).trans (includePair A E).toric)
  exact (relative_regular _ j hq hr hb).1

private theorem quotient_regular {A : Type} [CommRing A] (x : A)
    (hc : ∀ z, (p : A)*z ∈ Ideal.span {x} → z ∈ Ideal.span {x}) :
    IsLeftRegular (p : A ⧸ Ideal.span {x}) := by
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro z
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_natCast (Ideal.Quotient.mk _),← map_mul,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq_zero_iff_mem]
  exact hc z

private theorem qInt_mod_p (T : PDTest p)
    (hr : IsWeaklyRegular T.B [T.q-1,(p : T.B)]) :
    ∀ z, QCrys.qInteger T.q p * z ∈ Ideal.span {(p : T.B)} →
        z ∈ Ideal.span {(p : T.B)} := by
  let P := Ideal.span {(p : T.B)}
  let π := Ideal.Quotient.mk P
  have he : π (T.q^p-1) = π ((T.q-1)^p) := by
    cases subsingleton_or_nontrivial (T.B ⧸ P) with
    | inl h => exact Subsingleton.elim _ _
    | inr h =>
      have : CharP (T.B ⧸ P) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
        rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _)
      rw [map_sub,map_pow,map_one,map_pow,map_sub,map_one,sub_pow_char,one_pow]
  have hc (n : ℕ) (z : T.B) (hz : (T.q-1)^n * z ∈ P) : z ∈ P := by
    induction n with
    | zero => rwa [pow_zero,one_mul] at hz
    | succ n ih =>
      rw [pow_succ',mul_assoc] at hz
      exact ih (mem_span_singleton_of_mul_mem_swap ((pair_iff _ _).mp hr).1
        ((pair_iff _ _).mp hr).2 hz)
  intro z hz
  apply hc p z
  have h := Ideal.mul_mem_left P (T.q-1) hz
  rw [← mul_assoc,mul_comm (T.q-1),QCrys.qInteger_mul_sub_one,
    ← Ideal.Quotient.eq_zero_iff_mem,map_mul] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul,← he]
  exact h

/-- A mixed test with regular sequence h,p supplies the prism and special
fibre conditions of the Appendix A site. -/
public theorem prism_data (T : PDTest p) (hr : IsWeaklyRegular T.B [T.q-1,(p : T.B)]) :
    IsLeftRegular (T.q-1) ∧ IsLeftRegular (p : T.B ⧸ Ideal.span {T.q-1}) ∧
    ∃ P : Prism p T.B, P.ideal = Ideal.span {QCrys.qInteger T.q p} ∧ P.IsBounded := by
  have hh := (pair_iff _ _).mp hr
  refine ⟨hh.1, quotient_regular _ hh.2, ?_⟩
  let J := Ideal.span {QCrys.qInteger T.q p}
  have hc : IsDerivedComplete (Ideal.span {(p : T.B)} ⊔ J) T.B := by
    have := T.complete
    apply (IsDerivedComplete.of_isAdicComplete (I := I(T)) (M := T.B)).of_le
    rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
    have hp : (p : T.B) ∈ I(T) := Ideal.subset_span (Set.mem_insert ..)
    refine ⟨hp, ?_⟩
    let π := Ideal.Quotient.mk (I(T))
    have he : π T.q = 1 := by
      rw [← sub_eq_zero, ← map_one π, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [← Ideal.Quotient.eq_zero_iff_mem, QCrys.map_qInteger, he,
      QCrys.qInteger_one_left, ← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have hm : (p : T.B) ∈ J ⊔ J.map (DeltaRing.frobenius p T.B) := by
    unfold J
    rw [Ideal.map_span, Set.image_singleton, QCrys.map_qInteger,
      DeltaRing.frobenius_apply_of_delta_eq_zero T.toric, ← Ideal.span_insert]
    exact QCrys.natCast_mem_span_qInteger_qInteger_pow _ _
  let P : Prism p T.B := ⟨J, Module.Invertible.congr
    (LinearEquiv.toSpanSingletonOfInjective _ T.regular.right),hc,hm⟩
  refine ⟨P,rfl,P.isBounded_of_isLeftRegular ?_⟩
  exact quotient_regular _ fun _ hz =>
    mem_span_singleton_of_mul_mem_swap T.preg.left (qInt_mod_p T hr) hz

end Regular

end Masullo.ADII.Scholze.PComplete
