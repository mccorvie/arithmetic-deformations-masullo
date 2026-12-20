module
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
import Masullo.PartI.Chapter1.Completion.HabiroEnvelope
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import StacksFrontier.Homology.Perfect.Basic
import StacksFrontier.Homology.Perfect.Saturation
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.CharP.CharAndCard

/-! Complete, Proposition I.2.3.4.1 (proof), p. 67.

Perfectness of the field point of order fifteen follows from the regular
sequence `(Φ₁₅, 2)` and the field being a direct summand of the resulting
finite reduced quotient.
-/

noncomputable section
namespace Masullo.Complete.Globalisation.PerfectPoint
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Hab
local notation "S" => Polynomial ℤ
local notation "ι" => algebraMap S Habiro

private theorem card_char_two {k : Type} [Field k] (hk : Nat.card k = 16) :
    (2 : k) = 0 := by
  have : Finite k := (Nat.card_pos_iff.mp (hk ▸ (by decide : 0 < 16))).2
  let := Fintype.ofFinite k
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra h
  have hu : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr h
  exact (not_isUnit_prime_of_dvd_card (R := k) (p := 2)
    (by rw [← Nat.card_eq_fintype_card, hk]; decide)) hu

private theorem poly_surjective {k : Type} [Field k] (f : Habiro →+* k)
    (hk : Nat.card k = 16) (hq : orderOf (f (ι Polynomial.X)) = 15) :
    Function.Surjective (f.comp ι) := by
  let g := f.comp ι
  have : Finite k := (Nat.card_pos_iff.mp (hk ▸ (by decide : 0 < 16))).2
  have hne : g Polynomial.X ≠ 0 := by
    intro he
    change orderOf (g Polynomial.X) = 15 at hq
    rw [he, orderOf_zero] at hq
    contradiction
  let x : kˣ := Units.mk0 (g Polynomial.X) hne
  have hx : orderOf x = 15 := by rw [← orderOf_units]; exact hq
  let P : Fin 15 → kˣ := fun i => x ^ i.val
  have hi : Function.Injective P := by
    intro i j hij
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := x) <;> first | (rw [hx]; exact Fin.isLt _) | exact hij
  have hc : Nat.card (Fin 15) = Nat.card kˣ := by
    rw [Nat.card_units, hk, Nat.card_fin]
  have hs := (Nat.bijective_iff_injective_and_card P).mpr ⟨hi, hc⟩
  intro y
  by_cases hy : y = 0
  · exact ⟨0, (map_zero g).trans hy.symm⟩
  obtain ⟨i, hi⟩ := hs.surjective (Units.mk0 y hy)
  refine ⟨Polynomial.X ^ i.val, ?_⟩
  change g (Polynomial.X ^ i.val) = y
  rw [map_pow]
  exact congrArg (fun u : kˣ => (u : k)) hi

private theorem cycl15_zero {k : Type} [Field k] (f : Habiro →+* k)
    (hq : orderOf (f (ι Polynomial.X)) = 15) :
    f (ι (Polynomial.cyclotomic 15 ℤ)) = 0 := by
  let g := f.comp ι
  have hg : g = Polynomial.eval₂RingHom (Int.castRingHom k) (g Polynomial.X) := by
    apply Polynomial.ringHom_ext
    · intro a
      change g (Polynomial.C a) = Polynomial.eval₂ (Int.castRingHom k) (g Polynomial.X) (Polynomial.C a)
      have he : (Polynomial.C a : S) = (a : S) := Polynomial.C_eq_intCast (R := ℤ) a
      rw [Polynomial.eval₂_C, he, map_intCast]
      rfl
    · exact (Polynomial.eval₂_X (Int.castRingHom k) (g Polynomial.X)).symm
  have hp : IsPrimitiveRoot (g Polynomial.X) 15 := IsPrimitiveRoot.iff_orderOf.mpr hq
  change g (Polynomial.cyclotomic 15 ℤ) = 0
  rw [hg]
  change Polynomial.eval₂ (Int.castRingHom k) (g Polynomial.X) (Polynomial.cyclotomic 15 ℤ) = 0
  rw [← Polynomial.eval_map, Polynomial.map_cyclotomic]
  exact hp.isRoot_cyclotomic (by decide)


open StacksDraft.Perfect
attribute [local instance] HasDerivedCategory.standard

section PerfectQuotient

private theorem perfect_self (R : Type) [CommRing R] :
    IsPerfectModule (R := R) R := by
  let K := (HomologicalComplex.single (ModuleCat.{0} R) (.up ℤ) 0).obj (ModuleCat.of R R)
  refine ⟨K, 0, 0, inferInstance, inferInstance, ?_, ?_, ⟨(DerivedCategory.singleFunctorIsoCompQ
    (ModuleCat.{0} R) 0).app (ModuleCat.of R R)⟩⟩
  · intro n
    by_cases hn : n = 0
    · subst n
      exact Module.Finite.equiv (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of R R)).symm.toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of R R) n hn)
      exact Module.Finite.of_finite
  · intro n
    by_cases hn : n = 0
    · subst n
      exact Module.Projective.of_equiv (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of R R)).symm.toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of R R) n hn)
      infer_instance

private theorem perfect_quotient (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    (c : B) (hc : IsLeftRegular c) (hB : IsPerfectModule (R := R) B) :
    IsPerfectModule (R := R) (B ⧸ Ideal.span {c}) := by
  let u : B →ₗ[R] B := (Algebra.lmul R B) c
  let v : B →ₗ[R] (B ⧸ Ideal.span {c}) := (Ideal.Quotient.mkₐ R _).toLinearMap
  have he : Function.Exact u v := by
    intro y
    change Ideal.Quotient.mk (Ideal.span {c}) y = 0 ↔ y ∈ Set.range u
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, hx.symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, hx.symm⟩
  have hu : Function.Injective u := hc
  have hv : Function.Surjective v := Ideal.Quotient.mk_surjective
  let sc := ModuleCat.shortComplexOfCompEqZero u v he.linearMap_comp_eq_zero
  have hs := ModuleCat.shortComplex_shortExact sc he hu hv
  exact (isPerfect_of_distinguished hs.singleTriangle hs.singleTriangle_distinguished).1 hB hB

end PerfectQuotient

local notation "t₁" => Polynomial.cyclotomic 15 ℤ
local notation "Q₁" => Habiro ⧸ Ideal.span {ι t₁}
local notation "Q₂" => Q₁ ⧸ Ideal.span {(2 : Q₁)}

private def quotientEquiv : (S ⧸ Ideal.span {t₁}) ≃+* Q₁ := by
  have h := quotient_bijective (t := t₁) (.inr ⟨15, by decide, rfl⟩) (s := 1) le_rfl
  rw [pow_one] at h
  exact RingEquiv.ofBijective _ h

private theorem two_regular : IsLeftRegular (2 : Q₁) := by
  let e := quotientEquiv
  let A := S ⧸ Ideal.span {t₁}
  have : Module.Free ℤ A := (Polynomial.cyclotomic.monic 15 ℤ).free_quotient
  have h : Module.IsTorsionFree ℤ A := inferInstance
  intro x y hxy
  apply e.symm.injective
  have he := congrArg e.symm hxy
  rw [map_mul, map_mul, map_ofNat] at he
  apply h.isSMulRegular (isRegular_iff_ne_zero.mpr (by decide : (2 : ℤ) ≠ 0))
  simpa only [zsmul_eq_mul, Int.cast_ofNat] using he

private theorem quotient_perfect : IsPerfectModule (R := Habiro) Q₂ := by
  have h1 := perfect_quotient Habiro Habiro (ι t₁)
    (isRegular_of_isTaylorOrCyclotomic (.inr ⟨15, by decide, rfl⟩)).left
    (perfect_self Habiro)
  exact perfect_quotient Habiro Q₁ 2 two_regular h1


private def quotientMap : Habiro →+* Q₂ :=
  (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk _)

private theorem quotientMap_surj : Function.Surjective quotientMap :=
  Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective

private theorem poly_quotient_surj :
    Function.Surjective (quotientMap.comp ι) := by
  have h := quotientEquiv.surjective
  have hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {ι t₁})).comp ι) :=
    h.comp Ideal.Quotient.mk_surjective
  exact Ideal.Quotient.mk_surjective.comp hs

private theorem char_quotient : (2 : Q₂) = 0 := by
  rw [← map_ofNat (Ideal.Quotient.mk (Ideal.span {(2 : Q₁)}))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private def pointFactor {k : Type} [Field k] (f : Habiro →+* k)
    (hk : Nat.card k = 16) (hq : orderOf (f (ι Polynomial.X)) = 15) : Q₂ →+* k := by
  let f₁ := Ideal.Quotient.lift (Ideal.span {ι t₁}) f
    ((RingHom.ker f).span_singleton_le_iff_mem.mpr (cycl15_zero f hq))
  exact Ideal.Quotient.lift (Ideal.span {(2 : Q₁)}) f₁
    ((RingHom.ker f₁).span_singleton_le_iff_mem.mpr (by
      change f₁ 2 = 0
      rw [map_ofNat]
      exact card_char_two hk))

private theorem pointFactor_comp {k : Type} [Field k] (f : Habiro →+* k)
    (hk : Nat.card k = 16) (hq : orderOf (f (ι Polynomial.X)) = 15) :
    (pointFactor f hk hq).comp quotientMap = f := by
  ext x
  rfl

private theorem quotient_finite [Nontrivial Q₂] : Finite Q₂ := by
  have h₁ : Module.Finite ℤ (S ⧸ Ideal.span {t₁}) :=
    (Polynomial.cyclotomic.monic 15 ℤ).finite_quotient
  have h₂ : Module.Finite ℤ Q₁ :=
    Module.Finite.equiv quotientEquiv.toAddEquiv.toIntLinearEquiv
  have h₃ : Module.Finite ℤ Q₂ :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ _).toLinearMap Ideal.Quotient.mk_surjective
  have : CharP Q₂ 2 := (CharP.ringChar_of_prime_eq_zero Nat.prime_two char_quotient) ▸
    inferInstance
  letI : Algebra (ZMod 2) Q₂ := (ZMod.castHom (dvd_refl 2) Q₂).toAlgebra
  have : Module.Finite (ZMod 2) Q₂ := Module.Finite.of_restrictScalars_finite ℤ (ZMod 2) Q₂
  exact Module.finite_of_finite (ZMod 2)

private theorem quotient_reduced [Nontrivial Q₂] : IsReduced Q₂ := by
  have : CharP Q₂ 2 := (CharP.ringChar_of_prime_eq_zero Nat.prime_two char_quotient) ▸
    inferInstance
  let g := quotientMap.comp ι
  have hp : g t₁ = 0 := by
    change Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {ι t₁}) (ι t₁)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
  obtain ⟨r, hr⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one 15 ℤ
  have hx : g Polynomial.X ^ 15 = 1 := by
    have he := congrArg g hr
    rw [map_mul, hp, zero_mul, map_sub, map_pow, map_one, sub_eq_zero] at he
    exact he
  have he : (iterateFrobenius Q₂ 2 4).comp g = g := by
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · change (g Polynomial.X) ^ (2 ^ 4) = g Polynomial.X
      rw [show (2 : ℕ)^4 = 15 + 1 by decide, pow_succ, hx, one_mul]
  apply (isReduced_iff_pow_one_lt 16 (by decide)).mpr
  intro z hz
  obtain ⟨s, rfl⟩ := poly_quotient_surj z
  exact (RingHom.congr_fun he s).symm.trans hz

/-- Paper: Complete Proposition I.2.3.4.1 (proof), p. 67. The sixteen-element field
at the point with parameter of order fifteen is perfect over Habiro. -/
public theorem point_perfect {k : Type} [Field k] (f : Habiro →+* k)
    (hk : Nat.card k = 16) (hq : orderOf (f (ι Polynomial.X)) = 15) :
    letI := f.toAlgebra
    IsPerfectModule (R := Habiro) k := by
  let g := pointFactor f hk hq
  have hg : g.comp quotientMap = f := pointFactor_comp f hk hq
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨s, hs⟩ := poly_surjective f hk hq x
    exact ⟨quotientMap (ι s), (RingHom.congr_fun hg (ι s)).trans hs⟩
  letI : Nontrivial Q₂ := g.domain_nontrivial
  letI : Finite Q₂ := quotient_finite
  letI : IsReduced Q₂ := quotient_reduced
  letI : IsArtinianRing Q₂ := isArtinian_of_finite
  letI : IsSemisimpleRing Q₂ := IsArtinianRing.isSemisimpleRing_of_isReduced Q₂
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI : IsScalarTower Habiro Q₂ k := IsScalarTower.of_algebraMap_eq fun x =>
    (RingHom.congr_fun hg x).symm
  have : Module.Projective Q₂ k := Module.projective_of_isSemisimpleRing Q₂ k
  let π : Q₂ →ₗ[Q₂] k := Algebra.linearMap Q₂ k
  obtain ⟨i, hi⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let F := DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0
  let a := ModuleCat.ofHom (i.restrictScalars Habiro)
  let b := ModuleCat.ofHom (π.restrictScalars Habiro)
  have hab : a ≫ b = 𝟙 (ModuleCat.of Habiro k) := by
    apply ModuleCat.hom_ext
    exact congrArg (LinearMap.restrictScalars Habiro) hi
  exact isPerfect_of_retract (F.map a) (F.map b)
    (by rw [← F.map_comp, hab, F.map_id]) quotient_perfect

end Masullo.Complete.Globalisation.PerfectPoint
