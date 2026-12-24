module

public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Nonunit
public import Masullo.PartI.Chapter3.Periods.GaussianObstruction

/-!
# A frame and a nonempty special fibre for the Gaussian example

Paper: Complete I.3.5.3.2, p. 104. The étale coordinates are empty.
The unit labels still generate the whole ring over the integers.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.Gaussian

open Polynomial Masullo.Complete.BettiLattices
open EtaleKummerTower EnlargedKummer
open scoped TensorProduct NormedField Valued

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "G(" R ")" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "z(" R ")" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "A" => G(B₂)

section

private theorem etale : (algebraMap ℤ A).Etale := by
  have h1 : (algebraMap ℤ B₂).Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (((2 : ℕ+) : ℕ) : ℤ))
  have h2 : (algebraMap B₂ A).Etale := RingHom.etale_algebraMap.mpr gaussian_etale_algebra
  rw [RingHom.ext_int (algebraMap ℤ A) ((algebraMap B₂ A).comp (algebraMap ℤ B₂))]
  exact RingHom.Etale.stableUnderComposition _ _ h1 h2

private theorem root_sq (R : Type) [CommRing R] : z(R) ^ 2 + 1 = 0 := by
  have e := AdjoinRoot.mk_self (f := (X ^ 2 + 1 : R[X]))
  rwa [map_add, map_pow, AdjoinRoot.mk_X, map_one] at e

private theorem twoUnit : IsUnit (2 : A) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := B₂) (((2 : ℕ+) : ℕ) : ℤ)
  change IsUnit ((algebraMap ℤ B₂) 2) at h
  have e := h.map (algebraMap B₂ A)
  rwa [map_ofNat, map_ofNat] at e

local instance (priority := high) gaussianInt : Algebra ℤ A := Ring.toIntAlgebra _

private theorem generated (S : Subalgebra ℤ A) (h : (↑twoUnit.unit⁻¹ : A) ∈ S)
    (hz : z(B₂) ∈ S) : S = ⊤ := by
  have constants (x : B₂) : algebraMap B₂ A x ∈ S := by
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (((2 : ℕ+) : ℕ) : ℤ) x
    have e : algebraMap B₂ A x = (a : A) * (↑twoUnit.unit⁻¹ : A) ^ n := by
      apply (twoUnit.pow n).mul_left_inj.mp
      have hi : (↑twoUnit.unit⁻¹ : A) * 2 = 1 := Units.inv_mul twoUnit.unit
      rw [mul_assoc, ← mul_pow, hi, one_pow, mul_one]
      have he := congrArg (algebraMap B₂ A) ha
      change algebraMap B₂ A (x * algebraMap ℤ B₂ 2 ^ n) = _ at he
      have hc : algebraMap ℤ B₂ a = (a : B₂) := by
        rw [RingHom.ext_int (algebraMap ℤ B₂) (Int.castRingHom B₂)]
        rfl
      simpa only [map_mul, map_ofNat, map_pow, hc, map_intCast] using he
    rw [e]
    exact S.mul_mem (S.intCast_mem a) (S.pow_mem h n)
  apply top_unique
  intro x hx
  clear hx
  induction x using AdjoinRoot.induction_on with
  | ih f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      exact S.mul_mem (constants a) (S.pow_mem hz n)

end

section
attribute [local instance high] Ring.toIntAlgebra

/-- The smooth ℤ-algebra underlying the Gaussian double cover. -/
@[expose] def algebra : smoothZ.FullSubcategory :=
  ⟨CommRingCat.of A, by
    have : Algebra.Etale ℤ A := by
      apply RingHom.etale_algebraMap.mp
      exact (RingHom.ext_int _ (algebraMap ℤ A)) ▸ etale
    exact (inferInstance : Algebra.Smooth ℤ A)⟩

private def rootUnit : Aˣ := ⟨z(B₂), -z(B₂), by
    rw [mul_neg, ← pow_two, eq_neg_of_add_eq_zero_left (root_sq B₂), neg_neg], by
    rw [neg_mul, ← pow_two, eq_neg_of_add_eq_zero_left (root_sq B₂), neg_neg]⟩

/-- Paper: Complete I.3.5.3.2, p. 104. The empty étale coordinate
system with the unit labels 2, its inverse, and the Gaussian root. -/
def frame : VerySmallFrame algebra.obj := by
  classical
  let e := MvPolynomial.isEmptyRingEquiv ℤ (Fin 0)
  let i := rootUnit
  have he : (algebraMap ℤ A).Etale :=
    (fun (f : ℤ →+* A) (hf : f.Etale) =>
      (RingHom.ext_int f (algebraMap ℤ A)) ▸ hf) _ etale
  refine ⟨0, (algebraMap ℤ A).comp e.toRingHom,
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e.bijective) he,
    ({twoUnit.unit, twoUnit.unit⁻¹, i} : Finset Aˣ), fun j => Fin.elim0 j, ?_⟩
  have mem (t : Set (Aˣ)) (u : Aˣ) (hu : u ∈ t) :
      u.val ∈ Algebra.adjoin ℤ (Units.val '' t) :=
    Algebra.subset_adjoin (Set.mem_image_of_mem _ hu)
  apply generated
  · exact mem _ twoUnit.unit⁻¹ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · exact mem _ i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)))

theorem dimension : frame.d = 0 := by rfl

open scoped Classical in
/-- The actual generating units, including the two labels for the localization. -/
theorem unit_labels :
    ∃ u i : Aˣ, u.val = 2 ∧ i.val = z(B₂) ∧
      frame.units = ({u, u⁻¹, i} : Finset Aˣ) := by
  exact ⟨twoUnit.unit, rootUnit, rfl, rfl, rfl⟩

end

section

private theorem specialPoint (R : Type) [CommRing R] (hr : (3 : R) = 0) :
    Nonempty (A →+* G(R)) := by
  have h : IsUnit ((algebraMap ℤ R) (((2 : ℕ+) : ℕ) : ℤ)) := by
    change IsUnit ((algebraMap ℤ R) 2)
    rw [map_ofNat]
    exact isUnit_of_dvd_one ⟨2, by linear_combination -hr⟩
  let b := IsLocalization.Away.lift (S := B₂) _ h
  refine ⟨AdjoinRoot.lift ((algebraMap R G(R)).comp b) z(R) ?_⟩
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
  exact root_sq R

attribute [local instance high] Ring.toIntAlgebra

private theorem completed_nontrivial (O : Type) [CommRing O] (h : ¬IsUnit (3 : O)) :
    Nontrivial (AdicCompletion (Ideal.span {(3 : O ⊗[ℤ] A)}) (O ⊗[ℤ] A)) := by
  let R := O ⧸ Ideal.span {(3 : O)}
  have : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp h)
  have hr : (3 : R) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk (Ideal.span {(3 : O)}))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hm : (X ^ 2 + 1 : R[X]).Monic := by
    simpa only [map_one] using monic_X_pow_add_C (1 : R) two_ne_zero
  have : Nontrivial G(R) := (AdjoinRoot.nontrivial_iff_of_monic hm).mpr (by
    have he := degree_X_pow_add_C (n := 2) (by decide) (1 : R)
    rw [map_one] at he
    rw [he]
    exact_mod_cast (show (0 : ℕ) < 2 by decide))
  obtain ⟨v⟩ := specialPoint R hr
  let u := (algebraMap R G(R)).comp (Ideal.Quotient.mk (Ideal.span {(3 : O)}))
  let g := (Algebra.TensorProduct.lift u.toIntAlgHom v.toIntAlgHom
    (fun _ _ => mul_comm _ _)).toRingHom
  let L := Ideal.span {(3 : O ⊗[ℤ] A)}
  have hl : ∀ x ∈ L, g x = 0 := by
    change L ≤ RingHom.ker g
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_ofNat, ← map_ofNat (algebraMap R G(R))]
    exact (congrArg (algebraMap R G(R)) hr).trans (map_zero _)
  exact (Ideal.Quotient.lift L g hl |>.comp (AdicCompletion.evalOneₐ L).toRingHom).domain_nontrivial

end

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance high] Ring.toIntAlgebra
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

/-- The completed Gaussian model has nonzero reduction at 3. -/
theorem nontrivial (h : p.val = 3) : Nontrivial ((qTarget (.period c)).obj algebra) := by
  have h3 : ¬IsUnit (3 : 𝒪[c.C]) := by
    simpa only [h, Nat.cast_ofNat] using c.nonunit.out
  have ht := completed_nontrivial 𝒪[c.C] h3
  have he : (p.val : 𝒪[c.C] ⊗[ℤ] A) = 3 := by rw [h, Nat.cast_ofNat]
  change Nontrivial (AdicCompletion (Ideal.span {(p.val : 𝒪[c.C] ⊗[ℤ] A)}) (𝒪[c.C] ⊗[ℤ] A))
  rw [he]
  exact ht

/-- At 3 all finite enlargements of the Gaussian frame admit the required tilt. -/
theorem nonunit (h : p.val = 3) (s : Set.Ici (frame.completedUnits (.period c))) :
    Fact ¬IsUnit (p.val : Completed c (coeff c frame) (periodUnits c (E := algebra) frame s)) := by
  have := nontrivial c h
  exact IntegralQPeriod.modelNonunit c (E := algebra) frame s

end Masullo.Foundations.PrismaticSite.AOmega.Gaussian
