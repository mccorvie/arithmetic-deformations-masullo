module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsPrismatic_Base
import StacksFrontier.RingTheory.Flat.QuotientMap
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.RingTheory.Prismatic.Rigidity

/-!
# The induced prism and the marked ideal

Paper: Complete Theorem II.3.6.4.1, p. 197. A flat complete ring carrying the prescribed Frobenius is a bounded prism. In every target prism the marked condition determines the orientation.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits

universe u t

variable {A : Type u} [CommRing A] {G : Prism A}
variable {P : Type u} [CommRing P] [Algebra A P]
variable {R : Type*} [CommRing R] [Algebra A R]
variable (Q : DivisionsExact.Presentation G P R) (N : Normalized G) (p : Nat.Primes)

local notation "F" => Q.fractions N
local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I
local notation "HP" => Ideal.map (algebraMap A P) H
local notation "HF" => Ideal.map (ground Q N) H
local notation "Ap" => AdicCompletion H A
local notation "Pp" => AdicCompletion HP P
local notation "D" => AdicCompletion HF F

local instance instFactPrimeAdamsPrismaticPrism (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

private theorem torsionBound_flat {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
    [Module.Flat B C] (p : Nat.Primes) {c : ℕ} (hb : TorsionBound p c B) (x : C) {n : ℕ}
    (hx : (p.val : C) ^ n * x = 0) : (p.val : C) ^ c * x = 0 := by
  let r := (p.val : B) ^ n
  let s := (p.val : B) ^ c
  have ha (z : B) (hz : r * z = 0) : s * z = 0 := by
    cases n with
    | zero =>
      have he : z = 0 := by simpa only [r, pow_zero, one_mul] using hz
      rw [he, mul_zero]
    | succ n =>
      simpa only [nsmul_eq_mul, Nat.cast_pow] using
        hb z ⟨n+1, Nat.succ_pos _, by simpa only [nsmul_eq_mul, Nat.cast_pow] using hz⟩
  have hr : r • x = 0 := by simpa only [r, Algebra.smul_def, map_pow, map_natCast] using hx
  obtain ⟨k, a, y, he, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit => r) (x := fun _ : Unit => x) (by simpa using hr)
  have hs : s • x = 0 := by
    have he' : x = ∑ j, a () j • y j := he ()
    rw [he', Finset.smul_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [smul_smul, ha _ (by simpa using hz j), zero_smul]
  simpa only [s, Algebra.smul_def, map_pow, map_natCast] using hs

include N in
/-- The prism axioms and boundedness are inherited using flatness over A. -/
theorem prism_of_flat_complete {B : Type*} [CommRing B] [DeltaRing p.val B]
    (f : A →+* B) (hf : f.Flat) (hc : IsAdicComplete ((H).map f) B)
    (hφ : f.comp (G.psi p.val p.property.ne_zero) = (DeltaRing.frobenius p.val B).comp f) :
    ∃ Q : TauCeti.Prism p.val B, Q.IsBounded ∧ Q.ideal = (G.J p.val).map f := by
  let := f.toAlgebra
  have : Module.Flat A B := hf
  let J := (G.J p.val).map f
  have hJ : J = Ideal.span {f (N.d p.val)} := by
    simp only [J, ← N.generates p.val p.property.one_lt, Ideal.map_span, Set.image_singleton]
  have hr : IsLeftRegular (f (N.d p.val)) := (N.regular p.val p.property.one_lt).isSMulRegular.of_flat
  have hi : Module.Invertible B J := by
    rw [hJ]
    let l := LinearMap.toSpanSingleton B B (f (N.d p.val))
    have hl : Function.Injective l := (isLeftRegular_iff_isRegular.mp hr).right
    exact Module.Invertible.congr ((LinearEquiv.ofInjective l hl).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton _)))
  let K := Ideal.span {(p.val : A)} ⊔ G.J p.val
  have hK : K.map f = Ideal.span {(p.val : B)} ⊔ J := by
    simp only [K, J, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
  have hcomplete : IsAdicComplete (Ideal.span {(p.val : B)} ⊔ J) B := hK ▸
    cofinal_complete f ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg)
      ((Submodule.fg_span_singleton _).sup (G.toPrimeDivisorData.fg_J p)) (G.toPrimeDivisorData.radical_eq p)
  have hprime : (p.val : B) ∈ J ⊔ J.map (DeltaRing.frobenius p.val B) := by
    have hp := Ideal.mem_map_of_mem f (G.prime_mem p)
    simpa only [map_natCast, Ideal.map_sup, J, Ideal.map_map, ← hφ, Prism.psi] using hp
  let Q : TauCeti.Prism p.val B := ⟨J, hi, TauCeti.IsDerivedComplete.of_isAdicComplete, hprime⟩
  refine ⟨Q, ?_, rfl⟩
  obtain ⟨c, hb⟩ := bounded N p
  let g := Ideal.quotientMap J f Ideal.le_comap_map
  let := g.toAlgebra
  have : Module.Flat (A ⧸ G.J p.val) (B ⧸ J) := RingHom.flat_quotientMap f hf (G.J p.val)
  apply Q.isBounded_iff.mpr
  exact ⟨c, fun x ⟨_, hx⟩ => torsionBound_flat p hb (x : B ⧸ J) hx⟩

/-- The prescribed ideal in the joint completion lies in the denominator ideal. -/
theorem marked_le_span {B : Type*} [CommRing B] (k : F →+* B) :
    (Ideal.span {algebraMap A P (N.d p.val)} ⊔ Q.K.map (Q.phi p)).map
        (k.comp (algebraMap P F)) ≤ Ideal.span {k (algebraMap P F (algebraMap A P (N.d p.val)))} := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  refine sup_le le_rfl ?_
  rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro x hx
  exact Ideal.mem_span_singleton.mpr (map_dvd k (Q.marked_fractions N p x hx))

/-- In the target of any marked map, the denominator generates the prism ideal. -/
theorem marked_target_orientation {T : Type*} [CommRing T] [DeltaRing p.val T]
    (Z : TauCeti.Prism p.val T) (f : P →+* T)
    (hf : ∀ x, f (canonicalDelta Q.lambda p x) = DeltaRing.delta p.val (f x))
    (hm : (Ideal.span {algebraMap A P (N.d p.val)} ⊔ Q.K.map (Q.phi p)).map f ≤
      Z.ideal) :
    Z.ideal = Ideal.span {f (algebraMap A P (N.d p.val))} := by
  let c := f.comp (algebraMap A P)
  let J := (G.J p.val).map c
  have he : J = Ideal.span {f (algebraMap A P (N.d p.val))} := by
    simp only [J, ← N.generates p.val p.property.one_lt, Ideal.map_span, Set.image_singleton, RingHom.comp_apply, c]
  have hφ : c.comp (G.psi p.val p.property.ne_zero) = (DeltaRing.frobenius p.val T).comp c := by
    apply RingHom.ext
    intro x
    have hx : algebraMap A P (canonicalDelta G.lambda p x) =
        canonicalDelta Q.lambda p (algebraMap A P x) := by
      rw [canonicalDelta, canonicalDelta, ← RingHom.toIntAlgHom_coe, MvPolynomial.comp_aeval_apply]
      simp only [RingHom.toIntAlgHom_coe, Q.map_lambda]
    simp only [RingHom.comp_apply, Prism.psi, G.special.coe_adamsRingHom,
      adams_eq_pow_add_delta G.lambda G.special, map_add, map_pow, map_mul, map_natCast,
      DeltaRing.frobenius_apply, c, hx, hf]
  have hp := Ideal.mem_map_of_mem c (G.prime_mem p)
  have hmem : (p.val : T) ∈ J ⊔ J.map (DeltaRing.frobenius p.val T) := by
    simpa only [map_natCast, Ideal.map_sup, J, Ideal.map_map, ← hφ, Prism.psi] using hp
  have hle : J ≤ Z.ideal := he.symm ▸ (Ideal.span_singleton_le_iff_mem _).mpr
    (hm (Ideal.mem_map_of_mem f (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))))
  exact (DeltaRing.eq_of_le_of_natCast_mem_sup_map_frobenius hle Z.ideal_le_jacobson
    Z.natCast_mem_jacobson hmem).symm.trans he

end Masullo.ADIV.AllOrders.AdamsCompletion
