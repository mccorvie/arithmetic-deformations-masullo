module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsPrismatic_Comparison

/-!
# The one-prime completion

Paper: Complete Theorem II.3.6.4.1, p. 197. Pass from the factor isomorphisms at each finite level to an isomorphism over P.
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

/-- The canonical morphism from the pth ordinary factor to all fractions. -/
@[expose] def fromFactor : Q.formalFactor N p →ₐ[P] F :=
  (Q.evaluation N).comp (Sigma.ι (Q.formalFactor N) p).hom

/-- Completion of the one-prime presentation gives the full completion, with
the comparison specified on every polynomial. -/
theorem factorCompletion_equiv :
    let C := Q.formalFactor N p
    let HC := (HP).map (algebraMap P C)
    ∃ e : AdicCompletion HC C ≃ₐ[P] D, ∀ x : C,
      e (AdicCompletion.of HC C x) = AdicCompletion.of HF F (fromFactor Q N p x) := by
  let C := Q.formalFactor N p
  let HC := (HP).map (algebraMap P C)
  let f := fromFactor Q N p
  let c := (algebraMap P C).comp (algebraMap A P)
  have he : HC = (H).map c := Ideal.map_map _ _
  have hf : HC ≤ (HF).comap f := by
    apply Ideal.map_le_iff_le_comap.mp
    change ((HP).map (algebraMap P C)).map f.toRingHom ≤ HF
    exact ((Ideal.map_map _ _).trans ((congrArg (fun g : P →+* F => (HP).map g)
      f.comp_algebraMap).trans (Ideal.map_map _ _))).le
  apply completion_equiv_of_quotients HC HF f hf
  intro b
  have ha : Function.Bijective (Q.factorEvalModPrime N p b) :=
    (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom (Q.factorEvalModPrime N p b))).mp
      (Q.factorEval_mod_prime N p b)
  let g := RingEquiv.ofBijective (Q.factorEvalModPrime N p b) ha
  have hi : HC ^ b.val = ((H) ^ b.val).map c := by rw [he, Ideal.map_pow]
  have hj : ((H) ^ b.val).map (ground Q N) = (HF) ^ b.val := Ideal.map_pow _ _ _
  refine ⟨((Ideal.quotEquivOfEq hi).trans g).trans (Ideal.quotEquivOfEq hj), fun x => ?_⟩
  exact congrArg (Ideal.quotEquivOfEq hj) (Q.factorEvalModPrime_mk N p b x)

end Masullo.ADIV.AllOrders.AdamsCompletion
