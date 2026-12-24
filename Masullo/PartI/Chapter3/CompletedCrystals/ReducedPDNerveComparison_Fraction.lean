module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Basic

/-! # Changing precision before the étale base change

Use the exact image of H and both cofinal inclusions at the level of
ordinary quotients, so no interchange of tensor product and limit is needed.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.PDFrame
open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site.Frame
local notation "S" => Polynomial ℤ

section
variable {P : Type} [CommRing P] [Algebra S P] {R : Type} [CommRing R] [Algebra S R]
variable {U : Presentation P R} {A : CommAlgCat.{0} P}

-- The three elementary consequences of the local and global fibre
-- identifications, following the private proofs in FactorialCompletion.
private theorem rho_of_fiber_coeff (V : Presentation P R) (T : CommAlgCat.{0} P)
    (ρ : T →+* V.C) (e : trunc T 1 ≃ₐ[P] V.C)
    (he : ρ = e.toRingHom.comp (reduction T 1)) (x : P) :
    ρ (algebraMap P T x) = algebraMap P V.C x := by
  rw [he, RingHom.comp_apply]
  exact e.commutes x

theorem rho_coeff (X : OrderRing U A) (x : P) :
    X.rho (algebraMap P A x) = algebraMap P U.C x := by
  cases X with
  | onD V =>
      obtain ⟨e, he⟩ := V.rho_factors
      exact rho_of_fiber_coeff V.toPresentation V.D V.rho e he x
  | onB V =>
      obtain ⟨e, he⟩ := V.rho_factors
      have hg := (toCompletion V.B).commutes x
      exact (congrArg V.rho hg).trans (rho_of_fiber_coeff V.toPresentation V.D V.rho e he x)
  | localD V poly =>
      obtain ⟨e, he⟩ := U.localRho_factors poly
      exact rho_of_fiber_coeff U _ _ e he x
  | localB V poly =>
      obtain ⟨e, he⟩ := U.localRho_factors poly
      have hg := (toCompletion (U.toAmbient.Bf U.J)).commutes x
      exact (congrArg (U.localRho poly) hg).trans (rho_of_fiber_coeff U _ _ e he x)

private theorem rho_ker_of_factors (V : Presentation P R) (T : CommAlgCat.{0} P)
    (ρ : T →+* V.C) (e : trunc T 1 ≃ₐ[P] V.C)
    (he : ρ = e.toRingHom.comp (reduction T 1)) :
    RingHom.ker ρ = Ideal.span {parameter T} := by
  ext x
  rw [RingHom.mem_ker, he, RingHom.comp_apply, map_eq_zero_iff e.toRingHom e.injective]
  change Ideal.Quotient.mk (level (parameter T) 1) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one]

private theorem rho_ker_of_comp (V : Presentation P R) (T : CommAlgCat.{0} P)
    (ρ : completed T →+* V.C) (hker : RingHom.ker ρ = Ideal.span {parameter (completed T)})
    (hinj : Function.Injective (truncMap (toCompletion T) 1)) :
    RingHom.ker (ρ.comp (toCompletion T).toRingHom) = Ideal.span {parameter T} := by
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, hker,
    ← pow_one (Ideal.span {parameter (completed T)}), ← level,
    ← Ideal.Quotient.eq_zero_iff_mem]
  change truncMap (toCompletion T) 1 (reduction T 1 x) = 0 ↔ _
  rw [map_eq_zero_iff _ hinj]
  change Ideal.Quotient.mk (level (parameter T) 1) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one]

private theorem rho_ker (X : OrderRing U A) :
    RingHom.ker X.rho = Ideal.span {parameter A} := by
  cases X with
  | onD V =>
      obtain ⟨e, he⟩ := V.rho_factors
      exact rho_ker_of_factors V.toPresentation V.D V.rho e he
  | onB V =>
      obtain ⟨e, he⟩ := V.rho_factors
      exact rho_ker_of_comp V.toPresentation V.B V.rho
        (rho_ker_of_factors V.toPresentation V.D V.rho e he) (completion_trunc V 0).injective
  | localD V poly =>
      obtain ⟨e, he⟩ := U.localRho_factors poly
      exact rho_ker_of_factors U _ _ e he
  | localB V poly =>
      obtain ⟨e, he⟩ := U.localRho_factors poly
      exact rho_ker_of_comp U _ _
        (rho_ker_of_factors U _ _ e he) (local_completion_trunc U poly 0).injective
private theorem rho_surjective (X : OrderRing U A) : Function.Surjective X.rho := by
  have hcomp {T : CommAlgCat.{0} P}
      (e : trunc (completed T) 1 ≃ₐ[P] U.C) (ρ : completed T →+* U.C)
      (he : ρ = e.toRingHom.comp (reduction (completed T) 1))
      (htr : Function.Surjective (truncMap (toCompletion T) 1)) :
      Function.Surjective (ρ.comp (toCompletion T).toRingHom) := by
    intro c
    obtain ⟨b, hb⟩ := htr (e.symm c)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨x, (congrArg (· (toCompletion T x)) he).trans
      ((congrArg e hb).trans (e.apply_symm_apply c))⟩
  cases X with
  | onD V =>
      obtain ⟨e, he⟩ := V.rho_factors
      rw [show (OrderRing.onD V).rho = V.rho from rfl, he]
      exact e.surjective.comp Ideal.Quotient.mk_surjective
  | onB V =>
      obtain ⟨e, he⟩ := V.rho_factors
      exact hcomp e V.rho he (completion_trunc V 0).surjective
  | localD V poly =>
      obtain ⟨e, he⟩ := U.localRho_factors poly
      rw [show (OrderRing.localD U poly).rho = U.localRho poly from rfl, he]
      exact e.surjective.comp Ideal.Quotient.mk_surjective
  | localB V poly =>
      obtain ⟨e, he⟩ := U.localRho_factors poly
      exact hcomp e (U.localRho poly) he (local_completion_trunc U poly 0).surjective


variable (X : OrderRing U A)
theorem level_le (n : ℕ) :
    X.G n ⊔ Ideal.span {parameter A} ≤
      ((pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers).level n).comap X.rho := by
  refine sup_le ?_ ?_
  · intro a ha
    exact (Set.ext_iff.mp (X.rho_image_H n) (X.rho a)).mp ⟨a, X.G_le_H _ ha, rfl⟩
  · rw [← rho_ker X]
    intro a ha
    erw [Ideal.mem_comap, RingHom.mem_ker.mp ha]
    exact Ideal.zero_mem _

private theorem backward (n : ℕ) {T : Type} [CommRing T] (f : A →+* T)
    (hf : X.G n ⊔ Ideal.span {parameter A} ≤ RingHom.ker f) :
    ∃ b : U.C →+* T, (pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers).level (3*n)
      ≤ RingHom.ker b ∧ ∀ x, b (X.rho x) = f x := by
  let e := RingHom.quotientKerEquivOfSurjective (rho_surjective X)
  have hb : RingHom.ker X.rho ≤ RingHom.ker f := by
    rw [rho_ker]; exact le_trans le_sup_right hf
  let b := (Ideal.Quotient.lift (RingHom.ker X.rho) f hb).comp e.symm.toRingHom
  have h (x : A) : b (X.rho x) = f x := by
    change Ideal.Quotient.lift _ f hb (e.symm (X.rho x)) = _
    rw [show e.symm (X.rho x) = Ideal.Quotient.mk _ x from
      e.symm_apply_eq.mpr (RingHom.quotientKerEquivOfSurjective_apply_mk (rho_surjective X) x).symm]
    rfl
  refine ⟨b, ?_, h⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := (Set.ext_iff.mp (X.rho_image_H (3*n)) x).mpr hx
  change b (X.rho z) = 0
  rw [h]
  exact hf (Submodule.mem_sup_left (X.H_three_le_G n hz))
end

variable (e : ℕ) (a : SimplexCategory) (n : ℕ+)
local notation "P" => diagonalPresentation e a

local notation "t" => (a,op (1 : ℕ+),op n)

/-- The special fibre of the polynomial simplex in the forward direction. -/
theorem polyForward {E : DividedPowerRing.{0}} (f : (diagonalPresentation e a).specialEnvelope.object ⟶ E) :
    ∃ b : polyQuotient e t →+* (E ⧸ (pdSystem E.dividedPowers).level n.val),
      ∀ x : polyEnvelope e a, b (polyResidue e t x) =
        Ideal.Quotient.mk _ (f ((P).fractional.rho x)) := by
  let g := (Ideal.Quotient.mk ((pdSystem E.dividedPowers).level n.val)).comp
    (f.toRingHom.comp (P).fractional.rho)
  have h : diagonalIdeal e a 1 n ≤ RingHom.ker g := by
    rw [diagonalIdeal, PNat.val_ofNat, pow_one]
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (pd_le f.isDPMorphism n.val (level_le (P).fractional n.val hx))
  exact ⟨Ideal.Quotient.lift _ g h, fun x => by rw [polyResidue_def]; rfl⟩

/-- The reverse factorization, already at H of order three times n. -/
theorem polyBack :
    ∃ b : (diagonalPresentation e a).specialEnvelope.object →+* polyQuotient e t, (pdSystem ((diagonalPresentation e a).specialEnvelope.object).dividedPowers).level (3*n.val)
      ≤ RingHom.ker b ∧ ∀ x : polyEnvelope e a, b ((P).fractional.rho x) = polyResidue e t x := by
  refine backward (P).fractional n.val (polyResidue e t) ?_
  intro x hx
  erw [RingHom.mem_ker, polyResidue_eq_zero_iff]
  change x ∈ diagonalIdeal e a 1 n
  rw [diagonalIdeal, PNat.val_ofNat, pow_one]
  exact hx

theorem polyRho_surj : Function.Surjective (P).fractional.rho :=
  rho_surjective (P).fractional
end Masullo.Complete.Crystals.PDFrame
