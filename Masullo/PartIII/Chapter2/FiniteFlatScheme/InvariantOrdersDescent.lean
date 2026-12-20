module

public import Masullo.PartIII.Chapter2.FiniteFlatScheme.InvariantOrders
public import Masullo.PartIII.Chapter2.GaloisRealization.OrbitFields
public import Mathlib.RingTheory.TensorProduct.Maps

/-! Complete, Part III, Chapter 2. The generator-dependent generic marking of the invariant
order in Lemma III.2.6.4.2. -/

public section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

section Marking

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable (J : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
variable {Ω : Type*} [Field Ω] [Algebra H Ω] [IsAlgClosure H Ω]

local notation "Lw" => w.adicCompletion H
local notation "Rw" => w.adicCompletionIntegers H
local notation "kbar" => AlgebraicClosure (IsLocalRing.ResidueField Rw)
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m
local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Lemma III.2.6.4.2, p. 276. Every generator `P₀` of the geometric
𝔭^m-division module gives the generic marking (III.2.6.4.2). The labeling of the global
geometric points carries each annihilator stratum to its field factor. Its base change
is a Galois-equivariant bijection `B`. For a residue represented by `r`, the CRT labels
are the division point `[r]P₀` and the complementary residue of `r`. Together with the
sign they specify the evaluation on the invariant order and determine the isomorphism. -/
theorem invariantLocalOrder_genericMarking_of_generator
    {U : Type*} [CommRing U] [Algebra Rw U]
    {label : (U →ₐ[Rw] kbar) ≃ ((𝓞 F ⧸ J.val) × Signs)}
    {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)}
    {α : (𝓞 F)ˣ →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U))}
    (h : IsLocalSignedScheme M s m J S U label β α) (I : (Ideal (𝓞 F))⁰)
    (hI : I = primeIdeal v ^ (m : ℕ) * J) (hJ : ¬ v.asIdeal ∣ J.val)
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ)
    {Λ : Type*} [Field Λ] [Algebra Lw Λ] [IsAlgClosure Lw Λ]
    [Algebra H Λ] [IsScalarTower H Lw Λ] [Algebra Rw Λ] [IsScalarTower Rw Lw Λ]
    (j : Ω →ₐ[H] Λ) (ε : integralClosure Rw Λ →ₐ[Rw] kbar)
    (hε : Function.Surjective ε)
    (P₀ : (Lw ⊗[Rw] D) →ₐ[Lw] Λ)
    (hP₀ : ∀ Q : (Lw ⊗[Rw] D) →ₐ[Lw] Λ, ∃ a : 𝓞 F, IsScalarDivisionPoint M s m Λ a P₀ Q) :
    let T := invariantLocalOrder M s m α
    let Qglobal := SignedGenericAlgebra ρ
    let indices := {E : (Ideal (𝓞 F))⁰ // I.val ≤ E.val}
    let factors (E : indices) := realizationField ((signedResidueReduction S I E.val E.property).comp ρ)
    let project (E : indices) : Qglobal →ₐ[H] factors E :=
      Pi.evalAlgHom H (fun E ↦ ↥(factors E)) E
    ∃ B₀ : SignedOrbits I S ≃ (Qglobal →ₐ[H] Ω),
      (∀ (q : SignedOrbits I S) (E : indices),
        orbitAnnihilator I S q = E.val.val →
        ∃ p : factors E →ₐ[H] Ω, B₀ q = p.comp (project E)) ∧
      (∀ σ q, B₀ (orbitGaloisAction I S ρ σ q) = σ.toAlgHom.comp (B₀ q)) ∧
      let B (q : SignedOrbits I S) : (Lw ⊗[H] Qglobal) →ₐ[Lw] Λ :=
        AlgHom.liftEquiv H Lw Qglobal Λ (j.comp (B₀ q))
      Function.Bijective B ∧
      (∀ τ : Λ ≃ₐ[Lw] Λ, ∃ σ : Gal(Ω/H), (∀ x, j (σ x) = τ (j x)) ∧
        ∀ q, B (orbitGaloisAction I S ρ σ q) = τ.toAlgHom.comp (B q)) ∧
      (∀ (r : 𝓞 F) (t : Signs), ∃ (Pdiv : (Lw ⊗[Rw] D) →ₐ[Lw] Λ)
        (Pét : U →ₐ[Rw] integralClosure Rw Λ),
        IsScalarDivisionPoint M s m Λ r P₀ Pdiv ∧
          label (ε.comp Pét) = (Ideal.Quotient.mk J.val r, t)) ∧
      ∃! e : (Lw ⊗[Rw] T) ≃ₐ[Lw] (Lw ⊗[H] Qglobal),
        ∀ (r : 𝓞 F) (t : Signs) (Pdiv : (Lw ⊗[Rw] D) →ₐ[Lw] Λ)
          (Pét : U →ₐ[Rw] integralClosure Rw Λ),
          IsScalarDivisionPoint M s m Λ r P₀ Pdiv →
          label (ε.comp Pét) = (Ideal.Quotient.mk J.val r, t) →
          let P : (D ⊗[Rw] U) →ₐ[Rw] Λ := Algebra.TensorProduct.lift
            ((AlgHom.liftEquiv Rw Lw D Λ).symm Pdiv)
            ((integralClosure Rw Λ).val.comp Pét) (fun _ _ ↦ Commute.all _ _)
          (B (SignedOrbits.mk I S (Ideal.Quotient.mk I.val r, t))).comp e.toAlgHom =
            AlgHom.liftEquiv Rw Lw T Λ (P.comp T.val) := by
  sorry

end Marking

section Witness

local notation "AllReal" => (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal})

/-- The marking hypotheses occur jointly over ℚ at the prime 3, with full real signs and
level (3). The invariant order is proper and the division module has at least two
distinct generators. -/
theorem rationalThreeInvariantOrderGeneratorWitness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 ℚ)) (s : LocalGround g v w),
    let R := w.adicCompletionIntegers ℚ
    let L := w.adicCompletion ℚ
    let D := PowerSeries R ⧸ M.divisionIdeal s 1
    let kbar := AlgebraicClosure (IsLocalRing.ResidueField R)
    let J : (Ideal (𝓞 ℚ))⁰ := 1
    let I := primeIdeal v
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra R U)
      (label : (U →ₐ[R] kbar) ≃ ((𝓞 ℚ ⧸ J.val) × (AllReal → SignTypeˣ)))
      (β : (𝓞 ℚ)ˣ →* (U ≃ₐ[R] U)) (α : (𝓞 ℚ)ˣ →* ((D ⊗[R] U) ≃ₐ[R] (D ⊗[R] U)))
      (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* SignedResidueClass I AllReal)
      (Λ : Type) (_ : Field Λ) (_ : Algebra L Λ) (_ : IsAlgClosure L Λ)
      (_ : Algebra ℚ Λ) (_ : IsScalarTower ℚ L Λ) (_ : Algebra R Λ) (_ : IsScalarTower R L Λ)
      (j : AlgebraicClosure ℚ →ₐ[ℚ] Λ) (ε : integralClosure R Λ →ₐ[R] kbar)
      (P₀ P₁ : (L ⊗[R] D) →ₐ[L] Λ),
      v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} ∧ I = primeIdeal v ^ (1 : ℕ) * J ∧
      ¬ v.asIdeal ∣ J.val ∧
      IsLocalSignedScheme M s 1 J AllReal U label β α ∧ invariantLocalOrder M s 1 α ≠ ⊤ ∧
      IsSignedRealization I AllReal g ρ ∧ Function.Injective j ∧ Function.Surjective ε ∧
      P₀ ≠ P₁ ∧
      (∀ Q : (L ⊗[R] D) →ₐ[L] Λ, ∃ a : 𝓞 ℚ, IsScalarDivisionPoint M s 1 Λ a P₀ Q) ∧
      (∀ Q : (L ⊗[R] D) →ₐ[L] Λ, ∃ a : 𝓞 ℚ, IsScalarDivisionPoint M s 1 Λ a P₁ Q) := by
  sorry

end Witness

end Masullo.ADIII
