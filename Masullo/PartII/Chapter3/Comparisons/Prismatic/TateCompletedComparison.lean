module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateBoundedLine
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateFibreComparison

/-!
# Simultaneous comparison of the global Tate twists

Complete II.3.8.1.2, p. 207. We use the completed bounded prism line and its
quotient map. Any lift of the logarithmically normalized Adams comparison gives
both signed families, with the same canonical family on the conormal fibre.
Existence of a lift does not specify the prismatic first Chern class.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic Masullo.ADIV.PrimeComparison.TateBoundedLine
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local instance instPrimeCompletedComparison : Fact p.val.Prime := ⟨p.property⟩

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "φ" => toCompletedBase (JointCompletion.prism J) p
local notation "K" => Ideal.map φ (GlobalPrism.J (JointCompletion.prism J) p)
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "C" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "π" => baseQuotient N p J
local notation "Λ" => conormal (completedBP p (JointCompletion.normalization J))
local notation "L" => ModuleCat.of B (CompletedLine J p)

local instance instInvertibleCompletedComparison : Module.Invertible B L :=
  completed_invertible J p

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Identify the scalar extension
of the completed positive line to C with J/J² via its actual quotient by J. -/
def completedFibre : extendAlong π L ≃ₗ[C] Λ :=
  let q : (B ⧸ K) ⊗[B] CompletedLine J p ≃ₗ[B ⧸ K]
      (CompletedLine J p ⧸ (K • (⊤ : Submodule B (CompletedLine J p)))) :=
    (TensorProduct.quotTensorEquivQuotSMul (CompletedLine J p) K).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective
  -- Compose over B/K before viewing the result over the prism residue ring.
  let r := q.trans (completedReduction J p)
  r

/-- The fibre identification takes each element of the line to its quotient class. -/
theorem completedFibre_one_tmul (x : CompletedLine J p) :
    letI := (π).toAlgebra
    completedFibre N p J ((1 : C) ⊗ₜ[B] x) =
      completedReduction J p (Submodule.Quotient.mk x) :=
  congrArg (completedReduction J p) (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul K x)

local notation "β" => completedFibre N p J

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. In weight one the signed
fibre identification agrees with the quotient of the completed line. -/
theorem completedFibrePower_one (x : linePower L 1) :
    letI := (π).toAlgebra
    linePowerOne Λ (conormalFibrePower N p J β 1 ((1 : C) ⊗ₜ[B] x)) =
      completedReduction J p (Submodule.Quotient.mk (linePowerOne L x)) :=
  (conormalFibrePower_one N p J β 1 x).trans (completedFibre_one_tmul N p J _)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. When I vanishes, the
weight-one reduction sends a basis to the class of p in (p)/(p²). -/
theorem completedFibrePower_one_zero (h : G.I = ⊥) :
    letI := (π).toAlgebra
    K = Ideal.span {(p.val : B)} ∧
      ∃ v : Module.Basis Unit B (CompletedLine J p),
        linePowerOne Λ (conormalFibrePower N p J β 1
          ((1 : C) ⊗ₜ[B] (linePowerOne L).symm (v ()))) =
            (K).toCotangent ⟨(p.val : B), by
              rw [completed_ideal_zero J p h]
              exact Ideal.mem_span_singleton_self _⟩ := by
  obtain ⟨v, hv⟩ := completed_basis_zero J p h
  refine ⟨completed_ideal_zero J p h, v, (completedFibrePower_one N p J _).trans ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  exact hv

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207, (II.3.8.1.3). The two
signed families attached to one lift of Adams H². Both preserve the unit.
Products and duality are tested with arbitrary scalar coefficient.
The specialization square retains both scalar factors. -/
structure CompletedCompatibility (hc : G.IsICrystalline)
    (e : adamsSecond N p J ≃ₗ[B] linePower L (-1))
    (F : ∀ n : ℤ, B ⊗[Â] tatePower N k n ≃ₗ[B] linePower L n)
    (D : SpecializationFamily N k p J) : Prop where
  adams : IsAdamsLift N k p J β hc e
  comparison : F = tateFibreComparison N k p J e hc
  reduction : tateFibreReduction N k p J β e hc = D
  canonical : D = canonicalSpecialization k p J hc
  unitB : F 0 (1 ⊗ₜ[Â] tatePowerZero.symm 1) = (linePowerZero L).symm 1
  unitC :
    letI := residueAlgebra N p J
    D 0 ((1 : C) ⊗ₜ[Â] tatePowerZero.symm 1) = (linePowerZero Λ).symm 1
  mulB (m n : ℤ) (b : B) (x : tatePower N k m) (y : tatePower N k n) :
    F (m + n) (b ⊗ₜ[Â] tateMul hc m n (x ⊗ₜ y)) =
      lineMul L m n (F m (b ⊗ₜ[Â] x) ⊗ₜ F n (1 ⊗ₜ[Â] y))
  mulC (m n : ℤ) (c : C) (x : tatePower N k m) (y : tatePower N k n) :
    letI := residueAlgebra N p J
    D (m + n) (c ⊗ₜ[Â] tateMul hc m n (x ⊗ₜ y)) =
      lineMul Λ m n (D m (c ⊗ₜ[Â] x) ⊗ₜ D n (1 ⊗ₜ[Â] y))
  pairingB (n : ℤ) (b : B) (x : tatePower N k (-n)) (y : tatePower N k n) :
    linePairing L n (F (-n) (b ⊗ₜ[Â] x) ⊗ₜ F n (1 ⊗ₜ[Â] y)) =
      φ (tatePairing hc n (x ⊗ₜ y)) * b
  pairingC (n : ℤ) (c : C) (x : tatePower N k (-n)) (y : tatePower N k n) :
    letI := residueAlgebra N p J
    linePairing Λ n (D (-n) (c ⊗ₜ[Â] x) ⊗ₜ D n (1 ⊗ₜ[Â] y)) =
      residueMap N p J (tatePairing hc n (x ⊗ₜ y)) * c
  negOneB (b : B) (x : tatePower N k (-1)) :
    F (-1) (b ⊗ₜ[Â] x) = e (inverseTateAdams N k p J hc (b ⊗ₜ[Â] tatePowerNegOne hc x))
  negOneC (c : C) (x : tatePower N k (-1)) :
    letI := residueAlgebra N p J
    D (-1) (c ⊗ₜ[Â] x) = canonicalInverse N k p J hc (c ⊗ₜ[Â] tatePowerNegOne hc x)
  specialization (n : ℤ) (c : C) (b : B) (x : tatePower N k n) :
    letI := (π).toAlgebra
    letI := residueAlgebra N p J
    conormalFibrePower N p J β n (c ⊗ₜ[B] F n (b ⊗ₜ[Â] x)) = D n ((π b * c) ⊗ₜ[Â] x)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Every normalized lift for
the completed bounded prism gives both comparisons with all compatibilities.
This permits a distinguished lift to be supplied independently. -/
theorem completedCompatibility_of_adamsLift (hc : G.IsICrystalline)
    (e : adamsSecond N p J ≃ₗ[B] linePower L (-1)) (he : IsAdamsLift N k p J β hc e) :
    CompletedCompatibility N k p J hc e (tateFibreComparison N k p J e hc)
      (canonicalSpecialization k p J hc) where
  adams := he
  comparison := rfl
  reduction := tateFibreReduction_eq_canonical N k p J β e hc he
  canonical := rfl
  unitB := tateFibreComparison_unit N k p J e hc
  unitC := canonicalSpecialization_unit hc
  mulB := tateFibreComparison_mul N k p J e hc
  mulC := canonicalSpecialization_mul hc
  pairingB := tateFibreComparison_pairing N k p J e hc
  pairingC := canonicalSpecialization_pairing hc
  negOneB := tateFibreComparison_negOne N k p J e hc
  negOneC := canonicalSpecialization_negOne hc
  specialization := tateFibreComparison_specialization N k p J β e hc he

section Consequences

variable {N k p J}

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The reduction of any
Adams class, with arbitrary coefficient in C, is its logarithmic image
after derived reduction. -/
theorem CompletedCompatibility.adams_tmul
    {hc : G.IsICrystalline} {e : adamsSecond N p J ≃ₗ[B] linePower L (-1)}
    {F : ∀ n : ℤ, B ⊗[Â] tatePower N k n ≃ₗ[B] linePower L n}
    {D : SpecializationFamily N k p J} (h : CompletedCompatibility N k p J hc e F D)
    (c : C) (y : adamsSecond N p J) :
    letI := (π).toAlgebra
    conormalFibrePower N p J β (-1) (c ⊗ₜ[B] e y) =
      fibreLog N k p J (adamsDerivedReduction N k p J hc (c ⊗ₜ[B] y)) := by
  let := (π).toAlgebra
  have hmul {M : ModuleCat.{u} B} (z : M) :
      c • ((1 : C) ⊗ₜ[B] z) = c ⊗ₜ[B] z :=
    (TensorProduct.smul_tmul' c (1 : C) z).trans
      (congrArg (fun a : C => a ⊗ₜ[B] z) (mul_one c))
  let f := conormalFibrePower N p J β (-1)
  let g := (adamsDerivedReduction N k p J hc).trans (fibreLog N k p J)
  calc
    _ = c • f ((1 : C) ⊗ₜ[B] e y) :=
      (congrArg f (hmul (e y)).symm).trans (f.map_smul c _)
    _ = c • g ((1 : C) ⊗ₜ[B] y) := congrArg (c • ·) (h.adams y)
    _ = _ := (g.map_smul c _).symm.trans (congrArg g (hmul y))

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. In weight one the
comparison over C is obtained by applying the actual conormal quotient
to the comparison over B. -/
theorem CompletedCompatibility.quotient
    {hc : G.IsICrystalline} {e : adamsSecond N p J ≃ₗ[B] linePower L (-1)}
    {F : ∀ n : ℤ, B ⊗[Â] tatePower N k n ≃ₗ[B] linePower L n}
    {D : SpecializationFamily N k p J} (h : CompletedCompatibility N k p J hc e F D)
    (b : B) (x : tatePower N k 1) :
    letI := residueAlgebra N p J
    completedReduction J p (Submodule.Quotient.mk (linePowerOne L (F 1 (b ⊗ₜ[Â] x)))) =
      linePowerOne Λ (D 1 (π b ⊗ₜ[Â] x)) := by
  refine (completedFibrePower_one N p J _).symm.trans (congrArg (linePowerOne Λ) ?_)
  simpa only [mul_one] using h.specialization 1 1 b x

end Consequences

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207, (II.3.8.1.3). For every
normalized I-crystalline base and prime, one lift gives the two compatible
isomorphisms simultaneously in every signed weight. The fraction convention
and joint completion are arbitrary. Only the family over C is identified
here with the canonical one. -/
theorem exists_completedComparison (hc : G.IsICrystalline) :
    letI := residueAlgebra N p J
    ∃ (e : adamsSecond N p J ≃ₗ[B] linePower L (-1))
      (F : ∀ n : ℤ, B ⊗[Â] tatePower N k n ≃ₗ[B] linePower L n)
      (D : ∀ n : ℤ, C ⊗[Â] tatePower N k n ≃ₗ[C] linePower Λ n),
      CompletedCompatibility N k p J hc e F D := by
  obtain ⟨e, he⟩ := exists_adamsLift N k p J β hc
  exact ⟨e, tateFibreComparison N k p J e hc, canonicalSpecialization k p J hc,
    completedCompatibility_of_adamsLift N k p J hc e he⟩

end Masullo.ADIV.TateTwist
