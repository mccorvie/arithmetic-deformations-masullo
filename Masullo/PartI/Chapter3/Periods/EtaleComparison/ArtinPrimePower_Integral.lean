module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.IntegralEtaleBetti
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.FieldTransferUnconditional
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinPrimePower_Assembly

/-!
# Integral étale–Betti comparison from Artin's map modulo p

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The argument from the
prime-coefficient input to the integral isomorphism, its two coordinate
formulas and naturality uses no literature axioms.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.EtaleComparison.PrimePowerArtin

open CategoryTheory AlgebraicGeometry HomologicalComplex
open Masullo.ADI.Scholze
open IntegralEtale (actualPi etalePullback)
open scoped TensorProduct

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {p : Nat.Primes} [Fact p.val.Prime] {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)}
  {X Y : Over Base(N)}

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The `ℤ_p`-linear integral
étale–Betti comparison isomorphism for fixed embeddings `e`, smooth proper
`g : Z ⟶ Base(N)`, and degree `n : ℕ`. -/
def etaleBetti_ofPrime (h : OnFibres p) (e : Embeddings p) (hg : Smooth g) (hp : IsProper g) (n : ℕ) :
    etaleCohomology p g n ≃ₗ[ℤ_[p.val]] (ℤ_[p.val] ⊗[ℤ] bettiCoh g n) :=
  etaleBetti e (ofPrime p h) hg hp n

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. The forward integral
étale–Betti comparison uses the specified proper base-change restrictions
through `ℚ̄` at every finite level `p^k`. -/
theorem bettiPi_etaleBetti_ofPrime (h : OnFibres p) (e : Embeddings p) (hg : Smooth g) (hp : IsProper g)
    (k n : ℕ) (y : etaleCohomology p g n) :
    bettiPi p g n k (etaleBetti_ofPrime h e hg hp n y) =
      (ofPrime p h).artinFinite hg hp k n
        (specifiedChangeClosed properRestriction e hp k n (actualPi p g n k y)) :=
  bettiPi_etaleBetti_of_properRestriction e (ofPrime p h) properRestriction hg hp k n y

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. The inverse integral
étale–Betti comparison on integral generators uses the specified proper
base-change restrictions through `ℚ̄` at every finite level `p^k`. -/
theorem actualPi_etaleBetti_symm_ofPrime (h : OnFibres p) (e : Embeddings p) (hg : Smooth g) (hp : IsProper g)
    (k n : ℕ) (x : bettiCoh g n) :
    actualPi p g n k ((etaleBetti_ofPrime h e hg hp n).symm (1 ⊗ₜ[ℤ] x)) =
      (specifiedChangeClosed properRestriction e hp k n).symm
        (((ofPrime p h).artinFinite hg hp k n).symm
          (homologyMap (Coefficients.reduction (singularChains g) p k) n x)) :=
  actualPi_etaleBetti_symm_of_properRestriction e (ofPrime p h) properRestriction
    hg hp k n x

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Functoriality of the integral
étale–Betti comparison for every morphism `f : X ⟶ Y` of smooth proper schemes
over `Base(N)`. -/
theorem etaleBetti_naturality_ofPrime (h : OnFibres p) (e : Embeddings p)
    (s : Smooth X.hom) (t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (n : ℕ) :
    (etaleBetti_ofPrime h e s hX n).toLinearMap ∘ₗ etalePullback p n f =
      (bettiPullback n f).baseChange ℤ_[p.val] ∘ₗ
        (etaleBetti_ofPrime h e t hY n).toLinearMap :=
  etaleBetti_naturality e (ofPrime p h) s t hX hY f n

end Masullo.Complete.BettiLattices.EtaleComparison.PrimePowerArtin
