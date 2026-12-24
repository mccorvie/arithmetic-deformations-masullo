module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Pasting
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Betti

/-!
# Comparing two specified classes in the generic period cohomology

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The equality in the generic
fibre is formulated entirely with forward maps from the two sides. It does
not require either of the two invertibility hypotheses.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaMaster

open CategoryTheory AlgebraicGeometry EtaleComparison IntegralEtale
open scoped TensorProduct

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p}
  {a : AnalyticData N p} {Z : Scheme.{0}} {g : Z ⟶ Base(N)}

local notation "T" => Localization.Away (PeriodData.μ d)
local instance testLaurent : Algebra L(N) T := d.toTp.toAlgebra
local instance testPadic : Algebra ℤ_[p.val] T := (ProperBeta.padicScalars d).toAlgebra

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Equality in the common
target of the formal comparison and the constants map. -/
@[expose] def agree {s : Smooth g} {h : IsProper g} (m : Maps d g a s h)
    (e : Embeddings p) (A : ArtinFiniteComparison p) (n : ℕ)
    (x : QY g s n) (y : T ⊗[L(N)] VY g n) : Prop :=
  m.qMap n (coefficientLeg d g s h n (1 ⊗ₜ[L(N)] x)) =
    m.bmsMap n ((analyticEquiv p g (a.cover g h) n (a.finite g h n)).baseChange
      ℤ_[p.val] T _ _ ((bettiLeg d g e A s h n).symm y))

/-- Cancellation identifies the image of the q-class under this very comparison. -/
theorem beta_of_agree (m : NaturalMaps d a) (hq : m.QIso) (hb : m.BMSIso)
    (e : Embeddings p) (A : ArtinFiniteComparison p) (s : Smooth g) (h : IsProper g)
    (n : ℕ) (x : QY g s n) (y : T ⊗[L(N)] VY g n)
    (he : agree (m.app g s h) e A n x y) :
    beta d g (m.assemble hq hb) e A s h n (1 ⊗ₜ[L(N)] x) = y := by
  rw [beta_nat, NaturalMaps.assemble_beta, LinearEquiv.trans_apply]
  apply (bettiLeg d g e A s h n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply ((analyticEquiv p g (a.cover g h) n (a.finite g h n)).baseChange
    ℤ_[p.val] T _ _).injective
  apply (hb g s h n).1
  exact ((m.app g s h).comparison_spec (hq g s h) n (hb g s h n) _).trans he

end Masullo.Complete.BettiLattices.ProperBetaMaster
