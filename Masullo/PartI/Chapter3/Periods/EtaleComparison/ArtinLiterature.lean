module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ClassicalSiteComparisonClosure_Torsion
import Masullo.Meta.StandardResult

/-!
# Cited literature result for the complex étale–classical comparison

Holds the owner-signed external literature theorem from SGA 4 III, Exposé XVI,
Théorème 4.1 (proper structure morphism case for abelian torsion sheaves),
declared via `public standard_result` so kernel checks and `#print axioms`
track it separately from open proof obligations.

No other declaration belongs in this module.
-/

noncomputable section

namespace Masullo.Complete.BettiLattices.EtaleComparison

/-- Standard result: SGA 4 III, Exposé XVI, Théorème 4.1, printed pp. 232–233
(local scan pp. 235–236; proof of the proper case on pp. 234–240).
For any proper morphism `s : X ⟶ Spec ℂ` of schemes and any abelian torsion
sheaf `F` on the small étale site of `X`, the canonical relative comparison
morphism `ε^* R^n s_* F ⟶ R^n (s^{an})_* (ε^* F)` between the algebraic étale
and complex classical sites is an isomorphism in every degree `n : ℕ`. -/
public standard_result sga4_xvi_4_1_proper :
    ProperStructureComparison

end Masullo.Complete.BettiLattices.EtaleComparison
