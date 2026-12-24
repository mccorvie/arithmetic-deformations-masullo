module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension
import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerLiterature

/-!
# Enlarged Kummer closure Frobenius surjectivity

Paper: Complete Theorem I.3.5.3.1, p. 102; BS Theorem 17.2, pp. 117–118,
footnote 22; BMS §12.2, Theorem 12.1 proof.

Discharges `EnlargedKummer.ClosureFrobenius` for every finite generating-unit
enlargement `s ≥ F.completedUnits (.period c)` of a very small frame `F`,
via `bs_17_2_enlargedKummer_perfectoid` and `period_perfectoid_iff`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open CategoryTheory Masullo.Foundations.PrismaticSite

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BS Theorem 17.2, pp. 117–118,
footnote 22. The `p`-completed integral closure in the enlarged generic Kummer
tower is integral perfectoid. -/
theorem period_isIntegralPerfectoid
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c))) :
    TauCeti.Perfectoid.IsIntegralPerfectoid p.val
      (Completed c (coeff c F) (periodUnits c F s)) :=
  bs_17_2_enlargedKummer_perfectoid c F s

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BS Theorem 17.2, pp. 117–118,
footnote 22. Frobenius surjectivity modulo `p` on the integral closure `plus`
in the enlarged generic Kummer tower. -/
theorem period_closureFrobenius
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c))) :
    ClosureFrobenius c (coeff c F) (periodUnits c F s) :=
  (period_perfectoid_iff c F s).mp (bs_17_2_enlargedKummer_perfectoid c F s)

end Masullo.Foundations.PrismaticSite.EnlargedKummer
