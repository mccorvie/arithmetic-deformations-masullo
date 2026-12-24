module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension
import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerPerfectoidProof

/-!
# Perfectoidness of the enlarged Kummer tower (discharged outright)

Originally declared as a `standard_result` citing Bhatt–Scholze,
*Prisms and prismatic cohomology*, arXiv:1905.08229v4, Theorem 17.2 proof,
pp. 117–118, footnote 22 (and Bhatt–Morrow–Scholze, *Integral p-adic Hodge
theory*, arXiv:1602.03148v3, §12.2, Theorem 12.1 proof), now proved outright
from standard Lean axioms only via `EnlargedKummerPerfectoidProof`.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open CategoryTheory Masullo.Foundations.PrismaticSite

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; Bhargav Bhatt and Peter Scholze,
*Prisms and prismatic cohomology*, arXiv:1905.08229v4, Theorem 17.2 proof,
pp. 117–118, footnote 22; see also Bhargav Bhatt, Matthew Morrow, and Peter Scholze,
*Integral p-adic Hodge theory*, arXiv:1602.03148v3, §12.2, Theorem 12.1 proof.
For a smooth `ℤ`-algebra `E` with a very small frame `F`, a characteristic-zero
perfectoid coefficient field `c : Cyclo p` with compatible `p`-power roots of
unity, and any finite set `s` of units containing `F.completedUnits (.period c)`,
the `p`-completed integral closure `Completed c (coeff c F) (periodUnits c F s)`
in the enlarged generic Kummer tower is integral perfectoid. -/
public theorem bs_17_2_enlargedKummer_perfectoid
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c))) :
    TauCeti.Perfectoid.IsIntegralPerfectoid p.val
      (Completed c (coeff c F) (periodUnits c F s)) :=
  bs_17_2_enlargedKummer_perfectoid_proved c F s

end Masullo.Foundations.PrismaticSite.EnlargedKummer
