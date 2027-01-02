module

public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeFrame

/-!
# The comparison from pro-étale décalage to derived formal sections

Apply the Mayer–Vietoris proof for principal opens on the given frame.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Paper: BMS Theorem 9.4(iii) and Proposition 9.14, pp. 70, 79–80.
The actual comparison after décalage is invertible for the smooth
formal model associated to a very small frame, including the empty case. -/
public theorem bms_9_4_iii_proEtale_to_formalSections
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj) :
    CategoryTheory.IsIso (proEtaleToFormalSections c (smoothModel c E)) :=
  WholeFrame.formalSections c F

end Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison
