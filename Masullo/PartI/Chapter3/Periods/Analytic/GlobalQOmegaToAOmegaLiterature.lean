module

public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison
import Masullo.Meta.StandardResult

/-!
# Cited literature result for the BMS Prop. 9.14 presheaf-to-sheaf comparison

Holds the owner-signed narrow Leg-2 fallback from B. Bhatt, M. Morrow, and
P. Scholze, *Integral p-adic Hodge theory* (Publ. Math. IHÉS 128, 2018),
Theorem 9.4(iii) / Proposition 9.14 (`thm:AOmegavsdRWLocal` / `prop:AOmegaallthesame`,
local TeX lines 3335–3339 and 3777–3810), declared via `public standard_result`
so kernel checks and `#print axioms` track it separately from open proof obligations.

No other declaration belongs in this module.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Standard result: B. Bhatt, M. Morrow, and P. Scholze, *Integral p-adic Hodge theory*
(Publ. Math. IHÉS 128, 2018), Theorem 9.4(iii) / Proposition 9.14 (`thm:AOmegavsdRWLocal` /
`prop:AOmegaallthesame`, printed pp. 70, 79–80; local
`papers/bhatt-scholze/BMS/integralpadicHodge.tex`, lines 3335–3339 and 3777–3810).
For a smooth framed ℤ-algebra `E` equipped with `F : VerySmallFrame E.obj` (ensuring
smallness of its p-completed formal model `smoothModel c E` over `𝒪[c.C]`), the canonical
derived Zariski sheafification-unit comparison
`proEtaleToFormalSections c (smoothModel c E) : Lη_μ RΓ(X_proet, 𝔸_{inf}) ⟶ RΓ(Spf R, AΩ)`
is an isomorphism in `D(A_inf)`. -/
public standard_result bms_9_4_iii_proEtale_to_formalSections
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj) :
    CategoryTheory.IsIso (proEtaleToFormalSections c (smoothModel c E))

end Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison
