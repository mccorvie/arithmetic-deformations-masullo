module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Invert
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Masullo.Meta.StandardResult

/-!
# Cited literature result for the proper smooth constants-to-period comparison

Holds the owner-signed external literature theorem from B. Bhatt, M. Morrow,
and P. Scholze, *Integral p-adic Hodge theory* (Publ. Math. IHÉS 128, 2018),
Theorem 5.7 (`thm:etalevsAinfcohom`, local TeX lines 2148–2156), declared via
`public standard_result` so kernel checks and `#print axioms` track it
separately from open proof obligations.

No other declaration belongs in this module.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Standard result: B. Bhatt, M. Morrow, and P. Scholze, *Integral p-adic Hodge theory*
(Publ. Math. IHÉS 128, 2018), Theorem 5.7 (`thm:etalevsAinfcohom`, printed p. 47;
local `papers/bhatt-scholze/BMS/integralpadicHodge.tex`, lines 2148–2156, citing
P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, proof of Theorem 8.4).
For any smooth proper integral model `p : Y ⟶ Spec 𝒪[c.C]` over the valuation ring of
the complete algebraically closed mixed-characteristic perfectoid field `c.C` (so that
the formal generic fibre `D.rigid ≅ (Y_{c.C})^an` is a proper smooth rigid-analytic space
over `Spa(c.C, 𝒪[c.C])`), the canonical comparison morphism
`canonicalArrow c D : RΓ_et(D.rigid, ℤ_p) ⊗^L_{ℤ_p} A_inf ⟶ RΓ(D.rigid_proet, 𝔸_{inf})`
has a distinguished cone whose cohomology in every degree `i : ℤ` is killed by
`W(𝔪^♭) = {x ∈ A_inf | ∀ n, ¬IsUnit (x.coeff n)}`. -/
public standard_result bms_5_7_proper_smooth_constants_comparison
    {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    [AlgebraicGeometry.IsProper p] [AlgebraicGeometry.Smooth p]
    (D : Masullo.Foundations.PrismaticSite.Analytification.ModelCover p) :
    WittAnnihilation c D

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
