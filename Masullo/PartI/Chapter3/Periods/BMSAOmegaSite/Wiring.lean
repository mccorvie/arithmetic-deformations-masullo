module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite
public import Masullo.Foundations.PrismaticSite.Wiring

/-!
# Safe Phase 5 wiring of `BMSAOmegaSite` to signed Bhatt–Scholze Remark 16.16

Discharges `[SmallEnvelopes]` and `[IsIso (smallRes ...)]` in `labelledToSite`,
`isoViaSmallRes`, and `taylorToSite` using the owner-signed `bs_16_10_smallEnvelopes`
and `bs_16_16`. Does **not** wire `bs_17_2` (consumers of `periodMapDerived` keep
their explicit hypothesis).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Scholze.ToricNerve Masullo.ADII.Higher

attribute [local instance] HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BS Remark 16.16, p. 113.
Wired `labelledToSite` discharging `IsIso (smallRes ...)` from `bs_16_16`. -/
@[expose] def labelledToSite_wired {R : Type} [CommRing R] [Algebra (Polynomial ℤ) R] {l : ℕ}
    {V : ToricPresentation l R} (q : Equations V)
    (A : smoothZ.FullSubcategory)
    (φ : (R ⧸ Ideal.span {algebraMap (Polynomial ℤ) R h}) ≃+* A.obj)
    (t : QPresentation (.period c) A) [SmallEnvelopes (.period c) A t]
    (n : labelledPeriod c q ≅ nerveTotal (smallNerve (.period c) A t)) :
    (taylorOverPeriod c).obj A ≅ (qSections (.period c)).obj A :=
  letI := smallRes_isIso_period c A t
  labelledToSite c q A φ t n

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BS Remark 16.16, p. 113.
Wired `isoViaSmallRes` over `QBase.period c` discharging `IsIso (smallRes ...)` from `bs_16_16`. -/
@[expose] def isoViaSmallRes_period_wired
    (t : ∀ R : smoothZ.FullSubcategory, QPresentation (.period c) R)
    [∀ R, SmallEnvelopes (.period c) R (t R)]
    (F : smoothZ.FullSubcategory ⥤ DerivedCategory (ModuleCat.{1} (QBase.period c).ring))
    (n : ∀ R, F.obj R ≅ nerveTotal (smallNerve (.period c) R (t R)))
    (h : compatibleTotals F (qSections (.period c))
      (fun R => nerveTotal (smallNerve (.period c) R (t R)))
      (fun R => smallRes (.period c) R (t R)) n) :
    F ≅ qSections (.period c) :=
  letI : ∀ R, IsIso (smallRes (.period c) R (t R)) := fun R => smallRes_isIso_period c R (t R)
  isoViaSmallRes (.period c) t F n h

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BS Remark 16.16, p. 113.
Wired `taylorToSite` discharging `IsIso (smallRes ...)` from `bs_16_16`. -/
@[expose] def taylorToSite_wired
    (t : (R : smoothZ.FullSubcategory) → QPresentation (.period c) R)
    [∀ R, SmallEnvelopes (.period c) R (t R)]
    (n : (R : smoothZ.FullSubcategory) →
      (taylorOverPeriod c).obj R ≅ nerveTotal (smallNerve (.period c) R (t R)))
    (hn : smallCompatible (.period c) t (taylorOverPeriod c) n) :
    taylorOverPeriod c ≅ qSections (.period c) :=
  letI : ∀ R, IsIso (smallRes (.period c) R (t R)) := fun R => smallRes_isIso_period c R (t R)
  taylorToSite c t n hn

end Masullo.Foundations.PrismaticSite

end
end
