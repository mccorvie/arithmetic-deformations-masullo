module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockEnvelopeExistence
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_Imports

/-!
# Restriction to the small nerve of the period presentation

Complete, Theorem I.3.5.3.1, p. 102, and BS, Theorem 16.14 and Remark 16.16,
pp. 111–113. Restriction of the derived sections of the q-crystalline
structure sheaf to the nerve of the actual completed period blocks is an
isomorphism.

The printed argument compares the free δ-nerve and the small nerve through
classical crystalline cohomology at q = 1. We use instead that one block of
δ-constant lifts can be adjoined to every pointed test, with a unit which is
linearly split on coefficients in a natural way under each fixed test. This
is proved over every base in `SmallResComparison_Adjoin`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory TauCeti
open Masullo.ADII Masullo.ADII.Scholze ToricNerve PeriodEnvelope
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime]

/-- Paper: BS Remark 16.16, p. 113. The nerve of the integer point is the
constant diagram at the base test, and restriction to it is an isomorphism. -/
theorem smallRes_isIso_integer (b : QBase p) [IsAdicComplete (Ideal.span {(p.val : b.V)}) b.V] :
    IsIso (@smallRes _ _ b integerPoint (emptyPresentation b) (integerEnvelopes b)) :=
  @smallRes_isIso _ _ b integerPoint (emptyPresentation b) (integerEnvelopes b)

variable (c : Cyclo p) [PeriodPair c]

/-- Paper: BS Remark 16.16, p. 113. The integer point over the period base. -/
theorem smallRes_isIso_integer_period :
    IsIso (@smallRes _ _ (.period c) integerPoint (emptyPresentation (.period c))
      (@integerEnvelopes _ _ (.period c) c.adic)) :=
  @smallRes_isIso_integer _ _ (.period c) c.adic

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, and BS Remark 16.16,
pp. 112–113. Restriction to the nerve of the completed period blocks of a
labelled presentation is an isomorphism. The envelopes are the actual period
rings and not chosen ones. -/
theorem smallRes_isIso_present {R : Type} [CommRing R] [Algebra S R] {l : ℕ}
    {V : ToricPresentation l R} (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    IsIso (@smallRes _ _ (.period c) A (present c q A φ) (periodEnvelopes c q A φ)) :=
  @smallRes_isIso _ _ (.period c) A (present c q A φ) (periodEnvelopes c q A φ)

end Masullo.Foundations.PrismaticSite
