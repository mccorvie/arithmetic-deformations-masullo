module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.FieldTransfer
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.SeparablyClosedFieldExtension

/-!
# Unconditional proper base change for field transfer (Stacks Tag 0DDG)

Paper: Complete proof of Theorem I.3.5.3.2, p. 103; Stacks Project, Tag 0DDG.

Discharges `FieldTransfer.ProperRestriction` unconditionally using Stacks Tag 0DDG
(`bijective_etaleCohomologyRestrictionMap_scalarExtensionFst_of_isProper`), yielding
unconditional bijectivity of the p-adic and complex restriction maps and unconditional
identification of `changeClosed`.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.EtaleComparison

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard CategoryTheory.HasExt.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {Y : Scheme.{0}} {g : Y ⟶ Base(N)} {p : Nat.Primes}

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103; Stacks Project, Tag 0DDG.
Unconditional proper base change for torsion étale sheaves along extensions of
separably closed fields over ℚ̄, discharging `ProperRestriction`. -/
theorem properRestriction : ProperRestriction := by
  intro K _ _ _ U f _ F hF n
  exact Stacks.EtaleCohomology.bijective_etaleCohomologyRestrictionMap_scalarExtensionFst_of_isProper.{0, 2}
    (AlgebraicClosure ℚ) K f F hF n

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. Unconditional bijectivity
of the p-adic proper base-change restriction map from the ℚ̄-fibre. -/
theorem restrictPadic_bijective_unconditional (e : Embeddings p)
    (hp : IsProper g) (k n : ℕ) : Function.Bijective (restrictPadic e g k n) :=
  restrictPadic_bijective properRestriction e hp k n

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. Unconditional bijectivity
of the complex proper base-change restriction map from the ℚ̄-fibre. -/
theorem restrictComplex_bijective_unconditional (e : Embeddings p)
    (hp : IsProper g) (k n : ℕ) : Function.Bijective (restrictComplex e g k n) :=
  restrictComplex_bijective properRestriction e hp k n

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. Unconditional identification
of `changeClosed` with inverse restriction on the p-adic side followed by restriction
on the complex side, discharging `ProperRestriction` via Stacks Tag 0DDG. -/
theorem changeClosed_eq (e : Embeddings p) (hp : IsProper g) (k n : ℕ) :
    changeClosed e hp k n =
      (AddEquiv.ofBijective _ (restrictPadic_bijective_unconditional e hp k n)).symm.trans
        (AddEquiv.ofBijective _ (restrictComplex_bijective_unconditional e hp k n)) :=
  changeClosed_eq_of_properRestriction properRestriction e hp k n

end Masullo.Complete.BettiLattices.EtaleComparison
