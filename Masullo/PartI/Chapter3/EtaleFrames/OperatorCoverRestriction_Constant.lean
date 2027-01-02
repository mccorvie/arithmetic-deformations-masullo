module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Spectrum

/-!
# The constant source of affine descent

Paper: Complete I.3.5.3.1, pp. 102–103. Identify the constant diagram on a spectrum with restriction to the unique intersection.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.PrismaticSite AOmega.DirectComparison
open Stacks.DerivedFunctor

attribute [local instance] HasDerivedCategory.standard

namespace Restriction


open Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Foundations.PrismaticSite.AOmega
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "Sp(" E ")" => smoothSpec.obj (Opposite.op E)
local notation "Qb" => QBase.period c
local notation "W" => Ainf c

open Opposite

variable (A : smoothZ.FullSubcategory) (C : Type) [SmallCategory C]

local notation "Top(" A ")" => Functor.obj (Functor.const C) (spectrumTop A)
local notation "Ring(" A ")" => rings Sp(A) (spectrumCover A)

/-- The isomorphism given by restriction to the entire spectrum. -/
@[expose] def point : A ≅ (Ring(A)).obj (spectrumTop A) := by
  have := spectrumTop_restriction_iso A
  exact asIso (periodRestriction A (spectrumCover A) (spectrumTop A))

theorem point_hom :
    (point A).hom = periodRestriction A (spectrumCover A) (spectrumTop A) := rfl

/-- One-chart diagram repeated on the indexing category. -/
@[expose] def oneSide :=
  (Top(A)) ⋙ Ring(A) ⋙ qLowerComplex Qb

/-- Normalize the one-chart diagram to the complex of the original ring. -/
@[expose] def oneIso :
    oneSide c A C ≅ (Functor.const C).obj ((qLowerComplex Qb).obj A) :=
  Functor.constComp C (spectrumTop A) (Ring(A) ⋙ qLowerComplex Qb) ≪≫
    (Functor.const C).mapIso ((qLowerComplex Qb).mapIso (point A).symm)

theorem oneIso_app (i : C) :
    (oneIso c A C).hom.app i = (qLowerComplex Qb).map (point A).inv :=
  Category.id_comp _

end Restriction

end Masullo.Complete.EInfinity.CechLimit
