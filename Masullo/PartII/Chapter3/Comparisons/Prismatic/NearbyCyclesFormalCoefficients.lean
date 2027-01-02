module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalSections
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalFibration
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalCone

/-!
# The residue sequence under a change of formal markings

Complete II.3.8.4.1, p. 211. The two copies of the completed coefficients
use the same sheafification comparison. The first term gives the single
complex used on both sides of the comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation.NearbyCycles Masullo.ADIV.Interpolation.NearbyCycles.Descent
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough pushAdditive

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (g : target P S ⟶ target P R) {e : P.obj.carrier}

local notation "U" => Functor.op (pullPerfect g)
local notation:max "J" A:arg => LiftConstants.testTopology p A
local notation:max "L" T:arg => Functor.sheafPushforwardContinuous U T (J S) (J R)
local notation:max "Δ" A:arg => ResidueFibre.sheafSequence p A e

variable [(pullPerfect g).op.IsContinuous (LiftConstants.testTopology p S)
    (LiftConstants.testTopology p R)]
    [(pullPerfect g).op.IsCocontinuous (LiftConstants.testTopology p S)
    (LiftConstants.testTopology p R)]

open LiftConstants

local notation:max "seq" T:arg => integralSequence p T e

variable (e) in
/-- The same isomorphism in both copies of the Laurent coefficients. -/
@[expose] def column :
    (L AddCommGrpCat.{u+1}).obj (Δ R).X₂ ⟶ (Δ S).X₂ :=
  (sheafifyIso.{u+1} U (J S) (J R)).hom.app (seq R).X₂

variable (e) in
/-- Restriction of tilted locally constant functions. -/
@[expose] def constants :
    (L AddCommGrpCat.{u+1}).obj (Δ R).X₁ ⟶ (Δ S).X₁ :=
  (sheafifyIso.{u+1} U (J S) (J R)).hom.app (seq R).X₁

theorem first_comm :
    (L AddCommGrpCat.{u+1}).map (Δ R).f ≫ column g e = constants g e ≫ (Δ S).f :=
  (sheafifyIso.{u+1} U (J S) (J R)).hom.naturality (seq R).f

theorem operator_comm :
    (L AddCommGrpCat.{u+1}).map (Δ R).g ≫ column g e = column g e ≫ (Δ S).g :=
  (sheafifyIso.{u+1} U (J S) (J R)).hom.naturality (seq R).g

variable (e) in
/-- The single complex common to the generic and Frobenius comparisons. -/
@[expose] def sourceMap :
    (reindex g).obj (ResidueFibre.source (Δ R)) ⟶ ResidueFibre.source (Δ S) :=
  ObjectProperty.homMk (singleChange (L AddCommGrpCat.{u+1}) (constants g e))

variable (e) in
/-- Restriction on the actual shifted cone of one minus Frobenius. -/
@[expose] def fibreMap :
    (reindex g).obj (ResidueFibre.fibre (Δ R)) ⟶ ResidueFibre.fibre (Δ S) :=
  ObjectProperty.homMk (coneChange (L AddCommGrpCat.{u+1}) _ _
    (singleChange (L AddCommGrpCat.{u+1}) (column g e))
    (singleChange_comm (L AddCommGrpCat.{u+1}) (Δ R).g (Δ S).g (operator_comm g)))

/-- Paper: Complete II.3.8.4.1, p. 211. The short-complex comparison is
natural before passing to derived sections. -/
theorem fibre_square :
    sourceMap g e ≫ ResidueFibre.comparison (Δ S) =
      (reindex g).map (ResidueFibre.comparison (Δ R)) ≫ fibreMap g e := by
  apply ObjectProperty.hom_ext
  exact into_change (L AddCommGrpCat.{u+1}) (Δ R).f (Δ R).g (Δ R).zero (Δ S).f (Δ S).g (Δ S).zero
    (constants g e) (column g e) (first_comm g) (operator_comm g)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections
