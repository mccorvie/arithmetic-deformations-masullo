module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalCoefficients
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalFibre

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

variable [(pullPerfect g).op.IsContinuous (LiftConstants.testTopology p S)
    (LiftConstants.testTopology p R)]
    [(pullPerfect g).op.IsCocontinuous (LiftConstants.testTopology p S)
    (LiftConstants.testTopology p R)]

open LiftConstants FixedNatural

local instance restrictionAdditive : (formalSheafRestriction g).Additive :=
  pushAdditive U (J S) (J R)

/-- Transport the sheafified coefficients using the unit of sheafification. -/
@[expose] def fibreData (e : P.obj.carrier) : FormalFibreData g (e := e) where
  injective _ h := ((U).sheafPushforwardContinuous AddCommGrpCat.{u+1} (J S) (J R)).injective_obj_of_injective h
  comparison := ((sheafifyIso.{u+1} U (J S) (J R)).app (FixedRecovery.coefficients p R e)).symm
  unit := sheafifyIso_inv_unit.{u+1} U (J S) (J R) _

end Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections
