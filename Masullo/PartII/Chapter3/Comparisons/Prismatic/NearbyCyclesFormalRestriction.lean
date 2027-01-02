module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalFixed
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalSource
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalFibration

/-!
# The square under the integral constants

Complete II.3.8.4.1, p. 211. Both derived squares start with the same
map of single complexes. The fixed square is integral and the comparison
with the generic cochains takes place after reduction.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation.NearbyCycles Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FormalSections

attribute [local instance] HasDerivedCategory.standard restrictionAdditive homology

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

local notation:max "red" r:arg => FiniteFixed.derivedReduction ((Subtype.val p) ^ r)

/-- Paper: Complete II.3.8.4.1, p. 211. The two maps out of the constants
commute with a change of marking along any arrow of formal targets. -/
theorem formalMarked_square (o : P.obj.prism.Orientation)
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (g : target P S ⟶ target P R)
    (C : RelativeCech p R) (E : RelativeCech p S) (r : ℕ) :
    formalConstants o hp g r ≫ (red r).map (ResidueFibre.restriction p S o.gen) =
      (red r).map (ResidueFibre.restriction p R o.gen) ≫ formalMarked g E o.ideal_eq hp r := by
  have := pullPerfect_isContinuous g hp
  have := pullPerfect_isCocontinuous g hp
  obtain ⟨_, hlim, hcolim⟩ := pullPerfect_exact g hp
  let W := FixedNatural.model p R o.gen
  have k := congrArg (red r).map (fixed_square g _ _ (fibre_square g (e := o.gen)))
  erw [(red r).map_comp _ (ResidueFibre.restriction p S o.gen),
    (red r).map_comp (ResidueFibre.restriction p R o.gen), along_constants g o hp r,
    along_fibre g W, ← formalMarked_eq_formalFibreMap g (fibreData g o.gen) W C E o.ideal_eq hp r] at k
  exact k

end Masullo.Foundations.PrismaticSite.NearbyAssembly
