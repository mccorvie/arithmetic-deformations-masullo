module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesPerfectTarget
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.GeneralBase

/-!
# Nearby cycles for a scheme over the original special fibre

The special fibre is unchanged by joint completion. Use the original
scheme, its smooth structure map and the given perfect base change.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectTarget

open CategoryTheory Opposite TauCeti AlgebraicGeometry
open Masullo.ADIV Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.Prismatic
open Masullo.ADIV.CompletedSupplements
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {A : Type u} [CommRing A]
  {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  {N : AllOrders.Normalized G} (J : JointCompletion N)

local instance smoothOriginal : Smooth (J.structureMap f) :=
  (J.smooth_structureMap_iff f).mpr inferInstance

local notation "N₀" => JointCompletion.normalization J
local notation "f₀" => JointCompletion.structureMap J f

/-- Paper: Complete II.3.8.4.1, p. 211. Nearby cycles for every smooth
scheme over the original special fibre, any morphism from the completed
Adams prism to a perfect prism and every positive coefficient level. -/
@[expose] def jointOfPerfect {B' : Type u} [CommRing B'] [DeltaRing p.val B']
    {T : Prism p.val B'} (g : Prism.Hom (completedBP p N₀).obj.prism T)
    (h : DeltaRing.IsPerfect p.val B') (r : ℕ+) :
    let Y' := bc (arrow N₀ g h) (adamsOver p N₀ f₀)
    let hs := adamsBaseChange_smooth N₀ f₀ (arrow N₀ g h)
    Rpsi (bundle N₀ g h) h Y' hs r ≅
      fixedAt (bundle N₀ g h) Y' hs r (orientation N₀ (arrow N₀ g h)) :=
  ofPerfect N₀ f₀ g h r

variable {Z : Scheme.{u}} (d : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth d]
  (i : Z ⟶ X)

local notation "d₀" => JointCompletion.structureMap J d

/-- A map over the original special fibre is over the completed one. -/
theorem joint_over (w : i ≫ f = d) : i ≫ f₀ = d₀ := by
  rw [JointCompletion.structureMap, ← Category.assoc, w]
  rfl

end Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectTarget
