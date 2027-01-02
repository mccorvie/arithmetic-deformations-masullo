module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesPerfectTarget_Integral
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineBridge
public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBPerfectPrism_Target

/-!
# The perfect prism under the completed Adams base

The image of the original equation generates the target ideal. Thus we may
use this orientation and the perfectoid quotient without adding either as
a hypothesis on a morphism to a perfect prism.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectTarget

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison
open AlgebraicGeometry Masullo.ADIV Masullo.ADIV.PrimeComparison.Prismatic

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
variable {S : Type u} [CommRing S] {G : GlobalPrism S} (N : Normalization G)

variable (a : completedBP p N ⟶ P)

/-- Paper: Complete II.3.8.4.1, p. 211. A generator of the target ideal
obtained from the normalization on the original base. -/
@[expose] def orientation : P.obj.prism.Orientation where
  gen := a.hom.toRingHom (toCompletedBase G p (N.d p))
  ideal_eq := KpBMarked.image_generates a.hom

include a in
/-- Paper: Complete II.3.8.4.1, p. 211. The perfect target of a map out of
the completed Adams base has integral perfectoid quotient. -/
theorem adams_integral (hp : DeltaRing.IsPerfect p.val P.obj.carrier) :
    Perfectoid.IsIntegralPerfectoid p.val (P.obj.carrier ⧸ P.obj.prism.ideal) :=
  integral P.obj.prism (orientation N a) hp

section Unbundled

variable {B' : Type u} [CommRing B'] [DeltaRing p.val B'] {T : Prism p.val B'}
  (g : Prism.Hom (completedBP p N).obj.prism T)

/-- Paper: Complete II.3.8.4.1, p. 211. The target of the given morphism
to a perfect prism is bounded, by the same argument as for the affine
comparison. -/
@[expose] def bundle (hp : DeltaRing.IsPerfect p.val B') : BP.{u} p.val :=
  ⟨PrismCat.of T, (KpBMarked.imageTarget g hp).bounded⟩

/-- The original morphism in the full subcategory of bounded prisms. -/
@[expose] def arrow (hp : DeltaRing.IsPerfect p.val B') : completedBP p N ⟶ bundle N g hp := ⟨g⟩

/-- The generator used in the sheaf calculation is the one in the affine formula. -/
theorem orientation_eq (hp : DeltaRing.IsPerfect p.val B') :
    (orientation N (arrow N g hp)).gen = (KpBMarked.imageTarget g hp).e := rfl

end Unbundled

end Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectTarget
