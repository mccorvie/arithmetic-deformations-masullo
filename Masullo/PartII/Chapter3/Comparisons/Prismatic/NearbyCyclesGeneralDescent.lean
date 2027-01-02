module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChart
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPerfect
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralTransfer

/-!
# Recovery of the fixed presheaf from perfect residue models
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal


namespace PerfectChart

open Simplicial AlgebraicTopology HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles Descent
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (x : target P R ⟶ X) (o : P.obj.prism.Orientation) (D : RelativeCech p R)

local notation "V" => affineModel x
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
local notation "S" => Coherent.chart D ⋙ Reflection.reflect (p := p) R o.ideal_eq

theorem fixed_negative (r : ℕ+) (i : ℤ) (hi : i < -1) :
    IsZero ((fixedPresheaf P X r).X i) := by
  rw [fixedPresheaf_eq]
  exact Total.finite_negative _ _ _ hi

/-- Paper: Complete II.3.8.4.1, p. 211. The actual augmentation of the
fixed presheaf from a smooth affine to the perfected Čech presentation
is a quasi-isomorphism after totalization. -/
theorem fixed_recovers [Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R]
    (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    Total.recovers (Marked.augment x (S)) (fixedPresheaf P X r) :=
  (Marked.recovers_iff x (S) o hp r).mpr (left_quasi x o D hp r)

/-- A comparison with a resolution can now be tested on the perfect
terms and on the rows of the resolution. -/
theorem compare_on_affine [Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R]
    (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+)
    {Y : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})}
    (f : DerivedCategory.Q.obj (fixedPresheaf P X r) ⟶ Y)
    (I : CochainComplex ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1}) ℕ)
    [∀ n, Injective (I.X n)] (e : Y ≅ DerivedCategory.Q.obj (I.extend embeddingUpNat))
    (hi : ∀ n, QuasiIso ((Total.sectionMap (Marked.augment x (S)) AddCommGrpCat.{u+1}).app (I.X n)))
    (h : ∀ i, IsIso ((evalAt P X (affineModel (Marked.pull x ((S).obj i)))).mapDerivedCategory.map f)) :
    IsIso ((evalAt P X V).mapDerivedCategory.map f) :=
  Total.derived_of_recovers (Marked.augment x (S)) f e (fixed_negative r)
    (fixed_recovers x o D hp r) hi h

end PerfectChart


end Masullo.Foundations.PrismaticSite.NearbyAssembly
