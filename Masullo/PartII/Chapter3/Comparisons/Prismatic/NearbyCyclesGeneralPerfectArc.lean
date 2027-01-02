module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPoint
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralDetection
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralLocalSource
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralLocalTarget

/-!
# The normalized arc comparison on all perfect residue models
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

open ArcTopology WithInitial
local notation "𝒲" => WithInitial (𝒫)ᵒᵖᵒᵖ
local notation "T" => FixedRecovery.simplices o.ideal_eq D

attribute [local instance] sheafify_large resolutions_large
open DerivedCategory FixedResidue

local notation "ℛ" =>
  (Equivalence.functor (opOpEquivalence (𝒫)) ⋙ Marked.residueModels x)
local notation "𝒥" => LiftConstants.testTopology p R
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ

/-- Paper: Complete II.3.8.4.1, p. 211. The normalized arc unit is an
isomorphism on every perfect residue model in the marked diagram. -/
theorem arc_on_perfect (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+)
    (Y : (Reflection.tests p R).FullSubcategory) :
    IsIso ((evalAt P X (affineModel (Marked.pull x Y))).mapDerivedCategory.map
      (fixedToConstants X o hp r)) := by
  let E := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (ℛ)
  let g := fixedToConstants X o hp r
  have h (Z : (𝒫)ᵒᵖᵒᵖ) := NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso E
    ((evaluation _ AddCommGrpCat.{u+1}).obj Z)) g
  have hi : IsIso (E.mapDerivedCategory.map g) := by
    refine detect (𝒥) _ (local_source x o hp r) (local_target x hp (p.val ^ r.val)) fun Z => ?_
    obtain ⟨W, f, hf, he, ht⟩ := ClosedFibre.common_cover P.obj.prism o.ideal_eq hp.bijective Z.unop
    exact ⟨op W, f.op, LiftConstants.test_cover f hf,
      (h (op (op W))).mpr (Marked.arc_point x o hp W he ht r)⟩
  exact (h (op (op Y))).mp (Functor.map_isIso _ (E.mapDerivedCategory.map g))

include D in
/-- The perfected Čech reduction with all its terms discharged. -/
theorem arc_with_cech [Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R]
    (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    IsIso ((evalAt P X V).mapDerivedCategory.map (fixedToConstants X o hp r)) :=
  arc_on_affine x o D hp r (fun _ => arc_on_perfect x o hp r _)

end PerfectChart


end Masullo.Foundations.PrismaticSite.NearbyAssembly
