module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralZero
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralConcentrated

/-!
# Invertibility of the normalized arc unit on the covering perfect tests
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


namespace Marked

open Simplicial AlgebraicTopology HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.Interpolation.NearbyCycles Descent Generic
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
variable (x : target P R ⟶ X) {U Y : (Reflection.tests p R).FullSubcategory} (f : U ⟶ Y)


local notation "W" => affineModel (pull x Y)
local notation "V" => affineModel x
local notation "N" => nerve x U.obj.point
local notation "M" => nerve (pull x Y) (residueMark Y)


open ArcTopology LiftConstants DerivedCategory

local notation "H" => DerivedCategory.homologyFunctor
local notation:max "K" r:arg => Functor.obj Q (fixedPresheaf P X r)
local notation:max "C₀" r:arg => modelCoefficients X ((Subtype.val p) ^ (PNat.val r))
local notation:max "B₀" r:arg => Functor.obj (arcSections X) (C₀ r)
local notation:max "m₀" r:arg => (Subtype.val p) ^ (PNat.val r)
local notation "𝒰" => PerfectChart.baseTest x
local notation "F" => perfectResidue p R
local notation "ρ" => perfectMarking p R
local notation "L" => PerfectChart.functions p.val

variable (o : P.obj.prism.Orientation)

private theorem source_zero (hp : DeltaRing.IsPerfect p.val A)
    (hm : Function.Bijective U.obj.point.mark)
    (he : (residueSequence p (laurentRing o.gen U)).ShortExact)
    (r : ℕ+) (n : ℤ) (hn : n ≠ 0) :
    IsZero (((H _ n).obj (K r)).obj (op V)) := by
  let C := laurentRing o.gen U
  have hc : IsLeftRegular (p.val : C) := by
    let := U.obj.point.delta
    exact Reflection.local_regular (p := p) (Completed.orbit p o.gen U.obj.ring) U.property
  let i := ClosedFibre.solubleIso _ (test_power p R o.gen U) hc he r.val n
  have hj : Mono ((m₀ r) • 𝟙 ((ClosedFibre.sections p).obj C)) :=
    (AddCommGrpCat.mono_iff_injective _).mpr
      (section_regular (m₀ r) (PrimeSpectrum (ModP C p.val)) (pow_ne_zero _ p.property.ne_zero))
  exact (ClosedFibre.reduced_zero _ _ hj n hn).of_iso
    (targetIso x o U.obj.point hp U.property hm r n ≪≫ i.symm)

private theorem target_zero (ht : _root_.IsAbsolutelyIntegrallyClosed
    ((Big.punctured p.val).obj (CommRingCat.of R))) (r : ℕ+) (n : ℤ) (hn : n ≠ 0) :
    IsZero (((H _ n).obj (B₀ r)).obj (op V)) := by
  rw [Big.punctured_obj] at ht
  let i := ((evalAt P X V).mapDerivedCategoryHomologyIso n).symm.app (B₀ r) ≪≫
    (H _ n).mapIso (arcSectionsValue X (m₀ r) (𝒰))
  exact (Acyclic.value_spec ht (m₀ r) n hn).of_iso i

/-- The actual arrow on a covering residue model, including when
its punctured completion is zero. -/
theorem arc_point (hp : DeltaRing.IsPerfect p.val A) (Y : (Reflection.tests p R).FullSubcategory)
    (he : (residueSequence p (laurentRing o.gen Y)).ShortExact)
    (ht : _root_.IsAbsolutelyIntegrallyClosed ((Big.punctured p.val).obj ((F).obj Y))) (r : ℕ+) :
    IsIso ((evalAt P X (affineModel (pull x Y))).mapDerivedCategory.map (fixedToConstants X o hp r)) := by
  let Z : (Reflection.tests p (residueAlg Y)).FullSubcategory :=
    ⟨⟨Y.obj.ring, residueMark Y⟩, Y.property⟩
  rw [ArcTopology.isIso_map_iff]
  intro n
  by_cases hn : n = 0
  · subst n
    exact arc_zero (U := Z) (pull x Y) o hp Function.bijective_id he r
  · exact (source_zero (U := Z) (pull x Y) o hp Function.bijective_id he r n hn).isIso
      (target_zero (pull x Y) ht r n hn) _

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
