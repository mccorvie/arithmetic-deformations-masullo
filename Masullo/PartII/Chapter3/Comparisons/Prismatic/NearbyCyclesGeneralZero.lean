module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralNormalized
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralIdentify

/-!
# Invertibility of the normalized arc unit on degree zero on soluble models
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

private theorem mark_comp (m : ℕ) :
    (L m).map ((ρ).app U).op.op ≫ (L m).map ((F).map f).op.op =
      (L m).map ((ρ).app Y).op.op := by
  rw [← Functor.map_comp]
  exact congrArg (L m).map (congrArg (fun t => Quiver.Hom.op (Quiver.Hom.op t)) (MarkedCover.mark f))

private theorem strip {B C D E G : AddCommGrpCat.{u}}
    (i : B ≅ C) (a : B ⟶ D) (j : D ≅ E) (v : E ⟶ G) (hv : IsIso v)
    (h : Function.Bijective (i.inv ≫ a ≫ j.hom ≫ v)) : IsIso a := by
  have h₁ := (ConcreteCategory.isIso_iff_bijective _).mpr h
  have h₂ := IsIso.of_isIso_comp_left i.inv (a ≫ j.hom ≫ v)
  exact IsIso.of_isIso_comp_right a (j.hom ≫ v)

variable (o : P.obj.prism.Orientation)

/-- Paper: Complete II.3.8.4.1, p. 211. In degree zero the normalized
arc unit is an isomorphism at every perfect model on which the closed
residue sequence is exact. -/
theorem arc_zero (hp : DeltaRing.IsPerfect p.val A)
    (hm : Function.Bijective U.obj.point.mark)
    (he : (residueSequence p (laurentRing o.gen U)).ShortExact) (r : ℕ+) :
    IsIso (((H _ 0).map (fixedToConstants X o hp r)).app (op V)) := by
  let v := (L (m₀ r)).map ((ρ).app U).op.op
  have hρ : IsIso ((ρ).app U) := (ConcreteCategory.isIso_iff_bijective _).mpr hm
  have hv : IsIso v := (L (m₀ r)).map_isIso ((ρ).app U).op.op
  let i := targetIso x o U.obj.point hp U.property hm r 0
  let j := (PerfectChart.sections X (m₀ r)).app (op (𝒰))
  let a := ((H _ 0).map (fixedToConstants X o hp r)).app (op V)
  let b := (sourceIso x r 0).symm ≪≫ (PerfectChart.scalars X (m₀ r)).app (op (𝒰))
  refine strip i a j v hv (ClosedFibre.normalized_bijective P.obj.prism o.ideal_eq hp.bijective U
    he r.val b _ ?_)
  intro Y f w z k hw
  have h := restrict_value x f o hp hm r w z hw
  have h₁ := normalized_restriction x (Y := Y) o hp r _ _ h
  exact (ConcreteCategory.congr_hom (mark_comp f (m₀ r)) (j.hom (a (i.inv w)))).trans h₁

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
