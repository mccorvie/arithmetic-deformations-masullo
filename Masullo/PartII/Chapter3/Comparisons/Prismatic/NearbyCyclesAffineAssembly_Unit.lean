module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly

/-!
# Comparison of the two unit calculations

Complete, Theorem II.3.8.4.1, p. 211. Both sides are evaluated on the same
scalar cone. We record exactly which identifications of the two integral
sections would give preservation of the constant map.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open NearbyLaurent NearbyCoverage NearbyRoof NearbyIntegral
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FiniteFixed CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard

universe u

section

variable {C : Type*} [Category* C] {A B D E F G H I J : C}

private theorem unit_iff {x : A ⟶ B} {y : B ⟶ D} {a : D ⟶ E}
    {b : F ⟶ E} (s : A ≅ I) (t : F ≅ I) (k : J ≅ F)
    (i : E ≅ G) (j : H ≅ G) (w : J ⟶ H)
    (h : x ≫ y ≫ a = s.hom ≫ t.inv ≫ b) :
    x ≫ y ≫ a ≫ i.hom ≫ j.inv = s.hom ≫ t.inv ≫ k.inv ≫ w ↔
      k.hom ≫ b ≫ i.hom = w ≫ j.hom := by
  rw [← assoc y a, ← assoc x, h]
  simp only [assoc, cancel_epi]
  rw [← cancel_mono j.hom, assoc, assoc, Iso.inv_hom_id, comp_id, assoc, Iso.eq_inv_comp]

private theorem extend_one {x : A ⟶ B} {y : B ⟶ G} {v : G ⟶ D} {z : A ⟶ E} {w : E ⟶ D}
    (t : D ⟶ F) (h : x ≫ y ≫ v = z ≫ w) :
    x ≫ y ≫ v ≫ t = z ≫ w ≫ t := by
  rw [← assoc y, ← assoc, h, assoc]

end

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}
    {o : P.obj.prism.Orientation} (V : EtaleLaurentChart X o)

local notation:max "red" r:arg => FiniteFixed.derivedReduction ((Subtype.val p) ^ r)
local notation "ev" => evalAt P X (affineModel V.chart.toTarget)

/-- The common scalar source of the two sections of one, expressed on the cone
used by the presheaf unit. -/
def scalarCone (m : ℕ) :
    (derivedReduction m).obj FixedNatural.scalar.{u} ≅
      Q.obj (mappingCone (m • 𝟙 ((CochainComplex.singleFunctor AddCommGrpCat.{u+1} 0).obj
        (AddCommGrpCat.of (ULift.{u+1} ℤ))))) :=
  (derivedReduction m).mapIso (Q.mapIso ((singleExt _).app FixedNatural.integers.{u})) ≪≫
    (derivedReductionIso m).app _

/-- The class of one on the original Laurent terms in the same coordinates
as the marked fixed section. -/
def laurentOne (r : ℕ+) : (red r.val).obj FixedNatural.scalar.{u} ⟶
    FixedNatural.value V.chart.laurent.frob (p.val ^ r.val) :=
  (scalarCone (p.val ^ r.val)).hom ≫ Q.map (affineValueOne V.chart.toTarget V.chart.laurent r) ≫
    (valueIso V r).hom

/-- Under the specified comparison the actual étale class of one passes through
the map from the tilted constants, followed by the fixed-side comparison. -/
theorem etaleToValue_one (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ) :
    letI := V.smooth
    GenericNatural.etaleOne P.obj.prism V.chart.ring r ≫ (etaleToValue V hp r).hom =
      GenericNatural.constantsOne P.obj.prism V.chart.ring o.ideal_eq hp.bijective r ≫
        (red r).map (ResidueFibre.restriction p V.chart.ring o.gen) ≫
          (FixedNatural.affine P.obj.prism o.ideal_eq P.property hp.bijective V.chart.laurent r).hom := by
  have := V.smooth
  have h := GenericNatural.under_constants P.obj.prism (B := V.chart.ring)
    o.ideal_eq hp.bijective r (FixedNatural.fromGeneric P.obj.prism V.chart.ring
      o.ideal_eq hp.bijective r) (FixedNatural.fromGeneric_under _ _ _ _)
  rw [Iso.trans_hom] at h
  exact extend_one
    (FixedNatural.affine P.obj.prism o.ideal_eq P.property hp.bijective V.chart.laurent r).hom h

/-- The presheaf unit goes to the constant map exactly when the Laurent
cycle goes to the specified étale one. -/
theorem comparison_unit_iff (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) [NeZero (p.val ^ r.val)] :
    (ev).mapDerivedCategory.map (fixedUnit P X r) ≫
        (ev).mapDerivedCategoryFactors.hom.app _ ≫ (comparison V hp r).hom =
      ((ev).mapDerivedCategorySingleFunctor 0).hom.app
          ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ r.val)))) ≫
        (constantConeIso (modelConstant P X ⋙ ev) (p.val ^ r.val)).inv ≫
          (scalarCone (p.val ^ r.val)).inv ≫ GenericNatural.etaleOne P.obj.prism V.chart.ring r.val ↔
      laurentOne V r = GenericNatural.etaleOne P.obj.prism V.chart.ring r.val ≫
        (etaleToValue V hp r.val).hom := by
  exact unit_iff (((ev).mapDerivedCategorySingleFunctor 0).app
    ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ r.val)))))
    (constantConeIso (modelConstant P X ⋙ ev) (p.val ^ r.val))
    (scalarCone (p.val ^ r.val)) (valueIso V r) (etaleToValue V hp r.val)
    (GenericNatural.etaleOne P.obj.prism V.chart.ring r.val)
    (affineComparison_unit V.chart.toTarget V.chart.laurent hp r)

/-- Expand the Laurent section in the original scalar resolution. -/
theorem laurentOne_eq (r : ℕ+) :
    laurentOne V r = (derivedReduction (p.val ^ r.val)).map
        (Q.map ((singleExt _).app FixedNatural.integers.{u}).hom) ≫
      (derivedReductionIso (p.val ^ r.val)).hom.app _ ≫
      Q.map (affineValueOne V.chart.toTarget V.chart.laurent r) ≫ (valueIso V r).hom := by
  exact assoc _ _ _

end Masullo.Foundations.PrismaticSite.NearbyAssembly
