module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalCohomology

/-!
# The fixed unit on formal cohomology sheaves

Complete II.3.8.4.1, p. 211. In the coordinates of punctured étale
cohomology, identify the image of the actual fixed unit before and
after extending from the formal chart category.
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

open ArcTopology
local notation "H" => DerivedCategory.homologyFunctor

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    (X : PadicFormalTarget P) (o : P.obj.prism.Orientation)

local notation:max "C₀" r:arg => modelCoefficients X ((Subtype.val p) ^ (PNat.val r))
local notation:max "T" n:arg => chartCohomology X o n

section Transport

variable {U V : Type*} [Category* U] [Category* V] [Abelian U] [Abelian V]
    (F : U ⥤ V) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem unit_evaluation {Y : DerivedCategory U} {Z : CochainComplex U ℤ}
    {A : DerivedCategory V} {s : Y ⟶ Q.obj Z}
    {i : Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj Z) ⟶ A}
    {x : F.mapDerivedCategory.obj Y ⟶ A}
    (h : F.mapDerivedCategory.map s ≫ F.mapDerivedCategoryFactors.hom.app Z ≫ i = x) (n : ℤ) :
    F.map ((H _ n).map s) ≫ (valueCohomologyIso F Z n).inv ≫ (H _ n).map i =
      (F.mapDerivedCategoryHomologyIso n).inv.app Y ≫ (H _ n).map x := by
  have a := (F.mapDerivedCategoryHomologyIso n).inv.naturality s
  simp only [Functor.comp_map] at a
  simp only [valueCohomologyIso, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv,
    Iso.app_hom, Iso.app_inv, assoc]
  rw [reassoc_of% a, ← (H V n).map_comp_assoc, ← (H V n).map_comp, assoc, h]

private theorem unit_sheaf {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (R : A ⥤ B) (L : B ⥤ D) (W : A ⥤ D) (e : R ⋙ L ≅ W)
    {a b : A} {c : B} (s : a ⟶ b) (i : R.obj b ≅ c) :
    W.map s ≫ ((e.app b).symm ≪≫ L.mapIso i).hom =
      e.inv.app a ≫ L.map (R.map s ≫ i.hom) := by
  have h := e.inv.naturality s
  rw [Functor.comp_map] at h
  rw [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    reassoc_of% h, L.map_comp]

end Transport

/-- Restrict the fixed unit to charts and transport by the specified comparison. -/
@[expose] def chartEtaleUnit (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ+) (n : ℤ) :
    (T n).obj (C₀ r) ⟶ etaleValues X o r.val ⋙ H _ n :=
  (T n).map (fixedUnit P X r) ≫ (fixedChartCohomology X o hp r n).hom

/-- The map on each chart is the image of the constant cochain, with
the actual inverse scalar-cone and coefficient identifications. -/
theorem chartEtaleUnit_app (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ+) (n : ℤ) (V : EtaleLaurentChart X o) :
    (chartEtaleUnit X o hp r n).app (op V) =
      ((evalAt P X (affineModel V.chart.toTarget)).mapDerivedCategoryHomologyIso n).inv.app
        (C₀ r) ≫ (H _ n).map
        (((evalAt P X (affineModel V.chart.toTarget)).mapDerivedCategorySingleFunctor 0).hom.app
          ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ r.val)))) ≫
        (constantConeIso (modelConstant P X ⋙ evalAt P X (affineModel V.chart.toTarget))
          (p.val ^ r.val)).inv ≫ (scalarCone (p.val ^ r.val)).inv ≫
          GenericNatural.etaleOne P.obj.prism V.chart.ring r.val) := by
  exact unit_evaluation (evalAt P X (affineModel V.chart.toTarget))
    (formalComparison_unit V hp r) n

/-- Paper: Complete II.3.8.4.1, p. 211. The formula on charts computes
the unit on cohomology sheaves of the full formal étale site. -/
theorem fixedEtaleSheafIso_unit (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hs : SmoothPadic P X) (r : ℕ+) (n : ℤ) :
    (H _ n).map ((formalSheaf X).mapDerivedCategory.map (fixedUnit P X r)) ≫
        (fixedEtaleSheafIso X o hp r n hs).hom =
      (chartSheafIso X o hs n).inv.app (C₀ r) ≫
        (chartSheaf X o hs).map (chartEtaleUnit X o hp r n) :=
  unit_sheaf (T n) (chartSheaf X o hs) _ (chartSheafIso X o hs n)
    (fixedUnit P X r) (fixedChartCohomology X o hp r n)

end Masullo.Foundations.PrismaticSite.NearbyAssembly
