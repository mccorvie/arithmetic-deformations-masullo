module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalCohomology

/-!
# Reduction of the cohomology sheaves on the formal site

Complete II.3.8.4.1, p. 211. Track reduction of the fixed points through
the comparison and extension from the formal chart category.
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

local notation:max "T" n:arg => chartCohomology X o n

section Exact

variable {U V : Type*} [Category* U] [Category* V] [Abelian U] [Abelian V]
    (F : U ⥤ V) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Evaluation of the cohomology of a complex is natural in the complex. -/
theorem valueCohomology_map {Y Z : CochainComplex U ℤ} (f : Y ⟶ Z) (n : ℤ) :
    F.map ((H _ n).map (Q.map f)) ≫ (valueCohomologyIso F Z n).inv =
      (valueCohomologyIso F Y n).inv ≫ (H _ n).map
        (Q.map ((F.mapHomologicalComplex (.up ℤ)).map f)) := by
  have a := (F.mapDerivedCategoryHomologyIso n).inv.naturality (Q.map f)
  have b := F.mapDerivedCategoryFactors.hom.naturality f
  simp only [Functor.comp_map] at a b
  simp only [valueCohomologyIso, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv,
    Iso.app_hom, Iso.app_inv, assoc]
  rw [reassoc_of% a, ← (H _ n).map_comp, ← (H _ n).map_comp, b]

private theorem paste {A B : Type*} [Category* A] [Category* B] (L : A ⥤ B)
    {a b : B} {c d e f : A} {s : a ⟶ b} {t : c ⟶ d} {u : e ⟶ f}
    {x : a ⟶ L.obj c} {y : b ⟶ L.obj d} {z : c ⟶ e} {w : d ⟶ f}
    (h : s ≫ y = x ≫ L.map t) (k : t ≫ w = z ≫ u) :
    s ≫ y ≫ L.map w = (x ≫ L.map z) ≫ L.map u := by
  rw [reassoc_of% h, assoc, ← L.map_comp, ← L.map_comp, k]

end Exact

/-- Reduction on chart cohomology uses the actual small étale transition. -/
theorem fixedChartCohomology_step (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ+) (n : ℤ) :
    (T n).map (Q.map (fixedPresheafStep P X r)) ≫ (fixedChartCohomology X o hp r n).hom =
      (fixedChartCohomology X o hp (r + 1) n).hom ≫
        Functor.whiskerRight (etaleStep X o hp r.val) (H _ n) := by
  apply NatTrans.ext
  funext U
  let V := U.unop
  let F := evalAt P X (affineModel V.chart.toTarget)
  have k := NatTrans.congr_app (formalComparisonNat_step X o hp r) U
  erw [NatTrans.comp_app, NatTrans.comp_app _ (etaleStep X o hp r.val)] at k
  exact paste (H AddCommGrpCat.{u+1} n) (valueCohomology_map F (fixedPresheafStep P X r) n) k

/-- Paper: Complete II.3.8.4.1, p. 211. Reduction of the actual fixed
object becomes the quotient transition on the associated sheaves. -/
theorem fixedEtaleSheafIso_step (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hs : SmoothPadic P X) (r : ℕ+) (n : ℤ) :
    (H _ n).map (fixedStep P X hs r o) ≫ (fixedEtaleSheafIso X o hp r n hs).hom =
      (fixedEtaleSheafIso X o hp (r + 1) n hs).hom ≫
        (chartSheaf X o hs).map (Functor.whiskerRight (etaleStep X o hp r.val) (H _ n)) := by
  have a := (chartSheafIso X o hs n).inv.naturality (Q.map (fixedPresheafStep P X r))
  simp only [Functor.comp_map] at a
  exact paste (chartSheaf X o hs) a (fixedChartCohomology_step X o hp r n)

end Masullo.Foundations.PrismaticSite.NearbyAssembly
