module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalValues

/-!
# Descent from the étale Laurent charts

Complete II.3.8.4.1, p. 211. Sheafify cohomology on the induced site
and extend along the dense inclusion of the charts. This computes the
cohomology sheaf on the entire formal étale site, naturally in the
complex on models.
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

section Dense

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
    (J : GrothendieckTopology D) (G : C ⥤ D) [G.Full] [G.Faithful] [G.IsCoverDense J]

/-- Sheafify on the induced topology and extend by the comparison lemma. -/
@[expose] def denseSheaf : (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ Sheaf J AddCommGrpCat.{u} :=
  presheafToSheaf (G.inducedTopology J) _ ⋙
    (Functor.IsDenseSubsite.sheafEquiv (G.inducedTopology J) J G AddCommGrpCat.{u}).functor

/-- Restricting a presheaf and then extending its associated sheaf gives
the associated sheaf of the original presheaf. -/
@[expose] def denseSheafIso :
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj G.op ⋙ denseSheaf J G ≅
      presheafToSheaf J AddCommGrpCat.{u} :=
  let e := Functor.IsDenseSubsite.sheafEquiv (G.inducedTopology J) J G AddCommGrpCat.{u}
  let i := Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility
    (G.inducedTopology J) J G AddCommGrpCat.{u}
  Functor.isoWhiskerRight i e.functor ≪≫
    Functor.isoWhiskerLeft (presheafToSheaf J _) e.counitIso

end Dense

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    (X : PadicFormalTarget P) (o : P.obj.prism.Orientation)

local instance chartFull : (etaleCharts X o).Full :=
  inferInstanceAs (inducedFunctor (EtaleLaurentChart.toEt (X := X) (o := o))).Full

local instance chartFaithful : (etaleCharts X o).Faithful :=
  inferInstanceAs (inducedFunctor (EtaleLaurentChart.toEt (X := X) (o := o))).Faithful

/-- The functor producing a formal étale sheaf from a presheaf on Laurent charts. -/
@[expose] def chartSheaf (hs : SmoothPadic P X) :
    ((EtaleLaurentChart X o)ᵒᵖ ⥤ AddCommGrpCat.{u+1}) ⥤ Sheaf (JEt X) AddCommGrpCat.{u+1} :=
  have := NearbyAffine.etaleCharts_coverDense X o hs
  denseSheaf (JEt X) (etaleCharts X o)

local notation "H" => DerivedCategory.homologyFunctor

/-- Take the cohomology presheaf and restrict to the chart category. -/
@[expose] def chartCohomology (n : ℤ) :
    DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1}) ⥤ ((EtaleLaurentChart X o)ᵒᵖ ⥤ AddCommGrpCat.{u+1}) :=
  H _ n ⋙ (Functor.whiskeringLeft _ _ _).obj (etaleCharts X o ⋙ formalModel X).op

/-- Paper: Complete II.3.8.4.1, p. 211. The identification with formal
cohomology sheaves is natural for the actual maps of derived presheaves. -/
@[expose] def chartSheafIso (hs : SmoothPadic P X) (n : ℤ) :
    chartCohomology X o n ⋙ chartSheaf X o hs ≅
      (formalSheaf X).mapDerivedCategory ⋙ H _ n :=
  have := NearbyAffine.etaleCharts_coverDense X o hs
  Functor.isoWhiskerLeft (H _ n ⋙ (Functor.whiskeringLeft _ _ _).obj (formalModel X).op)
    (denseSheafIso (JEt X) (etaleCharts X o)) ≪≫
      ((formalSheaf X).mapDerivedCategoryHomologyIso n).symm

/-- An exact test on the chart category for every descent morphism. -/
theorem chart_isIso_iff (hs : SmoothPadic P X) {A B : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})} (f : A ⟶ B) :
    IsIso ((formalSheaf X).mapDerivedCategory.map f) ↔
      ∀ n : ℤ, IsIso ((chartSheaf X o hs).map ((chartCohomology X o n).map f)) := by
  rw [DerivedCategory.isIso_iff]
  exact forall_congr' fun n => (NatIso.isIso_map_iff (chartSheafIso X o hs n) f).symm

end Masullo.Foundations.PrismaticSite.NearbyAssembly
