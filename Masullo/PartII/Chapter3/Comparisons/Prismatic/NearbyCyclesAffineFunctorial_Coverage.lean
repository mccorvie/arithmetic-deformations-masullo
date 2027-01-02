module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Natural
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Existence
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Algebraic

/-!
# The étale charts with the affine formula

Complete, Theorem II.3.8.4.1, p. 211. The étale charts of `X` given by completions of smooth algebras,
with the data of the affine formula, form a category with a functor to the small formal étale site. When
the reductions of `X` are smooth, every object of the site is covered by such charts. On them the
value of the sheaf-level fixed points is the affine formula, naturally.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyCoverage

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti
open NearbyRoof NearbyLaurent
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}

variable (X) in
/-- An étale chart of `X` given by the completion of a smooth algebra, with the data of the affine
formula. -/
structure EtaleLaurentChart (o : P.obj.prism.Orientation) where
  /-- The affine chart and its Laurent data. -/
  chart : LaurentChart X o
  /-- The algebra is smooth over the residue ring. -/
  smooth : Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) chart.ring
  /-- The map to `X` is étale at every precision. -/
  etale : ∀ n, Etale (chart.toTarget.app n)

variable {o : P.obj.prism.Orientation}

/-- The object of the small formal étale site. -/
@[expose] def EtaleLaurentChart.toEt (V : EtaleLaurentChart X o) : FormalEt X :=
  ⟨target P V.chart.ring, V.chart.toTarget, V.etale⟩

/-- Maps of étale charts are maps in the small formal étale site. -/
instance instEtaleLaurentChartCategory : Category (EtaleLaurentChart X o) :=
  inferInstanceAs (Category (InducedCategory (FormalEt X) EtaleLaurentChart.toEt))

variable (X o) in
/-- The inclusion of the étale charts with the affine formula into the small formal étale site. -/
@[expose] def etaleCharts : EtaleLaurentChart X o ⥤ FormalEt X := inducedFunctor _

variable (X o) in
/-- Forget that the charts are étale. -/
@[expose] def etaleToLaurent : EtaleLaurentChart X o ⥤ LaurentChart X o where
  obj V := V.chart
  map f := ⟨⟨(formalModel X).map ((etaleCharts X o).map f)⟩⟩
  map_id V := by
    apply InducedCategory.hom_ext
    apply InducedCategory.hom_ext
    exact (formalModel X).map_id _
  map_comp f g := by
    apply InducedCategory.hom_ext
    apply InducedCategory.hom_ext
    exact (formalModel X).map_comp _ _

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. If the reductions of `X` are smooth, every point of every
object of the small formal étale site lies in the image of an étale chart with the affine formula. -/
theorem exists_etale_chart (hX : ∀ n, Smooth (X.proj n)) (o : P.obj.prism.Orientation) (V : FormalEt X)
    (y : V.obj.level 0) :
    ∃ (E : EtaleLaurentChart X o) (f : (etaleCharts X o).obj E ⟶ V), ∃ z, f.left.app 0 z = y := by
  have hV (n : ℕ) : Smooth (V.obj.proj n) := by
    have := hX n
    have := V.etale n
    rw [← V.hom.over]
    infer_instance
  obtain ⟨R, hR, g, hg, -, z, hz⟩ := exists_algebraic_chart V.obj hV y
  obtain ⟨D, ⟨L⟩⟩ := nearbyCycles_affineBasis_exists p P.obj.prism P.property o.gen o.ideal_eq R hR
  have h (n : ℕ) : Etale ((g ≫ V.hom).app n) := by
    have := hg n
    have := V.etale n
    exact inferInstanceAs (Etale (g.app n ≫ V.hom.app n))
  exact ⟨⟨⟨R, g ≫ V.hom, D, L⟩, hR, h⟩, ⟨g, rfl⟩, z, hz⟩

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. If the reductions of `X` are smooth, the étale charts with
the affine formula are dense in the small formal étale site. -/
theorem etaleCharts_dense (hX : ∀ n, Smooth (X.proj n)) (o : P.obj.prism.Orientation) :
    (etaleCharts X o).IsCoverDense (JEt X) where
  is_cover V := (mem_JEt_iff X V _).mpr fun y => by
    obtain ⟨E, f, z, hz⟩ := exists_etale_chart hX o V y
    exact ⟨_, f, Presieve.in_coverByImage _ f, z, hz⟩

variable (X o) in
/-- Paper: Complete Theorem II.3.8.4.1, p. 211. On the étale charts with the affine formula the value of the
presheaf of fixed points is the affine formula, as functors. -/
@[expose] def etaleComparisonNat (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    (etaleCharts X o ⋙ formalModel X).op ⋙ presheafValues P X r ≅
      (etaleToLaurent X o).op ⋙ affineValues X o hp r :=
  Functor.isoWhiskerLeft (etaleToLaurent X o).op (affineComparisonNat X o hp r)

end Masullo.Foundations.PrismaticSite.NearbyCoverage
