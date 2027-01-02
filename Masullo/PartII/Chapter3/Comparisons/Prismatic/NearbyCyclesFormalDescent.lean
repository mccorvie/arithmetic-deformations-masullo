module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalCohomology

/-!
# Descent of the actual fixed-point comparison

Complete II.3.8.4.1, pp. 211–212. Express the source in the cohomology
of derived arc sections of the constants. Distinguish restriction of
the fixed complex from applying arc sections to its unit. The two have
a common source and target in these coordinates.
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

local notation:max "K" r:arg => Functor.obj Q (fixedPresheaf P X r)
local notation:max "C₀" r:arg => modelCoefficients X ((Subtype.val p) ^ (PNat.val r))
local notation:max "B" r:arg => Functor.obj (arcSections X) (C₀ r)
local notation:max "T" n:arg => chartCohomology X o n

open NearbyCriterion

local notation "J₀" => Functor.inducedTopology (etaleCharts X o) (JEt X)
local notation "G" => Functor.rightDerivedFunctor (genericSections X)
local notation:max "D" r:arg => Functor.obj (G) (Functor.obj (analyticRealization X) (K r))

section Local

private theorem local_precomp {A : Type*} [SmallCategory A] (L : GrothendieckTopology A)
    {U V W : Aᵒᵖ ⥤ AddCommGrpCat} (i : U ≅ V) (f : V ⟶ W) :
    LocallyBijectiveOn L (fun _ => True) (i.hom ≫ f) ↔
      LocallyBijectiveOn L (fun _ => True) f := by
  rw [← sheafify_isIso_iff (isDense_all (J := L)), ← sheafify_isIso_iff (isDense_all (J := L)),
    Functor.map_comp, isIso_comp_left_iff]

private theorem descent_paste {C A V₀ : Type*} [Category* C] [Category* A] [Category* V₀]
    (F : C ⥤ A) (L : A ⥤ V₀) (U : C ⥤ V₀) (e : F ⋙ L ≅ U)
    {Y Z W : C} (i : F.obj Y ≅ F.obj Z) (f : Y ⟶ W) :
    ((e.app Y).symm ≪≫ L.mapIso i ≪≫ e.app Z).hom ≫
      e.inv.app Z ≫ L.map (i.inv ≫ F.map f) ≫ e.hom.app W = U.map f := by
  have h := e.hom.naturality f
  rw [Functor.comp_map] at h
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.map_comp, assoc, Iso.hom_inv_id_app_assoc]
  rw [← L.map_comp_assoc, Iso.hom_inv_id, L.map_id, id_comp, h, Iso.inv_hom_id_app_assoc]

end Local

attribute [local instance] chartFull chartFaithful

/-- Detect isomorphisms after prolongation to the full formal site on
the induced topology itself. -/
theorem chartSheaf_map_iff (hs : SmoothPadic P X)
    {U V : (EtaleLaurentChart X o)ᵒᵖ ⥤ AddCommGrpCat.{u+1}} (f : U ⟶ V) :
    IsIso ((chartSheaf X o hs).map f) ↔ LocallyBijectiveOn (J₀) (fun _ => True) f := by
  have := NearbyAffine.etaleCharts_coverDense X o hs
  let e := Functor.IsDenseSubsite.sheafEquiv (J₀) (JEt X) (etaleCharts X o) AddCommGrpCat.{u+1}
  exact (isIso_iff_of_reflects_iso ((presheafToSheaf (J₀) _).map f) e.functor).trans
    (sheafify_isIso_iff (isDense_all (J := (J₀))) f)

/-- The arc unit of the fixed complex in the common coordinates. -/
@[expose] def chartArcUnit (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ+) (n : ℤ) :
    (T n).obj (B r) ⟶ (T n).obj ((arcSections X).obj (K r)) :=
  (fixedArcCohomology X o hp r n).inv ≫ (T n).map ((arcUnit X).app (K r))

/-- The descent arrow in the same coordinates, before sheafification. -/
@[expose] def chartDescent (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ+) (n : ℤ) : (T n).obj (B r) ⟶ (T n).obj (D r) :=
  (fixedArcCohomology X o hp r n).inv ≫ (T n).map (descentPremap P X (K r))

/-- Paper: Complete II.3.8.4.1, p. 211. The two units in map (b),
with the prescribed change of source on formal charts. -/
theorem chartDescent_factor (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ+) (n : ℤ) :
    chartDescent X o hp r n = chartArcUnit X o hp r n ≫
      (T n).map ((genericUnit X).app ((arcSections X).obj (K r))) := by
  erw [chartDescent, chartArcUnit, descentPremap, (T n).map_comp, assoc]

/-- Compute the first formal unit by the induced topology on Laurent charts. -/
theorem formalArcUnit_iff (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hs : SmoothPadic P X) (r : ℕ+) :
    IsIso ((formalSheaf X).mapDerivedCategory.map ((arcUnit X).app (K r))) ↔
      ∀ n : ℤ, IsIso ((chartSheaf X o hs).map (chartArcUnit X o hp r n)) := by
  rw [chart_isIso_iff X o hs]
  refine forall_congr' fun n => ?_
  rw [chartArcUnit, Functor.map_comp, isIso_comp_left_iff]

/-- Paper: Complete II.3.8.4.1, p. 211. Local tests for map (b), now
starting from arc cohomology of the constants, with every formal
restriction accounted for. -/
theorem chartDescent_iff (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hs : SmoothPadic P X) (r : ℕ+) :
    IsIso (fixedDescent P X hs r o) ↔
      ∀ n : ℤ, LocallyBijectiveOn (J₀) (fun _ => True) (chartDescent X o hp r n) := by
  rw [fixedDescent_iff X o hs r]
  exact forall_congr' fun n => (local_precomp (J₀) (fixedArcCohomology X o hp r n).symm
    ((T n).map (descentPremap P X (K r)))).symm

/-- The computed map after extending from the dense chart category. -/
@[expose] def formalDescent (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hs : SmoothPadic P X) (r : ℕ+) (n : ℤ) :
    (H _ n).obj ((formalSheaf X).mapDerivedCategory.obj (B r)) ⟶
      (H _ n).obj ((formalSheaf X).mapDerivedCategory.obj (D r)) :=
  (chartSheafIso X o hs n).inv.app (B r) ≫
    (chartSheaf X o hs).map (chartDescent X o hp r n) ≫
      (chartSheafIso X o hs n).hom.app (D r)

/-- The computed morphism is the cohomology of the actual fixed descent
map, with precisely the chart comparison on its source. -/
theorem formalDescent_spec (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hs : SmoothPadic P X) (r : ℕ+) (n : ℤ) :
    (fixedArcSheafIso X o hp r n hs).hom ≫ formalDescent X o hp hs r n =
      (H _ n).map (fixedDescent P X hs r o) := by
  exact descent_paste (T n) (chartSheaf X o hs) _ (chartSheafIso X o hs n)
    (fixedArcCohomology X o hp r n) (descentPremap P X (K r))

/-- An equivalent test on the full formal étale site. -/
theorem formalDescent_iff (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hs : SmoothPadic P X) (r : ℕ+) :
    IsIso (fixedDescent P X hs r o) ↔ ∀ n : ℤ, IsIso (formalDescent X o hp hs r n) := by
  rw [DerivedCategory.isIso_iff]
  refine forall_congr' fun n => ?_
  erw [← formalDescent_spec X o hp hs r n, isIso_comp_left_iff]
  rfl

end Masullo.Foundations.PrismaticSite.NearbyAssembly
