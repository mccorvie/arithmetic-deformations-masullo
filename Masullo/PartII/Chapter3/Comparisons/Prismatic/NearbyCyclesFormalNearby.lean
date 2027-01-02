module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalDescent
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicConstants

/-!
# The actual nearby-cycles morphism on the formal site

Complete II.3.8.4.1, pp. 211–212. After the comparison for analytic
constants, both tests are on the formal site. In particular the
direct image of the realized fixed unit is all that occurs in map
(a). The chart test for map (b) uses the same punctured cohomology
as the comparison for constants.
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

local notation "J" => Functor.inducedTopology (etaleCharts X o) (JEt X)
local notation "G" => Functor.rightDerivedFunctor (genericSections X)
local notation:max "D" r:arg => Functor.obj (G) (Functor.obj (analyticRealization X) (K r))

open AlgebraicGeometry

local notation:max "A" r:arg => Functor.obj (G) (Functor.obj (analyticRealization X) (C₀ r))

/-- Apply the derived direct image before testing the realized unit. -/
@[expose] def chartDirect (r : ℕ+) (n : ℤ) :
    (T n).obj (A r) ⟶ (T n).obj (D r) :=
  (T n).map ((G).map ((analyticRealization X).map (fixedUnit P X r)))

private theorem map_two_units {U V : Type*} [Category* U] [Category* V]
    (L : U ⥤ V) {a b c d : U} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d)
    [IsIso f] (hg : IsIso g) : IsIso (L.map (f ≫ g ≫ k)) ↔ IsIso (L.map k) := by
  rw [L.map_comp, L.map_comp, isIso_comp_left_iff, isIso_comp_left_iff]

/-- After analytic comparison of the constants, only the map on the
generic sections of the realized unit needs to be tested. -/
theorem directImage_iff (h : (AdicConstants.generic X).IsCocontinuous
    (JAdic (eta X)) Scheme.etaleTopology) (r : ℕ+) :
    IsIso ((RmuStar X).map (analyticUnit P X r)) ↔
      IsIso ((RmuStar X).map ((analyticRealization X).map (fixedUnit P X r))) := by
  exact map_two_units (RmuStar X)
    (((analyticPull X).mapDerivedCategorySingleFunctor 0).inv.app
      ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ r.val)))))
    ((analyticPull X).mapDerivedCategory.map ((arcUnit X).app (C₀ r)))
    ((analyticRealization X).map (fixedUnit P X r)) (AdicConstants.constants_isIso X h r)

/-- The formal test for the direct image of map (a). -/
theorem chartDirect_iff (hs : SmoothPadic P X) (r : ℕ+) :
    IsIso ((RmuStar X).map ((analyticRealization X).map (fixedUnit P X r))) ↔
      ∀ n : ℤ, LocallyBijectiveOn (J) (fun _ => True) (chartDirect X o r n) := by
  refine (chart_isIso_iff X o hs ((G).map ((analyticRealization X).map
    (fixedUnit P X r)))).trans ?_
  exact forall_congr' fun n => chartSheaf_map_iff X o hs _

/-- The direct image map and the generic unit commute with the fixed
unit after restriction to formal charts. -/
theorem chartDirect_square (r : ℕ+) (n : ℤ) :
    (T n).map ((genericUnit X).app (B r)) ≫ chartDirect X o r n =
      (T n).map ((arcSections X).map (fixedUnit P X r)) ≫
        (T n).map ((genericUnit X).app ((arcSections X).obj (K r))) := by
  have h := (T n).congr_map ((genericUnit X).naturality ((arcSections X).map (fixedUnit P X r))).symm
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

/-- Paper: Complete II.3.8.4.1, pp. 211–212. A simultaneous necessary
and sufficient criterion for descent of the target and invertibility
of the specified nearby-cycles map. The only site comparison in the
hypotheses is the one for analytic constants. -/
theorem nearby_iff (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (P.obj.carrier ⧸ P.obj.prism.ideal))
    (hs : SmoothPadic P X) (r : ℕ+)
    (h : (AdicConstants.generic X).IsCocontinuous (JAdic (eta X)) Scheme.etaleTopology) :
    (∃ _ : IsIso (fixedDescent P X hs r o), IsIso (bsNearbyMap P hp hR o X hs r)) ↔
      (∀ n : ℤ, LocallyBijectiveOn (J) (fun _ => True) (chartDescent X o hp r n)) ∧
      (∀ n : ℤ, LocallyBijectiveOn (J) (fun _ => True) (chartDirect X o r n)) := by
  rw [← chartDescent_iff X o hp hs r, ← chartDirect_iff X o hs r, ← directImage_iff X h r]
  constructor
  · rintro ⟨i, j⟩
    exact ⟨i, (bsNearbyMap_isIso_iff P hp hR o X hs r).mp j⟩
  · rintro ⟨i, j⟩
    exact ⟨i, (bsNearbyMap_isIso_iff P hp hR o X hs r).mpr j⟩

/-- Paper: Complete II.3.8.4.1, p. 211. For a crystalline base both
objects vanish, including the analytic direct image. -/
theorem nearby_crystalline (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (P.obj.carrier ⧸ P.obj.prism.ideal))
    (hc : P.obj.prism.IsCrystalline) (hs : SmoothPadic P X) (r : ℕ+) :
    ∃ _ : IsIso (fixedDescent P X hs r o), IsIso (bsNearbyMap P hp hR o X hs r) := by
  have i := fixedDescent_crystalline P X hc hs r o
  exact ⟨i, (Rpsi_crystalline X hp hc hs r).isIso (fixedAt_crystalline X hc hs r o) _⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly
