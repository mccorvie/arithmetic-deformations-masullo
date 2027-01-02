module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalDescent

/-!
# The descended map in cohomological coordinates

Complete II.3.8.4.1, pp. 211–212. Use the chart criterion to form the
specified map. The composite with the computation on the formal side
recovers the direct image of the analytic unit, including the quotient
and orientation transitions.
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


open NearbyCriterion

local notation "J" => Functor.inducedTopology (etaleCharts X o) (JEt X)

private theorem projected {U V : Type*} [Category* U] [Category* V] (F : U ⥤ V)
    {a b c : U} {d : V} {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c}
    {s : F.obj b ⟶ d} {t : d ⟶ F.obj c} (h : s ≫ t = F.map g) (l : f ≫ g = k) :
    F.map f ≫ s ≫ t = F.map k := by
  rw [h, ← F.map_comp, l]

/-- Paper: Complete II.3.8.4.1, p. 211. In the coordinates of arc
cohomology the specified nearby-cycles map is characterized by the
actual analytic unit. The local test supplies the descent instance. -/
theorem nearby_cohomology (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (P.obj.carrier ⧸ P.obj.prism.ideal))
    (hs : SmoothPadic P X) (r : ℕ+)
    (hd : ∀ i : ℤ, LocallyBijectiveOn (J) (fun _ => True) (chartDescent X o hp r i))
    (n : ℤ) :
    letI := (chartDescent_iff X o hp hs r).mpr hd
    (H _ n).map (bsNearbyMap P hp hR o X hs r) ≫
        (fixedArcSheafIso X o hp r n hs).hom ≫ formalDescent X o hp hs r n =
      (H _ n).map ((RmuStar X).map (analyticUnit P X r)) := by
  have := (chartDescent_iff X o hp hs r).mpr hd
  exact projected (H _ n) (formalDescent_spec X o hp hs r n)
    (bsNearbyMap_descend P hp hR o X hs r)

/-- Paper: Complete II.3.8.4.1, p. 211. Changing orientation preserves
descent and the comparison with its prescribed transition. -/
theorem nearby_orientation (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (P.obj.carrier ⧸ P.obj.prism.ideal))
    (hs : SmoothPadic P X) (r : ℕ+)
    (hd : ∀ i : ℤ, LocallyBijectiveOn (J) (fun _ => True) (chartDescent X o hp r i))
    (v : P.obj.prism.Orientation) :
    letI := (chartDescent_iff X o hp hs r).mpr hd
    ∃ _ : IsIso (fixedDescent P X hs r v),
      bsNearbyMap P hp hR o X hs r ≫ (fixedTransition P X hs r o v).hom =
        bsNearbyMap P hp hR v X hs r := by
  have h := (chartDescent_iff X o hp hs r).mpr hd
  have k : IsIso (fixedDescent P X hs r v) := h
  exact ⟨k, bsNearbyMap_transition P hp hR o v X hs r⟩

/-- Paper: Complete II.3.8.4.1, p. 211. The actual nearby-cycles map
descended by the chart criterion commutes with the quotient from the
next positive precision. -/
theorem nearby_reduction (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (P.obj.carrier ⧸ P.obj.prism.ideal))
    (hs : SmoothPadic P X) (r : ℕ+)
    (hd : ∀ i : ℤ, LocallyBijectiveOn (J) (fun _ => True) (chartDescent X o hp r i))
    (he : ∀ i : ℤ, LocallyBijectiveOn (J) (fun _ => True) (chartDescent X o hp (r + 1) i)) :
    letI := (chartDescent_iff X o hp hs r).mpr hd
    letI := (chartDescent_iff X o hp hs (r + 1)).mpr he
    bsNearbyMap P hp hR o X hs (r + 1) ≫ fixedStep P X hs r o =
      RpsiStep P hp X hs r ≫ bsNearbyMap P hp hR o X hs r := by
  have := (chartDescent_iff X o hp hs r).mpr hd
  have := (chartDescent_iff X o hp hs (r + 1)).mpr he
  exact bsNearbyMap_step P hp hR o X hs r

end Masullo.Foundations.PrismaticSite.NearbyAssembly
