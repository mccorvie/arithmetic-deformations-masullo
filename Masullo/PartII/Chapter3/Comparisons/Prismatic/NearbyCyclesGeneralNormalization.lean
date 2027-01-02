module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralComparison

/-!
# Normalization on the formal charts after affine comparison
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

open NearbyCoverage NearbyCriterion DerivedCategory ArcTopology AdicConstants
attribute [local instance] HasDerivedCategory.standard

variable (X : PadicFormalTarget P) (o : P.obj.prism.Orientation)
local notation:max "C₀" r:arg => modelCoefficients X ((Subtype.val p) ^ (PNat.val r))
local notation:max "K" r:arg => Functor.obj Q (fixedPresheaf P X r)
local notation "F" => Functor.mapDerivedCategory (formalSheaf X)
local notation "L" => Functor.mapDerivedCategory (analyticPull X)
local notation "G" => Functor.rightDerivedFunctor (genericSections X)

local notation "H" => DerivedCategory.homologyFunctor
local notation "𝒥" => Functor.inducedTopology (etaleCharts X o) (JEt X)

/-- The other local test in the formal criterion, in every degree. -/
theorem chartDescent_local (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+) (n : ℤ) :
    LocallyBijectiveOn (𝒥) (fun _ => True) (chartDescent X o hp r n) :=
  (nearby_iff_chartDescent X o hp hR hs r).mp (nearby_general X o hp hR hs r) n

/-- After transport along the affine comparison on the formal charts,
the given descent map is invertible. -/
theorem formalDescent_general (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+) (n : ℤ) :
    IsIso (formalDescent X o hp hs r n) :=
  (formalDescent_iff X o hp hs r).mp (fixedDescent_general X o hp hR hs r) n

private theorem transport {C D : Type*} [Category* C] [Category* D] (U : C ⥤ D)
    {a b c : C} {d : D} (i : a ⟶ b) (j : b ⟶ c) (k : a ⟶ c)
    (l : U.obj b ⟶ d) (s : d ⟶ U.obj c)
    (e : i ≫ j = k) (t : l ≫ s = U.map j) :
    U.map i ≫ l ≫ s = U.map k := by
  rw [t, ← U.map_comp, e]

/-- Paper: Complete Theorem II.3.8.4.1, pp. 211–212. In the coordinates
of the affine comparison of clause c3, restriction of the actual map
agrees with the direct image of the analytic unit in every degree. -/
theorem nearbyIso_formalDescent (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+) (n : ℤ) :
    (H _ n).map (nearbyIso X o hp hR hs r).hom ≫
        (fixedArcSheafIso X o hp r n hs).hom ≫ formalDescent X o hp hs r n =
      (H _ n).map ((RmuStar X).map (analyticUnit P X r)) :=
  transport (H _ n) _ _ _ _ _ (nearbyIso_descend X o hp hR hs r)
    (formalDescent_spec X o hp hs r n)

end Masullo.Foundations.PrismaticSite.NearbyAssembly
