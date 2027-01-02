module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralDirect
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalUnitSheaf

/-!
# Normalization at the constant section

Complete II.3.8.4.1, pp. 211–212. We calculate the section before
descent. This pins down its value under the affine comparison whenever
the restriction of the fixed points is invertible.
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

open NearbyCoverage NearbyCriterion DerivedCategory ArcTopology

attribute [local instance] HasDerivedCategory.standard

variable (X : PadicFormalTarget P) (o : P.obj.prism.Orientation)
local notation:max "C₀" r:arg => modelCoefficients X ((Subtype.val p) ^ (PNat.val r))
local notation:max "K" r:arg => Functor.obj Q (fixedPresheaf P X r)
local notation "F" => Functor.mapDerivedCategory (formalSheaf X)
local notation "L" => Functor.mapDerivedCategory (analyticPull X)
local notation "G" => Functor.rightDerivedFunctor (genericSections X)
local notation "H" => DerivedCategory.homologyFunctor

section Abstract

private theorem unit_paste {B D E : Type*} [Category* B] [Category* D] [Category* E]
    (T : B ⥤ B) (η : 𝟭 B ⟶ T) (U : B ⥤ D) (W : D ⥤ B)
    (ξ : 𝟭 B ⟶ U ⋙ W) (V : B ⥤ E) {a b : B} {d : D}
    (f : a ⟶ b) (i : U.obj a ≅ d) :
    (V.map (ξ.app a) ≫ (W ⋙ V).map i.hom) ≫
      (W ⋙ V).map (i.inv ≫ U.map (η.app a) ≫ U.map (T.map f)) =
      V.map f ≫ V.map (η.app b ≫ ξ.app (T.obj b)) := by
  have h : f ≫ η.app b = η.app a ≫ T.map f := η.naturality f
  have k : (η.app a ≫ T.map f) ≫ ξ.app (T.obj b) =
      ξ.app a ≫ W.map (U.map (η.app a ≫ T.map f)) := ξ.naturality _
  rw [assoc, ← (W ⋙ V).map_comp, i.hom_inv_id_assoc, ← U.map_comp, Functor.comp_map,
    ← V.map_comp, ← V.map_comp, ← assoc f, h, k]

private theorem unit_congr {B D : Type*} [Category* B] [Category* D] (T : B ⥤ D)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c)
    (h : f ≫ g = k) {d : D} (i : T.obj c ⟶ d) :
    T.map f ≫ T.map g ≫ i = T.map k ≫ i := by
  rw [← assoc, ← T.map_comp, h]

end Abstract

/-- The scalar section of nearby cycles from the generic adjunction,
with the analytic constant sheaf identified by the single functor. -/
@[expose] def nearbyOne (hp : DeltaRing.IsPerfect p.val A) (hs : SmoothPadic P X) (r : ℕ+) :
    (F).obj (C₀ r) ⟶ Rpsi P hp X hs r :=
  (F).map ((genericUnit X).app (C₀ r)) ≫
    (RmuStar X).map (((analyticPull X).mapDerivedCategorySingleFunctor 0).hom.app
      ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ r.val)))))

/-- The scalar section commutes with the direct image of the analytic
unit and the restriction of the fixed fibre, without any descent hypothesis. -/
theorem nearbyOne_direct (hp : DeltaRing.IsPerfect p.val A) (hs : SmoothPadic P X) (r : ℕ+) :
    nearbyOne X hp hs r ≫ (RmuStar X).map (analyticUnit P X r) =
      (F).map (fixedUnit P X r) ≫ fixedDescent P X hs r o :=
  unit_paste (arcSections X) (arcUnit X) (L) (G) (genericUnit X) (F)
    (fixedUnit P X r) (((analyticPull X).mapDerivedCategorySingleFunctor 0).app
      ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ r.val)))))

/-- The named descended comparison takes the generic scalar to the
canonical section of the fixed points. -/
theorem bsNearbyMap_one (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+)
    [IsIso (fixedDescent P X hs r o)] :
    nearbyOne X hp hs r ≫ bsNearbyMap P hp hR o X hs r = (F).map (fixedUnit P X r) := by
  apply (cancel_mono (fixedDescent P X hs r o)).mp
  rw [assoc, bsNearbyMap_descend]
  exact nearbyOne_direct X o hp hs r

/-- Paper: Complete II.3.8.4.1, p. 211. Under the affine comparison,
the image of the scalar is given by the chart sections computed by
`chartEtaleUnit_app`, hence by the specified étale cochain of one. -/
theorem bsNearbyMap_one_affine (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+)
    [IsIso (fixedDescent P X hs r o)] (n : ℤ) :
    (H _ n).map (nearbyOne X hp hs r) ≫ (H _ n).map (bsNearbyMap P hp hR o X hs r) ≫
        (fixedEtaleSheafIso X o hp r n hs).hom =
      (chartSheafIso X o hs n).inv.app (C₀ r) ≫
        (chartSheaf X o hs).map (chartEtaleUnit X o hp r n) :=
  (unit_congr (H _ n) _ _ _ (bsNearbyMap_one X o hp hR hs r) _).trans
    (fixedEtaleSheafIso_unit X o hp hs r n)

end Masullo.Foundations.PrismaticSite.NearbyAssembly
