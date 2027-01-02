module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralComparison

/-!
# Canonical arc coordinates of the two formal étale complexes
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

/-- The prescribed analytic comparison with the arc sections of constants
after passing to the formal étale site. -/
@[expose] def arcNearby (hp : DeltaRing.IsPerfect p.val A) (hs : SmoothPadic P X) (r : ℕ+) :
    (F).obj ((arcSections X).obj (C₀ r)) ≅ Rpsi P hp X hs r := by
  have := Analytic.constants_formal o hs (p.val ^ r.val)
  exact asIso ((F).map (genericComparison X (p.val ^ r.val))) ≪≫
    (RmuStar X).mapIso (((analyticPull X).mapDerivedCategorySingleFunctor 0).app
      ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ r.val)))))

/-- The fixed point identification by the arc unit and the scalar. -/
@[expose] def fixedArc (hp : DeltaRing.IsPerfect p.val A) (hs : SmoothPadic P X) (r : ℕ+) :
    fixedAt P X hs r o ≅ (F).obj ((arcSections X).obj (C₀ r)) := by
  have := fixedToConstants_formal X o hp hs r
  let i := asIso ((F).map (fixedToConstants X o hp r))
  exact i

section Paste

private theorem factor {B D E : Type*} [Category* B] [Category* D] [Category* E]
    (W : D ⥤ B) (V : B ⥤ E) {a b : B} {d c e : D}
    (f : a ⟶ b) (g : b ⟶ W.obj d) (i : d ≅ c) (k : d ⟶ e)
    (l : a ⟶ W.obj e) (h : f ≫ g ≫ W.map k = l) :
    V.map f ≫ (V.map g ≫ (W ⋙ V).map i.hom) ≫ (W ⋙ V).map (i.inv ≫ k) =
      V.map l := by
  rw [assoc, ← (W ⋙ V).map_comp, i.hom_inv_id_assoc, Functor.comp_map,
    ← V.map_comp, ← V.map_comp, h]

private theorem identify {B : Type*} [Category* B] {a b c d : B}
    (f : a ≅ b) (g : b ≅ c) (k : c ≅ a) (l : b ⟶ d) (t : a ⟶ d)
    (ht : IsIso t) (h : g.hom ≫ k.hom ≫ t = l) (e : f.hom ≫ l = t) :
    f.hom ≫ g.hom = k.inv := by
  apply (cancel_mono (k.hom ≫ t)).mp
  rw [assoc, h, e, k.inv_hom_id_assoc]

end Paste

theorem fixedArc_descend (hp : DeltaRing.IsPerfect p.val A) (hs : SmoothPadic P X) (r : ℕ+) :
    (fixedArc X o hp hs r).hom ≫ (arcNearby X o hp hs r).hom ≫
      (RmuStar X).map (analyticUnit P X r) = fixedDescent P X hs r o :=
  factor (G) (F) (fixedToConstants X o hp r) (genericComparison X (p.val ^ r.val))
    (((analyticPull X).mapDerivedCategorySingleFunctor 0).app
      ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ r.val)))))
    ((L).map ((arcUnit X).app (C₀ r)) ≫ (analyticRealization X).map (fixedUnit P X r))
    (descentPremap P X (K r)) (descentPremap_factor X o hp r)

/-- Paper: Complete Theorem II.3.8.4.1, pp. 211–212. The full comparison
intertwines the two canonical arc identifications at complex level. -/
theorem nearbyIso_arc (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (hs : SmoothPadic P X) (r : ℕ+) :
    (nearbyIso X o hp hR hs r).hom ≫ (fixedArc X o hp hs r).hom = (arcNearby X o hp hs r).inv := by
  exact identify _ _ _ _ _ (direct_isIso X o hp r)
    (fixedArc_descend X o hp hs r) (nearbyIso_descend X o hp hR hs r)

theorem arcNearby_one (hp : DeltaRing.IsPerfect p.val A) (hs : SmoothPadic P X) (r : ℕ+) :
    (F).map ((arcUnit X).app (C₀ r)) ≫ (arcNearby X o hp hs r).hom = nearbyOne X hp hs r := by
  change (F).map _ ≫ (F).map (genericComparison X (p.val ^ r.val)) ≫
    (RmuStar X).map (((analyticPull X).mapDerivedCategorySingleFunctor 0).hom.app
      ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ r.val))))) = _
  erw [← assoc, ← Functor.map_comp, genericComparison_unit]
  rfl

end Masullo.Foundations.PrismaticSite.NearbyAssembly
