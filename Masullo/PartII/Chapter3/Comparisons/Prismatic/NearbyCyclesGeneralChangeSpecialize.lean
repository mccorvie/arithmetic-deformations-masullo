module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeMaps
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeSmooth

/-!
# The named canonical comparison for target maps and formal base changes
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open TauCeti CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P Q : BP.{u} p.val} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

variable {X : PadicFormalTarget P} {Y : PadicFormalTarget Q}
    (g : (forgetBase a).obj Y ⟶ X)

open DerivedCategory NearbyCriterion NearbyCoverage AdicConstants
attribute [local instance] HasDerivedCategory.standard

local notation "T" => restriction a g

variable (o : P.obj.prism.Orientation) (v : Q.obj.prism.Orientation)
local notation "B" => P.obj.carrier
local notation "D" => Q.obj.carrier
local notation:max "m" r:arg => (Subtype.val p) ^ (PNat.val r)
local notation:max "KX" r:arg => Functor.obj DerivedCategory.Q (fixedPresheaf P X r)
local notation:max "KY" r:arg => Functor.obj DerivedCategory.Q (fixedPresheaf Q Y r)
local notation "FX" => Functor.mapDerivedCategory (formalSheaf X)
local notation "FY" => Functor.mapDerivedCategory (formalSheaf Y)
local notation "W" => push a g

/-- Paper: Complete Theorem II.3.8.4.1, pp. 211–212. The square for the named
maps, with the descent instances provided by the general theorem. -/
theorem bsNearbyMap_natural (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hR : Perfectoid.IsIntegralPerfectoid p.val R) (hS : Perfectoid.IsIntegralPerfectoid p.val S)
    (hs : SmoothPadic P X) (ht : SmoothPadic Q Y) (r : ℕ+) :
    letI := fixedDescent_general X o hp hR hs r
    letI := fixedDescent_general Y v hq hS ht r
    bsNearbyMap P hp hR o X hs r ≫ fixedChange a g o v hp hq hs ht r =
      genericChange a g o v hp hq hs ht r ≫ (W).map (bsNearbyMap Q hq hS v Y ht r) :=
  nearbyIso_natural a g o v hp hq hR hS hs ht r

/-- Naturality in the formal target at a fixed perfect prism. -/
theorem nearbyIso_target {Z : PadicFormalTarget P} (f : Z ⟶ X)
    (hp : DeltaRing.IsPerfect p.val B) (hR : Perfectoid.IsIntegralPerfectoid p.val R)
    (hs : SmoothPadic P X) (ht : SmoothPadic P Z) (r : ℕ+) :
    (nearbyIso X o hp hR hs r).hom ≫ fixedChange (𝟙 P) (same Z ≫ f) o o hp hp hs ht r =
      genericChange (𝟙 P) (same Z ≫ f) o o hp hp hs ht r ≫
        (push (𝟙 P) (same Z ≫ f)).map (nearbyIso Z o hp hR ht r).hom :=
  nearbyIso_natural _ _ _ _ hp hp hR hR hs ht r

/-- Naturality for the base change of the given smooth target, without a
separate smoothness assumption on its pullback. -/
theorem nearbyIso_baseChange (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hR : Perfectoid.IsIntegralPerfectoid p.val R) (hS : Perfectoid.IsIntegralPerfectoid p.val S)
    (hs : SmoothPadic P X) (r : ℕ+) :
    (nearbyIso X o hp hR hs r).hom ≫
        fixedChange a (projection a X) o v hp hq hs (smooth_base a hs) r =
      genericChange a (projection a X) o v hp hq hs (smooth_base a hs) r ≫
        (push a (projection a X)).map (nearbyIso (bc a X) v hq hS (smooth_base a hs) r).hom :=
  nearbyIso_natural _ _ _ _ hp hq hR hS hs (smooth_base a hs) r

/-- The generator enters the generic calculation only in the proof of
invertibility. Its change at either end leaves this map unchanged. -/
theorem genericChange_orientation (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hs : SmoothPadic P X) (ht : SmoothPadic Q Y) (r : ℕ+)
    (i : P.obj.prism.Orientation) (j : Q.obj.prism.Orientation) :
    genericChange a g o v hp hq hs ht r = genericChange a g i j hp hq hs ht r := by
  rfl

/-- On the prescribed common Laurent coordinates, the two changes of
generator commute with the change of formal base. -/
theorem fixedChange_transition (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hs : SmoothPadic P X) (ht : SmoothPadic Q Y) (r : ℕ+)
    (i : P.obj.prism.Orientation) (j : Q.obj.prism.Orientation) :
    (fixedTransition P X hs r o i).hom ≫ fixedChange a g i j hp hq hs ht r =
      fixedChange a g o v hp hq hs ht r ≫ (W).map (fixedTransition Q Y ht r v j).hom := by
  change 𝟙 _ ≫ fixedChange a g o v hp hq hs ht r =
    fixedChange a g o v hp hq hs ht r ≫ (W).map (𝟙 _)
  erw [(W).map_id, id_comp, comp_id]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
