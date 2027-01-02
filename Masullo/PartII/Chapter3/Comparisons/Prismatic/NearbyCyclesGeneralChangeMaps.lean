module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeFixed

/-!
# Canonical comparison under changes of formal target and base prism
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

/-- Restrict on the formal charts and take the canonical map on arc sections. -/
@[expose] def arcChange (r : ℕ+) :
    (FX).obj ((arcSections X).obj (modelCoefficients X (m r))) ⟶
      (W).obj ((FY).obj ((arcSections Y).obj (modelCoefficients Y (m r)))) :=
  (exchange a g).app _ ≫ (W).map ((FY).map (arcPull a g (m r)))

/-- The map of nearby cycles induced by pullback on the punctured
generic fibres, computed by the canonical arc comparison for constants. -/
@[expose] def genericChange (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hs : SmoothPadic P X) (ht : SmoothPadic Q Y) (r : ℕ+) :
    Rpsi P hp X hs r ⟶ (W).obj (Rpsi Q hq Y ht r) :=
  (arcNearby X o hp hs r).inv ≫ arcChange a g r ≫ (W).map (arcNearby Y v hq ht r).hom

/-- Restrict the fixed points by the unique unital map into the new arc
sections and descend on the new formal étale site. -/
@[expose] def fixedChange (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hs : SmoothPadic P X) (ht : SmoothPadic Q Y) (r : ℕ+) :
    fixedAt P X hs r o ⟶ (W).obj (fixedAt Q Y ht r v) :=
  (exchange a g).app (KX r) ≫ (W).map ((FY).map (fixedPull a g o hp r) ≫
    inv (I := fixedArcUnit_formal Y v hq ht r) ((FY).map ((arcUnit Y).app (KY r))))

section Abstract

private theorem change_arc {C E I J : Type*} [Category* C] [Category* E]
    [Category* I] [Category* J] (U : C ⥤ I) (V : E ⥤ J) (L : C ⥤ E) (N : J ⥤ I)
    (δ : U ⟶ L ⋙ V ⋙ N) {c d : C} {e f k : E} (x : c ⟶ d) (y : e ⟶ f)
    (z : L.obj d ⟶ k) (t : k ⟶ f) (w : L.obj c ⟶ f)
    (ht : IsIso t) (hy : IsIso (V.map y)) (h : w = L.map x ≫ z ≫ t) :
    (δ.app c ≫ N.map (V.map w ≫ inv (V.map y))) ≫ N.map (V.map (y ≫ inv t)) =
      U.map x ≫ δ.app d ≫ N.map (V.map z) := by
  have q : U.map x ≫ δ.app d = δ.app c ≫ N.map (V.map (L.map x)) := δ.naturality x
  rw [assoc, ← N.map_comp, assoc, V.map_comp, IsIso.inv_hom_id_assoc,
    ← V.map_comp, h, assoc, assoc, IsIso.hom_inv_id, comp_id, V.map_comp,
    N.map_comp, ← assoc (U.map x), q, assoc]

private theorem compare {I J : Type*} [Category* I] [Category* J] (N : J ⥤ I)
    {c d e : I} {f k l : J} (x : c ≅ d) (u : d ≅ e) (i : e ≅ c)
    (y : f ≅ k) (v : k ≅ l) (j : l ≅ f) (a : e ⟶ N.obj l) (b : d ⟶ N.obj k)
    (h : b ≫ N.map v.hom = u.hom ≫ a)
    (s : x.hom ≫ u.hom = i.inv) (t : y.hom ≫ v.hom = j.inv) :
    x.hom ≫ b = (i.inv ≫ a ≫ N.map j.hom) ≫ N.map y.hom := by
  apply (cancel_mono (N.map v.hom)).mp
  rw [assoc, h, ← assoc, s, assoc, assoc, assoc, ← N.map_comp, t, ← N.map_comp,
    j.hom_inv_id, N.map_id, comp_id]

end Abstract

theorem fixedChange_arc (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hs : SmoothPadic P X) (ht : SmoothPadic Q Y) (r : ℕ+) :
    fixedChange a g o v hp hq hs ht r ≫ (W).map (fixedArc Y v hq ht r).hom =
      (fixedArc X o hp hs r).hom ≫ arcChange a g r :=
  change_arc (FX) (FY) (T) (W) (exchange a g) (fixedToConstants X o hp r)
    ((arcUnit Y).app (KY r)) (arcPull a g (m r)) ((arcSections Y).map (fixedUnit Q Y r))
    (fixedPull a g o hp r) (fixedUnit_sections Y v hq r) (fixedArcUnit_formal Y v hq ht r)
    (fixedPull_arc a g o hp r)

/-- Paper: Complete Theorem II.3.8.4.1, pp. 211–212. Naturality of the named
comparison for a formal morphism over any change of perfect base prism.
The two vertical maps are constructed independently, using the generic
and the fixed units respectively. -/
theorem nearbyIso_natural (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hR : Perfectoid.IsIntegralPerfectoid p.val R) (hS : Perfectoid.IsIntegralPerfectoid p.val S)
    (hs : SmoothPadic P X) (ht : SmoothPadic Q Y) (r : ℕ+) :
    (nearbyIso X o hp hR hs r).hom ≫ fixedChange a g o v hp hq hs ht r =
      genericChange a g o v hp hq hs ht r ≫ (W).map (nearbyIso Y v hq hS ht r).hom :=
  compare (W) _ _ _ _ _ _ _ _ (fixedChange_arc a g o v hp hq hs ht r)
    (nearbyIso_arc X o hp hR hs r) (nearbyIso_arc Y v hq hS ht r)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
