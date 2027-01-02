module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeMaps
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeGeneric
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralCoordinateSteps

/-!
# Unit characterizations of the two vertical maps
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

section Abstract

variable {C E I J : Type*} [Category* C] [Category* E] [Category* I] [Category* J]
    (U : C ⥤ I) (V : E ⥤ J) (L : C ⥤ E) (N : J ⥤ I) (δ : U ⟶ L ⋙ V ⋙ N)

private theorem scalar {c d : C} {e f : E} (s : c ⟶ d) (t : e ⟶ f)
    (i : L.obj c ⟶ e) (j : L.obj d ⟶ f) (h : L.map s ≫ j = i ≫ t) :
    U.map s ≫ δ.app d ≫ N.map (V.map j) =
      (δ.app c ≫ N.map (V.map i)) ≫ N.map (V.map t) := by
  have q : U.map s ≫ δ.app d = δ.app c ≫ N.map (V.map (L.map s)) := δ.naturality s
  rw [← assoc, q, assoc, assoc, ← N.map_comp, ← V.map_comp, h, V.map_comp, N.map_comp]

private theorem square_unit {C E I J : Type*} [Category* C] [Category* E]
    [Category* I] [Category* J] (U : C ⥤ I) (V : E ⥤ J)
    (L : C ⥤ E) (N : J ⥤ I) (δ : U ⟶ L ⋙ V ⋙ N)
    {c d : C} {e f k : E} (s : c ⟶ d) (t : e ⟶ f) (i : L.obj c ⟶ e) (j : L.obj d ⟶ k)
    (l : f ⟶ k) (h : L.map s ≫ j = i ≫ t ≫ l) (hl : IsIso (V.map l)) :
    U.map s ≫ δ.app d ≫ N.map (V.map j ≫ inv (V.map l)) =
      (δ.app c ≫ N.map (V.map i)) ≫ N.map (V.map t) := by
  rw [N.map_comp, ← assoc (δ.app d), ← assoc, scalar U V L N δ s (t ≫ l) i j h,
    assoc, V.map_comp, N.map_comp, assoc (N.map (V.map t)), ← N.map_comp (V.map l), IsIso.hom_inv_id,
    N.map_id, comp_id]

private theorem finish {c : C} {e f : E} {k : J} (i : L.obj c ⟶ e) (j : e ⟶ f)
    (w : V.obj f ⟶ k) (l : L.obj c ⟶ f) (h : i ≫ j = l) :
    (δ.app c ≫ N.map (V.map i)) ≫ N.map (V.map j ≫ w) =
      δ.app c ≫ N.map (V.map l ≫ w) := by
  rw [assoc, ← N.map_comp, ← assoc, ← V.map_comp, h]

private theorem unital (N : J ⥤ I) {A₁ B₁ C₁ : I} {R₁ S₁ Z₁ : J}
    (d : A₁ ≅ B₁) (b : R₁ ≅ S₁) (s : C₁ ⟶ A₁) (t : Z₁ ⟶ R₁)
    (i : C₁ ⟶ N.obj Z₁) (k : A₁ ⟶ N.obj R₁) (h : s ≫ k = i ≫ N.map t) :
    (s ≫ d.hom) ≫ d.inv ≫ k ≫ N.map b.hom = i ≫ N.map (t ≫ b.hom) := by
  rw [assoc, d.hom_inv_id_assoc, ← assoc, h, assoc, N.map_comp]

private theorem remove {c : C} {d e : E} (x : L.obj c ⟶ d) (y : d ⟶ e)
    (z : L.obj c ⟶ e) (h : x ≫ y = z) (hy : IsIso (V.map y)) :
    δ.app c ≫ N.map (V.map z ≫ inv (V.map y)) = δ.app c ≫ N.map (V.map x) := by
  rw [← h, V.map_comp, assoc, IsIso.hom_inv_id, comp_id]

end Abstract

/-- The change of finite constant coefficients before taking either unit. -/
@[expose] def scalarChange (r : ℕ+) :
    (FX).obj (modelCoefficients X (m r)) ⟶ (W).obj ((FY).obj (modelCoefficients Y (m r))) :=
  (exchange a g).app _ ≫ (W).map ((FY).map (constantChange a g (m r)).hom)

theorem fixedChange_one (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hs : SmoothPadic P X) (ht : SmoothPadic Q Y) (r : ℕ+) :
    (FX).map (fixedUnit P X r) ≫ fixedChange a g o v hp hq hs ht r =
      scalarChange a g r ≫ (W).map ((FY).map (fixedUnit Q Y r)) :=
  square_unit (FX) (FY) (T) (W) (exchange a g) _ _ _ _ _ (fixedPull_one a g o hp r)
    (fixedArcUnit_formal Y v hq ht r)

theorem arcChange_step (r : ℕ+) :
    arcStep X r ≫ arcChange a g r = arcChange a g (r+1) ≫ (W).map (arcStep Y r) :=
  scalar (FX) (FY) (T) (W) (exchange a g) _ _ _ _ (arcPull_step a g r)

theorem arcChange_one (r : ℕ+) :
    (FX).map ((arcUnit X).app (modelCoefficients X (m r))) ≫ arcChange a g r =
      scalarChange a g r ≫ (W).map ((FY).map ((arcUnit Y).app (modelCoefficients Y (m r)))) :=
  scalar (FX) (FY) (T) (W) (exchange a g) _ _ _ _ (arcPull_one a g (m r))

/-- The nearby-cycles map restricts the canonical scalar to the canonical scalar. -/
theorem genericChange_one (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hs : SmoothPadic P X) (ht : SmoothPadic Q Y) (r : ℕ+) :
    nearbyOne X hp hs r ≫ genericChange a g o v hp hq hs ht r =
      scalarChange a g r ≫ (W).map (nearbyOne Y hq ht r) := by
  rw [← arcNearby_one X o, ← arcNearby_one Y v]
  exact unital (W) _ _ _ _ _ _ (arcChange_one a g r)

/-- Pullback of the generic unit on the actual analytic site computes
the map on nearby cycles. -/
theorem genericChange_analytic (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hs : SmoothPadic P X) (ht : SmoothPadic Q Y) (r : ℕ+) :
    (arcNearby X o hp hs r).hom ≫ genericChange a g o v hp hq hs ht r =
      (exchange a g).app ((arcSections X).obj (modelCoefficients X (m r))) ≫
        (W).map ((FY).map (genericPull a g (m r)) ≫
          (RmuStar Y).map (((analyticPull Y).mapDerivedCategorySingleFunctor 0).hom.app
            ((modelConstant Q Y).obj (AddCommGrpCat.of (ZMod (m r)))))) := by
  unfold genericChange
  rw [Iso.hom_inv_id_assoc]
  exact finish (FX) (FY) (T) (W) (exchange a g) _ _
    ((RmuStar Y).map (((analyticPull Y).mapDerivedCategorySingleFunctor 0).hom.app
      ((modelConstant Q Y).obj (AddCommGrpCat.of (ZMod (m r)))))) _
        (genericPull_arc a g (m r))

/-- On formal étale sheaves every unit-preserving pullback on the
fixed presheaves induces the constructed vertical map. -/
theorem fixedChange_of_map (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hs : SmoothPadic P X) (ht : SmoothPadic Q Y) (r : ℕ+)
    (l : (T).obj (KX r) ⟶ KY r)
    (h : (T).map (fixedUnit P X r) ≫ l = (constantChange a g (m r)).hom ≫ fixedUnit Q Y r) :
    fixedChange a g o v hp hq hs ht r =
      (exchange a g).app (KX r) ≫ (W).map ((FY).map l) :=
  remove (FX) (FY) (T) (W) (exchange a g) _ _ _ (fixedPull_of_map a g o hp r l h)
    (fixedArcUnit_formal Y v hq ht r)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
