module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeConstants
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralCoordinates

/-!
# Restriction of the actual fixed fibre through the arc unit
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

/-- Pull back the fixed fibre into its arc sections over the new base.
The unit of the prismatic algebra determines this map uniquely. -/
@[expose] def fixedPull (hp : DeltaRing.IsPerfect p.val B) (r : ℕ+) :
    (T).obj (KX r) ⟶ (arcSections Y).obj (KY r) :=
  lift Y ((T).map (fixedUnit P X r)) (arc_local a g _ (fixedUnit_sections X o hp r))
    ((constantChange a g (m r)).hom ≫ fixedUnit Q Y r ≫ (arcUnit Y).app (KY r))

@[reassoc] theorem fixedPull_one (hp : DeltaRing.IsPerfect p.val B) (r : ℕ+) :
    (T).map (fixedUnit P X r) ≫ fixedPull a g o hp r =
      (constantChange a g (m r)).hom ≫ fixedUnit Q Y r ≫ (arcUnit Y).app (KY r) :=
  lift_spec Y _ (arc_local a g _ (fixedUnit_sections X o hp r)) _

theorem fixedPull_unique (hp : DeltaRing.IsPerfect p.val B) (r : ℕ+)
    (l : (T).obj (KX r) ⟶ (arcSections Y).obj (KY r))
    (h : (T).map (fixedUnit P X r) ≫ l =
      (constantChange a g (m r)).hom ≫ fixedUnit Q Y r ≫ (arcUnit Y).app (KY r)) :
    l = fixedPull a g o hp r :=
  lift_unique Y _ (arc_local a g _ (fixedUnit_sections X o hp r)) _ _ h

/-- Every unit-preserving map on the fixed presheaves gives exactly this
base change after passage to the target arc sections. -/
theorem fixedPull_of_map (hp : DeltaRing.IsPerfect p.val B) (r : ℕ+)
    (l : (T).obj (KX r) ⟶ KY r)
    (h : (T).map (fixedUnit P X r) ≫ l = (constantChange a g (m r)).hom ≫ fixedUnit Q Y r) :
    l ≫ (arcUnit Y).app (KY r) = fixedPull a g o hp r := by
  apply fixedPull_unique
  rw [← assoc, h]
  exact assoc _ _ _

/-- Compatibility between the two uniquely characterized restrictions. -/
theorem fixedPull_arc (hp : DeltaRing.IsPerfect p.val B) (r : ℕ+) :
    fixedPull a g o hp r = (T).map (fixedToConstants X o hp r) ≫ arcPull a g (m r) ≫
      (arcSections Y).map (fixedUnit Q Y r) := by
  symm
  apply fixedPull_unique
  erw [← assoc, ← Functor.map_comp, fixedToConstants_one, arcPull_one_assoc]
  exact congrArg ((constantChange a g (m r)).hom ≫ ·)
    ((arcUnit Y).naturality (fixedUnit Q Y r)).symm

section Abstract

private theorem step_square_fixed {C E : Type*} [Category* C] [Category* E]
    (U : C ⥤ E) (V : E ⥤ E) (η : 𝟭 E ⟶ V)
    {c d e f : C} {i j k l : E} (x : c ⟶ d) (y : e ⟶ f)
    (s : c ⟶ e) (t : d ⟶ f) (h : x ≫ t = s ≫ y)
    (u : i ⟶ j) (v : k ⟶ l) (w : i ⟶ k) (z : j ⟶ l) (b : u ≫ z = w ≫ v)
    (a : U.obj c ⟶ i) (g : U.obj e ⟶ k) (p : U.obj d ⟶ V.obj j) (q : U.obj f ⟶ V.obj l)
    (h₁ : U.map x ≫ p = a ≫ u ≫ η.app j) (h₂ : U.map y ≫ q = g ≫ v ≫ η.app l)
    (h₃ : U.map s ≫ g = a ≫ w) :
    U.map x ≫ U.map t ≫ q = U.map x ≫ p ≫ V.map z := by
  have hz : z ≫ η.app l = η.app j ≫ V.map z := η.naturality _
  rw [← assoc, ← U.map_comp, h, U.map_comp, assoc, h₂, ← assoc, h₃, assoc,
    ← assoc w, ← b, assoc, hz, ← assoc (U.map x), h₁, assoc, assoc]

end Abstract

theorem fixedPull_step (hp : DeltaRing.IsPerfect p.val B) (r : ℕ+) :
    (T).map (DerivedCategory.Q.map (fixedPresheafStep P X r)) ≫ fixedPull a g o hp r =
      fixedPull a g o hp (r+1) ≫ (arcSections Y).map
        (DerivedCategory.Q.map (fixedPresheafStep Q Y r)) := by
  apply arc_ext Y _ (arc_local a g _ (fixedUnit_sections X o hp (r+1)))
  exact step_square_fixed (T) (arcSections Y) (arcUnit Y) _ _ _ _ (fixedUnit_step P X r)
    _ _ _ _ (fixedUnit_step Q Y r) _ _ _ _ (fixedPull_one a g o hp (r+1))
      (fixedPull_one a g o hp r) (constantChange_step a g r)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
