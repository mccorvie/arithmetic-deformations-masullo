module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Perfect
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Transition
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Change

/-!
# The smooth proper crystal over the completed chart rings
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift
open StacksDraft.Perfect (IsPerfect isPerfect_of_iso)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f] [IsProper f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

/-- Paper: Complete II.3.5.2.2, pp. 188–190. The three tower conditions for
the mixed crystalline rows of the given smooth proper morphism. -/
theorem finiteLevels : FiniteLevels (g := g) f where
  isPerfect := row_perfect f
  transition C a i := transition_isIso f C a (PerfectTower.succ_le (Nat.le_succ i))
  baseChange t θ := baseChange_isIso f t θ

/-- Paper: Complete II.3.5.2.2, p. 189. Perfectness over the limit of the
factorial quotients. -/
theorem special_perfect (C : Chart g) (a : SimplexCategory) :
    IsPerfect (specialComplex f C a).obj :=
  specialComplex_isPerfect f C a (row_perfect f C a) ((finiteLevels (g := g) f).transition C a)

/-- The natural projection to every positive factorial order is a derived
base change. -/
theorem reduction_isIso (C : Chart g) (a : SimplexCategory) (n : ℕ+) :
    IsIso (scalarTranspose (ringProjection f C a n).hom.toRingHom (rowReduction f C a n).hom) :=
  rowReduction_isIso f C a (row_perfect f C a) ((finiteLevels (g := g) f).transition C a) n

/-- The specified change of chart between special complexes is cartesian. -/
theorem special_change (t : C ⟶ D) (θ : a ⟶ b) :
    IsIso (scalarTranspose (specialBaseMap f t θ).hom.toRingHom (specialBaseChange f t θ).hom) :=
  specialBaseChange_isIso f t θ (row_perfect f C a) ((finiteLevels (g := g) f).transition C a)
    (row_perfect f D b) ((finiteLevels (g := g) f).transition D b) (baseChange_isIso f t θ)

/-- Paper: Complete II.3.5.2.2, pp. 189–190. The *given* change of chart
is cartesian at all factorial orders, with no compatible lifts required. -/
theorem row_change (t : C ⟶ D) (θ : a ⟶ b) (n : ℕ+) :
    IsIso (scalarTranspose (levelChange t θ n).hom.toRingHom (rowBaseChange f t θ n).hom) := by
  have hC := (isBaseChange_iff _).mpr (reduction_isIso f C a n)
  have hD := (isBaseChange_iff _).mpr (reduction_isIso f D b n)
  have hB := (isBaseChange_iff _).mpr (special_change f t θ)
  have e := congrArg (fun z ↦ PerfectTower.IsBaseChange (projectionChange f t θ n) z.hom)
    (rowReduction_change f t θ n)
  refine (isBaseChange_iff _).mp ((hC.comp_iff (projectionChange_left f t θ n) _).mpr ?_)
  exact (isBaseChange_composite_iff _ _ _).mp (e.mp ((isBaseChange_composite_iff _ _ _).mpr
    ((hB.comp_iff (projectionChange_right f t θ n) _).mp hD)))

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188, (II.3.5.2.5).
The derived completions form a crystal of perfect complexes. Both the
identity and the composition laws use the specified ring homomorphisms
and canonical transitivity of derived extension of scalars. -/
theorem perfect_crystal (hG : G.IsICrystalline) :
    (∀ (C : Chart g) (a : SimplexCategory), IsPerfect (completedComplex f N k C a)) ∧
    (∀ {C D : Chart g} {a b : SimplexCategory} (t : C ⟶ D) (θ : a ⟶ b),
      IsIso (completedComparison f N k t θ)) ∧
    (∀ (C : Chart g) (a : SimplexCategory), completedComparison f N k (𝟙 C) (𝟙 a) =
      extendId _ (completedBaseMap_id N k C a) (completedComplex f N k C a)) ∧
    ∀ {C D E : Chart g} {a b c : SimplexCategory} (t : C ⟶ D) (v : D ⟶ E)
      (θ : a ⟶ b) (η : b ⟶ c),
      extendComp (completedBaseMap_comp N k t v θ η) (completedComplex f N k C a) ≫
        (totalDerivedExtensionScalars.{u,u,0} (completedBaseMap N k v η)).functor.map
          (completedComparison f N k t θ) ≫ completedComparison f N k v η =
        completedComparison f N k (t ≫ v) (θ ≫ η) :=
  relative_crystal_perfect f N k hG (finiteLevels (g := g) f)

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
