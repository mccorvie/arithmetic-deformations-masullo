module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Site
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Even
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Split
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Extension

/-!
# Reduction tests on the completed chart complexes
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift
open StacksDraft.Perfect (IsPerfect isPerfect_of_iso)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f] [IsProper f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

open CoefficientIdentification EffectivityUncompleted
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

open Cohomology (Split split_of_surjective surjective_of_even)
local notation "H(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R) i
local notation "red(" C "," a ")" => Ideal.Quotient.mk (completedIdeal N k C a)

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. The derived reduction of
the actual chart complex modulo the extended prism ideal. -/
@[expose] def reduced (C : Chart g) (a : SimplexCategory) :
    DerivedCategory (ModuleCat.{u} (completedBaseRing N k C a ⧸ completedIdeal N k C a)) :=
  (totalDerivedExtensionScalars.{u,u,0} (red(C,a))).functor.obj (completedComplex f N k C a)

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. Ordinary cohomology
of the derived reduction is finite projective in every degree. -/
@[expose] def FiniteReduction : Prop :=
  ∀ (C : Chart g) (a : SimplexCategory) (i : ℤ),
    Module.Finite (completedBaseRing N k C a ⧸ completedIdeal N k C a)
      (H(_,i).obj (reduced f N k C a)) ∧
    Module.Projective (completedBaseRing N k C a ⧸ completedIdeal N k C a)
      (H(_,i).obj (reduced f N k C a))

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. Surjectivity on
cohomology of the canonical reduction unit. -/
@[expose] def SurjectiveReduction : Prop :=
  ∀ (C : Chart g) (a : SimplexCategory) (i : ℤ), Function.Surjective
    (Cohomology.change (red(C,a)) i ((totalDerivedExtensionScalars.{u,u,0} (red(C,a))).adjunction.unit.app (completedComplex f N k C a)))

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. Reduced cohomology is
concentrated in even degrees. -/
@[expose] def EvenReduction : Prop :=
  ∀ (C : Chart g) (a : SimplexCategory) (i : ℤ), Odd i →
    IsZero (H(_,i).obj (reduced f N k C a))

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. The even-degree test
implies the surjectivity hypothesis on the completed charts. -/
theorem even_surjective (hG : G.IsICrystalline)
    (hp : FiniteReduction (g := g) f N k) (hz : EvenReduction (g := g) f N k) :
    SurjectiveReduction (g := g) f N k := by
  intro C a
  have := completedBaseRing_isAdicComplete N k C a
  exact surjective_of_even _ ((perfect_crystal (g := g) f N k hG).1 C a) _
    (unit_isBaseChange (red(C,a)) _) (fun i ↦ (hp C a i).2) (hz C a)

/-- The two tests split every chart before any further change of coefficients. -/
theorem completed_split (hG : G.IsICrystalline)
    (hp : FiniteReduction (g := g) f N k) (hs : SurjectiveReduction (g := g) f N k)
    (C : Chart g) (a : SimplexCategory) : Split (completedComplex f N k C a) := by
  have := completedBaseRing_isAdicComplete N k C a
  exact split_of_surjective _ ((perfect_crystal (g := g) f N k hG).1 C a) _
    (unit_isBaseChange (red(C,a)) _) (hp C a) (hs C a)

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. The original completed
cohomology modules are finite projective. -/
theorem completed_finite (hG : G.IsICrystalline)
    (hp : FiniteReduction (g := g) f N k) (hs : SurjectiveReduction (g := g) f N k)
    (C : Chart g) (a : SimplexCategory) (i : ℤ) :
    Module.Finite (completedBaseRing N k C a) (H(_,i).obj (completedComplex f N k C a)) ∧
    Module.Projective (completedBaseRing N k C a) (H(_,i).obj (completedComplex f N k C a)) :=
  Split.projective i (completed_split f N k hG hp hs C a)

/-- The actual change of completed charts commutes with cohomology. -/
theorem completed_cartesian (hG : G.IsICrystalline)
    (hp : FiniteReduction (g := g) f N k) (hs : SurjectiveReduction (g := g) f N k)
    (t : C ⟶ D) (θ : a ⟶ b) (i : ℤ) :
    IsIso (Cohomology.comparison (completedBaseMap N k t θ) i (completedBaseChange f N k t θ)) :=
  Split.cartesian _ i (completed_split f N k hG hp hs C a) _
    ((isBaseChange_iff _).mpr ((perfect_crystal (g := g) f N k hG).2.1 t θ))

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
