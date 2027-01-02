module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Infinitesimal
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Specialization

/-!
# The signed difference of first-order pullbacks on cohomology
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory AlgebraicGeometry Crystalline DividedPowers
open Masullo.PartII.Chapter2 (Chart)
open SpecialDiagonal SmoothLift
open scoped Simplicial Pointwise

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth g] (C : Chart g)
  (v : Derivation (A ⧸ G.I) (baseChartRing C) (baseChartRing C))

open PerfectTower CoefficientIdentification
variable {X : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
  (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

local notation "R" => baseChartRing C
local notation "targetD" => dualTarget R
local notation "P(" a ")" => basePresentation C a

open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard
local notation "H(" S "," d ")" => DerivedCategory.homologyFunctor (ModuleCat S) d

/-- The semilinear maps before transposition, after augmentation at degree zero. -/
@[expose] def vertexArrow (i : Fin 2) :=
  transfer (completedPoint_square C v f N k i) (completedBaseChange f N k (𝟙 C) (face i))

/-- Cohomology of the augmented relative complex. -/
@[expose] def atOrigin (d : ℤ) : ModuleCat.{u} R :=
  H(_,d).obj ((totalDerivedExtensionScalars.{u,u,0} (towerAugmentation N k C ⦋0⦌)).functor.obj
    (completedComplex f N k C ⦋0⦌))

/-- The semilinear maps on cohomology, taking values in one common module. -/
@[expose] def vertexClass (d : ℤ) (i : Fin 2) (x : atOrigin C f N k d) :
    H(DualNumber R,d).obj (firstOrder C v f N k) :=
  Cohomology.change (vertex v i) d (vertexArrow C v f N k i) x

theorem vertexClass_smul (d : ℤ) (i : Fin 2) (r : R) (x : atOrigin C f N k d) :
    vertexClass C v f N k d i (r • x) = vertex v i r • vertexClass C v f N k d i x :=
  map_smul (Cohomology.change (vertex v i) d (vertexArrow C v f N k i)).hom r x

/-- Paper: Complete II.3.5.2.2, p. 190. The signed first-order difference
uses vertex one minus vertex zero. -/
@[expose] def difference (d : ℤ) (x : atOrigin C f N k d) :
    H(DualNumber R,d).obj (firstOrder C v f N k) :=
  vertexClass C v f N k d 1 x - vertexClass C v f N k d 0 x

/-- The Leibniz identity for the difference before extracting the ε coefficient. -/
theorem difference_smul (d : ℤ) (r : R) (x : atOrigin C f N k d) :
    difference C v f N k d (r • x) =
      vertex v 1 r • difference C v f N k d x +
        (TrivSqZeroExt.inr (v r) : DualNumber R) • vertexClass C v f N k d 0 x := by
  unfold difference
  rw [vertexClass_smul, vertexClass_smul, ← vertex_difference v r, sub_smul, smul_sub]
  abel

variable [IsProper f]

/-- Both vertices of this first-order comparison give ordinary extension
of scalars on cohomology under exactly the two tests in II.3.5.2.4. -/
theorem vertex_cartesian (hG : G.IsICrystalline)
    (hp : FiniteReduction (g := g) f N k) (hs : SurjectiveReduction (g := g) f N k)
    (d : ℤ) (i : Fin 2) :
    IsIso (Cohomology.comparison (vertex v i) d (vertexArrow C v f N k i)) :=
  Cohomology.Split.cartesian _ d
    (Cohomology.Split.baseChange (completed_split f N k hG hp hs C ⦋0⦌) _
      (unit_isBaseChange (towerAugmentation N k C ⦋0⦌) _))
    _ ((isBaseChange_iff _).mpr (vertex_isIso C v f N k hG i))

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
