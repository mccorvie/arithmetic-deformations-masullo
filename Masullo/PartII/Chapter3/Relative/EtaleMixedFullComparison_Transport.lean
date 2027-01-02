module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Normalization

/-!
# First-order transport on relative de Rham cohomology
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

open CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard
variable [IsProper f]
local notation "H(" S "," d ")" => DerivedCategory.homologyFunctor (ModuleCat S) d
local notation "E(" i ")" => ModuleCat.extendScalars (vertex v i)

/-- De Rham cohomology of X_U relative to U in the small module universe. -/
@[expose] def deRhamClasses (d : ℤ) : ModuleCat.{u} R :=
  H(_,d).obj (Stacks.DeRhamSmooth.affineDeRhamModel (pullback.snd f C.U.hom))

/-- The same augmentation is used at both vertices. -/
@[expose] def originIso (hG : G.IsICrystalline) (d : ℤ) :
    atOrigin C f N k d ≅ deRhamClasses C f d :=
  H(_,d).mapIso (augmentationIso f N k hG C ⦋0⦌)

/-- The signed difference evaluated on relative de Rham classes. -/
@[expose] def onClasses (hG : G.IsICrystalline) (d : ℤ) (x : deRhamClasses C f d) :=
  difference C v f N k d ((originIso C f N k hG d).inv x)

theorem onClasses_zero (hG : G.IsICrystalline) (d : ℤ) (x : deRhamClasses C f d) :
    Cohomology.change (constantPart C) d (foldArrow C v f N k)
      (onClasses C v f N k hG d x) = 0 :=
  difference_zero C v f N k d _

theorem onClasses_smul (hG : G.IsICrystalline) (d : ℤ) (r : R) (x : deRhamClasses C f d) :
    onClasses C v f N k hG d (r • x) =
      vertex v 1 r • onClasses C v f N k hG d x +
        (TrivSqZeroExt.inr (v r) : DualNumber R) •
          vertexClass C v f N k d 0 ((originIso C f N k hG d).inv x) := by
  exact (congrArg (difference C v f N k d)
    (map_smul (originIso C f N k hG d).inv.hom r x)).trans (difference_smul C v f N k d r _)

/-- Paper: Complete II.3.5.2.4, p. 191. Base change to the two vertices
on ordinary de Rham cohomology under the two tests of the corollary. -/
@[expose] def classVertexIso (hG : G.IsICrystalline)
    (hp : FiniteReduction (g := g) f N k) (hs : SurjectiveReduction (g := g) f N k)
    (d : ℤ) (i : Fin 2) :
    E(i).obj (deRhamClasses C f d) ≅ H(DualNumber R,d).obj (firstOrder C v f N k) :=
  E(i).mapIso (originIso C f N k hG d).symm ≪≫
    @asIso _ _ _ _ _ (vertex_cartesian C v f N k hG hp hs d i)

/-- Paper: Complete II.3.5.2.4, p. 191. Infinitesimal transport on the
cohomology module with the orientation from vertex one to vertex zero. -/
@[expose] def classTransport (hG : G.IsICrystalline)
    (hp : FiniteReduction (g := g) f N k) (hs : SurjectiveReduction (g := g) f N k)
    (d : ℤ) :
    E(1).obj (deRhamClasses C f d) ≅ E(0).obj (deRhamClasses C f d) :=
  classVertexIso C v f N k hG hp hs d 1 ≪≫ (classVertexIso C v f N k hG hp hs d 0).symm

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
