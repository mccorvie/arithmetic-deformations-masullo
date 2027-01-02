module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Nerves
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_RootComparisons

/-!
# Relative Čech–Alexander diagrams as coherent nerves

Paper: Complete Theorem II.3.8.2.1, p. 208. Apply the comparison with chart cochains on every morphism of the diagonal chart category.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.OpenDescent
open Masullo.Foundations.PrismaticSite.SectionModels
open ProjectionBC ProjectionDescent Prismatic CrystallineTower.Finite
attribute [local instance] HasDerivedCategory.standard

open CrystallineTower.Marked NerveRoos ChaoticNerve HodgeTateChart
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

variable {i j k : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ}
local notation "C" i:arg => CategoryTheory.Functor.obj (charts f) i
local notation "u₀" a:arg => CategoryTheory.Functor.map (charts f) a
local notation "m₀" a:arg => move p N (u₀ a)
local notation "𝐏" => completedBP p N
local notation "B" => CompletedBase G p

local notation "Y₀" i:arg => adamsOver p N (IsAffineOpen.fromSpec (DiagonalChart.affine (C i)) ≫ f)


/-- The actual family of marked Čech–Alexander presentations on the diagonal charts. -/
def chartFamily : FrameFamily (P := 𝐏) (targets p f N) (charts f ⋙ resolution M) where
  Y i := Y₀ i
  u a := m₀ a
  cmp i := asSpectrum p N i
  natural a := asSpectrum_natural p N a
  K i := tests p N i
  nerve i := tests_nerve p N i
  change a := pullTests M a
  coeff i := coefficients p N i
  square a t := pullTests_square M a t
  cochains i :=
    @chartCochains A _ G N p _
    (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
    ((C i).affine.fromSpec ≫ f)
    (base_map (C i)) (cover p N (C i))
  equivariant {i j} a :=
    @chartCochains_square A _ G N p _
    (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
    (CrystallineTower.Finite.sections (C j)) _ _ (CrystallineTower.Finite.chart N (C j))
    ((C i).affine.fromSpec ≫ f) ((C j).affine.fromSpec ≫ f) (m₀ a)
    (base_map (C i)) (base_map (C j)) (CrystallineTower.Finite.restriction (u₀ a))
    (specMap_over (u₀ a)) (move_covers p N (u₀ a))
    (cover p N (C i)) (cover p N (C j)) ((resolution M).map (u₀ a)) (changeCover_restricts M (u₀ a))

/-- Identify the two chart complexes and their maps with the chosen nerve models. -/
theorem chartFamily_components (i : (AsSmall.{u+1} (DiagonalChart f))ᵒᵖᵒᵖ) :
    let e := @chartCochains A _ G N p _
      (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
      ((C i).affine.fromSpec ≫ f) (base_map (C i)) (cover p N (C i))
    ∃ (h : ((SiteSquare.low (𝐏).obj.carrier).mapHomologicalComplex (.up ℕ)).obj
        (SiteSquare.cochainsUp ((chartFamily M).Y i) ((chartFamily M).K i)) =
        ((SiteSquare.low (𝐏).obj.carrier).mapHomologicalComplex (.up ℕ)).obj
          (SiteSquare.cochainsUp (Y₀ i) (tests p N i)))
      (k : (chartFamily M).rootedDiagram.obj i =
        rootedRows ((tests p N i).obj ⦋0⦌)),
      ((chartFamily M).cochains i).inv ≫ eqToHom h = e.inv ∧
        (chartFamily M).fromCofaces.app i ≫ eqToHom k = e.inv ≫ byRoots (tests_nerve p N i) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The presentation data used to form the two comparison maps. -/
theorem chartFamily_def : chartFamily M =
    { Y i := Y₀ i
      u a := m₀ a
      cmp i := asSpectrum p N i
      natural a := asSpectrum_natural p N a
      K i := tests p N i
      nerve i := tests_nerve p N i
      change a := pullTests M a
      coeff i := coefficients p N i
      square a t := pullTests_square M a t
      cochains i :=
        @chartCochains A _ G N p _
        (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
        ((C i).affine.fromSpec ≫ f)
        (base_map (C i)) (cover p N (C i))
      equivariant {i j} a :=
        @chartCochains_square A _ G N p _
        (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
        (CrystallineTower.Finite.sections (C j)) _ _ (CrystallineTower.Finite.chart N (C j))
        ((C i).affine.fromSpec ≫ f) ((C j).affine.fromSpec ≫ f) (m₀ a)
        (base_map (C i)) (base_map (C j)) (CrystallineTower.Finite.restriction (u₀ a))
        (specMap_over (u₀ a)) (move_covers p N (u₀ a))
        (cover p N (C i)) (cover p N (C j)) ((resolution M).map (u₀ a)) (changeCover_restricts M (u₀ a)) } := by rfl

end Masullo.ADIV.PrimeComparison.MarkedDescent
