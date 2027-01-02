module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Diagram
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Roos

/-!
# Čech nerves over the diagonal chart diagram

Paper: Complete Theorem II.3.8.2.1, p. 208. Every restriction is a change of marked tests, with its actual map of structure rings.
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

local notation "Y" i:arg => adamsOver p N (IsAffineOpen.fromSpec (DiagonalChart.affine (C i)) ≫ f)

variable (p N)

/-- A relative Čech nerve of prismatic tests for one diagonal chart. -/
@[expose] def tests
    (i : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ) : SimplexCategory ⥤ (Site (𝐏) (Y i))ᵒᵖ :=
  @chartNerve A _ G N p _
    (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
    ((C i).affine.fromSpec ≫ f)
    (base_map (C i)) (cover p N (C i))

theorem tests_nerve
    (i : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ) : IsNerve (tests p N i) :=
  @chartNerve_isNerve A _ G N p _
    (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
    ((C i).affine.fromSpec ≫ f)
    (base_map (C i)) (cover p N (C i)) (cover_spec p N (C i))

variable {p N}

/-- A change of nerves over the corresponding map of formal targets. -/
@[expose] def pullTests (M : MarkedFamily p N f) (a : i ⟶ j) :
    tests p N i ⟶ tests p N j ⋙ (siteMap (m₀ a)).op :=
  @chartNerveMap A _ G N p _
    (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
    (CrystallineTower.Finite.sections (C j)) _ _ (CrystallineTower.Finite.chart N (C j))
    ((C i).affine.fromSpec ≫ f) ((C j).affine.fromSpec ≫ f) (m₀ a)
    (base_map (C i)) (base_map (C j)) (CrystallineTower.Finite.restriction (u₀ a))
    (specMap_over (u₀ a)) (move_covers p N (u₀ a))
    (cover p N (C i)) (cover p N (C j)) ((resolution M).map (u₀ a)) (changeCover_restricts M (u₀ a))

variable (p N)

/-- The coefficients of these nerves are the given Čech–Alexander algebras. -/
@[expose] def coefficients
    (i : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ) :
    tests p N i ⋙ deltaRings (𝐏) (Y i) ≅ (cover p N (C i)).algebras :=
  @chartCoefficients A _ G N p _
    (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
    ((C i).affine.fromSpec ≫ f)
    (base_map (C i)) (cover p N (C i))

variable {p N}

/-- The map on coefficients is the given algebra map, for every simplex. -/
theorem pullTests_square (a : i ⟶ j) (t : SimplexCategory) :
    (deltaRings (𝐏) (Y i)).map ((@chartNerveMap A _ G N p _
    (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
    (CrystallineTower.Finite.sections (C j)) _ _ (CrystallineTower.Finite.chart N (C j))
    ((C i).affine.fromSpec ≫ f) ((C j).affine.fromSpec ≫ f) (m₀ a)
    (base_map (C i)) (base_map (C j)) (CrystallineTower.Finite.restriction (u₀ a))
    (specMap_over (u₀ a)) (move_covers p N (u₀ a))
    (cover p N (C i)) (cover p N (C j)) ((resolution M).map (u₀ a)) (changeCover_restricts M (u₀ a))).app t) ≫ (@chartCoefficients A _ G N p _
    (CrystallineTower.Finite.sections (C j)) _ _ (CrystallineTower.Finite.chart N (C j))
    ((C j).affine.fromSpec ≫ f)
    (base_map (C j)) (cover p N (C j))).hom.app t =
      (@chartCoefficients A _ G N p _
    (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
    ((C i).affine.fromSpec ≫ f)
    (base_map (C i)) (cover p N (C i))).hom.app t ≫ ((resolution M).map (u₀ a)).app t :=
  @chartNerveMap_coefficients A _ G N p _
    (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
    (CrystallineTower.Finite.sections (C j)) _ _ (CrystallineTower.Finite.chart N (C j))
    ((C i).affine.fromSpec ≫ f) ((C j).affine.fromSpec ≫ f) (m₀ a)
    (base_map (C i)) (base_map (C j)) (CrystallineTower.Finite.restriction (u₀ a))
    (specMap_over (u₀ a)) (move_covers p N (u₀ a))
    (cover p N (C i)) (cover p N (C j)) ((resolution M).map (u₀ a)) (changeCover_restricts M (u₀ a)) t

end Masullo.ADIV.PrimeComparison.MarkedDescent
