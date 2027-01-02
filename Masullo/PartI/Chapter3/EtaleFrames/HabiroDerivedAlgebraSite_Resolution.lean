module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_Alternating
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsAlgebras

/-!
# The limit of algebras on a small diagram

Paper: Complete I.2.1.2.1, pp. 55–56. The resolution of a diagram of cosimplicial
algebras computes its coherent limit over the full indexing category.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural SiteMultiplication
open Masullo.Complete.UncompletedCrystalline
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open Masullo.ADIV.PrimeComparison
open SSet SSet.HomotopyCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "HH" => CommRingCat.of Habiro
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Habiro : Type 1)
local notation "U" => universal
local notation "forgetA" => algebraToDerived HH
local notation "valA" X:max => HomotopyCategory.mk (algebraOf U X)
local notation "res" f:max => homMk (algebraMapOf U f)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ Q)


open Holim
local notation "AC" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))

/-- A natural quasi-isomorphism from alternating cochains to totalization. -/
@[expose] def alternatingProjection : AC ⟶ allFamily ⋙ totalization HH :=
  Functor.whiskerRight
    (show affineCochains Habiro ⟶ EInfinity.normalization Habiro from
      { app := normalizeArrow, naturality := fun _ _ f => normalizeArrow_natural f })
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))

theorem alternatingProjection_quasiIso (X : Nerve) :
    QuasiIso (alternatingProjection.app X) :=
  (quasiIso_extendMap_iff (normalizeArrow X) upN).mpr (normalizeArrow_quasiIso X)

variable {J : Type} [SmallCategory J] (F : J ⥤ Nerve)

/-- Restrict the coherent algebra functor to a small diagram of cosimplicial algebras. -/
@[expose] def totalDiagram : (nerve (ULift.{1} J)) ⟶ (TotalLoc.derivedAlgebras HH).obj := nerveMap ((ULift.downFunctor : ULift.{1} J ⥤ J) ⋙ F) ≫ (U).functor

theorem algebraCone_exists :
    ∃ c : join Δ[0] (nerve (ULift.{1} J)) ⟶ (TotalLoc.derivedAlgebras HH).obj,
      apex c = algebraOf U (bar F) ∧ IsLimitCone c ∧ Alike (join.inr _ _ ≫ c) (totalDiagram F) := by
  obtain ⟨G, a, B, hpt, ha, -, ⟨hL⟩, hr, hb⟩ := bar_resolution F
  let d := RowLimit.strict G B
  have hd := RowLimit.realized_limit G B AC hL hr 0 hb
  refine ⟨d ≫ (U).functor, ?_, ?_, ?_⟩
  · erw [apex_comp, apex, RowLimit.strict_left, SSet.yonedaEquiv_const, hpt]
    rfl
  · exact (U).limit_of_complex HabiroFamily.normalization AC alternatingProjection
      alternatingProjection_quasiIso d hd
  · have := (TotalLoc.derivedAlgebras HH).property
    have H := alike_of_transformation (Functor.whiskerLeft (ULift.downFunctor : ULift.{1} J ⥤ J) a) (U).functor
      (fun i => by
        have e := edge_of_iso (a.app i.down)
          ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (ha i.down))
        refine (Edge.isEquivalence_iff_of_edge_eq (e' := algebraMapOf U (a.app i.down)) ?_).mpr e
        rfl)
    rw [← Category.assoc, RowLimit.strict_right]
    exact H.symm


end Masullo.Complete.EInfinity.HabiroFamily
