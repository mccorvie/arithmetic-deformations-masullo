module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_ChartLimit
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexEvaluation
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_Projection

/-!
# The algebraic realization with all its evaluation squares

Paper: Complete I.2.1.2.1, pp. 55–56. We compare a single limiting cone to all the
ordinary maps into one resolution, using the induced map on each projection.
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


open Holim SectionLimit.Reindex Masullo.Roos
local notation "DH" => TotalLoc.derivedAlgebras HH
local notation "AC" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))

section
variable {J : Type} [SmallCategory J] {I : Type 1} [Category.{0} I]

theorem cone_from_resolution (G : J ⥤ Nerve) (B : Cone G)
    (hL : IsLimit ((AC).mapCone B))
    (hr : ∀ d, RoAcyclic ((G ⋙ AC) ⋙ HomologicalComplex.eval _ _ d))
    (hb : ∀ d : ℤ, d < 0 → ∀ j, IsZero (((G ⋙ AC).obj j).X d))
    (e : I ≌ ULift.{1} J) (S : I ⥤ Nerve) (a : S ⟶ e.functor ⋙ ULift.downFunctor ⋙ G)
    (ha : ∀ i, IsIso (Q.map (Amap (a.app i)))) :
    ∃ (c : join Δ[0] (nerve I) ⟶ (DH).obj) (h : join.inr _ _ ≫ c = nerveMap S ≫ (U).functor)
      (φ : valA (B.pt) ⟶ HomotopyCategory.mk (tip c)),
      IsLimitCone c ∧ IsIso φ ∧ ∀ i : I,
        φ ≫ leg (U).functor c h i ≫ res (a.app i) = res (B.π.app (e.functor.obj i).down) := by
  have := (DH).property
  have hd := RowLimit.realized_limit G B AC hL hr 0 hb
  have hl := (U).limit_of_complex HabiroFamily.normalization AC alternatingProjection
    alternatingProjection_quasiIso (RowLimit.strict G B) hd
  exact via_strict G B e (U).functor hl S a (fun i => edge_of_iso _ (ha i))

end

/-- Underlying map in the derived category, expressed in alternating cochains. -/
@[expose] def underlyingArrow {X Y : Nerve} (f : valA X ⟶ valA Y) :
    Q.obj (A X) ⟶ Q.obj (A Y) :=
  (barIso X).hom ≫ (forgetA).map f ≫ (barIso Y).inv

theorem underlyingArrow_map {X Y : Nerve} (f : X ⟶ Y) :
    underlyingArrow (res f) = Q.map (Amap f) := by
  unfold underlyingArrow
  rw [← Category.assoc, barIso_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem underlyingArrow_comp {X Y Z : Nerve} (f : valA X ⟶ valA Y) (g : valA Y ⟶ valA Z) :
    underlyingArrow (f ≫ g) = underlyingArrow f ≫ underlyingArrow g := by
  unfold underlyingArrow
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc ((forgetA).map f),
    Iso.inv_hom_id_assoc]

theorem underlyingArrow_square {X Y Z V : Nerve} (r : X ⟶ Y) (f : valA Y ⟶ valA Z)
    (a : Z ⟶ V) (p : X ⟶ V) (h : res r ≫ f ≫ res a = res p) :
    Q.map (Amap r) ≫ underlyingArrow f ≫ Q.map (Amap a) = Q.map (Amap p) := by
  rw [← underlyingArrow_map, ← underlyingArrow_map, ← underlyingArrow_map,
    ← underlyingArrow_comp, ← underlyingArrow_comp, h]

end Masullo.Complete.EInfinity.HabiroFamily
