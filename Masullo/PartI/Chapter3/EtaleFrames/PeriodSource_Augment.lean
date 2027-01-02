module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Units
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Original
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Boundary

/-!
# The algebra augmentation of the period cover

Paper: Complete I.3.5.3.1, pp. 102–103. Use the genuine principal
localization maps into each labelled intersection. In the target
diagram the chosen finite Taylor models cover every intersection.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits SSet Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
open Masullo.ADII.Higher Masullo.ADII.Scholze Masullo.Complete.EInfinity
open SectionLimit AlgebraTotalization AbsoluteTaylor Principal Principal.Tuple
open Masullo.Foundations.ChartSite
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothZ.FullSubcategory
local notation "SB" => Affine.commonFunctor
local notation "Ind" => Atlas × SimplexCategory
local notation "a₀" => (CategoryTheory.Prod.fst Atlas SimplexCategory ⋙ Atlas.underlying)
local notation "RS" => CommRingCat.of Sh
local notation "rt" => RelativeAlgebra.functor Sh
local notation "Ev" => ChainAlgebra.evaluation RS
local notation "U" => Factor.allFrames

section

variable {R : CommRingCat.{0}} (F : Sm ⥤ ChainAlgebra R)

/-- Product of the algebra maps to all intersections, including the
unique map to an empty product. -/
@[expose] def augmentAt (D : Ind) :
    (a₀ ⋙ F).obj D ⟶ term (Factor.rings ⋙ F) D :=
  ChainAlgebra.productLift (factor (Factor.rings ⋙ F) D)
    (fun x => F.map (Factor.baseMap.app ⟨D, x⟩))

theorem augmentAt_project (D : Ind) (x : Label D) :
    augmentAt F D ≫ Tuple.project (Factor.rings ⋙ F) D x =
      F.map (Factor.baseMap.app ⟨D, x⟩) := rfl

/-- The full strict augmentation in both coordinates. -/
@[expose] def augment : a₀ ⋙ F ⟶ terms (Factor.rings ⋙ F) where
  app := augmentAt F
  naturality {D E} f := by
    apply term_ext
    intro y
    change ((a₀ ⋙ F).map f ≫ augmentAt F E) ≫ _ =
      (augmentAt F D ≫ transition _ f) ≫ _
    erw [Category.assoc, augmentAt_project, Category.assoc, transition_project,
      ← Category.assoc, augmentAt_project]
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (Factor.baseMap.naturality (Factor.arrow f y))).trans
        (F.map_comp _ _))

/-- The square of augmentation maps for a strict change of algebras. -/
theorem augment_natural {G : Sm ⥤ ChainAlgebra R} (u : F ⟶ G) :
    Functor.whiskerLeft a₀ u ≫ augment G =
      augment F ≫ Tuple.transform (Functor.whiskerLeft Factor.rings u) := by
  refine NatTrans.ext (funext fun D => term_ext _ fun x => ?_)
  exact (u.naturality (Factor.baseMap.app ⟨D,x⟩)).symm

end

/-- The absolute Taylor chain algebra in its original coefficients. -/
@[expose] def taylorChains : Sm ⥤ ChainAlgebra RS := SB ⋙ rt

/-- Finite stages in the category of chain algebras. -/
@[expose] def stageChains : Factor ⥤ ChainAlgebra RS := stages U ⋙ rt

/-- This map comes from the defining inclusions, before scalar extension. -/
@[expose] def stageInclusion : stageChains ⟶ Factor.rings ⋙ taylorChains :=
  Functor.whiskerRight (toCommon U) rt

theorem comparison_quasi (x : Factor) : QuasiIso ((Ev).map (stageInclusion.app x)) := by
  let f := (toCommon U).app x
  let Qh := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh) ⋙ DerivedCategory.Q
  have := (TotalLoc.derivedAlgebras RS).property
  have a : IsIso (Qh.map ((Masullo.Complete.EInfinity.normalization Sh).map f)) :=
    (NatIso.isIso_map_iff (Functor.isoWhiskerRight normalizedIso Qh) f).mpr
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
        ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (toCommon_quasi U x)))
  have b := (AbsoluteTaylor.universal.equivalence_iff AbsoluteTaylor.normalization f).mpr
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp a)
  have h := (realize_limit Sh AbsoluteTaylor.universal).isEquivalence_iff (nerve.edgeMk f).edge
  refine (AlgebraRoof.map_iso_iff _).mp ?_
  have i := h.mpr ((Edge.isEquivalence_iff_of_edge_eq
    (e := (nerve.edgeMk f).map AbsoluteTaylor.universal.functor) (by rfl)).mp b)
  have e : ((nerve.edgeMk (stageInclusion.app x)).map
      (OperatorRealization.algebras RS)).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq
      (e := (Edge.mk' (nerve.edgeMk f).edge).map (OperatorOrdinal.realize Sh))
      (e' := (nerve.edgeMk (stageInclusion.app x)).map (OperatorRealization.algebras RS))
      (by
        change (OperatorOrdinal.realize Sh).app _ (nerve.edgeMk f).edge =
          (OperatorRealization.algebras RS).app _ (nerve.edgeMk (stageInclusion.app x)).edge
        rw [nerve.edgeMk_edge, nerve.edgeMk_edge]
        exact congrArg ((OperatorRealization.algebras RS).app (.op ⦋1⦌))
          (ComposableArrows.mk₁_hom (ComposableArrows.mk₁ f ⋙ rt)).symm)).mp i
  exact e.isIso_homotopyCategoryHomMk

theorem comparison_rows_quasi (D : Ind) :
    QuasiIso ((Ev).map ((Tuple.transform stageInclusion).app D)) :=
  transform_quasiIso _ comparison_quasi D

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
