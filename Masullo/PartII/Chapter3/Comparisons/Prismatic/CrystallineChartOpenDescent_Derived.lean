module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartOpenDescent_Site
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartDescent
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Products

/-!
# Derived descent on a diagram of opens of a small crystalline site

Complete, Theorem II.3.8.2.1, pp. 208–209.

We keep the diagram `r` of opens and the augmentation of `CrystallineChartOpenDescent_Site`, and
assume that `r` is filtered at every point. For an injective abelian sheaf the higher derived limits
of the sections on the diagram vanish (`opens_higherLimits_isZero`). On complexes of injective
sheaves the strict augmentation is an isomorphism (`opensComplexRestriction_isIso`). For all bounded
below complexes of abelian sheaves the derived global sections are the derived limit of the derived
sections on the diagram (`opensDerivedRestriction_isIso`), and the map is the one induced by the
augmentation (`opensDerivedRestriction_unit`).
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.OpenDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory
open Crystalline Crystalline.GlobalCrystallineSituation
open Crystalline.GlobalCrystallineSituation.SmallSite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

universe u

section Diagrams

variable (C : Type u) [SmallCategory C]

/-- Small diagrams of abelian groups in the next universe have enough injectives. -/
theorem abelianDiagrams_injectives : EnoughInjectives (C ⥤ AddCommGrpCat.{u+1}) :=
  CoefficientReduction.enoughDiagrams

/-- The limit of small diagrams of abelian groups is additive. -/
theorem abelianLimit_additive :
    (lim : (C ⥤ AddCommGrpCat.{u+1}) ⥤ AddCommGrpCat.{u+1}).Additive :=
  letI : (Functor.const C (C := AddCommGrpCat.{u+1})).Additive := ⟨by intros; rfl⟩
  constLimAdj.right_adjoint_additive

end Diagrams

attribute [local instance] HasDerivedCategory.standard abelianDiagrams_injectives
  abelianLimit_additive
attribute [local instance high] instHasSheafifyAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {S : GlobalCrystallineSituation.{u}} {C : Type u} [Preorder C]
  (r : C ⥤ (S.X.Opens)ᵒᵖ)

/-- If the diagram of opens is filtered at every point, then the higher derived limits of the
sections of an injective abelian sheaf on this diagram vanish. -/
theorem opens_higherLimits_isZero (hr : ∀ x : S.X, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (I : Sheaf (smallTopology S) AddCommGrpCat.{u+1}) [Injective I] (q : ℕ) (hq : 0 < q) :
    IsZero (((lim : (C ⥤ AddCommGrpCat.{u+1}) ⥤ _).rightDerived q).obj
      ((opensSections r).obj I)) := by
  have := opensSections_injective r I hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  exact Functor.isZero_rightDerived_obj_injective_succ _ m _

section Complexes

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable (S) in
/-- The strict complex of global sections of a complex of abelian sheaves. -/
@[expose] def globalComplex :
    CochainComplex (Sheaf (smallTopology S) AddCommGrpCat.{u+1}) ℤ ⥤
      CochainComplex AddCommGrpCat.{u+1} ℤ := mc (globalSections S)

/-- The strict complex of the limits over the diagram of the sections of a complex of abelian
sheaves. -/
@[expose] def opensLimitComplex :
    CochainComplex (Sheaf (smallTopology S) AddCommGrpCat.{u+1}) ℤ ⥤
      CochainComplex AddCommGrpCat.{u+1} ℤ := mc (opensSections r ⋙ lim)

/-- The augmentation on complexes of abelian sheaves. -/
@[expose] def opensComplexRestriction : globalComplex S ⟶ opensLimitComplex r :=
  NatTrans.mapHomologicalComplex (opensRestriction r) (ComplexShape.up ℤ)

/-- In each degree it is the augmentation. -/
theorem opensComplexRestriction_f
    (K : CochainComplex (Sheaf (smallTopology S) AddCommGrpCat.{u+1}) ℤ) (q : ℤ) :
    ((opensComplexRestriction r).app K).f q = (opensRestriction r).app (K.X q) := rfl

/-- On complexes of injective sheaves the strict augmentation is an isomorphism. -/
theorem opensComplexRestriction_isIso
    (hr : ∀ x : S.X, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (K : CochainComplex (Sheaf (smallTopology S) AddCommGrpCat.{u+1}) ℤ)
    (hK : ∀ q, Injective (K.X q)) : IsIso ((opensComplexRestriction r).app K) := by
  have (q : ℤ) : IsIso (((opensComplexRestriction r).app K).f q) := by
    have := hK q
    exact opensRestriction_isIso r hr (K.X q)
  exact HomologicalComplex.Hom.isIso_of_components _

end Complexes

section Derived

variable (S) in
/-- The derived global sections of bounded below complexes of abelian sheaves. -/
@[expose] def globalDerived :
    HomotopyCategory.Plus (Sheaf (smallTopology S) AddCommGrpCat.{u+1}) ⥤
      Plus AddCommGrpCat.{u+1} :=
  Plus.Qh ⋙ (globalSections S).rightDerivedFunctorPlus

/-- The derived limit over the diagram of the derived sections of bounded below complexes of
abelian sheaves. -/
@[expose] def opensDerived :
    HomotopyCategory.Plus (Sheaf (smallTopology S) AddCommGrpCat.{u+1}) ⥤
      Plus AddCommGrpCat.{u+1} :=
  Plus.Qh ⋙ (opensSections r).rightDerivedFunctorPlus ⋙
    (lim : (C ⥤ AddCommGrpCat.{u+1}) ⥤ _).rightDerivedFunctorPlus

variable (S) in
/-- The strict global sections map to the derived global sections. -/
@[expose] def globalUnit :
    (globalSections S).mapHomotopyCategoryPlus ⋙ Plus.Qh ⟶ globalDerived S :=
  (globalSections S).rightDerivedFunctorPlusUnith

/-- The map from the derived global sections to the derived limit of the derived sections on the
diagram. It is induced by the augmentation. -/
@[expose] def opensDerivedRestriction : globalDerived S ⟶ opensDerived r :=
  chartDerivedRestriction (globalSections S) (opensSections r) lim (opensRestriction r)

/-- The explicit form of the restriction of this map to strict global sections. -/
theorem opensDerivedRestriction_explicit
    (K : HomotopyCategory.Plus (Sheaf (smallTopology S) AddCommGrpCat.{u+1})) :
    (globalUnit S).app K ≫ (opensDerivedRestriction r).app K =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatTrans (opensRestriction r)).app K) ≫
        (lim : (C ⥤ AddCommGrpCat.{u+1}) ⥤ _).rightDerivedFunctorPlusUnith.app
          ((opensSections r).mapHomotopyCategoryPlus.obj K) ≫
        (lim : (C ⥤ AddCommGrpCat.{u+1}) ⥤ _).rightDerivedFunctorPlus.map
          ((opensSections r).rightDerivedFunctorPlusUnith.app K) :=
  chartDerivedRestriction_unit (globalSections S) (opensSections r) lim (opensRestriction r) K

/-- The strict global sections map to the derived limit of the derived sections on the diagram, by
the strict augmentation followed by the two derived units. -/
@[expose] def opensUnit :
    (globalSections S).mapHomotopyCategoryPlus ⋙ Plus.Qh ⟶ opensDerived r where
  app K := Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatTrans (opensRestriction r)).app K) ≫
    (lim : (C ⥤ AddCommGrpCat.{u+1}) ⥤ _).rightDerivedFunctorPlusUnith.app
      ((opensSections r).mapHomotopyCategoryPlus.obj K) ≫
    (lim : (C ⥤ AddCommGrpCat.{u+1}) ⥤ _).rightDerivedFunctorPlus.map
      ((opensSections r).rightDerivedFunctorPlusUnith.app K)
  naturality K L k :=
    (congrArg (_ ≫ ·) (opensDerivedRestriction_explicit r L).symm).trans
      (((globalUnit S ≫ opensDerivedRestriction r).naturality k).trans
        (congrArg (· ≫ _) (opensDerivedRestriction_explicit r K)))

/-- On strict global sections it is the strict augmentation followed by the two derived units. -/
theorem opensDerivedRestriction_unit :
    globalUnit S ≫ opensDerivedRestriction r = opensUnit r :=
  NatTrans.ext (funext fun K => opensDerivedRestriction_explicit r K)

/-- If the diagram of opens is filtered at every point, then the derived global sections of every
bounded below complex are the derived limit of its derived sections on the diagram. -/
theorem opensDerivedRestriction_isIso
    (hr : ∀ x : S.X, IsFiltered {c : C // x ∈ (r.obj c).unop}) :
    IsIso (opensDerivedRestriction r) :=
  have : ∀ K, IsIso ((opensDerivedRestriction r).app K) := fun K =>
    chartDerivedRestriction_isIso (globalSections S) (opensSections r) lim
      (opensRestriction r) (fun I _ => opensRestriction_isIso r hr I)
      (fun I _ => opensSections_injective r I hr) K
  NatIso.isIso_of_isIso_app _

end Derived

end Masullo.ADIV.PrimeComparison.CrystallineTower.OpenDescent
