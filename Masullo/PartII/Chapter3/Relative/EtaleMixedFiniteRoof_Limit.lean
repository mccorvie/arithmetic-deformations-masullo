module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Adjunction
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Transpose

/-!
# Scalar extension on derived limits of finite diagrams
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

open HomologicalComplex

local notation "emb" => ComplexShape.embeddingUpNat
local notation "cx(" F ")" => Functor.mapCochainComplexPlus F

open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open DiagramRoof (sections induced compare)

variable (σ : R →+* S)

local notation "extM" => ModuleCat.extendScalars σ
local notation "resM" => ModuleCat.restrictScalars σ
local notation "adj" => ModuleCat.extendRestrictScalarsAdj σ
local notation "extC" => Functor.mapHomologicalComplex (ModuleCat.extendScalars σ) (ComplexShape.up ℤ)
local notation "resC" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℤ)

attribute [local instance 2000] extend_additive

local notation "U" => restrictDiagram σ J
local notation "E" => extendDiagram J σ

open Masullo.PartII.Chapter2

local notation "limR" => (lim : (J ⥤ ModuleCat R) ⥤ ModuleCat R)
local notation "limS" => (lim : (J ⥤ ModuleCat S) ⥤ ModuleCat S)
local notation "rs" => Functor.mapDerivedCategoryPlus (ModuleCat.restrictScalars σ)

/-- The scalar transpose on ordinary limits is precisely the limit comparison. -/
theorem mate_limit (X : J ⥤ ModuleCat.{u} R) [PreservesLimit X (ModuleCat.extendScalars σ)] :
    mate σ (lim.map (eta σ X) ≫ (restrictLim σ J).inv.app ((E).obj X)) =
      (preservesLimitIso (extM) X).hom := by
  have hr := restrict_preservesLimits σ J
  let e := (restrictLim σ J).app ((E).obj X)
  let i := (preservesLimitIso (ModuleCat.extendScalars.{u,u,u} σ) X).hom
  let a := ModuleCat.extendRestrictScalarsAdj.{u,u,u} σ
  have h : lim.map (eta σ X) = (a.unit.app (limit X) ≫ (resM).map i) ≫ e.hom := by
    refine limit.hom_ext fun j ↦ ?_
    refine (limMap_π (eta σ X) j).trans ?_
    have he : e.hom ≫ limit.π _ j =
        (ModuleCat.restrictScalars.{u} σ).map (limit.π ((E).obj X) j) :=
      preservesLimitIso_hom_π (ModuleCat.restrictScalars.{u} σ) ((E).obj X) j
    have hi : i ≫ limit.π ((E).obj X) j = (extM).map (limit.π X j) :=
      preservesLimitIso_hom_π (extM) X j
    erw [Category.assoc, he, Category.assoc, ← Functor.map_comp, hi]
    exact a.unit.naturality (limit.π X j)
  refine (Equiv.symm_apply_eq (a.homEquiv (limit X) (limit ((E).obj X)))).mpr ?_
  exact (e.comp_inv_eq.mpr h).trans (a.homEquiv_unit _ _ i).symm

variable {K P : CochainComplex.Plus (J ⥤ ModuleCat R)}
  {L T : CochainComplex.Plus (J ⥤ ModuleCat S)}

/-- Derived sections of a semilinear arrow on a fixed index category. -/
@[expose] def linear (t : K ⟶ cx(U).obj L) : sections K ⟶ (rs).obj (sections L) :=
  induced t ≫ derivedRestrict σ L

theorem linear_square (t : K ⟶ cx(U).obj L) (p : P ⟶ cx(U).obj T)
    (i : K ⟶ P) (j : L ⟶ T) (h : i ≫ p = t ≫ cx(U).map j) :
    induced i ≫ linear σ p = linear σ t ≫ (rs).map (induced j) := by
  have e := congrArg (fun z ↦ induced z) h
  simp only [induced, Functor.map_comp] at e
  unfold linear induced
  erw [← Category.assoc, e, Category.assoc, derivedRestrict_naturality]
  exact (Category.assoc _ _ _).symm

/-- Ordinary limits of the same semilinear map. -/
@[expose] def onLimits (t : K ⟶ cx(U).obj L) :
    cx(limR).obj K ⟶ cx(resM).obj (cx(limS).obj L) :=
  cx(limR).map t ≫ (restrictLim σ J).inv.mapCochainComplexPlus.app L

theorem linear_unit (t : K ⟶ cx(U).obj L) :
    (limR).rightDerivedFunctorPlusUnit.app K ≫ linear σ t =
      Plus.Q.map (onLimits σ t) ≫ (plusFactors (resM)).inv.app (cx(limS).obj L) ≫
        (rs).map ((limS).rightDerivedFunctorPlusUnit.app L) := by
  have h : Plus.Q.map (cx(limR).map t) ≫ (limR).rightDerivedFunctorPlusUnit.app _ =
      (limR).rightDerivedFunctorPlusUnit.app K ≫ induced t :=
    (limR).rightDerivedFunctorPlusUnit.naturality t
  unfold linear onLimits
  erw [← Category.assoc, ← h, ← derivedRestrict_unit, Functor.map_comp, Category.assoc,
    Category.assoc, ← Category.assoc (Plus.Q.map ((restrictLim σ J).inv.mapCochainComplexPlus.app L)),
    ← Functor.map_comp]
  have e : (restrictLim σ J).inv.mapCochainComplexPlus.app L ≫
      (restrictLim σ J).hom.mapCochainComplexPlus.app L = 𝟙 _ := by
    exact ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n ↦
      (restrictLim σ J).inv_hom_id_app (L.obj.X n))
  erw [e, Plus.Q.map_id, Category.id_comp]
  rfl

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
