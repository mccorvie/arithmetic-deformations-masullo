module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Gluing
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# Small derived sections computed over a finite affine cover

If the terms are acyclic over the opens, the diagram of ordinary
sections computes the global sections of an injective resolution.
All coefficient modules stay in the original universe.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmallSections

open CategoryTheory Limits Opposite TopologicalSpace ChartCech
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {X : Type u} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {D : Type u} [CommRing D] (ρ : D →+* R.obj.obj (op ⊤))
  {J : Type u} [PartialOrder J] (U : J ⥤ (Opens X)ᵒᵖ)


open DerivedCategory Masullo.PartII.Chapter2

local notation "cx(" F ")" => Functor.mapCochainComplexPlus F
local notation "ev(" W ")" => SheafOfModules.evaluation R (op W)

local instance (priority := 2000) abelianSheaf : Abelian (SheafOfModules.{u} R) :=
  SheafOfModules.instAbelian R

local instance (priority := 2000) enoughSheaf : EnoughInjectives (SheafOfModules.{u} R) := by
  have : IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) := SheafOfModules.instIsGrothendieckAbelian R
  infer_instance

section

private theorem restrict_quasi {A B : Type u} [Ring A] [Ring B] (r : A →+* B) (t : D →+* A)
    {K L : CochainComplex (ModuleCat.{u} B) ℤ} (i : K ⟶ L) [QuasiIso i] :
    QuasiIso (((ModuleCat.restrictScalars.{u} r ⋙ ModuleCat.restrictScalars t).mapHomologicalComplex
      (.up ℤ)).map i) := by infer_instance

variable {K I : CochainComplex.Plus (SheafOfModules.{u} R)}

/-- Evaluation on an acyclic open preserves the resolution. -/
theorem onOpen_quasiIso (W : Opens X) (i : K ⟶ I) (hi : QuasiIso i.hom)
    (hI : ∀ n, Injective (I.obj.X n)) (h : ∀ n, (ev(W)).rightAcyclic (K.obj.X n)) :
    QuasiIso (cx(onOpen ρ W).map i).hom := by
  let T := SheafOfModules.evaluation.{u} R (op W)
  let r := (R.obj.map (isTerminalTop.op.to (op W))).hom
  have hq := T.quasiIso_mapHomologicalComplex_of_rightAcyclic i.hom K.property I.property h
    (fun n ↦ haveI := hI n; T.rightAcyclic_of_injective _)
  exact restrict_quasi r ρ ((T.mapHomologicalComplex (.up ℤ)).map i.hom)

/-- Evaluation on the finite diagram preserves the resolution. -/
theorem diagram_quasiIso (i : K ⟶ I) (hi : QuasiIso i.hom)
    (hI : ∀ n, Injective (I.obj.X n))
    (h : ∀ j n, (SheafOfModules.evaluation R (U.obj j)).rightAcyclic (K.obj.X n)) :
    QuasiIso (cx(diagram ρ U).map i).hom :=
  (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    fun j ↦ onOpen_quasiIso ρ (U.obj j).unop i hi hI (h j)

end

variable [Finite J]

/-- The ordinary comparison on global sections is invertible degree by degree. -/
theorem augmentation_plus (h : Intersections U) (hc : (⨆ i, (U.obj i).unop) = ⊤)
    (L : CochainComplex.Plus (SheafOfModules.{u} R)) :
    IsIso ((augmentation ρ U).mapCochainComplexPlus.app L) := by
  let f := (augmentation ρ U).mapCochainComplexPlus.app L
  have : ∀ n, IsIso (f.hom.f n) := fun n ↦ augmentation_isIso ρ U (L.obj.X n) h hc
  exact (ObjectProperty.isIso_hom_iff _).mp (HomologicalComplex.Hom.isIso_of_components f.hom)

/-- The limit unit is invertible on a complex of sections of injective sheaves. -/
theorem limit_unit (h : Intersections U) (I : CochainComplex.Plus (SheafOfModules.{u} R))
    (hI : ∀ n, Injective (I.obj.X n)) :
    IsIso ((lim : (J ⥤ ModuleCat.{u} D) ⥤ ModuleCat.{u} D).rightDerivedFunctorPlusUnit.app
      (cx(diagram ρ U).obj I)) :=
  acyclicUnit _ _ (fun n ↦ haveI := hI n; diagram_acyclic ρ U (I.obj.X n) h)

/-- The comparison, evaluated at the chosen injective resolution. -/
@[expose] def resolutionIso (h : Intersections U) (hc : (⨆ i, (U.obj i).unop) = ⊤)
    (K : CochainComplex.Plus (SheafOfModules.{u} R))
    (ha : ∀ j n, (SheafOfModules.evaluation R (U.obj j)).rightAcyclic (K.obj.X n)) :
    DiagramRoof.sections (cx(diagram ρ U).obj K) ≅
      Plus.Q.obj (cx(onOpen ρ ⊤).obj (injectiveModel K)) :=
  DiagramRoof.compare (cx(diagram ρ U).map (toInjectiveModel K))
    (diagram_quasiIso ρ U _ (exists_injectiveModel K).choose_spec.choose_spec
      (injectiveModel_injective K) ha) ≪≫
  (@asIso _ _ _ _ _ (limit_unit ρ U h _ (injectiveModel_injective K))).symm ≪≫
  Plus.Q.mapIso (@asIso _ _ _ _ _ (augmentation_plus ρ U h hc (injectiveModel K))).symm

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
