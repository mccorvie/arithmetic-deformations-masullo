module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Bounds
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Pull
public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Criterion

/-!
# Scalar transposition on bounded flat models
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

theorem extend_additive : (ModuleCat.extendScalars.{u,u,u} σ).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u,u,u} σ).left_adjoint_additive

attribute [local instance 2000] extend_additive

section

variable {M N : ModuleCat.{u} R} {T U : ModuleCat.{u} S}

/-- The ordinary scalar transpose of a semilinear module map. -/
@[expose] def mate (t : M ⟶ (resM).obj T) : (extM).obj M ⟶ T :=
  ((adj).homEquiv _ _).symm t

theorem unit_mate (t : M ⟶ (resM).obj T) :
    (adj).unit.app M ≫ (resM).map (mate σ t) = t :=
  ((adj).homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

theorem mate_natural (t : M ⟶ (resM).obj T) (s : N ⟶ (resM).obj U)
    (i : M ⟶ N) (j : T ⟶ U) (e : i ≫ s = t ≫ (resM).map j) :
    (extM).map i ≫ mate σ s = mate σ t ≫ j :=
  ((adj).homEquiv_naturality_left_symm i s).symm.trans
    ((congrArg ((adj).homEquiv _ _).symm e).trans ((adj).homEquiv_naturality_right_symm t j))

end

section

variable {K L : CochainComplex (ModuleCat.{u} R) ℤ}
  {Y : CochainComplex (ModuleCat.{u} S) ℤ}

/-- A quasi-isomorphism of K-flat complexes remains one after ordinary
extension of scalars, by naturality of the derived comparison. -/
theorem extend_quasi (i : K ⟶ L) (hi : QuasiIso i)
    (hK : CochainComplex.KFlat.{u,u} K) (hL : CochainComplex.KFlat.{u,u} L) :
    QuasiIso ((extC).map i) := by
  let D := totalDerivedExtensionScalars.{u,u,0} σ
  have h1 := D.comparison_isIso_of_kFlat K hK
  have h2 := D.comparison_isIso_of_kFlat L hL
  have h3 : IsIso (Q.map i) := (isIso_Q_map_iff_quasiIso _ _).mpr hi
  have h4 : IsIso (D.functor.map (Q.map i)) := Functor.map_isIso _ _
  have e : D.functor.map (Q.map i) ≫ D.comparison.app L =
      D.comparison.app K ≫ Q.map ((extC).map i) := D.comparison.naturality i
  have : IsIso (D.comparison.app K ≫ Q.map ((extC).map i)) := by
    rw [← e]
    exact (isIso_comp_left_iff _ _).mpr h2
  exact (isIso_Q_map_iff_quasiIso _ _).mp (IsIso.of_isIso_comp_left (D.comparison.app K) _)

/-- On a K-flat source, if each ordinary component transpose is invertible,
then the specified derived scalar transpose is invertible. -/
theorem scalarQ_isIso (i : K ⟶ (resC).obj Y) (hK : CochainComplex.KFlat.{u,u} K)
    (h : ∀ n, IsIso (mate σ (i.f n))) :
    IsIso (scalarTranspose σ (scalarQ σ i)) := by
  let D := totalDerivedExtensionScalars.{u,u,0} σ
  let e := (ModuleCat.extendRestrictScalarsAdj.{u,u,u} σ).mapHomologicalComplex (.up ℤ)
  let t := (e.homEquiv K Y).symm i
  have ht : ∀ n, IsIso (t.f n) := h
  have h2 : IsIso t := HomologicalComplex.Hom.isIso_of_components _
  have h1 := D.comparison_isIso_of_kFlat K hK
  have eq : scalarTranspose σ (scalarQ σ i) = D.comparison.app K ≫ Q.map t := by
    refine (Equiv.symm_apply_eq _).mpr ?_
    refine Eq.trans ?_
      (@CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_homEquiv_Q_map.{u,
        u,u} R S _ _ σ _ _ D.functor D.comparison D.isLeftDerived K Y t).symm
    have he : e.homEquiv K Y t = i := Equiv.apply_symm_apply _ _
    rw [he]
    rfl
  rw [eq]
  exact (isIso_comp_left_iff _ _).mpr (Functor.map_isIso _ _)

end

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
