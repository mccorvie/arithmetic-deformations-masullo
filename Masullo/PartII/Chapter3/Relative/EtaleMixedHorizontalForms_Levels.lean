module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedHorizontalForms_Acyclic
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! # The horizontal calculation on actual factorial levels

Transport the Čech–Alexander calculation to the finite PD envelopes themselves.
Taking limits in the precision variable and forming the alternating complex
both commute with the module universe lift.
-/

public section
noncomputable section

namespace Masullo.AffineCris.HorizontalForms

open CategoryTheory CategoryTheory.Limits Crystalline Opposite AlgebraicTopology

universe u v

local notation "Idx" => SimplexCategory × ℕᵒᵖ

attribute [local instance] ModuleCat.hasLimitsOfShape

section

private def cechComparison {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape ℕᵒᵖ D]
    (F : C ⥤ D) [F.Additive] [PreservesLimitsOfShape ℕᵒᵖ F] (T : Idx ⥤ C) :
    (F.mapHomologicalComplex (.up ℕ)).obj ((cechAlexander C).obj T) ≅
      (cechAlexander D).obj (T ⋙ F) :=
  (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso F).app
    (Functor.curry.obj T ⋙ lim) ≪≫
  (alternatingCofaceMapComplex D).mapIso
    (Functor.isoWhiskerLeft (Functor.curry.obj T) (preservesLimitNatIso F))

end

/-- A universe lift of a finite-level module diagram preserves and reflects
acyclicity of the Čech–Alexander complex formed after the precision limit. -/
theorem ulift_acyclic_iff {R : Type*} [CommRing R] (T : Idx ⥤ ModuleCat.{u} R) :
    ((cechAlexander _).obj (T ⋙ ModuleCat.uliftFunctor.{v} R)).Acyclic ↔
      ((cechAlexander _).obj T).Acyclic := by
  let F := ModuleCat.uliftFunctor.{v,u} R
  have : PreservesLimitsOfSize.{0,0} F := preservesSmallestLimits_of_preservesLimits F
  let e := cechComparison F T
  let K := (cechAlexander _).obj T
  constructor
  · intro h i
    exact ((K.sc i).exact_map_iff_of_faithful F).mp ((h i).of_iso e.symm)
  · intro h i
    have hF : ((F.mapHomologicalComplex (.up ℕ)).obj K).ExactAt i :=
      ((K.sc i).exact_map_iff_of_faithful F).mpr (h i)
    exact hF.of_iso e

variable {A : DividedPowerRing.{u}} {S : CrisBase A}

/-- Paper: GB Corollary 5.2.2, p. 30. The exterior powers of PD differentials
on thickenings, with their functorial PD pullbacks as A-linear maps. -/
@[expose] def formsFunctor (S : CrisBase A) (μ : ℕ) : Cris S ⥤ ModuleCat.{u} A where
  obj X := ModuleCat.of A (dividedPowerDifferentialForms (A := A) X.B.dividedPowers μ)
  map {X Y} f := ModuleCat.ofHom {
    toFun := mapDifferentialFormsOfDPMorphism X.B.ideal X.B.dividedPowers Y.B.dividedPowers
      f.hom f.pd μ
    map_add' := map_add _
    map_smul' := by
      intro a x
      let g := mapDifferentialFormsOfDPMorphism X.B.ideal X.B.dividedPowers Y.B.dividedPowers
        f.hom f.pd μ
      change g (a • x) = a • g x
      rw [← IsScalarTower.algebraMap_smul X.B a x, g.map_smulₛₗ]
      exact (congrArg (· • g x) (f.hom.commutes a)).trans
        (IsScalarTower.algebraMap_smul Y.B a (g x)) }
  map_id X := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (mapDifferentialFormsOfDPMorphism_id (A := A) X.B.ideal
      X.B.dividedPowers μ (𝟙 X : X ⟶ X).pd)
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (mapDifferentialFormsOfDPMorphism_comp X.B.ideal X.B.dividedPowers
      Y.B.dividedPowers Z.B.dividedPowers f.hom g.hom f.pd g.pd (f ≫ g).pd μ)

variable [Algebra.FiniteType A S.R] {P : Type u} [CommRing P] [Algebra A P] [Algebra.Smooth A P]
    (π : P →ₐ[A] S.R)

/-- Paper: GB Proposition 5.2.1, p. 28. The presentation diagram with objects
definitionally the compatible envelopes at precision n + 1. -/
@[expose] def levels (hπ : Function.Surjective π) : Idx ⥤ Cris S :=
  (exists_nerve S π hπ).choose.copyObj
    (fun i ↦ level S π hπ i.1.len i.2.unop) (nerveIsoLevel S π hπ)

/-- The maps of the level diagram take each factor to the indicated factor,
also when precision decreases in the same arrow. -/
theorem levels_map_factor (hπ : Function.Surjective π) {i j : Idx} (f : i ⟶ j)
    (a : Fin (i.1.len+1)) :
    ((levels π hπ).map f).hom.toRingHom.comp (factor S π hπ _ _ a) =
      factor S π hπ _ _ (f.1.toOrderHom a) :=
  (exists_nerve S π hπ).choose_spec.choose_spec f a

section

private def sectionsIso (S : CrisBase A) [Algebra.FiniteType A S.R] (μ : ℕ) (X : Cris S) :
    (ModuleCat.uliftFunctor.{u+1} A).obj ((formsFunctor S μ).obj X) ≅
      (tensorForms (structureModule S) (structureQcoh S) μ).sheaf.obj.obj (whole.obj X) := by
  let G := tensorForms (structureModule S) (structureQcoh S) μ
  let T := (whole.obj X).unop
  let e := (sectionsEquiv S μ).choose T
  let M := dividedPowerDifferentialForms (A := A) X.B.dividedPowers μ
  let a : M ≃ₗ[A] G.sheaf.obj.obj (whole.obj X) :=
    { e.toAddEquiv with
      map_smul' := fun r x ↦ by
        change e (r • x) = r • e x
        rw [← IsScalarTower.algebraMap_smul X.B r x]
        exact (e.map_smul (algebraMap A X.B r) x).trans (G.scalar T r (e x)) }
  exact ((ULift.moduleEquiv : ULift.{u+1} M ≃ₗ[A] M) ≪≫ₗ a).toModuleIso

private def liftedIso (hπ : Function.Surjective π) (μ : ℕ) :
    (exists_nerve S π hπ).choose ⋙ formsFunctor S μ ⋙ ModuleCat.uliftFunctor.{u+1} A ≅
      (evaluate (nerve S π hπ)).obj
        (tensorForms (structureModule S) (structureQcoh S) μ).sheaf :=
  NatIso.ofComponents (fun i ↦ sectionsIso S μ ((exists_nerve S π hπ).choose.obj i))
    (fun {i j} f ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact ((sectionsEquiv S μ).choose_spec ((nerve S π hπ).map f).unop x.down).symm)

end

/-- Paper: GB Corollary 5.2.2, p. 30. The lifted exterior-power diagram on
the actual levels agrees with the evaluated sheaf, naturally in both indices. -/
theorem levelDiagram_iso (hπ : Function.Surjective π) (μ : ℕ) :
    Nonempty (((levels π hπ ⋙ formsFunctor S μ) ⋙ ModuleCat.uliftFunctor.{u+1} A) ≅
      (evaluate (nerve S π hπ)).obj
        (tensorForms (structureModule S) (structureQcoh S) μ).sheaf) := by
  let e := (exists_nerve S π hπ).choose.isoCopyObj
    (fun i ↦ level S π hπ i.1.len i.2.unop) (nerveIsoLevel S π hπ)
  exact ⟨Functor.isoWhiskerRight e.symm (formsFunctor S μ ⋙ ModuleCat.uliftFunctor.{u+1} A)
    ≪≫ liftedIso π hπ μ⟩

/-- Paper: Complete II.3.5.2.2, p. 189 and GB Corollary 5.2.2, p. 30.
The horizontal complex of actual PD exterior powers is acyclic in the
universe of the level rings. -/
theorem levels_acyclic (hπ : Function.Surjective π) (μ : ℕ) (hμ : 0 < μ) :
    ((cechAlexander _).obj (levels π hπ ⋙ formsFunctor S μ)).Acyclic := by
  apply (ulift_acyclic_iff.{u,u+1} _).mp
  intro i
  exact (tensorForms_acyclic π hπ (structureQcoh S) μ hμ i).of_iso
    ((cechAlexander _).mapIso (levelDiagram_iso π hπ μ).some.symm)

/-- The same identification with termwise universe lifts of any height. -/
theorem liftedLevels_acyclic (hπ : Function.Surjective π) (μ : ℕ) (hμ : 0 < μ) :
    ((cechAlexander _).obj ((levels π hπ ⋙ formsFunctor S μ) ⋙
      ModuleCat.uliftFunctor.{v} A)).Acyclic :=
  (ulift_acyclic_iff _).mpr (levels_acyclic π hπ μ hμ)

end Masullo.AffineCris.HorizontalForms
