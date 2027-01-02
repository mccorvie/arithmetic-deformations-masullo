module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedVerticalTotal_Edge
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! # Precision limits and the Čech–Alexander edge -/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.VerticalTotal

open CategoryTheory CategoryTheory.Limits AlgebraicTopology AffineCris HomologicalComplex₂
open scoped Simplicial

universe u

local notation "upN" => ComplexShape.up ℕ
local notation "Idx" => SimplexCategory × ℕᵒᵖ
attribute [local instance] cochainSigns ModuleCat.hasLimitsOfShape

section

variable {V : Type*} [Category* V] [Abelian V] [HasLimitsOfShape ℕᵒᵖ V]

/-- Compute the precision limit degree by degree. -/
@[expose] def termLimit :
    (ℕᵒᵖ ⥤ CochainComplex V ℕ) ⥤ CochainComplex V ℕ :=
  degreewise ⋙ lim.mapHomologicalComplex upN

/-- The termwise limit is a limit in complexes. -/
def termIso (T : ℕᵒᵖ ⥤ CochainComplex V ℕ) : termLimit.obj T ≅ limit T :=
  (limit.isoLimitCone ⟨_, HomologicalComplex.isLimitConeOfHasLimitEval T⟩).symm

/-- The comparison reads a family at the indicated precision. -/
theorem termIso_apply (T : ℕᵒᵖ ⥤ CochainComplex V ℕ) (k : ℕᵒᵖ) :
    (termIso T).hom ≫ limit.π T k = (HomologicalComplex.coneOfHasLimitEval T).π.app k :=
  limit.isoLimitCone_inv_π ⟨_, HomologicalComplex.isLimitConeOfHasLimitEval T⟩ k

/-- Functoriality of the termwise limit comparison. -/
theorem termIso_naturality {T U : ℕᵒᵖ ⥤ CochainComplex V ℕ} (f : T ⟶ U) :
    termLimit.map f ≫ (termIso U).hom = (termIso T).hom ≫ lim.map f := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, termIso_apply, Category.assoc, limit.map_π, ← Category.assoc, termIso_apply]
  apply HomologicalComplex.hom_ext
  intro p
  exact limit.map_π (Functor.whiskerRight f (HomologicalComplex.eval _ _ p)) k

/-- The cosimplicial diagram of degreewise limits over precision. -/
@[expose] def simplices (E : Idx ⥤ CochainComplex V ℕ) :
    SimplexCategory ⥤ CochainComplex V ℕ :=
  Functor.curry.obj E ⋙ termLimit

variable [HasCountableCoproducts V] (E : Idx ⥤ CochainComplex V ℕ)

/-- Paper: GB §6.3, pp. 39–41. The edge map from the total of the
Čech–Alexander complexes to the complex limit at the zeroth simplex. -/
@[expose] def edge :
    (totalAlexander V).obj (degreewise.obj E) ⟶ limit (Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ E) :=
  project (simplices E) ≫ (termIso (Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ E)).hom

/-- Projection to precision k of the edge map in degree p. -/
theorem edge_π_f (k : ℕᵒᵖ) (p : ℕ) :
    (edge E ≫ limit.π (Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ E) k).f p =
      (project (simplices E)).f p ≫
        limit.π ((Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ E) ⋙ HomologicalComplex.eval _ _ p) k := by
  unfold edge
  erw [Category.assoc, termIso_apply]
  rfl

/-- Naturality for an arbitrary morphism of diagrams of complexes. -/
theorem edge_naturality {E D : Idx ⥤ CochainComplex V ℕ} (f : E ⟶ D) :
    (totalAlexander V).map (degreewise.map f) ≫ edge D =
      edge E ≫ lim.map (Functor.whiskerLeft (Prod.sectR ⦋0⦌ ℕᵒᵖ) f) := by
  let g : simplices E ⟶ simplices D := Functor.whiskerRight (Functor.curry.map f) termLimit
  change total.map (double.map g) upN ≫ project (simplices D) ≫ _ =
    (project (simplices E) ≫ _) ≫ _
  erw [← Category.assoc, project_naturality, Category.assoc, Category.assoc,
    ← termIso_naturality]
  rfl

end

/-- The actual Čech–Alexander edge is a quasi-isomorphism if the maps on
limits of complexes induced by simplex collapse are quasi-isomorphisms. -/
theorem edge_quasiIso {R : Type*} [CommRing R]
    (E : Idx ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (h : ∀ q, QuasiIso (lim.map ((Functor.curry.obj E).map (SimplexCategory.const q ⦋0⦌ 0)))) :
    QuasiIso (edge E) := by
  have hp : QuasiIso (project (simplices E)) := by
    apply project_quasiIso
    intro q
    let f := (Functor.curry.obj E).map (SimplexCategory.const q ⦋0⦌ 0)
    have hf : QuasiIso (lim.map f) := h q
    change QuasiIso (termLimit.map f)
    apply (quasiIso_iff_comp_right _ (termIso _).hom).mp
    rw [termIso_naturality]
    exact quasiIso_comp _ _
  let T := Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ E
  have hi : QuasiIso (termIso T).hom := inferInstance
  exact quasiIso_comp (project (simplices E)) (termIso T).hom (hφ' := hi)

end Masullo.PartII.Chapter3.EtaleMixed.VerticalTotal
