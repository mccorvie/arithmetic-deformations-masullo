module

public import TauCeti.AlgebraicTopology.DGNerve.Equivalence
public import TauCeti.AlgebraicTopology.DGNerve.Nerve
public import TauCeti.CategoryTheory.DG.CochainComplex.HomotopyCategory
public import TauCeti.CategoryTheory.DG.QuasiEquivalence
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# The differential graded category of K-injective complexes of modules

The K-injective complexes of modules, the closed morphism of a cochain map, the K-injective
replacement as a functor to closed morphisms, and the edges of the differential graded nerve given
by quasi-isomorphisms. The general file on K-injective complexes in TauCeti also treats mapping
spaces; its imports cannot be combined with the flat resolutions used for derived algebras.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory TauCeti TauCeti.DGNerve Finset Opposite Simplicial SSet
open CochainComplex CochainComplex.HomComplex

namespace Masullo.Complete.EInfinity.Holim

variable (R : Type) [CommRing R]

/-- The differential graded category of K-injective complexes of modules. -/
abbrev KInj : Type 1 :=
  DGFullSubcategory (fun K : CochainComplex (ModuleCat.{0} R) ℤ ↦ K.IsKInjective)

variable {R}

/-- A chain map between K-injective complexes as a closed morphism of degree zero. -/
def closedOf (X Y : KInj R) (f : X.obj ⟶ Y.obj) :
    ForgetEnrichment.of (CochainComplex (ModuleCat.{0} R) ℤ) X ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{0} R) ℤ) Y :=
  dgClosedHomOf R (X := X) (Y := Y) (cochainHomLinearEquivDGCycles R _ _ f).val
    (DGFullSubcategory.mem_dgCycles_iff.2 (cochainHomLinearEquivDGCycles R _ _ f).property)

theorem dgClosedHom_closedOf (X Y : KInj R) (f : X.obj ⟶ Y.obj) :
    dgClosedHom R (closedOf X Y f) = (Cochain.ofHom f : DGHom R 0 X Y) :=
  (dgClosedHom_dgClosedHomOf R _ _).trans (cochainHomLinearEquivDGCycles_apply_coe R _)

theorem closedOf_id (X : KInj R) : closedOf X X (𝟙 X.obj) = 𝟙 _ :=
  dgClosedHom_injective R <| (dgClosedHom_closedOf X X _).trans <| by
    rw [dgClosedHom_id]
    exact ((DGFullSubcategory.dgId_eq R X).trans (dgId_linearHomComplex (R := R) X.obj)).symm

theorem closedOf_comp (X Y Z : KInj R) (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    closedOf X Z (f ≫ g) = closedOf X Y f ≫ closedOf Y Z g :=
  dgClosedHom_injective R <| (dgClosedHom_closedOf X Z _).trans <| by
    rw [← dgCompZero_ofHom, dgClosedHom_comp, dgClosedHom_closedOf, dgClosedHom_closedOf,
      dgCompZero_def, dgCompZero_def, DGFullSubcategory.dgComp_eq]

/-- The K-injective replacement of a complex. -/
abbrev replacement (K : CochainComplex (ModuleCat.{0} R) ℤ) : KInj R :=
  ⟨(injectiveReplacement (ModuleCat.{0} R)).obj K, inferInstance⟩

variable (R) in
/-- The K-injective replacement as a functor to closed morphisms. -/
@[expose] def replacementFunctor : CochainComplex (ModuleCat.{0} R) ℤ ⥤
    ForgetEnrichment (CochainComplex (ModuleCat.{0} R) ℤ) (KInj R) where
  obj K := ForgetEnrichment.of _ (replacement K)
  map {K L} f := closedOf (replacement K) (replacement L)
    ((injectiveReplacement (ModuleCat.{0} R)).map f)
  map_id K := by
    rw [CategoryTheory.Functor.map_id]
    exact closedOf_id (replacement K)
  map_comp {K L M} f g := by
    rw [CategoryTheory.Functor.map_comp]
    exact closedOf_comp (replacement K) (replacement L) (replacement M) _ _

theorem dgClosedHom_replacementFunctor_map {K L : CochainComplex (ModuleCat.{0} R) ℤ}
    (f : K ⟶ L) : dgClosedHom R ((replacementFunctor R).map f) =
      (Cochain.ofHom ((injectiveReplacement (ModuleCat.{0} R)).map f) :
        DGHom R 0 (replacement K) (replacement L)) :=
  dgClosedHom_closedOf (replacement K) (replacement L) _

theorem ofHom_mem (X Y : KInj R) (f : X.obj ⟶ Y.obj) :
    (Cochain.ofHom f : DGHom R 0 X Y) ∈ dgCycles R X Y := by
  apply (mem_dgCycles R).2
  rw [DGFullSubcategory.dgDifferential_eq, dgDifferential_linearHomComplex]
  exact δ_ofHom f

theorem homOf_ofHom_id (X : KInj R) :
    DGHomotopyCategory.homOf R _ (ofHom_mem X X (𝟙 X.obj)) = 𝟙 (DGHomotopyCategory.of R X) := by
  refine (DGHomotopyCategory.homOf_congr R _ _ ?_).trans (DGHomotopyCategory.homOf_dgId R _)
  rw [DGFullSubcategory.dgId_eq, dgId_linearHomComplex]

theorem homOf_ofHom_comp (X Y Z : KInj R) (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    DGHomotopyCategory.homOf R _ (ofHom_mem X Z (f ≫ g)) =
      DGHomotopyCategory.homOf R _ (ofHom_mem X Y f) ≫
        DGHomotopyCategory.homOf R _ (ofHom_mem Y Z g) := by
  rw [DGHomotopyCategory.homOf_comp]
  refine DGHomotopyCategory.homOf_congr R _ _ ?_
  rw [dgCompZero_def, DGFullSubcategory.dgComp_eq, ← dgCompZero_def, dgCompZero_ofHom]

/-- Homotopic chain maps have the same class. -/
theorem homOf_ofHom_eq (X Y : KInj R) {f g : X.obj ⟶ Y.obj} (h : Homotopy f g) :
    DGHomotopyCategory.homOf R _ (ofHom_mem X Y f) =
      DGHomotopyCategory.homOf R _ (ofHom_mem X Y g) := by
  rw [DGHomotopyCategory.homOf_eq_iff]
  obtain ⟨z, hz⟩ := Cochain.equivHomotopy f g h
  refine (mem_dgBoundaries R).2 ⟨z, ?_⟩
  rw [DGFullSubcategory.dgDifferential_eq, dgDifferential_linearHomComplex]
  exact (eq_sub_of_add_eq hz.symm)

/-- A quasi-isomorphism between K-injective complexes is invertible up to homotopy. -/
theorem isIso_homOf (X Y : KInj R) (f : X.obj ⟶ Y.obj) (hf : QuasiIso f) :
    IsIso (DGHomotopyCategory.homOf R _ (ofHom_mem X Y f)) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} R)
  have := X.property
  have := Y.property
  let Q := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)
  have h₁ : IsIso (DerivedCategory.Qh.map (Q.map f)) :=
    (DerivedCategory.isIso_Qh_map_iff _).2 ((HomotopyCategory.quotient_map_mem_quasiIso_iff f).2
      ((HomologicalComplex.mem_quasiIso_iff f).2 hf))
  obtain ⟨u, hu⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj Y.obj) X.obj).surjective
    (inv (DerivedCategory.Qh.map (Q.map f)))
  obtain ⟨g, rfl⟩ := Q.map_surjective u
  have e₁ : Q.map (f ≫ g) = Q.map (𝟙 X.obj) :=
    (CochainComplex.IsKInjective.Qh_map_bijective _ X.obj).injective (by
      rw [Q.map_comp, DerivedCategory.Qh.map_comp, hu, IsIso.hom_inv_id, Q.map_id,
        DerivedCategory.Qh.map_id])
  have e₂ : Q.map (g ≫ f) = Q.map (𝟙 Y.obj) :=
    (CochainComplex.IsKInjective.Qh_map_bijective _ Y.obj).injective (by
      rw [Q.map_comp, DerivedCategory.Qh.map_comp, hu, IsIso.inv_hom_id, Q.map_id,
        DerivedCategory.Qh.map_id])
  refine ⟨DGHomotopyCategory.homOf R _ (ofHom_mem Y X g), ?_, ?_⟩
  · rw [← homOf_ofHom_comp, ← homOf_ofHom_id]
    exact homOf_ofHom_eq X X (HomotopyCategory.homotopyOfEq _ _ e₁)
  · rw [← homOf_ofHom_comp, ← homOf_ofHom_id]
    exact homOf_ofHom_eq Y Y (HomotopyCategory.homotopyOfEq _ _ e₂)

/-- An edge given by a quasi-isomorphism is an equivalence. -/
theorem isEquivalence_of_quasiIso (x : (dgNerve R (KInj R)) _⦋1⦌) {X Y : KInj R}
    (hX : Simplex.obj x 0 = X) (hY : Simplex.obj x 1 = Y) (f : X.obj ⟶ Y.obj) (hf : QuasiIso f)
    (h : Simplex.coh x 0 1 ∅ 0 (by decide) (empty_subset _) (by simp) ≍
      (Cochain.ofHom f : DGHom R 0 X Y)) : (Edge.mk' x).IsEquivalence := by
  subst hX hY
  have e : (Edge.mk' x).edge = (dgNerve.edgeMk R (KInj R) ⟨_, ofHom_mem _ _ f⟩).edge :=
    (Simplex.eq_edge x).trans ((congrArg Simplex.edge (Subtype.ext (eq_of_heq h))).trans
      (dgNerve.edgeMk_edge R _ _).symm)
  rw [Edge.isEquivalence_iff_of_edge_eq e, dgNerve.isEquivalence_edgeMk_iff]
  exact isIso_homOf _ _ f hf

end Masullo.Complete.EInfinity.Holim
