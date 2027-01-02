module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Transpose
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Faces

/-!
# Testing derived base change on two compatible finite families
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v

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

open DiagramRoof VerticalTotal

variable {K L : Type v} [Category.{u} K] [Category.{u} L]
  {X : K ⥤ CochainComplex (ModuleCat.{u} R) ℕ} {Y : L ⥤ CochainComplex (ModuleCat.{u} S) ℕ}
  {Z : J ⥤ K} {V : J ⥤ L} {w : L ⥤ K}

local notation "rN" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℕ)

/-- Precomposition commutes with extension from nonnegative degrees. -/
@[expose] def preIso (Z : J ⥤ K) (X : K ⥤ CochainComplex (ModuleCat.{u} R) ℕ) :
    positive (degreewise.obj (Z ⋙ X)) ≅ cx(pre Z R).obj (plus X) :=
  ObjectProperty.isoMk _ (mapHomologicalComplexExtendIso (pre Z R) (degreewise.obj X) emb)

section

variable {M N : ModuleCat.{u} R} {P Q : ModuleCat.{u} S}

/-- Isomorphic changes of source and target preserve the scalar test. -/
theorem mate_iso (t : M ⟶ (resM).obj P) (s : N ⟶ (resM).obj Q) (i : M ≅ N) (j : P ≅ Q)
    (e : i.hom ≫ s = t ≫ (resM).map j.hom) (h : IsIso (mate σ s)) :
    IsIso (mate σ t) := by
  refine (isIso_comp_right_iff _ j.hom).mp ?_
  rw [← mate_natural σ t s i.hom j.hom e]
  infer_instance

end

theorem atFaces_mate (α : Z ⟶ V ⋙ w) (t : w ⋙ X ⟶ Y ⋙ (rN))
    (h : ∀ n j, IsIso (mate σ ((X.map (α.app j)).f n ≫ (t.app (V.obj j)).f n))) (m : ℤ) (j : J) :
    IsIso (mate σ (((atFaces w σ α t).hom.f m).app j)) := by
  by_cases e : ∃ n, (emb).f n = m
  · obtain ⟨n, en⟩ := e
    exact mate_iso σ _ _ (((degreewise.obj X).extendXIso emb en).app (Z.obj j))
      (((degreewise.obj Y).extendXIso emb en).app (V.obj j))
      (atFaces_degree w σ α t en j) (h n j)
  · have hx := (CategoryTheory.Functor.isZero_iff _).mp
      ((degreewise.obj X).isZero_extend_X emb m (fun n h ↦ e ⟨n, h⟩)) (Z.obj j)
    have hy := (CategoryTheory.Functor.isZero_iff _).mp
      ((degreewise.obj Y).isZero_extend_X emb m (fun n h ↦ e ⟨n, h⟩)) (V.obj j)
    exact ((extM).map_isZero hx).isIso hy _

variable [Finite J]

/-- A pointwise base-change test on a finite cover computes the scalar
transpose of the original map of derived limits. -/
theorem arrow_transpose [EssentiallySmall.{u} K] [EssentiallySmall.{u} L]
    (α : Z ⟶ V ⋙ w) (t : w ⋙ X ⟶ Y ⋙ (rN))
    (hZ : IsIso (pull Z (plus X))) (hV : IsIso (pull V (plus Y)))
    (hf : BoundedFlat (degreewise.obj (Z ⋙ X)))
    (ht : ∀ n j, IsIso (mate σ ((X.map (α.app j)).f n ≫ (t.app (V.obj j)).f n))) :
    IsIso (scalarTranspose σ (arrow w σ t).hom) := by
  let A := atFaces w σ α t
  let i := preIso Z X
  have ha : IsIso (scalarTranspose σ (linear σ (i.hom ≫ A)).hom) := by
    refine linear_transpose σ _ hf _ fun m j ↦ ?_
    let F := (HomologicalComplex.eval _ (.up ℤ) m) ⋙ (evaluation J (ModuleCat.{u} R)).obj j
    let a := F.mapIso (asIso i.hom.hom)
    exact mate_iso σ _ (((A.hom.f m).app j)) a (Iso.refl _) (by
      erw [Iso.refl_hom, (resM).map_id, Category.comp_id]
      rfl) (atFaces_mate σ α t ht m j)
  have hb : IsIso (scalarTranspose σ (linear σ A).hom) := by
    refine (FullComparison.transpose_iff σ (compare i.hom inferInstance) (Iso.refl _)
      (linear σ (i.hom ≫ A)) (linear σ A) ?_).mp ha
    have e := linear_square σ (i.hom ≫ A) A i.hom (𝟙 _) (by
      rw [cx(U).map_id, Category.comp_id])
    have eid : induced (𝟙 (cx(pre V S).obj (plus Y))) = 𝟙 _ := by
      unfold induced
      rw [Plus.Q.map_id, (derivedLimit S J).map_id]
      rfl
    rw [eid] at e
    exact e
  exact (FullComparison.transpose_iff σ (asIso (pull Z (plus X))) (asIso (pull V (plus Y)))
    (arrow w σ t) (linear σ A) (atFaces_square w σ α t)).mpr hb

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
