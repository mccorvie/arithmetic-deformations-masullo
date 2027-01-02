module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Paste
public import Masullo.PartII.Chapter3.Relative.EtaleMixedNormalizedChange_Cochains
import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso

/-!
# Extending the alternating comparison by zero

Given a comparison out of alternating cochains in nonnegative degrees,
precompose it with normalization and extend. The two compatibility
conditions descend to the exact arrows of the normalized diagram.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.AlternatingRoof

open CategoryTheory HomologicalComplex NormalizedChange VerticalTotal
open Masullo.Foundations.ChartSite

universe u
local notation "upN" => ComplexShape.up ℕ
local notation "emb" => ComplexShape.embeddingUpNat

variable {K L : Type (u+1)} [Category.{u} K] [Category.{u} L]

section Extend

variable {R : Type u} [CommRing R]
  (D : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} R)
  {X : K ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
  (i : alternating (completedLevels D) ⟶ degreewise.obj X)

/-- Compare from normalized cochains after extension by zero. -/
@[expose] def extendComparison : cechDiagram D ⟶ DiagramRoof.plus X :=
  inclusionPlus D ≫ ObjectProperty.homMk (extendMap i emb)

/-- The normalized comparison is a quasi-isomorphism of complexes of diagrams. -/
theorem extendComparison_quasiIso (hi : QuasiIso i) :
    QuasiIso (extendComparison D i).hom :=
  quasiIso_comp _ _ (hφ := inclusionPlus_quasiIso D)
    (hφ' := (quasiIso_extendMap_iff i emb).mpr hi)

end Extend

section Change

variable {A : Type u} [CommRing A] {B T : CommAlgCat.{u} A}
  {F : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  {E : (L × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
  {c : BaseCone B F} {d : BaseCone T E}
  {X : K ⥤ CochainComplex (ModuleCat.{u} B) ℕ}
  {Y : L ⥤ CochainComplex (ModuleCat.{u} T) ℕ}
  (s : CechChange c d)
  (i : alternating (completedLevels (algebraOver c)) ⟶ degreewise.obj X)
  (j : alternating (completedLevels (algebraOver d)) ⟶ degreewise.obj Y)
  (t : s.index ⋙ X ⟶ Y ⋙ (ModuleCat.restrictScalars.{u} s.ringHom).mapHomologicalComplex upN)

/-- The comparison square in natural degrees gives the square for the
specified map of normalized cochains over the same index and ring map. -/
theorem extendComparison_square
    (h : ((pullDiagram s.index B).mapHomologicalComplex upN).map i ≫
        DiagramRoof.transpose s.index s.ringHom t =
      alternatingMap s.completed ≫ ((restrictDiagram s.ringHom L).mapHomologicalComplex upN).map j) :
    (pullDiagram s.index B).mapCochainComplexPlus.map (extendComparison _ i) ≫
        DiagramRoof.change s.index s.ringHom t =
      s.cochains ≫ (restrictDiagram s.ringHom L).mapCochainComplexPlus.map (extendComparison _ j) := by
  have h₁ :
      (pullDiagram s.index B).mapCochainComplexPlus.map
          (ObjectProperty.homMk (extendMap i emb) : alternatingPlus _ ⟶ DiagramRoof.plus X) ≫
        DiagramRoof.change s.index s.ringHom t =
      NormalizedChange.change s ≫ (restrictDiagram s.ringHom L).mapCochainComplexPlus.map
        (ObjectProperty.homMk (extendMap j emb) : alternatingPlus _ ⟶ DiagramRoof.plus Y) :=
    ObjectProperty.hom_ext _ (DiagramRoof.extend_square (pullDiagram s.index B)
      (restrictDiagram s.ringHom L) i j (alternatingMap s.completed)
        (DiagramRoof.transpose s.index s.ringHom t) h)
  unfold extendComparison
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, h₁, ← Category.assoc,
    inclusionPlus_natural s, Category.assoc]

end Change

end Masullo.PartII.Chapter3.EtaleMixed.AlternatingRoof
