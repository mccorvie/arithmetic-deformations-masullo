module

import StacksFrontier.Algebra.Homology.TotalComplexQuasiIso
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof

/-!
# Transport of the chartwise comparison under maps of complexes
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Sections

open CategoryTheory Limits Opposite
universe u
local notation "upZ" => ComplexShape.up ℤ
local notation "CAb" => CochainComplex Ab ℤ

open StacksDraft.TotalComplexQuasiIso HomologicalComplex VerticalTotal DiagramRoof
universe v
variable {K : Type v} [Category.{u} K] {R : Type u} [CommRing R]
    {L H : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)} {W V : K}

/-- Test a chart arrow on any pointwise quasi-isomorphic diagram. -/
theorem test (w : W ⟶ V) (p : L ⟶ H) (hp : QuasiIso p.hom) :
    QuasiIso (L.obj.asFunctor.map w) ↔ QuasiIso (H.obj.asFunctor.map w) := by
  let e (Z : K) : L.obj.asFunctor.obj Z ⟶ H.obj.asFunctor.obj Z := (((evaluation K _).obj Z).mapHomologicalComplex upZ).map p.hom
  have he (Z : K) : QuasiIso (e Z) := (quasiIso_iff_evaluation _).mp hp Z
  have hc : L.obj.asFunctor.map w ≫ e V = e W ≫ H.obj.asFunctor.map w :=
    hom_ext _ _ fun i ↦ (p.hom.f i).naturality w
  have hv := he V
  have hw := he W
  exact (quasiIso_iff_comp_right (L.obj.asFunctor.map w) (e V)).symm.trans
    ((iff_of_eq (congrArg (fun t ↦ QuasiIso t) hc)).trans
      (quasiIso_iff_comp_left (e W) (H.obj.asFunctor.map w)))

local notation "emb" => ComplexShape.embeddingUpNat

/-- Extending by zero preserves an isomorphism at a chart arrow. -/
theorem plus_iso (X : K ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (w : W ⟶ V) (h : IsIso (X.map w)) :
    IsIso ((plus X).obj.asFunctor.map w) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro m
  change IsIso (((degreewise.obj X).extend emb).X m |>.map w)
  by_cases he : ∃ n, (emb).f n = m
  · obtain ⟨n, en⟩ := he
    let i := (degreewise.obj X).extendXIso emb en
    rw [← isIso_comp_right_iff _ (i.hom.app V), i.hom.naturality]
    have : IsIso ((degreewise.obj X).X n |>.map w) :=
      (inferInstance : IsIso ((X.map w).f n))
    infer_instance
  · have hz := (degreewise.obj X).isZero_extend_X emb m (fun n e ↦ he ⟨n, e⟩)
    exact isIso_of_isZero_of_isZero _ (((evaluation K _).obj W).map_isZero hz)
      (((evaluation K _).obj V).map_isZero hz)

end Masullo.PartII.Chapter3.EtaleMixed.Sections
