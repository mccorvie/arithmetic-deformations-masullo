module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsReplacement
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_LimitCone
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Constant

/-!
# Recognizing a limit by composition with the projections

Paper: Complete I.2.1.2.1, pp. 55–56. The slice over a coherent diagram is
isomorphic to the slice over its total complex. An equivalence into the
total complex therefore gives a limit cone.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim.RowLimit

open CategoryTheory Finset HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]


open TauCeti TauCeti.DGNerve Opposite SSet Simplicial Splice
open CochainComplex CochainComplex.HomComplex
open Limits SectionLimit
attribute [local instance] CategoryTheory.uliftCategory

local notation "Y" => dgNerve R (KInj R)

variable (D : Diagram R J) {X : KInj R}

theorem limit_compose (a : join Δ[0] Δ[0] ⟶ Y)
    (h : join.inr _ _ ≫ a = D.limitVertex) (ha : IsLimitCone a) :
    IsLimitCone (Diagram.compose a h) := by
  let y : (slice D.limitVertex) _⦋0⦌ := slice.objEquiv.symm ⟨a, h⟩
  have hy : (slice.objEquiv y).val = a := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h₁ : slice.IsLimit D.limitVertex y := (isLimitCone_objEquiv _).mp (hy.symm ▸ ha)
  have h₂ : slice.IsLimit D.toNerve (D.sliceMap.app _ y) :=
    (slice.isLimit_iff _).mpr ((isTerminalVertex_iff_of_iso (asIso D.sliceMap) y).mpr
      ((slice.isLimit_iff _).mp h₁))
  have h₃ := (isLimitCone_objEquiv _).mpr h₂
  rwa [Diagram.sliceMap_app, Diagram.compose_congr hy _ h] at h₃

/-- The closed edge from a replacement to a homotopy limit, regarded as a joined simplex. -/
@[expose] def edgeJoin (f : X.obj ⟶ D.limit.obj) : join Δ[0] Δ[0] ⟶ Y :=
  toJoin (n := 0) (m := 0) (Simplex.edge ⟨_, ofHom_mem X D.limit f⟩)

theorem edgeJoin_right (f : X.obj ⟶ D.limit.obj) :
    join.inr _ _ ≫ edgeJoin D f = D.limitVertex := by
  apply yonedaEquiv.injective
  rw [← ofJoin_right, edgeJoin, ofJoin_toJoin]
  exact Simplex.ext_zero rfl

theorem edgeJoin_left (f : X.obj ⟶ D.limit.obj) :
    (ofJoin (edgeJoin D f)).map (lh 0 0) = Simplex.vertex X := by
  rw [edgeJoin, ofJoin_toJoin]
  exact Simplex.ext_zero rfl

theorem edgeJoin_limit (f : X.obj ⟶ D.limit.obj) (hf : QuasiIso f) :
    IsLimitCone (edgeJoin D f) := by
  let e := dgNerve.edgeMk R (KInj R) ⟨_, ofHom_mem X D.limit f⟩
  have h : e.IsEquivalence := (dgNerve.isEquivalence_edgeMk_iff ⟨_, ofHom_mem X D.limit f⟩).mpr (isIso_homOf _ _ f hf)
  have ht := SectionLimit.isLimitCone_of_isEquivalence e h
  dsimp only [e] at ht
  rw [join.coneIso_zero, dgNerve.edgeMk_edge] at ht
  exact ht

theorem edge_limit (f : X.obj ⟶ D.limit.obj) (hf : QuasiIso f) :
    IsLimitCone (Diagram.compose (edgeJoin D f) (edgeJoin_right D f)) :=
  limit_compose D _ _ (edgeJoin_limit D f hf)

end Masullo.Complete.EInfinity.Holim.RowLimit
