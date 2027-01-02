module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraCoherentComparison_Arrow
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core

/-!
# Making agreement over the diagram strict

Paper: Complete I.3.5.5.1, pp. 107–108. Lift a homotopy through restriction, keeping the
endpoints fixed.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

/-- Lift the missing diagonal of a triangle with its class prescribed.
The inner horn argument follows the outer horn construction in Tau Ceti,
RightFibration/Basic.lean (Tau Ceti contributors, Apache 2.0). -/
theorem strictify [Y.Quasicategory] (p : X ⟶ Y) [InnerFibration p]
    {x y : X _⦋0⦌} (a b : Edge x y)
    (h : homMk (a.map p) = homMk (b.map p)) :
    ∃ a' : Edge x y, homMk a = homMk a' ∧ a'.map p = b.map p := by
  obtain ⟨s⟩ := (homMk_eq_homMk_iff _ _).mp h
  obtain ⟨t, ht₂, ht₀⟩ := horn₂₁.isPushout.exists_desc (SSet.yonedaEquiv.symm (Edge.id x).edge)
    (SSet.yonedaEquiv.symm a.edge) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
        (Edge.id x).tgt_eq, a.src_eq])
  have sq : CommSq t Λ[2, 1].ι p (SSet.yonedaEquiv.symm s.simplex) := ⟨horn₂₁.isPushout.hom_ext
    (by rw [reassoc_of% ht₂, horn.ι_ι_assoc, SSet.yonedaEquiv_symm_comp,
      stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂, ← Edge.map_edge, Edge.map_id])
    (by rw [reassoc_of% ht₀, horn.ι_ι_assoc, SSet.yonedaEquiv_symm_comp,
      stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀, Edge.map_edge])⟩
  have : HasLiftingProperty Λ[2, 1].ι p :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)) _ InnerFibration.mem
  let σ := SSet.yonedaEquiv sq.lift
  have hσ : SSet.yonedaEquiv.symm σ = sq.lift := Equiv.symm_apply_apply _ _
  have h₂ : X.δ 2 σ = (Edge.id x).edge := SSet.yonedaEquiv.symm.injective (by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hσ, ← horn.ι_ι_assoc (n := 1) 1 2 (by decide),
      sq.fac_left, ht₂])
  have h₀ : X.δ 0 σ = a.edge := SSet.yonedaEquiv.symm.injective (by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hσ, ← horn.ι_ι_assoc (n := 1) 1 0 (by decide),
      sq.fac_left, ht₀])
  have hq : p.app _ σ = s.simplex := SSet.yonedaEquiv.symm.injective (by
    rw [← SSet.yonedaEquiv_symm_comp, hσ, sq.fac_right])
  have hs : X.δ 1 (X.δ 1 σ) = x := by
    exact (δ_comp_δ_self_apply (i := 1) σ).trans
      ((congrArg (X.δ 1) h₂).trans (Edge.id x).src_eq)
  have ht : X.δ 0 (X.δ 1 σ) = y := by
    exact (δ_comp_δ_self_apply (i := 0) σ).symm.trans ((congrArg (X.δ 0) h₀).trans a.tgt_eq)
  refine ⟨Edge.mk (X.δ 1 σ) hs ht, ?_, Edge.ext ?_⟩
  · have hs' := homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := Edge.mk (X.δ 1 σ) hs ht)
      (e₀₁ := Edge.id x) (e₁₂ := a) σ h₂ h₀ rfl)
    rwa [homMk_id, Category.id_comp] at hs'
  · exact (δ_naturality_apply p 1 σ).trans (by rw [hq, s.d₁])

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
