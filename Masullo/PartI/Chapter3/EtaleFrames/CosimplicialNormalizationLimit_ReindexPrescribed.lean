module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexEvaluation
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexVertex
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Unique

/-!
# Transporting every leg along a specified equivalence

Paper: Complete I.2.1.2.1, pp. 55–56. Lift the chosen equivalence of cone points
to the slice, using the actual edge in the computation of each leg.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.SectionLimit.Reindex

open CategoryTheory SSet Simplicial MonoidalClosed Opposite
open scoped Simplicial

universe u
variable {K L X Y : SSet.{u}}


open HomotopyCategory AlgebraTotalization

variable {B P : SSet.{1}} [Quasicategory B]

/-- The transported cone has the specified vertex and every leg is precomposed
with the chosen isomorphism, as a morphism in the homotopy category. -/
theorem prescribed {q : P ⟶ B} {c : join Δ[0] P ⟶ B} (hc : IsLimitCone c)
    (h : join.inr _ _ ≫ c = q) (x : B _⦋0⦌)
    (m : HomotopyCategory.mk x ⟶ HomotopyCategory.mk (tip c)) (hm : IsIso m) :
    ∃ (d : join Δ[0] P ⟶ B) (hd : join.inr _ _ ≫ d = q) (hx : tip d = x),
      IsLimitCone d ∧ ∀ z : P _⦋0⦌,
        eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk (proj d hd z) =
          m ≫ homMk (proj c h z) := by
  obtain ⟨v, hv, he⟩ := (isLimitCone_iff_exists h).mp hc
  have h₀ : (slice.π q).app _ v = tip c := by
    erw [slice.π_app, he, SSet.yonedaEquiv_comp]
    rfl
  obtain ⟨e, rfl⟩ := homMk_surjective m
  have hi := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr hm
  have := (rightFibration_iff_hasLiftingProperty (slice.π q)).mp inferInstance (1 : Fin 2) (by decide)
  obtain ⟨g, hg, hq⟩ :=
    Edge.exists_edge_of_hasLiftingProperty_horn₁₁ (slice.π q) v e.edge (e.tgt_eq.trans h₀.symm)
  let w := (slice q).δ 1 g
  let b : Edge w v := Edge.mk g rfl hg
  have heq : (b.map (slice.π q)).edge = e.edge := hq
  have hb : b.IsEquivalence :=
    (Edge.isEquivalence_map_iff_of_rightFibration (slice.π q) _).mp
      ((Edge.isEquivalence_iff_of_edge_eq heq).mpr hi)
  have hw : slice.IsLimit q w := (slice.isLimit_iff _).mpr
    (isTerminalVertex_of_isEquivalence b hb ((slice.isLimit_iff _).mp hv))
  let d := (slice.objEquiv w).val
  have hd : join.inr _ _ ≫ d = q := (slice.objEquiv w).property
  let τ := (slice.objEquiv b.edge).val
  have h₁ : join.map (SSet.stdSimplex.δ 1) (𝟙 P) ≫ τ = d :=
    (slice.objEquiv_map_coe _ _).symm.trans (congrArg (fun z => (slice.objEquiv z).val) b.src_eq)
  have h₂ : join.map (SSet.stdSimplex.δ 0) (𝟙 P) ≫ τ = c :=
    ((slice.objEquiv_map_coe _ _).symm.trans
      (congrArg (fun z => (slice.objEquiv z).val) b.tgt_eq)).trans he
  obtain ⟨u, hu, hleg⟩ := cylinder_leg τ h₁ h₂ (hd.trans h.symm)
  have hp := hu.trans ((slice.π_app b.edge).symm.trans heq)
  have hx : tip d = x := u.src_eq.symm.trans ((congrArg (B.δ 1) hp).trans e.src_eq)
  have hf : eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk u = homMk e := by
    have a := homMk_cast hx rfl u e hp
    rw [eqToHom_refl, Category.comp_id] at a
    exact a
  refine ⟨d, hd, hx, (isLimitCone_objEquiv w).mpr hw, fun z => ?_⟩
  rw [hom_proj, hom_proj, hleg, ← hf]
  simp only [Category.assoc, eqToHom_trans]
  exact (Category.assoc _ _ _).symm

end Masullo.Complete.EInfinity.SectionLimit.Reindex
