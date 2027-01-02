module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraCoherentComparison_Source

/-!
# Recognizing a strict cone

Paper: Complete I.3.5.5.1, pp. 107–108. An ordinary cone mapped into the nerve of a
category is fixed by the base and its join edges.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

theorem ext_strict [Y.IsStrictSegal] {c d : join Δ[0] K ⟶ Y}
    (hv : join.inl _ _ ≫ c = join.inl _ _ ≫ d)
    (hb : join.inr _ _ ≫ c = join.inr _ _ ≫ d)
    (he : ∀ k : K _⦋0⦌, ((joinLeg k).map c).edge = ((joinLeg k).map d).edge) :
    c = d := by
  have legs (f : Δ[0] ⟶ K) :
      join.map (𝟙 Δ[0]) f ≫ c = join.map (𝟙 Δ[0]) f ≫ d := by
    apply (cancel_epi (join.stdSimplexIso 0 0).inv).mp
    apply SSet.yonedaEquiv.injective
    have h := he (SSet.yonedaEquiv f)
    change c.app _ (SSet.yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫
      join.map (𝟙 Δ[0]) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f)))) =
      d.app _ (SSet.yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫
      join.map (𝟙 Δ[0]) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f)))) at h
    rwa [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
      Category.assoc, Category.assoc] at h
  let p := join.inl Δ[0] K ≫ d
  let U : K ⟶ coslice p := coslice.homEquiv.symm ⟨c,hv⟩
  let V : K ⟶ coslice p := coslice.homEquiv.symm ⟨d,rfl⟩
  have hU : (coslice.homEquiv U).val = c := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hV : (coslice.homEquiv V).val = d := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  suffices U = V by rw [← hU, ← hV, this]
  ext n x
  apply coslice.objEquiv.injective
  apply Subtype.ext
  refine (coslice.objEquiv_app_coe U (n := n.unop) x).trans
    (Eq.trans ?_ (coslice.objEquiv_app_coe V (n := n.unop) x).symm)
  rw [hU, hV]
  apply join.hom_ext_of_isStrictSegal
  · rw [← Category.assoc, ← Category.assoc, ← join.map_comp, Category.id_comp, legs]
  · rw [join.inr_map_assoc, join.inr_map_assoc, hb]

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
