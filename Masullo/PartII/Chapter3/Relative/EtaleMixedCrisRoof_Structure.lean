module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Topology

/-!
# The crystalline structure sheaf on the affine basis
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits Crystalline Opposite AlgebraicGeometry AffineCris
open scoped TensorProduct

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}
variable {X : Scheme.{u}} {ι : Type u} {g : X ⟶ Spec (CommRingCat.of A)}
  {U : ι → X.Opens}

attribute [local instance] ModuleCat.hasLimitsOfShape

private theorem glue_on (P : (Object g U)ᵒᵖ ⥤ Type (u+1))
    (W : Window g U) (h : Presieve.IsSheaf (zariski W.base) (W.embed.op ⋙ P))
    {Q : Object g U} (s : Sieve Q) (hs : Covers s) (hq : Set.range Q.window.j ⊆ Set.range W.j) :
    Presieve.IsSheafFor P (s : Presieve Q) := by
  let T := W.restrict Q hq
  let e := W.restrictionIso Q hq
  let R := (s.pullback e.hom).functorPullback W.embed
  intro x hx
  let y : Presieve.FamilyOfElements (W.embed.op ⋙ P) (R : Presieve T) :=
    fun _ t ht ↦ x (W.embed.map t ≫ e.hom) ht
  have hy : y.Compatible := by
    intro B C D a b f k hf hk he
    exact hx (W.embed.map a) (W.embed.map b) hf hk (by
      rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, he])
  obtain ⟨m, hm, hu⟩ := h R ((covers_iff_restrict W s hq).mp hs) y hy
  refine ⟨P.map e.inv.op m, ?_, fun z hz ↦ ?_⟩
  · intro V f hf
    let k := f ≫ e.inv
    let j := W.restrictionIso V (W.down k)
    let t := W.lift k
    have a : W.embed.map t ≫ e.hom = j.hom ≫ f := by
      rw [show W.embed.map t = j.hom ≫ k from W.lift_fac k]
      unfold k
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have ht : R t := by
      change s (W.embed.map t ≫ e.hom)
      rw [a]
      exact s.downward_closed hf _
    have he : P.map (W.embed.map t).op m = P.map j.hom.op (x f hf) :=
      (hm t ht).trans (by
        have z := hx (𝟙 _) j.hom (show s (W.embed.map t ≫ e.hom) from ht) hf
          ((Category.id_comp _).trans a)
        simpa only [op_id, P.map_id, CategoryTheory.id_apply] using z)
    have he := congrArg (P.map j.inv.op) he
    simpa only [← CategoryTheory.comp_apply, ← P.map_comp, ← op_comp, W.lift_fac,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, op_id, P.map_id, CategoryTheory.id_apply, t, j, k] using he
  · have a : P.map e.hom.op z = m := hu _ (by
      intro B t ht
      exact (show P.map (W.embed.map t).op (P.map e.hom.op z) =
          P.map (W.embed.map t ≫ e.hom).op z by rw [op_comp, P.map_comp]; rfl).trans
        (hz _ ht))
    rw [← a, ← CategoryTheory.comp_apply, ← P.map_comp, ← op_comp,
      Iso.inv_hom_id, op_id, P.map_id, CategoryTheory.id_apply]

/-- Paper: GB §6.1, p. 31. The structure presheaf takes values in modules
over the affine PD base, in the universe of sheaf resolutions. -/
@[expose] def regular (g : X ⟶ Spec (CommRingCat.of A)) (U : ι → X.Opens) :
    (Object g U)ᵒᵖ ⥤ ModuleCat.{u+1} A where
  obj P := ModuleCat.of A (ULift.{u+1} P.unop.thickening.B)
  map f := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    (f.unop.ring.toLinearMap.comp ULift.moduleEquiv.toLinearMap))
  map_id _ := rfl
  map_comp _ _ := rfl

theorem regular_sheaf (g : X ⟶ Spec (CommRingCat.of A)) (U : ι → X.Opens) :
    Presheaf.IsSheaf (topology g U) (regular g U) := by
  have : HasLimitsOfSize.{u, u+1} (ModuleCat.{u+1} A) := ⟨fun _ _ ↦ inferInstance⟩
  apply (Presheaf.isSheaf_iff_isSheaf_comp (topology g U) (regular g U)
    (forget (ModuleCat.{u+1} A))).mpr
  rw [isSheaf_iff_isSheaf_of_type]
  intro Q s hs
  exact glue_on (regular g U ⋙ forget (ModuleCat.{u+1} A)) Q.window
    ((isSheaf_iff_isSheaf_of_type _ (regularPresheaf Q.window.base ⋙ forget (ModuleCat.{u+1} A))).mp
    ((sheafCompose _ (forget (ModuleCat.{u+1} A))).obj
      (structureModule Q.window.base).sheaf).property) s hs (Set.Subset.refl _)

/-- The module sheaf of crystalline functions. -/
@[expose] def structureSheaf (g : X ⟶ Spec (CommRingCat.of A)) (U : ι → X.Opens) :
    Sheaf (topology g U) (ModuleCat.{u+1} A) :=
  ⟨regular g U, regular_sheaf g U⟩

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
