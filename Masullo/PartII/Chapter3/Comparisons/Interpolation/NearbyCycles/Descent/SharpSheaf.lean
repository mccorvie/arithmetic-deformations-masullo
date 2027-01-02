module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.ConstantSections

/-! Complete II.3.8.4.1. Constant sheaves on the big étale site.
The comparison is a single presheaf isomorphism on all schemes. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Big
open CategoryTheory AlgebraicGeometry Opposite
universe u

variable (A : Type (u+1)) [AddCommGroup A]

private def constMap :
    (Functor.const Scheme.{u}ᵒᵖ).obj (AddCommGrpCat.of A) ⟶ locallyConstantMapsAb.{u} A where
  app T := AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom (X := T.unop))
  naturality _ _ _ := by ext; rfl

private theorem injective : Presheaf.IsLocallyInjective Scheme.etaleTopology.{u} (constMap A) := by
  refine ⟨fun {T} a b h ↦ ?_⟩
  rcases isEmpty_or_nonempty T.unop with ht | hx
  · exact (Scheme.etaleTopology.{u}).superset_covering bot_le (Scheme.bot_mem_grothendieckTopology _)
  · obtain ⟨x⟩ := hx
    have : a = b := congrArg (fun f : LocallyConstant T.unop A ↦ f x) h
    subst b
    simp

private theorem surjective : Presheaf.IsLocallySurjective Scheme.etaleTopology.{u} (constMap A) := by
  refine ⟨fun {T} s ↦ ?_⟩
  let g : LocallyConstant T A := s
  choose O ho hx hc using g.isLocallyConstant.exists_open
  let U : T → T.Opens := fun x ↦ ⟨O x, ho x⟩
  have hU : TopologicalSpace.IsOpenCover U :=
    top_le_iff.1 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩
  apply Scheme.zariskiTopology_le_etaleTopology
  apply Scheme.mem_grothendieckTopology_iff.mpr
  refine ⟨T.openCoverOfIsOpenCover U hU, ?_⟩
  rintro _ _ ⟨x⟩
  refine ⟨g x, ?_⟩
  change LocallyConstant.const (U x) (g x) =
    LocallyConstant.comapAddMonoidHom (U x).ι.base.hom g
  exact LocallyConstant.ext fun y ↦ (hc x _ y.property).symm

/-- Simultaneous comparison on the big site, natural also for maps
which are not étale. -/
public def constantIso :
    ((constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).obj (AddCommGrpCat.of A)).obj ≅
      locallyConstantMapsAb.{u} A := by
  let L : Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1} := ⟨locallyConstantMapsAb.{u} A,
    (locallyConstantMapsAb_isSheaf_fpqc.{u,0} A).of_le Stacks.Sites.etaleTopology_le_fpqcTopology⟩
  have hi : IsIso ((presheafToSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).map (constMap A)) := by
    rw [← (Scheme.etaleTopology.{u}).W_iff]
    exact ((Scheme.etaleTopology.{u}).W_iff_isLocallyBijective (constMap A)).mpr ⟨injective A, surjective A⟩
  exact (sheafToPresheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).mapIso
    (asIso ((presheafToSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).map (constMap A)) ≪≫
      asIso ((sheafificationAdjunction Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).counit.app L))

/-- The big étale comparison sends the sheafification unit to constant functions. -/
public theorem constantIso_unit (X : Scheme.{u}ᵒᵖ) :
    (toSheafify Scheme.etaleTopology.{u}
      ((Functor.const _).obj (AddCommGrpCat.of A))).app X ≫ (constantIso A).hom.app X =
      AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom (X := X.unop)) := by
  let L : Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1} := ⟨locallyConstantMapsAb.{u} A,
    (locallyConstantMapsAb_isSheaf_fpqc.{u,0} A).of_le Stacks.Sites.etaleTopology_le_fpqcTopology⟩
  let adj := sheafificationAdjunction Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}
  let U := sheafToPresheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}
  have h : adj.unit.app _ ≫ U.map
      ((presheafToSheaf _ _).map (constMap A) ≫ adj.counit.app L) = constMap A := by
    erw [Functor.map_comp, ← Category.assoc, adj.unit_naturality (constMap A), Category.assoc,
      adj.right_triangle_components L, Category.comp_id]
  exact NatTrans.congr_app h X

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Big
