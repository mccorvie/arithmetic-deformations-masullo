module

public import Masullo.PartI.Chapter2.Globalisation.Hypersheaves
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.Spectral_Cover_Imports

/-! Complete Proposition I.3.1.4.2, p. 81. Restrict the affine étale
sheaf to a family of affine opens refining overlaps at each point. -/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction.ChartCover

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open Masullo.Complete.Globalisation

variable {R : Type} [CommRing R]

-- Gluing as in Interpolation.HodgeTateSpectral.Cover.

section Glue
variable {Y : TopCat.{0}} {I : Type} [Preorder I] (r : I ⥤ (Opens Y)ᵒᵖ)

private theorem glue (hf : ∀ x : Y, IsFiltered {i : I // x ∈ (r.obj i).unop})
    (M : TopCat.Sheaf (ModuleCat.{0} R) Y)
    (s : ∀ i, M.obj.obj (r.obj i))
    (hs : ∀ {i j : I} (a : i ⟶ j), M.obj.map (r.map a) (s i) = s j) :
    ∃! x : M.obj.obj (op ⊤), ∀ i, M.obj.map (homOfLE (le_top : (r.obj i).unop ≤ ⊤)).op x =
      s i := by
  let U := fun i => (r.obj i).unop
  have hc : ⊤ ≤ iSup U := by
    intro x _
    obtain ⟨i, hi⟩ := (hf x).nonempty.some
    exact (le_iSup U i) hi
  apply M.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hc s
  intro i j
  let V := U i ⊓ U j
  let B := {k : I // i ≤ k ∧ j ≤ k}
  let L : B → Opens Y := fun k => U k.val
  have hl (k : B) : L k ≤ V := le_inf (leOfHom (r.map (homOfLE k.property.1)).unop)
    (leOfHom (r.map (homOfLE k.property.2)).unop)
  have hcov : V ≤ iSup L := by
    intro x hx
    obtain ⟨k, a, b, _⟩ := (hf x).cocone_objs ⟨i, hx.1⟩ ⟨j, hx.2⟩
    exact (le_iSup L ⟨k.val, leOfHom a, leOfHom b⟩) k.property
  apply M.eq_of_locally_eq' L V (fun k => homOfLE (hl k)) hcov
  intro k
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← M.obj.map_comp, ← M.obj.map_comp]
  exact (hs (homOfLE k.property.1)).trans (hs (homOfLE k.property.2)).symm

end Glue

section
variable {Y : TopCat.{0}} {I : Type} [Preorder I] (r : I ⥤ (Opens Y)ᵒᵖ)
private def restrictionCone (F : (Opens Y)ᵒᵖ ⥤ ModuleCat.{0} R) : Cone (r ⋙ F) where
  pt := F.obj (op ⊤)
  π :=
    { app := fun i => F.map (homOfLE (le_top : (r.obj i).unop ≤ ⊤)).op
      naturality := by
        intro i j a
        erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, ← F.map_comp]
        rfl }

private theorem restriction_iso (F : (Opens Y)ᵒᵖ ⥤ ModuleCat.{0} R)
    (h : ∀ s : ∀ i, F.obj (r.obj i),
      (∀ {i j : I} (a : i ⟶ j), F.map (r.map a) (s i) = s j) →
      ∃! x : F.obj (op ⊤), ∀ i, F.map (homOfLE (le_top : (r.obj i).unop ≤ ⊤)).op x = s i) :
    IsIso (limit.lift _ (restrictionCone r F)) := by
  have hl : IsLimit (restrictionCone r F) := by
    apply isLimitOfReflects (forget (ModuleCat.{0} R))
    apply Nonempty.some
    apply (Types.isLimit_iff _).mpr
    intro s hs
    obtain ⟨x, hx, hu⟩ := h s (fun a => hs a)
    exact ⟨x, fun i => hx i, fun y hy => hu y (fun i => hy i)⟩
  exact (hl.conePointUniqueUpToIso (limit.isLimit _)).isIso_hom

private theorem pre_iso {P : Type} [Preorder P] (p : P ⥤ I)
    (h : ∀ x : Y, IsFiltered {i : I // x ∈ (r.obj i).unop})
    (hp : ∀ x : Y, IsFiltered {i : P // x ∈ (r.obj (p.obj i)).unop})
    (M : TopCat.Sheaf (ModuleCat.{0} R) Y) :
    IsIso (limit.pre (r ⋙ M.obj) p) := by
  let u := limit.lift _ (restrictionCone r M.obj)
  have : IsIso u := restriction_iso r M.obj (fun s hs => glue r h M s (fun a => hs a))
  have he : u ≫ limit.pre (r ⋙ M.obj) p = limit.lift _ (restrictionCone (p ⋙ r) M.obj) := by
    apply limit.hom_ext
    intro i
    rw [Category.assoc, limit.pre_π]
    exact (limit.lift_π (restrictionCone r M.obj) (p.obj i)).trans
      (limit.lift_π (restrictionCone (p ⋙ r) M.obj) i).symm
  have : IsIso (u ≫ limit.pre (r ⋙ M.obj) p) := by
    rw [he]
    exact restriction_iso (p ⋙ r) M.obj (fun s hs => glue (p ⋙ r) hp M s (fun a => hs a))
  exact IsIso.of_isIso_comp_left u _

end

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

-- Passage from the small étale site to the opens as in Globalisation.ThreeValues.

private def affineOpens (Y : SmSch) : AffOpens Y ⥤ Y.obj.Opens where
  obj U := U.1
  map f := homOfLE (leOfHom f)
private def chartComparison (Y : SmSch) :
    openChart Y ⋙ Scheme.AffineEtale.Spec Y.obj ≅ affineOpens Y ⋙ opensToEtale Y.obj :=
  NatIso.ofComponents (fun U =>
    { hom := MorphismProperty.Over.homMk U.2.isoSpec.inv (U.2.isoSpec_inv_ι) trivial
      inv := MorphismProperty.Over.homMk U.2.isoSpec.hom U.2.isoSpec_hom_fromSpec trivial
      hom_inv_id := by
        apply MorphismProperty.Comma.Hom.ext'
        apply Over.OverMorphism.ext
        exact U.2.isoSpec.inv_hom_id
      inv_hom_id := by
        apply MorphismProperty.Comma.Hom.ext'
        apply Over.OverMorphism.ext
        exact U.2.isoSpec.hom_inv_id }) (fun {_ V} _ =>
    @Subsingleton.elim _ (subsingleton_hom_opensToEtale _ (V : AffOpens Y).1) _ _)

variable {I P : Type} [Preorder I] [Preorder P] (p : P ⥤ I)

private theorem transfer {F G : I ⥤ ModuleCat.{0} R} (e : F ≅ G)
    (h : IsIso (limit.pre G p)) : IsIso (limit.pre F p) := by
  have he : limit.pre F p ≫ lim.map (Functor.whiskerLeft p e.hom) =
      lim.map e.hom ≫ limit.pre G p := by
    apply limit.hom_ext
    intro i
    simp only [Category.assoc, limit.map_π, limit.pre_π_assoc, limit.pre_π,
      Functor.whiskerLeft_app]
  rw [← isIso_comp_right_iff _ (lim.map (Functor.whiskerLeft p e.hom)), he]
  infer_instance

/-- Two families of opens with filtered refinements through each point
compute the same sections of every affine étale sheaf. -/
public theorem pre_sheaf {Y : SmSch} (j : I ⥤ (AffOpens Y)ᵒᵖ)
    (h : ∀ x : Y.obj, IsFiltered {i : I // x ∈ (j.obj i).unop.val})
    (hp : ∀ x : Y.obj, IsFiltered {i : P // x ∈ (j.obj (p.obj i)).unop.val})
    (F : Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} R)
    (hF : Presheaf.IsSheaf (Scheme.AffineEtale.topology Y.obj) F) :
    IsIso (limit.pre (j ⋙ (openChart Y).op ⋙ F) p) := by
  let E := Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} R)
  let M := E.functor.obj ⟨F, hF⟩
  let N : TopCat.Sheaf (ModuleCat.{0} R) Y.obj :=
    ⟨(opensToEtale Y.obj).op ⋙ M.obj, (opensToEtale Y.obj).op_comp_isSheaf _ _ M⟩
  let e : F ≅ (Scheme.AffineEtale.Spec Y.obj).op ⋙ M.obj :=
    (sheafToPresheaf _ _).mapIso (E.unitIso.app ⟨F, hF⟩)
  let a : (openChart Y).op ⋙ F ≅ (affineOpens Y).op ⋙ N.obj :=
    Functor.isoWhiskerLeft (openChart Y).op e ≪≫
      Functor.isoWhiskerRight (NatIso.op (chartComparison Y)).symm M.obj
  exact transfer p (Functor.isoWhiskerLeft j a) (pre_iso (j ⋙ (affineOpens Y).op) p h hp N)

/-- Termwise comparison of sections also compares limits of complexes. -/
public theorem pre_complex (F : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (h : ∀ n, IsIso (limit.pre (F ⋙ HomologicalComplex.eval _ _ n) p)) :
    IsIso (limit.pre F p) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
  let E := HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n
  let a := preservesLimitIso E F
  let b := preservesLimitIso E (p ⋙ F)
  have he : E.map (limit.pre F p) ≫ b.hom = a.hom ≫ limit.pre (F ⋙ E) p := by
    apply limit.hom_ext
    intro i
    change (E.map (limit.pre F p) ≫ b.hom) ≫ limit.π ((p ⋙ F) ⋙ E) i =
      (a.hom ≫ limit.pre (F ⋙ E) p) ≫ limit.π (p ⋙ (F ⋙ E)) i
    rw [Category.assoc, preservesLimitIso_hom_π, ← E.map_comp, limit.pre_π,
      Category.assoc, limit.pre_π, preservesLimitIso_hom_π]
  have : IsIso (E.map (limit.pre F p) ≫ b.hom) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_right (E.map (limit.pre F p)) b.hom

end Masullo.ADII.Hab.PrimePower.SpectralConstruction.ChartCover
