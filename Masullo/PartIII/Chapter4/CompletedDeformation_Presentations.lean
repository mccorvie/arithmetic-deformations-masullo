module
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleDenseSubsite
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Filtered.Connected
public section
noncomputable section
namespace Masullo.ADIII.DeformationPresentations
open NumberField CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard
section
variable {H : Type} [Field H] [NumberField H]
variable (X : (smoothBSchemes H).FullSubcategory)

/-- The small model of affine étale charts, with arrows in the direction of ring maps. -/
@[expose] def affineModel : SmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ) ⥤ X.obj.left.AffineEtaleᵒᵖ :=
  (equivSmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)).inverse

instance instAffineModelFull : (affineModel X).Full :=
  inferInstanceAs ((equivSmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)).inverse.Full)

instance instAffineModelFaithful : (affineModel X).Faithful :=
  inferInstanceAs ((equivSmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)).inverse.Faithful)

/-- The affine étale scheme corresponding to an object in the small model. -/
@[expose] def affineObject (i : SmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)) : X.obj.left.AffineEtale := ((affineModel X).obj i).unop

/-- A morphism of affine étale charts commutes with their structure maps from the base. -/
theorem affineMap_comm {U V : X.obj.left.AffineEtaleᵒᵖ} (f : U ⟶ V) (b : 𝓞 H) :
    f.unop.left.unop ((Scheme.Spec.preimage (U.unop.hom ≫ X.obj.hom)).unop b) =
      (Scheme.Spec.preimage (V.unop.hom ≫ X.obj.hom)).unop b := by
  have hw : Scheme.Spec.map f.unop.left ≫ U.unop.hom = V.unop.hom := by
    simpa using f.unop.hom.w
  have h : f.unop.left ≫ Scheme.Spec.preimage (U.unop.hom ≫ X.obj.hom) =
      Scheme.Spec.preimage (V.unop.hom ≫ X.obj.hom) := by
    apply Scheme.Spec.map_injective
    rw [Scheme.Spec.map_comp, Scheme.Spec.map_preimage, Scheme.Spec.map_preimage]
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun k ↦ k ≫ X.obj.hom) hw)
  exact congrArg (fun k ↦ k.unop b) h

/-- The algebra map induced by a morphism of affine étale charts over `X`. -/
private def affineAlgHom {U V : X.obj.left.AffineEtaleᵒᵖ} (f : U ⟶ V) :
    letI : Algebra (𝓞 H) U.unop.left.unop := (Scheme.Spec.preimage (U.unop.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    letI : Algebra (𝓞 H) V.unop.left.unop := (Scheme.Spec.preimage (V.unop.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    U.unop.left.unop →ₐ[𝓞 H] V.unop.left.unop :=
  letI : Algebra (𝓞 H) U.unop.left.unop := (Scheme.Spec.preimage (U.unop.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  letI : Algebra (𝓞 H) V.unop.left.unop := (Scheme.Spec.preimage (V.unop.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  { f.unop.left.unop.hom with commutes' := affineMap_comm X f }

/-- Paper: Complete III.4.2.4.1, p. 322. A presentation consists of an affine étale chart
in the small model together with a finite generating set for its coordinate algebra. -/
structure Presentation where
  i : SmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)
  U : Finset (affineObject X i).left.unop
  gen : letI : Algebra (𝓞 H) (affineObject X i).left.unop :=
    (Scheme.Spec.preimage ((affineObject X i).hom ≫ X.obj.hom)).unop.hom.toAlgebra
    Algebra.adjoin (𝓞 H) (U : Set (affineObject X i).left.unop) = ⊤

/-- Presentation morphisms carry the chosen generators to chosen generators. -/
@[ext] structure PresentationHom (p q : Presentation X) where
  base : p.i ⟶ q.i
  genMap : ∀ u ∈ p.U, ((affineModel X).map base).unop.left.unop.hom u ∈ q.U

instance instPresentationCategory : SmallCategory (Presentation X) where
  Hom := PresentationHom X
  id p := ⟨𝟙 p.i, by
    intro u hu
    have w := congrArg (fun f : (affineModel X).obj p.i ⟶ (affineModel X).obj p.i ↦
      f.unop.left.unop.hom u) ((affineModel X).map_id p.i)
    exact w.symm ▸ hu⟩
  comp f g := ⟨f.base ≫ g.base, by
    intro u hu
    have w := congrArg (fun f' : (affineModel X).obj _ ⟶ (affineModel X).obj _ ↦ f'.unop.left.unop.hom u) ((affineModel X).map_comp f.base g.base)
    exact w.symm ▸ g.genMap _ (f.genMap u hu)⟩
  id_comp _ := PresentationHom.ext (Category.id_comp _)
  comp_id _ := PresentationHom.ext (Category.comp_id _)
  assoc _ _ _ := PresentationHom.ext (Category.assoc _ _ _)

/-- Paper: Complete III.4.2.4.1, p. 322. The projection forgetting the generators. -/
@[expose] def forgetPresentation : Presentation X ⥤ SmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ) where
  obj p := p.i
  map f := f.base

open Classical in
/-- An isomorphism of affine étale charts carries finite generating sets to finite generating sets. -/
theorem adjoin_image_top {U V : X.obj.left.AffineEtaleᵒᵖ} (e : U ≅ V)
    (T : Finset U.unop.left.unop) (hT : letI : Algebra (𝓞 H) U.unop.left.unop :=
      (Scheme.Spec.preimage (U.unop.hom ≫ X.obj.hom)).unop.hom.toAlgebra
      Algebra.adjoin (𝓞 H) (T : Set U.unop.left.unop) = ⊤) :
    letI : Algebra (𝓞 H) V.unop.left.unop :=
      (Scheme.Spec.preimage (V.unop.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    Algebra.adjoin (𝓞 H) (T.image e.hom.unop.left.unop.hom : Set V.unop.left.unop) = ⊤ := by
  letI : Algebra (𝓞 H) U.unop.left.unop := (Scheme.Spec.preimage (U.unop.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  letI : Algebra (𝓞 H) V.unop.left.unop := (Scheme.Spec.preimage (V.unop.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  let f := affineAlgHom X e.hom
  rw [Finset.coe_image, show (e.hom.unop.left.unop.hom : U.unop.left.unop → V.unop.left.unop) = f from rfl,
    Algebra.adjoin_image, hT, Algebra.map_top]
  apply (AlgHom.range_eq_top f).mpr
  intro v
  refine ⟨e.inv.unop.left.unop.hom v, ?_⟩
  have w := congrArg (fun k : V ⟶ V ↦ k.unop.left.unop.hom v) e.inv_hom_id
  exact w


/-- The coordinate algebra of an affine étale chart of a smooth scheme is smooth. -/
theorem affineSmooth (U : X.obj.left.AffineEtale) :
    letI : Algebra (𝓞 H) U.left.unop := (Scheme.Spec.preimage (U.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    Algebra.Smooth (𝓞 H) U.left.unop := by
  have hEt : Etale U.hom := U.prop
  have h1 : AlgebraicGeometry.Smooth U.hom := by
    haveI := hEt
    infer_instance
  have h2 : AlgebraicGeometry.Smooth X.obj.hom := X.property
  have hSmooth : AlgebraicGeometry.Smooth (U.hom ≫ X.obj.hom) :=
    MorphismProperty.comp_mem _ _ _ h1 h2
  have h : AlgebraicGeometry.Smooth
      (Spec.map (Scheme.Spec.preimage (U.hom ≫ X.obj.hom)).unop) := by
    show AlgebraicGeometry.Smooth (Scheme.Spec.map (Scheme.Spec.preimage (U.hom ≫ X.obj.hom)))
    rw [Scheme.Spec.map_preimage]
    exact hSmooth
  exact RingHom.Smooth.toAlgebra (HasRingHomProperty.Spec_iff.mp h)

/-- The canonical functor from affine étale charts to smooth coordinate algebras. -/
@[expose] def affineAlgebras : X.obj.left.AffineEtaleᵒᵖ ⥤ (smoothBAlgebras H).FullSubcategory where
  obj U :=
    letI : Algebra (𝓞 H) U.unop.left.unop :=
      (Scheme.Spec.preimage (U.unop.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    ⟨CommAlgCat.of (𝓞 H) U.unop.left.unop, affineSmooth X U.unop⟩
  map {U V} f :=
    letI : Algebra (𝓞 H) U.unop.left.unop :=
      (Scheme.Spec.preimage (U.unop.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    letI : Algebra (𝓞 H) V.unop.left.unop :=
      (Scheme.Spec.preimage (V.unop.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    ObjectProperty.homMk (CommAlgCat.ofHom (R := 𝓞 H) (X := U.unop.left.unop)
      (Y := V.unop.left.unop) { f.unop.left.unop.hom with commutes' := affineMap_comm X f })
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The smooth coordinate algebra of each finite presentation. -/
@[expose] def presentationAlgebras : Presentation X ⥤ (smoothBAlgebras H).FullSubcategory :=
  forgetPresentation X ⋙ affineModel X ⋙ affineAlgebras X

/-- The coordinate algebra map is the ring map given by the chart morphism. -/
theorem presentationAlgebras_map_apply {p q : Presentation X} (f : p ⟶ q) (x : (presentationAlgebras X).obj p |>.obj) :
    ((presentationAlgebras X).map f).hom.hom x = ((affineModel X).map f.base).unop.left.unop.hom x := rfl

private theorem exists_generators (i : SmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)) :
    ∃ p : Presentation X, p.i = i := by
  let Y := affineObject X i
  letI : Algebra (𝓞 H) Y.left.unop :=
    (Scheme.Spec.preimage (Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  have : Algebra.Smooth (𝓞 H) Y.left.unop := affineSmooth X Y
  obtain ⟨U, hU⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (𝓞 H) Y.left.unop).FG)
  exact ⟨⟨i, U, hU⟩, rfl⟩

private def atTarget {i : SmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)}
    (G : Finset (affineObject X i).left.unop)
    (hG : letI : Algebra (𝓞 H) (affineObject X i).left.unop :=
      (Scheme.Spec.preimage ((affineObject X i).hom ≫ X.obj.hom)).unop.hom.toAlgebra
      Algebra.adjoin (𝓞 H) (G : Set (affineObject X i).left.unop) = ⊤) :
    CostructuredArrow (forgetPresentation X) i :=
  CostructuredArrow.mk (S := forgetPresentation X) (Y := (⟨i, G, hG⟩ : Presentation X)) (𝟙 i)

private theorem compareAtTarget {i : SmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)}
    (G : Finset (affineObject X i).left.unop)
    (hG : letI : Algebra (𝓞 H) (affineObject X i).left.unop :=
      (Scheme.Spec.preimage ((affineObject X i).hom ≫ X.obj.hom)).unop.hom.toAlgebra
      Algebra.adjoin (𝓞 H) (G : Set (affineObject X i).left.unop) = ⊤)
    (a b : CostructuredArrow (forgetPresentation X) i) :
    ∃ (t : CostructuredArrow (forgetPresentation X) i) (_f : a ⟶ t) (_g : b ⟶ t),
      Mono t.hom := by
  classical
  letI : Algebra (𝓞 H) (affineObject X i).left.unop :=
    (Scheme.Spec.preimage ((affineObject X i).hom ≫ X.obj.hom)).unop.hom.toAlgebra
  let r := ((affineModel X).map a.hom).unop.left.unop.hom
  let s := ((affineModel X).map b.hom).unop.left.unop.hom
  let V := G ∪ (a.left.U.image r ∪ b.left.U.image s)
  have hV : Algebra.adjoin (𝓞 H) (V : Set (affineObject X i).left.unop) = ⊤ :=
    top_unique (hG.symm.trans_le (Algebra.adjoin_mono (show G ⊆ V from Finset.subset_union_left)))
  let t := atTarget X V hV
  let f : a ⟶ t := CostructuredArrow.homMk (show PresentationHom X a.left t.left from
    ⟨a.hom, fun u hu ↦ Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r hu))⟩)
    (Category.comp_id _)
  let g : b ⟶ t := CostructuredArrow.homMk (show PresentationHom X b.left t.left from
    ⟨b.hom, fun u hu ↦ Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem s hu))⟩)
    (Category.comp_id _)
  exact ⟨t, f, g, inferInstanceAs (Mono (𝟙 i))⟩

/-- Paper: Complete III.4.2.4.1, p. 322. The comma categories for forgetting the finite
generators are filtered, using common enlargements at the target. -/
theorem presentationFiltered (i : SmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)) :
    IsFiltered (CostructuredArrow (forgetPresentation X) i) := by
  obtain ⟨⟨j, G, hG⟩, e⟩ := exists_generators X i
  change j = i at e
  subst j
  refine { nonempty := ⟨atTarget X G hG⟩, cocone_objs := ?_, cocone_maps := ?_ }
  · intro a b
    obtain ⟨t, f, g, _⟩ := compareAtTarget X G hG a b
    exact ⟨t, f, g, trivial⟩
  · intro a b f g
    obtain ⟨t, j, _, hj⟩ := compareAtTarget X G hG b b
    refine ⟨t, j, CostructuredArrow.hom_ext _ _ ?_⟩
    apply PresentationHom.ext
    change (forgetPresentation X).map f.left ≫ (forgetPresentation X).map j.left =
      (forgetPresentation X).map g.left ≫ (forgetPresentation X).map j.left
    apply (cancel_mono t.hom).mp
    rw [Category.assoc, Category.assoc, j.w]
    exact f.w.trans g.w.symm

instance instPresentationInitial : (forgetPresentation X).Initial where
  out i := by
    have := presentationFiltered X i
    exact IsFiltered.isConnected _

end
end Masullo.ADIII.DeformationPresentations
