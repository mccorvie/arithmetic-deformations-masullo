module

public import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
public import StacksFrontier.Homology.DerivedIndexing.Composite

/-!
# Collapse and the canonical map on coefficients

Complete II.3.8.1.2, p. 207. Compare the bounded below collapse used for
the projective line to the edge computed on injective resolutions.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits Stacks.DerivedIndexing
open Stacks.Cohomology Stacks.Cohomology.AffineComparison Stacks.Cohomology.RightDerivedEdge

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C] (L : C ⥤ C) (G : C ⥤ D) [L.Additive] [G.Additive]
  [L.PreservesInjectiveObjects]

private theorem collapse_iso (h : ∀ I : C, Injective I → G.rightAcyclic (L.obj I)) :
    DerivedPushforwardSections.compIso L G h = rightDerivedPlusCompIso L G := by
  apply Iso.ext
  rw [DerivedPushforwardSections.compIso_hom]
  rfl

private theorem collapse_plus (h : ∀ I : C, Injective I → G.rightAcyclic (L.obj I))
    (X : C) (hX : L.rightAcyclic X) (n : ℤ) :
    (rightDerivedPlusCollapseIso L G h X hX n).inv = (rightDerivedPlusEdge L G n).app X := by
  have hu : (rightDerivedFunctorPlusObjSingleIso L X hX).inv =
      (rightDerivedPlusUnitSingle L).app X := by
    simp only [rightDerivedFunctorPlusObjSingleIso, Iso.trans_inv, Iso.symm_inv,
      asIso_hom, CategoryTheory.Functor.mapIso_inv, Iso.app_inv, Category.assoc]
    rfl
  let H := DerivedCategory.Plus.homologyFunctor D n
  rw [rightDerivedPlusEdge_app, rightDerivedPlusCollapseIso, collapse_iso,
    CategoryTheory.Functor.mapIso_inv, Iso.trans_inv, H.map_comp,
    CategoryTheory.Functor.mapIso_inv, hu]
  rfl

/-- The edge is the inverse of the bounded below collapse. -/
theorem collapse_inv (h : ∀ I : C, Injective I → G.rightAcyclic (L.obj I))
    (X : C) (hX : L.rightAcyclic X) (n : ℕ) :
    (rightDerivedCollapseIso L G h X hX n).inv = (edge L G n).app X := by
  have he := edge_comp_rightDerivedIso L G n X
  simp only [rightDerivedCollapseIso, Iso.trans_inv, Iso.app_inv, Iso.symm_inv, Iso.app_hom,
    collapse_plus]
  rw [← he, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]


private theorem edge_map_aux (X : C) (n : ℕ)
    (f : X ⟶ L.obj X) (I : InjectiveResolution X)
    (φ : I.cocomplex ⟶ (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ L.map (I.ι.f 0)) :
    (G.rightDerived n).map f ≫ (edge L G n).app X =
      (I.isoRightDerivedObj G n).hom ≫
        HomologicalComplex.homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n ≫
        (I.isoRightDerivedObj (L ⋙ G) n).inv := by
  let J := injectiveResolution (L.obj X)
  let K := (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  have hk : ∀ i, Injective (K.X i) := injective_mapHomologicalComplex_obj L _ I.injective
  let d := InjectiveResolution.desc f J I
  have hd := InjectiveResolution.desc_commutes_zero f J I
  let g := Stacks.Cohomology.SpectralLimit.descToComplex J K hk (L.map (I.ι.f 0))
    (map_ι_f_zero_comp_d L I)
  have hg : J.ι.f 0 ≫ g.f 0 = L.map (I.ι.f 0) :=
    Stacks.Cohomology.SpectralLimit.ι_comp_descToComplex _ _ _ _ _
  have he : I.ι.f 0 ≫ (d ≫ g).f 0 = I.ι.f 0 ≫ φ.f 0 := by
    erw [HomologicalComplex.comp_f, ← Category.assoc (I.ι.f 0), hd, Category.assoc, hg, hφ]
  have hh := homologyMap_map_eq_of_aug G I hk (d ≫ g) φ he n
  let V := G.mapHomologicalComplex (ComplexShape.up ℕ)
  rw [edge_app_eq L G n I J g hg, ← hh, V.map_comp, HomologicalComplex.homologyMap_comp]
  erw [← Category.assoc ((G.rightDerived n).map f),
    InjectiveResolution.isoRightDerivedObj_hom_naturality f I J d hd G n,
    Category.assoc (I.isoRightDerivedObj G n).hom,
    Category.assoc (HomologicalComplex.homologyMap (V.map d) n)]
  rfl

/-- The coefficient map through the edge is derived from the
underlying natural transformation. -/
theorem edge_map (η : 𝟭 C ⟶ L) (X : C) (n : ℕ) :
    (G.rightDerived n).map (η.app X) ≫ (edge L G n).app X =
      (NatTrans.rightDerived (CategoryTheory.Functor.whiskerRight η G) n).app X := by
  let I := injectiveResolution X
  let f := (NatTrans.mapHomologicalComplex η (ComplexShape.up ℕ)).app I.cocomplex
  have he : I.ι.f 0 ≫ f.f 0 = η.app X ≫ L.map (I.ι.f 0) := η.naturality (I.ι.f 0)
  rw [edge_map_aux L G X n (η.app X) I f he, InjectiveResolution.rightDerived_app_eq _ I]
  rfl

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
