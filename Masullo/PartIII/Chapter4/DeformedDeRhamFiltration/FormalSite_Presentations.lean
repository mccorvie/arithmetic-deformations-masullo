module

public import Masullo.PartIII.Chapter4.CompletedDeformation_Presentations
import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.FormalSite_Presentations_Imports

/-! Descent along the projection from finite presentations to affine étale charts
for the Adams comparison in Complete (III.4.2.4.4), pp. 322–323. -/

public section

noncomputable section

namespace Masullo.ADIII.DeformationPresentations

open NumberField CategoryTheory Limits Opposite AlgebraicGeometry
open DerivedCategory DeformationDerivedLimits
attribute [local instance] HasDerivedCategory.standard

section RightKan

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [EnoughInjectives A] [EnoughInjectives B]

-- Compute the derived right adjoint on D using the two resolutions
-- D ⟶ J and D ⟶ W Z ⟶ W I. The unit identifies T (W I) with I.
private theorem descendResolution (W : A ⥤ B) [W.Additive] [W.Full] [W.Faithful]
    [W.PreservesInjectiveObjects] [W.PreservesHomology] (T : B ⥤ A) [T.Additive] (adj : W ⊣ T)
    {J D : CochainComplex B ℕ} {Z : CochainComplex A ℕ}
    (a : D ⟶ J) (b : D ⟶ (W.mapHomologicalComplex (.up ℕ)).obj Z)
    (ha : QuasiIso a) (hb : QuasiIso b) (hJ : ∀ n, Injective (J.X n)) :
    Nonempty (Q.obj (((T.mapHomologicalComplex (.up ℕ)).obj J).extend ComplexShape.embeddingUpNat)
      ≅ Q.obj (Z.extend ComplexShape.embeddingUpNat)) := by
  let j := ComplexShape.embeddingUpNat
  let K : CochainComplex.Plus B := ⟨D.extend j, 0, inferInstance⟩
  let M : CochainComplex.Plus B := ⟨J.extend j, 0, inferInstance⟩
  let u : K ⟶ M := ObjectProperty.homMk (HomologicalComplex.extendMap a j)
  have hu : QuasiIso u.hom := (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr ha
  have hM (n : ℤ) : Injective (M.obj.X n) :=
    inferInstanceAs (Injective ((J.extend ComplexShape.embeddingUpNat).X n))
  obtain ⟨e⟩ := derived_from_resolution T K M u hu hM
  let N : CochainComplex.Plus A := ⟨Z.extend j, 0, inferInstance⟩
  have : N.obj.IsStrictlyGE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE (Z.extend ComplexShape.embeddingUpNat) 0)
  obtain ⟨I, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective N 0
  let L := (InjectiveObject.ι A).mapCochainComplexPlus.obj I
  have hi' : QuasiIso i.hom := hi
  let V := W.mapHomologicalComplex (.up ℤ)
  let v : K ⟶ W.mapCochainComplexPlus.obj L := ObjectProperty.homMk
    (HomologicalComplex.extendMap b j ≫ (W.mapExtendIso Z j).inv ≫ V.map i.hom)
  have hb' : QuasiIso (HomologicalComplex.extendMap b j) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hb
  have hi'' : QuasiIso (V.map i.hom) := HomologicalComplex.quasiIso_map_of_preservesHomology i.hom W
  have hv : QuasiIso v.hom := quasiIso_comp _ _ (hφ := hb')
    (hφ' := quasiIso_comp (W.mapExtendIso Z j).inv _ (hφ' := hi''))
  have hL (n : ℤ) : Injective ((W.mapCochainComplexPlus.obj L).obj.X n) :=
    W.injective_obj_of_injective (inferInstanceAs (Injective ((InjectiveObject.ι A).obj (I.obj.X n))))
  obtain ⟨f⟩ := derived_from_resolution T K _ v hv hL
  have := adj.unit_isIso_of_L_fully_faithful
  let r := Functor.mapHomologicalComplexCompIso (asIso adj.unit).symm (.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso A (.up ℤ)
  have : IsIso (Q.map i.hom) := (isIso_Q_map_iff_quasiIso _ _).mpr hi'
  exact ⟨Q.mapIso (T.mapExtendIso J j).symm ≪≫ e.symm ≪≫ f ≪≫ Q.mapIso (r.app L.obj) ≪≫
    (asIso (Q.map i.hom)).symm⟩

end RightKan

section PresentationDescent

variable {H : Type} [Field H] [NumberField H] (X : (smoothBSchemes H).FullSubcategory)

private theorem chooseGenerators (i : SmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)) :
    ∃ U : Finset (affineObject X i).left.unop,
      letI : Algebra (𝓞 H) (affineObject X i).left.unop :=
        (Scheme.Spec.preimage ((affineObject X i).hom ≫ X.obj.hom)).unop.hom.toAlgebra
      Algebra.adjoin (𝓞 H) (U : Set (affineObject X i).left.unop) = ⊤ := by
  let R := (affineAlgebras X).obj ((affineModel X).obj i)
  have : Algebra.Smooth (𝓞 H) R.obj := R.property
  exact (Algebra.FiniteType.out : (⊤ : Subalgebra (𝓞 H) R.obj).FG)

private def basePresentation (i : SmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)) : Presentation X :=
  ⟨i, (chooseGenerators X i).choose, (chooseGenerators X i).choose_spec⟩

-- Pull back p's generators and adjoin q's. The two lifts suffice for
-- naturality without a functorial choice of generators.
private theorem commonPresentation (p q : Presentation X) (f : p.i ⟶ q.i) :
    ∃ (t : Presentation X) (a : p ⟶ t) (b : q ⟶ t), a.base = f ≫ b.base ∧ IsIso b.base := by
  classical
  let : Algebra (𝓞 H) (affineObject X q.i).left.unop :=
    (Scheme.Spec.preimage ((affineObject X q.i).hom ≫ X.obj.hom)).unop.hom.toAlgebra
  let r := ((affineModel X).map f).unop.left.unop.hom
  let t : Presentation X := ⟨q.i, q.U ∪ p.U.image r, top_unique (q.gen.symm.trans_le
    (Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left)))⟩
  let a : p ⟶ t := ⟨f, fun _ hu ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem r hu)⟩
  let b : q ⟶ t := ⟨𝟙 _, fun u hu ↦ by
    rw [(affineModel X).map_id]
    exact Finset.mem_union_left _ hu⟩
  exact ⟨t, a, b, (Category.comp_id f).symm, inferInstanceAs (IsIso (𝟙 q.i))⟩

private theorem presentationSquare {A : Type*} [Category* A]
    {F G : SmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ) ⥤ A}
    (α : forgetPresentation X ⋙ F ⟶ forgetPresentation X ⋙ G)
    (p q : Presentation X) (f : p.i ⟶ q.i) :
    F.map f ≫ α.app q = α.app p ≫ G.map f := by
  obtain ⟨t, a, b, ha, hb⟩ := commonPresentation X p q f
  have h (u v : Presentation X) (g : u ⟶ v) :
      F.map g.base ≫ α.app v = α.app u ≫ G.map g.base := α.naturality g
  apply (cancel_mono (G.map b.base)).mp
  erw [Category.assoc, ← h q t b, ← Category.assoc, ← F.map_comp, ← ha, h p t a,
    ha, G.map_comp, Category.assoc]
  rfl

private def presentationFullyFaithful (A : Type*) [Category* A] :
    ((Functor.whiskeringLeft _ _ A).obj (forgetPresentation X)).FullyFaithful where
  preimage α :=
    { app := fun i ↦ α.app (basePresentation X i)
      naturality := fun i j f ↦ presentationSquare X α (basePresentation X i)
        (basePresentation X j) f }
  map_preimage {F G} α := by
    apply NatTrans.ext
    funext p
    have h : F.map (𝟙 p.i) ≫ α.app p = α.app (basePresentation X p.i) ≫ G.map (𝟙 p.i) :=
      presentationSquare X α (basePresentation X p.i) p (𝟙 p.i)
    erw [F.map_id, G.map_id, Category.id_comp, Category.comp_id] at h
    exact h.symm
  preimage_map _ := rfl

private theorem presentationLan_exact (A : Type 1) [CommRing A] :
    PreservesFiniteLimits ((forgetPresentation X).lan (H := ModuleCat.{1} A)) := by
  let F := forgetPresentation X
  have : AB5OfSize.{0,0} (ModuleCat.{1} A) := AB5OfSize_of_univLE.{0,0,1,1} _
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation _ J
  intro i
  have : IsFiltered (CostructuredArrow F i) := presentationFiltered X i
  exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColimit (ModuleCat.{1} A) F i).symm

/-- The derived right Kan extension of a complex on the category of presentations
recovers an affine complex if its restriction is quasi-isomorphic to the given
complex. This computes the extension directly on a resolution by injective diagrams. -/
theorem descendPresentations (A : Type 1) [CommRing A]
    (T : (Presentation X ⥤ ModuleCat.{1} A) ⥤ (X.obj.left.AffineEtaleᵒᵖ ⥤ ModuleCat.{1} A))
    [T.Additive]
    {J D : CochainComplex (Presentation X ⥤ ModuleCat.{1} A) ℕ}
    {Z : CochainComplex (X.obj.left.AffineEtaleᵒᵖ ⥤ ModuleCat.{1} A) ℕ} :
    let W := (Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj (forgetPresentation X ⋙ affineModel X)
    (W ⊣ T) → ∀ (a : D ⟶ J) (b : D ⟶ (W.mapHomologicalComplex (.up ℕ)).obj Z),
    QuasiIso a → QuasiIso b → (∀ n, Injective (J.X n)) →
    Nonempty (Q.obj (((T.mapHomologicalComplex (.up ℕ)).obj J).extend ComplexShape.embeddingUpNat)
      ≅ Q.obj (Z.extend ComplexShape.embeddingUpNat)) := by
  intro W h
  let E := (equivSmallModel.{0} (X.obj.left.AffineEtaleᵒᵖ)).congrLeft (E := ModuleCat.{1} A)
  let U := (Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj (forgetPresentation X)
  let L := (forgetPresentation X).lan (H := ModuleCat.{1} A)
  have : U.Full := (presentationFullyFaithful X _).full
  have : U.Faithful := (presentationFullyFaithful X _).faithful
  have : PreservesFiniteLimits L := presentationLan_exact X A
  let adj : L ⋙ E.inverse ⊣ E.functor ⋙ U :=
    ((forgetPresentation X).lanAdjunction _).comp E.symm.toAdjunction
  have : W.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  have : W.Full := inferInstanceAs (E.functor ⋙ U).Full
  have : W.Faithful := inferInstanceAs (E.functor ⋙ U).Faithful
  have : W.Additive := Functor.additive_of_preserves_binary_products W
  have : W.PreservesHomology := Functor.preservesHomologyOfExact W
  have : EnoughInjectives (X.obj.left.AffineEtaleᵒᵖ ⥤ ModuleCat.{1} A) :=
    Masullo.ADIV.CoefficientReduction.enoughDiagrams
  have : EnoughInjectives (Presentation X ⥤ ModuleCat.{1} A) :=
    Masullo.ADIV.CoefficientReduction.enoughDiagrams
  exact descendResolution W T h

end PresentationDescent

end Masullo.ADIII.DeformationPresentations
