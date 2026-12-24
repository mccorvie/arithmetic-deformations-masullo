module
public import Masullo.PartIII.Chapter4.CompletedDeformation_Presentations
public import Masullo.PartIII.Chapter4.CompletedDeformation_DerivedLimits
public import Mathlib.Algebra.Homology.Functor
import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public section
noncomputable section
namespace Masullo.ADIII.DeformationDescent
open NumberField CategoryTheory Limits Opposite AlgebraicGeometry
open DeformationPresentations DeformationDerivedLimits Masullo.Foundations.ChartSite
attribute [local instance] HasDerivedCategory.standard
section
variable {H : Type} [Field H] [NumberField H]
variable (X : (smoothBSchemes H).FullSubcategory) (Λ : Type) [CommRing Λ]
local notation "Y" => X.obj.left

/-- Restriction from the full small étale site to the affine étale basis. -/
@[expose] def affineRestriction :
    Sheaf (Y).smallEtaleTopology (ModuleCat.{0} Λ) ⥤ ((Y).AffineEtaleᵒᵖ ⥤ ModuleCat.{0} Λ) :=
  sheafToPresheaf (Y).smallEtaleTopology (ModuleCat.{0} Λ) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Scheme.AffineEtale.Spec Y).op

/-- Restriction of an affine diagram along the projection forgetting generators, through
the small model of affine étale charts. -/
@[expose] def presentationWhisker :
    ((Y).AffineEtaleᵒᵖ ⥤ ModuleCat.{0} Λ) ⥤ (Presentation X ⥤ ModuleCat.{0} Λ) :=
  (Functor.whiskeringLeft _ _ _).obj (affineModel X) ⋙
    (Functor.whiskeringLeft _ _ _).obj (forgetPresentation X)

instance instAffineRestrictionAdditive : (affineRestriction X Λ).Additive :=
  ⟨by intros; rfl⟩
instance instPresentationWhiskerAdditive : (presentationWhisker X Λ).Additive :=
  ⟨by intros; rfl⟩

private instance instAffineRestrictionInjective : (affineRestriction X Λ).PreservesInjectiveObjects where
  injective_obj {F} hF := by
    let e := Scheme.AffineEtale.sheafEquiv Y (ModuleCat.{0} Λ)
    exact (sheafificationAdjunction (Scheme.AffineEtale.topology Y) _).map_injective _
      (e.inverse.injective_obj_of_injective hF)

private instance instPresentationWhiskerInjective : (presentationWhisker X Λ).PreservesInjectiveObjects := by
  have : (affineModel X).IsEquivalence :=
    inferInstanceAs ((equivSmallModel.{0} (Y).AffineEtaleᵒᵖ).inverse.IsEquivalence)
  have : ((Functor.whiskeringLeft _ _ (ModuleCat.{0} Λ)).obj (forgetPresentation X)).PreservesInjectiveObjects :=
    filtered_restriction_injective (forgetPresentation X) (presentationFiltered X)
  exact inferInstanceAs (((Functor.whiskeringLeft _ _ (ModuleCat.{0} Λ)).obj (affineModel X) ⋙
    (Functor.whiskeringLeft _ _ (ModuleCat.{0} Λ)).obj (forgetPresentation X)).PreservesInjectiveObjects)

private instance instPresentationWhiskerHomology : (presentationWhisker X Λ).PreservesHomology := by
  let W := presentationWhisker X Λ
  have : PreservesFiniteLimits W := inferInstanceAs (PreservesFiniteLimits
    ((Functor.whiskeringLeft _ _ (ModuleCat.{0} Λ)).obj (affineModel X) ⋙
    (Functor.whiskeringLeft _ _ (ModuleCat.{0} Λ)).obj (forgetPresentation X)))
  have : PreservesFiniteColimits W := inferInstanceAs (PreservesFiniteColimits
    ((Functor.whiskeringLeft _ _ (ModuleCat.{0} Λ)).obj (affineModel X) ⋙
    (Functor.whiskeringLeft _ _ (ModuleCat.{0} Λ)).obj (forgetPresentation X)))
  exact Functor.preservesHomologyOfExact W

private def presentationRestriction :
    Sheaf (Y).smallEtaleTopology (ModuleCat.{0} Λ) ⥤ (Presentation X ⥤ ModuleCat.{0} Λ) :=
  affineRestriction X Λ ⋙ presentationWhisker X Λ

private instance instPresentationRestrictionInjective :
    (presentationRestriction X Λ).PreservesInjectiveObjects :=
  inferInstanceAs ((affineRestriction X Λ ⋙ presentationWhisker X Λ).PreservesInjectiveObjects)
private instance instPresentationRestrictionAdditive : (presentationRestriction X Λ).Additive :=
  ⟨by intros; rfl⟩

private def wholeEtale : (Y).Etale := Scheme.Etale.mk (𝟙 Y)

private def wholeEtaleTerminal : IsTerminal (C := (Y).Etale) (wholeEtale X) := by
  let hom (U : (Y).Etale) : U ⟶ wholeEtale X := MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial
  refine IsTerminal.ofUniqueHom hom ?_
  intro U f
  apply (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective
  exact (Category.comp_id f.left).symm.trans f.w

/-- Sections at the identity object of the small étale site. -/
@[expose] def etaleSections : Sheaf (Y).smallEtaleTopology (ModuleCat.{0} Λ) ⥤ ModuleCat.{0} Λ :=
  sheafToPresheaf (Y).smallEtaleTopology (ModuleCat.{0} Λ) ⋙
    (evaluation _ _).obj (op (Scheme.Etale.mk (𝟙 (Y))))
instance instEtaleSectionsAdditive : (etaleSections X Λ).Additive := ⟨by intros; rfl⟩

private def presentationSectionsIso :
    presentationRestriction X Λ ⋙ lim ≅ etaleSections X Λ := by
  have : (affineModel X).IsEquivalence :=
    inferInstanceAs ((equivSmallModel.{0} (Y).AffineEtaleᵒᵖ).inverse.IsEquivalence)
  have : HasLimitsOfShape (Y).AffineEtaleᵒᵖ (ModuleCat.{0} Λ) :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  let W₀ := (Functor.whiskeringLeft _ _ (ModuleCat.{0} Λ)).obj (affineModel X)
  let e₀ := (denseSections_comparison (A := ModuleCat.{0} Λ) (Y).smallEtaleTopology (Scheme.AffineEtale.Spec Y)
    (wholeEtaleTerminal X)).some
  let e₁ := Functor.isoWhiskerLeft (affineRestriction X Λ)
    (Functor.isoWhiskerLeft W₀ (Functor.Initial.limIso (forgetPresentation X)))
  let e₂ := Functor.isoWhiskerLeft (affineRestriction X Λ) (Functor.Initial.limIso (affineModel X))
  exact e₁ ≪≫ e₂ ≪≫ e₀.symm

/-- Paper: Complete III.4.2.4.1, p. 322. A bounded-below complex of presentation diagrams
which maps by a quasi-isomorphism to the intrinsic chart complex computes étale hypercohomology
when the latter admits the objectwise quasi-isomorphic étale injective resolution. The restriction
of the resolution to presentations preserves injectives and computes the same ordinary sections. -/
theorem presentationLimit_of_resolution
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ)
    (C : (Y).AffineEtaleᵒᵖ ⥤ (smoothBAlgebras H).FullSubcategory)
    (I : CochainComplex (Sheaf (Y).smallEtaleTopology (ModuleCat.{0} Λ)) ℕ)
    (w : chartComplex C F ⟶ ((affineRestriction X Λ).mapHomologicalComplex (.up ℕ)).obj I)
    (hw : QuasiIso w) (hI : ∀ n, Injective (I.X n))
    (e : etaleHypercohomology X F = DerivedCategory.Q.obj
      ((((etaleSections X Λ).mapHomologicalComplex (.up ℕ)).obj I).extend ComplexShape.embeddingUpNat))
    (K : CochainComplex.Plus (Presentation X ⥤ ModuleCat.{0} Λ))
    (a : K.obj ⟶ (((presentationWhisker X Λ).mapHomologicalComplex (.up ℕ)).obj
      (chartComplex C F)).extend ComplexShape.embeddingUpNat) (ha : QuasiIso a) :
    Nonempty (DerivedCategory.Plus.ι.obj ((derivedLimit Λ (Presentation X)).obj (DerivedCategory.Plus.Q.obj K)) ≅
      etaleHypercohomology X F) := by
  let W := presentationWhisker X Λ
  let P := presentationRestriction X Λ
  let J := (P.mapHomologicalComplex (.up ℕ)).obj I
  let L : CochainComplex.Plus (Presentation X ⥤ ModuleCat.{0} Λ) :=
    ⟨J.extend ComplexShape.embeddingUpNat, 0, inferInstance⟩
  let b := HomologicalComplex.extendMap ((W.mapHomologicalComplex (.up ℕ)).map w) ComplexShape.embeddingUpNat
  have hb : QuasiIso b := (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr
    (HomologicalComplex.quasiIso_map_of_preservesHomology w W)
  let f : K ⟶ L := ObjectProperty.homMk (a ≫ b)
  have hf : QuasiIso f.hom := quasiIso_comp a b
  have (n : ℕ) : Injective (J.X n) := P.injective_obj_of_injective (hI n)
  have hL (n : ℤ) : Injective (L.obj.X n) := inferInstanceAs (Injective ((J.extend ComplexShape.embeddingUpNat).X n))
  obtain ⟨d⟩ := derived_from_resolution (lim : (Presentation X ⥤ ModuleCat.{0} Λ) ⥤ _) K L f hf hL
  let i := (lim : (Presentation X ⥤ ModuleCat.{0} Λ) ⥤ _).mapExtendIso J ComplexShape.embeddingUpNat
  let j := (NatIso.mapHomologicalComplex (presentationSectionsIso X Λ) (.up ℕ)).app I
  exact ⟨d ≪≫ DerivedCategory.Q.mapIso (i ≪≫ (ComplexShape.embeddingUpNat.extendFunctor _).mapIso j) ≪≫
    eqToIso e.symm⟩

end

open HomologicalComplex

section
variable {H : Type} [Field H] [NumberField H] (X : (smoothBSchemes H).FullSubcategory)

private theorem cancel_conjugation {C : Type*} [Category* C] {A A' B B' : C}
    (e : A' = A) (g : A ⟶ B) (h : B ⟶ B') :
    g ≫ h = eqToHom e.symm ≫ (eqToHom e ≫ g) ≫ h := by
  subst A'
  simp only [eqToHom_refl, Category.id_comp]

/-- The algebra diagram described by the affine chart objects and ring maps in the
étale hypercohomology specification is naturally isomorphic to the diagram of coordinate algebras. -/
theorem affineAlgebrasIso
    (C : X.obj.left.AffineEtaleᵒᵖ ⥤ (smoothBAlgebras H).FullSubcategory)
    (obj_eq : ∀ U : X.obj.left.AffineEtale,
      letI : Algebra (𝓞 H) U.left.unop :=
        (Scheme.Spec.preimage (U.hom ≫ X.obj.hom)).unop.hom.toAlgebra
      (C.obj (op U)).obj = CommAlgCat.of (𝓞 H) U.left.unop)
    (map_eq : ∀ {U V : X.obj.left.AffineEtaleᵒᵖ} (f : U ⟶ V),
      let G := forget₂ (CommAlgCat.{0} (𝓞 H)) CommRingCat
      G.map (C.map f).hom =
        eqToHom (congrArg G.obj (obj_eq U.unop)) ≫ f.unop.left.unop ≫
          eqToHom (congrArg G.obj (obj_eq V.unop)).symm) :
    Nonempty (affineAlgebras X ≅ C) := by
  let G := forget₂ (CommAlgCat.{0} (𝓞 H)) CommRingCat
  let e (U : X.obj.left.AffineEtaleᵒᵖ) : (affineAlgebras X).obj U ≅ C.obj U :=
    ObjectProperty.isoMk (smoothBAlgebras H) (eqToIso (obj_eq U.unop).symm)
  refine ⟨NatIso.ofComponents e ?_⟩
  intro U V f
  apply ObjectProperty.hom_ext
  apply G.map_injective
  change G.map ((affineAlgebras X).map f).hom ≫ G.map (e V).hom.hom =
    G.map (e U).hom.hom ≫ G.map (C.map f).hom
  have hu : G.map (e U).hom.hom = eqToHom (congrArg G.obj (obj_eq U.unop)).symm :=
    eqToHom_map G (obj_eq U.unop).symm
  have hv : G.map (e V).hom.hom = eqToHom (congrArg G.obj (obj_eq V.unop)).symm :=
    eqToHom_map G (obj_eq V.unop).symm
  rw [hu, hv, map_eq]
  change f.unop.left.unop ≫ _ = _
  exact cancel_conjugation (congrArg G.obj (obj_eq U.unop)) f.unop.left.unop
    (eqToHom (congrArg G.obj (obj_eq V.unop)).symm)

end

section
variable {C E : Type*} [Category* C] [Category* E] [HasZeroMorphisms E]
  {ι : Type*} {s : ComplexShape ι}

/-- Assemble a natural transformation of evaluated complexes into a map of complexes of functors. -/
def mapFromNatTrans {K L : HomologicalComplex (C ⥤ E) s}
    (u : K.asFunctor ⟶ L.asFunctor) : K ⟶ L where
  f n := {
    app := fun p ↦ (u.app p).f n
    naturality := fun {p q} f ↦ congrArg (fun k ↦ k.f n) (u.naturality f) }
  comm' i j h := by
    apply NatTrans.ext
    funext p
    exact (u.app p).comm i j

/-- Evaluating the assembled chain map recovers the component of the natural transformation. -/
theorem mapFromNatTrans_eval {K L : HomologicalComplex (C ⥤ E) s}
    (u : K.asFunctor ⟶ L.asFunctor) (p : C) :
    (((evaluation C E).obj p).mapHomologicalComplex s).map (mapFromNatTrans u) = u.app p := by rfl

end

end Masullo.ADIII.DeformationDescent
