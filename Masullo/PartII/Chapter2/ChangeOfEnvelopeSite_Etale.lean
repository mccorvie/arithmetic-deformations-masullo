module

public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Comparison
public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Models

/-!
# The étale and Zariski cohomologies and the map from the site

Complete, Part II, Corollary II.1.4.1.3, p. 147, for the constructions of §II.2.3.1, p. 164. The
étale and Zariski cohomologies `etaleCohomologyOf f F` and `zariskiCohomologyOf f F` are attached to
a diagram `F` of cosimplicial modules on the presentations of `X`. This module gives

* the isomorphisms `etaleCohomologyIso` and `zariskiCohomologyIso` for an isomorphism `F ≅ F'`;
* the map `limitToEt` for a general `F`, which for the completed levels of Chapter 2 is the map that
  defines `facToEt` (`facToEt_eq`), and its naturality in `F` (`limitToEt_change`).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations
open DerivedCategory.Plus (Q)

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  {F F' : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)}

/-! ### The complexes of sheaves -/

section Complexes

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the affine complex `R ↦ colim_V Tot(F_{U,V})`
of (II.2.3.1.1), p. 164. -/
@[expose] def affineComplexIso (η : F ≅ F') : affineComplexOf f F ≅ affineComplexOf f F' :=
  let L := Functor.mapHomologicalComplex
    (Functor.lan (Chart.toAffineEtale f) : (Chart f ⥤ ModuleCat.{u} A) ⥤ _) (ComplexShape.up ℕ)
  { hom := ObjectProperty.homMk
      (HomologicalComplex.extendMap (L.map (cochainsHom η.hom)) ComplexShape.embeddingUpNat)
    inv := ObjectProperty.homMk
      (HomologicalComplex.extendMap (L.map (cochainsHom η.inv)) ComplexShape.embeddingUpNat)
    hom_inv_id := ObjectProperty.hom_ext _ ((HomologicalComplex.extendMap_comp _ _ _).symm.trans
      ((congrArg (fun g => HomologicalComplex.extendMap g ComplexShape.embeddingUpNat)
        ((L.map_comp _ _).symm.trans ((congrArg L.map ((cochainsHom_comp _ _).symm.trans
          ((congrArg cochainsHom η.hom_inv_id).trans (cochainsHom_id F)))).trans
            (L.map_id _)))).trans (HomologicalComplex.extendMap_id _ _)))
    inv_hom_id := ObjectProperty.hom_ext _ ((HomologicalComplex.extendMap_comp _ _ _).symm.trans
      ((congrArg (fun g => HomologicalComplex.extendMap g ComplexShape.embeddingUpNat)
        ((L.map_comp _ _).symm.trans ((congrArg L.map ((cochainsHom_comp _ _).symm.trans
          ((congrArg cochainsHom η.inv_hom_id).trans (cochainsHom_id F')))).trans
            (L.map_id _)))).trans (HomologicalComplex.extendMap_id _ _))) }

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the complex `𝒞_{H_A}` of étale sheaves of
(II.2.3.1.1), p. 164. -/
@[expose] def etaleSheafComplexIso (η : F ≅ F') :
    etaleSheafComplexOf f F ≅ etaleSheafComplexOf f F' :=
  (presheafToSheaf (Scheme.AffineEtale.topology X)
    (ModuleCat.{u} A)).mapCochainComplexPlus.mapIso (affineComplexIso f η)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the étale cohomology `C_A^et(X)` of
(II.2.3.1.1), p. 164. -/
@[expose] def etaleCohomologyIso (η : F ≅ F') : etaleCohomologyOf f F ≅ etaleCohomologyOf f F' :=
  (derivedGlobalSections A (Scheme.AffineEtale.topology X)).mapIso
    (Q.mapIso (etaleSheafComplexIso f η))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the complex of Zariski sheaves of
(II.2.3.1.2), p. 164. -/
@[expose] def zariskiSheafComplexIso (η : F ≅ F') :
    zariskiSheafComplexOf f F ≅ zariskiSheafComplexOf f F' :=
  (presheafToSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
    (ModuleCat.{u} A)).mapCochainComplexPlus.mapIso
      (((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj
        (zariskiToEtale X).op).mapCochainComplexPlus.mapIso (affineComplexIso f η))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the Zariski cohomology `C_A^Zar(X)` of
(II.2.3.1.2), p. 164. -/
@[expose] def zariskiCohomologyIso (η : F ≅ F') :
    zariskiCohomologyOf f F ≅ zariskiCohomologyOf f F' :=
  (zariskiGlobalSections (A := A) (X := X)).rightDerivedFunctorPlus.mapIso
    (Q.mapIso (zariskiSheafComplexIso f η))

end Complexes

/-! ### The map from the derived limit over the presentations -/

section Etale

/-- Restriction of global sections on the affine étale site of `X` to the presentations. -/
@[expose] def presentationSections :
    globalSections A (Scheme.AffineEtale.topology X) ⟶
      (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A) ⋙
        restrictToPresentations f) ⋙ lim :=
  Functor.whiskerLeft (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A))
    (limitRestriction (V := ModuleCat.{u} A) (Chart.toAffineEtale f))

variable (F) in
/-- Paper: Complete §II.2.3.1, p. 164, for a general diagram `F`. The maps
`C_V(R) → C(R) → 𝒞(U)` from the complexes of the presentations to the sections of the étale
sheafification. -/
@[expose] def chartsToSheaf : cochainsPlus F ⟶
    (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A) ⋙
      restrictToPresentations f).mapCochainComplexPlus.obj (etaleSheafComplexOf f F) :=
  chartsToAffine f F ≫
    (restrictToPresentations f).mapCochainComplexPlus.map (affineToEtaleSheaf f F)

private theorem paste_extend {V : Type*} [Category* V] {X X' Y Y' Z Z' W W' : V} (x : X ≅ Y)
    (x' : X' ≅ Y') (z : Z ≅ W) (z' : Z' ≅ W') {m : Y ⟶ Y'} {a : Y ⟶ W} {a' : Y' ⟶ W'} {t : W ⟶ W'}
    (h : a ≫ t = m ≫ a') : (x.hom ≫ a ≫ z.inv) ≫ z.hom ≫ t ≫ z'.inv =
      (x.hom ≫ m ≫ x'.inv) ≫ x'.hom ≫ a' ≫ z'.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h]

/-- The maps from the presentations to the affine complex are natural in the diagram `F`. -/
theorem chartsToAffine_change (η : F ≅ F') :
    chartsToAffine f F ≫ (restrictToPresentations f).mapCochainComplexPlus.map
        (affineComplexIso f η).hom = (cochainsPlusIso η).hom ≫ chartsToAffine f F' := by
  let P := Chart.toAffineEtale f
  let L := (P.lan : (Chart f ⥤ ModuleCat.{u} A) ⥤ _)
  let N := ChartSite.normalizedCochains F
  let N' := ChartSite.normalizedCochains F'
  let m := cochainsHom η.hom
  let t := (L.mapHomologicalComplex (.up ℕ)).map m
  apply (CochainComplex.Plus.ι _).map_injective
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases h : 0 ≤ i
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨_, (Int.toNat_of_nonneg h).symm⟩
    refine NatTrans.ext (funext fun c => ?_)
    let x := N.extendXIso ComplexShape.embeddingUpNat (i := n) rfl
    let x' := N'.extendXIso ComplexShape.embeddingUpNat (i := n) rfl
    let z := ((L.mapHomologicalComplex (.up ℕ)).obj N).extendXIso ComplexShape.embeddingUpNat
      (i := n) rfl
    let z' := ((L.mapHomologicalComplex (.up ℕ)).obj N').extendXIso ComplexShape.embeddingUpNat
      (i := n) rfl
    have h₁ := NatTrans.congr_app (HomologicalComplex.extendMap_f t ComplexShape.embeddingUpNat
      (i := n) rfl) (op c.U)
    have h₂ := NatTrans.congr_app (HomologicalComplex.extendMap_f m ComplexShape.embeddingUpNat
      (i := n) rfl) c
    have h₃ : (chartToAffineNat F c).f n ≫ (t.f n).app (op c.U) =
        (m.f n).app c ≫ (chartToAffineNat F' c).f n :=
      (NatTrans.congr_app (P.lanUnit.naturality (m.f n)) c).symm
    exact (congrArg₂ (· ≫ ·) (chartsToAffine_app f F c n) h₁).trans
      ((paste_extend (x.app c) (x'.app c) (z.app (op c.U)) (z'.app (op c.U)) h₃).trans
        (congrArg₂ (· ≫ ·) h₂ (chartsToAffine_app f F' c n)).symm)
  · exact (N.isZero_extend_X ComplexShape.embeddingUpNat i
      (fun a => by simp only [ComplexShape.embeddingUpNat_f]; omega)).eq_of_src _ _

/-- The unit of étale sheafification is natural in the diagram `F`. -/
theorem affineToEtaleSheaf_change (η : F ≅ F') :
    affineToEtaleSheaf f F ≫ (sheafToPresheaf (Scheme.AffineEtale.topology X)
        (ModuleCat.{u} A)).mapCochainComplexPlus.map (etaleSheafComplexIso f η).hom =
      (affineComplexIso f η).hom ≫ affineToEtaleSheaf f F' :=
  ((sheafificationAdjunction (Scheme.AffineEtale.topology X)
    (ModuleCat.{u} A)).unit.mapCochainComplexPlus.naturality (affineComplexIso f η).hom).symm

/-- The maps `chartsToSheaf` are natural in the diagram `F`. -/
theorem chartsToSheaf_change (η : F ≅ F') :
    chartsToSheaf f F ≫ (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A) ⋙
        restrictToPresentations f).mapCochainComplexPlus.map (etaleSheafComplexIso f η).hom =
      (cochainsPlusIso η).hom ≫ chartsToSheaf f F' := by
  let P := (restrictToPresentations (A := A) f).mapCochainComplexPlus
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (chartsToAffine f F ≫ ·) ((P.map_comp _ _).symm.trans
    ((congrArg P.map (affineToEtaleSheaf_change f η)).trans (P.map_comp _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (chartsToAffine_change f η)).trans
    (Category.assoc _ _ _))

variable (F) in
/-- Paper: Complete §II.2.3.1, p. 164, for a general diagram `F`. Restriction of the étale
cohomology to the derived limit over the presentations. For the completed levels it is
`etaleToPresentations`. -/
@[expose] def presentationRestriction := modelRestriction
  (globalSections A (Scheme.AffineEtale.topology X))
  (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A) ⋙ restrictToPresentations f)
  lim (presentationSections f) (etaleSheafComplexOf f F)

/-- For the completed levels of Chapter 2 the restriction is `etaleToPresentations`. -/
theorem presentationRestriction_eq (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice) :
    presentationRestriction f (completedLevels f N k) = etaleToPresentations f N k := by rfl

variable (F) in
/-- Paper: Complete §II.2.3.1, p. 164, for a general diagram `F`. If restriction to the
presentations is an isomorphism, the map from the derived limit of the complexes of the
presentations to the étale cohomology. -/
@[expose] def limitToEt (h : IsIso (presentationRestriction f F)) :
    (derivedLimit A (Chart f)).obj (Q.obj (cochainsPlus F)) ⟶ etaleCohomologyOf f F :=
  modelComparison _ _ _ (presentationSections f) (chartsToSheaf f F) h

/-- Restriction to the presentations is an isomorphism for every diagram isomorphic to one for which
it is an isomorphism. -/
theorem presentationRestriction_isIso (η : F ≅ F') (h : IsIso (presentationRestriction f F')) :
    IsIso (presentationRestriction f F) :=
  modelRestriction_isIso _ _ _ _ (etaleSheafComplexIso f η).hom (Iso.isIso_hom _) h

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the maps of §II.2.3.1, p. 164. The map from
the derived limit over the presentations to the étale cohomology is natural in the diagram `F`. -/
theorem limitToEt_change (η : F ≅ F') (h : IsIso (presentationRestriction f F))
    (h' : IsIso (presentationRestriction f F')) :
    limitToEt f F h ≫ (etaleCohomologyIso f η).hom =
      (derivedLimit A (Chart f)).map (Q.map (cochainsPlusIso η).hom) ≫ limitToEt f F' h' :=
  modelComparison_natural _ _ _ _ _ _ h h' _ _ (chartsToSheaf_change f η)

/-- Paper: Complete §II.2.3.1, p. 164. The canonical map `C_A^fac(X) → C_A^et(X)` of Chapter 2 is
the comparison of Lemma II.2.1.2.1 followed by `limitToEt`. -/
theorem facToEt_eq [Smooth f] (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice) :
    facToEt f N k = ((comparison_natural N k).choose f).hom ≫
      limitToEt f (completedLevels f N k) (etaleToPresentations_isIso f N k) := by
  have h : chartsToDerivedSections f N k = chartsToSheaf f (completedLevels f N k) ≫
      (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A) ⋙
        restrictToPresentations f).mapCochainComplexPlus.map
          (toInjectiveModel (etaleSheafComplex f N k)) :=
    (congrArg (chartsToAffine f (completedLevels f N k) ≫ ·)
      ((restrictToPresentations f).mapCochainComplexPlus.map_comp _ _)).trans
        (Category.assoc _ _ _).symm
  exact congrArg (fun z => ((comparison_natural N k).choose f).hom ≫
    (derivedLimit A (Chart f)).map (Q.map z) ≫
      @inv _ _ _ _ (etaleToPresentations f N k) (etaleToPresentations_isIso f N k)) h

end Etale

end Masullo.PartII.Chapter2.ChangeOfEnvelope
