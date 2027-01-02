module

public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Etale

/-!
# The map from the Zariski cohomology to the étale cohomology

Complete, Part II, Corollary II.1.4.1.3, p. 147, for the map (II.2.3.1.2), p. 164. This module gives
the map `zarToEtOf` for a general diagram `F` of cosimplicial modules on the presentations of `X`.
For the completed levels of Chapter 2 it is `zarToEt` (`zarToEt_eq`), and it is natural in `F`
(`zarToEtOf_change`).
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

/-! ### The map from the Zariski cohomology -/

section Zariski

attribute [local instance] zariskiToEtale_isContinuous

/-- Restriction of global sections on the affine étale site of `X` to the affine opens. -/
@[expose] def openSections : globalSections A (Scheme.AffineEtale.topology X) ⟶
    etaleToZariski A X ⋙ zariskiGlobalSections (A := A) (X := X) :=
  Functor.whiskerLeft (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A))
    (limitRestriction (V := ModuleCat.{u} A) (zariskiToEtale X).op)

variable (F) in
/-- Paper: Complete Equation (II.2.3.1.2), p. 164, for a general diagram `F`. The map from the
Zariski sheafification of the affine complex to the restriction of its étale sheafification, given
by the unit of étale sheafification. -/
@[expose] def zariskiToSheaf : zariskiSheafComplexOf f F ⟶
    (etaleToZariski A X).mapCochainComplexPlus.obj (etaleSheafComplexOf f F) :=
  (presheafToSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
    (ModuleCat.{u} A)).mapCochainComplexPlus.map
      (((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj
        (zariskiToEtale X).op).mapCochainComplexPlus.map (affineToEtaleSheaf f F)) ≫
    (sheafificationAdjunction (Scheme.AffineZariskiSite.grothendieckTopology X)
      (ModuleCat.{u} A)).counit.mapCochainComplexPlus.app
        ((etaleToZariski A X).mapCochainComplexPlus.obj (etaleSheafComplexOf f F))

private theorem paste_counit {V W : Type*} [Category* V] [Category* W] (S : V ⥤ W)
    {a a' b b' : V} {m : a ⟶ b} {m' : a' ⟶ b'} {p : a ⟶ a'} {q : b ⟶ b'} {c c' : W}
    (e : S.obj b ⟶ c) (e' : S.obj b' ⟶ c') {t : c ⟶ c'} (h : p ≫ m' = m ≫ q)
    (h' : e ≫ t = S.map q ≫ e') : (S.map m ≫ e) ≫ t = S.map p ≫ S.map m' ≫ e' := by
  rw [Category.assoc, h', ← S.map_comp_assoc, ← S.map_comp_assoc, h]

private theorem paste_counit_one {V W : Type*} [Category* V] [Category* W] (S : V ⥤ W)
    {a b b' : V} {m : a ⟶ b} {q : b ⟶ b'} {c c' : W}
    (e : S.obj b ⟶ c) (e' : S.obj b' ⟶ c') {t : c ⟶ c'}
    (h' : e ≫ t = S.map q ≫ e') : S.map (m ≫ q) ≫ e' = (S.map m ≫ e) ≫ t := by
  rw [Category.assoc, h', S.map_comp_assoc]

/-- The maps `zariskiToSheaf` are natural in the diagram `F`. -/
theorem zariskiToSheaf_change (η : F ≅ F') :
    zariskiToSheaf f F ≫ (etaleToZariski A X).mapCochainComplexPlus.map
        (etaleSheafComplexIso f η).hom =
      (zariskiSheafComplexIso f η).hom ≫ zariskiToSheaf f F' :=
  paste_counit ((((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj
      (zariskiToEtale X).op).mapCochainComplexPlus ⋙
        (presheafToSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
          (ModuleCat.{u} A)).mapCochainComplexPlus)) _ _ (affineToEtaleSheaf_change f η).symm
    ((sheafificationAdjunction (Scheme.AffineZariskiSite.grothendieckTopology X)
      (ModuleCat.{u} A)).counit.mapCochainComplexPlus.naturality
        ((etaleToZariski A X).mapCochainComplexPlus.map (etaleSheafComplexIso f η).hom)).symm

variable (F) in
/-- Paper: Complete Equation (II.2.3.1.2), p. 164, for a general diagram `F`. Restriction of the
étale cohomology to the affine opens of `X`. For the completed levels it is `etaleToOpens`. -/
@[expose] def openRestriction := modelRestriction
  (globalSections A (Scheme.AffineEtale.topology X)) (etaleToZariski A X)
  (zariskiGlobalSections (A := A) (X := X)) openSections (etaleSheafComplexOf f F)

/-- For the completed levels of Chapter 2 the restriction is `etaleToOpens`. -/
theorem openRestriction_eq (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice) :
    openRestriction f (completedLevels f N k) = etaleToOpens f N k := by rfl

/-- Restriction to the affine opens is an isomorphism for every diagram isomorphic to one for which
it is an isomorphism. -/
theorem openRestriction_isIso (η : F ≅ F') (h : IsIso (openRestriction f F')) :
    IsIso (openRestriction f F) :=
  modelRestriction_isIso _ _ _ _ (etaleSheafComplexIso f η).hom (Iso.isIso_hom _) h

variable (F) in
/-- Paper: Complete Equation (II.2.3.1.2), p. 164, for a general diagram `F`. The map
`RΓ(X_Zar, 𝒞^Zar) → RΓ(X_ét, 𝒞)` given by the unit of étale sheafification. -/
@[expose] def zarToEtOf (h : IsIso (openRestriction f F)) :
    zariskiCohomologyOf f F ⟶ etaleCohomologyOf f F :=
  modelComparison _ _ _ openSections (zariskiToSheaf f F) h

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the map (II.2.3.1.2), p. 164. The map from the
Zariski to the étale cohomology is natural in the diagram `F`. -/
theorem zarToEtOf_change (η : F ≅ F') (h : IsIso (openRestriction f F))
    (h' : IsIso (openRestriction f F')) :
    zarToEtOf f F h ≫ (etaleCohomologyIso f η).hom =
      (zariskiCohomologyIso f η).hom ≫ zarToEtOf f F' h' :=
  modelComparison_natural _ _ _ _ _ _ h h' _ _ (zariskiToSheaf_change f η)

/-- Paper: Complete Equation (II.2.3.1.2), p. 164. For the completed levels of Chapter 2 the map is
`zarToEt`. -/
theorem zarToEt_eq (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice) :
    zarToEt f N k = zarToEtOf f (completedLevels f N k) (etaleToOpens_isIso f N k) := by
  have h : zariskiToDerivedSections f (completedLevels f N k) =
      zariskiToSheaf f (completedLevels f N k) ≫ (etaleToZariski A X).mapCochainComplexPlus.map
        (toInjectiveModel (etaleSheafComplex f N k)) :=
    paste_counit_one ((((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj
      (zariskiToEtale X).op).mapCochainComplexPlus ⋙
        (presheafToSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
          (ModuleCat.{u} A)).mapCochainComplexPlus)) _ _
      ((sheafificationAdjunction (Scheme.AffineZariskiSite.grothendieckTopology X)
        (ModuleCat.{u} A)).counit.mapCochainComplexPlus.naturality
          ((etaleToZariski A X).mapCochainComplexPlus.map
            (toInjectiveModel (etaleSheafComplex f N k)))).symm
  exact congrArg (fun z =>
    (zariskiGlobalSections (A := A) (X := X)).rightDerivedFunctorPlus.map (Q.map z) ≫
      @inv _ _ _ _ (etaleToOpens f N k) (etaleToOpens_isIso f N k)) h

end Zariski

end Masullo.PartII.Chapter2.ChangeOfEnvelope
