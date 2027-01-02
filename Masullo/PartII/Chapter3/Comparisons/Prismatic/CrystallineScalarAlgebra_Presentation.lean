module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineScalarAlgebra

/-!
# Comparison with the two presentations of the marked fibre

Paper: Complete Theorem II.3.8.2.1, p. 208. Transport the existing row and
section comparisons to totals and algebra limits. For the resolution model
the criterion for agreement uses only the transpose on sections.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineScalarAlgebra

open CategoryTheory AlgebraicGeometry TauCeti
open Masullo.ADIV.SmallModel Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.Interpolation.HodgeTateSpectral
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.SectionLimit Masullo.Complete.EInfinity.AlgebraTotalization
open CochainComplex.DerivedExtensionScalars
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open CrystallineTower.Marked CrystallineCoefficientAlgebras MarkedDescent
open Masullo.Foundations.PrismaticSite Prismatic
open CrystallineTower.Marked.MarkedFamily
attribute [local instance] HasDerivedCategory.standard

section Diagram
variable {I : Type} [SmallCategory I] {B : Type} [CommRing B] (H : Ideal B)
  (D : I ⥤ CommAlgCat.{0} B)

local notation "S" => B ⧸ H
local notation "q" => Ideal.Quotient.mk H
local notation "F" => cartierFibre H

/-- Transport the existing raised fibre isomorphism to the two totals. -/
@[expose] def fibreTotal (h : Fibre.Regular H (D ⋙ forgetMod B)) :
    (totalDerivedExtensionScalars.{0,0,1} q).functor.obj
        ((raise B).obj ((smallTotal B).obj (strings D))) ≅
      (raise S).obj ((smallTotal S).obj (strings (D ⋙ F))) :=
  (totalDerivedExtensionScalars.{0,0,1} q).functor.mapIso (roosTotal D).symm ≪≫
    Fibre.fibreReductionIso H D h ≪≫ roosTotal (D ⋙ F)

/-- Naturality uses the actual maps of the raised rows. -/
theorem fibreTotal_natural {D E : I ⥤ CommAlgCat.{0} B} (g : D ⟶ E)
    (h : Fibre.Regular H (D ⋙ forgetMod B)) (k : Fibre.Regular H (E ⋙ forgetMod B)) :
    (totalDerivedExtensionScalars.{0,0,1} q).functor.map
      ((raise B).map ((smallTotal B).map ((smallReplacement I B).map g))) ≫
        (fibreTotal H E k).hom =
    (fibreTotal H D h).hom ≫ (raise S).map
      ((smallTotal S).map ((smallReplacement I S).map (Functor.whiskerRight g (F)))) := by
  have a := (totalDerivedExtensionScalars.{0,0,1} q).functor.map_commSq
    (CommSq.mk (roosTotal_natural g)).vert_inv
  have b := CommSq.mk (Fibre.fibreReductionIso_natural H h k g)
  have d := CommSq.mk (roosTotal_natural (Functor.whiskerRight g (F)))
  exact (a.vert_comp (b.vert_comp d)).w

/-- The row presentation computes the class map exactly when the transported
isomorphism agrees with the transpose constructed on the algebra model. -/
theorem fibreTotal_adjoint_iff (h : Fibre.Regular H (D ⋙ forgetMod B)) :
    (totalDerivedExtensionScalars.{0,0,1} q).adjunction.homEquiv _ _ (fibreTotal H D h).hom =
      totalProjection H D ↔ (fibreTotal H D h).hom = (totalIso H D h).hom := by
  rw [← totalIso_adjoint H D h, Equiv.apply_eq_iff_eq]

/-- Removing the cochain identification leaves the original Roos presentation. -/
theorem roosTotal_hom :
    (roosTotal D).hom = (raise B).map (Fibre.roosIso (D ⋙ forgetMod B)).hom := by
  change (raise B).map ((Fibre.roosIso (D ⋙ forgetMod B)).hom ≫
    DerivedCategory.Q.map ((ComplexShape.embeddingUpNat.extendFunctor _).map (𝟙 _))) = _
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The cochain and row descriptions agree for every choice of resolution. -/
theorem roosTotal_sections (K : InjectiveResolution (D ⋙ forgetMod B)) :
    (roosTotal D).hom ≫ (totalSections D K).hom =
      (raise B).map (Fibre.resolution K).hom := by
  rw [roosTotal_hom]
  let i := Fibre.roosIso (D ⋙ forgetMod B)
  exact ((raise B).map_comp i.hom (i.inv ≫ (Fibre.resolution K).hom)).symm.trans
    (congrArg (raise B).map (i.hom_inv_id_assoc _))

end Diagram

section Transport
variable {C E : Type*} [Category* C] [Category* E] {P : C ⥤ E} {U : E ⥤ C}

private theorem via (a : P ⊣ U) {X Y : C} {Z : E} (i : X ≅ Y)
    (f : P.obj X ⟶ Z) (g : P.obj Y ⟶ Z) (v : Y ⟶ U.obj Z)
    (h : a.homEquiv _ _ f = i.hom ≫ v) :
    P.map i.hom ≫ g = f ↔ a.homEquiv _ _ g = v := by
  rw [← (a.homEquiv _ _).injective.eq_iff, a.homEquiv_naturality_left, h, cancel_epi]

private theorem align {X Y : C} {Z W : E} (i : X ≅ Y) (j : Z ≅ W) (g : P.obj X ⟶ W) :
    P.map i.hom ≫ (P.map i.inv ≫ g ≫ j.inv) ≫ j.hom = g := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← P.map_comp_assoc,
    Iso.hom_inv_id, P.map_id, Category.id_comp]

private theorem cancelModels (P : C ⥤ E) {X Y Z : C} {A B T : E} (r : X ≅ Y)
    (i : Z ≅ Y) (j : A ≅ B) (f : P.obj Y ⟶ B) (g : B ⟶ T) :
    P.map (r.hom ≫ i.inv) ≫ (P.map i.hom ≫ f ≫ j.inv) ≫ j.hom ≫ g =
      P.map r.hom ≫ f ≫ g := by
  rw [P.map_comp, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← P.map_comp_assoc i.inv i.hom, Iso.inv_hom_id, P.map_id, Category.id_comp]

end Transport

section Marked

variable {A : Type} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes} [Fact p.val.Prime]
  {N : Normalization G} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  [Smooth f] (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "q" => Ideal.Quotient.mk IB
local notation "π₀" => crystallineProjection p N
local notation "UB" => algebraToDerived (CommRingCat.of B)
local notation "US" => algebraToDerived (CommRingCat.of S)

/-- The underlying comparison of the two algebra limits in the presentation
specified by the existing marked sections isomorphism. -/
@[expose] def sectionsTensor (K : InjectiveResolution M.fibreModules) :
    (ext π₀).obj ((raise B).obj ((UB).obj (.mk (integralAlgebra M)))) ≅
      (raise S).obj ((US).obj (.mk (markedAlgebra M))) :=
  (ext π₀).mapIso (integralRow M).symm ≪≫ Fibre.sectionsIso M K ≪≫
    (markedUnderlying M K).symm

/-- The section presentation recovers the named isomorphism exactly. -/
theorem sectionsTensor_fac (K : InjectiveResolution M.fibreModules) :
    (ext π₀).map (integralRow M).hom ≫ (sectionsTensor M K).hom ≫
      (markedUnderlying M K).hom = (Fibre.sectionsIso M K).hom :=
  align (P := ext π₀) (integralRow M) (markedUnderlying M K) _

/-- The associated projection, including the quotient ring map. -/
theorem sectionsTensor_adjoint (K : InjectiveResolution M.fibreModules) :
    (extAdj π₀).homEquiv _ _ (Fibre.sectionsIso M K).hom =
      (integralRow M).hom ≫ (extAdj π₀).homEquiv _ _ (sectionsTensor M K).hom ≫
        (ModuleCat.restrictScalars.{1} q).mapDerivedCategory.map (markedUnderlying M K).hom := by
  erw [← sectionsTensor_fac M K, (extAdj π₀).homEquiv_naturality_left (integralRow M).hom,
    (extAdj π₀).homEquiv_naturality_right (sectionsTensor M K).hom]
  rfl

/-- This presentation is compatible with arbitrary lifts, in particular
those over label-preserving changes. -/
theorem sectionsTensor_natural {M P : MarkedFamily p N f}
    {K : InjectiveResolution M.fibreModules} {L : InjectiveResolution P.fibreModules}
    (a : M.algebras ⟶ P.algebras) (x : InjectiveResolution.Hom K L (fibreModuleMap a)) :
    (ext π₀).map (underlyingMap a) ≫ (sectionsTensor P L).hom =
      (sectionsTensor M K).hom ≫ underlyingMap (fibreMap a) := by
  have b := (ext π₀).map_commSq (CommSq.mk (integralRow_natural a)).vert_inv
  have d := CommSq.mk (Fibre.sectionsIso_natural a x)
  have e := (CommSq.mk (markedUnderlying_natural a x)).vert_inv
  exact (b.vert_comp (d.vert_comp e)).w

/-- Compare on resolutions of both diagrams. The condition on the right is
the marked transpose calculation, with the explicit exchange of universes.
No choice of resolution of a restricted injective is needed. -/
theorem resolvedSections_iff (J : InjectiveResolution (M.algebras ⋙ forgetMod B))
    (K : InjectiveResolution M.fibreModules) :
    (ext π₀).map ((raise B).map (Fibre.Transpose.realize J)) ≫
        (Fibre.resolvedSectionsIso M J K).hom =
      (totalIso IB M.algebras (marked_kernel M)).hom ≫
        (raise S).map (Fibre.Transpose.realize K) ↔
    (extAdj π₀).homEquiv _ _ (Fibre.resolvedSectionsIso M J K).hom =
      (raise B).map (CrystallineTower.sectionMap q (Fibre.markedClass M) J K) ≫
        (Fibre.Transpose.exchange q).hom.app (diagramSections K) := by
  have hi := Fibre.Transpose.realize_isIso J
  exact via (extAdj π₀) ((raise B).mapIso (asIso (Fibre.Transpose.realize J)))
    _ _ _ (totalIso_resolved IB M.algebras (marked_kernel M) J K)

/-- Removing the algebra identifications gives the projection of the
strict model followed by the specified resolution comparison. -/
theorem markedSectionsIso_fac (K : InjectiveResolution M.fibreModules) :
    (markedSectionsIso M K).hom =
      (ext π₀).map (roosTotal M.algebras).hom ≫
        (totalIso IB M.algebras (marked_kernel M)).hom ≫ (totalSections M.fibre K).hom :=
  cancelModels (ext π₀) (roosTotal M.algebras) (underlying M.algebras)
    (underlying M.fibre) (totalIso IB M.algebras (marked_kernel M)).hom
    (totalSections M.fibre K).hom

/-- The only comparison needed before applying the resolution is the
projection on the raised row. The right side is independent of the resolution. -/
theorem markedReduction_iff (K : InjectiveResolution M.fibreModules) :
    (markedSectionsIso M K).hom =
      (Fibre.fibreReductionIso IB M.algebras (marked_kernel M)).hom ≫
        (raise S).map (Fibre.resolution K).hom ↔
    (extAdj π₀).homEquiv _ _ (Fibre.fibreReductionIso IB M.algebras (marked_kernel M)).hom =
      (roosTotal M.algebras).hom ≫ totalProjection IB M.algebras ≫
        (ModuleCat.restrictScalars.{1} q).mapDerivedCategory.map (roosTotal M.fibre).inv := by
  have h := fibreReduction_iff IB M.algebras (marked_kernel M)
  let j := roosTotal M.fibre
  have e : j.inv ≫ (raise S).map (Fibre.resolution K).hom = (totalSections M.fibre K).hom :=
    (Iso.inv_comp_eq j).mpr (roosTotal_sections M.fibre K).symm
  have t := (cancel_mono ((raise S).mapIso (Fibre.resolution K)).hom).trans h
  erw [Category.assoc, Category.assoc, e, ← markedSectionsIso_fac M K] at t
  exact t

end Marked

end Masullo.ADIV.PrimeComparison.CrystallineScalarAlgebra
