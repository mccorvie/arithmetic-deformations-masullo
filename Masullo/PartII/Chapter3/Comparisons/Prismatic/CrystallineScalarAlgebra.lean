module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineScalarAlgebra_Totals

/-!
# Scalar extension on the regular algebra models

Paper: Complete Theorems II.3.7.1.2 and II.3.8.2.1, pp. 202 and 208–209.
Take limits of discrete commutative algebras on both sides. The underlying
comparison is the transpose of the projection of the strict models.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineScalarAlgebra

open CategoryTheory AlgebraicGeometry TauCeti SSet SSet.HomotopyCategory
open Masullo.ADIV.SmallModel Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.Interpolation.HodgeTateSpectral
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.SectionLimit Masullo.Complete.EInfinity.AlgebraTotalization
open Masullo.Complete.EInfinity.DiscreteResolution
open CochainComplex.DerivedExtensionScalars
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open CrystallineTower.Marked CrystallineCoefficientAlgebras MarkedDescent
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard uliftCategory

section Transport

variable {C E : Type*} [Category* C] [Category* E] {P : C ⥤ E} {U : E ⥤ C}

private theorem transport (a : P ⊣ U) {X Y : C} {Z A : E} (i : X ⟶ Y) (j : Z ⟶ A)
    (f : P.obj Y ⟶ Z) (g : Y ⟶ U.obj Z) (h : a.homEquiv _ _ f = g) :
    a.homEquiv _ _ (P.map i ≫ f ≫ j) = i ≫ g ≫ U.map j := by
  rw [a.homEquiv_naturality_left, a.homEquiv_naturality_right, h]

private theorem compare (a : P ⊣ U) {X Y : C} {Z A : E} (i : X ≅ Y) (j : Z ≅ A)
    (f : P.obj Y ⟶ Z) (g : Y ⟶ U.obj Z) (h : a.homEquiv _ _ f = g)
    (k : P.obj X ⟶ A) :
    P.map i.hom ≫ f ≫ j.hom = k ↔ a.homEquiv _ _ k = i.hom ≫ g ≫ U.map j.hom := by
  rw [← transport a i.hom j.hom f g h, Equiv.apply_eq_iff_eq, eq_comm]

end Transport

section Algebras
variable {I : Type} [SmallCategory I] {B : Type} [CommRing B] (H : Ideal B)
  (D : I ⥤ CommAlgCat.{0} B)

local notation "S" => B ⧸ H
local notation "q" => Ideal.Quotient.mk H
local notation "F" => cartierFibre H
local notation:max "U" R:arg => algebraToDerived (CommRingCat.of R)
local notation:max "A" X:arg => HomotopyCategory.mk (derivedAlgebra (strings X))

/-- Both endpoints are limits of discrete algebras, over the respective bases. -/
theorem algebra_limits :
    (∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶
        (TotalLoc.derivedAlgebras (CommRingCat.of B)).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram (CommRingCat.of B) (strings D) ∧
        IsLimitCone c ∧ apex c = derivedAlgebra (strings D)) ∧
    (∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶
        (TotalLoc.derivedAlgebras (CommRingCat.of S)).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram (CommRingCat.of S) (strings (D ⋙ F)) ∧
        IsLimitCone c ∧ apex c = derivedAlgebra (strings (D ⋙ F))) :=
  ⟨derivedAlgebra_isLimit _, derivedAlgebra_isLimit _⟩

/-- The underlying module of a string algebra in the raised universe. -/
@[expose] def underlying :
    (raise B).obj ((U B).obj (A D)) ≅ (raise B).obj ((smallTotal B).obj (strings D)) :=
  (raise B).mapIso (derivedUnderlying (strings D))

/-- The underlying module map induced by the algebra edge on strings. -/
@[expose] def underlyingMap {D E : I ⥤ CommAlgCat.{0} B} (g : D ⟶ E) :
    (raise B).obj ((U B).obj (A D)) ⟶ (raise B).obj ((U B).obj (A E)) :=
  (raise B).map ((U B).map (homMk (derivedMap ((smallReplacement I B).map g))))

/-- Compatibility of the algebra edge with the underlying total. -/
theorem underlying_natural {D E : I ⥤ CommAlgCat.{0} B} (g : D ⟶ E) :
    underlyingMap g ≫ (underlying E).hom =
      (underlying D).hom ≫ (raise B).map ((smallTotal B).map ((smallReplacement I B).map g)) :=
  ((raise B).map_commSq (CommSq.mk (derivedUnderlying_natural ((smallReplacement I B).map g)))).w

/-- The projection of the underlying objects of the two algebra limits. -/
@[expose] def algebraProjection :
    (raise B).obj ((U B).obj (A D)) ⟶
      (ModuleCat.restrictScalars.{1} q).mapDerivedCategory.obj
        ((raise S).obj ((U S).obj (A (D ⋙ F)))) :=
  (underlying D).hom ≫ totalProjection H D ≫
    (ModuleCat.restrictScalars.{1} q).mapDerivedCategory.map (underlying (D ⋙ F)).inv

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. On these models scalar extension
of the algebra has underlying object the derived scalar extension. -/
@[expose] def algebraIso (h : Fibre.Regular H (D ⋙ forgetMod B)) :
    (totalDerivedExtensionScalars.{0,0,1} q).functor.obj ((raise B).obj ((U B).obj (A D))) ≅
      (raise S).obj ((U S).obj (A (D ⋙ F))) :=
  (totalDerivedExtensionScalars.{0,0,1} q).functor.mapIso (underlying D) ≪≫
    totalIso H D h ≪≫ (underlying (D ⋙ F)).symm

/-- The adjoint of the underlying comparison is the class projection. -/
theorem algebraIso_adjoint (h : Fibre.Regular H (D ⋙ forgetMod B)) :
    (totalDerivedExtensionScalars.{0,0,1} q).adjunction.homEquiv _ _ (algebraIso H D h).hom =
      algebraProjection H D :=
  transport (totalDerivedExtensionScalars.{0,0,1} q).adjunction (underlying D).hom
    (underlying (D ⋙ F)).inv _ _ (totalIso_adjoint H D h)

/-- Naturality in the actual edges of the two derived algebra limits. -/
theorem algebraIso_natural {D E : I ⥤ CommAlgCat.{0} B} (g : D ⟶ E)
    (h : Fibre.Regular H (D ⋙ forgetMod B)) (k : Fibre.Regular H (E ⋙ forgetMod B)) :
    (totalDerivedExtensionScalars.{0,0,1} q).functor.map (underlyingMap g) ≫
        (algebraIso H E k).hom =
      (algebraIso H D h).hom ≫ underlyingMap (Functor.whiskerRight g (F)) := by
  have a := (totalDerivedExtensionScalars.{0,0,1} q).functor.map_commSq
    (CommSq.mk (underlying_natural g))
  have b := CommSq.mk (totalIso_natural H g h k)
  have d := (CommSq.mk (underlying_natural (Functor.whiskerRight g (F)))).vert_inv
  exact (a.vert_comp (b.vert_comp d)).w

/-- The Roos presentation of the total. The cochain comparison acts on all
maps of diagrams as well as on objects. -/
@[expose] def roosTotal :
    (raise B).obj (derivedRow (D ⋙ forgetMod B)) ≅
      (raise B).obj ((smallTotal B).obj (strings D)) :=
  (raise B).mapIso (Fibre.roosIso (D ⋙ forgetMod B) ≪≫
    DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso
      ((cochainsIso (I := I) (R := B)).symm.app D)))

/-- The diagram square for the Roos identification. -/
theorem roosTotal_natural {D E : I ⥤ CommAlgCat.{0} B} (g : D ⟶ E) :
    (raise B).map ((Fibre.row I B).map (Functor.whiskerRight g (forgetMod B))) ≫
      (roosTotal E).hom =
    (roosTotal D).hom ≫ (raise B).map ((smallTotal B).map ((smallReplacement I B).map g)) := by
  have a := CommSq.mk (Fibre.roosIso_natural (Functor.whiskerRight g (forgetMod B)))
  have b := (ComplexShape.embeddingUpNat.extendFunctor _).map_commSq
    (CommSq.mk ((cochainsIso (I := I) (R := B)).inv.naturality g))
  exact ((raise B).map_commSq (a.vert_comp (DerivedCategory.Q.map_commSq b))).w

/-- Exact test for agreement with the raised row comparison. It suffices and
is necessary to identify its adjoint on the explicit Roos model. -/
theorem fibreReduction_iff (h : Fibre.Regular H (D ⋙ forgetMod B)) :
    (totalDerivedExtensionScalars.{0,0,1} q).functor.map (roosTotal D).hom ≫
      (totalIso H D h).hom ≫ (roosTotal (D ⋙ F)).inv = (Fibre.fibreReductionIso H D h).hom ↔
    (totalDerivedExtensionScalars.{0,0,1} q).adjunction.homEquiv _ _
        (Fibre.fibreReductionIso H D h).hom =
      (roosTotal D).hom ≫ totalProjection H D ≫
        (ModuleCat.restrictScalars.{1} q).mapDerivedCategory.map (roosTotal (D ⋙ F)).inv :=
  compare (totalDerivedExtensionScalars.{0,0,1} q).adjunction (roosTotal D)
    (roosTotal (D ⋙ F)).symm _ _ (totalIso_adjoint H D h) _

end Algebras

section Marked

open Masullo.Foundations.PrismaticSite Prismatic
open CrystallineTower.Finite CrystallineTower.Marked.MarkedFamily

variable {A : Type} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes} [Fact p.val.Prime]
  {N : Normalization G} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  [Smooth f] (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "q" => Ideal.Quotient.mk IB
local notation "π₀" => crystallineProjection p N
local notation "J" => DiagonalChart f × SimplexCategory
local notation "UB" => algebraToDerived (CommRingCat.of B)
local notation "US" => algebraToDerived (CommRingCat.of S)

/-- The integral algebra before reduction of the marked terms. -/
@[expose] def integralAlgebra : (TotalLoc.derivedAlgebras (CommRingCat.of B)).obj _⦋0⦌ :=
  derivedAlgebra (strings M.algebras)

/-- The target is the marked algebra of the coefficient comparison itself. -/
@[expose] def markedTensor :
    (ext π₀).obj ((raise B).obj ((UB).obj (.mk (integralAlgebra M)))) ≅
      (raise S).obj ((US).obj (.mk (markedAlgebra M))) :=
  algebraIso IB M.algebras (marked_kernel M)

/-- The adjunction uses the projection of bounded prisms with underlying
ring map the quotient projection, and the strict class map on strings. -/
theorem markedTensor_adjoint :
    (extAdj π₀).homEquiv _ _ (markedTensor M).hom = algebraProjection IB M.algebras :=
  algebraIso_adjoint IB M.algebras (marked_kernel M)

/-- Identify the integral row with the underlying integral algebra. -/
@[expose] def integralRow :
    (raise B).obj (derivedRow (M.algebras ⋙ forgetMod B)) ≅
      (raise B).obj ((UB).obj (.mk (integralAlgebra M))) :=
  roosTotal M.algebras ≪≫ (underlying M.algebras).symm

/-- The comparison from the integral row to any presentation of the marked sections. -/
@[expose] def markedSectionsIso (K : InjectiveResolution M.fibreModules) :
    (ext π₀).obj ((raise B).obj (derivedRow (M.algebras ⋙ forgetMod B))) ≅ M.sections K :=
  (ext π₀).mapIso (integralRow M) ≪≫ markedTensor M ≪≫ markedUnderlying M K

/-- The map out of the integral row is the class projection in this resolution. -/
theorem markedSectionsIso_adjoint (K : InjectiveResolution M.fibreModules) :
    (extAdj π₀).homEquiv _ _ (markedSectionsIso M K).hom =
      (integralRow M).hom ≫ algebraProjection IB M.algebras ≫
        (ModuleCat.restrictScalars.{1} q).mapDerivedCategory.map (markedUnderlying M K).hom :=
  transport (extAdj π₀) (integralRow M).hom (markedUnderlying M K).hom _ _
    (markedTensor_adjoint M)

/-- Agreement with the named fibre comparison for a given resolution is
equivalent to the indicated formula for its adjoint. -/
theorem sectionsIso_iff (K : InjectiveResolution M.fibreModules) :
    (markedSectionsIso M K).hom = (Fibre.sectionsIso M K).hom ↔
      (extAdj π₀).homEquiv _ _ (Fibre.sectionsIso M K).hom =
        (integralRow M).hom ≫ algebraProjection IB M.algebras ≫
          (ModuleCat.restrictScalars.{1} q).mapDerivedCategory.map (markedUnderlying M K).hom :=
  compare (extAdj π₀) (integralRow M) (markedUnderlying M K) _ _ (markedTensor_adjoint M) _

section Changes
variable {M} {P : MarkedFamily p N f} {K : InjectiveResolution M.fibreModules}
  {L : InjectiveResolution P.fibreModules}

/-- The comparison respects the actual map of marked algebra limits. -/
theorem markedTensor_natural (a : M.algebras ⟶ P.algebras) :
    (ext π₀).map (underlyingMap a) ≫ (markedTensor P).hom =
      (markedTensor M).hom ≫ underlyingMap (fibreMap a) :=
  algebraIso_natural IB a (marked_kernel M) (marked_kernel P)

/-- Underlying maps of the marked algebras act on sections by any lift. -/
theorem markedUnderlying_natural (a : M.algebras ⟶ P.algebras)
    (x : InjectiveResolution.Hom K L (fibreModuleMap a)) :
    underlyingMap (fibreMap a) ≫ (markedUnderlying P L).hom =
      (markedUnderlying M K).hom ≫ largeMap x :=
  ((CommSq.mk (underlying_natural (fibreMap a))).vert_comp
    (CommSq.mk (totalSections_natural (fibreMap a) x))).w

/-- Naturality of the integral presentation. -/
theorem integralRow_natural (a : M.algebras ⟶ P.algebras) :
    (raise B).map ((Fibre.row (J) B).map (Functor.whiskerRight a (forgetMod B))) ≫
        (integralRow P).hom = (integralRow M).hom ≫ underlyingMap a :=
  ((CommSq.mk (roosTotal_natural a)).vert_comp (CommSq.mk (underlying_natural a)).vert_inv).w

/-- Simultaneous naturality in the family and the choice of resolution. -/
theorem markedSectionsIso_natural (a : M.algebras ⟶ P.algebras)
    (x : InjectiveResolution.Hom K L (fibreModuleMap a)) :
    (ext π₀).map ((raise B).map ((Fibre.row (J) B).map
        (Functor.whiskerRight a (forgetMod B)))) ≫ (markedSectionsIso P L).hom =
      (markedSectionsIso M K).hom ≫ largeMap x :=
  (((ext π₀).map_commSq (CommSq.mk (integralRow_natural a))).vert_comp
    ((CommSq.mk (markedTensor_natural a)).vert_comp (CommSq.mk (markedUnderlying_natural a x)))).w

/-- All label-preserving arrows induce the prescribed change of row. -/
theorem markedSectionsIso_change (a : M.algebras ⟶ P.algebras) (ha : KeepsLabels a)
    (x : InjectiveResolution.Hom K L (fibreModuleMap a)) :
    (ext π₀).map ((raise B).map (Fibre.labelRow M P).hom) ≫ (markedSectionsIso P L).hom =
      (markedSectionsIso M K).hom ≫ largeMap x := by
  have e := M.keepsLabels_unique P ha (M.change_keepsLabels P)
  subst a
  exact markedSectionsIso_natural (M.change P) x

/-- A change of resolution alone leaves the comparison unchanged. -/
theorem markedSectionsIso_resolution {L : InjectiveResolution M.fibreModules}
    (x : InjectiveResolution.Hom K L (𝟙 M.fibreModules)) :
    (markedSectionsIso M K).hom ≫ largeMap x = (markedSectionsIso M L).hom := by
  have w : fibreModuleMap (M := M) (𝟙 M.algebras) = 𝟙 M.fibreModules := by
    unfold fibreModuleMap MarkedFamily.fibreMap
    erw [Functor.whiskerRight_id, Functor.whiskerRight_id]
    rfl
  have h := markedSectionsIso_natural (M := M) (P := M) (K := K) (L := L)
    (𝟙 M.algebras)
  rw [w] at h
  erw [Functor.whiskerRight_id, (Fibre.row (J) B).map_id, (raise B).map_id,
    (ext π₀).map_id, Category.id_comp] at h
  exact (h x).symm

/-- Identification with the existing presentation propagates along all
changes of labels and resolutions. -/
theorem sectionsIso_change (a : M.algebras ⟶ P.algebras) (ha : KeepsLabels a)
    (x : InjectiveResolution.Hom K L (fibreModuleMap a))
    (h : (markedSectionsIso M K).hom = (Fibre.sectionsIso M K).hom) :
    (markedSectionsIso P L).hom = (Fibre.sectionsIso P L).hom := by
  have e := M.keepsLabels_unique P ha (M.change_keepsLabels P)
  subst a
  let u := (ext π₀).mapIso ((raise B).mapIso (Fibre.labelRow M P))
  apply (cancel_epi u.hom).mp
  exact (markedSectionsIso_change _ ha x).trans
    ((congrArg (· ≫ largeMap x) h).trans (Fibre.sectionsIso_change x).symm)

end Changes
end Marked

end Masullo.ADIV.PrimeComparison.CrystallineScalarAlgebra
