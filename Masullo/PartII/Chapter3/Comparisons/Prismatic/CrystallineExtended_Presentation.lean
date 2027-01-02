module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineExtended_Family
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineExtended_Raise

/-!
# Tensor on the family of regular cochain presentations

Paper: Complete II.3.8.2.1, p. 208. The underlying functors on regular
diagrams have a unique natural identification for which the algebra
comparison is adjoint to the prescribed projection on strings.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineExtended

open CategoryTheory HomologicalComplex SSet SSet.HomotopyCategory TauCeti
open Masullo.ADIV.SmallModel Masullo.Complete.EInfinity
open CAlgEndpoint DiscreteResolution AlgebraScalar SectionLimit AlgebraTotalization OperatorDescent
open CrystallineCoefficientAlgebras MarkedDescent CrystallineScalarAlgebra
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard uliftCategory modAdditive

variable {B : Type} [CommRing B] (H : Ideal B) (I : Type) [SmallCategory I]

local notation "S" => B ⧸ H
local notation "q" => Ideal.Quotient.mk H
local notation "ex" => extend (q)
open CochainComplex.DerivedExtensionScalars Masullo.ADIV.CompletedSupplements
local notation "T" => ObjectProperty.FullSubcategory (regular H I)
local notation "V" R:max => algebraToDerived (CommRingCat.of R) ⋙ raise R
local notation "funB" => TotalFamily.functor (totalAlgebras B)
local notation "funS" => TotalFamily.functor (totalAlgebras (S))
local notation "XB" => beforeStrings H I ⋙ diagram (funB)
local notation "XS" => afterStrings H I ⋙ diagram (funS)
local notation "extB" => mapHomotopyCategory (ex)

/-- The simultaneous comparison on the strict cochains. -/
@[expose] def strictTensor : (XB) ⋙ (V B) ⋙ (totalDerivedExtensionScalars.{0,0,1} q).functor ≅ (XS) ⋙ V (S) :=
  NatIso.ofComponents (fun t => algebraIso H t.obj t.property)
    (fun {t u} g => algebraIso_natural H g.hom t.property u.property)

/-- Read the extended functor in the given cochain presentations. This
natural isomorphism is defined after the coherent transformation of algebras. -/
@[expose] def presentation :
    (XB) ⋙ (V B) ⋙ (totalDerivedExtensionScalars.{0,0,1} q).functor ≅ ((XB) ⋙ extB) ⋙ V (S) :=
  strictTensor H I ≪≫ (Functor.isoWhiskerRight (familyIso H I) (V (S))).symm

/-- The comparison with the prescribed strict tensor is an equality of
natural transformations on the whole category of regular diagrams. -/
theorem presentation_comp :
    (presentation H I).hom ≫ Functor.whiskerRight (familyIso H I).hom (V (S)) =
      (strictTensor H I).hom := by
  let e := Functor.isoWhiskerRight (familyIso H I) (V (S))
  change ((strictTensor H I).hom ≫ e.inv) ≫ e.hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem presentation_adjoint (t : T) :
    (totalDerivedExtensionScalars.{0,0,1} q).adjunction.homEquiv _ _
        ((presentation H I).hom.app t ≫ (V (S)).map ((familyIso H I).hom.app t)) =
      algebraProjection H t.obj := by
  have h := NatTrans.congr_app (presentation_comp H I) t
  exact (congrArg ((totalDerivedExtensionScalars.{0,0,1} q).adjunction.homEquiv _ _) h).trans
    (algebraIso_adjoint H t.obj t.property)

/-- Uniqueness also among noninvertible transformations. -/
theorem presentation_unique
    (u : (XB) ⋙ (V B) ⋙ (totalDerivedExtensionScalars.{0,0,1} q).functor ⟶ ((XB) ⋙ extB) ⋙ V (S))
    (h : ∀ t, (totalDerivedExtensionScalars.{0,0,1} q).adjunction.homEquiv _ _
        (u.app t ≫ (V (S)).map ((familyIso H I).hom.app t)) = algebraProjection H t.obj) :
    u = (presentation H I).hom := by
  apply NatTrans.ext
  funext t
  apply (cancel_mono ((V (S)).map ((familyIso H I).hom.app t))).mp
  exact ((totalDerivedExtensionScalars.{0,0,1} q).adjunction.homEquiv _ _).injective
    ((h t).trans (presentation_adjoint H I t).symm)

/-- The independent tensor comparison from the K-flat module functor is
invertible here, by smallness of the strict model. -/
theorem tensor_regular (t : T) : IsIso ((tensor (q)).app ((XB).obj t)) :=
  tensor_isIso (q) _ (algebraIso H t.obj t.property)

end Masullo.ADIV.PrimeComparison.CrystallineExtended
