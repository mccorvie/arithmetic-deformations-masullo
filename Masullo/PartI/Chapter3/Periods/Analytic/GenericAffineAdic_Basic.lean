module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrincipalLocalization
public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyNoetherian
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing
import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Basic_Imports

/-!
# The adic generic fibre of a smooth affine chart

Complete (I.3.5.3.1), p. 102, and the affine cover in the proof of Theorem
I.3.5.3.2, p. 103. We use the sheaf theorem for strongly Noetherian Tate
rings. The comparison of Huber pairs on a principal open identifies the
actual restriction morphism, including its map on structure sheaves.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory TauCeti Huber ValuationSpectrum TopologicalSpace
open affineGeneric

local notation "SmoothZ" => smoothZ.FullSubcategory

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Model" A:max => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A)
local notation "Fibre" A:max => GenericRing p.val (Model A)

section Objects

variable (A : SmoothZ)

/-- Stable sheafiness of the generic coefficient ring. -/
theorem affinePair_stablySheafy : IsStablySheafyRing.{0, 0} (Fibre A) :=
  isStablySheafyRing_of_isStronglyNoetherian

/-- Every compatible presentation of the affine pair gives a sheaf. -/
theorem affinePair_sheafy : IsSheafyForEveryPresentation (affinePair c A).plus :=
  isSheafyForEveryPresentation_of_isStronglyNoetherian (affinePair c A).isRingOfIntegralElements

/-- Sheaf condition for the specific presentation by the completed model. -/
theorem affinePair_isSheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa (affinePair c A).plus))
      (affineStructurePresheaf c A) :=
  (affinePair_sheafy c A).isSheaf (chart c A).presentation (chart c A).le_plus

/-- Paper: Complete (I.3.5.3.1), p. 102. The adic generic fibre of the
p-completed scalar extension, using the integral closure of its model. -/
@[expose] def affineGeneric : AdicSpace.{0} :=
  AdicSpace.ofPair (affinePair c A) (affinePair_sheafy c A)

/-- The generic fibre is an affinoid adic space. -/
theorem affineGeneric_isAffinoid : PreAdicSpace.isAffinoid (affineGeneric c A).obj :=
  AdicSpace.isAffinoid_ofPair _ _

/-- All points of the generic fibre are analytic. -/
theorem affineGeneric_isAnalytic : (affineGeneric c A).IsAnalytic :=
  AdicSpace.IsAnalytic.ofPair _ _

/-- Strong Noetherianity gives a basis of strongly Noetherian Tate affinoids. -/
theorem affineGeneric_isLocallyNoetherianAnalytic :
    (affineGeneric c A).IsLocallyNoetherianAnalytic :=
  AdicSpace.IsLocallyNoetherianAnalytic.of_iso
    (AdicSpace.ofPairIsoOfPresentation (affinePair c A) (affinePair_sheafy c A)
      (chart c A).presentation (chart c A).le_plus)
    (.spa _ _ (affinePair c A).isRingOfIntegralElements.isPowerBounded_of_mem _)

/-- Local Noetherianity of the adic generic fibre. -/
theorem affineGeneric_isLocallyNoetherian : (affineGeneric c A).IsLocallyNoetherian :=
  (affineGeneric_isLocallyNoetherianAnalytic c A).isLocallyNoetherian

/-- The valuation underlying a point of the affine generic fibre. -/
def affineGenericPoints : (affineGeneric c A).obj ≃ₜ spa (affinePair c A).plus :=
  AdicSpace.ofPairHomeomorph _ _

end Objects

section Maps

variable {A B C : SmoothZ}

/-- The adic map induced by a homomorphism of smooth ℤ-algebras. -/
@[expose] def affineGenericMap (u : A ⟶ B) : affineGeneric c B ⟶ affineGeneric c A :=
  AdicSpace.comapOfPair (affinePair_sheafy c A) (affinePair_sheafy c B) (affineMap c u)

theorem affineGenericMap_id (A : SmoothZ) : affineGenericMap c (𝟙 A) = 𝟙 (affineGeneric c A) := by
  rw [affineGenericMap, affineMap_id, AdicSpace.comapOfPair_id]
  rfl

theorem affineGenericMap_comp (u : A ⟶ B) (v : B ⟶ C) :
    affineGenericMap c (u ≫ v) = affineGenericMap c v ≫ affineGenericMap c u := by
  rw [affineGenericMap, affineMap_comp, AdicSpace.comapOfPair_comp _ (affinePair_sheafy c B)]
  rfl

/-- Paper: Complete Theorems I.3.5.3.1–2, pp. 102–104. Contravariant
functoriality of the generic fibres on smooth affine charts. -/
@[expose] def genericAffineFunctor : SmoothZᵒᵖ ⥤ AdicSpace.{0} where
  obj A := affineGeneric c A.unop
  map u := affineGenericMap c u.unop
  map_id A := affineGenericMap_id c A.unop
  map_comp u v := affineGenericMap_comp c v.unop u.unop

theorem genericAffineFunctor_map (u : A ⟶ B) :
    (genericAffineFunctor c).map u.op = affineGenericMap c u := rfl

/-- On points the adic map pulls back valuations along the map of Tate rings. -/
theorem affineGenericMap_apply (u : A ⟶ B) (x : (affineGeneric c B).obj) :
    affineGenericPoints c A ((affineGenericMap c u).hom.base x) =
      (affineMap c u).spaComap (affineGenericPoints c B x) :=
  AdicSpace.ofPairHomeomorph_comapOfPair_apply _ _ _ x

end Maps

namespace affineGeneric

section Rational

variable {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsHuberRing D] (X : Chart D) (s : D)

private theorem one_span_open :
    IsOpen (Ideal.span (({1} : Finset D) : Set D) : Set D) := by
  simp only [Finset.coe_singleton, Ideal.span_singleton_one, Submodule.top_coe, isOpen_univ]

/-- Sheafiness passes to the rational localization adjoining 1/s. -/
theorem Chart.localized_sheafy (h : IsSheafyForEveryPresentation X.pair.plus) :
    IsSheafyForEveryPresentation (X.localizedPair s).plus :=
  isSheafyForEveryPresentation_rationalLocalizationPair X.presentation X.pair X.le_plus {1} s
    (Localization.Away s) (X.denominator s) one_span_open h

/-- Restriction to the rational locus where 1/s is integral is an open immersion. -/
theorem Chart.restrictMap_open (h : IsSheafyForEveryPresentation X.pair.plus) :
    PreAdicSpace.IsOpenImmersion
      (AdicSpace.comapOfPair h (X.localized_sheafy s h) (X.restrictMap s)).hom :=
  AdicSpace.isOpenImmersion_comapOfPair_toCompletionLocHom X.presentation X.pair X.le_plus {1} s
    (Localization.Away s) (X.denominator s) one_span_open h (X.localized_sheafy s h)

end Rational

section

private theorem open_iso_comp {X Y Z : AdicSpace.{0}} (e : X ≅ Y) (u : Y ⟶ Z)
    [PreAdicSpace.IsOpenImmersion u.hom] : PreAdicSpace.IsOpenImmersion (e.hom ≫ u).hom :=
  inferInstance

end

section Formal

variable (A : SmoothZ)

local notation "U" t:max => Chart.localizedPair (chart c A) (coefficient c A t)
local notation "hs" t:max =>
  Chart.localized_sheafy (chart c A) (coefficient c A t) (affinePair_sheafy c A)

/-- The adic morphism of a principal formal open for a function of the
completed model. The function need not descend to the original algebra. -/
@[expose] def principalAdicMap (s : Model A) : AdicSpace.ofPair (U s) (hs s) ⟶ affineGeneric c A :=
  AdicSpace.comapOfPair (affinePair_sheafy c A) (hs s) (principalMap c A s)

/-- A principal formal open gives an open immersion of adic spaces. -/
theorem isOpenImmersion_principalAdicMap (s : Model A) :
    PreAdicSpace.IsOpenImmersion (principalAdicMap c A s).hom :=
  (chart c A).restrictMap_open (coefficient c A s) (affinePair_sheafy c A)

/-- The image is the rational domain where the formal function has value one. -/
theorem range_principalAdicMap (s : Model A) :
    Set.range (principalAdicMap c A s).hom.base =
      affineGenericPoints c A ⁻¹' (principalDomain c A s : Set _) := by
  rw [← range_principalMap]
  have hw (y : (AdicSpace.ofPair (U s) (hs s)).obj) :
      affineGenericPoints c A ((principalAdicMap c A s).hom.base y) =
        (principalMap c A s).spaComap (AdicSpace.ofPairHomeomorph (U s) (hs s) y) :=
    AdicSpace.ofPairHomeomorph_comapOfPair_apply _ _ _ y
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (hw y).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨(AdicSpace.ofPairHomeomorph (U s) (hs s)).symm y, (affineGenericPoints c A).injective ?_⟩
    rw [hw, Homeomorph.apply_symm_apply]
    exact hy

end Formal

section Principal

variable (A : SmoothZ) (f : A.obj)

local notation "d" => coefficient c A (modelFunction c A f)
local notation "P" => Chart.localizedPair (chart c A) d
local notation "hs" => Chart.localized_sheafy (chart c A) d (affinePair_sheafy c A)

/-- The generic fibre of A[1/f] is isomorphic as an adic space to the
rational localization of the generic fibre of A. -/
def principalAdicIso :
    affineGeneric c (smoothAway A f) ≅ AdicSpace.ofPair P hs where
  hom := AdicSpace.comapOfPair hs (affinePair_sheafy c _) (fromPrincipal c A f)
  inv := AdicSpace.comapOfPair (affinePair_sheafy c _) hs (toPrincipal c A f)
  hom_inv_id := by
    refine (AdicSpace.comapOfPair_comp (affinePair_sheafy c _) hs (affinePair_sheafy c _)
      (toPrincipal c A f) (fromPrincipal c A f)).symm.trans ?_
    rw [fromPrincipal_toPrincipal, AdicSpace.comapOfPair_id]
    rfl
  inv_hom_id := by
    refine (AdicSpace.comapOfPair_comp hs (affinePair_sheafy c _) hs
      (fromPrincipal c A f) (toPrincipal c A f)).symm.trans ?_
    rw [toPrincipal_fromPrincipal, AdicSpace.comapOfPair_id]

/-- Under the comparison isomorphism the functorial map is rational restriction. -/
theorem principalAdicIso_hom_comp :
    (principalAdicIso c A f).hom ≫ principalAdicMap c A (modelFunction c A f) =
      affineGenericMap c (toAway A f) := by
  rw [principalAdicMap]
  refine (AdicSpace.comapOfPair_comp (affinePair_sheafy c A) hs (affinePair_sheafy c _)
    (principalMap c A (modelFunction c A f)) (fromPrincipal c A f)).symm.trans ?_
  rw [fromPrincipal_comp]
  rfl

/-- The principal localization map is an open immersion of adic spaces. -/
theorem isOpenImmersion_toAway :
    PreAdicSpace.IsOpenImmersion (affineGenericMap c (toAway A f)).hom := by
  have := isOpenImmersion_principalAdicMap c A (modelFunction c A f)
  rw [← principalAdicIso_hom_comp]
  exact open_iso_comp (principalAdicIso c A f) (principalAdicMap c A (modelFunction c A f))

/-- The exact image is the rational open |f| = 1. -/
theorem range_toAway :
    Set.range (affineGenericMap c (toAway A f)).hom.base =
      affineGenericPoints c A ⁻¹' (principalDomain c A (modelFunction c A f) : Set _) := by
  rw [← range_affineMap_toAway]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (affineGenericMap_apply c _ y).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨(affineGenericPoints c _).symm y, (affineGenericPoints c A).injective ?_⟩
    rw [affineGenericMap_apply, Homeomorph.apply_symm_apply]
    exact hy

end Principal

/-- A principal chart pulls back along an arbitrary map of affine charts. -/
theorem toAway_isPullback {A B : SmoothZ} (u : A ⟶ B) (f : A.obj) :
    IsPullback (affineGenericMap c (smoothAwayMap u f))
      (affineGenericMap c (toAway B (u.hom.hom f)))
      (affineGenericMap c (toAway A f)) (affineGenericMap c u) := by
  have := isOpenImmersion_toAway c A f
  have := isOpenImmersion_toAway c B (u.hom.hom f)
  apply AdicSpace.isPullback_of_isOpenImmersion
  · rw [← affineGenericMap_comp, ← affineGenericMap_comp, toAway_naturality]
  · rw [range_toAway, range_toAway, ← principalDomain_preimage c u f]
    intro x hx
    simp only [Set.mem_preimage] at hx
    rw [affineGenericMap_apply] at hx
    exact hx

end affineGeneric
end Masullo.Foundations.PrismaticSite
