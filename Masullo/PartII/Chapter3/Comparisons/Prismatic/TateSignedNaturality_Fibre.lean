module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateFibreComparison

/-!
# Change of fractions on the projective class

Complete II.3.8.1.2, p. 207. Markings enter the reduction of Adams cohomology
once through the comparison and once through its inverse in the edge map.
Naturality of derived scalar extension cancels these two occurrences.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.PrimeComparison.Prismatic
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k l : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "π" => baseQuotient N p J
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "C" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "H" => adamsSecond N p J

open Masullo.ADIV.StringCobar Masullo.Foundations.PrismaticSite.HodgeTate
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

attribute [local instance] projectiveLine_smooth
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

local notation "ℙ" => projectiveLineMap (A ⧸ AllOrders.Prism.I G)
local notation "α" => adamsAlphaB ℙ N k p J
local notation "γ" => adamsAlphaB ℙ N l p J
section Reduction

private theorem extend_natural {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {X Y : DerivedCategory (ModuleCat.{u + 1} R)} (g : X ⟶ Y) (x : classModule X 2) :
    let E := totalDerivedExtensionScalars.{u, u, u + 1} f
    classExtend f (E.functor.obj X) 2 (x ≫ E.adjunction.unit.app X) ≫ E.functor.map g =
      classExtend f (E.functor.obj Y) 2 ((x ≫ g) ≫ E.adjunction.unit.app Y) := by
  intro E
  apply (classAlong_universal f 2).ext
  erw [Functor.map_comp, ← Category.assoc, classExtend_spec, classExtend_spec, Category.assoc,
    Category.assoc]
  exact congrArg (x ≫ ·) (E.adjunction.unit.naturality g).symm

/-- Paper: Complete II.3.8.1.2, p. 207. The Adams source is the very same
module for both markings. Postcomposition by the transition of marked
complexes carries its first representative to its second. -/
theorem adamsSecondMarked_fraction (y : H) :
    adamsSecondMarked N k p J y ≫ ((α).inv ≫ (γ).hom) = adamsSecondMarked N l p J y := by
  apply (classEquiv _ 2).injective
  erw [classEquiv_natural, adamsSecondMarked_spec, adamsSecondMarked_spec,
    ← ModuleCat.comp_apply, ← Functor.map_comp, Iso.hom_inv_id_assoc]

private theorem quotient_natural (y : H) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) 2).map
      ((totalDerivedExtensionScalars.{u, u, u + 1} π).functor.map ((α).inv ≫ (γ).hom))).hom
        (adamsClassReduction N k p J y) =
      adamsClassReduction N l p J y := by
  erw [adamsClassReduction_apply, adamsClassReduction_apply, ← classEquiv_natural]
  refine congrArg (classEquiv _ 2) ?_
  have h := extend_natural π ((α).inv ≫ (γ).hom) (adamsSecondMarked N k p J y)
  dsimp only at h
  erw [adamsSecondMarked_fraction] at h
  exact h

private theorem sections_natural :
    (totalDerivedExtensionScalars.{u, u, u + 1} π).functor.map ((α).inv ≫ (γ).hom) ≫
      (lineFibreSections N l p J).hom =
      (lineFibreSections N k p J).hom := by
  obtain ⟨_, hk⟩ := lineFibreSections_def N k p J
  obtain ⟨_, hl⟩ := lineFibreSections_def N l p J
  erw [hk, hl]
  erw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom,
    ← Category.assoc, ← Functor.map_comp, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

private theorem edge_natural :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) 2).map
      ((totalDerivedExtensionScalars.{u, u, u + 1} π).functor.map ((α).inv ≫ (γ).hom)) ≫
        (lineEdge N l p J (lineForms_zero N p J)).hom =
      (lineEdge N k p J (lineForms_zero N p J)).hom := by
  erw [lineEdge_def, lineEdge_def, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
    Functor.mapIso_hom, ← Category.assoc, ← Functor.map_comp, sections_natural]
  rfl

/-- Paper: Complete II.3.8.1.2, p. 207. A projective class gives the same
logarithmic conormal class with either convention for the fractions. -/
theorem fibreLog_class_fraction (y : H) :
    fibreLog N k p J (adamsClassReduction N k p J y) =
      fibreLog N l p J (adamsClassReduction N l p J y) := by
  erw [fibreLog_apply, fibreLog_apply, ← quotient_natural N k l, ← ModuleCat.comp_apply,
    edge_natural]
  rfl

end Reduction

section Classes

private theorem derived_class (hc : G.IsICrystalline) (c : C) (y : H) :
    letI := (π).toAlgebra
    adamsDerivedReduction N k p J hc (c ⊗ₜ[B] y) = c • adamsClassReduction N k p J y := by
  let _ := (π).toAlgebra
  obtain ⟨z, rfl⟩ := (inverseTateAdams N k p J hc).surjective y
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    erw [map_add, TensorProduct.tmul_add, map_add, map_add, smul_add, ha, hb]
  | tmul b x =>
    rw [adamsDerivedReduction_tmul, inverseTateAdams_tmul, map_smulₛₗ,
      adamsClassReduction_apply, toAdamsSecond_marked, smul_smul, mul_comm]

end Classes

/-- Paper: Complete II.3.8.1.2, p. 207. The composite through the actual derived
quotient and the logarithmic edge is independent of the marking on all tensors. -/
theorem fibreLog_fraction (hc : G.IsICrystalline) :
    (adamsDerivedReduction N k p J hc).trans (fibreLog N k p J) =
      (adamsDerivedReduction N l p J hc).trans (fibreLog N l p J) := by
  let _ := (π).toAlgebra
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    erw [map_add, map_add, ha, hb]
  | tmul c y =>
    have h (i : AllOrders.Choice) :
        fibreLog N i p J (adamsDerivedReduction N i p J hc (c ⊗ₜ[B] y)) =
          c • fibreLog N i p J (adamsClassReduction N i p J y) :=
      (congrArg (fibreLog N i p J) (derived_class N i p J hc c y)).trans (map_smul _ c _)
    exact (h k).trans ((congrArg (c • ·) (fibreLog_class_fraction N k l p J y)).trans (h l).symm)

/-- Paper: Complete II.3.8.1.2, p. 207. Change fractions on the completed
inverse Tate line by retaining the same class of the Adams projective line. -/
@[expose] def inverseFractionChange (hc : G.IsICrystalline) :
    extendLine B (inverseTateLine N k) ≃ₗ[B] extendLine B (inverseTateLine N l) :=
  (inverseTateAdams N k p J hc).trans (inverseTateAdams N l p J hc).symm

/-- The change of fractions preserves the actual completed projective class. -/
theorem inverseFractionChange_adams (hc : G.IsICrystalline) (z : extendLine B (inverseTateLine N k)) :
    inverseTateAdams N l p J hc (inverseFractionChange N k l p J hc z) =
      inverseTateAdams N k p J hc z :=
  (inverseTateAdams N l p J hc).apply_symm_apply _

end Masullo.ADIV.TateTwist
