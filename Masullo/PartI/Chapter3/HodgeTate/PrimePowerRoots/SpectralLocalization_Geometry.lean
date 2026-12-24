module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization_Model
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.Spectral_Models
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization_Geometry_Imports

/-! # Open diagrams of the localized model

Complete Proposition I.3.1.4.2, p. 81. Restrict the comparison of affine
complexes as a diagram. Compute the scalar cone on a finite family by
sheaf gluing before applying the flat localization.
-/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction

open CategoryTheory Limits HomologicalComplex DerivedCategory AlgebraicGeometry Opposite
open Masullo.ADII.Affine Masullo.Complete.Globalisation Masullo.Complete.UncompletedCrystalline
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open Masullo.ADIV.Interpolation.HodgeTateSpectral

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "Sp" => smoothSpec.rightOp
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "CxH" => CochainComplex ModH ℤ
local notation "upN" => ComplexShape.embeddingUpNat
local notation "nerve" => (Original.ordinary ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH)

open Augmented

namespace LocalizationModel

attribute [local instance] SmoothSite.sheafifyEt

local notation "BigEt" => (Functor.restrictedTopology Descent.smoothSchemes.ι Scheme.etaleTopology)
local notation "Zar" => (Functor.restrictedTopology Descent.smoothSchemes.ι Scheme.zariskiTopology)

section Sections

variable (Y : SmSch)
local notation "V" => (openIndex Y ⋙ (Functor.op (openChart Y)))

private theorem terms_injective (I : Sheaf BigEt ModH) (hi : Injective I) :
    Injective (openRings Y ⋙ Sp ⋙ I.obj) := by
  obtain ⟨hs, he⟩ := SmoothSite.site.2.2.restrict I hi Y
  have : HasSheafify (Scheme.AffineEtale.topology Y.obj) ModH :=
    hasSheafifyEssentiallySmallSite.{0} _ _
  exact open_etale_injective Y _ ((sheafificationAdjunction _ ModH).map_injective ⟨_, hs⟩ he)

private theorem pre_lift {A B : Type} [SmallCategory A] [SmallCategory B]
    {F : A ⥤ ModH} (c : Cone F) (r : B ⥤ A)
    (h : IsIso (limit.lift _ c)) (hp : IsIso (limit.pre F r)) :
    IsIso (limit.lift _ (c.whisker r)) := by
  have he : limit.lift _ (c.whisker r) = limit.lift _ c ≫ limit.pre F r := by
    apply limit.hom_ext
    intro i
    rw [Category.assoc, limit.pre_π, limit.lift_π, limit.lift_π]
    rfl
  rw [he]
  infer_instance

variable {P : Type} [Preorder P] (r : P ⥤ (↥Y.obj.affineOpens)ᵒᵈ)

private theorem terms_limit
    (hf : ∀ x : Y.obj, IsFiltered {i : P // x ∈ (OrderDual.ofDual (r.obj i)).val})
    (I : Sheaf BigEt ModH) (hi : Injective I) :
    Nonempty (IsLimit ((ChartResolution.charts Y I.obj).whisker (r ⋙ V))) := by
  let J : Sheaf Zar ModH := ⟨I.obj, I.property.of_le SmoothSite.Zariski.le_etale⟩
  let c := (ChartResolution.charts Y I.obj).whisker (openChart Y).op
  have hc : IsIso (limit.lift _ c) := SmoothSite.on_sections Y J
  have : (openIndex Y).IsEquivalence := index_equivalence Y
  have ho := pre_lift c (openIndex Y) hc (by infer_instance)
  obtain ⟨hs, _⟩ := SmoothSite.site.2.2.restrict I hi Y
  have ht := pre_lift (c.whisker (openIndex Y)) r ho
    (ChartCover.pre_sheaf r (openIndex Y) (open_filtered Y) hf _ hs)
  exact (limit.isLimit (r ⋙ openRings Y ⋙ Sp ⋙ I.obj)).nonempty_isLimit_iff_isIso_lift.mpr ht

end Sections

variable (M : LocalizationModel) (p : Nat.Primes) (n : ℕ) [NeZero n]
local notation "O" => localCycl p n
local notation "ext" => ModuleCat.extendScalars (localPoint p n)
local notation "extZ" => Functor.mapHomologicalComplex (ModuleCat.extendScalars (localPoint p n))
  (ComplexShape.up ℤ)
local notation "extN" => Functor.mapHomologicalComplex (ModuleCat.extendScalars (localPoint p n))
  (ComplexShape.up ℕ)

section Affines

variable {I : Type} [SmallCategory I]
attribute [local instance] diagram_injectives

/-- Regular replacement lowers the uniform bound by at most one.
Termwise extension of scalars then preserves that bound. -/
public theorem fibre_bound (F : I ⥤ CxH)
    (hb : ∃ b : ℤ, ∀ j < b, ∀ i, IsZero ((F.obj i).X j)) :
    CochainComplex.plus _ (transpose.obj (F ⋙ strictFibre p n)) := by
  obtain ⟨b, h⟩ := hb
  have : (ext).Additive := (ModuleCat.extendRestrictScalarsAdj.{0} (localPoint p n)).left_adjoint_additive
  exact map_bound ext (bounded (F ⋙ RegularModel.resolve Habiro) (b - 1)
    (fun i => RegularModel.bounded Habiro _ b (fun j hj => h j hj i)))

/-- A uniform lower bound for any diagram of values of the model. -/
public theorem model_bound (u : I ⥤ SmSchᵒᵖ) :
    CochainComplex.plus _ (transpose.obj (u ⋙ M.model p n)) :=
  fibre_bound p n (u ⋙ M.et.val) (M.et.bounded.imp fun _ h j hj i => h j hj (u.obj i))

private def extended {R : Type} [CommRing R] (K : I ⥤ CochainComplex (ModuleCat.{0} R) ℕ) :
    ((diagramComplex K).extend upN).asFunctor ≅ K ⋙ (upN).extendFunctor (ModuleCat.{0} R) :=
  NatIso.ofComponents
    (fun t => (mapHomologicalComplexExtendIso ((evaluation I (ModuleCat.{0} R)).obj t)
      (diagramComplex K) upN).symm)
    (fun {i _} a => mapHomologicalComplexExtendIso_inv_naturality_functor
      ((evaluation I (ModuleCat.{0} R)).obj i) (diagramComplex K) ((evaluation I _).map a) upN)

private def extend_iso (u : I ⥤ Sm) :
    transpose.obj (u ⋙ nerve ⋙ extZ) ≅ (diagramComplex (u ⋙ Original.ordinary ⋙ extN)).extend upN := by
  have : (ext).Additive := (ModuleCat.extendRestrictScalarsAdj.{0} (localPoint p n)).left_adjoint_additive
  let e : u ⋙ nerve ⋙ extZ ≅ (u ⋙ Original.ordinary ⋙ extN) ⋙ (upN).extendFunctor (ModuleCat.{0} O) :=
    NatIso.ofComponents
      (fun i => (mapHomologicalComplexExtendIso ext ((u ⋙ Original.ordinary).obj i) upN).symm)
      (fun f => mapHomologicalComplexExtendIso_inv_naturality ext _ ((u ⋙ Original.ordinary).map f) upN)
  exact transpose.mapIso (e ≪≫ (extended _).symm)

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Compare over an arbitrary
diagram of affine rings, before deriving sections. Both legs of the
comparison are natural transformations of complexes. -/
public def affineIso (hn : n = p.val) (u : I ⥤ Sm) :
    Plus.Q.obj ⟨transpose.obj (u ⋙ Sp ⋙ M.model p n), M.model_bound p n (u ⋙ Sp)⟩ ≅
      diagramPlus (u ⋙ Original.ordinary ⋙ extN) := by
  let v := Functor.whiskerLeft u (Functor.whiskerRight M.unit (strictFibre p n))
  let a := Functor.whiskerLeft (u ⋙ nerve)
    (Functor.whiskerRight (RegularModel.projection Habiro) extZ)
  have hv := vertices v (fun i => M.unit_quasiIso p n hn (u.obj i))
  have h : 1 < n := hn ▸ p.property.one_lt
  have ha := vertices a (fun i => projection_quasiIso p n h _ (isIso_localComparison p n h (u.obj i)))
  let ea := asIso (Q.map (transpose.map a))
  let ev := asIso (Q.map (transpose.map v))
  exact Plus.ι.preimageIso (ev.symm ≪≫ ea ≪≫ Q.mapIso (extend_iso p n u))

end Affines

section Covers

variable (Y : SmSch)

/-- The augmentation by actual pullback along the affine open immersions. -/
@[expose] public def opens : Cone (openRings Y ⋙ Sp ⋙ M.model p n) :=
  (ChartResolution.charts Y (M.model p n)).whisker (openIndex Y ⋙ (openChart Y).op)

variable {P : Type} [Preorder P] [Fintype P] (r : P ⥤ (↥Y.obj.affineOpens)ᵒᵈ)

/-- Compute the augmentation on a finite family refining all overlaps.
The perfect cone has injective sheaf terms. Localization enters only
after restriction to the finite poset. -/
public theorem finite_descent (hn : 1 < n)
    (hf : ∀ x : Y.obj, IsFiltered {i : P // x ∈ (OrderDual.ofDual (r.obj i)).val})
    (hi : ∀ F : (↥Y.obj.affineOpens)ᵒᵈ ⥤ ModH, Injective F → Injective (r ⋙ F)) :
    Computes ((M.opens p n Y).whisker r) := by
  let t := algebraMap (Polynomial ℤ) Habiro (cycl n)
  let c := (ChartResolution.charts Y M.et.val).whisker (r ⋙ openIndex Y ⋙ (openChart Y).op)
  obtain ⟨b,h⟩ := M.et.bounded
  let w := r ⋙ openRings Y ⋙ Sp
  apply strictFibre_descent p n hn c b (fun i j hj => h j hj (w.obj i))
  apply of_limit
  · apply bounded _ (b-1)
    intro i j hj
    exact (CochainComplex.mappingCone.isZero_X_iff _ j).mpr
      ⟨h _ (by omega) (w.obj i), h _ (by omega) (w.obj i)⟩
  · intro j
    obtain ⟨hs,hinj⟩ := ChartResolution.scalarCone_terms M.et t j
    exact hi _ (terms_injective Y ⟨_,hs⟩ hinj)
  · refine HomologicalComplex.isLimitOfEval _ _ (fun j => ?_)
    let he := ChartResolution.scalarCone_terms M.et t j
    exact (terms_limit Y r hf ⟨_,he.choose⟩ he.choose_spec).some

end Covers
end LocalizationModel
end Masullo.ADII.Hab.PrimePower.SpectralConstruction
