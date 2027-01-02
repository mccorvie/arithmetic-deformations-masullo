module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Structure
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Sheafify
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Restricting injective resolutions to affine crystalline windows
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits Crystalline Opposite AlgebraicGeometry AffineCris
open scoped TensorProduct

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}
variable {X : Scheme.{u}} {ι : Type u} {g : X ⟶ Spec (CommRingCat.of A)}
  {U : ι → X.Opens}

-- Extension by zero for a downward closed fully faithful functor,
-- as in the proof of AffineCris.structure_open_resolution.
section
universe w v
variable {C D : Type w} [Category.{v} C] [Category.{v} D] {V : Type*} [Category* V] [Abelian V]
    (U : C ⥤ D) [U.Full] [U.Faithful]
    [∀ F : C ⥤ V, U.HasPointwiseLeftKanExtension F]

private theorem lan_mono_at_image {P Q : C ⥤ V} (a : P ⟶ Q) [Mono a] (X : C) :
    Mono ((U.lan.map a).app (U.obj X)) := by
  have e := congr_app (U.lanUnit.naturality a) X
  change a.app X ≫ (U.lanUnit.app Q).app X =
    (U.lanUnit.app P).app X ≫ (U.lan.map a).app (U.obj X) at e
  rw [← IsIso.inv_comp_eq] at e
  rw [← e]
  infer_instance

private theorem lan_preserves_monos
    (lift : ∀ {X : C} {Y : D}, (U.obj X ⟶ Y) → Σ Z, U.obj Z ≅ Y) :
    (U.lan (H := V)).PreservesMonomorphisms := by
  constructor
  intro P Q a ha
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro Y
  by_cases h : Nonempty (CostructuredArrow U Y)
  · obtain ⟨c⟩ := h
    obtain ⟨X, e⟩ := lift c.hom
    have := lan_mono_at_image U a X
    have he := (U.lan.map a).naturality e.hom
    have hfac := (IsIso.inv_comp_eq _).2 he.symm
    rw [← hfac]
    infer_instance
  · have hc := U.isPointwiseLeftKanExtensionLeftKanExtensionUnit P Y
    have hz : IsZero ((U.lan.obj P).obj Y) := by
      rw [IsZero.iff_id_eq_zero]
      apply hc.hom_ext
      intro c
      exact (h ⟨c⟩).elim
    exact ⟨fun _ _ _ ↦ hz.eq_of_tgt _ _⟩
end

namespace Window

variable (W : Window g U)

instance instContinuous : W.embed.IsContinuous (zariski W.base) (topology g U) := by
  apply Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed _ W.embed fun f ↦ ⟨_, W.restrictionIso _ (W.down f)⟩)
  constructor
  intro T s hs
  change Covers _
  intro p
  obtain ⟨V, f, hf, hr, hp⟩ := (covers_iff s).mp hs p
  exact ⟨_, W.embed.map f, Sieve.image_mem_functorPushforward W.embed s hf, hr, hp⟩

instance instCocontinuous : W.embed.IsCocontinuous (zariski W.base) (topology g U) where
  cover_lift hs := (covers_patch W _).mp hs

/-- Restrict sheaves on the whole basis to this affine crystalline site. -/
@[expose] def onSite : Sheaf (topology g U) (ModuleCat.{u+1} A) ⥤
    Sheaf (zariski W.base) (ModuleCat.{u+1} A) :=
  W.embed.sheafPushforwardContinuous (ModuleCat.{u+1} A) (zariski W.base) (topology g U)

instance instSiteAdditive : W.onSite.Additive := ⟨rfl⟩

instance instSiteInjective : W.onSite.PreservesInjectiveObjects := by
  let V := ModuleCat.{u+1} A
  let G := W.embed
  have : (G.op.lan (H := V)).PreservesMonomorphisms :=
    lan_preserves_monos G.op fun f ↦ ⟨_, (W.restrictionIso _ (W.down f.unop)).symm.op⟩
  have : (Functor.sheafPullbackConstruction.sheafPullback G V (zariski W.base)
      (topology g U)).PreservesMonomorphisms := by
    unfold Functor.sheafPullbackConstruction.sheafPullback
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G V (zariski W.base) (topology g U))

instance instSiteHomology : W.onSite.PreservesHomology := by
  have : W.onSite.IsLeftAdjoint :=
    (W.embed.sheafAdjunctionCocontinuous (ModuleCat.{u+1} A) (zariski W.base)
      (topology g U)).isLeftAdjoint
  have : W.onSite.IsRightAdjoint :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous W.embed
      (ModuleCat.{u+1} A) (zariski W.base) (topology g U)).isRightAdjoint
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

local notation "upN" => ComplexShape.up ℕ

variable (I : InjectiveResolution (structureSheaf g U))

/-- The resolution induced on the affine crystalline site has the
original sheaf of functions as its coefficient object. -/
@[expose] def resolution : InjectiveResolution (structureModule W.base).sheaf :=
  let e := (HomologicalComplex.singleMapHomologicalComplex W.onSite upN 0).app (structureSheaf g U)
  haveI : QuasiIso ((W.onSite.mapHomologicalComplex upN).map I.ι) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  { cocomplex := (W.onSite.mapHomologicalComplex upN).obj I.cocomplex
    ι := e.inv ≫ (W.onSite.mapHomologicalComplex upN).map I.ι
    injective := fun n ↦ W.onSite.injective_obj_of_injective (I.injective n)
    quasiIso := quasiIso_comp e.inv ((W.onSite.mapHomologicalComplex upN).map I.ι) }

theorem resolution_zero : (W.resolution I).ι.f 0 = W.onSite.map (I.ι.f 0) := by
  let e := (HomologicalComplex.singleMapHomologicalComplex W.onSite upN 0).app (structureSheaf g U)
  have he : e.inv.f 0 = 𝟙 _ := by
    have he₁ : e.inv.f 0 = W.onSite.map (𝟙 (structureSheaf g U)) := by
      simpa only [e, Iso.app_inv, HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
        Category.id_comp, eqToIso.hom, eqToIso.inv, eqToHom_refl, Functor.map_id] using
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self W.onSite upN 0 (structureSheaf g U)
    exact he₁.trans (W.onSite.map_id _)
  exact (congrArg (· ≫ W.onSite.map (I.ι.f 0)) he).trans (Category.id_comp _)

end Window

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
