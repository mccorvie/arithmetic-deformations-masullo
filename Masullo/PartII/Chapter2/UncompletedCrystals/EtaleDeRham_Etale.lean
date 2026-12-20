module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Models
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Products
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Projection
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Limits
import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Derived
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Homology.CompositeCollapse
import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.Algebra.Category.ModuleCat.AB
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Coinduction
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Exactness
import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleAbelianSheaves
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.RightDerivedSectionsEssentiallySmall
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors
import Mathlib.CategoryTheory.Limits.Comma
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
import StacksFrontier.CategoryTheory.Sites.AbelianPullbackExact.LanCriterion
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.InjectiveModuleSheafAcyclicityAtMorphismUniverse
import StacksFrontier.CategoryTheory.Sites.Modules.ModuleSheavesAsConstantRingModules
import StacksFrontier.CategoryTheory.Sites.Topos.LocalizationShriekExact
import Masullo.Foundations.ChartSite.FibreAcyclicity
import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence
import Mathlib.Algebra.Category.ModuleCat.Descent
import Masullo.PartII.Chapter3.Crystals.CompletedCrystalsUncompleted
import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.Connection
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import StacksFrontier.RingTheory.DeRham.PolynomialHomotopy
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-! # Computing twisted de Rham hypercohomology on charts

Affine étale sections of a cartesian module are acyclic by comparison with
the quasi-coherent sheaf on the slice. The categories of charts above such
affines contract by adjoining the variables of a fixed presentation. Hence
the derived limit over charts computes hypercohomology of the twisted
complex. We construct a model by exterior powers and compare it to any
other model on the spanning monomials.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.OnSlice

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Etale

universe u
section Comparison

open Stacks.EtaleCohomology Stacks.Cohomology.FreeYonedaUnivLE

variable {Y X : Scheme.{u}} (j : Y ⟶ X) [Etale j]

/-- At `V` the direct sum over all lifts of `V` to `Y` supplies the pointwise colimit. -/
private theorem hasLan (F : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (smallEtaleCompose j).op.HasPointwiseLeftKanExtension F :=
  fun V ↦ ⟨⟨_, isColimitExtensionByZeroCocone j F V.unop⟩⟩

attribute [local instance] hasLan

private theorem ι_sectionIso (F : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) {V : X.Etale}
    (φ : V ⟶ smallEtaleSource j) :
    Limits.Sigma.ι (extensionByZeroSummandFamily j F V) φ ≫
      (extensionByZeroPresheafSectionIso j F V).hom = extensionByZeroSummandInclusion j F φ :=
  Limits.Sigma.ι_comp_desc (fun ψ ↦ extensionByZeroSummandInclusion j F ψ) φ

/-- Under the direct sum formula the induced map is a sum of monomorphisms. -/
private theorem mono_lan {F G : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} (a : F ⟶ G) [Mono a]
    (V : X.Etale) :
    Mono (((smallEtaleCompose j).op.lan.map a).app (op V)) := by
  let p := fun φ : V ⟶ smallEtaleSource j ↦ a.app (op (sourceDescend j φ))
  have : Mono (Limits.Sigma.map p) :=
    mono_sigmaMap.{u,u} p fun φ ↦ (NatTrans.mono_iff_mono_app a).mp inferInstance _
  have h : (extensionByZeroPresheafSectionIso j F V).hom ≫
      ((smallEtaleCompose j).op.lan.map a).app (op V) =
      Limits.Sigma.map p ≫ (extensionByZeroPresheafSectionIso j G V).hom := by
    refine Limits.Sigma.hom_ext _ _ fun φ ↦ ?_
    rw [reassoc_of% (ι_sectionIso j F φ), extensionByZeroSummandInclusion_naturality,
      Limits.Sigma.ι_map_assoc, ι_sectionIso]
  rw [(Iso.eq_inv_comp _).2 h]
  infer_instance

private theorem lan_preservesMonos :
    Functor.PreservesMonomorphisms ((smallEtaleCompose j).op.lan :
      (Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ (X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u})) where
  preserves {_ _} a ha := by
    have : ∀ V, Mono (((smallEtaleCompose j).op.lan.map a).app V) :=
      fun V ↦ mono_lan j a V.unop
    exact NatTrans.mono_of_mono_app _

/-- The left adjoint to restriction is sheafified extension by zero.
Both steps preserve monomorphisms. -/
private theorem preservesInjectives :
    ((smallEtaleCompose j).sheafPushforwardContinuous
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology).PreservesInjectiveObjects := by
  have := lan_preservesMonos j
  have : (Functor.sheafPullbackConstruction.sheafPullback (smallEtaleCompose j)
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology).PreservesMonomorphisms := by
    unfold Functor.sheafPullbackConstruction.sheafPullback
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (smallEtaleCompose j)
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology)

/-- Base change induces the right adjoint to restriction. -/
private theorem preservesFiniteColimits_restriction :
    PreservesFiniteColimits ((smallEtaleCompose j).sheafPushforwardContinuous
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology) := by
  have adj := (smallEtaleComposeBaseChangeAdj j).sheafPushforwardContinuous
    (E := AddCommGrpCat.{u}) Y.smallEtaleTopology X.smallEtaleTopology
  have := Adjunction.leftAdjoint_preservesColimits.{0, 0} adj
  exact PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

/-- Restricting an injective resolution and then evaluating at `V` computes both groups. -/
private def compareSections (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (V : Y.Etale) :
    Sheaf.H'.{u} F n ((smallEtaleCompose j).obj V) ≅
      Sheaf.H'.{u} (((smallEtaleCompose j).sheafPushforwardContinuous
        AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology).obj F) n V := by
  have := preservesInjectives j
  have := preservesFiniteColimits_restriction j
  let R := (smallEtaleCompose j).sheafPushforwardContinuous
    AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology
  have : R.Additive := ⟨by intros; rfl⟩
  let G := (sheafSections Y.smallEtaleTopology AddCommGrpCat.{u}).obj (op V)
  exact sheafCohomologyIsoRightDerivedSections X.smallEtaleTopology F n
      ((smallEtaleCompose j).obj V) ≪≫
    (Stacks.Cohomology.CompositeRightDerived.compRightDerivedNatIso R G n).app F ≪≫
    (sheafCohomologyIsoRightDerivedSections Y.smallEtaleTopology (R.obj F) n V).symm

end Comparison

variable {X : Scheme.{u}} (U : X.Etale)

/-- Paper: Theorem I.3.2.1.4, p. 84. Restriction from the small étale site of `X`
to that of the source of `U`, by composition with the étale map `U.hom`. -/
def restrict :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf U.left.smallEtaleTopology AddCommGrpCat.{u} :=
  have : (smallEtaleCompose U.hom).IsContinuous U.left.smallEtaleTopology X.smallEtaleTopology :=
    smallEtaleCompose_isContinuous U.hom
  (smallEtaleCompose U.hom).sheafPushforwardContinuous AddCommGrpCat.{u}
    U.left.smallEtaleTopology X.smallEtaleTopology

variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- The underlying presheaf is precomposition with the functor sending
`V ⟶ U` to `V ⟶ U ⟶ X`. -/
theorem restrict_presheaf :
    ((restrict U).obj F).obj = (smallEtaleCompose U.hom).op ⋙ F.obj := rfl

/-- Paper: Theorem I.3.2.1.4, p. 84. Sections on a test scheme are the original
sections for its composite structure morphism. -/
theorem restrict_obj (V : U.left.Etale) :
    ((restrict U).obj F).obj.obj (op V) =
      F.obj.obj (op (Scheme.Etale.mk (V.hom ≫ U.hom))) := rfl

/-- The sections formula intertwines restriction along every map over `U`. -/
theorem restrict_map {V W : U.left.Etale} (g : V ⟶ W) :
    ((restrict U).obj F).obj.map g.op =
      F.obj.map ((smallEtaleCompose U.hom).map g).op := rfl

/-- The sections formula is natural in the abelian sheaf. -/
theorem restrict_map_app {G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (a : F ⟶ G) (V : U.left.Etale) :
    ((restrict U).map a).hom.app (op V) =
      a.hom.app (op (Scheme.Etale.mk (V.hom ≫ U.hom))) := rfl

/-- Paper: Theorem I.3.2.1.4, p. 84. Cohomology over an étale object of the
slice agrees with cohomology over the corresponding object of the base. -/
def cohomologyIso (n : ℕ) (V : U.left.Etale) :
    Sheaf.H'.{u} F n (Scheme.Etale.mk (V.hom ≫ U.hom)) ≅
      Sheaf.H'.{u} ((restrict U).obj F) n V :=
  compareSections U.hom F n V

/-- Paper: Theorem I.3.2.1.4, p. 84. Cohomology over `U` is cohomology of
the restriction over the identity of its underlying scheme. -/
def cohomologyIdIso (n : ℕ) :
    Sheaf.H'.{u} F n U ≅ Sheaf.H'.{u} ((restrict U).obj F) n (Scheme.Etale.mk (𝟙 U.left)) :=
  let e : Scheme.Etale.mk (𝟙 U.left ≫ U.hom) ≅ U :=
    MorphismProperty.Over.isoMk (Iso.refl _) rfl
  (F.cohomologyPresheaf.{u} n).mapIso e.op ≪≫ cohomologyIso U F n (Scheme.Etale.mk (𝟙 U.left))

/-- Paper: Theorem I.3.2.1.4, p. 84. Vanishing on the small étale site of the
source of a chart implies vanishing over the chart on the original site. -/
theorem isZero_H'_of_restrict (n : ℕ)
    (h : IsZero (Sheaf.H'.{u} ((restrict U).obj F) n (Scheme.Etale.mk (𝟙 U.left)))) :
    IsZero (Sheaf.H'.{u} F n U) :=
  h.of_iso (cohomologyIdIso U F n)

/-- An identification on the slice with a sheaf whose cohomology vanishes
over the identity suffices. This allows the comparison sheaf to depend on `U`. -/
theorem isZero_H'_of_restrictIso {G : Sheaf U.left.smallEtaleTopology AddCommGrpCat.{u}}
    (e : (restrict U).obj F ≅ G) (n : ℕ)
    (h : IsZero (Sheaf.H'.{u} G n (Scheme.Etale.mk (𝟙 U.left)))) :
    IsZero (Sheaf.H'.{u} F n U) :=
  isZero_H'_of_restrict U F n (h.of_iso
    (((Sheaf.cohomologyPresheafFunctor.{u} U.left.smallEtaleTopology n).mapIso e).app
      (op (Scheme.Etale.mk (𝟙 U.left)))))

end Masullo.PartII.Chapter2.OnSlice

namespace Masullo.PartII.Chapter2.OnAffine
open AlgebraicGeometry CategoryTheory Opposite Limits
open scoped AlgebraicGeometry TensorProduct ChangeOfRings
open Masullo.Foundations.ChartSite
universe u
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
variable {A : Type u} [CommRing A]
private theorem affine_injective_equiv {B C : Type*} [Category* B] [Category* C]
    (e : B ≌ C) (X : B) (hX : Injective X) : Injective (e.functor.obj X) :=
  e.symm.toAdjunction.map_injective X hX

section Coefficients

open Stacks.ConstantRingModules Stacks.Cohomology

variable (A) {C : Type*} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J RingCat.{u}] [J.WEqualsLocallyBijective RingCat.{u}]
    [HasSheafify J Ab.{u}] [J.WEqualsLocallyBijective Ab.{u}]
    [J.HasSheafCompose (forget₂ (ModuleCat.{u} A) Ab.{u})]

private theorem affine_forget_exact :
    let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  let e := constantModuleSheafEquivalence.{u} A J
  let H := SheafOfModules.toSheaf.{u} (constantRingSheaf A J)
  let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
  have h : e.inverse ⋙ H ≅ F :=
    Functor.isoWhiskerRight e.counitIso F
  have : PreservesFiniteColimits H :=
    ObjectSections.toSheaf_preservesFiniteColimits J (constantRingSheaf A J)
  exact ⟨preservesFiniteLimits_of_natIso h, preservesFiniteColimits_of_natIso h⟩

variable [HasSheafify J (ModuleCat.{u} A)]
variable [CategoryTheory.HasExt.{u} (Sheaf J Ab.{u})] [EnoughInjectives (Sheaf J Ab.{u})]

private theorem affine_forget_acyclic (U : C) (X : Sheaf J (ModuleCat.{u} A)) (hX : Injective X) :
    (sheafToPresheaf J Ab.{u} ⋙ (evaluation _ _).obj (op U)).rightAcyclic
      ((sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})).obj X) := by
  let e := constantModuleSheafEquivalence.{u} A J
  let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
  have : Injective (e.inverse.obj X) := affine_injective_equiv e.symm X hX
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  rintro (_ | q) hp
  · exact (Nat.lt_irrefl _ hp).elim
  exact IsZero.of_iso
    (InjectiveModuleSheafAcyclicity.isZero_rightDerived_sections_toSheaf_succAtMorphismUniverse.{u}
      J (constantRingSheaf A J) (e.inverse.obj X) U q)
    (((sheafSections J Ab.{u}).obj (op U)).rightDerived (q + 1) |>.mapIso
      (F.mapIso (e.counitIso.app X).symm))

end Coefficients

section Transfer

local instance affine_compose (S : Scheme.{u}) :
    S.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} A) Ab.{u}) where
  isSheaf P hP := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab.{u})
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget (ModuleCat.{u} A)) P hP)

end Transfer
attribute [local instance] affine_compose
open Stacks.Cohomology
private theorem affine_transfer {B E H : Type*} [Category* B] [Category* E] [Category* H]
    [Abelian B] [Abelian E] [Abelian H] [EnoughInjectives B] [EnoughInjectives E]
    (F : B ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : E ⥤ H) [G.Additive] [PreservesFiniteLimits G]
    (T : B ⥤ H) [T.Additive] [PreservesFiniteLimits T] (e : T ≅ F ⋙ G)
    (hF : ∀ X, Injective X → G.rightAcyclic (F.obj X))
    (M : B) (hM : G.rightAcyclic (F.obj M)) : T.rightAcyclic M := by
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T M).mpr
  intro n hn
  let iso : T.rightDerived n ≅ (F ⋙ G).rightDerived n :=
    ⟨e.hom.rightDerived n, e.inv.rightDerived n,
      by rw [← NatTrans.rightDerived_comp, e.hom_inv_id, NatTrans.rightDerived_id],
      by rw [← NatTrans.rightDerived_comp, e.inv_hom_id, NatTrans.rightDerived_id]⟩
  exact ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived G _).mp hM n hn).of_iso
    (iso.app M ≪≫ AffineComparison.rightDerivedCollapseIso F G hF M (F.rightAcyclic_of_exact M) n)

variable {X : Scheme.{u}} (U : X.AffineEtale)
local notation "R" => U.left.unop
local notation "C" => Scheme.AffineEtale (Spec R)

private def structureMap (V : C) : R ⟶ V.left.unop :=
  (Scheme.Spec.preimage V.hom).unop

private theorem spec_structureMap (V : C) : Spec.map (structureMap U V) = V.hom :=
  Scheme.Spec.map_preimage V.hom

private theorem structureMap_etale (V : C) : (structureMap U V).hom.Etale := by
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
  rw [spec_structureMap]
  exact V.prop

private theorem structureMap_comp {V W : C} (g : V ⟶ W) :
    structureMap U W ≫ g.left.unop = structureMap U V := by
  apply Quiver.Hom.op_inj
  apply Scheme.Spec.map_injective
  rw [op_comp, Functor.map_comp]
  change Scheme.Spec.map g.left ≫ Spec.map (structureMap U W) = Spec.map (structureMap U V)
  rw [spec_structureMap, spec_structureMap]
  exact g.w

private def composite (V : C) : X.AffineEtale :=
  letI : Etale V.hom := V.prop
  letI : Etale U.hom := U.prop
  Scheme.AffineEtale.mk (V.hom ≫ U.hom)

private def toChart (V : C) : composite U V ⟶ U :=
  MorphismProperty.CostructuredArrow.homMk (structureMap U V).op trivial
    (congrArg (· ≫ U.hom) (spec_structureMap U V))

private def compositeMap {V W : C} (g : V ⟶ W) : composite U V ⟶ composite U W :=
  MorphismProperty.CostructuredArrow.homMk g.left trivial
    ((Category.assoc _ W.hom U.hom).symm.trans (congrArg (· ≫ U.hom) g.w))

def inclusion : C ⥤ X.AffineEtale where
  obj := composite U
  map := compositeMap U
  map_id _ := rfl
  map_comp _ _ := rfl
variable (P : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X))
private theorem chartSection_component (hP : ADIV.FiniteCartesian (affineEtaleRings X) P)
    (Vt : C) :
    let B := Vt.left.unop
    let M : ModuleCat.{u} R := P.obj (op U)
    let W := (inclusion U).obj Vt
    let L : ModuleCat.{u} B := P.obj (op W)
    let v : M → L := fun m => P.map (toChart U Vt).op m
    let V : (Spec R).Etale := (Scheme.AffineEtale.Spec _).obj Vt
    let s := fun b m => fibreQCSection M V ((Scheme.ΓSpecIso B).inv b) m
    ∃ e : (fibreQC M).obj.obj (op V) ≅ P.presheaf.obj (op W),
      (∀ b m, e.hom (s b m) = b • v m) ∧
      ∀ (E : Ab.{u}) (p q : (fibreQC M).obj.obj (op V) ⟶ E),
        (∀ b m, p (s b m) = q (s b m)) → p = q := by
  intro B M W L v V s

  let f := structureMap U Vt
  let := f.hom.toAlgebra
  have : Etale Vt.hom := Vt.prop
  obtain ⟨e, h⟩ := fibreQC_tensor M f Vt.hom (spec_structureMap U Vt)
  let p : (ModuleCat.extendScalars f.hom).obj M ⟶ L :=
    ADIV.chartPullback (affineEtaleRings X) P (toChart U Vt).op
  have : IsIso p := hP.2 (toChart U Vt).op
  let t : AddCommGrpCat.of (B ⊗[R] M) ≅ P.presheaf.obj (op W) :=
    (forget₂ (ModuleCat B) Ab).mapIso (asIso p)
  refine ⟨e.symm ≪≫ t, fun b m => ?_, ?_⟩
  · have hm : p ((1 : B) ⊗ₜ[R, f.hom] m) = v m :=
      ADIV.chartPullback_one_tmul (affineEtaleRings X) P (toChart U Vt).op m
    have ht := (ModuleCat.ExtendScalars.smul_tmul (M := M) f.hom b 1 m).trans
      (congrArg (fun y : B => y ⊗ₜ[R, f.hom] m) (mul_one b))
    refine (congrArg (fun z => t.hom (e.inv z)) (h b m).symm).trans ?_
    refine (congrArg t.hom (e.hom_inv_id_apply _)).trans ?_
    exact (congrArg p ht.symm).trans ((p.hom.map_smul _ _).trans
      (congrArg (fun z : L => b • z) hm))
  · intro E a b hab
    apply (cancel_epi e.hom).mp
    apply AddCommGrpCat.hom_ext
    ext z
    induction (z : B ⊗[R] M) using TensorProduct.inductionOn with
    | add x y hx hy => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add _ _ _).symm)
    | tmul r m =>
      exact (congrArg a (h r m)).trans ((hab r m).trans (congrArg b (h r m)).symm)

private theorem chartSection_natural (hP : ADIV.FiniteCartesian (affineEtaleRings X) P) :
    let M : ModuleCat.{u} R := P.obj (op U)
    Nonempty ((Scheme.AffineEtale.Spec (Spec R)).op ⋙ (fibreQC M).obj ≅
      (inclusion U).op ⋙ P.presheaf) := by
  intro M
  choose e he hex using chartSection_component U P hP
  refine ⟨NatIso.ofComponents (fun X => e X.unop) ?_⟩
  intro X Y g
  let u := (Scheme.AffineEtale.Spec _).map g.unop
  let f := g.unop.left.unop
  let W := (inclusion U).obj X.unop
  let Z := (inclusion U).obj Y.unop
  let k : Z ⟶ W := (inclusion U).map g.unop
  have hc : (toChart U X.unop).op ≫ k.op = (toChart U Y.unop).op := by
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact congrArg Quiver.Hom.op (structureMap_comp U g.unop)
  apply hex X.unop
  intro b m
  have h := fibreQCSection_map M u ((Scheme.ΓSpecIso X.unop.left.unop).inv b) m
  have h' : u.left.appTop ((Scheme.ΓSpecIso X.unop.left.unop).inv b) =
      (Scheme.ΓSpecIso Y.unop.left.unop).inv (f b) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) b).symm
  rw [h'] at h
  refine (congrArg (e Y.unop).hom h).trans ((he Y.unop (f b) m).trans ?_)
  refine Eq.trans ?_ (congrArg (P.presheaf.map k.op) (he X.unop b m)).symm
  let L : ModuleCat.{u} Y.unop.left.unop := P.obj (op Z)
  have hk : (show L from P.map (toChart U Y.unop).op m) = P.map k.op (P.map (toChart U X.unop).op m) :=
    (P.congr_map_apply hc.symm m).trans (P.map_comp_apply _ _ m)
  exact (congrArg (fun z : L => f b • z) hk).trans
    (P.map_smul k.op b (P.map (toChart U X.unop).op m)).symm

open Stacks.Cohomology Stacks.Cohomology.FreeYonedaUnivLE

def toEtale (A : Type u) [CommRing A] (X : Scheme.{u}) :=
  (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)).functor ⋙
    sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{u} A) Ab.{u})

theorem transferQC (hP : ADIV.FiniteCartesian (affineEtaleRings X) P)
    (Y : Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A))
    (he : Y.obj ⋙ forget₂ _ Ab.{u} ≅ P.presheaf) :
    let M : ModuleCat.{u} R := P.obj (op U)
    let T := (Scheme.AffineEtale.Spec X).obj U
    Nonempty ((OnSlice.restrict T).obj ((toEtale A X).obj Y) ≅ fibreQC M) := by
  intro M T
  let e := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)
  let H := (Scheme.AffineEtale.sheafEquiv (Spec R) Ab.{u}).inverse ⋙ sheafToPresheaf _ _
  let G := sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A) ⋙
    (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{u} A) Ab.{u})
  let a := G.mapIso (e.unitIso.app Y)
  obtain ⟨b⟩ := chartSection_natural U P hP
  refine ⟨H.preimageIso ?_⟩
  exact Functor.isoWhiskerLeft (inclusion U).op (a.symm ≪≫ he) ≪≫ b.symm

theorem acyclic (hP : ADIV.FiniteCartesian (affineEtaleRings X) P)
    (Y : Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A))
    (he : Y.obj ⋙ forget₂ _ Ab.{u} ≅ P.presheaf) :
    ((sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A) ⋙
      (evaluation _ _).obj (op U)) ⋙ forget₂ _ Ab.{u}).rightAcyclic Y := by
  let T := (Scheme.AffineEtale.Spec X).obj U
  let M : ModuleCat.{u} R := P.obj (op U)
  let e := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)
  let G := sheafToPresheaf X.smallEtaleTopology Ab.{u} ⋙ (evaluation _ _).obj (op T)
  have : PreservesFiniteLimits (toEtale A X) := by
    have := (affine_forget_exact A X.smallEtaleTopology).1
    unfold toEtale
    infer_instance
  have : PreservesFiniteColimits (toEtale A X) := by
    have := (affine_forget_exact A X.smallEtaleTopology).2
    unfold toEtale
    infer_instance
  have : (toEtale A X).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
  refine affine_transfer (toEtale A X) G _ (Functor.isoWhiskerRight e.unitIso
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U) ⋙ forget₂ _ Ab.{u}))
    (fun Z hZ => affine_forget_acyclic A _ T _ (affine_injective_equiv e Z hZ)) Y ?_
  obtain ⟨b⟩ := transferQC U P hP Y he
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro n hn
  have hz : IsZero (Sheaf.H'.{u} ((toEtale A X).obj Y) n T) :=
    OnSlice.isZero_H'_of_restrictIso T _ b n
      (isZero_sheafCohomology_succ_smallEtaleAffine (Spec R) (tilde M)
        (Scheme.Etale.mk (𝟙 (Spec R))) (inferInstanceAs (IsAffine (Spec R))) n hn)
  exact hz.of_iso (rightDerivedSheafToPresheafEvaluationIsoSheafCohomology
    X.smallEtaleTopology ((toEtale A X).obj Y) n T)
end Masullo.PartII.Chapter2.OnAffine

end
noncomputable section
namespace Masullo.PartII.Chapter2.ChartSections
open Masullo.ADIV.CoefficientReduction
open Masullo.Foundations.ChartSite
attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u v w
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

section
variable {I : Type u} [Category.{v} I] {A : Type*} [Category* A] [Abelian A]
  [HasProducts.{v} A] [HasProducts.{u} A] [EnoughInjectives A]

private theorem embedProduct (F : I ⥤ A) :
    ∃ i : F ⟶ ∏ᶜ fun c : I => (evaluationRightAdjoint A c).obj (Injective.under (F.obj c)),
      Mono i := by
  let Q (c : I) := (evaluationRightAdjoint A c).obj (Injective.under (F.obj c))
  let a (c : I) : F ⟶ Q c :=
    ((evaluationAdjunctionLeft A c).homEquiv F _) (Injective.ι (F.obj c))
  let i : F ⟶ ∏ᶜ Q := Pi.lift a
  have hi (c : I) : i.app c ≫ (Pi.π Q c).app c ≫
      (evaluationAdjunctionLeft A c).counit.app (Injective.under (F.obj c)) =
        Injective.ι (F.obj c) := by
    rw [← Category.assoc]
    have hh : i.app c ≫ (Pi.π Q c).app c = (a c).app c :=
      NatTrans.congr_app (Pi.lift_comp_π a c) c
    rw [hh]
    exact ((evaluationAdjunctionLeft A c).homEquiv F _).symm_apply_apply _
  have (c : I) : Mono (i.app c) := mono_of_mono_fac (hi c)
  exact ⟨i, NatTrans.mono_of_mono_app i⟩

end

section
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [EnoughInjectives A] [HasProducts.{w} A] [HasProducts.{w} B]

private theorem discrete_injective {S : Type w} (c : Discrete S) :
    ((evaluation (Discrete S) A).obj c).PreservesInjectiveObjects := by
  classical
  constructor
  intro F hF
  constructor
  intro X Y f i hi
  let m : (Functor.const (Discrete S)).obj X ⟶ F :=
    Discrete.natTrans fun t => if h : c = t then f ≫ F.map (eqToHom h) else 0
  have : Mono ((Functor.const (Discrete S)).map i) := NatTrans.mono_of_mono_app _
  refine ⟨(Injective.factorThru m ((Functor.const (Discrete S)).map i)).app c, ?_⟩
  have h := NatTrans.congr_app (Injective.comp_factorThru m ((Functor.const (Discrete S)).map i)) c
  exact h.trans (by simp [m])

private theorem product_zero (G : A ⥤ B) [G.Additive] {S : Type w}
    [HasExactLimitsOfShape (Discrete S) A] [HasExactLimitsOfShape (Discrete S) B]
    [PreservesLimitsOfShape (Discrete S) G] (M : S → A) (n : ℕ)
    (h : ∀ s, IsZero ((G.rightDerived n).obj (M s))) :
    IsZero ((G.rightDerived n).obj (∏ᶜ M)) := by
  have : EnoughInjectives (Discrete S ⥤ A) := enoughDiagrams
  let W := (Functor.whiskeringRight (Discrete S) A B).obj G
  let L := lim (J := Discrete S) (C := A)
  let L' := lim (J := Discrete S) (C := B)
  let Y := Discrete.functor M
  have : L.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms constLimAdj
  have hz : IsZero ((W.rightDerived n).obj Y) := by
    rw [CategoryTheory.Functor.isZero_iff]
    intro s
    let E := (evaluation (Discrete S) A).obj s
    let E' := (evaluation (Discrete S) B).obj s
    have : E.PreservesInjectiveObjects := discrete_injective s
    exact IsZero.of_iso (h s.as) (((Functor.rightDerivedCompIso W E' n).app Y).symm ≪≫
      Functor.rightDerivedCompIsoOfPreservesInjectiveObjects E G Y n)
  exact IsZero.of_iso (L'.map_isZero hz)
    ((Functor.rightDerivedCompIsoOfPreservesInjectiveObjects L G Y n).symm ≪≫
      (Functor.rightDerivedIsoOfNatIso (preservesLimitNatIso G) n).app Y ≪≫
        (Functor.rightDerivedCompIso W L' n).app Y)

end

section
variable {I : Type u} [SmallCategory I] {D : Type u} [Category.{u} D]
    {A : Type*} [Category* A] [Abelian A] [EnoughInjectives A]
    [HasLimitsOfSize.{u,u} A]
    [∀ S : Type u, HasExactLimitsOfShape (Discrete S) A]

/-- Higher limits of the restriction of an injective presheaf vanish
when the nonempty categories of charts mapping to each object contract.
The empty categories contribute zero in every degree. -/
theorem restriction_zero (F : I ⥤ D)
    (h : ∀ t : D, Nonempty (CostructuredArrow F t) →
      ∃ o : CostructuredArrow F t, Zigzag (𝟭 _) ((Functor.const _).obj o))
    (Y : D ⥤ A) [Injective Y] (n : ℕ) (hn : 0 < n) :
    letI : EnoughInjectives (I ⥤ A) := enoughDiagrams
    IsZero ((lim.rightDerived n).obj (F ⋙ Y)) := by
  let : EnoughInjectives (I ⥤ A) := enoughDiagrams
  let Q (t : D) := (evaluationRightAdjoint A t).obj (Injective.under (Y.obj t))
  obtain ⟨i, hi⟩ := embedProduct Y
  let r : Retract Y (∏ᶜ Q) :=
    ⟨i, Injective.factorThru (𝟙 Y) i, Injective.comp_factorThru (𝟙 Y) i⟩
  let W := (Functor.whiskeringLeft _ _ A).obj F
  let L := lim (J := I) (C := A)
  have hz (t : D) : IsZero ((L.rightDerived n).obj (W.obj (Q t))) := by
    have : EnoughInjectives (CostructuredArrow F t ⥤ A) := enoughDiagrams
    exact coinduced_zero F t (h t) _ n hn
  have hz' : IsZero ((L.rightDerived n).obj (W.obj (∏ᶜ Q))) :=
    IsZero.of_iso (product_zero L (fun t => W.obj (Q t)) n hz)
      ((L.rightDerived n).mapIso (PreservesProduct.iso W Q))
  let r' := r.map (W ⋙ L.rightDerived n)
  exact IsZero.of_mono r'.i hz'

end

open AlgebraicGeometry Opposite
attribute [local instance] HasDerivedCategory.standard
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

@[expose] public def forgetChart : Chart f ⥤ X.AffineEtaleᵒᵖ where
  obj c := op c.U
  map g := g.base.op
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem fac_base [Smooth f] (U : X.AffineEtale) :
    ∃ V : Finset U.left.unop, Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : V → U.left.unop)) := by
  obtain ⟨C, rfl⟩ := exists_chart (f := f) U
  exact ⟨C.V, C.generates⟩

private def fac_baseChart [Smooth f] (U : X.AffineEtale) : Chart f :=
  ⟨U, (fac_base f U).choose, (fac_base f U).choose_spec⟩

private def fac_baseIndex [Smooth f] (U : X.AffineEtale) : (Σ V : Chart f, U ⟶ V.U) :=
  ⟨fac_baseChart f U, 𝟙 U⟩

private def fac_enlarge [Smooth f] {U : X.AffineEtale} (i : (Σ V : Chart f, U ⟶ V.U)) : Chart f := by
  classical
  let B := fac_baseChart f U
  let V := B.V ∪ i.1.V.image i.2.left.unop
  have h : B.V ⊆ V := Finset.subset_union_left
  refine ⟨U, V, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := B.generates y
  exact ⟨MvPolynomial.rename (fun j : B.V => (⟨j.val, h j.property⟩ : V)) x,
    MvPolynomial.eval₂Hom_rename _ _ _ _⟩

variable [Smooth f]
local notation "Slice" t:arg => CostructuredArrow (forgetChart f) t

def enlarge (t : X.AffineEtaleᵒᵖ) : Slice t ⥤ Slice t := by
  classical
  let j (i : Slice t) := fac_enlarge f (U := t.unop) ⟨i.left, i.hom.unop⟩
  let a (i : Slice t) : Slice t := CostructuredArrow.mk (Y := j i) (𝟙 t)
  let b {i l : Slice t} (p : i ⟶ l) : j i ⟶ j l := ⟨𝟙 t.unop, by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact Finset.mem_union_left _ h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      have h : l.hom.unop ≫ p.left.base = i.hom.unop :=
        congrArg Quiver.Hom.unop (CostructuredArrow.w p)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_, p.left.labels x hx, congrArg (fun m : t.unop ⟶ i.left.U => m.left.unop x) h⟩)⟩
  refine { obj := a
           map := fun p => CostructuredArrow.homMk (b p) (Category.id_comp _)
           map_id := fun _ => CostructuredArrow.hom_ext _ _ (Chart.Hom.ext rfl)
           map_comp := fun _ _ => CostructuredArrow.hom_ext _ _ (Chart.Hom.ext (Category.id_comp _).symm) }

theorem contract (t : X.AffineEtaleᵒᵖ) :
    ∃ o : Slice t, Zigzag (𝟭 _) ((Functor.const _).obj o) := by
  classical
  let o : Slice t := CostructuredArrow.mk (Y := fac_baseChart f t.unop) (𝟙 t)
  let a : 𝟭 _ ⟶ enlarge f t := {
    app := fun i => CostructuredArrow.homMk
      (show i.left ⟶ (enlarge f t |>.obj i).left from
      ⟨i.hom.unop, fun v hv => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)⟩)
      (Category.comp_id _)
    naturality := fun i l g => CostructuredArrow.hom_ext _ _ (Chart.Hom.ext
      ((congrArg Quiver.Hom.unop (CostructuredArrow.w g)).trans (Category.id_comp _).symm)) }
  let b : (Functor.const _).obj o ⟶ enlarge f t := {
    app := fun i => CostructuredArrow.homMk
      (show o.left ⟶ (enlarge f t |>.obj i).left from
      ⟨𝟙 t.unop, fun _ hv => Finset.mem_union_left _ hv⟩) (Category.id_comp _)
    naturality := fun _ _ _ => CostructuredArrow.hom_ext _ _ (Chart.Hom.ext rfl) }
  exact ⟨o,Zigzag.of_hom_inv a b⟩

theorem contract_equiv {I D : Type*} [Category* I] [Category* D] (e : I ≌ D)
    (h : ∃ o : D, Zigzag (𝟭 _) ((Functor.const _).obj o)) :
    ∃ o : I, Zigzag (𝟭 _) ((Functor.const _).obj o) := by
  obtain ⟨o,ho⟩ := h
  let W := (Functor.whiskeringLeft I D D).obj e.functor ⋙
    (Functor.whiskeringRight I D I).obj e.inverse
  have h₁ : 𝟭 I ⟶ W.obj (𝟭 D) := e.unitIso.hom
  have h₂ : W.obj ((Functor.const _).obj o) ⟶ (Functor.const I).obj (e.inverse.obj o) :=
    { app i := 𝟙 _
      naturality := fun i j g => by
        change e.inverse.map (𝟙 o) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
        rw [e.inverse.map_id] }
  exact ⟨_, (Zigzag.of_hom h₁).trans ((zigzag_obj_of_zigzag W ho).trans (.of_hom h₂))⟩

def chartProjection : SmallModel.{u} (Chart f) ⥤ SmallModel.{u} (X.AffineEtaleᵒᵖ) :=
  (equivSmallModel.{u} (Chart f)).inverse ⋙ forgetChart f ⋙
    (equivSmallModel.{u} (X.AffineEtaleᵒᵖ)).functor

theorem small_contract (t : SmallModel.{u} (X.AffineEtaleᵒᵖ)) :
    ∃ o : CostructuredArrow (chartProjection f) t, Zigzag (𝟭 _) ((Functor.const _).obj o) := by
  let e := equivSmallModel.{u} (X.AffineEtaleᵒᵖ)
  let p := (equivSmallModel.{u} (Chart f)).inverse
  let r := p ⋙ forgetChart f
  apply contract_equiv (CostructuredArrow.mapIso (S := r ⋙ e.functor) (e.counitIso.app t)).symm
  apply contract_equiv (CostructuredArrow.post r e.functor (e.inverse.obj t)).asEquivalence.symm
  exact contract_equiv (CostructuredArrow.pre p (forgetChart f) (e.inverse.obj t)).asEquivalence
    (contract f _)

theorem initial : (chartProjection f).Initial := by
  constructor
  intro t
  obtain ⟨o,h⟩ := small_contract f t
  have hz (x : CostructuredArrow (chartProjection f) t) : Zigzag x o :=
    zigzag_obj_of_zigzag ((evaluation _ _).obj x) h
  have : Nonempty (CostructuredArrow (chartProjection f) t) := ⟨o⟩
  have : IsPreconnected (CostructuredArrow (chartProjection f) t) :=
    zigzag_isPreconnected fun x y => (hz x).trans (hz y).symm
  exact ⟨⟩

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
open ADIV.Interpolation.HodgeTateSpectral

section
variable {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C]
    {I D : Type u} [SmallCategory I] [SmallCategory D]
    (R : Type u) [CommRing R] (J₀ : GrothendieckTopology C)
    (W : I ⥤ D) (e : D ≌ Cᵒᵖ)
local notation "emb" => ComplexShape.embeddingUpNat
def view : ((Sheaf J₀ (ModuleCat.{u} R))) ⥤ I ⥤ ((ModuleCat.{u} R)) :=
  (((sheafToPresheaf J₀ (ModuleCat.{u} R))) ⋙ (Functor.whiskeringLeft _ _ ((ModuleCat.{u} R))).obj e.functor) ⋙
    (Functor.whiskeringLeft _ _ ((ModuleCat.{u} R))).obj W

theorem view_preserves : PreservesFiniteLimits (view R J₀ W e) := by
  unfold view
  infer_instance
attribute [local instance] view_preserves

theorem view_additive : (view R J₀ W e).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ (view_preserves R J₀ W e)
attribute [local instance] view_additive

theorem injective_acyclic
    (h : ∀ t, ∃ o : CostructuredArrow W t, Zigzag (𝟭 _) ((Functor.const _).obj o))
    (P : (Sheaf J₀ (ModuleCat.{u} R))) (hp : Injective P) : (lim (J := I) (C := (ModuleCat.{u} R))).rightAcyclic ((view R J₀ W e).obj P) := by
  have : ((sheafToPresheaf J₀ (ModuleCat.{u} R))).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction J₀ _)
  let V := (Functor.whiskeringLeft _ _ ((ModuleCat.{u} R))).obj e.functor
  have : V.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (e.toAdjunction.whiskerLeft ((ModuleCat.{u} R)))
  have hp' : Injective (V.obj (((sheafToPresheaf J₀ (ModuleCat.{u} R))).obj P)) :=
    V.injective_obj_of_injective (((sheafToPresheaf J₀ (ModuleCat.{u} R))).injective_obj_of_injective hp)
  exact (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
    fun n hn => restriction_zero W (fun t _ => h t) (V.obj (((sheafToPresheaf J₀ (ModuleCat.{u} R))).obj P)) n hn

theorem acyclic_extend {Y B : Type (u+1)} [Category.{u+1} Y] [Category.{u} B] [Abelian Y] [Abelian B]
    [EnoughInjectives Y] (T : Y ⥤ B) [T.Additive] [PreservesFiniteLimits T]
    (K : CochainComplex Y ℕ) (ha : ∀ n, T.rightAcyclic (K.X n)) :
    ∀ n, T.rightAcyclic ((K.extend emb).X n) := by
  intro n
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro p hp
  cases n with
  | ofNat n =>
    let e := K.extendXIso emb (i := n) (i' := (n : ℤ)) rfl
    have h := (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T (K.X n)).mp (ha n) p hp
    exact h.of_iso ((T.rightDerived p).mapIso e)
  | negSucc n =>
    have hz : IsZero ((K.extend emb).X (.negSucc n)) :=
      K.isZero_extend_X emb _ (fun j => by simp only [ComplexShape.embeddingUpNat_f]; omega)
    have := hz.injective
    exact (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mp
      (T.rightAcyclic_of_injective _) p hp

def chartDiagram (K : CochainComplex ((Sheaf J₀ (ModuleCat.{u} R))) ℕ) :=
  (((view R J₀ W e).mapHomologicalComplex (.up ℕ)).obj K).asFunctor

theorem via_charts [W.Initial]
    (h : ∀ t, ∃ o : CostructuredArrow W t, Zigzag (𝟭 _) ((Functor.const _).obj o))
    (K : CochainComplex ((Sheaf J₀ (ModuleCat.{u} R))) ℕ) (ha : ∀ n, (view R J₀ W e).rightAcyclic (K.X n)) :
    Nonempty (DerivedCategory.Plus.ι.obj ((derivedGlobalSections R J₀).obj
      (DerivedCategory.Plus.Q.obj ⟨K.extend emb, 0, inferInstance⟩)) ≅
        derivedDiagram (chartDiagram R J₀ W e K)) := by
  let L := lim (J := I) (C := (ModuleCat.{u} R))
  let T := view R J₀ W e
  let g : globalSections R J₀ ≅ T ⋙ L :=
    Functor.isoWhiskerLeft ((sheafToPresheaf J₀ (ModuleCat.{u} R))) (Functor.Initial.limIso (W ⋙ e.functor)).symm
  let K' : CochainComplex.Plus ((Sheaf J₀ (ModuleCat.{u} R))) := ⟨K.extend emb, 0, inferInstance⟩
  let V := DerivedCategory.Plus.Q.obj K'
  let a := (Functor.rightDerivedFunctorPlusNatIso g).app V
  let b := (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic T L
    (injective_acyclic R J₀ W e h)).app V
  have hu : IsIso (T.rightDerivedFunctorPlusUnit.app K') :=
    GlobalCris.ADIVComparison.derivedUnit_of_acyclic T K' (acyclic_extend T K ha)
  let d : T.mapCochainComplexPlus.obj K' ≅
      (⟨(diagramComplex (chartDiagram R J₀ W e K)).extend emb, 0, inferInstance⟩ :
        CochainComplex.Plus (I ⥤ ((ModuleCat.{u} R)))) := ObjectProperty.isoMk _ (Functor.mapExtendIso T K emb)
  let u := (@asIso _ _ _ _ (T.rightDerivedFunctorPlusUnit.app K') hu).symm ≪≫
    DerivedCategory.Plus.Q.mapIso d
  exact ⟨DerivedCategory.Plus.ι.mapIso (a ≪≫ b ≪≫ L.rightDerivedFunctorPlus.mapIso u)⟩

end

section
variable {C : Type (u+1)} [Category.{u+1} C] [Abelian C] [EnoughInjectives C]
variable {I : Type u} [SmallCategory I]
open Stacks.Cohomology
private theorem chartSection_eval_acyclic (T : C ⥤ I ⥤ ModuleCat.{u} A) [T.Additive]
    [PreservesFiniteLimits T] (X : C)
    (h : ∀ i : I, ((T ⋙ (evaluation I _).obj i) ⋙ forget₂ _ Ab.{u}).rightAcyclic X) :
    T.rightAcyclic X := by
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro n hn
  apply (IsZero.iff_id_eq_zero _).mpr
  apply NatTrans.ext
  funext i
  let E := (evaluation I (ModuleCat.{u} A)).obj i
  let U := forget₂ (ModuleCat.{u} A) Ab.{u}
  let V := E ⋙ U
  have hz : IsZero (((T ⋙ V).rightDerived n).obj X) :=
    (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived (T ⋙ V) X).mp (h i) n hn
  obtain ⟨e⟩ := Stacks.Cohomology.rightDerived_comp_iso_of_preservesHomology T V n X
  apply U.map_injective
  exact (hz.of_iso e).eq_of_src _ _

end

end Masullo.PartII.Chapter2.ChartSections
end
noncomputable section

namespace Masullo.ADIV.TwistedComparison

open AlgebraicGeometry CategoryTheory Limits Opposite
open Masullo.PartII.Chapter2 CompletionBridge
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

local notation "A₀" => A ⧸ G.I
local notation "EtSite" => Scheme.AffineEtale.topology X

section Differential

open KaehlerDifferential
open Crystalline (leftWedge)
open exteriorPower (ιMulti)
open Stacks.DeRham.DifferentialDescent (sourceDeRham)

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
  {M V P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  [AddCommGroup P]

-- Scalars in the spanning set of forms may be absorbed in the coefficient.
private theorem model_tensor_ext {ι : Type u} (s : ι → V)
    (hs : Submodule.span R (Set.range s) = ⊤)
    (g h : M ⊗[R] V →+ P)
    (he : ∀ x i, g (x ⊗ₜ[R] s i) = h (x ⊗ₜ[R] s i)) : g = h := by
  ext z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul m v =>
    have hv : v ∈ Submodule.span R (Set.range s) := hs.symm ▸ Submodule.mem_top
    induction hv using Submodule.span_induction generalizing m with
    | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact he m i
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | smul a v _ hv => rw [← TensorProduct.smul_tmul, hv]

private theorem model_d_closed (j : ℕ) (t : Fin j → R) :
    deRhamDifferential (A := S) j (ιMulti R j (fun i => D S R (t i))) = 0 := by
  have h := deRhamDifferential_smul_ιMulti_D (A := S) (B := R) j (Fin.cons 1 t)
  simp only [Fin.cons_zero, Fin.cons_succ, one_smul] at h
  rw [h]
  exact (ιMulti R (j+1)).map_coord_zero (i := 0) (by
    rw [Fin.cons_zero, Derivation.map_one_eq_zero])

private theorem model_on_forms (c : TauCeti.ModuleConnection (D S R) M) (j : ℕ)
    (d : M ⊗[R] (⋀[R]^j Ω[R⁄S]) →+ M ⊗[R] (⋀[R]^(j+1) Ω[R⁄S]))
    (hd : ∀ t : Fin j → R, ∃ w : M ⊗[R] Ω[R⁄S] →+ M ⊗[R] (⋀[R]^(j+1) Ω[R⁄S]),
      (∀ v b, w (v ⊗ₜ[R] D S R b) =
        v ⊗ₜ[R] ιMulti R (j+1) (fun i => D S R ((Fin.cons b t : Fin (j+1) → R) i))) ∧
      ∀ v, d (v ⊗ₜ[R] ιMulti R j (fun i => D S R (t i))) = w (c v))
    (v : M) (ω : ⋀[R]^j Ω[R⁄S]) :
    d (v ⊗ₜ[R] ω) =
      TensorProduct.map LinearMap.id ((leftWedge j).flip ω) (c v) +
        v ⊗ₜ[R] deRhamDifferential (A := S) j ω := by
  let δ := Crystalline.connectionFormAddMap (LinearMap.id (R := R) (M := Ω[R⁄S]))
    (sourceDeRham S R).d Function.surjective_id (sourceDeRham S R).gen
    (M := M) ⟨c.toAddMonoidHom, c.leibniz⟩ j
  have hδ (m : M) (x : ⋀[R]^j Ω[R⁄S]) : δ (m ⊗ₜ[R] x) =
      TensorProduct.map LinearMap.id ((leftWedge j).flip x) (c m) +
        m ⊗ₜ[R] deRhamDifferential (A := S) j x := by rfl
  suffices d = δ by rw [this, hδ]
  apply model_tensor_ext _ (Crystalline.span_range_ιMulti_eq_top (D S R)
    (span_range_derivation S R) j)
  intro m t
  obtain ⟨w, hw, h⟩ := hd t
  rw [h, hδ, model_d_closed, TensorProduct.tmul_zero, add_zero]
  let a := ιMulti R j (fun i => D S R (t i))
  suffices w = (TensorProduct.map (LinearMap.id (M := M))
      ((leftWedge j).flip a)).toAddMonoidHom by exact DFunLike.congr_fun this _
  apply model_tensor_ext _ (span_range_derivation S R)
  intro x b
  rw [hw, LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.flip_apply, Crystalline.leftWedge_ιMulti]
  congr 2
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. On every affine étale object,
the rule on exact monomials gives the printed formula for arbitrary forms,
with the one-form of the connection on the left. -/
theorem etaleDR_differential {E : EtaleMIC f} (T : EtaleDR f E)
    (U : X.AffineEtale) (j : ℕ) :
    letI := (chartScalars f U).toAlgebra
    ∀ (v : fiber E.M U) (ω : ⋀[U.left.unop]^j Ω[U.left.unop⁄A₀]),
    T.s U (j+1) ((T.K.d j (j+1)).hom.app (op U)
      ((T.s U j).symm (v ⊗ₜ[U.left.unop] ω))) =
      TensorProduct.map LinearMap.id ((leftWedge j).flip ω) (E.D U v) +
        v ⊗ₜ[U.left.unop] deRhamDifferential (A := A₀) j ω := by
  let := (chartScalars f U).toAlgebra
  let d := (T.s U (j+1)).toAddMonoidHom.comp
    (((T.K.d j (j+1)).hom.app (op U)).hom.toAddMonoidHom.comp (T.s U j).symm.toAddMonoidHom)
  apply model_on_forms (E.D U) j d
  intro t
  obtain ⟨w, hw, h⟩ := T.differential U j t
  exact ⟨(T.s U (j+1)).toAddMonoidHom.comp w, hw, fun m => congrArg (T.s U (j+1)) (h m)⟩

end Differential

section EtaleForms

open KaehlerDifferential
open exteriorPower (ιMulti)
open scoped MonoidalCategory
open Stacks.DeRham.DifferentialDescent (sourceDeRham)

local notation "O" => affineEtaleRings X

-- Pull back ordinary relative forms before tensoring with the coefficient.
private def twisted_forms (U : X.AffineEtale) (j : ℕ) : ModuleCat.{u} U.left.unop :=
  letI := (chartScalars f U).toAlgebra
  ModuleCat.of U.left.unop (⋀[U.left.unop]^j Ω[U.left.unop⁄A₀])

private def twisted_pull {U V : X.AffineEtale} (g : V ⟶ U) (j : ℕ) :
    twisted_forms f U j ⟶ (ModuleCat.restrictScalars g.left.unop.hom).obj (twisted_forms f V j) :=
  letI := (chartScalars f U).toAlgebra
  letI := (chartScalars f V).toAlgebra
  letI := g.left.unop.hom.toAlgebra
  letI : IsScalarTower A₀ U.left.unop V.left.unop :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun (chartScalars_comp f g) a).symm
  let l := mapExteriorPower A₀ U.left.unop V.left.unop j
  ConcreteCategory.ofHom (C := ModuleCat.{u} U.left.unop) (X := twisted_forms f U j)
    (Y := (ModuleCat.restrictScalars g.left.unop.hom).obj (twisted_forms f V j))
    { toFun := l
      map_add' := l.map_add
      map_smul' := fun a x =>
        (l.map_smul a x).trans (algebraMap_smul V.left.unop a (l x)).symm }

private def twisted_exact (U : X.AffineEtale) {j : ℕ} (t : Fin j → U.left.unop) :
    twisted_forms f U j :=
  letI := (chartScalars f U).toAlgebra
  ιMulti U.left.unop j (fun i => D A₀ U.left.unop (t i))

private theorem twisted_pull_exact {U V : X.AffineEtale} (g : V ⟶ U) (j : ℕ)
    (t : Fin j → U.left.unop) :
    twisted_pull f g j (twisted_exact f U t) =
      twisted_exact f V (fun i => g.left.unop (t i)) := by
  let := (chartScalars f U).toAlgebra
  let := (chartScalars f V).toAlgebra
  let := g.left.unop.hom.toAlgebra
  have : IsScalarTower A₀ U.left.unop V.left.unop :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun (chartScalars_comp f g) a).symm
  exact (mapExteriorPower_ιMulti A₀ U.left.unop V.left.unop j
    (fun i => D A₀ U.left.unop (t i))).trans
    (congrArg (ιMulti V.left.unop j) (funext fun i => map_D A₀ A₀ U.left.unop V.left.unop (t i)))

private theorem twisted_forms_ext (U : X.AffineEtale) (j : ℕ)
    {P : ModuleCat.{u} U.left.unop} (a b : twisted_forms f U j ⟶ P)
    (h : ∀ t : Fin j → U.left.unop, a (twisted_exact f U t) = b (twisted_exact f U t)) :
    a = b := by
  let := (chartScalars f U).toAlgebra
  apply ModuleCat.hom_ext
  exact LinearMap.ext_on (Crystalline.span_range_ιMulti_eq_top (D A₀ U.left.unop)
    (span_range_derivation _ _) j) (by rintro _ ⟨t, rfl⟩; exact h t)

private def twisted_omega (j : ℕ) : PresheafOfModulesOfCommRing.{u} O :=
  PresheafOfModulesOfCommRing.mk (R := O) (fun U => twisted_forms f U.unop j)
    (fun g => twisted_pull f g.unop j)
    (fun U => twisted_forms_ext f U.unop j _ _ (fun t => twisted_pull_exact f (𝟙 U.unop) j t))
    (fun {U _ _} g h => twisted_forms_ext f U.unop j _ _ (fun t =>
      (twisted_pull_exact f (h.unop ≫ g.unop) j t).trans
        ((congrArg (twisted_pull f h.unop j) (twisted_pull_exact f g.unop j t)).trans
          (twisted_pull_exact f h.unop j _)).symm))

private theorem twisted_cart [Smooth f] (j : ℕ) : FiniteCartesian (O) (twisted_omega f j) := by
  refine ⟨fun U => ?_, fun {U V} g => ?_⟩
  · let := (chartScalars f U.unop).toAlgebra
    have : Algebra.Smooth A₀ U.unop.left.unop := etaleAlgebra_smooth f U.unop
    have : Module.Projective U.unop.left.unop Ω[U.unop.left.unop⁄A₀] :=
      Algebra.FormallySmooth.projective_kaehlerDifferential
    exact ⟨inferInstanceAs (Module.Finite U.unop.left.unop
      (⋀[U.unop.left.unop]^j Ω[U.unop.left.unop⁄A₀])), inferInstanceAs
      (Module.Projective U.unop.left.unop (⋀[U.unop.left.unop]^j Ω[U.unop.left.unop⁄A₀]))⟩
  · let := (chartScalars f U.unop).toAlgebra
    let := (chartScalars f V.unop).toAlgebra
    let := g.unop.left.unop.hom.toAlgebra
    have : IsScalarTower A₀ U.unop.left.unop V.unop.left.unop :=
      IsScalarTower.of_algebraMap_eq fun a =>
        (RingHom.congr_fun (chartScalars_comp f g.unop) a).symm
    have h : Etale ((Scheme.AffineEtale.Spec X).map g.unop).left := inferInstance
    have he : g.unop.left.unop.hom.Etale :=
      (HasRingHomProperty.Spec_iff (P := @Etale) (φ := g.unop.left.unop)).mp h
    have := he.toAlgebra
    have hb := DeRhamBaseChange.isBaseChange_exteriorPower
      (isBaseChange_of_formallyEtale A₀ U.unop.left.unop V.unop.left.unop) _
      (mapExteriorPower_ιMulti A₀ U.unop.left.unop V.unop.left.unop j)
    let e : (ModuleCat.extendScalars ((O).map g).hom).obj ((twisted_omega f j).obj U) ≅
        (twisted_omega f j).obj V := hb.equiv.toModuleIso
    have eq : chartPullback (O) (twisted_omega f j) g = e.hom := by
      apply ModuleCat.ExtendScalars.hom_ext
      intro x
      have hx := chartPullback_one_tmul (O) (twisted_omega f j) g x
      rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at hx
      exact hx.trans ((hb.equiv_tmul 1 x).trans (one_smul _ _)).symm
    rw [eq]
    infer_instance

variable (E : EtaleMIC f)

private def twisted_row [Smooth f] (j : ℕ) : Sheaf EtSite (ModuleCat.{u} A₀) := by
  let M : PresheafOfModulesOfCommRing.{u} O := E.M ⊗ twisted_omega f j
  have hc : FiniteCartesian (O) M := finiteCartesian_tensor _ E.cart (twisted_cart f j)
  let φ : Foundations.ChartSite.ScalarAction A₀ ((O) ⋙ forget₂ _ RingCat) :=
    { hom := fun U => chartScalars f U.unop
      map := fun g => chartScalars_comp f g.unop }
  refine ⟨φ.presheaf.obj M, Presheaf.isSheaf_of_isSheaf_comp _ _
    (forget₂ (ModuleCat.{u} A₀) AddCommGrpCat.{u}) ?_⟩
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  exact fun _ S hS => projective_sheafFor M hc S (affineEtaleRings_isSheaf X S hS)

variable [Smooth f]

private def twisted_monomial (U : X.AffineEtale) {j : ℕ} (v : fiber E.M U)
    (t : Fin j → U.left.unop) : (twisted_row f E j).obj.obj (op U) :=
  monoForm f E U v t

private theorem twisted_res {U V : X.AffineEtale} (g : V ⟶ U) (j : ℕ)
    (v : fiber E.M U) (t : Fin j → U.left.unop) :
    (twisted_row f E j).obj.map g.op (twisted_monomial f E U v t) =
      twisted_monomial f E V (E.M.map g.op v) (fun i => g.left.unop (t i)) := by
  let := (chartScalars f V).toAlgebra
  exact congrArg (fun ω : twisted_forms f V j =>
    (show fiber E.M V from E.M.map g.op v) ⊗ₜ[V.left.unop]
      (show ⋀[V.left.unop]^j Ω[V.left.unop⁄A₀] from ω)) (twisted_pull_exact f g j t)

private def twisted_d (U : X.AffineEtale) (j : ℕ) :
    (twisted_row f E j).obj.obj (op U) ⟶ (twisted_row f E (j+1)).obj.obj (op U) :=
  letI := (chartScalars f U).toAlgebra
  ConcreteCategory.ofHom (C := ModuleCat.{u} A₀) (X := (twisted_row f E j).obj.obj (op U))
    (Y := (twisted_row f E (j+1)).obj.obj (op U))
    (Crystalline.connectionFormLinearMap
      (LinearMap.id (R := U.left.unop) (M := Ω[U.left.unop⁄A₀])) (sourceDeRham A₀ U.left.unop).d
      Function.surjective_id (sourceDeRham A₀ U.left.unop).gen (M := fiber E.M U)
      ⟨(E.D U).toAddMonoidHom, (E.D U).leibniz⟩ j)

private def twisted_w (U : X.AffineEtale) {j : ℕ} (t : Fin j → U.left.unop) :
    letI := (chartScalars f U).toAlgebra
    fiber E.M U ⊗[U.left.unop] Ω[U.left.unop⁄A₀] →+
      (twisted_row f E (j+1)).obj.obj (op U) :=
  letI := (chartScalars f U).toAlgebra
  (TensorProduct.map (LinearMap.id (M := fiber E.M U))
    ((Crystalline.leftWedge j).flip (ιMulti U.left.unop j
      (fun i => D A₀ U.left.unop (t i))))).toAddMonoidHom

private theorem twisted_w_apply (U : X.AffineEtale) {j : ℕ} (t : Fin j → U.left.unop)
    (v : fiber E.M U) (b : U.left.unop) :
    letI := (chartScalars f U).toAlgebra
    twisted_w f E U t (v ⊗ₜ[U.left.unop] D A₀ U.left.unop b) =
      twisted_monomial f E U v (Fin.cons b t) := by
  let := (chartScalars f U).toAlgebra
  have he : (Crystalline.leftWedge j).flip
      (ιMulti U.left.unop j (fun i => D A₀ U.left.unop (t i))) (D A₀ U.left.unop b) =
      ιMulti U.left.unop (j+1) (fun i => D A₀ U.left.unop ((Fin.cons b t : Fin (j+1) → _) i)) := by
    rw [LinearMap.flip_apply, Crystalline.leftWedge_ιMulti]
    apply congrArg
    funext i
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  exact congrArg (fun a => v ⊗ₜ[U.left.unop] a) he

private theorem twisted_d_apply (U : X.AffineEtale) {j : ℕ} (t : Fin j → U.left.unop)
    (v : fiber E.M U) :
    twisted_d f E U j (twisted_monomial f E U v t) = twisted_w f E U t (E.D U v) := by
  let := (chartScalars f U).toAlgebra
  let ω := ιMulti U.left.unop j (fun i => D A₀ U.left.unop (t i))
  let a := TensorProduct.map LinearMap.id ((Crystalline.leftWedge j).flip ω) (E.D U v)
  have e : a + v ⊗ₜ[U.left.unop] deRhamDifferential (A := A₀) j ω = a := by
    rw [model_d_closed, TensorProduct.tmul_zero, add_zero]
  exact e

private theorem twisted_ext (U : X.AffineEtale) (j : ℕ) {P : ModuleCat.{u} A₀}
    (a b : (twisted_row f E j).obj.obj (op U) ⟶ P)
    (h : ∀ (v : fiber E.M U) (t : Fin j → U.left.unop),
      a (twisted_monomial f E U v t) = b (twisted_monomial f E U v t)) : a = b := by
  let := (chartScalars f U).toAlgebra
  have e := model_tensor_ext (M := fiber E.M U) _ (Crystalline.span_range_ιMulti_eq_top
    (D A₀ U.left.unop) (span_range_derivation _ _) j)
    a.hom.toAddMonoidHom b.hom.toAddMonoidHom h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  exact DFunLike.congr_fun e v

private theorem twisted_comm {U V : X.AffineEtale} (g : V ⟶ U) (j : ℕ) :
    (twisted_row f E j).obj.map g.op ≫ twisted_d f E V j =
      twisted_d f E U j ≫ (twisted_row f E (j+1)).obj.map g.op := by
  let := (chartScalars f U).toAlgebra
  let := (chartScalars f V).toAlgebra
  apply twisted_ext f E U j
  intro v t
  obtain ⟨e, he, hn⟩ := E.natural g
  let t' : Fin j → V.left.unop := fun i => g.left.unop (t i)
  let r := ((twisted_row f E (j+1)).obj.map g.op).hom.toAddMonoidHom
  have h : (twisted_w f E V t').comp e = r.comp (twisted_w f E U t) := by
    apply model_tensor_ext _ (span_range_derivation A₀ U.left.unop)
    intro m b
    let y : fiber E.M V := E.M.map g.op m
    have ht : (Fin.cons (g.left.unop b) t' : Fin (j+1) → V.left.unop) =
        fun i => g.left.unop ((Fin.cons b t : Fin (j+1) → U.left.unop) i) := by
      funext i
      cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, t']
    refine (congrArg (twisted_w f E V t') (he m b)).trans ?_
    refine (twisted_w_apply f E V t' y (g.left.unop b)).trans ?_
    refine (congrArg (twisted_monomial f E V (j := j+1) y) ht).trans ?_
    refine (twisted_res f E g (j+1) m (Fin.cons b t)).symm.trans ?_
    exact congrArg r (twisted_w_apply f E U t m b).symm
  refine (congrArg (twisted_d f E V j) (twisted_res f E g j v t)).trans ?_
  refine (twisted_d_apply f E V t' (E.M.map g.op v)).trans ?_
  refine (congrArg (twisted_w f E V t') (hn v).symm).trans ?_
  refine (DFunLike.congr_fun h (E.D U v)).trans ?_
  exact congrArg r (twisted_d_apply f E U t v).symm

private def twisted_diff (j : ℕ) : twisted_row f E j ⟶ twisted_row f E (j+1) :=
  ObjectProperty.homMk
    { app := fun U => twisted_d f E U.unop j
      naturality := fun _ _ g => twisted_comm f E g.unop j }

-- Pair off the two possible orders of differentiation, including in characteristic two.
private theorem twisted_cancel {M : Type*} [AddCommGroup M] {d : ℕ}
    (a : Fin d → Fin d → M) (hdiag : ∀ i, a i i = 0) (hsym : ∀ i j, a i j + a j i = 0) :
    ∑ i : Fin d, ∑ j : Fin d, a i j = 0 := by
  induction d with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hsplit : ∀ i : Fin n, ∑ j : Fin (n + 1), a i.succ j =
        a i.succ 0 + ∑ j : Fin n, a i.succ j.succ := fun i ↦ Fin.sum_univ_succ _
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Fin.sum_univ_succ, hdiag 0, zero_add]
    have hrest : ∑ i : Fin n, ∑ j : Fin n, a i.succ j.succ = 0 :=
      ih (fun i j ↦ a i.succ j.succ) (fun i ↦ hdiag i.succ) (fun i j ↦ hsym i.succ j.succ)
    rw [hrest, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ hsym 0 i.succ

private theorem twisted_pair (U : X.AffineEtale) (j : ℕ) (v : fiber E.M U)
    (t : Fin j → U.left.unop) (a b : U.left.unop) :
    let p := fun x y : U.left.unop => twisted_monomial f E U v (j := j+2) (Fin.cons x (Fin.cons y t))
    p a a = 0 ∧ p a b + p b a = 0 := by
  let := (chartScalars f U).toAlgebra
  let z (x y : U.left.unop) : Fin (j+2) → Ω[U.left.unop⁄A₀] :=
    fun i => D A₀ U.left.unop ((Fin.cons x (Fin.cons y t) : Fin (j+2) → U.left.unop) i)
  let m := ιMulti U.left.unop (j+2) (M := Ω[U.left.unop⁄A₀])
  have h0 : m (z a a) = 0 := m.map_eq_zero_of_eq _ (i := 0) (j := 1) (by
    simp only [z, Fin.cons_zero, Fin.cons_one]) Fin.zero_ne_one
  have hs : z a b = (z b a) ∘ Equiv.swap (0 : Fin (j+2)) 1 := by
    funext i
    cases i using Fin.cases with
    | zero => simp only [Function.comp_apply, Equiv.swap_apply_left, z, Fin.cons_zero, Fin.cons_one]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp only [Fin.succ_zero_eq_one, Function.comp_apply, Equiv.swap_apply_right,
          z, Fin.cons_zero, Fin.cons_one]
      | succ i =>
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (Fin.succ_succ_ne_one _)]
        simp only [z, Fin.cons_succ]
  have h1 : m (z a b) + m (z b a) = 0 := by
    rw [hs, m.map_swap _ (Fin.zero_ne_one : (0 : Fin (j+2)) ≠ 1), neg_add_cancel]
  exact ⟨(congrArg (fun ω => v ⊗ₜ[U.left.unop] ω) h0).trans (TensorProduct.tmul_zero _ _),
    (TensorProduct.tmul_add _ _ _).symm.trans
      ((congrArg (fun ω => v ⊗ₜ[U.left.unop] ω) h1).trans (TensorProduct.tmul_zero _ _))⟩

private theorem twisted_square_frame (U : X.AffineEtale) (j : ℕ)
    (d : ℕ) (u : Fin d → U.left.unop)
    (hu : letI := (chartScalars f U).toAlgebra
          letI := (MvPolynomial.aeval (R := A₀) u).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A₀) U.left.unop) :
    twisted_d f E U j ≫ twisted_d f E U (j+1) = 0 := by
  let := (chartScalars f U).toAlgebra
  obtain ⟨θ, hθ, hc, -⟩ := E.flatPD U d u hu
  apply twisted_ext f E U j
  intro v t
  have hd {k : ℕ} (w : fiber E.M U) (r : Fin k → U.left.unop) :
      twisted_d f E U k (twisted_monomial f E U w r) =
        ∑ i, twisted_monomial f E U (θ i w) (j := k+1) (Fin.cons (u i) r) := by
    rw [twisted_d_apply, hθ w, map_sum]
    exact Finset.sum_congr rfl fun i _ => twisted_w_apply f E U r _ _
  let y (i : Fin d) := twisted_monomial f E U (θ i v) (j := j+1) (Fin.cons (u i) t)
  refine (congrArg (twisted_d f E U (j+1)) (hd v t)).trans
    ((map_sum (twisted_d f E U (j+1)).hom y Finset.univ).trans ?_)
  refine (Finset.sum_congr rfl (fun i _ => hd (θ i v) (k := j+1) (Fin.cons (u i) t))).trans ?_
  refine twisted_cancel (fun i l => twisted_monomial f E U (θ l (θ i v))
    (j := j+2) (Fin.cons (u l) (Fin.cons (u i) t))) (fun i =>
      (twisted_pair f E U j _ t (u i) (u i)).1) ?_
  intro i l
  rw [hc i l v]
  exact (twisted_pair f E U j _ t (u l) (u i)).2

-- Standard smooth principal opens suffice to test the vanishing of a sheaf map.
private theorem twisted_local {P Q : Sheaf EtSite (ModuleCat.{u} A₀)} (q : P ⟶ Q)
    (h : ∀ U : X.AffineEtale, (chartScalars f U).IsStandardSmooth → q.hom.app (op U) = 0) :
    q = 0 := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  let W := U.unop
  let S : Sieve W :=
    { arrows := fun V g => q.hom.app (op W) ≫ Q.obj.map g.op = 0
      downward_closed := by
        intro V T g hg i
        rw [op_comp, Q.obj.map_comp, ← Category.assoc, hg, zero_comp] }
  have hs : S ∈ Scheme.AffineEtale.topology X W := by
    apply (EtaleChart.mem_affineEtale_topology W S).mpr
    intro x
    let := (chartScalars f W).toAlgebra
    have : Algebra.Smooth A₀ W.left.unop := etaleAlgebra_smooth f W
    obtain ⟨s, hspan, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth A₀ W.left.unop
    obtain ⟨r, hr, hx⟩ : ∃ r ∈ s, r ∉ x.asIdeal := by
      by_contra! hn
      exact x.isPrime.ne_top (top_unique (hspan.ge.trans (Ideal.span_le.mpr hn)))
    let p := CommRingCat.ofHom (algebraMap W.left.unop (Localization.Away r))
    have : Etale W.hom := W.prop
    let V := Scheme.AffineEtale.mk (Spec.map p ≫ W.hom)
    let i : V ⟶ W := MorphismProperty.CostructuredArrow.homMk p.op trivial rfl
    have he : (chartScalars f V).IsStandardSmooth := by
      rw [← chartScalars_comp f i]
      exact RingHom.isStandardSmooth_algebraMap.mpr (hstd r hr)
    refine ⟨V, i, (q.hom.naturality i.op).symm.trans ?_,
      (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).ge hx⟩
    rw [h V he, comp_zero]
  refine Q.property.hom_ext ⟨S, hs⟩ (q.hom.app (op W)) 0 ?_
  rintro ⟨V, i, hi⟩
  exact Eq.trans hi zero_comp.symm

private theorem twisted_square (j : ℕ) : twisted_diff f E j ≫ twisted_diff f E (j+1) = 0 := by
  apply twisted_local f
  intro U hu
  let := (chartScalars f U).toAlgebra
  obtain ⟨d, φ, hφ, he⟩ := hu.exists_etale_mvPolynomial
  let t : Fin d → U.left.unop := fun i => φ (MvPolynomial.X i)
  have e : (MvPolynomial.aeval (R := A₀) t).toRingHom = φ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact (MvPolynomial.aeval_C (R := A₀) t a).trans (RingHom.congr_fun hφ a).symm
    · intro i
      exact MvPolynomial.aeval_X (R := A₀) t i
  apply twisted_square_frame f E U j d t
  have ht : (MvPolynomial.aeval (R := A₀) t).toRingHom.Etale := e.symm ▸ he
  exact ht.toAlgebra

end EtaleForms

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Existence of the complex of
étale sheaves with the prescribed sections, restrictions and differential. -/
def canonical [Smooth f] (E : EtaleMIC f) : EtaleDR f E := by
  let K := CochainComplex.of (twisted_row f E) (twisted_diff f E) (twisted_square f E)
  refine { K := K, s := fun U j => AddEquiv.refl ((twisted_row f E j).obj.obj (op U)),
            scalar := fun _ _ _ _ => rfl, res := fun g j v t => twisted_res f E g j v t,
            differential := ?_ }
  intro U j t
  let := (chartScalars f U).toAlgebra
  refine ⟨twisted_w f E U t, twisted_w_apply f E U t, fun v => ?_⟩
  have h : K.d j (j+1) = twisted_diff f E j := CochainComplex.of_d _ _ _
  exact (congrArg (fun a : twisted_row f E j ⟶ twisted_row f E (j+1) =>
    a.hom.app (op U) (monoForm f E U v t)) h).trans (twisted_d_apply f E U t v)

section Maps

variable {f} {E E' : EtaleMIC f} (T : EtaleDR f E) (T' : EtaleDR f E') (b : E.M ⟶ E'.M)

-- Equality on étale sections is detected by the monomials v ⊗ dt₁ ∧ ⋯ ∧ dtⱼ.
private theorem model_ext (U : X.AffineEtale) (j : ℕ) {P : ModuleCat.{u} A₀}
    (g h : (T.K.X j).obj.obj (op U) ⟶ P)
    (he : ∀ (v : fiber E.M U) (t : Fin j → U.left.unop),
      g ((T.s U j).symm (monoForm f E U v t)) = h ((T.s U j).symm (monoForm f E U v t))) :
    g = h := by
  let := (chartScalars f U).toAlgebra
  have eq := model_tensor_ext _ (Crystalline.span_range_ιMulti_eq_top
    (KaehlerDifferential.D A₀ U.left.unop) (KaehlerDifferential.span_range_derivation _ _) j)
    (g.hom.toAddMonoidHom.comp (T.s U j).symm.toAddMonoidHom)
    (h.hom.toAddMonoidHom.comp (T.s U j).symm.toAddMonoidHom) he
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (T.s U j).symm.surjective x
  exact DFunLike.congr_fun eq y

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Extension of a coefficient
map by the identity on the exterior power, in étale sections. -/
def formMapApp (U : X.AffineEtale) (j : ℕ) :
    (T.K.X j).obj.obj (op U) ⟶ (T'.K.X j).obj.obj (op U) :=
  letI := (chartScalars f U).toAlgebra
  let φ : fiber E.M U →ₗ[U.left.unop] fiber E'.M U := (b.app (op U)).hom
  let l := φ.rTensor (⋀[U.left.unop]^j Ω[U.left.unop⁄A₀])
  ModuleCat.ofHom
    { toFun := fun x => (T'.s U j).symm (l (T.s U j x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun a x => by
        apply (T'.s U j).injective
        rw [RingHom.id_apply, T'.scalar, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
          T.scalar, map_smul] }

/-- In tensor coordinates the map is the given coefficient map tensored with the identity. -/
theorem formMapApp_sections (U : X.AffineEtale) (j : ℕ) :
    letI := (chartScalars f U).toAlgebra
    ∀ x, T'.s U j (formMapApp T T' b U j x) =
      (show fiber E.M U →ₗ[U.left.unop] fiber E'.M U from (b.app (op U)).hom).rTensor
        (⋀[U.left.unop]^j Ω[U.left.unop⁄A₀]) (T.s U j x) :=
  fun _ => AddEquiv.apply_symm_apply _ _

private theorem model_mono (U : X.AffineEtale) (j : ℕ) (v : fiber E.M U)
    (t : Fin j → U.left.unop) :
    formMapApp T T' b U j ((T.s U j).symm (monoForm f E U v t)) =
      (T'.s U j).symm (monoForm f E' U (b.app (op U) v) t) := by
  apply (T'.s U j).injective
  rw [formMapApp_sections, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rfl

private theorem model_res {U V : X.AffineEtale} (g : V ⟶ U) (j : ℕ)
    (v : fiber E.M U) (t : Fin j → U.left.unop) :
    (T.K.X j).obj.map g.op ((T.s U j).symm (monoForm f E U v t)) =
      (T.s V j).symm (monoForm f E V (E.M.map g.op v) (fun i => g.left.unop (t i))) :=
  (T.s V j).eq_symm_apply.mpr (T.res g j v t)

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The induced map of sheaves
in degree j respects every restriction in the affine étale basis. -/
def formMap (j : ℕ) : T.K.X j ⟶ T'.K.X j :=
  ObjectProperty.homMk
    { app := fun U => formMapApp T T' b U.unop j
      naturality := by
        intro U V g
        apply model_ext T U.unop j
        intro v t
        rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
        erw [model_res T g.unop j v t, model_mono, model_mono, model_res T' g.unop]
        exact congrArg (fun z => (T'.s V.unop j).symm (monoForm f E' V.unop z
          (fun i => g.unop.left.unop (t i)))) (PresheafOfModules.naturality_apply b g v) }

/-- The coefficient identity acts as the identity in every degree. -/
theorem formMap_id (j : ℕ) : formMap T T (𝟙 E.M) j = 𝟙 (T.K.X j) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply model_ext T U.unop j
  intro v t
  change formMapApp T T (𝟙 E.M) U.unop j _ = _
  rw [model_mono]
  rfl

/-- Composition on forms holds even when the middle complex is represented
by a separately chosen étale model. -/
theorem formMap_comp {E'' : EtaleMIC f} (T'' : EtaleDR f E'') (a : E'.M ⟶ E''.M) (j : ℕ) :
    formMap T T' b j ≫ formMap T' T'' a j = formMap T T'' (b ≫ a) j := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply model_ext T U.unop j
  intro v t
  change formMapApp T' T'' a U.unop j (formMapApp T T' b U.unop j _) =
    formMapApp T T'' (b ≫ a) U.unop j _
  rw [model_mono]
  erw [model_mono T' T'' a U.unop j (b.app (op U.unop) v) t]
  rw [model_mono]
  rfl

private theorem model_comm (U : X.AffineEtale) (j : ℕ)
    (hb : letI := (chartScalars f U).toAlgebra
          (E.D U).IsHorizontal (E'.D U) (b.app (op U)).hom) :
    formMapApp T T' b U j ≫ (T'.K.d j (j+1)).hom.app (op U) =
      (T.K.d j (j+1)).hom.app (op U) ≫ formMapApp T T' b U (j+1) := by
  let := (chartScalars f U).toAlgebra
  apply model_ext T U j
  intro v t
  apply (T'.s U (j+1)).injective
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, model_mono, formMapApp_sections]
  let ω := exteriorPower.ιMulti U.left.unop j (fun i => KaehlerDifferential.D A₀ U.left.unop (t i))
  let l : fiber E.M U →ₗ[U.left.unop] fiber E'.M U := (b.app (op U)).hom
  have h : E'.D U (l v) = l.rTensor _ (E.D U v) :=
    (TauCeti.ModuleConnection.isHorizontal_iff _ _ _).mp hb v
  erw [etaleDR_differential f T' U j (l v) ω, etaleDR_differential f T U j v ω, h]
  rw [map_add, LinearMap.rTensor_tmul, LinearMap.map_rTensor, LinearMap.rTensor_map,
    LinearMap.id_comp, LinearMap.comp_id]

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. A horizontal map tensored
with the identity on forms is a chain map of étale sheaves. -/
def etaleDRMap (hb : ∀ U : X.AffineEtale,
    letI := (chartScalars f U).toAlgebra
    (E.D U).IsHorizontal (E'.D U) (b.app (op U)).hom) : T.K ⟶ T'.K where
  f := formMap T T' b
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    exact model_comm T T' b U.unop i (hb U.unop)

/-- Changing the model of the complex of a fixed étale connection.
Both directions act by the identity in the given tensor coordinates. -/
def etaleDRIso (S : EtaleDR f E) : T.K ≅ S.K where
  hom := etaleDRMap T S (𝟙 E.M) (fun U =>
    let := (chartScalars f U).toAlgebra
    (E.D U).isHorizontal_id)
  inv := etaleDRMap S T (𝟙 E.M) (fun U =>
    let := (chartScalars f U).toAlgebra
    (E.D U).isHorizontal_id)
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro j
    change formMap T S (𝟙 E.M) j ≫ formMap S T (𝟙 E.M) j = 𝟙 _
    rw [formMap_comp, Category.id_comp, formMap_id]
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro j
    change formMap S T (𝟙 E.M) j ≫ formMap T S (𝟙 E.M) j = 𝟙 _
    rw [formMap_comp, Category.id_comp, formMap_id]

end Maps

/-- Hypercohomology of nonnegative complexes on the small étale site. -/
def etaleHypercohomology (B : Type u) [CommRing B] (Y : Scheme.{u}) :
    CochainComplex (Sheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} B)) ℕ ⥤
      DerivedCategory (ModuleCat.{u} B) :=
  (CochainComplex.plus (Sheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} B))).lift
    (ComplexShape.embeddingUpNat.extendFunctor _)
    (fun K => ⟨0, (inferInstance :
      CochainComplex.IsStrictlyGE (K.extend ComplexShape.embeddingUpNat) 0)⟩) ⋙
    DerivedCategory.Plus.Q ⋙ derivedGlobalSections B (Scheme.AffineEtale.topology Y) ⋙
    DerivedCategory.Plus.ι

open PartII.Chapter2.ChartSections Interpolation.HodgeTateSpectral
attribute [local instance] view_additive view_preserves
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
variable [Smooth f] (E : EtaleMIC f)

theorem row_acyclic (n : ℕ) :
    (view A₀ EtSite (chartProjection f) (equivSmallModel.{u} (X.AffineEtaleᵒᵖ)).symm).rightAcyclic
      ((canonical f E).K.X n) := by
  have h := finiteCartesian_tensor _ E.cart (twisted_cart f n)
  apply chartSection_eval_acyclic
  intro i
  let U := ((equivSmallModel.{u} X.AffineEtaleᵒᵖ).inverse.obj ((chartProjection f).obj i)).unop
  exact OnAffine.acyclic U _ h (twisted_row f E n) (Iso.refl _)

def twistedDiagram :=
  chartDiagram A₀ EtSite (chartProjection f) (equivSmallModel.{u} X.AffineEtaleᵒᵖ).symm
    (canonical f E).K

theorem twisted_comparison :
    Nonempty (EtaleDR f E) ∧ ∀ T : EtaleDR f E,
      Nonempty (derivedDiagram (twistedDiagram f E) ≅ etaleDRSections f T) := by
  have := initial f
  obtain ⟨d⟩ := via_charts A₀ EtSite (chartProjection f) (equivSmallModel.{u} X.AffineEtaleᵒᵖ).symm
    (small_contract f) (canonical f E).K (row_acyclic f E)
  exact ⟨⟨canonical f E⟩, fun T => ⟨d.symm ≪≫
    (etaleHypercohomology A₀ X).mapIso (etaleDRIso (canonical f E) T)⟩⟩

@[expose] public def direct {H : EtaleMIC f} (T : EtaleDR f H) :
    Chart f ⥤ CochainComplex (ModuleCat.{u} A₀) ℕ :=
  forgetChart f ⋙ (((sheafToPresheaf EtSite (ModuleCat.{u} A₀)).mapHomologicalComplex
    (.up ℕ)).obj T.K).asFunctor

public theorem comparison :
    ∃ S : EtaleDR f E, ∀ T : EtaleDR f E,
      Nonempty (derivedDiagram ((equivSmallModel.{u} (Chart f)).inverse ⋙ direct f S) ≅
        etaleDRSections f T) := by
  let L := (equivSmallModel.{u} (Chart f)).inverse
  let a := equivSmallModel.{u} X.AffineEtaleᵒᵖ
  let P := (((sheafToPresheaf EtSite (ModuleCat.{u} A₀)).mapHomologicalComplex
    (.up ℕ)).obj (canonical f E).K).asFunctor
  let e : L ⋙ direct f (canonical f E) ≅ twistedDiagram f E :=
    Functor.isoWhiskerLeft (L ⋙ forgetChart f) (Functor.isoWhiskerRight a.unitIso P)
  obtain ⟨w⟩ := PDProjection.derivedDiagram_quasiIso e.hom (fun i => by infer_instance)
  exact ⟨canonical f E, fun T => ⟨w ≪≫ ((twisted_comparison f E).2 T).some⟩⟩

end Masullo.ADIV.TwistedComparison
