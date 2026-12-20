module

import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
public import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence
public import Masullo.Foundations.ChartSite.FibreAcyclicity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Exactness
import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleAbelianSheaves
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.RightDerivedSectionsEssentiallySmall
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.InjectiveModuleSheafAcyclicityAtMorphismUniverse
import StacksFrontier.CategoryTheory.Sites.Modules.ModuleSheavesAsConstantRingModules
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen

/-! # Acyclicity on the small affine étale site

Use the small étale site of the source of each chart to test acyclicity.
The slice comparison follows Part I, Chapter 3, EtaleDescent.Affine.EtaleSlice
with coefficients in the morphism universe. The transfer from base modules
to abelian sheaves follows Foundations.ChartSite.FibreAcyclicity.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Basis

universe u
open Masullo.Foundations.ChartSite Masullo.ADIV
open Stacks.Cohomology Stacks.Cohomology.FreeYonedaUnivLE
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Etale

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
    mono_sigmaMap.{u, u} p fun φ ↦ (NatTrans.mono_iff_mono_app a).mp inferInstance _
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
  have := Adjunction.leftAdjoint_preservesColimits.{u, u} adj
  exact PreservesColimitsOfSize.preservesFiniteColimits.{u, u} _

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

section
variable {X : Scheme.{u}} (U : X.Etale)

private def restrictEtale :
    Sheaf X.smallEtaleTopology Ab.{u} ⥤ Sheaf U.left.smallEtaleTopology Ab.{u} :=
  have : (smallEtaleCompose U.hom).IsContinuous U.left.smallEtaleTopology X.smallEtaleTopology :=
    smallEtaleCompose_isContinuous U.hom
  (smallEtaleCompose U.hom).sheafPushforwardContinuous Ab.{u}
    U.left.smallEtaleTopology X.smallEtaleTopology

private theorem sliceAcyclic (F : Sheaf X.smallEtaleTopology Ab.{u})
    (h : (sheafToPresheaf _ Ab.{u} ⋙ (evaluation _ _).obj
      (op (Scheme.Etale.mk (𝟙 U.left)))).rightAcyclic ((restrictEtale U).obj F)) :
    (sheafToPresheaf _ Ab.{u} ⋙ (evaluation _ _).obj (op U)).rightAcyclic F := by
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro n hn
  let e : Scheme.Etale.mk (𝟙 U.left ≫ U.hom) ≅ U :=
    MorphismProperty.Over.isoMk (Iso.refl _) rfl
  have hi : Sheaf.H'.{u} F n U ≅
      Sheaf.H'.{u} ((restrictEtale U).obj F) n (Scheme.Etale.mk (𝟙 U.left)) :=
    (F.cohomologyPresheaf.{u} n).mapIso e.op ≪≫
      compareSections U.hom F n (Scheme.Etale.mk (𝟙 U.left))
  exact ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mp h n hn).of_iso
    (rightDerivedSheafToPresheafEvaluationIsoSheafCohomology X.smallEtaleTopology F n U ≪≫ hi ≪≫
      (rightDerivedSheafToPresheafEvaluationIsoSheafCohomology U.left.smallEtaleTopology
        ((restrictEtale U).obj F) n (Scheme.Etale.mk (𝟙 U.left))).symm)

end

variable {A : Type u} [CommRing A]
private theorem injective_equiv {B C : Type*} [Category* B] [Category* C]
    (e : B ≌ C) (X : B) (hX : Injective X) : Injective (e.functor.obj X) :=
  e.symm.toAdjunction.map_injective X hX

section Coefficients

open Stacks.ConstantRingModules Stacks.Cohomology

variable (A) {C : Type*} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J RingCat.{u}] [J.WEqualsLocallyBijective RingCat.{u}]
    [HasSheafify J Ab.{u}] [J.WEqualsLocallyBijective Ab.{u}]
    [J.HasSheafCompose (forget₂ (ModuleCat.{u} A) Ab.{u})]

private theorem forget_exact :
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

private theorem forget_acyclic (U : C) (X : Sheaf J (ModuleCat.{u} A)) (hX : Injective X) :
    (sheafToPresheaf J Ab.{u} ⋙ (evaluation _ _).obj (op U)).rightAcyclic
      ((sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})).obj X) := by
  let e := constantModuleSheafEquivalence.{u} A J
  let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
  have : Injective (e.inverse.obj X) := injective_equiv e.symm X hX
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  rintro (_ | q) hp
  · exact (Nat.lt_irrefl _ hp).elim
  exact IsZero.of_iso
    (InjectiveModuleSheafAcyclicity.isZero_rightDerived_sections_toSheaf_succAtMorphismUniverse.{u}
      J (constantRingSheaf A J) (e.inverse.obj X) U q)
    (((sheafSections J Ab.{u}).obj (op U)).rightDerived (q + 1) |>.mapIso
      (F.mapIso (e.counitIso.app X).symm))

end Coefficients

private local instance composeAb (S : Scheme.{u}) :
    S.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} A) Ab.{u}) where
  isSheaf P hP := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab.{u})
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget (ModuleCat.{u} A)) P hP)

private theorem transfer {B E H : Type*} [Category* B] [Category* E] [Category* H]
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


section
variable {X : Scheme.{u}}
local notation "J" => Scheme.AffineEtale.topology X
private theorem affineAcyclic (P : Sheaf J (ModuleCat.{u} A))
    (h : ∀ U : X.AffineEtale, (sheafToPresheaf X.smallEtaleTopology Ab.{u} ⋙
      (evaluation _ _).obj (op ((Scheme.AffineEtale.Spec X).obj U))).rightAcyclic
        (((Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)).functor ⋙
          sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{u} A) Ab.{u})).obj P)) :
    (sheafToPresheaf J (ModuleCat.{u} A)).rightAcyclic P := by
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro n hn
  apply (Functor.isZero_iff _).mpr
  intro W
  let U := W.unop
  let E := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)
  let L := sheafToPresheaf J (ModuleCat.{u} A)
  let F := E.functor ⋙ sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{u} A) Ab.{u})
  let G := sheafToPresheaf X.smallEtaleTopology Ab.{u} ⋙
      (evaluation _ _).obj (op ((Scheme.AffineEtale.Spec X).obj U))
  let D := (evaluation _ (ModuleCat.{u} A)).obj W ⋙ (forget₂ (ModuleCat.{u} A) Ab.{u})
  have hF := forget_exact A X.smallEtaleTopology
  have := hF.1
  have := hF.2
  have : PreservesFiniteLimits F := by dsimp only [F]; infer_instance
  have : PreservesFiniteColimits F := by dsimp only [F]; infer_instance
  have : F.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ ‹PreservesFiniteLimits F›
  let e : L ⋙ D ≅ F ⋙ G := Functor.isoWhiskerRight E.unitIso (L ⋙ D)
  have ha := transfer F G (L ⋙ D) e
    (fun M hM => forget_acyclic A X.smallEtaleTopology ((Scheme.AffineEtale.Spec X).obj U) _
      (injective_equiv E M hM)) P (h U)
  have hz := ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mp ha n hn).of_iso
    ((ModuleComparison.rightDerivedCompIso L D _ (Iso.refl _) n).app P)
  rw [IsZero.iff_id_eq_zero]
  apply ((forget₂ (ModuleCat.{u} A) Ab.{u})).map_injective
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact hz.eq_of_src _ _
end

section
open scoped TensorProduct ChangeOfRings
variable {X : Scheme.{u}} (M : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X))
local notation "Λ" => affineEtaleRings X

private theorem pullbackTensor {T W : X.AffineEtaleᵒᵖ} (g : T ⟶ W)
    (b : (Λ).obj W) (x : M.obj T) :
    chartPullback (Λ) M g (b ⊗ₜ[(Λ).obj T, ((Λ).map g).hom] x) =
      b • M.map g x := by
  have h := chartPullback_one_tmul (Λ) M g x
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at h
  have ht := (ModuleCat.ExtendScalars.smul_tmul (M := M.obj T) ((Λ).map g).hom b 1 x).trans
    (congrArg (fun c : (Λ).obj W => c ⊗ₜ[(Λ).obj T, ((Λ).map g).hom] x) (mul_one b))
  exact (congrArg (chartPullback (Λ) M g) ht.symm).trans
    (((chartPullback (Λ) M g).hom.map_smul b _).trans (congrArg (b • ·) h))

variable (U : X.AffineEtale)
local notation "B" => U.left.unop
local notation "C" => Scheme.AffineEtale (Spec B)
local notation "ι" => Scheme.AffineEtale.Spec (Spec B)
local notation "N" => M.obj (op U)
local notation "Q" => fibreQC (R := B) N

private def composite (V : C) : X.AffineEtale :=
  letI : Etale V.hom := V.prop
  letI : Etale U.hom := U.prop
  Scheme.AffineEtale.mk (V.hom ≫ U.hom)

private def toChart (V : C) : composite U V ⟶ U :=
  MorphismProperty.CostructuredArrow.homMk (Spec.preimage V.hom).op trivial
    (congrArg (· ≫ U.hom) (Spec.map_preimage V.hom))

private def compositeMap {V W : C} (g : V ⟶ W) : composite U V ⟶ composite U W :=
  MorphismProperty.CostructuredArrow.homMk g.left trivial
    ((Category.assoc _ W.hom U.hom).symm.trans (congrArg (· ≫ U.hom) g.w))

private theorem compositeMap_comp {V W : C} (g : V ⟶ W) :
    compositeMap U g ≫ toChart U W = toChart U V := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  change Spec.preimage W.hom ≫ g.left.unop = Spec.preimage V.hom
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
  exact EtaleChart.affineEtale_w g

private def chartComposite : C ⥤ X.AffineEtale where
  obj := composite U
  map := compositeMap U
  map_id _ := by apply MorphismProperty.CostructuredArrow.Hom.ext; rfl
  map_comp _ _ := by apply MorphismProperty.CostructuredArrow.Hom.ext; rfl

private theorem component (hM : FiniteCartesian (Λ) M) (W : C) :
    let D := W.left.unop
    let T := (ι).obj W
    let s := fun b m => fibreQCSection (R := B) N T ((Scheme.ΓSpecIso D).inv b) m
    ∃ e : (Q).obj.obj (op T) ≅ M.presheaf.obj (op (composite U W)),
      (∀ (b : D) (m : N), e.hom (s b m) = (show (Λ).obj (op (composite U W)) from b) • M.map (toChart U W).op m) ∧
      ∀ (E : Ab.{u}) (p q : (Q).obj.obj (op T) ⟶ E),
        (∀ b m, p (s b m) = q (s b m)) → p = q := by
  let D := W.left.unop
  let a := Spec.preimage W.hom
  let := a.hom.toAlgebra
  have : Etale W.hom := W.prop
  obtain ⟨e, he⟩ := fibreQC_tensor (R := B) N a W.hom (Spec.map_preimage W.hom)
  let t := (toChart U W).op
  have : IsIso (chartPullback (Λ) M t) := hM.2 t
  let tIso := asIso (chartPullback (Λ) M t)
  let l := (forget₂ (ModuleCat D) Ab).mapIso tIso
  refine ⟨e.symm ≪≫ l, ?_, ?_⟩
  · intro b m
    exact (congrArg (fun y => l.hom (e.inv y)) (he b m).symm).trans
      ((congrArg l.hom (ConcreteCategory.congr_hom e.hom_inv_id _)).trans
        (pullbackTensor M t b m))
  · intro E p q hp
    apply (cancel_epi e.hom).mp
    apply AddCommGrpCat.hom_ext
    ext z
    let : Module B N := inferInstanceAs (Module (↑((Λ).obj (op U))) N)
    induction (z : D ⊗[B] N) using TensorProduct.inductionOn with
    | add x y hx hy => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add _ _ _).symm)
    | tmul b m =>
      exact (congrArg p (he b m)).trans ((hp b m).trans (congrArg q (he b m)).symm)

private theorem cartesianSections (hM : FiniteCartesian (Λ) M) :
    Nonempty ((ι).op ⋙ (Q).obj ≅ (chartComposite U).op ⋙ M.presheaf) := by
  choose e he hex using fun W => component M U hM W
  refine ⟨NatIso.ofComponents (fun W => e W.unop) ?_⟩
  intro V W g
  let u := (ι).map g.unop
  let a := g.unop.left.unop
  let v := (compositeMap U g.unop).op
  apply hex V.unop
  intro b m
  have h := fibreQCSection_map (R := B) N u ((Scheme.ΓSpecIso V.unop.left.unop).inv b) m
  have h' : u.left.appTop ((Scheme.ΓSpecIso V.unop.left.unop).inv b) =
      (Scheme.ΓSpecIso W.unop.left.unop).inv (a b) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality a) b).symm
  rw [h'] at h
  refine (congrArg (e W.unop).hom h).trans ((he W.unop (a b) m).trans ?_)
  refine Eq.trans ?_ (congrArg (M.map v) (he V.unop b m)).symm
  refine Eq.trans ?_ (M.map_smul v b _).symm
  have ht : (toChart U V.unop).op ≫ v = (toChart U W.unop).op :=
    congrArg Quiver.Hom.op (compositeMap_comp U g.unop)
  exact congrArg (fun z : M.obj (op (composite U W.unop)) => (show (Λ).obj (op (composite U W.unop)) from a b) • z)
    ((M.congr_map_apply ht.symm m).trans (M.map_comp_apply _ _ m))

private theorem cartesianAcyclic (hM : FiniteCartesian (Λ) M)
    (F : Sheaf X.smallEtaleTopology Ab.{u})
    (e : (Scheme.AffineEtale.Spec X).op ⋙ F.obj ≅ M.presheaf) :
    (sheafToPresheaf _ Ab.{u} ⋙ (evaluation _ _).obj
      (op ((Scheme.AffineEtale.Spec X).obj U))).rightAcyclic F := by
  let T := (Scheme.AffineEtale.Spec X).obj U
  obtain ⟨a⟩ := cartesianSections M U hM
  let b : (ι).op ⋙ (Q).obj ≅ (ι).op ⋙ ((restrictEtale T).obj F).obj :=
    a ≪≫ Functor.isoWhiskerLeft (chartComposite U).op e.symm
  let K := (Scheme.AffineEtale.sheafEquiv (Spec B) Ab.{u}).inverse ⋙ sheafToPresheaf _ _
  let c : Q ≅ (restrictEtale T).obj F := K.preimageIso b
  apply sliceAcyclic
  exact ObjectProperty.prop_of_iso _ c
    (fibreQC_rightAcyclic (R := B) N (Scheme.Etale.mk (𝟙 (Spec B)))
      (inferInstanceAs (IsAffine (Spec B))))

end

section
variable {X : Scheme.{u}}

/-- Glue maps from a fixed module pointwise. The size of the site can exceed
the universe of the sections, so we do this directly on each covering sieve. -/
private theorem moduleSheaf_of_elements {C : Type (u+1)} [Category.{u} C]
    {R : Type u} [CommRing R] (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ ModuleCat.{u} R)
    (h : Presieve.IsSheaf J (P ⋙ forget (ModuleCat R))) :
    Presheaf.IsSheaf J P := by
  intro E X S hS s hs
  have H := h S hS
  let x (e : E) : Presieve.FamilyOfElements (P ⋙ forget (ModuleCat R)) S.arrows :=
    fun _ f hf => ModuleCat.Hom.hom (s f hf) e
  have hx (e : E) : (x e).Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).2
    intro U V f g hf
    exact ConcreteCategory.congr_hom (hs.to_sieveCompatible f g hf) e
  let a (e : E) : P.obj (op X) := H.amalgamate (x e) (hx e)
  have ha {U : C} (f : U ⟶ X) (hf : S f) (e : E) :
      (P.map f.op).hom (a e) = (s f hf : E ⟶ P.obj _).hom e :=
    H.valid_glue (hx e) f hf
  let l : E →ₗ[R] P.obj (op X) :=
    { toFun := a
      map_add' := by
        intro y z
        apply H.isSeparatedFor.ext
        intro U f hf
        change (P.map f.op).hom (a (y + z)) = (P.map f.op).hom (a y + a z)
        simp only [map_add, ha f hf]
      map_smul' := by
        intro n y
        apply H.isSeparatedFor.ext
        intro U f hf
        change (P.map f.op).hom (a (n • y)) = (P.map f.op).hom ((RingHom.id R) n • a y)
        simp only [RingHom.id_apply, map_smul, ha f hf] }
  refine ⟨ModuleCat.ofHom l, ?_, ?_⟩
  · intro U f hf
    exact ModuleCat.hom_ext (LinearMap.ext (ha f hf))
  · intro b hb
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro e
    apply H.isSeparatedFor.ext
    intro U f hf
    exact (ConcreteCategory.congr_hom (hb f hf) e).trans (ha f hf e).symm

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. A finite cartesian module on
the affine étale basis, viewed as a presheaf of base modules, is an acyclic
sheaf for the inclusion into presheaves. -/
public theorem finiteCartesian_acyclic (P : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A)
    (M : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X))
    (hM : FiniteCartesian (affineEtaleRings X) M)
    (e : P ⋙ forget₂ _ Ab.{u} ≅ M.presheaf) :
    let J := Scheme.AffineEtale.topology X
    IsIso ((sheafificationAdjunction J _).unit.app P) ∧
      (sheafToPresheaf J (ModuleCat.{u} A)).rightAcyclic
        ((presheafToSheaf J (ModuleCat.{u} A)).obj P) := by
  let J := Scheme.AffineEtale.topology X
  have hs : Presheaf.IsSheaf J P := by
    apply moduleSheaf_of_elements
    refine Presieve.isSheaf_iso _ (Functor.isoWhiskerRight e.symm (forget Ab.{u})) ?_
    exact fun _ S hS => projective_sheafFor M hM S (affineEtaleRings_isSheaf X S hS)
  refine ⟨isIso_toSheafify J hs, affineAcyclic _ (fun U => ?_)⟩
  let E := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)
  let D := sheafToPresheaf J (ModuleCat.{u} A)
  let a := D.mapIso (E.unitIso.symm.app ((presheafToSheaf J _).obj P))
  exact cartesianAcyclic M U hM _
    (Functor.isoWhiskerRight (a ≪≫ (isoSheafify J hs).symm) (forget₂ _ Ab.{u}) ≪≫ e)

end
end Masullo.PartII.Chapter2.Basis
