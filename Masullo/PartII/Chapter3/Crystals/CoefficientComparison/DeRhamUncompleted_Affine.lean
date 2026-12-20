module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Sections
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts
import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Exactness
import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleAbelianSheaves
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.RightDerivedSectionsEssentiallySmall
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.InjectiveModuleSheafAcyclicityAtMorphismUniverse
import StacksFrontier.CategoryTheory.Sites.Modules.ModuleSheavesAsConstantRingModules

/-!

Use the restriction argument of I.3.2.1.4 at the coefficient universe.
An affine slice carries the sheaf associated to the module on the chart,
by the cartesian base change law. The forgetful functor to abelian sheaves
then allows us to use affine vanishing for modules with arbitrary scalars.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Affine
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Etale
open Masullo.Foundations.ChartSite Masullo.PartII.Chapter2
open scoped TensorProduct AlgebraicGeometry
universe u
attribute [local instance 2000] Foundations.ChartSite.instHasSheafifyModule
  Foundations.ChartSite.instHasLimitsModule Foundations.ChartSite.instGrothendieckSheaf
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] HasDerivedCategory.standard

section Slice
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

variable {X : Scheme.{u}} (U : X.Etale)

/-- Paper: Theorem I.3.2.1.4, p. 84. Restriction from the small étale site of `X`
to that of the source of `U`, by composition with the étale map `U.hom`. -/
private def restrict :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf U.left.smallEtaleTopology AddCommGrpCat.{u} :=
  have : (smallEtaleCompose U.hom).IsContinuous U.left.smallEtaleTopology X.smallEtaleTopology :=
    smallEtaleCompose_isContinuous U.hom
  (smallEtaleCompose U.hom).sheafPushforwardContinuous AddCommGrpCat.{u}
    U.left.smallEtaleTopology X.smallEtaleTopology

variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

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

end Slice

variable {A : Type u} [CommRing A]

private theorem fa352_injective_equiv {B C : Type*} [Category* B] [Category* C]
    (e : B ≌ C) (X : B) (hX : Injective X) : Injective (e.functor.obj X) :=
  e.symm.toAdjunction.map_injective X hX

section Coefficients

open Stacks.ConstantRingModules Stacks.Cohomology

variable (A) {C : Type*} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J RingCat.{u}] [J.WEqualsLocallyBijective RingCat.{u}]
    [HasSheafify J Ab.{u}] [J.WEqualsLocallyBijective Ab.{u}]
    [J.HasSheafCompose (forget₂ (ModuleCat.{u} A) Ab.{u})]

private theorem fa352_forget_exact :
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

private theorem fa352_forget_acyclic (U : C) (X : Sheaf J (ModuleCat.{u} A)) (hX : Injective X) :
    (sheafToPresheaf J Ab.{u} ⋙ (evaluation _ _).obj (op U)).rightAcyclic
      ((sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})).obj X) := by
  let e := constantModuleSheafEquivalence.{u} A J
  let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
  have : Injective (e.inverse.obj X) := fa352_injective_equiv e.symm X hX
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
open Stacks.Cohomology Stacks.Cohomology.FreeYonedaUnivLE

local instance fa352_compose (S : Scheme.{u}) :
    S.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} A) Ab.{u}) where
  isSheaf P hP := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab.{u})
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget (ModuleCat.{u} A)) P hP)

private theorem fa352_transfer {B E H : Type*} [Category* B] [Category* E] [Category* H]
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
local notation "J" => Scheme.AffineEtale.topology X
local notation "T" => Functor.obj (Scheme.AffineEtale.Spec X) U
local notation "B" => U.left.unop

private def transfer (A : Type u) [CommRing A] (X : Scheme.{u}) :
    Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A) ⥤
      Sheaf X.smallEtaleTopology Ab.{u} :=
  (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)).functor ⋙
    sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{u} A) Ab.{u})

private theorem transfer_acyclic (F : Sheaf J (ModuleCat.{u} A)) (M : ModuleCat.{u} B)
    (e : (restrict T).obj ((transfer A X).obj F) ≅ fibreQC M) :
    (sheafToPresheaf J (ModuleCat.{u} A) ⋙ (evaluation _ _).obj (op U) ⋙
      forget₂ _ Ab.{u}).rightAcyclic F := by
  let t := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)
  let R := transfer A X
  let E := sheafToPresheaf X.smallEtaleTopology Ab.{u} ⋙ (evaluation _ _).obj (op T)
  have := (fa352_forget_exact A X.smallEtaleTopology).1
  have := (fa352_forget_exact A X.smallEtaleTopology).2
  have : PreservesFiniteLimits R := by unfold R transfer; infer_instance
  have : PreservesFiniteColimits R := by unfold R transfer; infer_instance
  have : R.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
  refine fa352_transfer R E _ (Functor.isoWhiskerRight t.unitIso
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U) ⋙ forget₂ _ Ab.{u}))
    (fun Y hY => fa352_forget_acyclic A _ T _ (fa352_injective_equiv t Y hY)) F ?_
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro p hp
  have h : IsZero (Sheaf.H'.{u} (fibreQC M) p (Scheme.Etale.mk (𝟙 (Spec B)))) :=
    isZero_sheafCohomology_succ_smallEtaleAffine (Spec B) (tilde M) _
      (inferInstanceAs (IsAffine (Spec B))) p hp
  exact (isZero_H'_of_restrictIso T (R.obj F) e p h).of_iso
    (rightDerivedSheafToPresheafEvaluationIsoSheafCohomology X.smallEtaleTopology (R.obj F) p T)

end Transfer

section Chart
variable {X : Scheme.{u}} (U : X.AffineEtale)
local notation "B" => U.left.unop
local notation "C" => Scheme.AffineEtale (Spec B)
local notation "J" => Scheme.AffineEtale.topology X

private def above : C ⥤ X.AffineEtale where
  obj V :=
    letI : Etale V.hom := V.prop
    letI : Etale U.hom := U.prop
    Scheme.AffineEtale.mk (V.hom ≫ U.hom)
  map {V W} g := MorphismProperty.CostructuredArrow.homMk g.left trivial
    ((Category.assoc _ W.hom U.hom).symm.trans (congrArg (· ≫ U.hom) g.w))
  map_id _ := by apply MorphismProperty.CostructuredArrow.Hom.ext; rfl
  map_comp _ _ := by apply MorphismProperty.CostructuredArrow.Hom.ext; rfl

private def down (V : C) : (above U).obj V ⟶ U :=
  MorphismProperty.CostructuredArrow.homMk (Spec.preimage V.hom).op trivial
    (congrArg (· ≫ U.hom) (Spec.map_preimage V.hom))

private theorem triangle {V W : C} (g : W ⟶ V) :
    (above U).map g ≫ down U V = down U W := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Scheme.Spec.map_injective
  change Scheme.Spec.map (g.left ≫ (Spec.preimage V.hom).op) =
    Spec.map (Spec.preimage W.hom)
  rw [Functor.map_comp]
  change Scheme.Spec.map g.left ≫ Spec.map (Spec.preimage V.hom) = Spec.map (Spec.preimage W.hom)
  rw [Spec.map_preimage, Spec.map_preimage]
  exact g.w

variable (M : PresheafOfModulesOfCommRing.{u} (Masullo.PartII.Chapter2.affineEtaleRings X))

private def generator {V : X.AffineEtale} (g : V ⟶ U) (b : V.left.unop)
    (x : fiber M U) : fiber M V :=
  b • (show fiber M V from M.map g.op x)

private theorem baseChange
    (hM : FiniteCartesian (Masullo.PartII.Chapter2.affineEtaleRings X) M)
    {V : X.AffineEtale} (g : V ⟶ U) :
    letI := g.left.unop.hom.toAlgebra
    ∃ e : V.left.unop ⊗[B] fiber M U ≃+ fiber M V,
      ∀ b x, e (b ⊗ₜ[B] x) = generator U M g b x := by
  let := g.left.unop.hom.toAlgebra
  obtain ⟨e, he⟩ := DiagonalChart.scalar_extension_tmul g.left.unop.hom
    (P := fiber M U) (Q := fiber M V) (M.map g.op)
    (by have h := hM.2 g.op; rw [chartPullback_eq] at h; exact h)
  exact ⟨e.toAddEquiv, he⟩

private theorem res {V W : X.AffineEtale} (p : V ⟶ U) (q : W ⟶ U) (g : W ⟶ V)
    (h : g ≫ p = q) (b : V.left.unop) (x : fiber M U) :
    M.map g.op (generator U M p b x) = generator U M q (g.left.unop b) x := by
  subst q
  exact (M.map_smul g.op b (M.map p.op x)).trans
    (congrArg (fun z : fiber M W => g.left.unop b • z) (M.map_comp_apply p.op g.op x).symm)

/-- A cartesian module on affine étale objects has no higher cohomology on
each of those objects. The coefficient action is through the given scalars. -/
public theorem acyclic
    (φ : Foundations.ChartSite.ScalarAction A ((Masullo.PartII.Chapter2.affineEtaleRings X) ⋙ forget₂ CommRingCat RingCat))
    (F : Sheaf J (ModuleCat.{u} A)) (hM : FiniteCartesian (Masullo.PartII.Chapter2.affineEtaleRings X) M)
    (e : φ.presheaf.obj M ≅ F.obj) :
    (sheafToPresheaf J (ModuleCat.{u} A) ⋙ (evaluation _ _).obj (op U) ⋙
      forget₂ _ Ab.{u}).rightAcyclic F := by
  let P := fiber M U
  let L := forget₂ (ModuleCat.{u} A) Ab.{u}
  let Q := (above U).op ⋙ φ.presheaf.obj M ⋙ L
  let H := (Scheme.AffineEtale.sheafEquiv (Spec B) Ab.{u}).inverse ⋙ sheafToPresheaf _ _
  let t := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)
  let K := sheafToPresheaf J (ModuleCat.{u} A)
  obtain ⟨v⟩ := ChartComparison.tensorSectionsIso P Q (fun V => generator U M (down U V))
    (fun V => baseChange U M hM (down U V))
    (fun g => res U M _ _ _ (triangle U g))
  apply transfer_acyclic U F P
  apply H.preimageIso
  exact (v ≪≫ Functor.isoWhiskerLeft (above U).op
    (Functor.isoWhiskerRight (e ≪≫ K.mapIso (t.unitIso.app F)) L)).symm

end Chart

end Masullo.ADIV.UncompletedCoefficientComparison.Affine
