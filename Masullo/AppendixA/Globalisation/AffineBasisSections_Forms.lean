module

public import Masullo.AppendixA.Globalisation.ResolutionDirectImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Basic
import Masullo.AppendixA.Globalisation.AffineBasisSections_Forms_Imports

/-! Affine acyclicity and étale restriction for complexes with completed coefficients. -/

noncomputable section
namespace Masullo.ADI.Globalization.SpecialFibre
open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Mod" => (ModuleCat Sh : Type 1)
local notation "upZ" => ComplexShape.up ℤ

open Masullo.ADII.Descent Masullo.ADII.Affine
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "forgetSh" => forget₂ Mod Ab
local notation "forgetZ" => forget₂ ModZ Ab
local notation "emb" => ComplexShape.embeddingUpNat

section Acyclic

-- Forgetting the completed action preserves injectives because scalar extension
-- from the integers is flat. We can then use the abelian-sheaf vanishing theorem.
variable {Z : Scheme.{0}}
local notation "J" => Scheme.smallEtaleTopology Z

private theorem forget_compose {C : Type 1} [Category.{0} C] (K : GrothendieckTopology C) :
    K.HasSheafCompose (forgetSh) := by
  let a := (Adjunction.ofIsRightAdjoint (forgetZ)).comp
    (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom Sh))
  have : (forgetSh).IsRightAdjoint := a.isRightAdjoint
  exact hasSheafCompose_of_preservesLimitsOfSize K

attribute [local instance] forget_compose
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem forget_additive : (sheafCompose J forgetSh).Additive := ⟨by intros; rfl⟩
attribute [local instance] forget_additive

private theorem forget_exact :
    (sheafCompose J forgetSh).PreservesHomology := by
  have : (sheafCompose J forgetSh).Additive := ⟨by intros; rfl⟩
  let adj := (ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom Sh)).comp
    (Adjunction.ofIsLeftAdjoint (forgetZ))
  let e : Sheaf.composeAndSheafify J forgetSh ≅ sheafCompose J forgetSh :=
    Functor.isoWhiskerLeft (sheafCompose J forgetSh)
      (asIso (sheafificationAdjunction J Ab).counit)
  have : (sheafCompose J forgetSh).IsLeftAdjoint :=
    ((Sheaf.adjunction J adj).ofNatIsoLeft e).isLeftAdjoint
  have : (sheafCompose J forgetSh).IsRightAdjoint :=
    (Sheaf.adjunction J ((Adjunction.ofIsRightAdjoint (forgetZ)).comp
      (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom Sh)))).isRightAdjoint
  exact Functor.preservesHomologyOfExact (sheafCompose J forgetSh)

private theorem forget_injective :
    (sheafCompose J forgetSh).PreservesInjectiveObjects := by
  let f := algebraMap ℤ Sh
  have hf : f.Flat := by
    have : Module.Flat S Sh := AdicCompletion.flat_of_isNoetherian _
    exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.trans ℤ S Sh)
  have := extendScalars_preservesFiniteLimits_of_flat'.{0,0} f hf
  let E := (forgetZ).asEquivalence
  have : (Sheaf.composeAndSheafify J
      (E.inverse ⋙ ModuleCat.extendScalars.{0,0,0} f)).PreservesMonomorphisms := by
    unfold Sheaf.composeAndSheafify
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Sheaf.adjunction J (E.symm.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj f)))

private theorem forms_map {Y : smoothSchemes.FullSubcategory}
    {W T : Y.obj.AffineEtaleᵒᵖ} (g : W ⟶ T) :
    deRhamMap ((chartRings Y).map g) = EtaleSite.ordinaryMap g.unop.left.unop.hom :=
  (EtaleSite.exists_ordinaryMap g.unop.left.unop.hom).unique
    (deRhamMap_smul_ιMulti_D ((chartRings Y).map g))
    (EtaleSite.ordinaryMap_apply _)

private def formsIso (Y : smoothSchemes.FullSubcategory) (Ω : EtaleSite.OrdinaryForms Y.obj)
    (n : ℕ) :
    (sheafCompose Y.obj.smallEtaleTopology forgetSh).obj (Ω.complex.X n) ≅
      (sheafCompose Y.obj.smallEtaleTopology forgetZ).obj (etaleFormsSheaf Y n) := by
  let K := (Scheme.AffineEtale.sheafEquiv Y.obj Ab).inverse
  let L := sheafToPresheaf (Scheme.AffineEtale.topology Y.obj) Ab
  let u : (K ⋙ L).obj ((sheafCompose Y.obj.smallEtaleTopology forgetSh).obj (Ω.complex.X n)) ≅
      (chartComplex Y deRham).X n ⋙ forgetZ :=
    NatIso.ofComponents (fun T ↦ (forgetSh).mapIso
      (HomologicalComplex.Hom.isoApp (Ω.atAffine T.unop) n)) (fun {W T} g ↦ by
        change _ = _ ≫ (forgetZ).map ((deRhamMap ((chartRings Y).map g)).f n)
        rw [forms_map]
        exact congrArg (forgetSh).map (Ω.natural T.unop W.unop g.unop n).symm)
  exact (K ⋙ L).preimageIso (u ≪≫ Functor.isoWhiskerRight (etaleFormsSheafIso Y n).symm (forgetZ))

private theorem smooth_special {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f) :
    smoothSchemes (EtaleSite.thickening f 0) := by
  let e : (S ⧸ (hIdeal S) ^ (0 + 1)) ≃+* ℤ :=
    (Ideal.quotEquivOfEq (by
      simp only [Nat.zero_add, pow_one, hIdeal, Algebra.algebraMap_self_apply, ADII.h, Polynomial.C_1])).trans
        (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  have he : Smooth (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.Smooth.of_bijective e.symm.bijective)
  change Smooth (specZIsTerminal.from (pullback f (EtaleSite.base 0)))
  rw [specZIsTerminal.hom_ext (specZIsTerminal.from _) (pullback.snd f (EtaleSite.base 0) ≫
    Spec.map (CommRingCat.ofHom e.symm.toRingHom))]
  infer_instance

private theorem acyclic_zero (Y : smoothSchemes.FullSubcategory)
    (Ω : EtaleSite.OrdinaryForms Y.obj) (W : Y.obj.AffineEtale) (n p : ℕ) (hp : 0 < p) :
    let T := (Scheme.AffineEtale.Spec Y.obj).obj W
    let L := sheafToPresheaf Y.obj.smallEtaleTopology Mod ⋙ (evaluation _ _).obj (op T)
    IsZero ((L.rightDerived p).obj (Ω.complex.X n)) := by
  intro T L
  let F := sheafCompose Y.obj.smallEtaleTopology forgetSh
  have : F.Additive := ⟨by intros; rfl⟩
  have : F.PreservesHomology := forget_exact
  have : F.PreservesInjectiveObjects := forget_injective
  let G := sheafToPresheaf Y.obj.smallEtaleTopology Ab ⋙ (evaluation _ _).obj (op T)
  let I := injectiveResolution (Ω.complex.X n)
  have he : (forgetSh).obj ((L.rightDerived p).obj (Ω.complex.X n)) ≅
      Sheaf.H'.{0} ((sheafCompose Y.obj.smallEtaleTopology forgetZ).obj (etaleFormsSheaf Y n)) p T :=
    (forgetSh).mapIso (I.isoRightDerivedObj L p) ≪≫
      ((forgetSh).mapHomologicalComplexHomologyIso (.up ℕ) p).symm.app
        ((L.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) ≪≫
      ((F.mapInjectiveResolution I).isoRightDerivedObj G p).symm ≪≫
      (G.rightDerived p).mapIso (formsIso Y Ω n) ≪≫
      Stacks.Cohomology.FreeYonedaUnivLE.rightDerivedSheafToPresheafEvaluationIsoSheafCohomology
        Y.obj.smallEtaleTopology _ p T
  exact ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp
    ((FormsSlice.isZero_forms_H' Y W n p hp).of_iso he))

private theorem sections_quasiIso (Y : smoothSchemes.FullSubcategory)
    (Ω : EtaleSite.OrdinaryForms Y.obj) (W : Y.obj.AffineEtale)
    (I : CochainComplex (Sheaf Y.obj.smallEtaleTopology Mod) ℤ)
    (r : Ω.complex.extend emb ⟶ I) (hr : QuasiIso r)
    (hi : ∀ n, Injective (I.X n)) (hb : I.IsStrictlyGE 0) :
    let T := (Scheme.AffineEtale.Spec Y.obj).obj W
    let L := (sheafSections Y.obj.smallEtaleTopology Mod).obj (op T)
    QuasiIso ((L.mapHomologicalComplex upZ).map r) := by
  intro T L
  let G := sheafToPresheaf Y.obj.smallEtaleTopology Mod ⋙ (evaluation _ _).obj (op T)
  have : EnoughInjectives (Sheaf Y.obj.smallEtaleTopology Mod) := IsGrothendieckAbelian.enoughInjectives
  refine G.quasiIso_mapHomologicalComplex_of_rightAcyclic r ⟨0, inferInstance⟩
    ⟨0, hb⟩ (fun j ↦ ?_) (fun _ ↦ G.rightAcyclic_of_injective _)
  by_cases hj : ∃ n, (emb).f n = j
  · obtain ⟨n, hn⟩ := hj
    refine (rightAcyclic_iff_isZero_rightDerived G _).mpr fun p hp ↦ ?_
    exact (acyclic_zero Y Ω W n p hp).of_iso ((G.rightDerived p).mapIso
      (Ω.complex.extendXIso emb hn))
  · have := (Ω.complex.isZero_extend_X emb j (not_exists.mp hj)).injective
    exact G.rightAcyclic_of_injective _

private def sectionsMapNat {I K : CochainComplex (Sheaf J Mod) ℤ} (u : I ⟶ K) :
    secFunctor Sh I ⟶ secFunctor Sh K where
  app W := (((sheafSections J Mod).obj W).mapHomologicalComplex upZ).map u
  naturality _ _ g := ((NatTrans.mapHomologicalComplex ((sheafSections J Mod).map g) upZ).naturality u).symm

/-- Affine vanishing in every degree lets the ordinary section complexes compute the
sections of the given K-injective representative on all affine étale objects at once. -/
public theorem affine_sections {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f)
    (Ω : EtaleSite.OrdinaryForms (EtaleSite.thickening f 0))
    (K : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology Mod) ℤ)
    (ι : Ω.complex.extend emb ⟶ K) (hι : QuasiIso ι) (hk : K.IsKInjective) :
    ∃ u : secFunctor Sh (Ω.complex.extend emb) ⟶ secFunctor Sh K,
      ∀ W : (EtaleSite.thickening f 0).AffineEtale,
        QuasiIso (u.app (op ((Scheme.AffineEtale.Spec _).obj W))) := by
  let Y : smoothSchemes.FullSubcategory := ⟨_, smooth_special f hf⟩
  have : EnoughInjectives (Sheaf Y.obj.smallEtaleTopology Mod) := IsGrothendieckAbelian.enoughInjectives
  obtain ⟨I, i, hi, hj, hb⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (Ω.complex.extend emb) 0
  have hI : I.IsKInjective := CochainComplex.isKInjective_of_injective I 0
  obtain ⟨g, hg, -⟩ := CochainComplex.exists_quasiIso_of_isKInjective_of_iso I K
    ((asIso (DerivedCategory.Q.map i)).symm ≪≫ asIso (DerivedCategory.Q.map ι))
  refine ⟨sectionsMapNat i ≫ sectionsMapNat g, fun W ↦ ?_⟩
  let L := (sheafSections Y.obj.smallEtaleTopology Mod).obj (op ((Scheme.AffineEtale.Spec _).obj W))
  have : L.Additive := ⟨by intros; rfl⟩
  exact quasiIso_comp ((L.mapHomologicalComplex upZ).map i) ((L.mapHomologicalComplex upZ).map g)
    (hφ := sections_quasiIso Y Ω W I i hi hj hb)
    (hφ' := Stacks.Injectives.KInjectiveResolution.quasiIso_mapHomologicalComplex_map_of_isKInjective
      L g hI hk hg)

end Acyclic

section Slice

-- Adapt the slice argument of EtaleDescent.Affine.EtaleSlice to modules in
-- the small universe, using the section formula for extension by zero.
open Stacks.EtaleCohomology AlgebraicGeometry.Scheme.Etale
variable {Y X : Scheme.{0}} (j : Y ⟶ X) [Etale j]

/-- At `V` the direct sum over all lifts of `V` to `Y` supplies the pointwise colimit. -/
private theorem hasLan (F : Y.Etaleᵒᵖ ⥤ Mod) :
    (smallEtaleCompose j).op.HasPointwiseLeftKanExtension F :=
  fun V ↦ ⟨⟨_, isColimitExtensionByZeroCocone j F V.unop⟩⟩

attribute [local instance] hasLan

private theorem ι_sectionIso (F : Y.Etaleᵒᵖ ⥤ Mod) {V : X.Etale}
    (φ : V ⟶ smallEtaleSource j) :
    Limits.Sigma.ι (extensionByZeroSummandFamily j F V) φ ≫
      (extensionByZeroPresheafSectionIso j F V).hom = extensionByZeroSummandInclusion j F φ :=
  Limits.Sigma.ι_comp_desc (fun ψ ↦ extensionByZeroSummandInclusion j F ψ) φ

private theorem mono_sum {ι : Type} {A B : ι → Mod}
    (p : ∀ i, A i ⟶ B i) (hp : ∀ i, Mono (p i)) : Mono (Limits.Sigma.map p) := by
  have happ : ∀ Z : Discrete ι, Mono ((Discrete.natTrans
      (F := Discrete.functor A) (G := Discrete.functor B)
      fun Z : Discrete ι => p Z.as).app Z) := fun ⟨i⟩ => hp i
  have : Mono (Discrete.natTrans (F := Discrete.functor A) (G := Discrete.functor B)
      fun Z : Discrete ι => p Z.as) := NatTrans.mono_of_mono_app _
  change Mono ((colim (J := Discrete ι) (C := Mod)).map
    (Discrete.natTrans (F := Discrete.functor A) (G := Discrete.functor B)
      fun Z : Discrete ι => p Z.as))
  infer_instance

/-- Under the direct sum formula the induced map is a sum of monomorphisms. -/
private theorem mono_lan {F G : Y.Etaleᵒᵖ ⥤ Mod} (a : F ⟶ G) [Mono a]
    (V : X.Etale) :
    Mono (((smallEtaleCompose j).op.lan.map a).app (op V)) := by
  let p := fun φ : V ⟶ smallEtaleSource j ↦ a.app (op (sourceDescend j φ))
  have : Mono (Limits.Sigma.map p) :=
    mono_sum p fun φ ↦ (NatTrans.mono_iff_mono_app a).mp inferInstance _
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
      (Y.Etaleᵒᵖ ⥤ Mod) ⥤ (X.Etaleᵒᵖ ⥤ Mod)) where
  preserves {_ _} a ha := by
    have : ∀ V, Mono (((smallEtaleCompose j).op.lan.map a).app V) :=
      fun V ↦ mono_lan j a V.unop
    exact NatTrans.mono_of_mono_app _

/-- Restriction along an étale morphism preserves K-injectivity, also for small
coefficients. The left adjoint is sheafification of the sums over lifts. -/
public theorem restrict_injective
    (I : CochainComplex (Sheaf X.smallEtaleTopology Mod) ℤ) (hi : I.IsKInjective) :
    ∃ K : CochainComplex (Sheaf Y.smallEtaleTopology Mod) ℤ, K.IsKInjective ∧
      secFunctor Sh K = (smallEtaleCompose j).op ⋙ secFunctor Sh I := by
  have := lan_preservesMonos j
  let L := Functor.sheafPullbackConstruction.sheafPullback (smallEtaleCompose j)
    Mod Y.smallEtaleTopology X.smallEtaleTopology
  let R := (smallEtaleCompose j).sheafPushforwardContinuous
    Mod Y.smallEtaleTopology X.smallEtaleTopology
  let adj : L ⊣ R := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (smallEtaleCompose j) Mod Y.smallEtaleTopology X.smallEtaleTopology
  have : L.PreservesMonomorphisms := by
    dsimp only [L, Functor.sheafPullbackConstruction.sheafPullback]
    infer_instance
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  have : R.Additive := ⟨by intros; rfl⟩
  have : L.Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts L
    exact Functor.additive_of_preservesBinaryBiproducts L
  have : L.PreservesHomology := L.preservesHomology_of_preservesMonos_and_cokernels
  have : PreservesFiniteLimits L := L.preservesFiniteLimits_of_preservesHomology
  exact ⟨_, CochainComplex.isKInjective_mapHomologicalComplex_of_exact R L adj I, rfl⟩
end Slice

end Masullo.ADI.Globalization.SpecialFibre
