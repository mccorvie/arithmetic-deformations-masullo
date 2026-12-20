module

public import Masullo.PartII.Chapter2.Globalisation.Classical
import Masullo.PartII.Chapter2.Globalisation.UnitCris
import Masullo.PartII.Chapter2.Globalisation.UnitForms

import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Acyclic
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Direct
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Transport
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Self
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Evaluation
import Masullo.ForMathlib.Algebra.Homology.Embedding.MapExtend
import StacksFrontier.AlgebraicGeometry.Cohomology.InjectiveFlasqueModules
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import StacksFrontier.CategoryTheory.Sites.UniverseLiftColimits
import StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.RestrictionUnivLE

/-! # Comparison with the structure crystal over the zero PD base

Apply the GB self-embedding comparison to the ordinary complex with its
regular connection. As in CoefficientComparison.GBComparison.Forms, compute
the direct image using a flasque resolution, then take sections over the
whole scheme and transport the base action.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Basis
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite GlobalCris
open ADIV.CoefficientReduction DerivedCategory
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard
  GlobalCris.hasModuleSheafify GlobalCris.hasZariskiModuleSheafify
  GlobalCris.enoughModuleInjectives GlobalCris.enoughZariskiModuleInjectives
  ModuleCat.hasLimitsOfSize closedPush_right closedPush_inj
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
universe u
variable {B : Type u} [CommRing B] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B))
local notation "S₀" => Spec (CommRingCat.of B)
local notation "Sp" => trivialSituation g
local notation "p₀" => Situation.f (trivialSituation g)
local notation "upZ" => ComplexShape.up ℤ
local notation "upN" => ComplexShape.up ℕ
local notation "JX" => Opens.grothendieckTopology Y.carrier

open HomologicalComplex Stacks.Sheaves.UniverseLift
attribute [local instance] linearSections_zero relativeFormsSections_preservesZero underlying_additive
attribute [local instance 2000] ModuleCat.forget₂PreservesColimitsOfSize
private theorem sheafifyLarge (X : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u+1} :=
  Stacks.Topology.hasSheafify_opens.{u+1} X

attribute [local instance] sheafifyLarge

private theorem lift_exact (X : TopCat.{u}) :
    let U := sheafCompose (Opens.grothendieckTopology X) AddCommGrpCat.uliftFunctor.{u+1,u}
    letI : U.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    U.PreservesHomology := by
  intro U
  have : U.Additive := ⟨by intros; rfl⟩
  let J := Opens.grothendieckTopology X
  have : J.WEqualsLocallyBijective AddCommGrpCat.{u+1} :=
    Stacks.SheafOfModules.coefficientLocallyBijective.{u,u,u+1} J
  have : PreservesFiniteLimits (U ⋙ sheafToPresheaf J AddCommGrpCat.{u+1}) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J AddCommGrpCat.{u} ⋙
      (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{u+1,u}))
  have : PreservesFiniteLimits U :=
    preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J AddCommGrpCat.{u+1})
  have : PreservesColimitsOfSize.{u,u} U :=
    sheafCompose_uliftFunctor_preservesColimits.{u,u,u,u+1} (J := J)
  have : PreservesFiniteColimits U := PreservesColimitsOfSize.preservesFiniteColimits U
  infer_instance

private theorem baseSheafify (g : Y ⟶ Spec (CommRingCat.of B)) :
    HasSheafify (Opens.grothendieckTopology Y.carrier) (ModuleCat.{u+1} Γ(S₀, ⊤)) :=
  hasZariskiModuleSheafify (trivialSituation g)

private theorem toGB_quasiIso
    [HasSheafify (JX) (ModuleCat.{u+1} Γ(S₀,⊤))]
    {K L : CochainComplex (_root_.SheafOfModules.{u} (relativeFormsScalars g)) ℕ}
    (q : K ⟶ L) [QuasiIso q] : QuasiIso (((linearSections g).mapHomologicalComplex _).map q) := by
  have := baseSheafify g
  let V := _root_.SheafOfModules.toSheaf.{u} (relativeFormsScalars g)
  have : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have : PreservesFiniteColimits V := PreservesColimitsOfSize.preservesFiniteColimits V
  let W := sheafCompose (JX) AddCommGrpCat.uliftFunctor.{u+1,u}
  have : W.Additive := ⟨by intros; rfl⟩
  have : W.PreservesHomology := lift_exact Y.carrier
  let G := sheafCompose (JX) (forget₂ (ModuleCat.{u+1} Γ(S₀, ⊤)) AddCommGrpCat.{u+1})
  have : G.Additive := underlying_additive (X := Y.carrier) (A := Γ(S₀, ⊤))
  have : G.PreservesHomology := underlying_exact (X := Y.carrier) (A := Γ(S₀, ⊤))
  apply (quasiIso_map_iff_of_preservesHomology _ G).mp
  exact inferInstanceAs (QuasiIso ((W.mapHomologicalComplex upN).map
    ((V.mapHomologicalComplex upN).map q)))

private theorem toGB_flasque (M : _root_.SheafOfModules.{u} (relativeFormsScalars g))
    [Injective M] {U V : Y.Opensᵒᵖ} (i : U ⟶ V) :
    Function.Surjective (((linearSections g).obj M).obj.map i) := by
  let p := ((_root_.SheafOfModules.toSheaf.{u} (relativeFormsScalars g)).obj M).obj
  have h : TopCat.Presheaf.IsFlasque (X := Y.carrier) p :=
    Stacks.Cohomology.isFlasque_of_injective_module _ _
  intro x
  obtain ⟨y,hy⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (h.epi i) x.down
  exact ⟨ULift.up y, congrArg ULift.up hy⟩

section
variable {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    (P : C ⥤ Sheaf (Opens.grothendieckTopology Y.carrier) (ModuleCat.{u+1} Γ(Spec (CommRingCat.of B),⊤))) [P.Additive]
    [P.PreservesInjectiveObjects] (M : C)

private theorem computeSections
    [HasSheafify (JX) (ModuleCat.{u+1} Γ(S₀,⊤))]
    [EnoughInjectives (Sheaf (JX) (ModuleCat.{u+1} Γ(S₀,⊤)))]
    (e : Plus.ι.obj (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor _ 0).obj M)) ≅
      Q.obj ((linearForms g).extend ComplexShape.embeddingUpNat)) :
    let F := ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom ⋙
      ModuleCat.uliftFunctor.{u+1,u} Γ(S₀,⊤)
    let W := sheafToPresheaf (JX) (ModuleCat.{u+1} Γ(S₀,⊤))
    let R := (P ⋙ W) ⋙ (evaluation _ _).obj (op ⊤)
    Nonempty (Q.obj ((F.mapHomologicalComplex upZ).obj
      ((zariskiDeRhamCochains g).obj (op ⊤))) ≅ Q.obj ((R.mapHomologicalComplex upZ).obj
        (injectiveResolution M).cochainComplex)) := by
  intro F W R
  let K := (exists_deRhamResolution g).choose
  have hk : ∀ n, Injective (K.X n) := (exists_deRhamResolution g).choose_spec.1
  obtain ⟨q,hq⟩ := (exists_deRhamResolution g).choose_spec.2
  let V := linearSections g
  let J := injectiveResolution M
  have : V.Additive := ⟨by intros; rfl⟩
  let q' := (V.mapHomologicalComplex upN).map q
  have : QuasiIso q' := toGB_quasiIso g q
  let s := HomologicalComplex.extendMap q' ComplexShape.embeddingUpNat
  have : QuasiIso s := (quasiIso_extendMap_iff _ _).mpr inferInstance
  let Z : CochainComplex _ ℤ :=
    (V.mapHomologicalComplex upZ).obj (K.extend ComplexShape.embeddingUpNat)
  have : IsIso (Q.map s) := (isIso_Q_map_iff_quasiIso _ s).mpr inferInstance
  let w := asIso (Q.map s)
  let d := e ≪≫ w ≪≫ Q.mapIso (mapExtendIso V K ComplexShape.embeddingUpNat).symm
  obtain ⟨f,hf⟩ := directImageMap P M Z d
  let L : CochainComplex _ ℤ := (P.mapHomologicalComplex upZ).obj J.cochainComplex
  have hl (n : ℤ) : Injective (L.X n) := P.injective_obj _
  have hl' : L.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => P.map_isZero (J.cochainComplex.isZero_of_isStrictlyGE 0 i hi)
  have hz : Z.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => V.map_isZero
      (CochainComplex.isZero_of_isStrictlyGE (K.extend ComplexShape.embeddingUpNat) 0 i hi)
  have h : QuasiIso ((W.mapHomologicalComplex _).map f) :=
    @sections_quasiIso Y.carrier Γ(S₀,⊤) _ _ _ _ Z L hz hl' hl f hf
      (fun n {_ _} i => toGB_flasque g ((K.extend ComplexShape.embeddingUpNat).X n) i)
  let E := (evaluation Y.Opensᵒᵖ (ModuleCat.{u+1} Γ(S₀,⊤))).obj (op ⊤)
  let a := (E.mapHomologicalComplex upZ).map ((W.mapHomologicalComplex _).map f)
  have : QuasiIso a := quasiIso_map_of_preservesHomology _ E
  have ha : IsIso (Q.map a) := (isIso_Q_map_iff_quasiIso _ a).mpr inferInstance
  exact ⟨@asIso _ _ _ _ (Q.map a) ha⟩
end

/-- Paper: Complete Theorem II.2.3.2.1, p. 167, by GB Corollary 6.2.4.
The structure crystal over the zero PD ideal computes the ordinary relative
de Rham complex, with the comparison linear over the affine base. -/
public theorem structure_crystal [Smooth g] :
    Nonempty ((ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj
      (zariskiDeRhamCohomology g) ≅ Plus.ι.obj (crystallineModules g)) := by
  have he : (Sp).f = g := by
    change g ≫ Spec.map (𝟙 _) = _
    rw [Spec.map_id, Category.comp_id]
  have : Smooth (Sp).f := he.symm ▸ (inferInstanceAs (Smooth g))
  have : IsAffine (Sp).S.scheme := inferInstanceAs (IsAffine (S₀))
  obtain ⟨conn, ha, K, hc⟩ := regularForms g
  obtain ⟨D⟩ := tensorTower_exists (selfEmbedding (Sp))
  obtain ⟨L⟩ := linearRealization_exists D (GlobalCris.structureCrystal (Sp))
  obtain ⟨a⟩ := ADIVComparison.selfDirect D _ L
  obtain ⟨b⟩ := ADIVComparison.selfForms ha D L K _ hc
  have hb : Nonempty (limit L.levels ≅ linearForms g) := by
    let F := fun p : Y ⟶ S₀ => linearForms (B := B) p
    exact ⟨b ≪≫ eqToIso (congrArg F he)⟩
  obtain ⟨b'⟩ := hb
  have := baseSheafify g
  have : EnoughInjectives (Sheaf (JX) (ModuleCat.{u+1} Γ(S₀,⊤))) :=
    enoughZariskiModuleInjectives (Sp)
  have : (closedPush (Sp)).IsRightAdjoint := closedPush_right _
  have hadd : (closedPush (Sp)).Additive := Functor.additive_of_preservesBinaryBiproducts _
  obtain ⟨c⟩ := @computeSections _ _ _ g _ _ _ _ (closedPush (Sp)) hadd (closedPush_inj _) L.sheaf _ _
    (a ≪≫ Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso b'))
  exact closedCohomology g L ((zariskiDeRhamCochains g).obj (op ⊤)) c

end Masullo.PartII.Chapter2.Basis
