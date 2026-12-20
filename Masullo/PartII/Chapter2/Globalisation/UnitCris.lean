module

public import Masullo.PartII.Chapter2.Globalisation.Classical
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Direct
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! # Base-linear global sections of the structure crystal -/

noncomputable section
namespace Masullo.PartII.Chapter2.Basis

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite GlobalCris DerivedCategory
open ADIV.CoefficientReduction HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
  GlobalCris.hasModuleSheafify GlobalCris.hasZariskiModuleSheafify
  GlobalCris.enoughModuleInjectives GlobalCris.enoughZariskiModuleInjectives
  ModuleCat.hasLimitsOfSize
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
universe u

section

private theorem resolved {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
    (F : C ⥤ D) [F.IsEquivalence] [F.Additive] (G : D ⥤ E) [G.Additive] (M : C) :
    Nonempty (Q.obj (((F ⋙ G).mapHomologicalComplex (.up ℤ)).obj
        (injectiveResolution M).cochainComplex) ≅
      Plus.ι.obj (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor D 0).obj (F.obj M)))) := by
  let I := injectiveResolution M
  let K : CochainComplex D ℤ := (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex
  have hK : K.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => F.map_isZero (I.cochainComplex.isZero_of_isStrictlyGE 0 i hi)
  let L : CochainComplex.Plus D := ⟨K,0,hK⟩
  have hinj (i : ℤ) : Injective (K.X i) :=
    F.asEquivalence.symm.toAdjunction.map_injective _ (inferInstanceAs (Injective (I.cochainComplex.X i)))
  let a := (F.mapHomologicalComplex (.up ℤ)).map I.ι'
  have : QuasiIso a := quasiIso_map_of_preservesHomology I.ι' F
  let e : (Plus.singleFunctor D 0).obj (F.obj M) ≅ Plus.Q.obj L :=
    Plus.ι.preimageIso ((Plus.singleFunctorιIso D 0).app _ ≪≫
      (singleFunctorIsoCompQ D 0).app _ ≪≫
      Q.mapIso ((singleMapHomologicalComplex F (.up ℤ) 0).app M).symm ≪≫ asIso (Q.map a))
  have hu := Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic G
    ((HomotopyCategory.Plus.quotient D).obj L) (fun n => G.rightAcyclic_of_injective (K.X n))
  let X := (HomotopyCategory.Plus.quotient D).obj L
  let b := asIso (G.rightDerivedFunctorPlusUnith.app X) ≪≫
    G.rightDerivedFunctorPlus.mapIso ((Plus.quotientCompQhIso D).app L ≪≫ e.symm)
  exact ⟨(quotientCompQhIso E).symm.app _ ≪≫ Plus.ι.mapIso b⟩

private theorem composeEquiv {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (J : GrothendieckTopology C) (e : D ≌ E)
    [J.HasSheafCompose e.functor] [J.HasSheafCompose e.inverse] :
    (sheafCompose J e.functor).IsEquivalence := by
  have : (sheafCompose J e.functor).EssSurj := by
    constructor
    intro P
    refine ⟨(sheafCompose J e.inverse).obj P,
      ⟨(sheafToPresheaf J E).preimageIso (Functor.isoWhiskerLeft P.obj e.counitIso)⟩⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private def topIso {C D : Type*} [Category* C] [Category* D] [HasLimitsOfShape C D]
    {i : C} (hi : IsInitial i) : (evaluation C D).obj i ≅ lim :=
  (NatIso.ofComponents (fun F => (limit.isLimit F).conePointUniqueUpToIso
    (limitOfDiagramInitial hi F)) (by
      intro F G f
      exact limMap_π f i)).symm

end

section
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
variable {B : Type u} [CommRing B] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B))
local notation "H₀" => trivialSituation g
local notation "σ" => Iso.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso (CommRingCat.of B))
private def changeRing (B : Type u) [CommRing B] :
    ModuleCat.{u+1} Γ(Spec (CommRingCat.of B),⊤) ⥤ ModuleCat.{u+1} B :=
  ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom

private instance changeRing_add : (changeRing B).Additive := ⟨by intros; rfl⟩

local notation "R" => changeRing B
local notation "J" => zariski H₀


private theorem coeffIso {D : GlobalCris.Embedding (trivialSituation g)} {T : TensorTower D}
    (L : LinearRealization T (GlobalCris.structureCrystal (trivialSituation g))) :
    Nonempty (L.sheaf.obj ⋙ R ≅ crystallineModulePresheaf g) := by
  have hc := L.laws.coefficient
  rw [coefficients_structureCrystal] at hc
  obtain ⟨v,hv,hs⟩ := hc
  let e (W : GlobalCris.Object H₀) :
      (L.sheaf.obj ⋙ R).obj (op W) ≃ₗ[B] (crystallineModulePresheaf g).obj (op W) :=
    { (v W).trans AddEquiv.ulift.symm with
      map_smul' := fun b m => congrArg ULift.up (hs W ((σ).symm b) m) }
  refine ⟨NatIso.ofComponents (fun W => (e W.unop).toModuleIso) ?_⟩
  intro S S' a
  apply ModuleCat.hom_ext
  exact LinearMap.ext (fun x => congrArg ULift.up (hv _ _ a.unop x))

attribute [local instance] hasSheafify_crystallineModules enoughInjectives_crystallineModules

private theorem cohomology {D : GlobalCris.Embedding (trivialSituation g)} {T : TensorTower D}
    (L : LinearRealization T (GlobalCris.structureCrystal (trivialSituation g))) :
    let V := sheafToPresheaf (J) (ModuleCat.{u+1} Γ(Spec (CommRingCat.of B), ⊤))
    Nonempty (Q.obj ((((V ⋙ lim) ⋙ R).mapHomologicalComplex (.up ℤ)).obj
        (injectiveResolution L.sheaf).cochainComplex) ≅
      Plus.ι.obj (crystallineModules g)) := by
  intro V
  let e := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u,u,u+1} (σ).symm
  let W := sheafToPresheaf (J) (ModuleCat.{u+1} B)
  let S := sheafCompose (J) e.functor
  have : S.IsEquivalence := composeEquiv (J) e
  have : S.Additive := ⟨by intros; rfl⟩
  let a : (V ⋙ lim) ⋙ R ≅ S ⋙ W ⋙ lim :=
    Functor.isoWhiskerLeft V (preservesLimitNatIso e.functor)
  obtain ⟨b⟩ := resolved S (W ⋙ lim) L.sheaf
  obtain ⟨c⟩ := coeffIso g L
  let d : S.obj L.sheaf ≅ crystallineModuleSheaf g := W.preimageIso c
  exact ⟨Q.mapIso ((NatIso.mapHomologicalComplex a (.up ℤ)).app _) ≪≫ b ≪≫
    Plus.ι.mapIso ((W ⋙ lim).rightDerivedFunctorPlus.mapIso
      ((Plus.singleFunctor _ 0).mapIso d))⟩

end

section
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts closedPush_right closedPush_inj
variable {H : GlobalCris.Situation.{u}}

/-- Computing the direct image at the top open takes the limit over the entire
crystalline site. -/
private def closedTop (H : GlobalCris.Situation.{u}) :
    let A := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
    let W := sheafToPresheaf (Opens.grothendieckTopology H.X.carrier) A
    (closedPush H ⋙ W) ⋙ (evaluation _ _).obj (op ⊤) ≅
      sheafToPresheaf (zariski H) A ⋙ lim :=
  let A := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
  let W := sheafToPresheaf (Opens.grothendieckTopology H.X.carrier) A
  let V := sheafToPresheaf (zariski H) A
  Functor.isoWhiskerLeft (closedPush H ⋙ W) (topIso isTerminalTop.op) ≪≫
    Functor.isoWhiskerRight (closedPushIso H) _ ≪≫
    Functor.isoWhiskerLeft V (Functor.ranCompLimIso (closedOpen H).op)

end

section
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts closedPush_right closedPush_inj
variable {B : Type u} [CommRing B] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B))
local notation "H₀" => trivialSituation g
local notation "σ" => Iso.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso (CommRingCat.of B))

/-- Paper: Complete II.2.3.2.1, p. 167. Taking sections of the resolved GB direct
image over the whole space and returning along the affine base isomorphism
gives crystalline cohomology with its specified base action. -/
public theorem closedCohomology {D : GlobalCris.Embedding (trivialSituation g)}
    {T : TensorTower D} (L : LinearRealization T (GlobalCris.structureCrystal (trivialSituation g)))
    (K : CochainComplex (ModuleCat.{u} B) ℤ) :
    let A := ModuleCat.{u+1} Γ((H₀).S.scheme, ⊤)
    let W := sheafToPresheaf (Opens.grothendieckTopology (H₀).X.carrier) A
    let F := ModuleCat.restrictScalars.{u} (σ).toRingHom ⋙
      ModuleCat.uliftFunctor.{u+1,u} Γ(Spec (CommRingCat.of B),⊤)
    let P := (closedPush H₀ ⋙ W) ⋙ (evaluation _ _).obj (op ⊤)
    (Q.obj ((F.mapHomologicalComplex _).obj K) ≅ Q.obj ((P.mapHomologicalComplex _).obj
        (injectiveResolution L.sheaf).cochainComplex)) →
      Nonempty ((ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj (Q.obj K) ≅
        Plus.ι.obj (crystallineModules g)) := by
  intro A W F P d
  let I := (injectiveResolution L.sheaf).cochainComplex
  let V := sheafToPresheaf (zariski H₀) A
  let U := ModuleCat.uliftFunctor.{u+1,u} B
  let e := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u,u,u+1} (σ).symm
  let a : U ≅ F ⋙ e.functor := Functor.isoWhiskerLeft U e.counitIso.symm
  let b := Q.mapIso ((NatIso.mapHomologicalComplex (closedTop H₀) (.up ℤ)).app I)
  obtain ⟨c⟩ := cohomology g L
  exact ⟨U.mapDerivedCategoryFactors.app K ≪≫
    Q.mapIso ((NatIso.mapHomologicalComplex a (.up ℤ)).app K) ≪≫
    (e.functor.mapDerivedCategoryFactors.app ((F.mapHomologicalComplex _).obj K)).symm ≪≫
    e.functor.mapDerivedCategory.mapIso (d ≪≫ b) ≪≫
    e.functor.mapDerivedCategoryFactors.app (((V ⋙ lim).mapHomologicalComplex _).obj I) ≪≫ c⟩

end
end Masullo.PartII.Chapter2.Basis
