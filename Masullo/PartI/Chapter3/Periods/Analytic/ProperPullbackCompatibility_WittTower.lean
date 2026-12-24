module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_WittKoszul
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Change
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Limits
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackFinal_Sections
import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_WittTower_Imports

/-!
# Naturality of reduction to the integral Witt tower

Paper: Complete, Theorem I.3.5.3.2, p. 104. We use the cone maps for the
reductions, then pass to derived inverse limits via the adjunctions
for the diagonal and the inverse image of sheaves.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ProperPullback

open CategoryTheory CategoryTheory.Limits Opposite
open DerivedCategory.Plus Stacks.DerivedFunctor ProEtale Analytification AnalyticSite AnalyticEtale
open ConstantsArrow ConstantsAssembly PullbackClosure PullbackFinal
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Reduction

/-- Abstract step combining `hPieceA` with `cE.hom.naturality` under `ι`. -/
private theorem pieceA_cE_step {P D : Type 2} [Category.{2} P] [Category.{2} D]
    (ι : P ⥤ D) {a b c d e : P}
    {cE0 : a ⟶ b} {GEk : b ⟶ e} {GEm : b ⟶ d} {GEcV : d ⟶ e}
    {Rm : a ⟶ c} {cEV : c ⟶ d}
    (hk : GEk = GEm ≫ GEcV) (hnat : Rm ≫ cEV = cE0 ≫ GEm) :
    ι.map cE0 ≫ ι.map GEk = ι.map Rm ≫ ι.map cEV ≫ ι.map GEcV := by
  rw [← ι.map_comp, hk, ← Category.assoc, ← hnat, Category.assoc, ι.map_comp, ι.map_comp]

/-- Paste the reduction, transfer and inverse-limit identities. -/
private theorem reduction_pasting
    {C : Type 2} [Category.{2} C]
    {wE wD X1 X2 X3 X4 Y4 Y3 Y2 Y1 Z4 Z4' Z3 Z3' Z2 Z1 Z0 W1 : C}
    {targE : wE ⟶ X4} {targD : wD ⟶ Y4} {secMap : X4 ⟶ Y4} {wittPull : wE ⟶ wD}
    {cE_app : wE ⟶ X1} {compGE_WE : X1 ⟶ X2} {sAtE_WE_inv : X2 ⟶ X3}
    {mrE_inv : X3 ⟶ X4}
    {cD_app : wD ⟶ Y1} {compGD_WD : Y1 ⟶ Y2} {sAtD_WD_inv : Y2 ⟶ Y3} {sAtD_WD_hom : Y3 ⟶ Y2}
    {mrD_inv : Y3 ⟶ Y4} {mrD_hom : Y4 ⟶ Y3}
    {φ_RΓE : X4 ⟶ Z4} {compV_K : Z4 ⟶ Z4'} {sp_K_inv : Z4' ⟶ Y4}
    {push_mrD : Z4' ⟶ Z3'} {sp_WD_inv : Z3' ⟶ Y3}
    {V_mrD : Z4 ⟶ Z3} {compV_WD : Z3 ⟶ Z3'}
    {k_tGE : X2 ⟶ Z2} {sAtE_Z_inv : Z2 ⟶ Z3}
    {k_GE_ι : X1 ⟶ Z1} {compGE_Z : Z1 ⟶ Z2}
    {wittStep1 : wE ⟶ W1} {cE_V : W1 ⟶ Z0} {GE_cV : Z0 ⟶ Z1}
    {ρ_ι : Z1 ⟶ Y1} {τ_lim_ι : W1 ⟶ wD}
    (htargE : targE = cE_app ≫ compGE_WE ≫ sAtE_WE_inv ≫ mrE_inv)
    (htargD : targD = cD_app ≫ compGD_WD ≫ sAtD_WD_inv ≫ mrD_inv)
    (hpull : secMap = φ_RΓE ≫ compV_K ≫ sp_K_inv)
    (hnat_sp2 : sp_K_inv ≫ mrD_hom = push_mrD ≫ sp_WD_inv)
    (hnat_V : compV_K ≫ push_mrD = V_mrD ≫ compV_WD)
    (hnat_sE : sAtE_WE_inv ≫ mrE_inv ≫ φ_RΓE ≫ V_mrD = k_tGE ≫ sAtE_Z_inv)
    (hnat_GE : compGE_WE ≫ k_tGE = k_GE_ι ≫ compGE_Z)
    (hPieceA_cE : cE_app ≫ k_GE_ι = wittStep1 ≫ cE_V ≫ GE_cV)
    (hrho : compGE_Z ≫ sAtE_Z_inv ≫ compV_WD ≫ sp_WD_inv ≫ sAtD_WD_hom = ρ_ι ≫ compGD_WD)
    (hpent : cE_V ≫ GE_cV ≫ ρ_ι = τ_lim_ι ≫ cD_app)
    (hwitt : wittPull = wittStep1 ≫ τ_lim_ι)
    (hmrD_id : mrD_hom ≫ mrD_inv = 𝟙 Y4)
    (hsAtD_id : sAtD_WD_hom ≫ sAtD_WD_inv = 𝟙 Y3) :
    targE ≫ secMap = wittPull ≫ targD := by
  calc targE ≫ secMap
      = cE_app ≫ compGE_WE ≫ sAtE_WE_inv ≫ mrE_inv ≫ (secMap) := by
          rw [htargE]; simp only [Category.assoc]
    _ = cE_app ≫ compGE_WE ≫ sAtE_WE_inv ≫ mrE_inv ≫ φ_RΓE ≫ compV_K ≫ sp_K_inv ≫
          (mrD_hom ≫ mrD_inv) := by
          rw [hpull, hmrD_id, Category.comp_id]
    _ = cE_app ≫ compGE_WE ≫ sAtE_WE_inv ≫ mrE_inv ≫ φ_RΓE ≫
          (compV_K ≫ push_mrD) ≫ sp_WD_inv ≫ mrD_inv := by
          rw [← Category.assoc sp_K_inv mrD_hom, hnat_sp2]
          simp only [Category.assoc]
    _ = cE_app ≫ compGE_WE ≫ (sAtE_WE_inv ≫ mrE_inv ≫ φ_RΓE ≫ V_mrD) ≫
          compV_WD ≫ sp_WD_inv ≫ (sAtD_WD_hom ≫ sAtD_WD_inv) ≫ mrD_inv := by
          rw [hnat_V, hsAtD_id, Category.id_comp]; simp only [Category.assoc]
    _ = cE_app ≫ (compGE_WE ≫ k_tGE) ≫ sAtE_Z_inv ≫ compV_WD ≫ sp_WD_inv ≫ sAtD_WD_hom ≫
          sAtD_WD_inv ≫ mrD_inv := by
          rw [hnat_sE]; simp only [Category.assoc]
    _ = (cE_app ≫ k_GE_ι) ≫ (compGE_Z ≫ sAtE_Z_inv ≫ compV_WD ≫ sp_WD_inv ≫ sAtD_WD_hom) ≫
          sAtD_WD_inv ≫ mrD_inv := by
          rw [hnat_GE]; simp only [Category.assoc]
    _ = wittStep1 ≫ (cE_V ≫ GE_cV ≫ ρ_ι) ≫ compGD_WD ≫ sAtD_WD_inv ≫ mrD_inv := by
          rw [hPieceA_cE, hrho]; simp only [Category.assoc]
    _ = (wittStep1 ≫ τ_lim_ι) ≫ cD_app ≫ compGD_WD ≫ sAtD_WD_inv ≫ mrD_inv := by
          rw [hpent]; simp only [Category.assoc]
    _ = wittPull ≫ targD := by
          rw [hwitt, htargD]


end Reduction

section Sites

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (A : Type 1) [CommRing A]
    (u : C ⥤ D) [u.IsContinuous J K] [RepresentablyFlat u]

local instance wittFactorGrothJ : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

local instance wittFactorGrothK : IsGrothendieckAbelian.{1} (Sheaf K (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} K _

local instance wittFactorEnoughJ : EnoughInjectives (Sheaf J (ModuleCat.{1} A)) :=
  IsGrothendieckAbelian.enoughInjectives.{1}

local instance wittFactorEnoughK : EnoughInjectives (Sheaf K (ModuleCat.{1} A)) :=
  IsGrothendieckAbelian.enoughInjectives.{1}

local instance wittFactorEnoughTowJ : EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) :=
  enoughTowers J A

local instance wittFactorEnoughTowK : EnoughInjectives (ℕᵒᵖ ⥤ Sheaf K (ModuleCat.{1} A)) :=
  enoughTowers K A

local instance wittFactorEnoughTowM : EnoughInjectives (ℕᵒᵖ ⥤ ModuleCat.{1} A) :=
  enoughModuleTowers A

local instance wittFactorLimAddJ : (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance wittFactorLimAddK : (lim : (ℕᵒᵖ ⥤ Sheaf K (ModuleCat.{1} A)) ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance wittFactorLimAddM : (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance wittFactorPullLex :
    PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K) :=
  inverseImageLex J K A u

private local instance wittFactorPullLeftAdj :
    (u.sheafPullback (ModuleCat.{1} A) J K).IsLeftAdjoint :=
  (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).isLeftAdjoint

private local instance wittFactorPullAdd :
    (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
  (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).left_adjoint_additive

private local instance wittFactorLevelLexL :
    PreservesFiniteLimits (levelwise (u.sheafPullback (ModuleCat.{1} A) J K)) :=
  levelLex (u.sheafPullback (ModuleCat.{1} A) J K)

private local instance wittFactorLevelRexL :
    PreservesFiniteColimits (levelwise (u.sheafPullback (ModuleCat.{1} A) J K)) :=
  levelRex (u.sheafPullback (ModuleCat.{1} A) J K)

private local instance wittFactorWhiskerLexL :
    PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ (Sheaf J (ModuleCat.{1} A))
      (Sheaf K (ModuleCat.{1} A))).obj (u.sheafPullback (ModuleCat.{1} A) J K)) :=
  levelLex (u.sheafPullback (ModuleCat.{1} A) J K)

private local instance wittFactorWhiskerRexL :
    PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ (Sheaf J (ModuleCat.{1} A))
      (Sheaf K (ModuleCat.{1} A))).obj (u.sheafPullback (ModuleCat.{1} A) J K)) :=
  levelRex (u.sheafPullback (ModuleCat.{1} A) J K)

private local instance wittFactorConstLexJ :
    PreservesFiniteLimits (constantSheaf J (ModuleCat.{1} A)) := by
  unfold constantSheaf; infer_instance

private local instance wittFactorConstLexK :
    PreservesFiniteLimits (constantSheaf K (ModuleCat.{1} A)) := by
  unfold constantSheaf; infer_instance

private local instance wittFactorConstAddJ :
    (constantSheaf J (ModuleCat.{1} A)).Additive :=
  Functor.additive_of_preserves_binary_products _

private local instance wittFactorConstAddK :
    (constantSheaf K (ModuleCat.{1} A)).Additive :=
  Functor.additive_of_preserves_binary_products _

private def sitePhiPlus (p : ℕ)
    {ME : Sheaf J (ModuleCat.{1} A)} {MD : Sheaf K (ModuleCat.{1} A)}
    (a : ME ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj MD) :
    lim.rightDerivedFunctorPlus.obj (Q.obj (pKoszulTower p ME)) ⟶
      (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).rightDerivedFunctorPlus.obj
        (lim.rightDerivedFunctorPlus.obj (Q.obj (pKoszulTower p MD))) :=
  phiPlusModel (u.sheafPullback (ModuleCat.{1} A) J K)
    (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
    (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K) p a

private def siteCE {X : C} (tX : IsTerminal X) :
    (levelwise ((sheafSections J (ModuleCat.{1} A)).obj (op X))).rightDerivedFunctorPlus ⋙
        lim.rightDerivedFunctorPlus ≅
      lim.rightDerivedFunctorPlus ⋙
        ((sheafSections J (ModuleCat.{1} A)).obj (op X)).rightDerivedFunctorPlus := by
  have : (constantSheaf J (ModuleCat.{1} A)).IsLeftAdjoint :=
    (constantSheafAdj J (ModuleCat.{1} A) tX).isLeftAdjoint
  exact commuteLimitModel (constantSheaf J (ModuleCat.{1} A))
    ((sheafSections J (ModuleCat.{1} A)).obj (op X))
    (constantSheafAdj J (ModuleCat.{1} A) tX)

private def siteCD {Y : D} (tY : IsTerminal Y) :
    (levelwise ((sheafSections K (ModuleCat.{1} A)).obj (op Y))).rightDerivedFunctorPlus ⋙
        lim.rightDerivedFunctorPlus ≅
      lim.rightDerivedFunctorPlus ⋙
        ((sheafSections K (ModuleCat.{1} A)).obj (op Y)).rightDerivedFunctorPlus := by
  have : (constantSheaf K (ModuleCat.{1} A)).IsLeftAdjoint :=
    (constantSheafAdj K (ModuleCat.{1} A) tY).isLeftAdjoint
  exact commuteLimitModel (constantSheaf K (ModuleCat.{1} A))
    ((sheafSections K (ModuleCat.{1} A)).obj (op Y))
    (constantSheafAdj K (ModuleCat.{1} A) tY)

private def siteCV :
    (levelwise (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)).rightDerivedFunctorPlus ⋙
        lim.rightDerivedFunctorPlus ≅
      lim.rightDerivedFunctorPlus ⋙
        (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).rightDerivedFunctorPlus :=
  commuteLimitModel (u.sheafPullback (ModuleCat.{1} A) J K)
    (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
    (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K)

private def siteTau {X : C} {Y : D} (tX : IsTerminal X) (tY : IsTerminal Y) (s : Y ⟶ u.obj X) :
    (levelwise (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)).rightDerivedFunctorPlus ⋙
        (levelwise ((sheafSections J (ModuleCat.{1} A)).obj (op X))).rightDerivedFunctorPlus ≅
      (levelwise ((sheafSections K (ModuleCat.{1} A)).obj (op Y))).rightDerivedFunctorPlus := by
  let cJ := constantSheaf J (ModuleCat.{1} A)
  let cK := constantSheaf K (ModuleCat.{1} A)
  let L := u.sheafPullback (ModuleCat.{1} A) J K
  let aJ := constantSheafAdj J (ModuleCat.{1} A) tX
  let aK := constantSheafAdj K (ModuleCat.{1} A) tY
  let au := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have : cJ.IsLeftAdjoint := aJ.isLeftAdjoint
  have : cK.IsLeftAdjoint := aK.isLeftAdjoint
  have : PreservesFiniteLimits (levelwise cJ) := levelLex cJ
  have : PreservesFiniteColimits (levelwise cJ) := levelRex cJ
  have : PreservesFiniteLimits (levelwise cK) := levelLex cK
  have : PreservesFiniteColimits (levelwise cK) := levelRex cK
  have : PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{1} A) (Sheaf J (ModuleCat.{1} A))).obj cJ) :=
    levelLex cJ
  have : PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{1} A) (Sheaf J (ModuleCat.{1} A))).obj cJ) :=
    levelRex cJ
  have : PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{1} A) (Sheaf K (ModuleCat.{1} A))).obj cK) :=
    levelLex cK
  have : PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{1} A) (Sheaf K (ModuleCat.{1} A))).obj cK) :=
    levelRex cK
  let t := au.whiskerRight ℕᵒᵖ
  let wlam := (Functor.whiskeringRight ℕᵒᵖ _ _).mapIso (constantSheafPullIso J K A u tX tY s)
  let dWlam := mapDerivedCategoryPlusCompIso (levelwise cJ) (levelwise L) ≪≫
    derivedIsoPlus (L := levelwise cJ ⋙ levelwise L) (R := levelwise cK) wlam
  exact (((derivedAdjPlus (aJ.whiskerRight ℕᵒᵖ)).comp
    (derivedAdjPlus t)).ofNatIsoLeft dWlam).rightAdjointUniq
      (derivedAdjPlus (aK.whiskerRight ℕᵒᵖ))

private def siteRho {X : C} {Y : D} (tX : IsTerminal X) (tY : IsTerminal Y) (s : Y ⟶ u.obj X) :
    (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).rightDerivedFunctorPlus ⋙
        ((sheafSections J (ModuleCat.{1} A)).obj (op X)).rightDerivedFunctorPlus ≅
      ((sheafSections K (ModuleCat.{1} A)).obj (op Y)).rightDerivedFunctorPlus := by
  let cJ := constantSheaf J (ModuleCat.{1} A)
  let cK := constantSheaf K (ModuleCat.{1} A)
  let L := u.sheafPullback (ModuleCat.{1} A) J K
  let aJ := constantSheafAdj J (ModuleCat.{1} A) tX
  let aK := constantSheafAdj K (ModuleCat.{1} A) tY
  let au := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have : cJ.IsLeftAdjoint := aJ.isLeftAdjoint
  have : cK.IsLeftAdjoint := aK.isLeftAdjoint
  let dLam := mapDerivedCategoryPlusCompIso cJ L ≪≫
    derivedIsoPlus (constantSheafPullIso J K A u tX tY s)
  exact (((derivedAdjPlus aJ).comp (derivedAdjPlus au)).ofNatIsoLeft dLam).rightAdjointUniq
    (derivedAdjPlus aK)


private theorem completionSections (p : ℕ)
    {ME : Sheaf J (ModuleCat.{1} A)} {MD : Sheaf K (ModuleCat.{1} A)}
    (a : ME ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj MD) :
    let V := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
    let LPD := lim.rightDerivedFunctorPlus.obj (Q.obj (pKoszulTower p MD))
    sectionsMap J K A u (koszulCompletionPush J K A u p a) =
      (RΓ J A).map (ι.map (sitePhiPlus J K A u p a)) ≫
        (RΓ J A).map ((rightDerivedFunctorPlusCompιIso V).hom.app LPD) ≫
        (sectionsPush J K A u).inv.app (ι.obj LPD) := by
  intro V LPD
  let L := u.sheafPullback (ModuleCat.{1} A) J K
  let au : L ⊣ V := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have h : koszulCompletionPush J K A u p a =
      ι.map (sitePhiPlus J K A u p a) ≫ (rightDerivedFunctorPlusCompιIso V).hom.app LPD :=
    by
      rw [koszulCompletionPush_eq]
      exact koszulCompletionChange_transpose L V au p a
  unfold sectionsMap
  erw [h, (RΓ J A).map_comp, Category.assoc]
  rfl

private theorem sectionsLimit_formula {X : C} (tX : IsTerminal X)
    (W : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) :
    let G := (sheafSections J (ModuleCat.{1} A)).obj (op X)
    let T := Q.obj ((inDegreeZero _).obj W)
    ((sectionsLimit J A tX).app W).hom =
      ι.map ((siteCE J A tX).hom.app T) ≫
        (rightDerivedFunctorPlusCompιIso G).hom.app (lim.rightDerivedFunctorPlus.obj T) ≫
        (sectionsAtModel J A tX).inv.app (ι.obj (lim.rightDerivedFunctorPlus.obj T)) := by
  intro G T
  have h := sectionsLimit_hom_app J A tX W
  dsimp only at h
  rw [commuteLimit_eq] at h
  exact h

private theorem tower_pieceA (p : ℕ)
    {ME : Sheaf J (ModuleCat.{1} A)} {MD : Sheaf K (ModuleCat.{1} A)}
    {WE : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)} {WD : ℕᵒᵖ ⥤ Sheaf K (ModuleCat.{1} A)}
    (a : ME ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj MD)
    (cT : WE ⟶ (levelwise (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)).obj WD)
    (qE : (Functor.const ℕᵒᵖ).obj ME ⟶ WE) (qD : (Functor.const ℕᵒᵖ).obj MD ⟶ WD)
    (mrE : Q.obj (pKoszulTower p ME) ≅ Q.obj ((inDegreeZero _).obj WE))
    (mrD : Q.obj (pKoszulTower p MD) ≅ Q.obj ((inDegreeZero _).obj WD))
    (hmrE : KoszulReductionHom p ME WE qE mrE)
    (hmrD : KoszulReductionHom p MD WD qD mrD)
    (hsq :
      (levelwise (u.sheafPullback (ModuleCat.{1} A) J K)).map qE ≫
          (((u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).whiskerRight ℕᵒᵖ).homEquiv WE WD).symm cT =
        degreeZeroMapModel (u.sheafPullback (ModuleCat.{1} A) J K)
          (((u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).homEquiv ME MD).symm a) ≫ qD) :
    let V := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
    let KWD := Q.obj ((inDegreeZero _).obj WD)
    let k := lim.rightDerivedFunctorPlus.map mrE.inv ≫ sitePhiPlus J K A u p a ≫
      V.rightDerivedFunctorPlus.map (lim.rightDerivedFunctorPlus.map mrD.hom)
    let unitV := Q.map (ConstantsAssembly.singleMap (levelwise V) cT) ≫
      (levelwise V).mapCochainComplexPlusDerivedUnit.app ((inDegreeZero _).obj WD)
    k = lim.rightDerivedFunctorPlus.map unitV ≫ (siteCV J K A u).hom.app KWD := by
  intro V KWD k unitV
  let L := u.sheafPullback (ModuleCat.{1} A) J K
  let au : L ⊣ V := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  exact koszulReduction_natural L V au p a cT qE qD mrE mrD hmrE hmrD hsq

private theorem tower_pieceA_cE {X : C} (tX : IsTerminal X) (p : ℕ)
    {ME : Sheaf J (ModuleCat.{1} A)} {MD : Sheaf K (ModuleCat.{1} A)}
    {WE : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)} {WD : ℕᵒᵖ ⥤ Sheaf K (ModuleCat.{1} A)}
    (a : ME ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj MD)
    (cT : WE ⟶ (levelwise (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)).obj WD)
    (qE : (Functor.const ℕᵒᵖ).obj ME ⟶ WE) (qD : (Functor.const ℕᵒᵖ).obj MD ⟶ WD)
    (mrE : Q.obj (pKoszulTower p ME) ≅ Q.obj ((inDegreeZero _).obj WE))
    (mrD : Q.obj (pKoszulTower p MD) ≅ Q.obj ((inDegreeZero _).obj WD))
    (hmrE : KoszulReductionHom p ME WE qE mrE)
    (hmrD : KoszulReductionHom p MD WD qD mrD)
    (hsq :
      (levelwise (u.sheafPullback (ModuleCat.{1} A) J K)).map qE ≫
          (((u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).whiskerRight ℕᵒᵖ).homEquiv WE WD).symm cT =
        degreeZeroMapModel (u.sheafPullback (ModuleCat.{1} A) J K)
          (((u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).homEquiv ME MD).symm a) ≫ qD) :
    let GJ := (sheafSections J (ModuleCat.{1} A)).obj (op X)
    let V := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
    let KWE := Q.obj ((inDegreeZero _).obj WE)
    let KWD := Q.obj ((inDegreeZero _).obj WD)
    let k := lim.rightDerivedFunctorPlus.map mrE.inv ≫ sitePhiPlus J K A u p a ≫
      V.rightDerivedFunctorPlus.map (lim.rightDerivedFunctorPlus.map mrD.hom)
    let unitV := Q.map (ConstantsAssembly.singleMap (levelwise V) cT) ≫
      (levelwise V).mapCochainComplexPlusDerivedUnit.app ((inDegreeZero _).obj WD)
    ι.map ((siteCE J A tX).hom.app KWE) ≫ ι.map (GJ.rightDerivedFunctorPlus.map k) =
      ι.map ((RlimModules A).map ((levelwise GJ).rightDerivedFunctorPlus.map unitV)) ≫
        ι.map ((siteCE J A tX).hom.app ((levelwise V).rightDerivedFunctorPlus.obj KWD)) ≫
        ι.map (GJ.rightDerivedFunctorPlus.map ((siteCV J K A u).hom.app KWD)) := by
  intro GJ V KWE KWD k unitV
  have hPieceA := tower_pieceA J K A u p a cT qE qD mrE mrD hmrE hmrD hsq
  exact pieceA_cE_step ι
    ((congrArg GJ.rightDerivedFunctorPlus.map hPieceA).trans (GJ.rightDerivedFunctorPlus.map_comp _ _))
    ((siteCE J A tX).hom.naturality unitV)

private theorem tower_witt {X : C} {Y : D} (tX : IsTerminal X) (tY : IsTerminal Y)
    (s : Y ⟶ u.obj X)
    {WE : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)} {WD : ℕᵒᵖ ⥤ Sheaf K (ModuleCat.{1} A)}
    (cT : WE ⟶ (levelwise (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)).obj WD)
    (σ : levelwise (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K) ⋙
        levelwise ((sheafSections J (ModuleCat.{1} A)).obj (op X)) ⟶
      levelwise ((sheafSections K (ModuleCat.{1} A)).obj (op Y)))
    (hI : AcyclicImage (levelwise (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K))
      (levelwise ((sheafSections J (ModuleCat.{1} A)).obj (op X))))
    (wittPull : ι.obj ((RlimModules A).obj
      ((derivedSections (levelwise ((sheafSections J (ModuleCat.{1} A)).obj (op X)))).obj WE)) ⟶
      ι.obj ((RlimModules A).obj
      ((derivedSections (levelwise ((sheafSections K (ModuleCat.{1} A)).obj (op Y)))).obj WD)))
    (hσ : ∀ (T : ℕᵒᵖ ⥤ Sheaf K (ModuleCat.{1} A)) (k : ℕᵒᵖ),
      (σ.app T).app k = (sectionsChangeOf J K u A s).app (T.obj k))
    (hwitt_def : wittPull = ι.map ((RlimModules A).map
      ((levelwise ((sheafSections J (ModuleCat.{1} A)).obj (op X))).rightDerivedFunctorPlus.map
          (Q.map (ConstantsAssembly.singleMap
            (levelwise (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)) cT)) ≫
        (siteTransfer (levelwise (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K))
          (levelwise ((sheafSections J (ModuleCat.{1} A)).obj (op X)))
          (levelwise ((sheafSections K (ModuleCat.{1} A)).obj (op Y))) σ hI).app
            ((inDegreeZero _).obj WD)))) :
    let GJ := (sheafSections J (ModuleCat.{1} A)).obj (op X)
    let V := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
    let KWD := Q.obj ((inDegreeZero _).obj WD)
    let unitV := Q.map (ConstantsAssembly.singleMap (levelwise V) cT) ≫
      (levelwise V).mapCochainComplexPlusDerivedUnit.app ((inDegreeZero _).obj WD)
    wittPull =
      ι.map ((RlimModules A).map ((levelwise GJ).rightDerivedFunctorPlus.map unitV)) ≫
        ι.map ((RlimModules A).map ((siteTau J K A u tX tY s).hom.app KWD)) := by
  intro GJ V KWD unitV
  let cJ := constantSheaf J (ModuleCat.{1} A)
  let cK := constantSheaf K (ModuleCat.{1} A)
  let GK := (sheafSections K (ModuleCat.{1} A)).obj (op Y)
  let L := u.sheafPullback (ModuleCat.{1} A) J K
  let aJ : cJ ⊣ GJ := constantSheafAdj J (ModuleCat.{1} A) tX
  let aK : cK ⊣ GK := constantSheafAdj K (ModuleCat.{1} A) tY
  let au : L ⊣ V := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have : cJ.IsLeftAdjoint := aJ.isLeftAdjoint
  have : cK.IsLeftAdjoint := aK.isLeftAdjoint
  have : PreservesFiniteLimits (levelwise cJ) := levelLex cJ
  have : PreservesFiniteColimits (levelwise cJ) := levelRex cJ
  have : PreservesFiniteLimits (levelwise cK) := levelLex cK
  have : PreservesFiniteColimits (levelwise cK) := levelRex cK
  have : PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{1} A) (Sheaf J (ModuleCat.{1} A))).obj cJ) :=
    levelLex cJ
  have : PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{1} A) (Sheaf J (ModuleCat.{1} A))).obj cJ) :=
    levelRex cJ
  have : PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{1} A) (Sheaf K (ModuleCat.{1} A))).obj cK) :=
    levelLex cK
  have : PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{1} A) (Sheaf K (ModuleCat.{1} A))).obj cK) :=
    levelRex cK
  let t : levelwise L ⊣ levelwise V := au.whiskerRight ℕᵒᵖ
  let lam := constantSheafPullIso J K A u tX tY s
  let wlam := (Functor.whiskeringRight ℕᵒᵖ _ _).mapIso lam
  have hσ_eq : (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).hom =
      sectionsChangeOf J K u A s :=
    sectionsChangeOf_eq_rightAdjointUniq J K A u tX tY s
  have hwσ_eq : ((((aJ.whiskerRight ℕᵒᵖ).comp t).ofNatIsoLeft wlam).rightAdjointUniq
      (aK.whiskerRight ℕᵒᵖ)).hom = σ := by
    apply NatTrans.ext
    funext T
    apply NatTrans.ext
    funext k
    exact (NatTrans.congr_app hσ_eq (T.obj k)).trans (hσ T k).symm
  have hst : (siteTransfer (levelwise V) (levelwise GJ) (levelwise GK) σ hI).app
        ((inDegreeZero _).obj WD) =
      (levelwise GJ).rightDerivedFunctorPlus.map
          ((levelwise V).mapCochainComplexPlusDerivedUnit.app ((inDegreeZero _).obj WD)) ≫
        (siteTau J K A u tX tY s).hom.app KWD := by
    have h1 := siteTransfer_eq_rightAdjointUniq (levelwise cJ) (levelwise cK) (levelwise L)
      (levelwise GJ) (levelwise GK) (levelwise V)
      (aJ.whiskerRight ℕᵒᵖ) (aK.whiskerRight ℕᵒᵖ) t wlam hI (InvertMu.derivedIso_hom_app_Q _ _ _) ((inDegreeZero _).obj WD)
    dsimp only at h1
    erw [hwσ_eq] at h1
    exact h1
  have hinner :
      (levelwise GJ).rightDerivedFunctorPlus.map (Q.map (ConstantsAssembly.singleMap (levelwise V) cT)) ≫
        (siteTransfer (levelwise V) (levelwise GJ) (levelwise GK) σ hI).app ((inDegreeZero _).obj WD) =
      (levelwise GJ).rightDerivedFunctorPlus.map unitV ≫ (siteTau J K A u tX tY s).hom.app KWD :=
    (congrArg (_ ≫ ·) hst).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((levelwise GJ).rightDerivedFunctorPlus.map_comp _ _).symm))
  exact hwitt_def.trans
    ((congrArg (fun g => ι.map ((RlimModules A).map g)) hinner).trans
      ((congrArg ι.map ((RlimModules A).map_comp _ _)).trans (ι.map_comp _ _)))

private theorem tower_pent {X : C} {Y : D} (tX : IsTerminal X) (tY : IsTerminal Y)
    (s : Y ⟶ u.obj X) (KWD : DerivedCategory.Plus (ℕᵒᵖ ⥤ Sheaf K (ModuleCat.{1} A))) :
    let GJ := (sheafSections J (ModuleCat.{1} A)).obj (op X)
    let V := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
    let LWD := lim.rightDerivedFunctorPlus.obj KWD
    ι.map ((siteCE J A tX).hom.app ((levelwise V).rightDerivedFunctorPlus.obj KWD)) ≫
        ι.map (GJ.rightDerivedFunctorPlus.map ((siteCV J K A u).hom.app KWD)) ≫
        ι.map ((siteRho J K A u tX tY s).hom.app LWD) =
      ι.map ((RlimModules A).map ((siteTau J K A u tX tY s).hom.app KWD)) ≫
        ι.map ((siteCD K A tY).hom.app KWD) := by
  intro GJ V LWD
  let cJ := constantSheaf J (ModuleCat.{1} A)
  let cK := constantSheaf K (ModuleCat.{1} A)
  let GK := (sheafSections K (ModuleCat.{1} A)).obj (op Y)
  let L := u.sheafPullback (ModuleCat.{1} A) J K
  let aJ : cJ ⊣ GJ := constantSheafAdj J (ModuleCat.{1} A) tX
  let aK : cK ⊣ GK := constantSheafAdj K (ModuleCat.{1} A) tY
  let au : L ⊣ V := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have : cJ.IsLeftAdjoint := aJ.isLeftAdjoint
  have : cK.IsLeftAdjoint := aK.isLeftAdjoint
  have hpent :
      lim.rightDerivedFunctorPlus.map ((siteTau J K A u tX tY s).hom.app KWD) ≫
          (siteCD K A tY).hom.app KWD =
      (siteCE J A tX).hom.app ((levelwise V).rightDerivedFunctorPlus.obj KWD) ≫
        GJ.rightDerivedFunctorPlus.map ((siteCV J K A u).hom.app KWD) ≫
        (siteRho J K A u tX tY s).hom.app LWD :=
    pentagon_commuteLimitModel cJ cK L GJ GK V aJ aK au
      (constantSheafPullIso J K A u tX tY s) KWD
  exact (congrArg (ι.map _ ≫ ·) (ι.map_comp _ _).symm).trans
    ((ι.map_comp _ _).symm.trans ((congrArg ι.map hpent.symm).trans (ι.map_comp _ _)))

/-- The Koszul completion and the limit of the quotients give the same map
on sections when the reductions intertwine the coefficient maps. -/
theorem reduction_sections_square
    {X : C} {Y : D} (tX : IsTerminal X) (tY : IsTerminal Y) (s : Y ⟶ u.obj X)
    (p : ℕ)
    (GJ : Sheaf J (ModuleCat.{1} A) ⥤ ModuleCat.{1} A) [instGJ : GJ.Additive]
    (hGJ : GJ = (sheafSections J (ModuleCat.{1} A)).obj (op X))
    (GK : Sheaf K (ModuleCat.{1} A) ⥤ ModuleCat.{1} A) [instGK : GK.Additive]
    (hGK : GK = (sheafSections K (ModuleCat.{1} A)).obj (op Y))
    (V : Sheaf K (ModuleCat.{1} A) ⥤ Sheaf J (ModuleCat.{1} A)) [instV : V.Additive]
    (hV : V = u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
    {ME : Sheaf J (ModuleCat.{1} A)} {MD : Sheaf K (ModuleCat.{1} A)}
    {WE : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)} {WD : ℕᵒᵖ ⥤ Sheaf K (ModuleCat.{1} A)}
    (a : ME ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj MD)
    (cT : WE ⟶ (levelwise V).obj WD)
    (cT' : WE ⟶ (levelwise (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)).obj WD)
    (hcT : HEq cT cT')
    (qE : (Functor.const ℕᵒᵖ).obj ME ⟶ WE)
    (qD : (Functor.const ℕᵒᵖ).obj MD ⟶ WD)
    (mrE : Q.obj (pKoszulTower p ME) ≅ Q.obj ((inDegreeZero _).obj WE))
    (mrD : Q.obj (pKoszulTower p MD) ≅ Q.obj ((inDegreeZero _).obj WD))
    (targE : ι.obj ((RlimModules A).obj ((derivedSections (levelwise GJ)).obj WE)) ⟶
      (RΓ J A).obj (koszulCompletion p ME))
    (targD : ι.obj ((RlimModules A).obj ((derivedSections (levelwise GK)).obj WD)) ⟶
      (RΓ K A).obj (koszulCompletion p MD))
    (σ : levelwise V ⋙ levelwise GJ ⟶ levelwise GK)
    (hI : AcyclicImage (levelwise V) (levelwise GJ))
    (wittPull : ι.obj ((RlimModules A).obj ((derivedSections (levelwise GJ)).obj WE)) ⟶
      ι.obj ((RlimModules A).obj ((derivedSections (levelwise GK)).obj WD)))
    (hmrE : KoszulReductionHom p ME WE qE mrE)
    (hmrD : KoszulReductionHom p MD WD qD mrD)
    (hsq :
      have := (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).left_adjoint_additive
      (levelwise (u.sheafPullback (ModuleCat.{1} A) J K)).map qE ≫
          (((u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).whiskerRight ℕᵒᵖ).homEquiv WE WD).symm cT' =
        degreeZeroMapModel (u.sheafPullback (ModuleCat.{1} A) J K)
          (((u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).homEquiv ME MD).symm a) ≫ qD)
    (htargE : HEq targE (((sectionsLimit J A tX).app WE).hom ≫
      (RΓ J A).map (ι.map (lim.rightDerivedFunctorPlus.map mrE.inv))))
    (htargD : HEq targD (((sectionsLimit K A tY).app WD).hom ≫
      (RΓ K A).map (ι.map (lim.rightDerivedFunctorPlus.map mrD.inv))))
    (hσ : ∀ (T : ℕᵒᵖ ⥤ Sheaf K (ModuleCat.{1} A)) (k : ℕᵒᵖ),
      HEq ((σ.app T).app k) ((sectionsChangeOf J K u A s).app (T.obj k)))
    (hwitt_def : wittPull = ι.map ((RlimModules A).map
      (siteArrow (levelwise V) (levelwise GJ) (levelwise GK) σ hI cT))) :
    targE ≫ sectionsMap J K A u (koszulCompletionPush J K A u p a) = wittPull ≫ targD := by
  subst hGJ; subst hGK; subst hV
  cases hcT
  have htargE' := eq_of_heq htargE
  have htargD' := eq_of_heq htargD
  have hσ' : ∀ (T : ℕᵒᵖ ⥤ Sheaf K (ModuleCat.{1} A)) (k : ℕᵒᵖ),
      (σ.app T).app k = (sectionsChangeOf J K u A s).app (T.obj k) :=
    fun T k => eq_of_heq (hσ T k)
  let GJ0 := (sheafSections J (ModuleCat.{1} A)).obj (op X)
  let GK0 := (sheafSections K (ModuleCat.{1} A)).obj (op Y)
  let V0 := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
  let KWE := Q.obj ((inDegreeZero _).obj WE)
  let KWD := Q.obj ((inDegreeZero _).obj WD)
  let LWE := lim.rightDerivedFunctorPlus.obj KWE
  let LWD := lim.rightDerivedFunctorPlus.obj KWD
  let LPD := lim.rightDerivedFunctorPlus.obj (Q.obj (pKoszulTower p MD))
  let VLWD := V0.rightDerivedFunctorPlus.obj LWD
  let mE_inv := lim.rightDerivedFunctorPlus.map mrE.inv
  let mD_hom := lim.rightDerivedFunctorPlus.map mrD.hom
  let mD_inv := lim.rightDerivedFunctorPlus.map mrD.inv
  let φPlus := sitePhiPlus J K A u p a
  let k := mE_inv ≫ φPlus ≫ V0.rightDerivedFunctorPlus.map mD_hom
  have hsLimE' : ((sectionsLimit J A tX).app WE).hom =
      ι.map ((siteCE J A tX).hom.app KWE) ≫
        (rightDerivedFunctorPlusCompιIso GJ0).hom.app LWE ≫
        (sectionsAtModel J A tX).inv.app (ι.obj LWE) := sectionsLimit_formula J A tX WE
  have hsLimD' : ((sectionsLimit K A tY).app WD).hom =
      ι.map ((siteCD K A tY).hom.app KWD) ≫
        (rightDerivedFunctorPlusCompιIso GK0).hom.app LWD ≫
        (sectionsAtModel K A tY).inv.app (ι.obj LWD) := sectionsLimit_formula K A tY WD
  have htargE_full : targE =
      ι.map ((siteCE J A tX).hom.app KWE) ≫
        (rightDerivedFunctorPlusCompιIso GJ0).hom.app LWE ≫
        (sectionsAtModel J A tX).inv.app (ι.obj LWE) ≫
        (RΓ J A).map (ι.map mE_inv) :=
    (htargE'.trans (congrArg (· ≫ _) hsLimE')).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  have htargD_full : targD =
      ι.map ((siteCD K A tY).hom.app KWD) ≫
        (rightDerivedFunctorPlusCompιIso GK0).hom.app LWD ≫
        (sectionsAtModel K A tY).inv.app (ι.obj LWD) ≫
        (RΓ K A).map (ι.map mD_inv) :=
    (htargD'.trans (congrArg (· ≫ _) hsLimD')).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  have hpull_eq := completionSections J K A u p a
  have hPieceA_cE := tower_pieceA_cE J K A u tX p a cT' qE qD mrE mrD hmrE hmrD hsq
  have hwitt := tower_witt J K A u tX tY s cT' σ hI wittPull hσ' hwitt_def
  have hpent' := tower_pent J K A u tX tY s KWD
  have : (constantSheaf J (ModuleCat.{1} A)).IsLeftAdjoint :=
    (constantSheafAdj J (ModuleCat.{1} A) tX).isLeftAdjoint
  have : (constantSheaf K (ModuleCat.{1} A)).IsLeftAdjoint :=
    (constantSheafAdj K (ModuleCat.{1} A) tY).isLeftAdjoint
  have hrho :
      (rightDerivedFunctorPlusCompιIso GJ0).hom.app VLWD ≫
        (sectionsAtModel J A tX).inv.app (ι.obj VLWD) ≫
        (RΓ J A).map ((rightDerivedFunctorPlusCompιIso V0).hom.app LWD) ≫
        (sectionsPush J K A u).inv.app (ι.obj LWD) ≫
        (sectionsAtModel K A tY).hom.app (ι.obj LWD) =
      ι.map ((siteRho J K A u tX tY s).hom.app LWD) ≫
        (rightDerivedFunctorPlusCompιIso GK0).hom.app LWD :=
    rho_eq_sectionsPush J K A u tX tY s (fun X => sectionsPush_unit_app J K A u X) (InvertMu.derivedIso_hom_app_Q _ _ _) LWD
  have hnat_sp2 :
      (sectionsPush J K A u).inv.app (ι.obj LPD) ≫ (RΓ K A).map (ι.map mD_hom) =
      (RΓ J A).map ((derivedPush J K A u).map (ι.map mD_hom)) ≫
        (sectionsPush J K A u).inv.app (ι.obj LWD) :=
    ((sectionsPush J K A u).inv.naturality (ι.map mD_hom)).symm
  have hnat_V :
      (RΓ J A).map ((rightDerivedFunctorPlusCompιIso V0).hom.app LPD) ≫
        (RΓ J A).map ((derivedPush J K A u).map (ι.map mD_hom)) =
      (RΓ J A).map (ι.map (V0.rightDerivedFunctorPlus.map mD_hom)) ≫
        (RΓ J A).map ((rightDerivedFunctorPlusCompιIso V0).hom.app LWD) := by
    have hn := (rightDerivedFunctorPlusCompιIso V0).hom.naturality mD_hom
    dsimp only [Functor.comp_map] at hn
    exact ((RΓ J A).map_comp _ _).symm.trans
      ((congrArg (RΓ J A).map hn.symm).trans ((RΓ J A).map_comp _ _))
  have hnat_sE :
      (sectionsAtModel J A tX).inv.app (ι.obj LWE) ≫
        (RΓ J A).map (ι.map mE_inv) ≫ (RΓ J A).map (ι.map φPlus) ≫
        (RΓ J A).map (ι.map (V0.rightDerivedFunctorPlus.map mD_hom)) =
      (totalRightDerived GJ0).map (ι.map k) ≫ (sectionsAtModel J A tX).inv.app (ι.obj VLWD) := by
    have hn := (sectionsAtModel J A tX).inv.naturality (ι.map k)
    have hk : (RΓ J A).map (ι.map k) =
        (RΓ J A).map (ι.map mE_inv) ≫ (RΓ J A).map (ι.map φPlus) ≫
          (RΓ J A).map (ι.map (V0.rightDerivedFunctorPlus.map mD_hom)) :=
      (congrArg (RΓ J A).map ((ι.map_comp _ _).trans
        (congrArg (_ ≫ ·) (ι.map_comp _ _)))).trans
        (((RΓ J A).map_comp _ _).trans (congrArg (_ ≫ ·) ((RΓ J A).map_comp _ _)))
    exact (congrArg ((sectionsAtModel J A tX).inv.app (ι.obj LWE) ≫ ·) hk.symm).trans hn.symm
  have hnat_GE :
      (rightDerivedFunctorPlusCompιIso GJ0).hom.app LWE ≫ (totalRightDerived GJ0).map (ι.map k) =
      ι.map (GJ0.rightDerivedFunctorPlus.map k) ≫
        (rightDerivedFunctorPlusCompιIso GJ0).hom.app VLWD :=
    ((rightDerivedFunctorPlusCompιIso GJ0).hom.naturality k).symm
  have hmrD_id : (RΓ K A).map (ι.map mD_hom) ≫ (RΓ K A).map (ι.map mD_inv) = 𝟙 _ :=
    ((RΓ K A).map_comp _ _).symm.trans
      ((congrArg (RΓ K A).map ((ι.map_comp _ _).symm.trans
        ((congrArg ι.map ((lim.rightDerivedFunctorPlus.map_comp _ _).symm.trans
          ((congrArg lim.rightDerivedFunctorPlus.map (Iso.hom_inv_id _)).trans
            (lim.rightDerivedFunctorPlus.map_id _)))).trans (ι.map_id _)))).trans
        ((RΓ K A).map_id _))
  have hsAtD_id :
      (sectionsAtModel K A tY).hom.app (ι.obj LWD) ≫
        (sectionsAtModel K A tY).inv.app (ι.obj LWD) = 𝟙 _ :=
    Iso.hom_inv_id_app _ _
  exact reduction_pasting htargE_full htargD_full hpull_eq hnat_sp2 hnat_V hnat_sE hnat_GE
    hPieceA_cE hrho hpent' hwitt hmrD_id hsAtD_id

end Sites

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback
