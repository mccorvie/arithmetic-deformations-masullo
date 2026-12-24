module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_Completion_Adj
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Change
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactDerivedHomologyComposition

/-!
# Site sections transfer and `sectionsPush` compatibility (Strip 3b)

Identifies `sectionsChangeOf` between terminal objects with `underivedSectionsIso`,
computes `siteTransfer` as a derived `rightAdjointUniq` isomorphism, and identifies
that isomorphism with `sectionsPush` across `sectionsAtModel` and `rightDerivedFunctorPlusCompιIso`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ProperPullback

open CategoryTheory CategoryTheory.Limits Opposite
open DerivedCategory.Plus Stacks.DerivedFunctor ConstantsArrow ConstantsAssembly PullbackFinal

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section SectionsTransfer

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (A : Type 1) [CommRing A]
    (u : C ⥤ D) [u.IsContinuous J K] [RepresentablyFlat u]

local instance sheafGrothJ : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

local instance sheafGrothK : IsGrothendieckAbelian.{1} (Sheaf K (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} K (ModuleCat.{1} A)

local instance sheafLimJ : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
  hasLimitsOfShape_of_essentiallySmall.{1} _ _

local instance sheafLimK : HasLimitsOfShape Dᵒᵖ (ModuleCat.{1} A) :=
  hasLimitsOfShape_of_essentiallySmall.{1} _ _

local instance limAddJ : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance limAddK : (lim : (Dᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Evaluation at a terminal object agrees with global sections limit `Γ J`. -/
@[expose] def evalGlobalIso {X : C} (t : IsTerminal X) :
    (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim) ≅
      (sheafSections J (ModuleCat.{1} A)).obj (op X) :=
  NatIso.ofComponents (fun M =>
    have : IsIso (limit.π M.obj (op X)) :=
      (limit.isLimit M.obj).isIso_π_app_of_isInitial _ (IsTerminal.op C t)
    asIso (limit.π M.obj (op X))) (fun {_ _} f => limMap_π f.hom _)

/-- Public mirror of `ConstantsAssembly.sectionsAt`. -/
@[expose] def sectionsAtModel {X : C} (t : IsTerminal X) :
    RΓ J A ≅ totalRightDerived ((sheafSections J (ModuleCat.{1} A)).obj (op X)) :=
  eqToIso (RΓ_def J A) ≪≫
    totalRightDerivedIsoOfIso (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim) (evalGlobalIso J A t)

/-- `sectionsChangeOf` along any morphism between terminal objects conjugates
`underivedSectionsIso` across `evalGlobalIso`. -/
theorem sectionsChangeOf_eq_underivedSectionsIso
    {X : C} {Y : D} (tX : IsTerminal X) (tY : IsTerminal Y) (s : Y ⟶ u.obj X)
    (M : Sheaf K (ModuleCat.{1} A)) :
    (evalGlobalIso J A tX).hom.app ((u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj M) ≫
        (sectionsChangeOf J K u A s).app M =
      (underivedSectionsIso J K A u).hom.app M ≫ (evalGlobalIso K A tY).hom.app M := by
  have : u.op.Initial := initial_of_representablyCoflat u.op
  rw [← cancel_epi ((underivedSectionsIso J K A u).inv.app M), Iso.inv_hom_id_app_assoc]
  have h1 : (underivedSectionsIso J K A u).inv.app M = limit.pre M.obj u.op := by
    dsimp only [underivedSectionsIso, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app]
    exact Functor.Initial.limitIso_inv u.op M.obj
  rw [h1]
  change limit.pre M.obj u.op ≫ limit.π (u.op ⋙ M.obj) (op X) ≫ M.obj.map s.op =
    limit.π M.obj (op Y)
  rw [limit.pre_π_assoc, limit.w]

/-- In particular, `sectionsChangeOf` between terminal objects is an isomorphism. -/
theorem isIso_sectionsChangeOf
    {X : C} {Y : D} (tX : IsTerminal X) (tY : IsTerminal Y) (s : Y ⟶ u.obj X) :
    IsIso (sectionsChangeOf J K u A s) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  have h := sectionsChangeOf_eq_underivedSectionsIso J K A u tX tY s M
  have heq : (sectionsChangeOf J K u A s).app M =
      (evalGlobalIso J A tX).inv.app ((u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj M) ≫
        (underivedSectionsIso J K A u).hom.app M ≫ (evalGlobalIso K A tY).hom.app M := by
    rw [← h, Iso.inv_hom_id_app_assoc]
  rw [heq]
  infer_instance

/-- The canonical left-adjoint isomorphism `constantSheaf J ⋙ u^* ≅ constantSheaf K`
whose mate is `sectionsChangeOf`. -/
@[expose] def constantSheafPullIso
    {X : C} {Y : D} (tX : IsTerminal X) (tY : IsTerminal Y) (s : Y ⟶ u.obj X) :
    constantSheaf J (ModuleCat.{1} A) ⋙ u.sheafPullback (ModuleCat.{1} A) J K ≅
      constantSheaf K (ModuleCat.{1} A) :=
  have := isIso_sectionsChangeOf J K A u tX tY s
  let σ : u.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙
      (sheafSections J (ModuleCat.{1} A)).obj (op X) ≅
      (sheafSections K (ModuleCat.{1} A)).obj (op Y) :=
    asIso (sectionsChangeOf J K u A s)
  ((constantSheafAdj J (ModuleCat.{1} A) tX).comp
    (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K)).ofNatIsoRight σ
    |>.leftAdjointUniq (constantSheafAdj K (ModuleCat.{1} A) tY)

/-- Recover `sectionsChangeOf` as the `rightAdjointUniq` isomorphism corresponding to
`constantSheafPullIso`. -/
theorem sectionsChangeOf_eq_rightAdjointUniq
    {X : C} {Y : D} (tX : IsTerminal X) (tY : IsTerminal Y) (s : Y ⟶ u.obj X) :
    let aX := constantSheafAdj J (ModuleCat.{1} A) tX
    let aY := constantSheafAdj K (ModuleCat.{1} A) tY
    let au := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
    let lam := constantSheafPullIso J K A u tX tY s
    (((aX.comp au).ofNatIsoLeft lam).rightAdjointUniq aY).hom =
      sectionsChangeOf J K u A s := by
  intro aX aY au lam
  have := isIso_sectionsChangeOf J K A u tX tY s
  let σ : u.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙
      (sheafSections J (ModuleCat.{1} A)).obj (op X) ≅
      (sheafSections K (ModuleCat.{1} A)).obj (op Y) :=
    asIso (sectionsChangeOf J K u A s)
  apply NatTrans.ext
  funext M
  apply (aY.homEquiv _ _).symm.injective
  have h1 := Adjunction.rightAdjointUniq_hom_app_counit ((aX.comp au).ofNatIsoLeft lam) aY M
  rw [Adjunction.homEquiv_counit, h1]
  have h2 := Adjunction.leftAdjointUniq_hom_app_counit
    ((aX.comp au).ofNatIsoRight σ) aY M
  have h3 : lam.inv.app ((u.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙
      (sheafSections J (ModuleCat.{1} A)).obj (op X)).obj M) ≫ (aX.comp au).counit.app M =
      (constantSheaf K (ModuleCat.{1} A)).map (σ.hom.app M) ≫ aY.counit.app M := by
    rw [← cancel_epi (lam.hom.app _), Iso.hom_inv_id_app_assoc]
    have hnat := lam.hom.naturality (σ.hom.app M)
    dsimp only [Functor.comp_map] at hnat
    rw [← Category.assoc, ← hnat, Category.assoc]
    simpa [σ, lam, constantSheafPullIso] using h2.symm
  rw [Adjunction.homEquiv_counit]
  exact h3

/-- Derived site-transfer for an isomorphism `σ : P ⋙ G ≅ H` of right adjoints (with
exact left adjoints) equals `(P.mapCochainComplexPlusDerivedUnit ⋆ G.R^+) ≫ (Q ⋆ ρ.hom)`
where `ρ` is the derived `rightAdjointUniq` iso. -/
theorem siteTransfer_eq_rightAdjointUniq
    {C₁ C₂ M : Type 2} [Category.{1} C₁] [Category.{1} C₂] [Category.{1} M]
    [Abelian C₁] [Abelian C₂] [Abelian M] [EnoughInjectives C₁] [EnoughInjectives C₂]
    (FL : M ⥤ C₁) (FR : M ⥤ C₂) (L : C₁ ⥤ C₂)
    (G : C₁ ⥤ M) (H : C₂ ⥤ M) (P : C₂ ⥤ C₁)
    [FL.Additive] [FR.Additive] [L.Additive] [G.Additive] [H.Additive] [P.Additive]
    [PreservesFiniteLimits FL] [PreservesFiniteColimits FL]
    [PreservesFiniteLimits FR] [PreservesFiniteColimits FR]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (aG : FL ⊣ G) (aH : FR ⊣ H) (aP : L ⊣ P)
    (lam : FL ⋙ L ≅ FR)
    (hacyc : AcyclicImage P G)
    (hdi : DerivedIsoAppQ (FL ⋙ L) FR lam)
    (K : CochainComplex.Plus C₂) :
    let σ := ((aG.comp aP).ofNatIsoLeft lam).rightAdjointUniq aH
    let E := mapDerivedCategoryPlusCompIso FL L ≪≫ derivedIsoPlus lam
    let ρ := (((derivedAdjPlus aG).comp (derivedAdjPlus aP)).ofNatIsoLeft E).rightAdjointUniq
      (derivedAdjPlus aH)
    (siteTransfer P G H σ.hom hacyc).app K =
      G.rightDerivedFunctorPlus.map (P.mapCochainComplexPlusDerivedUnit.app K) ≫
        ρ.hom.app (Q.obj K) := by
  intro σ E ρ
  let lhs := siteTransfer P G H σ.hom hacyc
  let rhs : P.mapCochainComplexPlus ⋙ Q ⋙ G.rightDerivedFunctorPlus ⟶
      Q ⋙ H.rightDerivedFunctorPlus :=
    Functor.whiskerRight P.mapCochainComplexPlusDerivedUnit G.rightDerivedFunctorPlus ≫
      Functor.whiskerLeft Q ρ.hom
  suffices h : lhs = rhs from NatTrans.congr_app h K
  apply ConstantsAssembly.transfer_ext P G H.rightDerivedFunctorPlus hacyc lhs rhs
  intro T
  dsimp only [lhs, rhs, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [siteTransfer_fac P G H σ.hom hacyc T]
  apply ((derivedAdjPlus aH).homEquiv _ _).symm.injective
  have hfac_G :
      G.mapCochainComplexPlusDerivedUnit.app (P.mapCochainComplexPlus.obj T) ≫
        G.rightDerivedFunctorPlus.map (P.mapCochainComplexPlusDerivedUnit.app T) ≫
        ρ.hom.app (Q.obj T) =
      (DerivedCategory.Plus.quotientCompQhIso M).inv.app
          (G.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj T)) ≫
        G.rightDerivedFunctorPlusUnith.app
          ((HomotopyCategory.Plus.quotient C₁).obj (P.mapCochainComplexPlus.obj T)) ≫
        G.rightDerivedFunctorPlus.map
          (P.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C₂).obj T)) ≫
        ρ.hom.app (Qh.obj ((HomotopyCategory.Plus.quotient C₂).obj T)) ≫
        H.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso C₂).hom.app T) := by
    rw [G.mapCochainComplexPlusDerivedUnit_app, P.mapCochainComplexPlusDerivedUnit_app]
    simp only [Category.assoc, G.rightDerivedFunctorPlus.map_comp]
    rw [← G.rightDerivedFunctorPlus.map_comp_assoc, Iso.hom_inv_id_app]
    erw [G.rightDerivedFunctorPlus.map_id, Category.id_comp]
    have hnat := ρ.hom.naturality ((DerivedCategory.Plus.quotientCompQhIso C₂).hom.app T)
    dsimp only [Functor.comp_map] at hnat
    rw [hnat]
    rfl
  have hfac_H :
      Q.map (σ.hom.mapCochainComplexPlus.app T) ≫ H.mapCochainComplexPlusDerivedUnit.app T =
      (DerivedCategory.Plus.quotientCompQhIso M).inv.app
          (G.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj T)) ≫
        Qh.map ((NatTrans.mapHomotopyCategoryPlus σ.hom).app
          ((HomotopyCategory.Plus.quotient C₂).obj T)) ≫
        H.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C₂).obj T) ≫
        H.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso C₂).hom.app T) := by
    rw [H.mapCochainComplexPlusDerivedUnit_app]
    erw [← (DerivedCategory.Plus.quotientCompQhIso M).inv.naturality_assoc
      (σ.hom.mapCochainComplexPlus.app T)]
  rw [hfac_G, hfac_H]
  let Tq := (HomotopyCategory.Plus.quotient C₂).obj T
  let PTq := (HomotopyCategory.Plus.quotient C₁).obj (P.mapCochainComplexPlus.obj T)
  have hcancel :
      ((derivedAdjPlus aH).homEquiv _ _).symm
        (Qh.map ((NatTrans.mapHomotopyCategoryPlus σ.hom).app Tq) ≫
          H.rightDerivedFunctorPlusUnith.app Tq) =
      ((derivedAdjPlus aH).homEquiv _ _).symm
        (G.rightDerivedFunctorPlusUnith.app PTq ≫
          G.rightDerivedFunctorPlus.map (P.rightDerivedFunctorPlusUnith.app Tq) ≫
          ρ.hom.app (Qh.obj Tq)) := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
      FR.mapDerivedCategoryPlus.map_comp, FR.mapDerivedCategoryPlus.map_comp,
      FR.mapDerivedCategoryPlus.map_comp, Category.assoc, Category.assoc]
    have hρ : FR.mapDerivedCategoryPlus.map (ρ.hom.app (Qh.obj Tq)) ≫
        (derivedAdjPlus aH).counit.app (Qh.obj Tq) =
        E.inv.app (G.rightDerivedFunctorPlus.obj (P.rightDerivedFunctorPlus.obj (Qh.obj Tq))) ≫
          ((derivedAdjPlus aG).comp (derivedAdjPlus aP)).counit.app (Qh.obj Tq) :=
      Adjunction.rightAdjointUniq_hom_app_counit
        (((derivedAdjPlus aG).comp (derivedAdjPlus aP)).ofNatIsoLeft E) (derivedAdjPlus aH)
        (Qh.obj Tq)
    rw [Category.assoc (FR.mapDerivedCategoryPlus.map (G.rightDerivedFunctorPlus.map _)),
      hρ, derivedAdjPlus_counit_app_Qh aH Tq]
    erw [FR.mapDerivedCategoryPlusFactorsh.hom.naturality_assoc]
    rw [← Category.assoc (FR.mapDerivedCategoryPlus.map (G.rightDerivedFunctorPlus.map _))]
    have hE1 := E.inv.naturality (G.rightDerivedFunctorPlus.map (P.rightDerivedFunctorPlusUnith.app Tq))
    dsimp only [Functor.comp_obj, Functor.comp_map] at hE1
    erw [hE1]
    rw [Category.assoc,
      ← Category.assoc (FR.mapDerivedCategoryPlus.map (G.rightDerivedFunctorPlusUnith.app _))]
    have hE2 := E.inv.naturality (G.rightDerivedFunctorPlusUnith.app PTq)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hE2
    erw [hE2]
    rw [Category.assoc]
    dsimp only [Functor.comp_map]
    rw [Adjunction.comp_counit_app,
      ← Category.assoc (L.mapDerivedCategoryPlus.map
        (FL.mapDerivedCategoryPlus.map (G.rightDerivedFunctorPlus.map _))),
      ← L.mapDerivedCategoryPlus.map_comp]
    have hnatG := (derivedAdjPlus aG).counit.naturality (P.rightDerivedFunctorPlusUnith.app Tq)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnatG
    rw [hnatG, L.mapDerivedCategoryPlus.map_comp, Category.assoc]
    rw [← Category.assoc (L.mapDerivedCategoryPlus.map (FL.mapDerivedCategoryPlus.map _)),
      ← L.mapDerivedCategoryPlus.map_comp]
    erw [derivedAdjPlus_counit_app_Qh aG PTq]
    dsimp only [Functor.id_map]
    rw [L.mapDerivedCategoryPlus.map_comp, Category.assoc,
      derivedAdjPlus_counit_app_Qh aP Tq]
    apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_injective
    let P_T := (P.mapHomologicalComplex (.up ℤ)).obj T.obj
    let GP_T := (G.mapHomologicalComplex (.up ℤ)).obj P_T
    let qM := DerivedCategory.quotientCompQhIso M
    let qC₁ := DerivedCategory.quotientCompQhIso C₁
    let qC₂ := DerivedCategory.quotientCompQhIso C₂
    have hfac_quot : ∀ {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]
        (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
        (X : CochainComplex A ℤ),
        F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient A (.up ℤ)).obj X) =
          F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso A).hom.app X) ≫
            F.mapDerivedCategoryFactors.hom.app X ≫
            (DerivedCategory.quotientCompQhIso B).inv.app ((F.mapHomologicalComplex (.up ℤ)).obj X) := by
      intro A B _ _ _ _ F _ _ _ X
      rw [Functor.mapDerivedCategoryFactorsh_hom_app]
      have hlift : (F.mapHomotopyCategoryFactors (.up ℤ)).inv.app X = 𝟙 _ := by
        rw [← cancel_epi ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.app X),
          Iso.hom_inv_id_app, Functor.mapHomotopyCategoryFactors_hom_app, Category.id_comp]
        rfl
      rw [hlift]
      erw [DerivedCategory.Qh.map_id, Category.comp_id]
    let eUnb : FR.mapDerivedCategory ≅ FL.mapDerivedCategory ⋙ L.mapDerivedCategory :=
      (InvertMu.derivedIso (FL ⋙ L) FR lam).symm ≪≫ (mapDerivedCategoryCompIso FL L).symm
    have hEinv_Q : eUnb.hom.app (DerivedCategory.Q.obj GP_T) =
        FR.mapDerivedCategoryFactors.hom.app GP_T ≫
          DerivedCategory.Q.map ((lam.inv.mapHomologicalComplex (.up ℤ)).app GP_T) ≫
          L.mapDerivedCategoryFactors.inv.app ((FL.mapHomologicalComplex (.up ℤ)).obj GP_T) ≫
          L.mapDerivedCategory.map (FL.mapDerivedCategoryFactors.inv.app GP_T) := by
      have hdi_inv : (InvertMu.derivedIso (FL ⋙ L) FR lam).inv.app (DerivedCategory.Q.obj GP_T) =
          FR.mapDerivedCategoryFactors.hom.app GP_T ≫
            DerivedCategory.Q.map ((lam.inv.mapHomologicalComplex (.up ℤ)).app GP_T) ≫
            (FL ⋙ L).mapDerivedCategoryFactors.inv.app GP_T := by
        rw [← cancel_mono ((InvertMu.derivedIso (FL ⋙ L) FR lam).hom.app
          (DerivedCategory.Q.obj GP_T)), Iso.inv_hom_id_app, hdi GP_T]
        simp only [Category.assoc]
        erw [Iso.inv_hom_id_app_assoc, ← DerivedCategory.Q.map_comp_assoc]
        have hinv : (lam.inv.mapHomologicalComplex (.up ℤ)).app GP_T ≫
            (lam.hom.mapHomologicalComplex (.up ℤ)).app GP_T = 𝟙 _ := by
          apply HomologicalComplex.Hom.ext; funext n
          exact Iso.inv_hom_id_app lam _
        rw [hinv, DerivedCategory.Q.map_id, Category.id_comp, Iso.hom_inv_id_app]
        rfl
      have hcomp_inv : (mapDerivedCategoryCompIso FL L).inv.app (DerivedCategory.Q.obj GP_T) =
          (FL ⋙ L).mapDerivedCategoryFactors.hom.app GP_T ≫
            L.mapDerivedCategoryFactors.inv.app ((FL.mapHomologicalComplex (.up ℤ)).obj GP_T) ≫
            L.mapDerivedCategory.map (FL.mapDerivedCategoryFactors.inv.app GP_T) := by
        rw [← cancel_mono ((mapDerivedCategoryCompIso FL L).hom.app (DerivedCategory.Q.obj GP_T)),
          Iso.inv_hom_id_app, mapDerivedCategoryCompIso_hom_app_Q FL L GP_T]
        simp only [Category.assoc, ← L.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app]
        erw [L.mapDerivedCategory.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc,
          Iso.hom_inv_id_app]
        rfl
      dsimp only [eUnb, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
      rw [hdi_inv, hcomp_inv]
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    have hEinv : ι.map (E.inv.app (Qh.obj (G.mapHomotopyCategoryPlus.obj PTq))) =
        FR.mapDerivedCategory.map (qM.hom.app GP_T) ≫
          FR.mapDerivedCategoryFactors.hom.app GP_T ≫
          DerivedCategory.Q.map ((lam.inv.mapHomologicalComplex (.up ℤ)).app GP_T) ≫
          L.mapDerivedCategoryFactors.inv.app ((FL.mapHomologicalComplex (.up ℤ)).obj GP_T) ≫
          L.mapDerivedCategory.map (FL.mapDerivedCategoryFactors.inv.app GP_T) ≫
          L.mapDerivedCategory.map (FL.mapDerivedCategory.map (qM.inv.app GP_T)) := by
      have hE_unb : ι.map (E.inv.app (Qh.obj (G.mapHomotopyCategoryPlus.obj PTq))) =
          eUnb.hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient M (.up ℤ)).obj GP_T)) := by
        dsimp only [E, eUnb, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
        rw [ι.map_comp, ι_map_derivedIsoPlus_inv_app]
        have hcomp1 : ι.map ((mapDerivedCategoryPlusCompIso FL L).inv.app
            (Qh.obj (G.mapHomotopyCategoryPlus.obj PTq))) =
            (mapDerivedCategoryCompIso FL L).inv.app
              (DerivedCategory.Qh.obj ((HomotopyCategory.quotient M (.up ℤ)).obj GP_T)) := by
          apply (cancel_mono (ι.map ((mapDerivedCategoryPlusCompIso FL L).hom.app _))).mp
          rw [← ι.map_comp, Iso.inv_hom_id_app, ι.map_id]
          erw [ι_map_mapDerivedCategoryPlusCompIso_hom_app, Iso.inv_hom_id_app]
          rfl
        rw [hcomp1]
        rfl
      rw [hE_unb]
      change eUnb.hom.app ((HomotopyCategory.quotient M (.up ℤ) ⋙ DerivedCategory.Qh).obj GP_T) = _
      have hnat_e := eUnb.hom.naturality (qM.hom.app GP_T)
      dsimp only [Functor.comp_map] at hnat_e
      rw [← cancel_mono (L.mapDerivedCategory.map (FL.mapDerivedCategory.map (qM.hom.app GP_T)))]
      simp only [Category.assoc, ← L.mapDerivedCategory.map_comp, ← FL.mapDerivedCategory.map_comp,
        Iso.inv_hom_id_app, FL.mapDerivedCategory.map_id]
      rw [← hnat_e, hEinv_Q]
      erw [Category.comp_id]
    have hQlhs : (HomotopyCategory.Plus.ι C₂).map
          (FR.mapHomotopyCategoryPlus.map ((NatTrans.mapHomotopyCategoryPlus σ.hom).app Tq) ≫
            aH.mapHomotopyCategoryPlus.counit.app Tq) =
        (HomotopyCategory.quotient C₂ (.up ℤ)).map
          ((FR.mapHomologicalComplex (.up ℤ)).map ((σ.hom.mapHomologicalComplex (.up ℤ)).app T.obj) ≫
            (aH.counit.mapHomologicalComplex (.up ℤ)).app T.obj) := by
      apply HomotopyCategory.eq_of_homotopy
      exact Homotopy.ofEq (by
        apply HomologicalComplex.Hom.ext
        funext n
        simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
          Functor.mapHomologicalComplex_map_f]
        repeat erw [Category.id_comp]
        erw [FR.map_id]
        repeat erw [Category.id_comp]
        erw [Category.comp_id]
        rfl)
    have hQg : (aG.mapHomotopyCategoryPlus.counit.app PTq).hom =
        (HomotopyCategory.quotient C₁ (.up ℤ)).map
          ((aG.counit.mapHomologicalComplex (.up ℤ)).app P_T) := by
      apply HomotopyCategory.eq_of_homotopy
      exact Homotopy.ofEq (by
        apply HomologicalComplex.Hom.ext
        funext n
        simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
          Functor.mapHomologicalComplex_map_f]
        repeat erw [Category.id_comp]
        erw [FL.map_id]
        repeat erw [Category.id_comp]
        erw [Category.comp_id]
        rfl)
    have hQp : (aP.mapHomotopyCategoryPlus.counit.app Tq).hom =
        (HomotopyCategory.quotient C₂ (.up ℤ)).map
          ((aP.counit.mapHomologicalComplex (.up ℤ)).app T.obj) := by
      apply HomotopyCategory.eq_of_homotopy
      exact Homotopy.ofEq (by
        apply HomologicalComplex.Hom.ext
        funext n
        simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
          Functor.mapHomologicalComplex_map_f]
        repeat erw [Category.id_comp]
        erw [L.map_id]
        repeat erw [Category.id_comp]
        erw [Category.comp_id]
        rfl)
    have hLHS_unb :
        ι.map (FR.mapDerivedCategoryPlusFactorsh.hom.app (G.mapHomotopyCategoryPlus.obj PTq) ≫
            Qh.map (FR.mapHomotopyCategoryPlus.map ((NatTrans.mapHomotopyCategoryPlus σ.hom).app Tq)) ≫
            Qh.map (aH.mapHomotopyCategoryPlus.counit.app Tq)) =
        FR.mapDerivedCategory.map (qM.hom.app GP_T) ≫
          FR.mapDerivedCategoryFactors.hom.app GP_T ≫
          DerivedCategory.Q.map
            ((FR.mapHomologicalComplex (.up ℤ)).map ((σ.hom.mapHomologicalComplex (.up ℤ)).app T.obj) ≫
              (aH.counit.mapHomologicalComplex (.up ℤ)).app T.obj) ≫
          qC₂.inv.app T.obj := by
      simp only [ι.map_comp, ← Qh.map_comp]
      change FR.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient M (.up ℤ)).obj GP_T) ≫
          DerivedCategory.Qh.map _ = _
      erw [hfac_quot FR GP_T, hQlhs, Category.assoc, Category.assoc,
        ← DerivedCategory.quotientCompQhIso_inv_naturality]
      rfl
    have hRHS_unb :
        ι.map (E.inv.app (Qh.obj (G.mapHomotopyCategoryPlus.obj PTq)) ≫
            L.mapDerivedCategoryPlus.map
              (FL.mapDerivedCategoryPlusFactorsh.hom.app (G.mapHomotopyCategoryPlus.obj PTq)) ≫
            L.mapDerivedCategoryPlus.map (Qh.map (aG.mapHomotopyCategoryPlus.counit.app PTq)) ≫
            L.mapDerivedCategoryPlusFactorsh.hom.app PTq ≫
            Qh.map (aP.mapHomotopyCategoryPlus.counit.app Tq)) =
        FR.mapDerivedCategory.map (qM.hom.app GP_T) ≫
          FR.mapDerivedCategoryFactors.hom.app GP_T ≫
          DerivedCategory.Q.map
            ((lam.inv.mapHomologicalComplex (.up ℤ)).app GP_T ≫
              (L.mapHomologicalComplex (.up ℤ)).map ((aG.counit.mapHomologicalComplex (.up ℤ)).app P_T) ≫
              (aP.counit.mapHomologicalComplex (.up ℤ)).app T.obj) ≫
          qC₂.inv.app T.obj := by
      simp only [ι.map_comp]
      rw [hEinv]
      change (FR.mapDerivedCategory.map (qM.hom.app GP_T) ≫
            FR.mapDerivedCategoryFactors.hom.app GP_T ≫
            DerivedCategory.Q.map ((lam.inv.mapHomologicalComplex (.up ℤ)).app GP_T) ≫
            L.mapDerivedCategoryFactors.inv.app ((FL.mapHomologicalComplex (.up ℤ)).obj GP_T) ≫
            L.mapDerivedCategory.map (FL.mapDerivedCategoryFactors.inv.app GP_T) ≫
            L.mapDerivedCategory.map (FL.mapDerivedCategory.map (qM.inv.app GP_T))) ≫
          L.mapDerivedCategory.map (FL.mapDerivedCategoryFactorsh.hom.app
            ((HomotopyCategory.quotient M (.up ℤ)).obj GP_T)) ≫
          L.mapDerivedCategory.map (DerivedCategory.Qh.map
            (aG.mapHomotopyCategoryPlus.counit.app PTq).hom) ≫
          L.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient C₁ (.up ℤ)).obj P_T) ≫
          DerivedCategory.Qh.map (aP.mapHomotopyCategoryPlus.counit.app Tq).hom = _
      simp only [Category.assoc]
      rw [hfac_quot FL GP_T, hfac_quot L P_T, hQg, hQp]
      simp only [L.mapDerivedCategory.map_comp, Category.assoc]
      rw [← L.mapDerivedCategory.map_comp_assoc (FL.mapDerivedCategory.map (qM.inv.app GP_T)),
        ← FL.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, FL.mapDerivedCategory.map_id,
        L.mapDerivedCategory.map_id, Category.id_comp,
        ← L.mapDerivedCategory.map_comp_assoc (FL.mapDerivedCategoryFactors.inv.app GP_T),
        Iso.inv_hom_id_app, L.mapDerivedCategory.map_id, Category.id_comp,
        ← L.mapDerivedCategory.map_comp_assoc (qC₁.inv.app _),
        ← DerivedCategory.quotientCompQhIso_inv_naturality,
        L.mapDerivedCategory.map_comp, Category.assoc,
        ← L.mapDerivedCategory.map_comp_assoc (qC₁.inv.app _)]
      erw [Iso.inv_hom_id_app]
      rw [L.mapDerivedCategory.map_id, Category.id_comp]
      have hnatL := L.mapDerivedCategoryFactors.hom.naturality
        ((aG.counit.mapHomologicalComplex (.up ℤ)).app P_T)
      dsimp only [Functor.comp_map] at hnatL
      rw [← Category.assoc (L.mapDerivedCategory.map (DerivedCategory.Q.map _))]
      erw [hnatL]
      rw [Category.assoc]
      erw [Iso.inv_hom_id_app_assoc]
      rw [← DerivedCategory.quotientCompQhIso_inv_naturality,
        ← DerivedCategory.Q.map_comp_assoc, ← DerivedCategory.Q.map_comp_assoc, Category.assoc]
      rfl
    erw [hLHS_unb, hRHS_unb]
    apply congrArg (FR.mapDerivedCategory.map (qM.hom.app GP_T) ≫
      FR.mapDerivedCategoryFactors.hom.app GP_T ≫ · ≫ qC₂.inv.app T.obj)
    apply congrArg DerivedCategory.Q.map
    apply HomologicalComplex.Hom.ext
    funext n
    have h := Adjunction.rightAdjointUniq_hom_app_counit
      ((aG.comp aP).ofNatIsoLeft lam) aH (T.obj.X n)
    dsimp only [Adjunction.ofNatIsoLeft, NatTrans.comp_app, Functor.whiskerLeft_app] at h
    rw [Adjunction.comp_counit_app] at h
    exact h
  simp only [Adjunction.homEquiv_counit, FR.mapDerivedCategoryPlus.map_comp, Category.assoc] at hcancel ⊢
  erw [(derivedAdjPlus aH).counit.naturality
    ((DerivedCategory.Plus.quotientCompQhIso C₂).hom.app T)]
  have hfin := congrArg (fun z => FR.mapDerivedCategoryPlus.map
    ((DerivedCategory.Plus.quotientCompQhIso M).inv.app
      (G.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj T))) ≫ z ≫
    (DerivedCategory.Plus.quotientCompQhIso C₂).hom.app T) hcancel
  simp only [Category.assoc] at hfin
  exact hfin

/-- On `DerivedCategory.Plus`, the `rightAdjointUniq` comparison `ρ : V.R^+ ⋙ G_J.R^+ ≅ G_K.R^+`
recovers `sectionsPush` after applying `ι` and `sectionsAtModel`. -/
theorem rho_eq_sectionsPush
    {X : C} {Y : D} (tX : IsTerminal X) (tY : IsTerminal Y) (s : Y ⟶ u.obj X)
    (hspush : SectionsPushUnit J K A u)
    (hdi :
      have : PreservesFiniteLimits (constantSheaf J (ModuleCat.{1} A)) := by
        unfold constantSheaf; infer_instance
      have : PreservesFiniteLimits (constantSheaf K (ModuleCat.{1} A)) := by
        unfold constantSheaf; infer_instance
      have : (constantSheaf J (ModuleCat.{1} A)).Additive :=
        Functor.additive_of_preserves_binary_products _
      have : (constantSheaf K (ModuleCat.{1} A)).Additive :=
        Functor.additive_of_preserves_binary_products _
      have : (constantSheaf J (ModuleCat.{1} A)).IsLeftAdjoint :=
        (constantSheafAdj J (ModuleCat.{1} A) tX).isLeftAdjoint
      have : (constantSheaf K (ModuleCat.{1} A)).IsLeftAdjoint :=
        (constantSheafAdj K (ModuleCat.{1} A) tY).isLeftAdjoint
      have : PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K) :=
        inverseImageLex J K A u
      have : (u.sheafPullback (ModuleCat.{1} A) J K).IsLeftAdjoint :=
        (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).isLeftAdjoint
      have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
        (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).left_adjoint_additive
      have : PreservesFiniteLimits
          (constantSheaf J (ModuleCat.{1} A) ⋙ u.sheafPullback (ModuleCat.{1} A) J K) :=
        comp_preservesFiniteLimits _ _
      have : PreservesFiniteColimits
          (constantSheaf J (ModuleCat.{1} A) ⋙ u.sheafPullback (ModuleCat.{1} A) J K) :=
        comp_preservesFiniteColimits _ _
      DerivedIsoAppQ
        (constantSheaf J (ModuleCat.{1} A) ⋙ u.sheafPullback (ModuleCat.{1} A) J K)
        (constantSheaf K (ModuleCat.{1} A))
        (constantSheafPullIso J K A u tX tY s))
    (Z : DerivedCategory.Plus (Sheaf K (ModuleCat.{1} A))) :
    have : PreservesFiniteLimits (constantSheaf J (ModuleCat.{1} A)) := by
      unfold constantSheaf; infer_instance
    have : PreservesFiniteLimits (constantSheaf K (ModuleCat.{1} A)) := by
      unfold constantSheaf; infer_instance
    have : (constantSheaf J (ModuleCat.{1} A)).Additive :=
      Functor.additive_of_preserves_binary_products _
    have : (constantSheaf K (ModuleCat.{1} A)).Additive :=
      Functor.additive_of_preserves_binary_products _
    have : (constantSheaf J (ModuleCat.{1} A)).IsLeftAdjoint :=
      (constantSheafAdj J (ModuleCat.{1} A) tX).isLeftAdjoint
    have : (constantSheaf K (ModuleCat.{1} A)).IsLeftAdjoint :=
      (constantSheafAdj K (ModuleCat.{1} A) tY).isLeftAdjoint
    have : PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K) :=
      inverseImageLex J K A u
    have : (u.sheafPullback (ModuleCat.{1} A) J K).IsLeftAdjoint :=
      (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).isLeftAdjoint
    have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
      (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).left_adjoint_additive
    have : EnoughInjectives (Sheaf J (ModuleCat.{1} A)) :=
      IsGrothendieckAbelian.enoughInjectives.{1}
    have : EnoughInjectives (Sheaf K (ModuleCat.{1} A)) :=
      IsGrothendieckAbelian.enoughInjectives.{1}
    let GJ := (sheafSections J (ModuleCat.{1} A)).obj (op X)
    let GK := (sheafSections K (ModuleCat.{1} A)).obj (op Y)
    let V := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
    let aJ := constantSheafAdj J (ModuleCat.{1} A) tX
    let aK := constantSheafAdj K (ModuleCat.{1} A) tY
    let au := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
    let lam := constantSheafPullIso J K A u tX tY s
    let E := mapDerivedCategoryPlusCompIso (constantSheaf J (ModuleCat.{1} A))
      (u.sheafPullback (ModuleCat.{1} A) J K) ≪≫ derivedIsoPlus lam
    let ρ := (((derivedAdjPlus aJ).comp (derivedAdjPlus au)).ofNatIsoLeft E).rightAdjointUniq
      (derivedAdjPlus aK)
    (rightDerivedFunctorPlusCompιIso GJ).hom.app (V.rightDerivedFunctorPlus.obj Z) ≫
      (sectionsAtModel J A tX).inv.app (ι.obj (V.rightDerivedFunctorPlus.obj Z)) ≫
      (RΓ J A).map ((rightDerivedFunctorPlusCompιIso V).hom.app Z) ≫
      (sectionsPush J K A u).inv.app (ι.obj Z) ≫
      (sectionsAtModel K A tY).hom.app (ι.obj Z) =
    ι.map (ρ.hom.app Z) ≫ (rightDerivedFunctorPlusCompιIso GK).hom.app Z := by
  intro _ _ _ _ _ _ _ _ _ _ _ GJ GK V aJ aK au lam E ρ
  have : PreservesFiniteLimits (constantSheaf J (ModuleCat.{1} A)) := by
    unfold constantSheaf; infer_instance
  have : PreservesFiniteLimits (constantSheaf K (ModuleCat.{1} A)) := by
    unfold constantSheaf; infer_instance
  have : (constantSheaf J (ModuleCat.{1} A)).Additive :=
    Functor.additive_of_preserves_binary_products _
  have : (constantSheaf K (ModuleCat.{1} A)).Additive :=
    Functor.additive_of_preserves_binary_products _
  have : (constantSheaf J (ModuleCat.{1} A)).IsLeftAdjoint := aJ.isLeftAdjoint
  have : (constantSheaf K (ModuleCat.{1} A)).IsLeftAdjoint := aK.isLeftAdjoint
  have : PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K) :=
    inverseImageLex J K A u
  have : (u.sheafPullback (ModuleCat.{1} A) J K).IsLeftAdjoint := au.isLeftAdjoint
  have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive := au.left_adjoint_additive
  have : EnoughInjectives (Sheaf J (ModuleCat.{1} A)) :=
    IsGrothendieckAbelian.enoughInjectives.{1}
  have : EnoughInjectives (Sheaf K (ModuleCat.{1} A)) :=
    IsGrothendieckAbelian.enoughInjectives.{1}
  let lhsNat : GK.rightDerivedFunctorPlus ⋙ ι ⟶
      V.rightDerivedFunctorPlus ⋙ GJ.rightDerivedFunctorPlus ⋙ ι :=
    Functor.whiskerRight ρ.inv ι
  let rhsNat : GK.rightDerivedFunctorPlus ⋙ ι ⟶
      V.rightDerivedFunctorPlus ⋙ GJ.rightDerivedFunctorPlus ⋙ ι :=
    (rightDerivedFunctorPlusCompιIso GK).hom ≫
      Functor.whiskerLeft ι ((sectionsAtModel K A tY).inv ≫
        (sectionsPush J K A u).hom ≫
        Functor.whiskerLeft (derivedPush J K A u) (sectionsAtModel J A tX).hom) ≫
      Functor.whiskerRight (rightDerivedFunctorPlusCompιIso V).inv (totalRightDerived GJ) ≫
      Functor.whiskerLeft V.rightDerivedFunctorPlus (rightDerivedFunctorPlusCompιIso GJ).inv
  have hrhs_app : ∀ W, rhsNat.app W =
      (rightDerivedFunctorPlusCompιIso GK).hom.app W ≫
        (sectionsAtModel K A tY).inv.app (ι.obj W) ≫
        (sectionsPush J K A u).hom.app (ι.obj W) ≫
        (sectionsAtModel J A tX).hom.app ((derivedPush J K A u).obj (ι.obj W)) ≫
        (totalRightDerived GJ).map ((rightDerivedFunctorPlusCompιIso V).inv.app W) ≫
        (rightDerivedFunctorPlusCompιIso GJ).inv.app (V.rightDerivedFunctorPlus.obj W) := by
    intro W
    change (rightDerivedFunctorPlusCompιIso GK).hom.app W ≫
        ((sectionsAtModel K A tY).inv.app (ι.obj W) ≫
          (sectionsPush J K A u).hom.app (ι.obj W) ≫
          (sectionsAtModel J A tX).hom.app ((derivedPush J K A u).obj (ι.obj W))) ≫
        (totalRightDerived GJ).map ((rightDerivedFunctorPlusCompιIso V).inv.app W) ≫
        (rightDerivedFunctorPlusCompιIso GJ).inv.app (V.rightDerivedFunctorPlus.obj W) = _
    simp only [Category.assoc]
  suffices hinv : lhsNat = rhsNat by
    have hZ := NatTrans.congr_app hinv Z
    rw [hrhs_app Z] at hZ
    dsimp only [lhsNat, Functor.whiskerRight_app] at hZ
    rw [← cancel_epi (ι.map (ρ.inv.app Z)), ← ι.map_comp_assoc, Iso.inv_hom_id_app, ι.map_id,
      Category.id_comp, hZ]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    have h1 : (sectionsAtModel J A tX).hom.app ((derivedPush J K A u).obj (ι.obj Z)) ≫
        (totalRightDerived GJ).map ((rightDerivedFunctorPlusCompιIso V).inv.app Z) =
        (RΓ J A).map ((rightDerivedFunctorPlusCompιIso V).inv.app Z) ≫
        (sectionsAtModel J A tX).hom.app (ι.obj (V.rightDerivedFunctorPlus.obj Z)) :=
      ((sectionsAtModel J A tX).hom.naturality _).symm
    rw [← Category.assoc ((sectionsAtModel J A tX).hom.app _), h1]
    erw [Category.assoc ((RΓ J A).map _), Iso.hom_inv_id_app_assoc, ← (RΓ J A).map_comp_assoc,
      Iso.inv_hom_id_app, (RΓ J A).map_id, Category.id_comp, Iso.hom_inv_id_app_assoc,
      Iso.inv_hom_id_app, Category.comp_id]
  apply Functor.rightDerived_ext (GK.rightDerivedFunctorPlus ⋙ ι)
    (Stacks.DerivedFunctor.boundedUnitPlus GK) (HomotopyCategory.Plus.quasiIso _)
  apply NatTrans.ext
  funext Kq
  obtain ⟨T, hT⟩ := HomotopyCategory.quotient_obj_surjective Kq.obj
  have hTprop : CochainComplex.plus (Sheaf K (ModuleCat.{1} A)) T := by
    have hprop := Kq.property
    rw [← hT] at hprop
    exact (HomotopyCategory.plus_quotient_obj_iff T).mp hprop
  have hKq : Kq = (HomotopyCategory.Plus.quotient _).obj ⟨T, hTprop⟩ := by
    apply ObjectProperty.FullSubcategory.ext; exact hT.symm
  subst hKq
  let T' : CochainComplex.Plus (Sheaf K (ModuleCat.{1} A)) := ⟨T, hTprop⟩
  let Kq' := (HomotopyCategory.Plus.quotient _).obj T'
  have hV_inj : V.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms au
  have hst := siteTransfer_eq_rightAdjointUniq
    (constantSheaf J (ModuleCat.{1} A)) (constantSheaf K (ModuleCat.{1} A))
    (u.sheafPullback (ModuleCat.{1} A) J K) GJ GK V aJ aK au lam
    (acyclicImage_inj V GJ) hdi T'
  have hst_fac := siteTransfer_fac V GJ GK
    (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).hom (acyclicImage_inj V GJ) T'
  rw [hst] at hst_fac
  have hσ_eq := sectionsChangeOf_eq_rightAdjointUniq J K A u tX tY s
  change ι.map (GK.rightDerivedFunctorPlusUnith.app Kq') ≫ lhsNat.app (Qh.obj Kq') =
    ι.map (GK.rightDerivedFunctorPlusUnith.app Kq') ≫ rhsNat.app (Qh.obj Kq')
  rw [hrhs_app (Qh.obj Kq')]
  dsimp only [lhsNat, Functor.whiskerRight_app]
  rw [← cancel_mono ((rightDerivedFunctorPlusCompιIso GJ).hom.app (V.rightDerivedFunctorPlus.obj
      (Qh.obj Kq'))),
    ← cancel_mono ((totalRightDerived GJ).map ((rightDerivedFunctorPlusCompιIso V).hom.app
      (Qh.obj Kq')))]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  erw [Category.id_comp, ← (totalRightDerived GJ).map_comp, Iso.inv_hom_id_app,
    (totalRightDerived GJ).map_id, Category.comp_id]
  rw [← Category.assoc (ι.map (GK.rightDerivedFunctorPlusUnith.app Kq'))
      ((rightDerivedFunctorPlusCompιIso GK).hom.app (Qh.obj Kq')),
    rightDerivedFunctorPlusCompιIso_hom_app GK Kq']
  have hAtK : ((homotopyMap GK).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app Kq'.obj ≫
      (sectionsAtModel K A tY).inv.app (DerivedCategory.Qh.obj Kq'.obj) ≫
      (sectionsPush J K A u).hom.app (DerivedCategory.Qh.obj Kq'.obj) ≫
      (sectionsAtModel J A tX).hom.app ((derivedPush J K A u).obj (DerivedCategory.Qh.obj Kq'.obj)) =
      DerivedCategory.Qh.map
        ((NatTrans.mapHomotopyCategory (evalGlobalIso K A tY).inv (.up ℤ)).app Kq'.obj ≫
          (Functor.mapHomotopyCategoryCompIso (underivedSectionsIso J K A u) (.up ℤ)).inv.app
            Kq'.obj ≫
          (NatTrans.mapHomotopyCategory (evalGlobalIso J A tX).hom (.up ℤ)).app
            ((V.mapHomotopyCategory (.up ℤ)).obj Kq'.obj)) ≫
      ((homotopyMap GJ).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app ((V.mapHomotopyCategory (.up ℤ)).obj Kq'.obj) ≫
      (totalRightDerived GJ).map
        (((homotopyMap V).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso _ (.up ℤ))).app Kq'.obj) := by
    dsimp only [sectionsAtModel, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, NatTrans.comp_app]
    simp only [Category.assoc]
    rw [← Category.assoc _ ((totalRightDerivedIsoOfIso _ (evalGlobalIso K A tY)).inv.app _)]
    have heK : ((homotopyMap GK).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app Kq'.obj ≫
        (totalRightDerivedIsoOfIso _ (evalGlobalIso K A tY)).inv.app
          (DerivedCategory.Qh.obj Kq'.obj) =
        DerivedCategory.Qh.map
          ((NatTrans.mapHomotopyCategory (evalGlobalIso K A tY).inv (.up ℤ)).app Kq'.obj) ≫
        ((homotopyMap (sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim)).totalRightDerivedUnit
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app Kq'.obj := by
      dsimp only [totalRightDerivedIsoOfIso]
      rw [Functor.rightDerivedNatIso_inv]
      exact Functor.rightDerivedNatTrans_app _ _ _ _ _ _ Kq'.obj
    rw [heK]
    simp only [Category.assoc]
    have hsp := hspush Kq'.obj
    have hsp' : ((homotopyMap (sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim)).totalRightDerivedUnit
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app Kq'.obj ≫
        (eqToIso (RΓ_def K A)).inv.app (DerivedCategory.Qh.obj Kq'.obj) ≫
        (sectionsPush J K A u).hom.app (DerivedCategory.Qh.obj Kq'.obj) ≫
        (eqToIso (RΓ_def J A)).hom.app ((derivedPush J K A u).obj (DerivedCategory.Qh.obj Kq'.obj)) =
        DerivedCategory.Qh.map
          ((Functor.mapHomotopyCategoryCompIso (underivedSectionsIso J K A u) (.up ℤ)).inv.app
            Kq'.obj) ≫
        ((homotopyMap (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim)).totalRightDerivedUnit
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app
          ((V.mapHomotopyCategory (.up ℤ)).obj Kq'.obj) ≫
        (totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim)).map
          (((homotopyMap V).totalRightDerivedUnit DerivedCategory.Qh
            (HomotopyCategory.quasiIso _ (.up ℤ))).app Kq'.obj) := hsp
    rw [reassoc_of% hsp']
    erw [Category.assoc, Category.assoc,
      (totalRightDerivedIsoOfIso _ (evalGlobalIso J A tX)).hom.naturality]
    have heJ : ((homotopyMap (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim)).totalRightDerivedUnit
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app
          ((V.mapHomotopyCategory (.up ℤ)).obj Kq'.obj) ≫
        (totalRightDerivedIsoOfIso _ (evalGlobalIso J A tX)).hom.app
          (DerivedCategory.Qh.obj ((V.mapHomotopyCategory (.up ℤ)).obj Kq'.obj)) =
        DerivedCategory.Qh.map
          ((NatTrans.mapHomotopyCategory (evalGlobalIso J A tX).hom (.up ℤ)).app
            ((V.mapHomotopyCategory (.up ℤ)).obj Kq'.obj)) ≫
        ((homotopyMap GJ).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso _ (.up ℤ))).app
          ((V.mapHomotopyCategory (.up ℤ)).obj Kq'.obj) := by
      dsimp only [totalRightDerivedIsoOfIso]
      rw [Functor.rightDerivedNatIso_hom]
      exact Functor.rightDerivedNatTrans_app _ _ _ _ _ _ ((V.mapHomotopyCategory (.up ℤ)).obj Kq'.obj)
    erw [← Category.assoc _ ((totalRightDerivedIsoOfIso _ (evalGlobalIso J A tX)).hom.app _),
      heJ, DerivedCategory.Qh.map_comp, DerivedCategory.Qh.map_comp]
    dsimp only [GJ]
    have hassoc : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ : DerivedCategory (ModuleCat.{1} A)}
        (f₁ : X₀ ⟶ X₁) (f₂ : X₁ ⟶ X₂) (f₃ : X₂ ⟶ X₃) (f₄ : X₃ ⟶ X₄) (f₅ : X₄ ⟶ X₅),
        f₁ ≫ f₂ ≫ (f₃ ≫ f₄) ≫ f₅ = (f₁ ≫ f₂ ≫ f₃) ≫ f₄ ≫ f₅ := by
      intros; simp only [Category.assoc]
    exact hassoc _ _ _ _ _
  erw [hAtK]
  have hLHS_eval :
      ι.map (GK.rightDerivedFunctorPlusUnith.app Kq') ≫
        ι.map (ρ.inv.app (Qh.obj Kq')) ≫
        (rightDerivedFunctorPlusCompιIso GJ).hom.app (V.rightDerivedFunctorPlus.obj (Qh.obj Kq')) ≫
        (totalRightDerived GJ).map ((rightDerivedFunctorPlusCompιIso V).hom.app (Qh.obj Kq')) =
      DerivedCategory.Qh.map
          ((NatTrans.mapHomotopyCategory
            (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).inv (.up ℤ)).app Kq'.obj) ≫
        ((homotopyMap GJ).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso _ (.up ℤ))).app ((V.mapHomotopyCategory (.up ℤ)).obj Kq'.obj) ≫
        (totalRightDerived GJ).map
          (((homotopyMap V).totalRightDerivedUnit DerivedCategory.Qh
            (HomotopyCategory.quasiIso _ (.up ℤ))).app Kq'.obj) := by
    have hunit_eq :
        DerivedCategory.Qh.map
          ((NatTrans.mapHomotopyCategory
            (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).hom (.up ℤ)).app Kq'.obj) ≫
          ι.map (GK.rightDerivedFunctorPlusUnith.app Kq') ≫
          ι.map (ρ.inv.app (Qh.obj Kq')) =
        ι.map (GJ.rightDerivedFunctorPlusUnith.app (V.mapHomotopyCategoryPlus.obj Kq')) ≫
          ι.map (GJ.rightDerivedFunctorPlus.map (V.rightDerivedFunctorPlusUnith.app Kq')) := by
      rw [GJ.mapCochainComplexPlusDerivedUnit_app, V.mapCochainComplexPlusDerivedUnit_app,
        GK.mapCochainComplexPlusDerivedUnit_app] at hst_fac
      have hq := congrArg (fun g => ι.map ((DerivedCategory.Plus.quotientCompQhIso _).hom.app _ ≫
        g ≫ ρ.inv.app (Q.obj T') ≫
        GJ.rightDerivedFunctorPlus.map (V.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.quotientCompQhIso _).inv.app T')))) hst_fac
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, GJ.rightDerivedFunctorPlus.map_comp] at hq
      rw [← GJ.rightDerivedFunctorPlus.map_comp_assoc, Iso.hom_inv_id_app] at hq
      erw [GJ.rightDerivedFunctorPlus.map_id, Category.id_comp] at hq
      have hρid : (((((derivedAdjPlus aJ).comp (derivedAdjPlus au)).ofNatIsoLeft E).rightAdjointUniq
            (derivedAdjPlus aK)).hom.app (Q.obj T')) ≫ ρ.inv.app (Q.obj T') = 𝟙 _ :=
        Iso.hom_inv_id_app ρ (Q.obj T')
      rw [reassoc_of% hρid, ← GJ.rightDerivedFunctorPlus.map_comp,
        ← V.rightDerivedFunctorPlus.map_comp, Iso.hom_inv_id_app] at hq
      erw [V.rightDerivedFunctorPlus.map_id, GJ.rightDerivedFunctorPlus.map_id,
        Category.comp_id] at hq
      have hnat_ρ := ρ.inv.naturality ((DerivedCategory.Plus.quotientCompQhIso _).hom.app T')
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_ρ
      rw [← Category.assoc (GK.rightDerivedFunctorPlus.map _) (ρ.inv.app (Q.obj T')), hnat_ρ,
        Category.assoc, ← GJ.rightDerivedFunctorPlus.map_comp,
        ← V.rightDerivedFunctorPlus.map_comp, Iso.hom_inv_id_app] at hq
      erw [V.rightDerivedFunctorPlus.map_id, GJ.rightDerivedFunctorPlus.map_id,
        Category.comp_id] at hq
      have hnat_inv := (DerivedCategory.Plus.quotientCompQhIso (ModuleCat.{1} A)).hom.naturality
        ((((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).hom.mapCochainComplexPlus.app T')
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_inv
      rw [← Category.assoc ((DerivedCategory.Plus.quotientCompQhIso _).hom.app _)] at hq
      erw [← hnat_inv] at hq
      rw [Category.assoc, Iso.hom_inv_id_app_assoc] at hq
      simp only [ι.map_comp] at hq
      exact hq.symm
    have hinv_cancel :
        DerivedCategory.Qh.map
          ((NatTrans.mapHomotopyCategory
            (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).inv (.up ℤ)).app Kq'.obj) ≫
        DerivedCategory.Qh.map
          ((NatTrans.mapHomotopyCategory
            (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).hom (.up ℤ)).app Kq'.obj) =
        𝟙 _ := by
      rw [← DerivedCategory.Qh.map_comp]
      have h : (NatTrans.mapHomotopyCategory
            (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).inv (.up ℤ)).app Kq'.obj ≫
          (NatTrans.mapHomotopyCategory
            (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).hom (.up ℤ)).app Kq'.obj =
          𝟙 _ := by
        apply HomotopyCategory.eq_of_homotopy
        exact Homotopy.ofEq (by
          apply HomologicalComplex.Hom.ext; funext n
          exact Iso.inv_hom_id_app (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK) (T.X n))
      rw [h, DerivedCategory.Qh.map_id]
    calc
      ι.map (GK.rightDerivedFunctorPlusUnith.app Kq') ≫
          ι.map (ρ.inv.app (Qh.obj Kq')) ≫
          (rightDerivedFunctorPlusCompιIso GJ).hom.app
            (V.rightDerivedFunctorPlus.obj (Qh.obj Kq')) ≫
          (totalRightDerived GJ).map ((rightDerivedFunctorPlusCompιIso V).hom.app (Qh.obj Kq'))
        = DerivedCategory.Qh.map
            ((NatTrans.mapHomotopyCategory
              (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).inv (.up ℤ)).app Kq'.obj) ≫
          (DerivedCategory.Qh.map
            ((NatTrans.mapHomotopyCategory
              (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).hom (.up ℤ)).app Kq'.obj) ≫
            ι.map (GK.rightDerivedFunctorPlusUnith.app Kq') ≫
            ι.map (ρ.inv.app (Qh.obj Kq'))) ≫
          (rightDerivedFunctorPlusCompιIso GJ).hom.app
            (V.rightDerivedFunctorPlus.obj (Qh.obj Kq')) ≫
          (totalRightDerived GJ).map ((rightDerivedFunctorPlusCompιIso V).hom.app (Qh.obj Kq')) := by
            simp only [← Category.assoc, hinv_cancel, Category.id_comp]
      _ = DerivedCategory.Qh.map
            ((NatTrans.mapHomotopyCategory
              (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).inv (.up ℤ)).app Kq'.obj) ≫
          ι.map (GJ.rightDerivedFunctorPlusUnith.app (V.mapHomotopyCategoryPlus.obj Kq')) ≫
          ι.map (GJ.rightDerivedFunctorPlus.map (V.rightDerivedFunctorPlusUnith.app Kq')) ≫
          (rightDerivedFunctorPlusCompιIso GJ).hom.app
            (V.rightDerivedFunctorPlus.obj (Qh.obj Kq')) ≫
          (totalRightDerived GJ).map ((rightDerivedFunctorPlusCompιIso V).hom.app (Qh.obj Kq')) := by
            rw [hunit_eq]; simp only [Category.assoc]
      _ = DerivedCategory.Qh.map
            ((NatTrans.mapHomotopyCategory
              (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).inv (.up ℤ)).app Kq'.obj) ≫
          ((homotopyMap GJ).totalRightDerivedUnit DerivedCategory.Qh
            (HomotopyCategory.quasiIso _ (.up ℤ))).app
            ((V.mapHomotopyCategory (.up ℤ)).obj Kq'.obj) ≫
          (totalRightDerived GJ).map
            (((homotopyMap V).totalRightDerivedUnit DerivedCategory.Qh
              (HomotopyCategory.quasiIso _ (.up ℤ))).app Kq'.obj) := by
            have hnat := (rightDerivedFunctorPlusCompιIso GJ).hom.naturality
              (V.rightDerivedFunctorPlusUnith.app Kq')
            dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
            rw [← Category.assoc (ι.map (GJ.rightDerivedFunctorPlus.map _)), hnat,
              Category.assoc, ← (totalRightDerived GJ).map_comp,
              rightDerivedFunctorPlusCompιIso_hom_app V Kq',
              ← Category.assoc (ι.map (GJ.rightDerivedFunctorPlusUnith.app _)),
              rightDerivedFunctorPlusCompιIso_hom_app GJ (V.mapHomotopyCategoryPlus.obj Kq')]
            rfl
  rw [hLHS_eval]
  apply congrArg (· ≫
    ((homotopyMap GJ).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (.up ℤ))).app ((V.mapHomotopyCategory (.up ℤ)).obj Kq'.obj) ≫
    (totalRightDerived GJ).map
      (((homotopyMap V).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app Kq'.obj))
  apply congrArg DerivedCategory.Qh.map
  apply HomotopyCategory.eq_of_homotopy
  apply Homotopy.ofEq
  apply HomologicalComplex.Hom.ext
  funext n
  have hM := sectionsChangeOf_eq_underivedSectionsIso J K A u tX tY s (T.X n)
  have hσn : (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).hom.app (T.X n) =
      (sectionsChangeOf J K u A s).app (T.X n) := NatTrans.congr_app hσ_eq (T.X n)
  have hinv_n : (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).inv.app (T.X n) =
      (evalGlobalIso K A tY).inv.app (T.X n) ≫
        (underivedSectionsIso J K A u).inv.app (T.X n) ≫
        (evalGlobalIso J A tX).hom.app (V.obj (T.X n)) := by
    have hcomp :
        ((evalGlobalIso K A tY).inv.app (T.X n) ≫
          (underivedSectionsIso J K A u).inv.app (T.X n) ≫
          (evalGlobalIso J A tX).hom.app (V.obj (T.X n))) ≫
        (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).hom.app (T.X n) = 𝟙 _ := by
      rw [hσn, Category.assoc, Category.assoc, hM,
        ← Category.assoc ((underivedSectionsIso J K A u).inv.app (T.X n)),
        Iso.inv_hom_id_app (underivedSectionsIso J K A u) (T.X n), Category.id_comp,
        Iso.inv_hom_id_app (evalGlobalIso K A tY) (T.X n)]
    calc (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).inv.app (T.X n)
        = 𝟙 _ ≫ (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).inv.app (T.X n) :=
            (Category.id_comp _).symm
      _ = (((evalGlobalIso K A tY).inv.app (T.X n) ≫
            (underivedSectionsIso J K A u).inv.app (T.X n) ≫
            (evalGlobalIso J A tX).hom.app (V.obj (T.X n))) ≫
          (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).hom.app (T.X n)) ≫
          (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK).inv.app (T.X n) := by rw [hcomp]
      _ = _ := by
          rw [Category.assoc,
            Iso.hom_inv_id_app (((aJ.comp au).ofNatIsoLeft lam).rightAdjointUniq aK) (T.X n)]
          erw [Category.comp_id]
  exact hinv_n

end SectionsTransfer

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback
