module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_Completion_Adj
import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_WittPentagon_Imports

/-!
# Coherence of inverse limits with the composite of two derived right adjoints

The two paths between constant diagrams agree on complexes. The comparison
on bounded below derived categories follows by localization and adjunction.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ProperPullback

open CategoryTheory CategoryTheory.Limits Opposite
open DerivedCategory.Plus Stacks.DerivedFunctor
open ConstantsArrow ConstantsAssembly

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Coherence pentagon for the five derived left-adjoint isomorphisms in `rightAdjointUniq_pentagon`. -/
private theorem pentagon_coherence_plus
    {M N₁ N₂ : Type 2} [Category.{1} M] [Category.{1} N₁] [Category.{1} N₂]
    [Abelian M] [Abelian N₁] [Abelian N₂]
    (FE : M ⥤ N₁) (FD : M ⥤ N₂) (L : N₁ ⥤ N₂)
    [FE.Additive] [FD.Additive] [L.Additive]
    [PreservesFiniteLimits FE] [PreservesFiniteColimits FE]
    [PreservesFiniteLimits FD] [PreservesFiniteColimits FD]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (lam : FE ⋙ L ≅ FD) :
    have : (Functor.const ℕᵒᵖ : M ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
    have : (Functor.const ℕᵒᵖ : N₁ ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
    have : (Functor.const ℕᵒᵖ : N₂ ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
    have : PreservesFiniteLimits (levelwise FE) := ⟨fun _ => by unfold levelwise; infer_instance⟩
    have : PreservesFiniteColimits (levelwise FE) := ⟨fun _ => by unfold levelwise; infer_instance⟩
    have : PreservesFiniteLimits (levelwise FD) := ⟨fun _ => by unfold levelwise; infer_instance⟩
    have : PreservesFiniteColimits (levelwise FD) := ⟨fun _ => by unfold levelwise; infer_instance⟩
    have : PreservesFiniteLimits (levelwise L) := ⟨fun _ => by unfold levelwise; infer_instance⟩
    have : PreservesFiniteColimits (levelwise L) := ⟨fun _ => by unfold levelwise; infer_instance⟩
    let ΔM : M ⥤ ℕᵒᵖ ⥤ M := Functor.const ℕᵒᵖ
    let ΔE : N₁ ⥤ ℕᵒᵖ ⥤ N₁ := Functor.const ℕᵒᵖ
    let ΔD : N₂ ⥤ ℕᵒᵖ ⥤ N₂ := Functor.const ℕᵒᵖ
    let eE := mapDerivedCategoryPlusCompIso ΔM (levelwise FE) ≪≫
      derivedIsoPlus (diagCommIso FE) ≪≫ (mapDerivedCategoryPlusCompIso FE ΔE).symm
    let eD := mapDerivedCategoryPlusCompIso ΔM (levelwise FD) ≪≫
      derivedIsoPlus (diagCommIso FD) ≪≫ (mapDerivedCategoryPlusCompIso FD ΔD).symm
    let eV := mapDerivedCategoryPlusCompIso ΔE (levelwise L) ≪≫
      derivedIsoPlus (diagCommIso L) ≪≫ (mapDerivedCategoryPlusCompIso L ΔD).symm
    let dLam := mapDerivedCategoryPlusCompIso FE L ≪≫ derivedIsoPlus lam
    let dWlam := mapDerivedCategoryPlusCompIso (levelwise FE) (levelwise L) ≪≫
      derivedIsoPlus (L := levelwise FE ⋙ levelwise L) (R := levelwise FD)
        ((Functor.whiskeringRight ℕᵒᵖ _ _).mapIso lam)
    (Functor.associator ΔM.mapDerivedCategoryPlus (levelwise FE).mapDerivedCategoryPlus
        (levelwise L).mapDerivedCategoryPlus).hom ≫
      Functor.whiskerLeft ΔM.mapDerivedCategoryPlus dWlam.hom ≫ eD.hom =
      Functor.whiskerRight eE.hom (levelwise L).mapDerivedCategoryPlus ≫
        (Functor.associator FE.mapDerivedCategoryPlus ΔE.mapDerivedCategoryPlus
          (levelwise L).mapDerivedCategoryPlus).hom ≫
        Functor.whiskerLeft FE.mapDerivedCategoryPlus eV.hom ≫
        (Functor.associator FE.mapDerivedCategoryPlus L.mapDerivedCategoryPlus
          ΔD.mapDerivedCategoryPlus).inv ≫
        Functor.whiskerRight dLam.hom ΔD.mapDerivedCategoryPlus := by
  intro _ _ _ _ _ _ _ _ _ ΔM ΔE ΔD eE eD eV dLam dWlam
  refine Localization.natTrans_ext Q (CochainComplex.Plus.quasiIso M) fun T' => ?_
  let T := T'.obj
  apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_injective
  have hcomp_hom_Q : ∀ {A B C : Type 2} [Category.{1} A] [Category.{1} B] [Category.{1} C]
      [Abelian A] [Abelian B] [Abelian C]
      (U : A ⥤ B) (V : B ⥤ C) [U.Additive] [V.Additive]
      [PreservesFiniteLimits U] [PreservesFiniteColimits U]
      [PreservesFiniteLimits V] [PreservesFiniteColimits V]
      (K : CochainComplex.Plus A),
      ι.map ((mapDerivedCategoryPlusCompIso U V).hom.app (Q.obj K)) =
        V.mapDerivedCategory.map (U.mapDerivedCategoryFactors.hom.app K.obj) ≫
          V.mapDerivedCategoryFactors.hom.app ((U.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
          (U ⋙ V).mapDerivedCategoryFactors.inv.app K.obj := by
    intro A B C _ _ _ _ _ _ U V _ _ _ _ _ _ K
    rw [ι_map_mapDerivedCategoryPlusCompIso_hom_app U V (Q.obj K)]
    exact Stacks.DerivedFunctor.mapDerivedCategoryCompIso_hom_app_Q (F := U) (G := V) K.obj
  have hcomp_inv_Q : ∀ {A B C : Type 2} [Category.{1} A] [Category.{1} B] [Category.{1} C]
      [Abelian A] [Abelian B] [Abelian C]
      (U : A ⥤ B) (V : B ⥤ C) [U.Additive] [V.Additive]
      [PreservesFiniteLimits U] [PreservesFiniteColimits U]
      [PreservesFiniteLimits V] [PreservesFiniteColimits V]
      (K : CochainComplex.Plus A),
      ι.map ((mapDerivedCategoryPlusCompIso U V).inv.app (Q.obj K)) =
        (U ⋙ V).mapDerivedCategoryFactors.hom.app K.obj ≫
          V.mapDerivedCategoryFactors.inv.app ((U.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
          V.mapDerivedCategory.map (U.mapDerivedCategoryFactors.inv.app K.obj) := by
    intro A B C _ _ _ _ _ _ U V _ _ _ _ _ _ K
    erw [← cancel_mono (ι.map ((mapDerivedCategoryPlusCompIso U V).hom.app (Q.obj K))),
      ← ι.map_comp, Iso.inv_hom_id_app, ι.map_id, hcomp_hom_Q]
    erw [Category.assoc, Category.assoc, ← V.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app,
      V.mapDerivedCategory.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]
    rfl
  have hcomp_iso_Q : ∀ {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]
      (U V : A ⥤ B) [U.Additive] [V.Additive]
      [PreservesFiniteLimits U] [PreservesFiniteColimits U]
      [PreservesFiniteLimits V] [PreservesFiniteColimits V]
      (e : U ≅ V) (K : CochainComplex.Plus A),
      ι.map ((derivedIsoPlus e).hom.app (Q.obj K)) =
        U.mapDerivedCategoryFactors.hom.app K.obj ≫
          DerivedCategory.Q.map ((e.hom.mapHomologicalComplex (.up ℤ)).app K.obj) ≫
          V.mapDerivedCategoryFactors.inv.app K.obj := by
    intro A B _ _ _ _ U V _ _ _ _ _ _ e K
    rw [ι_map_derivedIsoPlus_hom_app]
    exact InvertMu.derivedIso_hom_app_Q U V e K.obj
  have hcancel : ∀ {C : Type 2} [Category.{2} C] {a b c d : C}
      (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d) (w : d ⟶ c),
      z ≫ w = 𝟙 c → (x ≫ y ≫ z) ≫ w = x ≫ y := by
    intro _ _ _ _ _ _ x y z w h
    rw [Category.assoc, Category.assoc, h, Category.comp_id]
  have hLHS :
      ι.map (((Functor.associator ΔM.mapDerivedCategoryPlus (levelwise FE).mapDerivedCategoryPlus
          (levelwise L).mapDerivedCategoryPlus).hom ≫
        Functor.whiskerLeft ΔM.mapDerivedCategoryPlus dWlam.hom ≫ eD.hom).app (Q.obj T')) =
      (levelwise L).mapDerivedCategory.map ((levelwise FE).mapDerivedCategory.map
          (ΔM.mapDerivedCategoryFactors.hom.app T)) ≫
        (levelwise L).mapDerivedCategory.map ((levelwise FE).mapDerivedCategoryFactors.hom.app
          ((ΔM.mapHomologicalComplex (.up ℤ)).obj T)) ≫
        (levelwise L).mapDerivedCategoryFactors.hom.app
          (((levelwise FE).mapHomologicalComplex (.up ℤ)).obj
            ((ΔM.mapHomologicalComplex (.up ℤ)).obj T)) ≫
        DerivedCategory.Q.map
          ((((Functor.whiskeringRight ℕᵒᵖ _ _).mapIso lam).hom.mapHomologicalComplex (.up ℤ)).app
              ((ΔM.mapHomologicalComplex (.up ℤ)).obj T) ≫
            ((diagCommIso FD).hom.mapHomologicalComplex (.up ℤ)).app T) ≫
        ΔD.mapDerivedCategoryFactors.inv.app ((FD.mapHomologicalComplex (.up ℤ)).obj T) ≫
        ΔD.mapDerivedCategory.map (FD.mapDerivedCategoryFactors.inv.app T) := by
    dsimp only [eD, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.associator_hom_app]
    simp only [Category.id_comp, ι.map_comp]
    -- Push through `ΔM.mapDerivedCategoryFactors.hom.app T` using naturality of `dWlam.hom`
    have hnat_wlam : ι.map (dWlam.hom.app (ΔM.mapDerivedCategoryPlus.obj (Q.obj T'))) =
        (levelwise L).mapDerivedCategory.map ((levelwise FE).mapDerivedCategory.map
            (ΔM.mapDerivedCategoryFactors.hom.app T)) ≫
          ι.map (dWlam.hom.app (Q.obj (ΔM.mapCochainComplexPlus.obj T'))) ≫
          (levelwise FD).mapDerivedCategory.map (ΔM.mapDerivedCategoryFactors.inv.app T) := by
      have hn := congrArg ι.map (dWlam.hom.naturality
        (ObjectProperty.homMk (ΔM.mapDerivedCategoryFactors.hom.app T) :
          ΔM.mapDerivedCategoryPlus.obj (Q.obj T') ⟶ Q.obj (ΔM.mapCochainComplexPlus.obj T')))
      dsimp only [Functor.comp_map] at hn
      simp only [ι.map_comp] at hn
      erw [← cancel_mono ((levelwise FD).mapDerivedCategory.map (ΔM.mapDerivedCategoryFactors.hom.app T))]
      have hinv : (levelwise FD).mapDerivedCategory.map (ΔM.mapDerivedCategoryFactors.inv.app T) ≫
          (levelwise FD).mapDerivedCategory.map (ΔM.mapDerivedCategoryFactors.hom.app T) = 𝟙 _ := by
        rw [← (levelwise FD).mapDerivedCategory.map_comp, Iso.inv_hom_id_app,
          (levelwise FD).mapDerivedCategory.map_id]
      exact hn.symm.trans (hcancel _ _ _ _ hinv).symm
    rw [hnat_wlam]
    dsimp only [dWlam, Iso.trans_hom, NatTrans.comp_app]
    rw [ι.map_comp, hcomp_hom_Q (levelwise FE) (levelwise L) (ΔM.mapCochainComplexPlus.obj T'),
      hcomp_iso_Q (levelwise FE ⋙ levelwise L) (levelwise FD)
        ((Functor.whiskeringRight ℕᵒᵖ _ _).mapIso lam) (ΔM.mapCochainComplexPlus.obj T'),
      hcomp_hom_Q ΔM (levelwise FD) T',
      hcomp_iso_Q (ΔM ⋙ levelwise FD) (FD ⋙ ΔD) (diagCommIso FD) T',
      hcomp_inv_Q FD ΔD T']
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id_app_assoc, ← (levelwise FD).mapDerivedCategory.map_comp_assoc,
      Iso.inv_hom_id_app, (levelwise FD).mapDerivedCategory.map_id, Category.id_comp,
      Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc, Category.assoc,
      ← DerivedCategory.Q.map_comp_assoc, Iso.inv_hom_id_app_assoc]
    rfl
  have hRHS :
      ι.map ((Functor.whiskerRight eE.hom (levelwise L).mapDerivedCategoryPlus ≫
        (Functor.associator FE.mapDerivedCategoryPlus ΔE.mapDerivedCategoryPlus
          (levelwise L).mapDerivedCategoryPlus).hom ≫
        Functor.whiskerLeft FE.mapDerivedCategoryPlus eV.hom ≫
        (Functor.associator FE.mapDerivedCategoryPlus L.mapDerivedCategoryPlus
          ΔD.mapDerivedCategoryPlus).inv ≫
        Functor.whiskerRight dLam.hom ΔD.mapDerivedCategoryPlus).app (Q.obj T')) =
      (levelwise L).mapDerivedCategory.map ((levelwise FE).mapDerivedCategory.map
          (ΔM.mapDerivedCategoryFactors.hom.app T)) ≫
        (levelwise L).mapDerivedCategory.map ((levelwise FE).mapDerivedCategoryFactors.hom.app
          ((ΔM.mapHomologicalComplex (.up ℤ)).obj T)) ≫
        (levelwise L).mapDerivedCategoryFactors.hom.app
          (((levelwise FE).mapHomologicalComplex (.up ℤ)).obj
            ((ΔM.mapHomologicalComplex (.up ℤ)).obj T)) ≫
        DerivedCategory.Q.map
          (((levelwise L).mapHomologicalComplex (.up ℤ)).map
              (((diagCommIso FE).hom.mapHomologicalComplex (.up ℤ)).app T) ≫
            ((diagCommIso L).hom.mapHomologicalComplex (.up ℤ)).app
              ((FE.mapHomologicalComplex (.up ℤ)).obj T) ≫
            (ΔD.mapHomologicalComplex (.up ℤ)).map
              ((lam.hom.mapHomologicalComplex (.up ℤ)).app T)) ≫
        ΔD.mapDerivedCategoryFactors.inv.app ((FD.mapHomologicalComplex (.up ℤ)).obj T) ≫
        ΔD.mapDerivedCategory.map (FD.mapDerivedCategoryFactors.inv.app T) := by
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app]
    simp only [Category.id_comp, ι.map_comp]
    have hnat_eV : ι.map (eV.hom.app (FE.mapDerivedCategoryPlus.obj (Q.obj T'))) =
        (levelwise L).mapDerivedCategory.map (ΔE.mapDerivedCategory.map
            (FE.mapDerivedCategoryFactors.hom.app T)) ≫
          ι.map (eV.hom.app (Q.obj (FE.mapCochainComplexPlus.obj T'))) ≫
          ΔD.mapDerivedCategory.map (L.mapDerivedCategory.map
            (FE.mapDerivedCategoryFactors.inv.app T)) := by
      have hn := congrArg ι.map (eV.hom.naturality
        (ObjectProperty.homMk (FE.mapDerivedCategoryFactors.hom.app T) :
          FE.mapDerivedCategoryPlus.obj (Q.obj T') ⟶ Q.obj (FE.mapCochainComplexPlus.obj T')))
      dsimp only [Functor.comp_map] at hn
      simp only [ι.map_comp] at hn
      erw [← cancel_mono (ΔD.mapDerivedCategory.map (L.mapDerivedCategory.map
        (FE.mapDerivedCategoryFactors.hom.app T)))]
      have hinv : ΔD.mapDerivedCategory.map (L.mapDerivedCategory.map
            (FE.mapDerivedCategoryFactors.inv.app T)) ≫
          ΔD.mapDerivedCategory.map (L.mapDerivedCategory.map
            (FE.mapDerivedCategoryFactors.hom.app T)) = 𝟙 _ := by
        rw [← ΔD.mapDerivedCategory.map_comp, ← L.mapDerivedCategory.map_comp,
          Iso.inv_hom_id_app, L.mapDerivedCategory.map_id, ΔD.mapDerivedCategory.map_id]
      exact hn.symm.trans (hcancel _ _ _ _ hinv).symm
    have heE : ι.map (eE.hom.app (Q.obj T')) =
        (levelwise FE).mapDerivedCategory.map (ΔM.mapDerivedCategoryFactors.hom.app T) ≫
          (levelwise FE).mapDerivedCategoryFactors.hom.app ((ΔM.mapHomologicalComplex (.up ℤ)).obj T) ≫
          DerivedCategory.Q.map (((diagCommIso FE).hom.mapHomologicalComplex (.up ℤ)).app T) ≫
          ΔE.mapDerivedCategoryFactors.inv.app ((FE.mapHomologicalComplex (.up ℤ)).obj T) ≫
          ΔE.mapDerivedCategory.map (FE.mapDerivedCategoryFactors.inv.app T) := by
      dsimp only [eE, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
      rw [ι.map_comp, ι.map_comp, hcomp_hom_Q ΔM (levelwise FE) T',
        hcomp_iso_Q (ΔM ⋙ levelwise FE) (FE ⋙ ΔE) (diagCommIso FE) T',
        hcomp_inv_Q FE ΔE T']
      erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc]
      rfl
    have heV : ι.map (eV.hom.app (Q.obj (FE.mapCochainComplexPlus.obj T'))) =
        (levelwise L).mapDerivedCategory.map (ΔE.mapDerivedCategoryFactors.hom.app
            ((FE.mapHomologicalComplex (.up ℤ)).obj T)) ≫
          (levelwise L).mapDerivedCategoryFactors.hom.app
            ((ΔE.mapHomologicalComplex (.up ℤ)).obj ((FE.mapHomologicalComplex (.up ℤ)).obj T)) ≫
          DerivedCategory.Q.map (((diagCommIso L).hom.mapHomologicalComplex (.up ℤ)).app
            ((FE.mapHomologicalComplex (.up ℤ)).obj T)) ≫
          ΔD.mapDerivedCategoryFactors.inv.app
            ((L.mapHomologicalComplex (.up ℤ)).obj ((FE.mapHomologicalComplex (.up ℤ)).obj T)) ≫
          ΔD.mapDerivedCategory.map (L.mapDerivedCategoryFactors.inv.app
            ((FE.mapHomologicalComplex (.up ℤ)).obj T)) := by
      dsimp only [eV, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
      rw [ι.map_comp, ι.map_comp, hcomp_hom_Q ΔE (levelwise L) (FE.mapCochainComplexPlus.obj T'),
        hcomp_iso_Q (ΔE ⋙ levelwise L) (L ⋙ ΔD) (diagCommIso L)
          (FE.mapCochainComplexPlus.obj T'),
        hcomp_inv_Q L ΔD (FE.mapCochainComplexPlus.obj T')]
      erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc]
      rfl
    have hdLam : ι.map (dLam.hom.app (Q.obj T')) =
        L.mapDerivedCategory.map (FE.mapDerivedCategoryFactors.hom.app T) ≫
          L.mapDerivedCategoryFactors.hom.app ((FE.mapHomologicalComplex (.up ℤ)).obj T) ≫
          DerivedCategory.Q.map ((lam.hom.mapHomologicalComplex (.up ℤ)).app T) ≫
          FD.mapDerivedCategoryFactors.inv.app T := by
      dsimp only [dLam, Iso.trans_hom, NatTrans.comp_app]
      rw [ι.map_comp, hcomp_hom_Q FE L T', hcomp_iso_Q (FE ⋙ L) FD lam T']
      erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]
      rfl
    change (levelwise L).mapDerivedCategory.map (ι.map (eE.hom.app (Q.obj T'))) ≫
        ι.map (eV.hom.app (FE.mapDerivedCategoryPlus.obj (Q.obj T'))) ≫
        ΔD.mapDerivedCategory.map (ι.map (dLam.hom.app (Q.obj T'))) = _
    rw [heE, hnat_eV, heV, hdLam]
    erw [(levelwise L).mapDerivedCategory.map_comp, (levelwise L).mapDerivedCategory.map_comp,
      (levelwise L).mapDerivedCategory.map_comp, (levelwise L).mapDerivedCategory.map_comp,
      ΔD.mapDerivedCategory.map_comp, ΔD.mapDerivedCategory.map_comp,
      ΔD.mapDerivedCategory.map_comp]
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, Category.assoc]
    erw [← (levelwise L).mapDerivedCategory.map_comp_assoc (ΔE.mapDerivedCategory.map _),
      ← ΔE.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, ΔE.mapDerivedCategory.map_id,
      (levelwise L).mapDerivedCategory.map_id, Category.id_comp,
      ← (levelwise L).mapDerivedCategory.map_comp_assoc (ΔE.mapDerivedCategoryFactors.inv.app _),
      Iso.inv_hom_id_app, (levelwise L).mapDerivedCategory.map_id, Category.id_comp,
      ← ΔD.mapDerivedCategory.map_comp_assoc (L.mapDerivedCategory.map _),
      ← L.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, L.mapDerivedCategory.map_id,
      ΔD.mapDerivedCategory.map_id, Category.id_comp,
      Category.assoc, Category.assoc,
      ← ΔD.mapDerivedCategory.map_comp_assoc (L.mapDerivedCategoryFactors.inv.app _),
      Iso.inv_hom_id_app, ΔD.mapDerivedCategory.map_id, Category.id_comp]
    have hnat_wL := (levelwise L).mapDerivedCategoryFactors.hom.naturality
      (((diagCommIso FE).hom.mapHomologicalComplex (.up ℤ)).app T)
    have hnat_ΔD := ΔD.mapDerivedCategoryFactors.inv.naturality
      ((lam.hom.mapHomologicalComplex (.up ℤ)).app T)
    dsimp only [Functor.comp_map] at hnat_wL hnat_ΔD
    erw [← Category.assoc ((levelwise L).mapDerivedCategory.map (DerivedCategory.Q.map _)),
      hnat_wL, Category.assoc,
      ← Category.assoc (ΔD.mapDerivedCategoryFactors.inv.app _), ← hnat_ΔD, Category.assoc]
    simp only [← DerivedCategory.Q.map_comp_assoc]
    rfl
  rw [hLHS, hRHS]
  congr 4
  apply congrArg DerivedCategory.Q.map
  ext n i
  change lam.hom.app (T.X n) ≫ 𝟙 _ = L.map (𝟙 _) ≫ 𝟙 _ ≫ lam.hom.app (T.X n)
  rw [L.map_id, Category.id_comp, Category.id_comp, Category.comp_id]

/-- Abstract pentagon connecting `commuteLimitModel` with the derived `rightAdjointUniq` isos. -/
theorem pentagon_commuteLimitModel
    {M N₁ N₂ : Type 2} [Category.{1} M] [Category.{1} N₁] [Category.{1} N₂]
    [Abelian M] [Abelian N₁] [Abelian N₂]
    [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N₁] [HasLimitsOfShape ℕᵒᵖ N₂]
    [EnoughInjectives N₁] [EnoughInjectives N₂]
    [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N₁)] [EnoughInjectives (ℕᵒᵖ ⥤ N₂)]
    (FE : M ⥤ N₁) (FD : M ⥤ N₂) (L : N₁ ⥤ N₂)
    (GE : N₁ ⥤ M) (GD : N₂ ⥤ M) (V : N₂ ⥤ N₁)
    [FE.Additive] [FD.Additive] [L.Additive] [GE.Additive] [GD.Additive] [V.Additive]
    [PreservesFiniteLimits FE] [PreservesFiniteColimits FE]
    [PreservesFiniteLimits FD] [PreservesFiniteColimits FD]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (aE : FE ⊣ GE) (aD : FD ⊣ GD) (au : L ⊣ V)
    (lam : FE ⋙ L ≅ FD)
    (X : DerivedCategory.Plus (ℕᵒᵖ ⥤ N₂)) :
    have : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive := Functor.additive_of_preserves_binary_products _
    have : (lim : (ℕᵒᵖ ⥤ N₁) ⥤ N₁).Additive := Functor.additive_of_preserves_binary_products _
    have : (lim : (ℕᵒᵖ ⥤ N₂) ⥤ N₂).Additive := Functor.additive_of_preserves_binary_products _
    have : PreservesFiniteLimits (levelwise FE) := levelLex FE
    have : PreservesFiniteColimits (levelwise FE) := levelRex FE
    have : PreservesFiniteLimits (levelwise FD) := levelLex FD
    have : PreservesFiniteColimits (levelwise FD) := levelRex FD
    have : PreservesFiniteLimits (levelwise L) := levelLex L
    have : PreservesFiniteColimits (levelwise L) := levelRex L
    have : PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ M N₁).obj FE) := levelLex FE
    have : PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ M N₁).obj FE) := levelRex FE
    have : PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ M N₂).obj FD) := levelLex FD
    have : PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ M N₂).obj FD) := levelRex FD
    have : PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ N₁ N₂).obj L) := levelLex L
    have : PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ N₁ N₂).obj L) := levelRex L
    let t : levelwise L ⊣ levelwise V := au.whiskerRight ℕᵒᵖ
    let wlam : levelwise FE ⋙ levelwise L ≅ levelwise FD :=
      (Functor.whiskeringRight ℕᵒᵖ _ _).mapIso lam
    let dLam := mapDerivedCategoryPlusCompIso FE L ≪≫ derivedIsoPlus lam
    let dWlam := mapDerivedCategoryPlusCompIso (levelwise FE) (levelwise L) ≪≫
      derivedIsoPlus (L := levelwise FE ⋙ levelwise L) (R := levelwise FD) wlam
    let τ := (((derivedAdjPlus (aE.whiskerRight ℕᵒᵖ)).comp
      (derivedAdjPlus t)).ofNatIsoLeft dWlam).rightAdjointUniq
        (derivedAdjPlus (aD.whiskerRight ℕᵒᵖ))
    let ρ := (((derivedAdjPlus aE).comp (derivedAdjPlus au)).ofNatIsoLeft dLam).rightAdjointUniq
      (derivedAdjPlus aD)
    lim.rightDerivedFunctorPlus.map (τ.hom.app X) ≫ (commuteLimitModel FD GD aD).hom.app X =
      (commuteLimitModel FE GE aE).hom.app ((levelwise V).rightDerivedFunctorPlus.obj X) ≫
        GE.rightDerivedFunctorPlus.map ((commuteLimitModel L V au).hom.app X) ≫
        ρ.hom.app (lim.rightDerivedFunctorPlus.obj X) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t wlam dLam dWlam τ ρ
  have : (Functor.const ℕᵒᵖ : M ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
  have : (Functor.const ℕᵒᵖ : N₁ ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
  have : (Functor.const ℕᵒᵖ : N₂ ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
  exact rightAdjointUniq_pentagon
    (derivedAdjPlus (constLimAdj (J := ℕᵒᵖ) (C := M)))
    (derivedAdjPlus (constLimAdj (J := ℕᵒᵖ) (C := N₁)))
    (derivedAdjPlus (constLimAdj (J := ℕᵒᵖ) (C := N₂)))
    (derivedAdjPlus aE) (derivedAdjPlus aD) (derivedAdjPlus au)
    (derivedAdjPlus (aE.whiskerRight ℕᵒᵖ)) (derivedAdjPlus (aD.whiskerRight ℕᵒᵖ))
    (derivedAdjPlus t) _ _ _ dLam dWlam
    (pentagon_coherence_plus FE FD L lam) X

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback
