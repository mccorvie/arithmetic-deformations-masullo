module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentHabiroToTaylor
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentHabiroToTaylor_Natural_Imports

/-!
# Refinement naturality of the coherent Habiro-to-Taylor diagram isomorphism

Paper: Complete, Theorem I.3.5.3.2, pp. 103–104; BS Remark 16.16.

For any functor `u : J ⥤ I` between small categories (in particular the monotone reindexing
`r.reindex : V.intersections ⥤ U.intersections` of a refinement of finite affine covers) and any
natural transformation `φ : u ⋙ D ⟶ E` of diagrams of smooth `ℤ`-algebras:

1. Reindexing `((Functor.whiskeringLeft J I _).obj u).mapDerivedCategory` commutes canonically
   with valuewise exact functors (`valuewiseReindex`), valuewise derived completion
   (`completeDiagramReindex`), valuewise derived extension of scalars (`extendDiagramReindex`),
   and hence with `periodChangeDiagram` (`periodChangeDiagramReindex`) and the Taylor period
   coefficient change (`taylorPeriodChangeReindex`).
2. `extendDiagramReindex` is compatible with the diagramwise extension-restriction adjunction
   `extendDiagramAdj` (counit, unit, transpose) and with composition `extendDiagramComp`.
3. Consequently, both legs of `coherentHabiroToTaylorIso` commute with refinement pullbacks:
   - Leg 2a (`diagramRawToTaylorIso_natural`, `coherentRawToTaylorIso_natural`): naturality of
     `diagramRawToTaylorIso` / `coherentRawToTaylorIso` with respect to `rawHabiroDiagramPull`
     and `taylorDiagramPull`.
   - Leg 2b (`coherentRawToResolvedIso_natural`): naturality of `coherentRawToResolvedIso` with
     respect to `rawHabiroDiagramPull` and `resolvedPeriodDiagramPull` (via `resolvedPull_unit`).
4. Pasting Leg 2b⁻¹ and Leg 2a yields `coherentHabiroToTaylorIso_taylorDiagram_natural`, supplying
   refinement naturality of Arrow 2 in the cover-level Taylor comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits DerivedCategory
open Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Affine Hab
open Masullo.Complete.BettiLattices FiniteAffines
open CochainComplex.DerivedExtensionScalars DerivedCompletion CoherentChange

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-! ### Reindexing commutation for valuewise exact functors and derived completion -/

namespace CoherentChange

section ReindexExact

variable {I J : Type*} [Category* I] [Category* J]
  {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  [HasDerivedCategory (I ⥤ C)] [HasDerivedCategory (J ⥤ C)]
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
  [HasDerivedCategory (I ⥤ D)] [HasDerivedCategory (J ⥤ D)]

private def valuewiseReindexChainIso (G : C ⥤ D) [G.Additive] (u : J ⥤ I) :
    ((Functor.whiskeringRight I C D).obj G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        ((Functor.whiskeringLeft J I D).obj u).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      ((Functor.whiskeringLeft J I C).obj u).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        ((Functor.whiskeringRight J C D).obj G).mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents
    (fun K => HomologicalComplex.Hom.isoOfComponents
      (fun n => (Functor.associator u (K.X n) G).symm)
      (fun _ _ _ => by
        apply NatTrans.ext
        funext j
        change 𝟙 _ ≫ G.map ((K.d _ _).app (u.obj j)) = G.map ((K.d _ _).app (u.obj j)) ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]))
    (fun {_ _} f => by
      ext n : 1
      apply NatTrans.ext
      funext j
      change G.map ((f.f n).app (u.obj j)) ≫ 𝟙 _ = 𝟙 _ ≫ G.map ((f.f n).app (u.obj j))
      simp only [Category.comp_id, Category.id_comp])

/-- Valuewise application of an exact functor commutes canonically with diagram reindexing on
the derived category. -/
def valuewiseReindex (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (u : J ⥤ I) :
    valuewise (I := I) G ⋙ ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategory ≅
      ((Functor.whiskeringLeft J I C).obj u).mapDerivedCategory ⋙ valuewise (I := J) G :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso (I ⥤ C) (ComplexShape.up ℤ))
    (Q ⋙ valuewise (I := I) G ⋙ ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategory)
    (Q ⋙ ((Functor.whiskeringLeft J I C).obj u).mapDerivedCategory ⋙ valuewise (I := J) G)
    (valuewise (I := I) G ⋙ ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategory)
    (((Functor.whiskeringLeft J I C).obj u).mapDerivedCategory ⋙ valuewise (I := J) G)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (valuewiseFactors (I := I) G) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (valuewiseReindexChainIso G u) Q ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (valuewiseFactors (I := J) G).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        ((Functor.whiskeringLeft J I C).obj u).mapDerivedCategoryFactors.symm _ ≪≫
      Functor.associator _ _ _)

/-- Component formula for `valuewiseReindex` on `Q.obj K`. -/
theorem valuewiseReindex_hom_app_Q (G : C ⥤ D) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (u : J ⥤ I)
    (K : CochainComplex (I ⥤ C) ℤ)
    (w : (((Functor.whiskeringLeft J I D).obj u).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((((Functor.whiskeringRight I C D).obj G).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          K) ⟶
      (((Functor.whiskeringRight J C D).obj G).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((((Functor.whiskeringLeft J I C).obj u).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          K))
    (hw : ∀ n j, (w.f n).app j = 𝟙 _) :
    (valuewiseReindex G u).hom.app (Q.obj K) =
      ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategory.map
          ((valuewiseFactors (I := I) G).hom.app K) ≫
        ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategoryFactors.hom.app
          ((((Functor.whiskeringRight I C D).obj G).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ≫
        Q.map w ≫
        (valuewiseFactors (I := J) G).inv.app
          ((((Functor.whiskeringLeft J I C).obj u).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ≫
        (valuewise (I := J) G).map
          (((Functor.whiskeringLeft J I C).obj u).mapDerivedCategoryFactors.inv.app K) := by
  have hw_eq : (valuewiseReindexChainIso G u).hom.app K = w := by
    ext n : 1
    apply NatTrans.ext
    funext j
    exact (hw n j).symm
  rw [← hw_eq]
  simp only [valuewiseReindex, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id]

/-- Component formula for `valuewiseReindex` on `Qh.obj ((HomotopyCategory.quotient _ _).obj K)`. -/
theorem valuewiseReindex_hom_app_Qh (G : C ⥤ D) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (u : J ⥤ I)
    (K : CochainComplex (I ⥤ C) ℤ)
    (w : (((Functor.whiskeringLeft J I D).obj u).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((((Functor.whiskeringRight I C D).obj G).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          K) ⟶
      (((Functor.whiskeringRight J C D).obj G).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((((Functor.whiskeringLeft J I C).obj u).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          K))
    (hw : ∀ n j, (w.f n).app j = 𝟙 _) :
    (valuewiseReindex G u).hom.app
        (Qh.obj ((HomotopyCategory.quotient (I ⥤ C) (ComplexShape.up ℤ)).obj K)) =
      ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategory.map
          ((valuewiseFactorsh (I := I) G).hom.app
            ((HomotopyCategory.quotient (I ⥤ C) (ComplexShape.up ℤ)).obj K)) ≫
        ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategoryFactorsh.hom.app
          ((((Functor.whiskeringRight I C D).obj G).mapHomotopyCategory (ComplexShape.up ℤ)).obj
            ((HomotopyCategory.quotient (I ⥤ C) (ComplexShape.up ℤ)).obj K)) ≫
        Qh.map ((HomotopyCategory.quotient (J ⥤ D) (ComplexShape.up ℤ)).map w) ≫
        (valuewiseFactorsh (I := J) G).inv.app
          ((((Functor.whiskeringLeft J I C).obj u).mapHomotopyCategory (ComplexShape.up ℤ)).obj
            ((HomotopyCategory.quotient (I ⥤ C) (ComplexShape.up ℤ)).obj K)) ≫
        (valuewise (I := J) G).map
          (((Functor.whiskeringLeft J I C).obj u).mapDerivedCategoryFactorsh.inv.app
            ((HomotopyCategory.quotient (I ⥤ C) (ComplexShape.up ℤ)).obj K)) := by
  let pC := (Functor.whiskeringLeft J I C).obj u
  let pD := (Functor.whiskeringLeft J I D).obj u
  let qK := (HomotopyCategory.quotient (I ⥤ C) (ComplexShape.up ℤ)).obj K
  let K_I := (((Functor.whiskeringRight I C D).obj G).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K
  let K_J := (pC.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let K_IJ := (pD.mapHomologicalComplex (ComplexShape.up ℤ)).obj K_I
  let K_JI := (((Functor.whiskeringRight J C D).obj G).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K_J
  have hQ := valuewiseReindex_hom_app_Q G u K w hw
  have hnat := (valuewiseReindex G u).hom.naturality ((quotientCompQhIso (I ⥤ C)).hom.app K)
  dsimp only [Functor.comp_map] at hnat
  have hfI := valuewiseFactorsh_hom_app (I := I) G K
  have hmfI : (((Functor.whiskeringRight I C D).obj G).mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).inv.app K = 𝟙 _ := rfl
  erw [hmfI, Qh.map_id, Category.comp_id] at hfI
  have hfpD := pD.mapDerivedCategoryFactorsh_hom_app K_I
  have hmfpD : (pD.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K_I = 𝟙 _ := rfl
  erw [hmfpD, Qh.map_id, Category.comp_id] at hfpD
  have hfJ_hom := valuewiseFactorsh_hom_app (I := J) G K_J
  have hmfJ : (((Functor.whiskeringRight J C D).obj G).mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).inv.app K_J = 𝟙 _ := rfl
  erw [hmfJ, Qh.map_id, Category.comp_id] at hfJ_hom
  have hfJ_inv :
      (valuewiseFactorsh (I := J) G).inv.app
          ((HomotopyCategory.quotient (J ⥤ C) (ComplexShape.up ℤ)).obj K_J) =
        (quotientCompQhIso (J ⥤ D)).hom.app K_JI ≫
          (valuewiseFactors (I := J) G).inv.app K_J ≫
          (valuewise (I := J) G).map ((quotientCompQhIso (J ⥤ C)).inv.app K_J) := by
    apply (cancel_epi ((valuewiseFactorsh (I := J) G).hom.app
      ((HomotopyCategory.quotient (J ⥤ C) (ComplexShape.up ℤ)).obj K_J))).mp
    rw [Iso.hom_inv_id_app]
    symm
    rw [hfJ_hom]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
      ← (valuewise (I := J) G).map_comp, Iso.hom_inv_id_app, (valuewise (I := J) G).map_id]
    rfl
  have hfpC_hom := pC.mapDerivedCategoryFactorsh_hom_app K
  have hmfpC : (pC.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K = 𝟙 _ := rfl
  erw [hmfpC, Qh.map_id, Category.comp_id] at hfpC_hom
  have hfpC_inv :
      pC.mapDerivedCategoryFactorsh.inv.app qK =
        (quotientCompQhIso (J ⥤ C)).hom.app K_J ≫
          pC.mapDerivedCategoryFactors.inv.app K ≫
          pC.mapDerivedCategory.map ((quotientCompQhIso (I ⥤ C)).inv.app K) := by
    apply (cancel_epi (pC.mapDerivedCategoryFactorsh.hom.app qK)).mp
    rw [Iso.hom_inv_id_app]
    symm
    rw [hfpC_hom]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
      ← pC.mapDerivedCategory.map_comp, Iso.hom_inv_id_app, pC.mapDerivedCategory.map_id]
    rfl
  have hqw :
      (quotientCompQhIso (J ⥤ D)).inv.app K_IJ ≫
          Qh.map ((HomotopyCategory.quotient (J ⥤ D) (ComplexShape.up ℤ)).map w) ≫
          (quotientCompQhIso (J ⥤ D)).hom.app K_JI =
        Q.map w := by
    have hn := (quotientCompQhIso (J ⥤ D)).hom.naturality w
    dsimp only [Functor.comp_map] at hn
    erw [hn, Iso.inv_hom_id_app_assoc]
  apply (cancel_mono ((valuewise (I := J) G).map
    (pC.mapDerivedCategory.map ((quotientCompQhIso (I ⥤ C)).hom.app K)))).mp
  erw [← hnat]
  change pD.mapDerivedCategory.map ((valuewise (I := I) G).map ((quotientCompQhIso (I ⥤ C)).hom.app K)) ≫
      (valuewiseReindex G u).hom.app (Q.obj K) = _
  rw [hQ]
  simp only [Category.assoc]
  have hc1 :
      pD.mapDerivedCategory.map ((quotientCompQhIso (I ⥤ D)).inv.app K_I) ≫
          pD.mapDerivedCategory.map ((quotientCompQhIso (I ⥤ D)).hom.app K_I) =
        𝟙 (pD.mapDerivedCategory.obj (Q.obj K_I)) := by
    rw [← pD.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, pD.mapDerivedCategory.map_id]
  have hc2 :
      (valuewise (I := J) G).map ((quotientCompQhIso (J ⥤ C)).inv.app K_J) ≫
          (valuewise (I := J) G).map ((quotientCompQhIso (J ⥤ C)).hom.app K_J) =
        𝟙 ((valuewise (I := J) G).obj (Q.obj K_J)) := by
    rw [← (valuewise (I := J) G).map_comp, Iso.inv_hom_id_app, (valuewise (I := J) G).map_id]
  have hc3 :
      (valuewise (I := J) G).map (pC.mapDerivedCategory.map ((quotientCompQhIso (I ⥤ C)).inv.app K)) ≫
          (valuewise (I := J) G).map
            (pC.mapDerivedCategory.map ((quotientCompQhIso (I ⥤ C)).hom.app K)) =
        𝟙 ((valuewise (I := J) G).obj (pC.mapDerivedCategory.obj (Q.obj K))) := by
    rw [← (valuewise (I := J) G).map_comp, ← pC.mapDerivedCategory.map_comp, Iso.inv_hom_id_app,
      pC.mapDerivedCategory.map_id, (valuewise (I := J) G).map_id]
  have hqw_assoc :
      ∀ {Z : DerivedCategory (J ⥤ D)} (r : Q.obj K_JI ⟶ Z),
        (quotientCompQhIso (J ⥤ D)).inv.app K_IJ ≫
            Qh.map ((HomotopyCategory.quotient (J ⥤ D) (ComplexShape.up ℤ)).map w) ≫
            (quotientCompQhIso (J ⥤ D)).hom.app K_JI ≫ r =
          Q.map w ≫ r := by
    intro Z r
    rw [← Category.assoc, ← Category.assoc]
    have hqw' :
        ((quotientCompQhIso (J ⥤ D)).inv.app K_IJ ≫
            Qh.map ((HomotopyCategory.quotient (J ⥤ D) (ComplexShape.up ℤ)).map w)) ≫
            (quotientCompQhIso (J ⥤ D)).hom.app K_JI =
          Q.map w := by
      simpa only [Category.assoc] using hqw
    rw [hqw']
  erw [hfI, hfpD, hfJ_inv, hfpC_inv]
  simp only [Functor.map_comp, Category.assoc]
  erw [← Category.assoc (pD.mapDerivedCategory.map ((quotientCompQhIso (I ⥤ D)).inv.app K_I)),
    hc1, Category.id_comp, hqw_assoc]
  erw [← Category.assoc ((valuewise (I := J) G).map ((quotientCompQhIso (J ⥤ C)).inv.app K_J)),
    hc2, Category.id_comp, hc3, Category.comp_id]

end ReindexExact

section ReindexRestrictCoherence

variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Right-adjoint coherence: `valuewiseRestrictCompIso` commutes with `valuewiseReindex` along
any functor `u : J ⥤ I`. -/
theorem valuewiseRestrictCompIso_reindex (g₁ : R →+* S) (g₂ : S →+* T) (u : J ⥤ I)
    (Z : DerivedCategory (I ⥤ ModuleCat.{0} T)) :
    ((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory.map
        ((valuewiseRestrictCompIso I g₁ g₂).hom.app Z) ≫
      (valuewiseReindex (ModuleCat.restrictScalars.{0,0,0} (g₂.comp g₁)) u).hom.app Z =
    (valuewiseReindex (ModuleCat.restrictScalars.{0,0,0} g₁) u).hom.app
        ((valuewise (I := I) (ModuleCat.restrictScalars.{0,0,0} g₂)).obj Z) ≫
      (valuewise (I := J) (ModuleCat.restrictScalars.{0,0,0} g₁)).map
        ((valuewiseReindex (ModuleCat.restrictScalars.{0,0,0} g₂) u).hom.app Z) ≫
      (valuewiseRestrictCompIso J g₁ g₂).hom.app
        (((Functor.whiskeringLeft J I (ModuleCat.{0} T)).obj u).mapDerivedCategory.obj Z) := by
  let pR := (Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u
  let pS := (Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u
  let pT := (Functor.whiskeringLeft J I (ModuleCat.{0} T)).obj u
  let r₁ := ModuleCat.restrictScalars.{0,0,0} g₁
  let r₂ := ModuleCat.restrictScalars.{0,0,0} g₂
  let r₁₂ := ModuleCat.restrictScalars.{0,0,0} (g₂.comp g₁)
  let K := Q.objPreimage Z
  let e : Q.obj K ≅ Z := Q.objObjPreimageIso Z
  suffices hK :
      pR.mapDerivedCategory.map ((valuewiseRestrictCompIso I g₁ g₂).hom.app (Q.obj K)) ≫
        (valuewiseReindex r₁₂ u).hom.app (Q.obj K) =
      (valuewiseReindex r₁ u).hom.app ((valuewise (I := I) r₂).obj (Q.obj K)) ≫
        (valuewise (I := J) r₁).map ((valuewiseReindex r₂ u).hom.app (Q.obj K)) ≫
        (valuewiseRestrictCompIso J g₁ g₂).hom.app (pT.mapDerivedCategory.obj (Q.obj K)) by
    apply (cancel_epi (pR.mapDerivedCategory.map
      ((valuewise (I := I) r₁).map ((valuewise (I := I) r₂).map e.hom)))).mp
    have h1 := (valuewiseRestrictCompIso I g₁ g₂).hom.naturality e.hom
    have h2 := (valuewiseReindex r₁₂ u).hom.naturality e.hom
    have h3 := (valuewiseReindex r₁ u).hom.naturality ((valuewise (I := I) r₂).map e.hom)
    have h4 := (valuewiseReindex r₂ u).hom.naturality e.hom
    have h5 := (valuewiseRestrictCompIso J g₁ g₂).hom.naturality (pT.mapDerivedCategory.map e.hom)
    dsimp only [Functor.comp_map] at h1 h2 h3 h4 h5
    rw [← Category.assoc, ← pR.mapDerivedCategory.map_comp, h1, pR.mapDerivedCategory.map_comp,
      Category.assoc, h2, ← Category.assoc, hK, Category.assoc, Category.assoc, ← h5,
      ← Category.assoc ((valuewise (I := J) r₁).map _), ← (valuewise (I := J) r₁).map_comp,
      ← h4, (valuewise (I := J) r₁).map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc ((valuewiseReindex r₁ u).hom.app _), ← h3, Category.assoc]
  let K₂ := ((restrictValues I g₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let K₁₂ := ((restrictValues I g₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj K₂
  let K_T := (pT.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let K_T2 := ((restrictValues J g₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj K_T
  let wI : K₁₂ ⟶ ((restrictValues I (g₂.comp g₁)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
    { f := fun n =>
        { app := fun i => (ModuleCat.restrictScalarsComp g₁ g₂).inv.app ((K.X n).obj i)
          naturality := fun _ _ v =>
            (ModuleCat.restrictScalarsComp g₁ g₂).inv.naturality ((K.X n).map v) }
      comm' := fun n m _ => by
        apply NatTrans.ext
        funext i
        exact (ModuleCat.restrictScalarsComp g₁ g₂).inv.naturality ((K.d n m).app i) }
  let wJ : ((restrictValues J g₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj K_T2 ⟶
      ((restrictValues J (g₂.comp g₁)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K_T :=
    { f := fun n =>
        { app := fun j => (ModuleCat.restrictScalarsComp g₁ g₂).inv.app ((K.X n).obj (u.obj j))
          naturality := fun _ _ v =>
            (ModuleCat.restrictScalarsComp g₁ g₂).inv.naturality ((K.X n).map (u.map v)) }
      comm' := fun n m _ => by
        apply NatTrans.ext
        funext j
        exact (ModuleCat.restrictScalarsComp g₁ g₂).inv.naturality ((K.d n m).app (u.obj j)) }
  let c₁₂ := (valuewiseReindexChainIso r₁₂ u).hom.app K
  let c₂ := (valuewiseReindexChainIso r₂ u).hom.app K
  let c₁ := (valuewiseReindexChainIso r₁ u).hom.app K₂
  have hcompI := valuewiseRestrictCompIso_hom_app_Q I g₁ g₂ K wI (fun _ _ => rfl)
  have hcompJ := valuewiseRestrictCompIso_hom_app_Q J g₁ g₂ K_T wJ (fun _ _ => rfl)
  have hr12 := valuewiseReindex_hom_app_Q r₁₂ u K c₁₂ (fun _ _ => rfl)
  have hr2 := valuewiseReindex_hom_app_Q r₂ u K c₂ (fun _ _ => rfl)
  have hr1 := valuewiseReindex_hom_app_Q r₁ u K₂ c₁ (fun _ _ => rfl)
  have hnat1 := (valuewiseReindex r₁ u).hom.naturality ((valuewiseFactors (I := I) r₂).hom.app K)
  dsimp only [Functor.comp_map] at hnat1
  have hnatJ := (valuewiseRestrictCompIso J g₁ g₂).hom.naturality
    (pT.mapDerivedCategoryFactors.inv.app K)
  dsimp only [Functor.comp_map] at hnatJ
  have hnatF1 := (valuewiseFactors (I := J) r₁).hom.naturality c₂
  dsimp only [Functor.comp_map] at hnatF1
  have hnatpR := pR.mapDerivedCategoryFactors.hom.naturality wI
  dsimp only [Functor.comp_map] at hnatpR
  have hchain :
      (pR.mapHomologicalComplex (ComplexShape.up ℤ)).map wI ≫ c₁₂ =
        c₁ ≫ ((restrictValues J g₁).mapHomologicalComplex (ComplexShape.up ℤ)).map c₂ ≫ wJ := by
    ext n : 1
    apply NatTrans.ext
    funext j
    change (ModuleCat.restrictScalarsComp g₁ g₂).inv.app ((K.X n).obj (u.obj j)) ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ≫ (ModuleCat.restrictScalarsComp g₁ g₂).inv.app ((K.X n).obj (u.obj j))
    simp only [Category.id_comp, Category.comp_id]
  have hRHS_step :
      (valuewise (I := J) r₁).map ((valuewiseReindex r₂ u).hom.app (Q.obj K)) ≫
        (valuewiseRestrictCompIso J g₁ g₂).hom.app (pT.mapDerivedCategory.obj (Q.obj K)) =
      (valuewise (I := J) r₁).map
          (pS.mapDerivedCategory.map ((valuewiseFactors (I := I) r₂).hom.app K)) ≫
        (valuewise (I := J) r₁).map (pS.mapDerivedCategoryFactors.hom.app K₂) ≫
        (valuewise (I := J) r₁).map (Q.map c₂) ≫
        (valuewiseFactors (I := J) r₁).hom.app K_T2 ≫
        Q.map wJ ≫
        (valuewiseFactors (I := J) r₁₂).inv.app K_T ≫
        (valuewise (I := J) r₁₂).map (pT.mapDerivedCategoryFactors.inv.app K) := by
    rw [hr2]
    simp only [Functor.map_comp, Category.assoc]
    erw [hnatJ, hcompJ]
    simp only [Category.assoc]
    have hc_r2 :
        (valuewise (I := J) r₁).map ((valuewiseFactors (I := J) r₂).inv.app K_T) ≫
            (valuewise (I := J) r₁).map ((valuewiseFactors (I := J) r₂).hom.app K_T) =
          𝟙 _ := by
      rw [← (valuewise (I := J) r₁).map_comp, Iso.inv_hom_id_app, (valuewise (I := J) r₁).map_id]
    erw [← Category.assoc ((valuewise (I := J) r₁).map ((valuewiseFactors (I := J) r₂).inv.app K_T)),
      hc_r2, Category.id_comp, Category.assoc, Category.assoc]
    rfl
  have hmid2 :
      (valuewiseFactors (I := J) r₁).inv.app ((pS.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₂) ≫
        (valuewise (I := J) r₁).map (pS.mapDerivedCategoryFactors.inv.app K₂) ≫
        (valuewise (I := J) r₁).map (pS.mapDerivedCategoryFactors.hom.app K₂) ≫
        (valuewise (I := J) r₁).map (Q.map c₂) ≫
        (valuewiseFactors (I := J) r₁).hom.app K_T2 =
      Q.map (((restrictValues J g₁).mapHomologicalComplex (ComplexShape.up ℤ)).map c₂) := by
    erw [← (valuewise (I := J) r₁).map_comp_assoc, Iso.inv_hom_id_app,
      (valuewise (I := J) r₁).map_id, Category.id_comp, hnatF1, Iso.inv_hom_id_app_assoc]
    rfl
  have hQ_chain :
      Q.map ((pR.mapHomologicalComplex (ComplexShape.up ℤ)).map wI) ≫ Q.map c₁₂ =
        Q.map c₁ ≫
          Q.map (((restrictValues J g₁).mapHomologicalComplex (ComplexShape.up ℤ)).map c₂) ≫
          Q.map wJ :=
    (Q.map_comp _ _).symm.trans
      ((congrArg Q.map hchain).trans
        ((Q.map_comp _ _).trans (congrArg (_ ≫ ·) (Q.map_comp _ _))))
  have hLHS_simp :
      pR.mapDerivedCategory.map ((valuewiseRestrictCompIso I g₁ g₂).hom.app (Q.obj K)) ≫
          (valuewiseReindex r₁₂ u).hom.app (Q.obj K) =
        pR.mapDerivedCategory.map ((valuewise (I := I) r₁).map ((valuewiseFactors (I := I) r₂).hom.app K)) ≫
          pR.mapDerivedCategory.map ((valuewiseFactors (I := I) r₁).hom.app K₂) ≫
          pR.mapDerivedCategoryFactors.hom.app K₁₂ ≫
          Q.map c₁ ≫
          Q.map (((restrictValues J g₁).mapHomologicalComplex (ComplexShape.up ℤ)).map c₂) ≫
          Q.map wJ ≫
          (valuewiseFactors (I := J) r₁₂).inv.app K_T ≫
          (valuewise (I := J) r₁₂).map (pT.mapDerivedCategoryFactors.inv.app K) := by
    rw [hcompI, hr12]
    erw [pR.mapDerivedCategory.map_comp, pR.mapDerivedCategory.map_comp,
      pR.mapDerivedCategory.map_comp]
    simp only [Category.assoc]
    have hc_r12 :
        pR.mapDerivedCategory.map ((valuewiseFactors (I := I) r₁₂).inv.app K) ≫
            pR.mapDerivedCategory.map ((valuewiseFactors (I := I) r₁₂).hom.app K) =
          𝟙 _ := by
      rw [← pR.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, pR.mapDerivedCategory.map_id]
    erw [← Category.assoc (pR.mapDerivedCategory.map ((valuewiseFactors (I := I) r₁₂).inv.app K)),
      hc_r12, Category.id_comp]
    have hLHS_mid :
        pR.mapDerivedCategory.map (Q.map wI) ≫
            pR.mapDerivedCategoryFactors.hom.app
              (((restrictValues I (g₂.comp g₁)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
          pR.mapDerivedCategoryFactors.hom.app K₁₂ ≫
            Q.map ((pR.mapHomologicalComplex (ComplexShape.up ℤ)).map wI) := hnatpR
    erw [← Category.assoc (pR.mapDerivedCategory.map (Q.map wI)), hLHS_mid, Category.assoc]
    have htail :
        Q.map ((pR.mapHomologicalComplex (ComplexShape.up ℤ)).map wI) ≫
            Q.map c₁₂ ≫
            (valuewiseFactors (I := J) r₁₂).inv.app K_T ≫
            (valuewise (I := J) r₁₂).map (pT.mapDerivedCategoryFactors.inv.app K) =
          Q.map c₁ ≫
            Q.map (((restrictValues J g₁).mapHomologicalComplex (ComplexShape.up ℤ)).map c₂) ≫
            Q.map wJ ≫
            (valuewiseFactors (I := J) r₁₂).inv.app K_T ≫
            (valuewise (I := J) r₁₂).map (pT.mapDerivedCategoryFactors.inv.app K) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (valuewiseFactors (I := J) r₁₂).inv.app K_T ≫
            (valuewise (I := J) r₁₂).map (pT.mapDerivedCategoryFactors.inv.app K)) hQ_chain).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
    exact congrArg (fun x =>
      pR.mapDerivedCategory.map ((valuewise (I := I) r₁).map ((valuewiseFactors (I := I) r₂).hom.app K)) ≫
        pR.mapDerivedCategory.map ((valuewiseFactors (I := I) r₁).hom.app K₂) ≫
        pR.mapDerivedCategoryFactors.hom.app K₁₂ ≫ x) htail
  have hRHS_simp :
      (valuewiseReindex r₁ u).hom.app ((valuewise (I := I) r₂).obj (Q.obj K)) ≫
          (valuewise (I := J) r₁).map ((valuewiseReindex r₂ u).hom.app (Q.obj K)) ≫
          (valuewiseRestrictCompIso J g₁ g₂).hom.app (pT.mapDerivedCategory.obj (Q.obj K)) =
        pR.mapDerivedCategory.map ((valuewise (I := I) r₁).map ((valuewiseFactors (I := I) r₂).hom.app K)) ≫
          pR.mapDerivedCategory.map ((valuewiseFactors (I := I) r₁).hom.app K₂) ≫
          pR.mapDerivedCategoryFactors.hom.app K₁₂ ≫
          Q.map c₁ ≫
          Q.map (((restrictValues J g₁).mapHomologicalComplex (ComplexShape.up ℤ)).map c₂) ≫
          Q.map wJ ≫
          (valuewiseFactors (I := J) r₁₂).inv.app K_T ≫
          (valuewise (I := J) r₁₂).map (pT.mapDerivedCategoryFactors.inv.app K) := by
    rw [hRHS_step]
    erw [← Category.assoc ((valuewiseReindex r₁ u).hom.app _), ← hnat1, Category.assoc, hr1]
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    have htail :
        (valuewiseFactors (I := J) r₁).inv.app ((pS.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₂) ≫
            (valuewise (I := J) r₁).map (pS.mapDerivedCategoryFactors.inv.app K₂) ≫
            (valuewise (I := J) r₁).map (pS.mapDerivedCategoryFactors.hom.app K₂) ≫
            (valuewise (I := J) r₁).map (Q.map c₂) ≫
            (valuewiseFactors (I := J) r₁).hom.app K_T2 ≫
            Q.map wJ ≫
            (valuewiseFactors (I := J) r₁₂).inv.app K_T ≫
            (valuewise (I := J) r₁₂).map (pT.mapDerivedCategoryFactors.inv.app K) =
          Q.map (((restrictValues J g₁).mapHomologicalComplex (ComplexShape.up ℤ)).map c₂) ≫
            Q.map wJ ≫
            (valuewiseFactors (I := J) r₁₂).inv.app K_T ≫
            (valuewise (I := J) r₁₂).map (pT.mapDerivedCategoryFactors.inv.app K) :=
      ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))).symm.trans
        (congrArg (· ≫ Q.map wJ ≫ (valuewiseFactors (I := J) r₁₂).inv.app K_T ≫
          (valuewise (I := J) r₁₂).map (pT.mapDerivedCategoryFactors.inv.app K)) hmid2)
    exact congrArg (fun x =>
      pR.mapDerivedCategory.map ((valuewise (I := I) r₁).map ((valuewiseFactors (I := I) r₂).hom.app K)) ≫
        pR.mapDerivedCategory.map ((valuewiseFactors (I := I) r₁).hom.app K₂) ≫
        pR.mapDerivedCategoryFactors.hom.app K₁₂ ≫
        Q.map c₁ ≫ x) htail
  exact hLHS_simp.trans hRHS_simp.symm

end ReindexRestrictCoherence

section ReindexComplete

variable {I J : Type} [SmallCategory I] [SmallCategory J]

private def completeValuesReindexIso (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A) (u : J ⥤ I) :
    completeValues I A f ⋙
        ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex
          (ComplexShape.up ℤ) ≅
      ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ completeValues J A f :=
  NatIso.ofComponents
    (fun K => HomologicalComplex.Hom.isoOfComponents
      (fun n => NatIso.ofComponents
        (fun j => Iso.refl _)
        (fun {_ _} v => by
          ext x
          rfl))
      (fun _ _ _ => by
        apply NatTrans.ext
        funext j
        ext x
        rfl))
    (fun {_ _} α => by
      ext n : 1
      apply NatTrans.ext
      funext j
      ext x
      rfl)

/-- Valuewise derived completion commutes canonically with diagram reindexing on the derived
category. -/
def completeDiagramReindex (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A) (u : J ⥤ I) :
    completeDiagram I A f ⋙
        ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory ≅
      ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory ⋙
        completeDiagram J A f :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} A) (ComplexShape.up ℤ))
    (Q ⋙ completeDiagram I A f ⋙
      ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory)
    (Q ⋙ ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory ⋙
      completeDiagram J A f)
    (completeDiagram I A f ⋙
      ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory)
    (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory ⋙
      completeDiagram J A f)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (completeDiagramQ I A f) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (completeValuesReindexIso A f u) Q ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (completeDiagramQ J A f).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategoryFactors.symm _ ≪≫
      Functor.associator _ _ _)

/-- Component formula for `completeDiagramReindex` on `Q.obj K`: the identity of resolved Hom
complexes, read through `completeDiagramQ` and the reindexing factorizations. -/
theorem completeDiagramReindex_hom_app_Q (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)
    (u : J ⥤ I) (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    (completeDiagramReindex A f u).hom.app (Q.obj K) =
      ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory.map
          ((completeDiagramQ I A f).hom.app K) ≫
        ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategoryFactors.hom.app
          ((completeValues I A f).obj K) ≫
        (completeDiagramQ J A f).inv.app
          ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ≫
        (completeDiagram J A f).map
          (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategoryFactors.inv.app
            K) := by
  have hw : (completeValuesReindexIso A f u).hom.app K = 𝟙 _ := by
    ext n : 1
    apply NatTrans.ext
    funext j
    rfl
  simp only [completeDiagramReindex, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id, hw]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end ReindexComplete

/-! ### Reindexing commutation for valuewise derived extension of scalars and its adjunction -/

section ReindexExtend

variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

private theorem pointwiseKFlat_reindex (u : J ⥤ I) (K : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ)
    (hK : PointwiseKFlat K) :
    PointwiseKFlat ((((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K) :=
  fun j => hK (u.obj j)

private theorem resolutions_reindex (X : HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) :
    ∃ (Y : HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) (_ : PointwiseKFlat Y.as)
      (s : Y ⟶ X), (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) s := by
  obtain ⟨P, f, hP, hf⟩ := exists_pointwiseKFlat X.as
  exact ⟨(HomotopyCategory.quotient _ _).obj P, hP, (HomotopyCategory.quotient _ _).map f,
    (HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hf⟩

private theorem extendHomotopy_inverts_reindex (g : R →+* S) (u : J ⥤ I)
    {X Y : HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)} (s : X ⟶ Y)
    (hs : HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ) s)
    (hX : PointwiseKFlat X.as) (hY : PointwiseKFlat Y.as) :
    IsIso ((extendHomotopy I g ⋙
      ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory).map s) := by
  have hQh : IsIso (Qh.map s) := (DerivedCategory.isIso_Qh_map_iff s).2 hs
  have hnat := (extendDiagramCounit I g).naturality s
  dsimp only [Functor.comp_map] at hnat
  have hEX : IsIso ((extendDiagramCounit I g).app X) := extendDiagramCounit_isIso I g X hX
  have hEY : IsIso ((extendDiagramCounit I g).app Y) := extendDiagramCounit_isIso I g Y hY
  have hcomp : IsIso ((extendDiagramCounit I g).app X ≫ (extendHomotopy I g).map s) := by
    rw [← hnat]
    exact IsIso.comp_isIso' ((extendDiagram I g).map_isIso (Qh.map s)) hEY
  have hE : IsIso ((extendHomotopy I g).map s) :=
    IsIso.of_isIso_comp_left ((extendDiagramCounit I g).app X) _
  exact ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory.map_isIso _

private def extendValuesReindexIso (g : R →+* S) (u : J ⥤ I) :
    extendValues I g ⋙ (Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u ≅
      (Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u ⋙ extendValues J g :=
  NatIso.ofComponents
    (fun F => (Functor.associator u F (ModuleCat.extendScalars.{0,0,0} g)).symm)
    (fun {_ _} α => by
      apply NatTrans.ext
      funext j
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

private def extendHomotopyReindexIso (g : R →+* S) (u : J ⥤ I) :
    extendHomotopy I g ⋙
        ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory ≅
      ((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ extendHomotopy J g :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategoryFactorsh ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso (extendValuesReindexIso g u) (ComplexShape.up ℤ) ≪≫
        (Functor.mapHomotopyCategoryCompIso
          (Iso.refl ((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u ⋙ extendValues J g))
          (ComplexShape.up ℤ)).symm)
      Qh ≪≫
    Functor.associator _ _ _

private def extendReindexComparison (g : R →+* S) (u : J ⥤ I) :
    Qh ⋙ ((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory ⋙
        extendDiagram J g ⟶
      extendHomotopy I g ⋙
        ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight
      ((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategoryFactorsh.hom
      (extendDiagram J g) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft
      (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomotopyCategory
        (ComplexShape.up ℤ))
      (extendDiagramCounit J g) ≫
    (extendHomotopyReindexIso g u).inv

private theorem extendReindexComparison_isIso (g : R →+* S) (u : J ⥤ I)
    (X : HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) (hX : PointwiseKFlat X.as) :
    IsIso ((extendReindexComparison g u).app X) := by
  have hJ : PointwiseKFlat
      ((((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj X).as :=
    pointwiseKFlat_reindex u X.as hX
  have : IsIso ((extendDiagramCounit J g).app
      ((((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj X)) :=
    extendDiagramCounit_isIso J g _ hJ
  dsimp only [extendReindexComparison, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

/-- Valuewise derived extension of scalars commutes canonically with diagram reindexing on the
derived category. -/
def extendDiagramReindex (g : R →+* S) (u : J ⥤ I) :
    extendDiagram I g ⋙
        ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory ≅
      ((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory ⋙
        extendDiagram J g :=
  haveI := extendDiagram_isLeftDerivedFunctor_postcomp I g
    ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory
  haveI := LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ))
    (fun X => PointwiseKFlat X.as) resolutions_reindex _
    (fun s hs hX hY => extendHomotopy_inverts_reindex g u s hs hX hY)
    Qh _ (extendReindexComparison g u) (extendReindexComparison_isIso g u)
  Functor.leftDerivedNatIso
    (extendDiagram I g ⋙
      ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory)
    (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory ⋙
      extendDiagram J g)
    ((Qh.associator (extendDiagram I g)
        ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory).inv ≫
      Functor.whiskerRight (extendDiagramCounit I g)
        ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory)
    (extendReindexComparison g u)
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) (Iso.refl _)

private theorem extendDiagramReindex_hom_app_Qh_counit (g : R →+* S) (u : J ⥤ I)
    (X : HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) :
    (extendDiagramReindex g u).hom.app (Qh.obj X) ≫
        (extendReindexComparison g u).app X =
      ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory.map
        ((extendDiagramCounit I g).app X) := by
  have := extendDiagram_isLeftDerivedFunctor_postcomp I g
    ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory
  have := LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ))
    (fun X => PointwiseKFlat X.as) resolutions_reindex _
    (fun s hs hX hY => extendHomotopy_inverts_reindex g u s hs hX hY)
    Qh _ (extendReindexComparison g u) (extendReindexComparison_isIso g u)
  have h := Functor.leftDerivedNatTrans_app
    (extendDiagram I g ⋙
      ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory)
    (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory ⋙
      extendDiagram J g)
    ((Qh.associator (extendDiagram I g)
        ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory).inv ≫
      Functor.whiskerRight (extendDiagramCounit I g)
        ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory)
    (extendReindexComparison g u)
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) (𝟙 _) X
  change (extendDiagramReindex g u).hom.app (Qh.obj X) ≫ (extendReindexComparison g u).app X = _ at h
  simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    NatTrans.id_app, Category.id_comp, Category.comp_id] at h
  exact h

/-- Compatibility of `extendDiagramReindex` with the counit of `extendDiagramAdj`. -/
theorem extendDiagramReindex_counit (g : R →+* S) (u : J ⥤ I)
    (Y : DerivedCategory (I ⥤ ModuleCat.{0} S)) :
    (extendDiagramReindex g u).inv.app
          ((valuewise (I := I) (ModuleCat.restrictScalars.{0,0,0} g)).obj Y) ≫
        ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory.map
          ((extendDiagramAdj I g).counit.app Y) =
      (extendDiagram J g).map
          ((valuewiseReindex (ModuleCat.restrictScalars.{0,0,0} g) u).hom.app Y) ≫
        (extendDiagramAdj J g).counit.app
          (((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory.obj Y) := by
  let pR := (Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u
  let pS := (Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u
  let RS := ModuleCat.restrictScalars.{0,0,0} g
  let K := Q.objPreimage Y
  let qK := (HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K
  let eY : Qh.obj qK ≅ Y := (quotientCompQhIso (I ⥤ ModuleCat.{0} S)).app K ≪≫ Q.objObjPreimageIso Y
  suffices hK :
      (extendDiagramReindex g u).inv.app ((valuewise (I := I) RS).obj (Qh.obj qK)) ≫
          pS.mapDerivedCategory.map ((extendDiagramAdj I g).counit.app (Qh.obj qK)) =
        (extendDiagram J g).map ((valuewiseReindex RS u).hom.app (Qh.obj qK)) ≫
          (extendDiagramAdj J g).counit.app (pS.mapDerivedCategory.obj (Qh.obj qK)) by
    apply (cancel_epi ((extendDiagram J g).map
      (pR.mapDerivedCategory.map ((valuewise (I := I) RS).map eY.hom)))).mp
    have h1 := (extendDiagramReindex g u).inv.naturality ((valuewise (I := I) RS).map eY.hom)
    have h2 := (extendDiagramAdj I g).counit.naturality eY.hom
    have h3 := (valuewiseReindex RS u).hom.naturality eY.hom
    have h4 := (extendDiagramAdj J g).counit.naturality (pS.mapDerivedCategory.map eY.hom)
    dsimp only [Functor.comp_map, Functor.id_map] at h1 h2 h3 h4
    rw [← Category.assoc, h1, Category.assoc, ← pS.mapDerivedCategory.map_comp, h2,
      pS.mapDerivedCategory.map_comp, ← Category.assoc, hK, Category.assoc, ← h4,
      ← Category.assoc ((extendDiagram J g).map _), ← (extendDiagram J g).map_comp, ← h3,
      (extendDiagram J g).map_comp, Category.assoc]
  let R_K := ((restrictValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let qR_K := (HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).obj R_K
  let K_J := (pS.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let qK_J := (HomotopyCategory.quotient (J ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K_J
  let R_K_J := ((restrictValues J g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K_J
  let cI : ((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj R_K ⟶ K :=
    { f := fun n =>
        { app := fun i => (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).counit.app ((K.X n).obj i)
          naturality := fun _ _ v =>
            (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).counit.naturality ((K.X n).map v) }
      comm' := fun n m _ => by
        apply NatTrans.ext
        funext i
        exact ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).counit.naturality
          ((K.d n m).app i)).symm }
  let cJ : ((extendValues J g).mapHomologicalComplex (ComplexShape.up ℤ)).obj R_K_J ⟶ K_J :=
    { f := fun n =>
        { app := fun j =>
            (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).counit.app ((K.X n).obj (u.obj j))
          naturality := fun _ _ v =>
            (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).counit.naturality
              ((K.X n).map (u.map v)) }
      comm' := fun n m _ => by
        apply NatTrans.ext
        funext j
        exact ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).counit.naturality
          ((K.d n m).app (u.obj j))).symm }
  let wR := (valuewiseReindexChainIso RS u).hom.app K
  have hAdjI := extendDiagramAdj_counit_Qh I g K cI (fun _ _ => rfl)
  have hAdjJ := extendDiagramAdj_counit_Qh J g K_J cJ (fun _ _ => rfl)
  have hVR := valuewiseReindex_hom_app_Qh RS u K wR (fun _ _ => rfl)
  have hReind := extendDiagramReindex_hom_app_Qh_counit g u qR_K
  have hReind_inv :
      (extendDiagramReindex g u).inv.app (Qh.obj qR_K) ≫
          pS.mapDerivedCategory.map ((extendDiagramCounit I g).app qR_K) =
        (extendReindexComparison g u).app qR_K := by
    rw [← hReind, Iso.inv_hom_id_app_assoc]
  have hnatE := (extendDiagramReindex g u).inv.naturality ((valuewiseFactorsh (I := I) RS).inv.app qK)
  dsimp only [Functor.comp_map] at hnatE
  have hnatC := (extendDiagramAdj J g).counit.naturality (pS.mapDerivedCategoryFactorsh.hom.app qK)
  dsimp only [Functor.comp_map, Functor.id_map] at hnatC
  have hnatCounitJ := (extendDiagramCounit J g).naturality
    ((HomotopyCategory.quotient (J ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).map wR)
  dsimp only [Functor.comp_map] at hnatCounitJ
  have hExtIso :
      ((extendHomotopyReindexIso g u).inv.app qR_K) ≫
          pS.mapDerivedCategory.map
            (Qh.map ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).map cI)) ≫
          pS.mapDerivedCategoryFactorsh.hom.app qK =
        Qh.map (((extendValues J g).mapHomotopyCategory (ComplexShape.up ℤ)).map
            ((HomotopyCategory.quotient (J ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).map wR)) ≫
          Qh.map ((HomotopyCategory.quotient (J ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).map cJ) := by
    have hnatF := pS.mapDerivedCategoryFactorsh.hom.naturality
      ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).map cI)
    dsimp only [Functor.comp_map] at hnatF
    have hcomp_inv :
        (extendHomotopyReindexIso g u).inv.app qR_K =
          Qh.map ((Functor.mapHomotopyCategoryCompIso
              (Iso.refl (pR ⋙ extendValues J g)) (ComplexShape.up ℤ)).hom.app qR_K) ≫
            Qh.map ((Functor.mapHomotopyCategoryCompIso
              (extendValuesReindexIso g u) (ComplexShape.up ℤ)).inv.app qR_K) ≫
            pS.mapDerivedCategoryFactorsh.inv.app
              (((extendValues I g).mapHomotopyCategory (ComplexShape.up ℤ)).obj qR_K) := by
      dsimp only [extendHomotopyReindexIso, extendHomotopy, Iso.trans_inv, Iso.symm_inv,
        NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
        Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app,
        Functor.whiskerRight_app]
      simp only [Category.id_comp, Category.comp_id, Qh.map_comp, Category.assoc]
      rfl
    erw [hcomp_inv, Category.assoc, Category.assoc, hnatF,
      ← Category.assoc (pS.mapDerivedCategoryFactorsh.inv.app _),
      Iso.inv_hom_id_app, Category.id_comp, ← Qh.map_comp, ← Qh.map_comp, ← Qh.map_comp]
    congr 1
    have hq_eq :
        ((Functor.mapHomotopyCategoryCompIso
            (Iso.refl (pR ⋙ extendValues J g)) (ComplexShape.up ℤ)).hom.app qR_K ≫
          (Functor.mapHomotopyCategoryCompIso
            (extendValuesReindexIso g u) (ComplexShape.up ℤ)).inv.app qR_K) ≫
          (pS.mapHomotopyCategory (ComplexShape.up ℤ)).map
            ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).map cI) =
        ((extendValues J g).mapHomotopyCategory (ComplexShape.up ℤ)).map
            ((HomotopyCategory.quotient (J ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).map wR) ≫
          (HomotopyCategory.quotient (J ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).map cJ := by
      have hc_chain :
          ((Functor.mapHomologicalComplexCompIso
              (Iso.refl (pR ⋙ extendValues J g)) (ComplexShape.up ℤ)).hom.app R_K ≫
            (Functor.mapHomologicalComplexCompIso
              (extendValuesReindexIso g u) (ComplexShape.up ℤ)).inv.app R_K) ≫
            (pS.mapHomologicalComplex (ComplexShape.up ℤ)).map cI =
          ((extendValues J g).mapHomologicalComplex (ComplexShape.up ℤ)).map wR ≫ cJ := by
        ext n : 1
        apply NatTrans.ext
        funext j
        change (𝟙 _ ≫ 𝟙 _) ≫
            (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).counit.app ((K.X n).obj (u.obj j)) =
          (ModuleCat.extendScalars.{0,0,0} g).map (𝟙 _) ≫
            (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).counit.app ((K.X n).obj (u.obj j))
        erw [(ModuleCat.extendScalars.{0,0,0} g).map_id]
        simp only [Category.id_comp]
      exact (congrArg (HomotopyCategory.quotient (J ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).map
        hc_chain)
    exact hq_eq
  apply (cancel_epi ((extendDiagram J g).map
    (pR.mapDerivedCategory.map ((valuewiseFactorsh (I := I) RS).inv.app qK)))).mp
  apply (cancel_mono (pS.mapDerivedCategoryFactorsh.hom.app qK)).mp
  have hstep1 :
      (extendDiagram J g).map (pR.mapDerivedCategory.map ((valuewiseFactorsh (I := I) RS).inv.app qK)) ≫
          ((extendDiagramReindex g u).inv.app ((valuewise (I := I) RS).obj (Qh.obj qK)) ≫
            pS.mapDerivedCategory.map ((extendDiagramAdj I g).counit.app (Qh.obj qK))) ≫
          pS.mapDerivedCategoryFactorsh.hom.app qK =
        (extendDiagramReindex g u).inv.app (Qh.obj qR_K) ≫
          pS.mapDerivedCategory.map
            ((extendDiagram I g).map ((valuewiseFactorsh (I := I) RS).inv.app qK) ≫
              (extendDiagramAdj I g).counit.app (Qh.obj qK)) ≫
          pS.mapDerivedCategoryFactorsh.hom.app qK := by
    simp only [Category.assoc, pS.mapDerivedCategory.map_comp]
    erw [← Category.assoc ((extendDiagram J g).map _), hnatE, Category.assoc]
    rfl
  have hstep2 :
      (extendDiagramReindex g u).inv.app (Qh.obj qR_K) ≫
          pS.mapDerivedCategory.map
            ((extendDiagram I g).map ((valuewiseFactorsh (I := I) RS).inv.app qK) ≫
              (extendDiagramAdj I g).counit.app (Qh.obj qK)) ≫
          pS.mapDerivedCategoryFactorsh.hom.app qK =
        (extendReindexComparison g u).app qR_K ≫
          pS.mapDerivedCategory.map
            (Qh.map ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).map cI)) ≫
          pS.mapDerivedCategoryFactorsh.hom.app qK := by
    erw [hAdjI, pS.mapDerivedCategory.map_comp, ← Category.assoc, ← Category.assoc,
      hReind_inv, Category.assoc]
  have hstep3 :
      (extendReindexComparison g u).app qR_K ≫
          pS.mapDerivedCategory.map
            (Qh.map ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).map cI)) ≫
          pS.mapDerivedCategoryFactorsh.hom.app qK =
        (extendDiagram J g).map (pR.mapDerivedCategoryFactorsh.hom.app qR_K) ≫
          (extendDiagramCounit J g).app ((pR.mapHomotopyCategory (ComplexShape.up ℤ)).obj qR_K) ≫
          Qh.map (((extendValues J g).mapHomotopyCategory (ComplexShape.up ℤ)).map
            ((HomotopyCategory.quotient (J ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).map wR)) ≫
          Qh.map ((HomotopyCategory.quotient (J ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).map cJ) := by
    have hER :
        (extendReindexComparison g u).app qR_K =
          (extendDiagram J g).map (pR.mapDerivedCategoryFactorsh.hom.app qR_K) ≫
            (extendDiagramCounit J g).app ((pR.mapHomotopyCategory (ComplexShape.up ℤ)).obj qR_K) ≫
            (extendHomotopyReindexIso g u).inv.app qR_K := by
      simp only [extendReindexComparison, NatTrans.comp_app, Functor.associator_hom_app,
        Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Category.id_comp]
      rfl
    rw [hER]
    simp only [Category.assoc]
    erw [hExtIso]
    rfl
  have hstep4 :
      (extendDiagram J g).map (pR.mapDerivedCategoryFactorsh.hom.app qR_K) ≫
          (extendDiagramCounit J g).app ((pR.mapHomotopyCategory (ComplexShape.up ℤ)).obj qR_K) ≫
          Qh.map (((extendValues J g).mapHomotopyCategory (ComplexShape.up ℤ)).map
            ((HomotopyCategory.quotient (J ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).map wR)) ≫
          Qh.map ((HomotopyCategory.quotient (J ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).map cJ) =
        (extendDiagram J g).map (pR.mapDerivedCategoryFactorsh.hom.app qR_K) ≫
          (extendDiagram J g).map
            (Qh.map ((HomotopyCategory.quotient (J ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).map wR)) ≫
          (extendDiagram J g).map ((valuewiseFactorsh (I := J) RS).inv.app qK_J) ≫
          (extendDiagramAdj J g).counit.app (Qh.obj qK_J) := by
    erw [← Category.assoc ((extendDiagramCounit J g).app _), ← hnatCounitJ, Category.assoc,
      ← hAdjJ]
    rfl
  have hstep5 :
      (extendDiagram J g).map (pR.mapDerivedCategoryFactorsh.hom.app qR_K) ≫
          (extendDiagram J g).map
            (Qh.map ((HomotopyCategory.quotient (J ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).map wR)) ≫
          (extendDiagram J g).map ((valuewiseFactorsh (I := J) RS).inv.app qK_J) ≫
          (extendDiagramAdj J g).counit.app (Qh.obj qK_J) =
        (extendDiagram J g).map (pR.mapDerivedCategory.map ((valuewiseFactorsh (I := I) RS).inv.app qK)) ≫
          ((extendDiagram J g).map ((valuewiseReindex RS u).hom.app (Qh.obj qK)) ≫
            (extendDiagramAdj J g).counit.app (pS.mapDerivedCategory.obj (Qh.obj qK))) ≫
          pS.mapDerivedCategoryFactorsh.hom.app qK := by
    rw [hVR]
    simp only [Functor.map_comp, Category.assoc]
    have hc_fh :
        (extendDiagram J g).map (pR.mapDerivedCategory.map ((valuewiseFactorsh (I := I) RS).inv.app qK)) ≫
            (extendDiagram J g).map
              (pR.mapDerivedCategory.map ((valuewiseFactorsh (I := I) RS).hom.app qK)) =
          𝟙 _ := by
      rw [← (extendDiagram J g).map_comp, ← pR.mapDerivedCategory.map_comp, Iso.inv_hom_id_app,
        pR.mapDerivedCategory.map_id, (extendDiagram J g).map_id]
    have hc_pS :
        (extendDiagram J g).map ((valuewise (I := J) RS).map (pS.mapDerivedCategoryFactorsh.inv.app qK)) ≫
            (extendDiagram J g).map ((valuewise (I := J) RS).map (pS.mapDerivedCategoryFactorsh.hom.app qK)) =
          𝟙 _ := by
      rw [← (extendDiagram J g).map_comp, ← (valuewise (I := J) RS).map_comp, Iso.inv_hom_id_app,
        (valuewise (I := J) RS).map_id, (extendDiagram J g).map_id]
    erw [← Category.assoc ((extendDiagram J g).map (pR.mapDerivedCategory.map _)), hc_fh,
      Category.id_comp, ← hnatC,
      ← Category.assoc ((extendDiagram J g).map ((valuewise (I := J) RS).map _)),
      hc_pS, Category.id_comp]
    rfl
  simpa only [Category.assoc] using hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))

/-- Taking the adjoint transpose along `extendDiagramAdj` commutes with `extendDiagramReindex`
and `valuewiseReindex`. -/
theorem extendDiagramReindex_homEquiv_symm (g : R →+* S) (u : J ⥤ I)
    {X : DerivedCategory (I ⥤ ModuleCat.{0} R)} {Y : DerivedCategory (I ⥤ ModuleCat.{0} S)}
    (f : X ⟶ (valuewise (I := I) (ModuleCat.restrictScalars.{0,0,0} g)).obj Y) :
    (extendDiagramReindex g u).inv.app X ≫
        ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory.map
          (((extendDiagramAdj I g).homEquiv X Y).symm f) =
      ((extendDiagramAdj J g).homEquiv
          (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory.obj X)
          (((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory.obj Y)).symm
        (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory.map f ≫
          (valuewiseReindex (ModuleCat.restrictScalars.{0,0,0} g) u).hom.app Y) := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Functor.map_comp,
    Category.assoc, ← extendDiagramReindex_counit g u Y, ← Category.assoc]
  have hnat := (extendDiagramReindex g u).inv.naturality f
  dsimp only [Functor.comp_map] at hnat
  rw [← Category.assoc, ← hnat, Category.assoc]

/-- Compatibility of `extendDiagramReindex` with the unit of `extendDiagramAdj`. -/
theorem extendDiagramReindex_unit (g : R →+* S) (u : J ⥤ I)
    (X : DerivedCategory (I ⥤ ModuleCat.{0} R)) :
    (extendDiagramAdj J g).unit.app
          (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory.obj X) ≫
        (valuewise (I := J) (ModuleCat.restrictScalars.{0,0,0} g)).map
          ((extendDiagramReindex g u).inv.app X) =
      ((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory.map
          ((extendDiagramAdj I g).unit.app X) ≫
        (valuewiseReindex (ModuleCat.restrictScalars.{0,0,0} g) u).hom.app
          ((extendDiagram I g).obj X) := by
  let pR := (Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u
  let pS := (Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u
  apply ((extendDiagramAdj J g).homEquiv (pR.mapDerivedCategory.obj X)
    (pS.mapDerivedCategory.obj ((extendDiagram I g).obj X))).symm.injective
  have hL :
      ((extendDiagramAdj J g).homEquiv (pR.mapDerivedCategory.obj X)
            (pS.mapDerivedCategory.obj ((extendDiagram I g).obj X))).symm
          ((extendDiagramAdj J g).unit.app (pR.mapDerivedCategory.obj X) ≫
            (valuewise (I := J) (ModuleCat.restrictScalars.{0,0,0} g)).map
              ((extendDiagramReindex g u).inv.app X)) =
        (extendDiagramReindex g u).inv.app X := by
    have hu := (extendDiagramAdj J g).homEquiv_unit (X := pR.mapDerivedCategory.obj X)
      (Y := pS.mapDerivedCategory.obj ((extendDiagram I g).obj X))
      ((extendDiagramReindex g u).inv.app X)
    rw [← hu]
    exact ((extendDiagramAdj J g).homEquiv _ _).symm_apply_apply _
  erw [hL, ← extendDiagramReindex_homEquiv_symm g u ((extendDiagramAdj I g).unit.app X)]
  have htri :
      ((extendDiagramAdj I g).homEquiv X ((extendDiagram I g).obj X)).symm
          ((extendDiagramAdj I g).unit.app X) =
        𝟙 ((extendDiagram I g).obj X) := by
    rw [Adjunction.homEquiv_counit]
    exact (extendDiagramAdj I g).left_triangle_components X
  erw [htri, pS.mapDerivedCategory.map_id, Category.comp_id]
  rfl

/-- Coherence of `extendDiagramComp` with `extendDiagramReindex` along composable ring
homomorphisms. -/
theorem extendDiagramComp_reindex (g₁ : R →+* S) (g₂ : S →+* T) (u : J ⥤ I)
    (X : DerivedCategory (I ⥤ ModuleCat.{0} R)) :
    (extendDiagramComp J g₁ g₂).hom.app
          (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory.obj X) ≫
        (extendDiagramReindex (g₂.comp g₁) u).inv.app X =
      (extendDiagram J g₂).map ((extendDiagramReindex g₁ u).inv.app X) ≫
        (extendDiagramReindex g₂ u).inv.app ((extendDiagram I g₁).obj X) ≫
        ((Functor.whiskeringLeft J I (ModuleCat.{0} T)).obj u).mapDerivedCategory.map
          ((extendDiagramComp I g₁ g₂).hom.app X) := by
  let pR := (Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u
  let pS := (Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u
  let pT := (Functor.whiskeringLeft J I (ModuleCat.{0} T)).obj u
  let r₁ := ModuleCat.restrictScalars.{0,0,0} g₁
  let r₂ := ModuleCat.restrictScalars.{0,0,0} g₂
  let r₁₂ := ModuleCat.restrictScalars.{0,0,0} (g₂.comp g₁)
  let adjI := ((extendDiagramAdj I g₁).comp (extendDiagramAdj I g₂)).ofNatIsoRight
    (valuewiseRestrictCompIso I g₁ g₂)
  let adjJ := ((extendDiagramAdj J g₁).comp (extendDiagramAdj J g₂)).ofNatIsoRight
    (valuewiseRestrictCompIso J g₁ g₂)
  have hcompI : extendDiagramComp I g₁ g₂ = Adjunction.leftAdjointUniq adjI
      (extendDiagramAdj I (g₂.comp g₁)) := extendDiagramComp_def I g₁ g₂
  have hcompJ : extendDiagramComp J g₁ g₂ = Adjunction.leftAdjointUniq adjJ
      (extendDiagramAdj J (g₂.comp g₁)) := extendDiagramComp_def J g₁ g₂
  apply (adjJ.homEquiv (pR.mapDerivedCategory.obj X)
    (pT.mapDerivedCategory.obj ((extendDiagram I (g₂.comp g₁)).obj X))).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have hLHS :
      adjJ.unit.app (pR.mapDerivedCategory.obj X) ≫
          (valuewise (I := J) r₁₂).map
            ((extendDiagramComp J g₁ g₂).hom.app (pR.mapDerivedCategory.obj X) ≫
              (extendDiagramReindex (g₂.comp g₁) u).inv.app X) =
        pR.mapDerivedCategory.map ((extendDiagramAdj I (g₂.comp g₁)).unit.app X) ≫
          (valuewiseReindex r₁₂ u).hom.app ((extendDiagram I (g₂.comp g₁)).obj X) := by
    rw [(valuewise (I := J) r₁₂).map_comp, ← Category.assoc, hcompJ,
      Adjunction.unit_leftAdjointUniq_hom_app, extendDiagramReindex_unit (g₂.comp g₁) u X]
  rw [hLHS]
  have hadjJ_unit :
      adjJ.unit.app (pR.mapDerivedCategory.obj X) =
        (extendDiagramAdj J g₁).unit.app (pR.mapDerivedCategory.obj X) ≫
          (valuewise (I := J) r₁).map
            ((extendDiagramAdj J g₂).unit.app
              ((extendDiagram J g₁).obj (pR.mapDerivedCategory.obj X))) ≫
          (valuewiseRestrictCompIso J g₁ g₂).hom.app
            ((extendDiagram J g₂).obj ((extendDiagram J g₁).obj (pR.mapDerivedCategory.obj X))) := by
    rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply,
      Adjunction.homEquiv_id, Adjunction.comp_unit_app, Category.assoc]
    rfl
  have hadjI_unit :
      adjI.unit.app X =
        (extendDiagramAdj I g₁).unit.app X ≫
          (valuewise (I := I) r₁).map ((extendDiagramAdj I g₂).unit.app ((extendDiagram I g₁).obj X)) ≫
          (valuewiseRestrictCompIso I g₁ g₂).hom.app
            ((extendDiagram I g₂).obj ((extendDiagram I g₁).obj X)) := by
    rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply,
      Adjunction.homEquiv_id, Adjunction.comp_unit_app, Category.assoc]
    rfl
  have hunitI_comp :
      adjI.unit.app X ≫ (valuewise (I := I) r₁₂).map ((extendDiagramComp I g₁ g₂).hom.app X) =
        (extendDiagramAdj I (g₂.comp g₁)).unit.app X := by
    rw [hcompI, Adjunction.unit_leftAdjointUniq_hom_app]
  rw [hadjJ_unit]
  simp only [Category.assoc]
  have hnatγJ := (valuewiseRestrictCompIso J g₁ g₂).hom.naturality
    ((extendDiagram J g₂).map ((extendDiagramReindex g₁ u).inv.app X) ≫
      (extendDiagramReindex g₂ u).inv.app ((extendDiagram I g₁).obj X) ≫
      pT.mapDerivedCategory.map ((extendDiagramComp I g₁ g₂).hom.app X))
  dsimp only [Functor.comp_map] at hnatγJ
  erw [← hnatγJ]
  have hinner :
      (extendDiagramAdj J g₂).unit.app ((extendDiagram J g₁).obj (pR.mapDerivedCategory.obj X)) ≫
          (valuewise (I := J) r₂).map
            ((extendDiagram J g₂).map ((extendDiagramReindex g₁ u).inv.app X) ≫
              (extendDiagramReindex g₂ u).inv.app ((extendDiagram I g₁).obj X) ≫
              pT.mapDerivedCategory.map ((extendDiagramComp I g₁ g₂).hom.app X)) =
        (extendDiagramReindex g₁ u).inv.app X ≫
          pS.mapDerivedCategory.map
            ((extendDiagramAdj I g₂).unit.app ((extendDiagram I g₁).obj X) ≫
              (valuewise (I := I) r₂).map ((extendDiagramComp I g₁ g₂).hom.app X)) ≫
          (valuewiseReindex r₂ u).hom.app ((extendDiagram I (g₂.comp g₁)).obj X) := by
    simp only [(valuewise (I := J) r₂).map_comp]
    have hnat_u2 := (extendDiagramAdj J g₂).unit.naturality ((extendDiagramReindex g₁ u).inv.app X)
    dsimp only [Functor.comp_map, Functor.id_map] at hnat_u2
    erw [← Category.assoc ((extendDiagramAdj J g₂).unit.app _), ← hnat_u2, Category.assoc,
      ← Category.assoc ((extendDiagramAdj J g₂).unit.app _),
      extendDiagramReindex_unit g₂ u ((extendDiagram I g₁).obj X), Category.assoc]
    have hnat_r2 := (valuewiseReindex r₂ u).hom.naturality ((extendDiagramComp I g₁ g₂).hom.app X)
    dsimp only [Functor.comp_map] at hnat_r2
    erw [← hnat_r2, ← Category.assoc, pS.mapDerivedCategory.map_comp, Category.assoc,
      Category.assoc]
  rw [← Category.assoc ((valuewise (I := J) r₁).map _), ← (valuewise (I := J) r₁).map_comp,
    hinner, (valuewise (I := J) r₁).map_comp, (valuewise (I := J) r₁).map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc ((extendDiagramAdj J g₁).unit.app _),
    extendDiagramReindex_unit g₁ u X, Category.assoc]
  have hnat_r1 := (valuewiseReindex r₁ u).hom.naturality
    ((extendDiagramAdj I g₂).unit.app ((extendDiagram I g₁).obj X) ≫
      (valuewise (I := I) r₂).map ((extendDiagramComp I g₁ g₂).hom.app X))
  dsimp only [Functor.comp_map] at hnat_r1
  erw [← Category.assoc ((valuewiseReindex r₁ u).hom.app _), ← hnat_r1, Category.assoc,
    ← valuewiseRestrictCompIso_reindex g₁ g₂ u ((extendDiagram I (g₂.comp g₁)).obj X)]
  have hnat_γI := (valuewiseRestrictCompIso I g₁ g₂).hom.naturality
    ((extendDiagramComp I g₁ g₂).hom.app X)
  dsimp only [Functor.comp_map] at hnat_γI
  rw [← Category.assoc (pR.mapDerivedCategory.map _), ← pR.mapDerivedCategory.map_comp,
    ← Category.assoc (pR.mapDerivedCategory.map _), ← pR.mapDerivedCategory.map_comp]
  congr 1
  apply congrArg pR.mapDerivedCategory.map
  rw [← hunitI_comp, hadjI_unit]
  simp only [Functor.map_comp, Category.assoc]
  erw [hnat_γI]
  rfl

/-- Inverse form of `extendDiagramComp_reindex`, matching the direction used in
`diagramRawToTaylorIso`. -/
theorem extendDiagramComp_inv_reindex (g₁ : R →+* S) (g₂ : S →+* T) (u : J ⥤ I)
    (X : DerivedCategory (I ⥤ ModuleCat.{0} R)) :
    ((Functor.whiskeringLeft J I (ModuleCat.{0} T)).obj u).mapDerivedCategory.map
          ((extendDiagramComp I g₁ g₂).inv.app X) ≫
        (extendDiagramReindex g₂ u).hom.app ((extendDiagram I g₁).obj X) ≫
        (extendDiagram J g₂).map ((extendDiagramReindex g₁ u).hom.app X) =
      (extendDiagramReindex (g₂.comp g₁) u).hom.app X ≫
        (extendDiagramComp J g₁ g₂).inv.app
          (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory.obj X) := by
  let pR := (Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u
  let pT := (Functor.whiskeringLeft J I (ModuleCat.{0} T)).obj u
  apply (cancel_epi ((extendDiagramReindex (g₂.comp g₁) u).inv.app X)).mp
  apply (cancel_epi ((extendDiagramComp J g₁ g₂).hom.app (pR.mapDerivedCategory.obj X))).mp
  rw [← Category.assoc, ← Category.assoc, extendDiagramComp_reindex g₁ g₂ u X]
  simp only [Category.assoc]
  erw [← pT.mapDerivedCategory.map_comp_assoc, Iso.hom_inv_id_app, pT.mapDerivedCategory.map_id,
    Category.id_comp, Iso.inv_hom_id_app_assoc, ← (extendDiagram J g₂).map_comp,
    Iso.inv_hom_id_app, (extendDiagram J g₂).map_id]
  erw [Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]
  rfl

/-- Component formula for `extendDiagramReindex` on a complex: followed by the comparison through
`extendDiagramCounit J g`, it is the reindexed counit of `extendDiagram I g`. -/
theorem extendDiagramReindex_hom_app_quotient_counit (g : R →+* S) (u : J ⥤ I)
    (K : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ) :
    (extendDiagramReindex g u).hom.app
        (Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).obj K)) ≫
      (extendDiagram J g).map (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj
          u).mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).obj K)) ≫
      (extendDiagramCounit J g).app ((HomotopyCategory.quotient _ _).obj
        ((((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) ≫
      ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategoryFactorsh.inv.app
        ((HomotopyCategory.quotient _ _).obj
          (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) =
    ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory.map
      ((extendDiagramCounit I g).app
        ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).obj K)) := by
  let qK := (HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).obj K
  have hq : (Functor.mapHomotopyCategoryCompIso
        (Iso.refl ((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u ⋙ extendValues J g))
        (ComplexShape.up ℤ)).hom.app qK ≫
      (Functor.mapHomotopyCategoryCompIso (extendValuesReindexIso g u)
        (ComplexShape.up ℤ)).inv.app qK = 𝟙 _ := by
    change (HomotopyCategory.quotient _ _).map _ ≫ (HomotopyCategory.quotient _ _).map _ = _
    rw [← Functor.map_comp]
    have hch : (Functor.mapHomologicalComplexCompIso
          (Iso.refl ((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u ⋙ extendValues J g))
          (ComplexShape.up ℤ)).hom.app K ≫
        (Functor.mapHomologicalComplexCompIso (extendValuesReindexIso g u)
          (ComplexShape.up ℤ)).inv.app K = 𝟙 _ := by
      ext n : 1
      apply NatTrans.ext
      funext j
      rfl
    rw [hch]
    exact (HomotopyCategory.quotient _ _).map_id _
  have hc : (extendReindexComparison g u).app qK =
      (extendDiagram J g).map (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj
          u).mapDerivedCategoryFactorsh.hom.app qK) ≫
        (extendDiagramCounit J g).app ((HomotopyCategory.quotient _ _).obj
          ((((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) ≫
        ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategoryFactorsh.inv.app
          ((HomotopyCategory.quotient _ _).obj
            (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
    dsimp only [extendReindexComparison, extendHomotopyReindexIso, extendHomotopy, Iso.trans_inv,
      Iso.symm_inv, NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app,
      Functor.whiskerRight_app]
    simp only [Category.id_comp, Category.comp_id]
    congr 2
    rw [hq]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  rw [← hc]
  exact extendDiagramReindex_hom_app_Qh_counit g u qK

private theorem extendHomotopyReindexIso_inv_app_quotient (g : R →+* S) (u : J ⥤ I)
    (P : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ) :
    (extendHomotopyReindexIso g u).inv.app
        ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).obj P) =
      ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategoryFactorsh.inv.app
        ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).obj
          (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) := by
  have h1 : (Functor.mapHomotopyCategoryCompIso (extendValuesReindexIso g u)
      (ComplexShape.up ℤ)).inv.app
        ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).obj P) = 𝟙 _ := by
    have h0 : (Functor.mapHomologicalComplexCompIso (extendValuesReindexIso g u)
        (ComplexShape.up ℤ)).inv.app P = 𝟙 _ := by
      ext n : 1
      apply NatTrans.ext
      funext j
      rfl
    change (HomotopyCategory.quotient _ _).map _ = _
    erw [h0, CategoryTheory.Functor.map_id]
    rfl
  dsimp only [extendHomotopyReindexIso]
  repeat erw [Iso.trans_inv]
  repeat erw [NatTrans.comp_app]
  simp only [Iso.symm_inv, Iso.trans_inv, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.comp_id]
  erw [h1]
  repeat erw [CategoryTheory.Functor.map_id]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  rfl

private theorem flatReindex_assembly {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X₀ X₁ X₂ X₃ : C} {Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : D}
    (a : F.obj X₁ ⟶ F.obj X₀) (b₁ : X₀ ⟶ X₁) (b₂ : X₁ ⟶ X₂) (b₃ : X₂ ⟶ X₃)
    (c : F.obj X₃ ⟶ Y₁) (d : Y₁ ⟶ Y₂) (e : Y₂ ⟶ Y₃) (f : Y₃ ⟶ Y₄) (g : Y₄ ⟶ Y₅)
    (h : Y₅ ⟶ Y₆) (i : Y₆ ⟶ F.obj X₂) (qj : Y₂ ⟶ Y₅) (qsj : Y₁ ⟶ Y₆)
    (hA : a ≫ F.map b₁ = 𝟙 _) (hB : e ≫ f ≫ g = qj) (hC : d ≫ qj ≫ h = qsj)
    (hD : F.map (b₂ ≫ b₃) ≫ c ≫ qsj ≫ i = F.map b₂) :
    F.map b₂ = (a ≫ F.map (b₁ ≫ b₂ ≫ b₃) ≫ c ≫ d ≫ e) ≫ f ≫ g ≫ h ≫ i := by
  have hB' : e ≫ f ≫ g ≫ h ≫ i = qj ≫ h ≫ i := by
    rw [← hB]
    simp only [Category.assoc]
  have hC' : d ≫ qj ≫ h ≫ i = qsj ≫ i := by
    rw [← hC]
    simp only [Category.assoc]
  calc F.map b₂ = 𝟙 _ ≫ F.map (b₂ ≫ b₃) ≫ c ≫ qsj ≫ i := by rw [hD, Category.id_comp]
    _ = (a ≫ F.map b₁) ≫ F.map (b₂ ≫ b₃) ≫ c ≫ d ≫ qj ≫ h ≫ i := by rw [hA, hC']
    _ = (a ≫ F.map (b₁ ≫ b₂ ≫ b₃) ≫ c ≫ d ≫ e) ≫ f ≫ g ≫ h ≫ i := by
      rw [F.map_comp b₁, ← hB']
      simp only [Category.assoc]

private theorem flatReindex_tail {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X₁ X₂ X₃ : C} {Y₁ Y₆ : D} (b₂ : X₁ ⟶ X₂) (b₃ : X₂ ⟶ X₃) (c : F.obj X₃ ⟶ Y₁)
    (qsj : Y₁ ⟶ Y₆) (i : Y₆ ⟶ F.obj X₂) (pfh : F.obj X₂ ⟶ Y₆)
    (hP : pfh = F.map b₃ ≫ c ≫ qsj) (hi : pfh ≫ i = 𝟙 _) :
    F.map (b₂ ≫ b₃) ≫ c ≫ qsj ≫ i = F.map b₂ := by
  rw [F.map_comp, Category.assoc, ← Category.assoc c, ← Category.assoc (F.map b₃), ← hP, hi,
    Category.comp_id]

private theorem flatReindex_inv {D : Type*} [Category* D] {Y₁ Y₂ Y₅ Y₆ : D}
    (d : Y₁ ⟶ Y₂) (fh : Y₂ ⟶ Y₁) (qj : Y₂ ⟶ Y₅) (h : Y₅ ⟶ Y₆) (qh : Y₆ ⟶ Y₁)
    (qsj : Y₁ ⟶ Y₆) (hfh : fh = qj ≫ h ≫ qh) (hd : d ≫ fh = 𝟙 _) (hq : qh ≫ qsj = 𝟙 _) :
    d ≫ qj ≫ h = qsj := by
  calc d ≫ qj ≫ h = (d ≫ qj ≫ h ≫ qh) ≫ qsj := by simp only [Category.assoc, hq, Category.comp_id]
    _ = qsj := by rw [← hfh, hd, Category.id_comp]

/-- Along a flat ring map, `extendDiagramReindex` on `Q.obj P` is computed by the flat
identifications `extendDiagramFlatIso` (additive characterization, task 2490). -/
theorem extendDiagramReindex_hom_app_Q_of_flat (g : R →+* S) (hg : g.Flat) (u : J ⥤ I)
    (P : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ) :
    (extendDiagramReindex g u).hom.app (Q.obj P) =
      ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory.map
          ((extendDiagramFlatIso I g hg).hom.app P) ≫
        ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategoryFactors.hom.app
          (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        (extendDiagramFlatIso J g hg).inv.app
          ((((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P) ≫
        (extendDiagram J g).map
          (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategoryFactors.inv.app
            P) := by
  let PR := (Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u
  let PS := (Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u
  let K := (HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).obj P
  let P' := (PR.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  let E := ((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  let qR := DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} R)
  let qRJ := DerivedCategory.quotientCompQhIso (J ⥤ ModuleCat.{0} R)
  let qSJ := DerivedCategory.quotientCompQhIso (J ⥤ ModuleCat.{0} S)
  let qS := DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} S)
  have hJc : IsIso ((extendDiagramCounit J g).app
      ((PR.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)) :=
    extendDiagramCounit_isIso_of_flat J g hg _
  have hcomp : IsIso ((extendReindexComparison g u).app K) := by
    dsimp only [extendReindexComparison, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    infer_instance
  have hnat := (extendDiagramReindex g u).hom.naturality (qR.hom.app P)
  have hc := extendDiagramReindex_hom_app_Qh_counit g u K
  -- the comparison on `K`
  have hcompK : (extendReindexComparison g u).app K =
      (extendDiagram J g).map (PR.mapDerivedCategoryFactorsh.hom.app K) ≫
        (extendDiagramCounit J g).app ((PR.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        PS.mapDerivedCategoryFactorsh.inv.app
          ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).obj E) := by
    rw [← extendHomotopyReindexIso_inv_app_quotient g u P]
    simp only [extendReindexComparison, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Category.id_comp]
    rfl
  -- the flat identifications
  have hfI := extendDiagramFlatIso_hom_app I g hg P
  have hfJ := extendDiagramFlatIso_hom_app J g hg P'
  have hPRh := PR.mapDerivedCategoryFactorsh_hom_app P
  have hPSh := PS.mapDerivedCategoryFactorsh_hom_app E
  have hmR : (PR.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app P = 𝟙 _ := rfl
  have hmI : ((extendValues I g).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app P =
    𝟙 _ := rfl
  have hmJ : ((extendValues J g).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app P' =
    𝟙 _ := rfl
  have hmS : (PS.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app E = 𝟙 _ := rfl
  erw [hmR, Qh.map_id, Category.comp_id] at hPRh
  erw [hmS, Qh.map_id, Category.comp_id] at hPSh
  erw [hmI, Qh.map_id, Category.id_comp] at hfI
  erw [hmJ, Qh.map_id, Category.id_comp] at hfJ
  -- reduce to the homotopy-category point `K`
  rw [← cancel_epi ((extendDiagram I g ⋙ PS.mapDerivedCategory).map (qR.hom.app P)), hnat,
    ← cancel_mono ((PR.mapDerivedCategory ⋙ extendDiagram J g).map (qR.inv.app P) ≫
      (extendReindexComparison g u).app K)]
  have hL : ((extendDiagramReindex g u).hom.app (Qh.obj K) ≫
      (PR.mapDerivedCategory ⋙ extendDiagram J g).map (qR.hom.app P)) ≫
      (PR.mapDerivedCategory ⋙ extendDiagram J g).map (qR.inv.app P) ≫
        (extendReindexComparison g u).app K =
      PS.mapDerivedCategory.map ((extendDiagramCounit I g).app K) := by
    rw [Category.assoc, ← Category.assoc ((PR.mapDerivedCategory ⋙ extendDiagram J g).map _),
      ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact hc
  erw [hL]
  rw [hcompK, hfI]
  have hd := flatReindex_inv ((extendDiagramFlatIso J g hg).inv.app P')
    ((extendDiagramFlatIso J g hg).hom.app P') _ _ _
    (qSJ.inv.app (((extendValues J g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P'))
    hfJ (Iso.inv_hom_id_app _ _) (Iso.hom_inv_id_app _ _)
  have hefg : (extendDiagram J g).map (PR.mapDerivedCategoryFactors.inv.app P) ≫
      (extendDiagram J g).map (PR.mapDerivedCategory.map (qR.inv.app P)) ≫
      (extendDiagram J g).map (PR.mapDerivedCategoryFactorsh.hom.app K) =
      (extendDiagram J g).map (qRJ.inv.app P') := by
    rw [hPRh, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
    rw [← PR.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]
  have hA : (extendDiagram I g ⋙ PS.mapDerivedCategory).map (qR.hom.app P) ≫
      PS.mapDerivedCategory.map ((extendDiagram I g).map (qR.inv.app P)) = 𝟙 _ := by
    rw [Functor.comp_map, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  have hD := flatReindex_tail PS.mapDerivedCategory ((extendDiagramCounit I g).app K)
    (qS.hom.app E) (PS.mapDerivedCategoryFactors.hom.app E) (qSJ.inv.app _)
    (PS.mapDerivedCategoryFactorsh.inv.app
      ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).obj E))
    (PS.mapDerivedCategoryFactorsh.hom.app
      ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).obj E))
    hPSh (Iso.hom_inv_id_app _ _)
  exact flatReindex_assembly PS.mapDerivedCategory _ _ _ _ _ _ _ _ _ _ _ _ _ hA hefg hd hD

end ReindexExtend

end CoherentChange

/-! ### Period change reindexing and diagram pullback maps -/

local notation "SmoothZ" => Affine.smoothRings.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "emb" => ComplexShape.embeddingUpNat
local notation "MH" => (ModuleCat Habiro : Type 1)

section Pullbacks

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance coherentNaturalNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance coherentNaturalComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "MP" => (ModuleCat (QBase.ring (QBase.period c)) : Type 2)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Valuewise completed period change
`periodChangeDiagram c` commutes canonically with diagram reindexing along `u : J ⥤ I`. -/
def periodChangeDiagramReindex {I J : Type} [SmallCategory I] [SmallCategory J] (u : J ⥤ I) :
    periodChangeDiagram c I ⋙ ((Functor.whiskeringLeft J I MP).obj u).mapDerivedCategory ≅
      ((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory ⋙ periodChangeDiagram c J :=
  Functor.isoWhiskerRight (eqToIso (periodChangeDiagram_eq c I)) _ ≪≫
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (extendDiagram I ((PB).comp taylor))
        (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (completeDiagram I W PJ)
            (valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) u) ≪≫
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (completeDiagramReindex W PJ u)
            (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)) ≪≫
          Functor.associator _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (extendDiagramReindex ((PB).comp taylor) u)
        (completeDiagram J W PJ ⋙ valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)) ≪≫
      Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (periodChangeDiagram_eq c J)).symm

/-- Valuewise Taylor period change (`extendDiagram PB ⋙ completeDiagram W PJ ⋙ valuewise ulift`)
commutes canonically with diagram reindexing along `u : J ⥤ I`. -/
def taylorPeriodChangeReindex {I J : Type} [SmallCategory I] [SmallCategory J] (u : J ⥤ I) :
    (extendDiagram I PB ⋙ completeDiagram I W PJ ⋙
          valuewise (I := I) (ModuleCat.uliftFunctor.{1,0} W)) ⋙
        ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategory ≅
      ((Functor.whiskeringLeft J I (ModuleCat.{0} Sh)).obj u).mapDerivedCategory ⋙
        (extendDiagram J PB ⋙ completeDiagram J W PJ ⋙
          valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (extendDiagram I PB)
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (completeDiagram I W PJ)
          (valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) u) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (completeDiagramReindex W PJ u)
          (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)) ≪≫
        Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (extendDiagramReindex PB u)
      (completeDiagram J W PJ ⋙ valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)) ≪≫
    Functor.associator _ _ _

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Canonical diagram pullback on raw uncompleted
Habiro diagrams induced by `u : J ⥤ I` and `φ : u ⋙ D ⟶ E`. -/
@[expose] def rawHabiroDiagramPull {I J : Type} [SmallCategory I] [SmallCategory J]
    (u : J ⥤ I) {D : I ⥤ SmoothZ} {E : J ⥤ SmoothZ} (φ : u ⋙ D ⟶ E) :
    ((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory.obj (rawHabiroDiagram D) ⟶
      rawHabiroDiagram E :=
  ((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategoryFactors.hom.app
      (collectQ.obj (D ⋙ rawHabiroComplexFunctor)) ≫
    Q.map (collectQ.map (Functor.whiskerRight φ rawHabiroComplexFunctor))

/-- Canonical diagram pullback on collected strict Taylor complexes induced by `u : J ⥤ I` and
`φ : u ⋙ D ⟶ E`. -/
@[expose] def rawTaylorDiagramPull {I J : Type} [SmallCategory I] [SmallCategory J]
    (u : J ⥤ I) {D : I ⥤ SmoothZ} {E : J ⥤ SmoothZ} (φ : u ⋙ D ⟶ E) :
    ((Functor.whiskeringLeft J I (ModuleCat.{0} Sh)).obj u).mapDerivedCategory.obj
        (rawTaylorDiagram D) ⟶
      rawTaylorDiagram E :=
  ((Functor.whiskeringLeft J I (ModuleCat.{0} Sh)).obj u).mapDerivedCategoryFactors.hom.app
      (collectQ.obj (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))) ≫
    Q.map (collectQ.map
      (Functor.whiskerRight φ (Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))))

/-- Canonical reindexing isomorphism for the coherent common Taylor diagram along `u : J ⥤ I`. -/
def taylorDiagramReindexIso {I J : Type} [PartialOrder I] [PartialOrder J]
    (u : J ⥤ I) (D : I ⥤ SmoothZ) :
    ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategory.obj
        (taylorDiagram c D) ≅
      taylorDiagram c (u ⋙ D) :=
  (taylorPeriodChangeReindex c u).app (rawTaylorDiagram D) ≪≫
    (extendDiagram J PB ⋙ completeDiagram J W PJ ⋙
      valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)).mapIso
      (((Functor.whiskeringLeft J I (ModuleCat.{0} Sh)).obj u).mapDerivedCategoryFactors.app
        (collectQ.obj (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))))

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Remark 16.16. Canonical diagram pullback
on coherent common Taylor diagrams induced by `u : J ⥤ I` and `φ : u ⋙ D ⟶ E`. -/
def taylorDiagramPull {I J : Type} [PartialOrder I] [PartialOrder J]
    (u : J ⥤ I) {D : I ⥤ SmoothZ} {E : J ⥤ SmoothZ} (φ : u ⋙ D ⟶ E) :
    ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategory.obj
        (taylorDiagram c D) ⟶
      taylorDiagram c E :=
  (taylorDiagramReindexIso c u D).hom ≫ (taylorDiagramFunctor c J).map φ

/-- Unfolding lemma for `taylorDiagramPull`. -/
theorem taylorDiagramPull_def {I J : Type} [PartialOrder I] [PartialOrder J]
    (u : J ⥤ I) {D : I ⥤ SmoothZ} {E : J ⥤ SmoothZ} (φ : u ⋙ D ⟶ E) :
    taylorDiagramPull c u φ =
      (taylorDiagramReindexIso c u D).hom ≫ (taylorDiagramFunctor c J).map φ := by
  rfl

/-- Factoring `taylorDiagramPull` through `taylorPeriodChangeReindex` and `rawTaylorDiagramPull`. -/
theorem taylorDiagramPull_eq {I J : Type} [PartialOrder I] [PartialOrder J]
    (u : J ⥤ I) {D : I ⥤ SmoothZ} {E : J ⥤ SmoothZ} (φ : u ⋙ D ⟶ E) :
    taylorDiagramPull c u φ =
      (taylorPeriodChangeReindex c u).hom.app (rawTaylorDiagram D) ≫
        (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)).map
          ((completeDiagram J W PJ).map
            ((extendDiagram J PB).map (rawTaylorDiagramPull u φ))) := by
  let F := extendDiagram J PB ⋙ completeDiagram J W PJ ⋙
    valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)
  change ((taylorPeriodChangeReindex c u).hom.app (rawTaylorDiagram D) ≫
        F.map (((Functor.whiskeringLeft J I (ModuleCat.{0} Sh)).obj
          u).mapDerivedCategoryFactors.hom.app
          (collectQ.obj (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))))) ≫
      F.map (Q.map (collectQ.map
        (Functor.whiskerRight φ (Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))))) =
    (taylorPeriodChangeReindex c u).hom.app (rawTaylorDiagram D) ≫
      F.map (((Functor.whiskeringLeft J I (ModuleCat.{0} Sh)).obj
            u).mapDerivedCategoryFactors.hom.app
            (collectQ.obj (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))) ≫
          Q.map (collectQ.map
            (Functor.whiskerRight φ (Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)))))
  rw [Category.assoc]
  exact congrArg (_ ≫ ·) (F.map_comp _ _).symm

/-- Component formula for `periodChangeDiagramReindex c u`: up to the defining identifications
`periodChangeDiagram_eq`, it is the composite of the reindexing isomorphisms of the three steps. -/
theorem periodChangeDiagramReindex_hom_app {I J : Type} [SmallCategory I] [SmallCategory J]
    (u : J ⥤ I) (X : DerivedCategory (I ⥤ MH)) :
    (periodChangeDiagramReindex c u).hom.app X =
      ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategory.map
          (eqToHom (congrArg (fun F => F.obj X) (periodChangeDiagram_eq c I))) ≫
        (valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) u).hom.app
          ((completeDiagram I W PJ).obj ((extendDiagram I ((PB).comp taylor)).obj X)) ≫
        (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)).map
          ((completeDiagramReindex W PJ u).hom.app ((extendDiagram I ((PB).comp taylor)).obj X)) ≫
        (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)).map
          ((completeDiagram J W PJ).map ((extendDiagramReindex ((PB).comp taylor) u).hom.app X)) ≫
        eqToHom (congrArg (fun F => F.obj
          (((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory.obj X))
          (periodChangeDiagram_eq c J).symm) := by
  let pW1 := (Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u
  have heq_I :
      ∀ (F₁ G₁ : DerivedCategory (I ⥤ MH) ⥤ DerivedCategory (I ⥤ MP)) (h : F₁ = G₁)
        (X : DerivedCategory (I ⥤ MH)),
        (Functor.isoWhiskerRight (eqToIso h) pW1.mapDerivedCategory).hom.app X =
          pW1.mapDerivedCategory.map (eqToHom (congrArg (fun H => H.obj X) h)) := by
    rintro F₁ _ rfl _
    rfl
  have heq_J :
      ∀ (F₁ G₁ : DerivedCategory (J ⥤ MH) ⥤ DerivedCategory (J ⥤ MP)) (h : F₁ = G₁)
        (X : DerivedCategory (I ⥤ MH)),
        (Functor.isoWhiskerLeft (((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory)
            (eqToIso h).symm).hom.app X =
          eqToHom (congrArg (fun H => H.obj
            (((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory.obj X)) h.symm) := by
    rintro F₁ _ rfl _
    rfl
  let iso1 := Functor.isoWhiskerRight (eqToIso (periodChangeDiagram_eq c I))
    pW1.mapDerivedCategory
  let mid := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (extendDiagram I ((PB).comp taylor))
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (completeDiagram I W PJ)
          (valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) u) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (completeDiagramReindex W PJ u)
          (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)) ≪≫
        Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (extendDiagramReindex ((PB).comp taylor) u)
      (completeDiagram J W PJ ⋙ valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)) ≪≫
    Functor.associator _ _ _
  let iso2 := Functor.isoWhiskerLeft
    (((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory)
    (eqToIso (periodChangeDiagram_eq c J)).symm
  change iso1.hom.app X ≫ mid.hom.app X ≫ iso2.hom.app X = _
  have h1 := heq_I (periodChangeDiagram c I) _ (periodChangeDiagram_eq c I) X
  have h2 := heq_J (periodChangeDiagram c J) _ (periodChangeDiagram_eq c J) X
  have hm : mid.hom.app X =
      (valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) u).hom.app
          ((completeDiagram I W PJ).obj ((extendDiagram I ((PB).comp taylor)).obj X)) ≫
        (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)).map
          ((completeDiagramReindex W PJ u).hom.app ((extendDiagram I ((PB).comp taylor)).obj X)) ≫
        (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)).map
          ((completeDiagram J W PJ).map ((extendDiagramReindex ((PB).comp taylor) u).hom.app X)) := by
    dsimp only [mid, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.comp_map]
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
  erw [h1, h2, hm]
  exact congrArg (fun t => _ ≫ t)
    ((Category.assoc _ _ _).trans (congrArg (fun t => _ ≫ t) (Category.assoc _ _ _)))

/-- Component formula for `taylorPeriodChangeReindex` (additive characterization, task 2490). -/
theorem taylorPeriodChangeReindex_hom_app {I J : Type} [SmallCategory I] [SmallCategory J]
    (u : J ⥤ I) (X : DerivedCategory (I ⥤ ModuleCat.{0} Sh)) :
    (taylorPeriodChangeReindex c u).hom.app X =
      (valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) u).hom.app
          ((completeDiagram I W PJ).obj ((extendDiagram I PB).obj X)) ≫
        (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)).map
          ((completeDiagramReindex W PJ u).hom.app ((extendDiagram I PB).obj X)) ≫
        (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)).map
          ((completeDiagram J W PJ).map ((extendDiagramReindex PB u).hom.app X)) := by
  simp only [taylorPeriodChangeReindex, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.symm_hom, Functor.comp_map, Category.id_comp, Category.comp_id, Category.assoc]

/-- Defining formula of `taylorDiagramReindexIso` (additive characterization, task 2490). -/
theorem taylorDiagramReindexIso_hom {I J : Type} [PartialOrder I] [PartialOrder J]
    (u : J ⥤ I) (D : I ⥤ SmoothZ) :
    (taylorDiagramReindexIso c u D).hom =
      (taylorPeriodChangeReindex c u).hom.app (rawTaylorDiagram D) ≫
        (extendDiagram J PB ⋙ completeDiagram J W PJ ⋙
          valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)).map
          (((Functor.whiskeringLeft J I (ModuleCat.{0} Sh)).obj u).mapDerivedCategoryFactors.hom.app
            (collectQ.obj (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)))) := by
  rfl

end Pullbacks

/-! ### Leg 2a: naturality of `diagramRawToTaylorIso` and `coherentRawToTaylorIso` -/

section Leg2a

local notation "res" => ModuleCat.restrictScalars taylor
local notation "resC" => Functor.mapHomologicalComplex (res) (ComplexShape.up ℕ)
local notation "Alt" => AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat Habiro)

private def collectWhiskerRes {I : Type} [SmallCategory I] (D : I ⥤ SmoothZ) :
    (((Functor.whiskeringRight I (ModuleCat.{0} Sh) (ModuleCat.{0} Habiro)).obj (res)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (collectQ.obj (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))) ≅
      collectQ.obj (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh) ⋙
        (res).mapHomologicalComplex (ComplexShape.up ℤ)) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (fun _ _ _ => by
    apply NatTrans.ext
    funext i
    simp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    rfl)

private def extendCommRes {I : Type} [SmallCategory I] (D : I ⥤ SmoothZ) :
    D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh) ⋙
        (res).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      D ⋙ Affine.cochains ⋙ resC ⋙ (emb).extendFunctor (ModuleCat.{0} Habiro) :=
  NatIso.ofComponents
    (fun i => (HomologicalComplex.mapHomologicalComplexExtendIso (res)
      (Affine.cochains.obj (D.obj i)) (emb)).symm)
    (fun {_ _} v => HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality (res) _
      (Affine.cochains.map (D.map v)) (emb))

/-- Naturality of `rawToTaylorRestricted` under reindexing `u : J ⥤ I` and `φ : u ⋙ D ⟶ E`. -/
theorem rawToTaylorRestricted_natural {I J : Type} [SmallCategory I] [SmallCategory J]
    (u : J ⥤ I) {D : I ⥤ SmoothZ} {E : J ⥤ SmoothZ} (φ : u ⋙ D ⟶ E) :
    ((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory.map (rawToTaylorRestricted D) ≫
        (valuewiseReindex (res) u).hom.app (rawTaylorDiagram D) ≫
        (valuewise (I := J) (res)).map (rawTaylorDiagramPull u φ) =
      rawHabiroDiagramPull u φ ≫ rawToTaylorRestricted E := by
  let pH := (Functor.whiskeringLeft J I MH).obj u
  let pSh := (Functor.whiskeringLeft J I (ModuleCat.{0} Sh)).obj u
  let F_D := D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)
  let F_E := E ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)
  let normD := Functor.whiskerLeft D
    (Functor.whiskerRight (Functor.whiskerLeft Affine.commonFunctor Hab.TaylorNatural.normalizedInclusion)
      ((emb).extendFunctor (ModuleCat.{0} Habiro)))
  let normE := Functor.whiskerLeft E
    (Functor.whiskerRight (Functor.whiskerLeft Affine.commonFunctor Hab.TaylorNatural.normalizedInclusion)
      ((emb).extendFunctor (ModuleCat.{0} Habiro)))
  let altD := Functor.whiskerLeft D
    (Functor.whiskerRight Hab.TaylorNatural.alternatingComparison
      ((emb).extendFunctor (ModuleCat.{0} Habiro)))
  let altE := Functor.whiskerLeft E
    (Functor.whiskerRight Hab.TaylorNatural.alternatingComparison
      ((emb).extendFunctor (ModuleCat.{0} Habiro)))
  have hnormE_iso : IsIso (Q.map (collectQ.map normE)) := by
    refine (collectQ_isIso_iff _).2 fun j => ?_
    exact (HomologicalComplex.quasiIso_extendMap_iff _ (emb)).2
      (Hab.TaylorNatural.quasiIso_normalizedInclusion (Affine.common (E.obj j)))
  let θE : (valuewise (I := J) (res)).obj (rawTaylorDiagram E) ⟶
      Q.obj (collectQ.obj (E ⋙ Hab.TaylorNatural.restrictedNerve ⋙ Alt ⋙
        (emb).extendFunctor (ModuleCat.{0} Habiro))) :=
    (valuewiseFactors (I := J) (res)).hom.app (collectQ.obj F_E) ≫
      Q.map (collectWhiskerRes E).hom ≫
      Q.map (collectQ.map (extendCommRes E).hom) ≫
      Q.map (collectQ.map normE)
  have h1_iso : IsIso (Q.map (collectWhiskerRes E).hom) := Q.map_isIso _
  have h2_iso : IsIso (Q.map (collectQ.map (extendCommRes E).hom)) := by
    have : IsIso (collectQ.map (extendCommRes E).hom) := collectQ.map_isIso _
    exact Q.map_isIso _
  have hθE_iso : IsIso θE :=
    IsIso.comp_isIso' ((valuewiseFactors (I := J) (res)).app _).isIso_hom
      (IsIso.comp_isIso' h1_iso (IsIso.comp_isIso' h2_iso hnormE_iso))
  apply (cancel_mono θE).mp
  have hfacE : rawToTaylorRestricted E ≫ θE = Q.map (collectQ.map altE) :=
    rawToTaylorRestricted_fac E (collectWhiskerRes E).hom (fun _ _ => rfl)
      (extendCommRes E).hom (fun _ => rfl)
  have hfacD :
      rawToTaylorRestricted D ≫
          (valuewiseFactors (I := I) (res)).hom.app (collectQ.obj F_D) ≫
          Q.map (collectWhiskerRes D).hom ≫
          Q.map (collectQ.map (extendCommRes D).hom) ≫
          Q.map (collectQ.map normD) =
        Q.map (collectQ.map altD) :=
    rawToTaylorRestricted_fac D (collectWhiskerRes D).hom (fun _ _ => rfl)
      (extendCommRes D).hom (fun _ => rfl)
  rw [Category.assoc (rawHabiroDiagramPull u φ), hfacE]
  let cRes := (valuewiseReindexChainIso (res) u).hom.app (collectQ.obj F_D)
  have hVR := valuewiseReindex_hom_app_Q (res) u (collectQ.obj F_D) cRes (fun _ _ => rfl)
  have hnat_vF := (valuewiseFactors (I := J) (res)).hom.naturality
    (collectQ.map (Functor.whiskerRight φ (Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))))
  dsimp only [Functor.comp_map] at hnat_vF
  have hmid :
      (valuewiseReindex (res) u).hom.app (Q.obj (collectQ.obj F_D)) ≫
          (valuewise (I := J) (res)).map (rawTaylorDiagramPull u φ) ≫ θE =
        pH.mapDerivedCategory.map ((valuewiseFactors (I := I) (res)).hom.app (collectQ.obj F_D)) ≫
          pH.mapDerivedCategoryFactors.hom.app _ ≫
          Q.map cRes ≫
          Q.map (((Functor.whiskeringRight J _ _).obj (res)).mapHomologicalComplex
              (ComplexShape.up ℤ) |>.map
            (collectQ.map (Functor.whiskerRight φ
              (Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))))) ≫
          Q.map (collectWhiskerRes E).hom ≫
          Q.map (collectQ.map (extendCommRes E).hom) ≫
          Q.map (collectQ.map normE) := by
    dsimp only [θE, rawTaylorDiagramPull]
    rw [hVR]
    erw [(valuewise (I := J) (res)).map_comp, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, ← (valuewise (I := J) (res)).map_comp_assoc,
      Iso.inv_hom_id_app, (valuewise (I := J) (res)).map_id, Category.id_comp,
      ← Category.assoc ((valuewise (I := J) (res)).map _), hnat_vF, Category.assoc,
      ← Category.assoc ((valuewiseFactors (I := J) (res)).inv.app _),
      Iso.inv_hom_id_app, Category.id_comp]
    rfl
  erw [Category.assoc, Category.assoc, hmid]
  have hchain_norm :
      cRes ≫
          (((Functor.whiskeringRight J _ _).obj (res)).mapHomologicalComplex
              (ComplexShape.up ℤ)).map
            (collectQ.map (Functor.whiskerRight φ
              (Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)))) ≫
          (collectWhiskerRes E).hom ≫
          collectQ.map (extendCommRes E).hom ≫
          collectQ.map normE =
        (pH.mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((collectWhiskerRes D).hom ≫ collectQ.map (extendCommRes D).hom ≫ collectQ.map normD) ≫
          collectQ.map (Functor.whiskerRight φ
            (Hab.TaylorNatural.restrictedNerve ⋙ Alt ⋙ (emb).extendFunctor (ModuleCat.{0} Habiro))) := by
    ext n : 1
    apply NatTrans.ext
    funext j
    have h1 := HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality (res) _
      (Affine.cochains.map (φ.app j)) (emb)
    have h1n := congrArg (fun τ => τ.f n) h1
    have h2 := Hab.TaylorNatural.normalizedInclusion.naturality (Affine.commonFunctor.map (φ.app j))
    have h2e := congrArg (fun τ => (HomologicalComplex.extendMap τ (emb)).f n) h2
    simp only [Functor.comp_map, HomologicalComplex.extendMap_comp, HomologicalComplex.comp_f] at h1n h2e
    change 𝟙 _ ≫ ((res).mapHomologicalComplex (ComplexShape.up ℤ) |>.map
        (HomologicalComplex.extendMap (Affine.cochains.map (φ.app j)) (emb))).f n ≫
        𝟙 _ ≫ ((HomologicalComplex.mapHomologicalComplexExtendIso (res)
          (Affine.cochains.obj (E.obj j)) (emb)).inv.f n) ≫
        (HomologicalComplex.extendMap
          (Hab.TaylorNatural.normalizedInclusion.app (Affine.common (E.obj j))) (emb)).f n =
      (𝟙 _ ≫ ((HomologicalComplex.mapHomologicalComplexExtendIso (res)
          (Affine.cochains.obj (D.obj (u.obj j))) (emb)).inv.f n) ≫
        (HomologicalComplex.extendMap
          (Hab.TaylorNatural.normalizedInclusion.app (Affine.common (D.obj (u.obj j)))) (emb)).f n) ≫
        (HomologicalComplex.extendMap
          ((Hab.TaylorNatural.restrictedNerve ⋙ Alt).map (φ.app j)) (emb)).f n
    simp only [Category.id_comp]
    erw [← Category.assoc _ ((HomologicalComplex.mapHomologicalComplexExtendIso (res)
      (Affine.cochains.obj (E.obj j)) (emb)).inv.f n), h1n, Category.assoc]
    exact (congrArg (_ ≫ ·) h2e).trans (Category.assoc _ _ _).symm
  have hQ_norm :
      Q.map cRes ≫
          Q.map ((((Functor.whiskeringRight J _ _).obj (res)).mapHomologicalComplex
              (ComplexShape.up ℤ)).map
            (collectQ.map (Functor.whiskerRight φ
              (Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))))) ≫
          Q.map (collectWhiskerRes E).hom ≫
          Q.map (collectQ.map (extendCommRes E).hom) ≫
          Q.map (collectQ.map normE) =
        Q.map ((pH.mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((collectWhiskerRes D).hom ≫ collectQ.map (extendCommRes D).hom ≫ collectQ.map normD)) ≫
          Q.map (collectQ.map (Functor.whiskerRight φ
            (Hab.TaylorNatural.restrictedNerve ⋙ Alt ⋙ (emb).extendFunctor (ModuleCat.{0} Habiro)))) := by
    erw [← Q.map_comp, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, hchain_norm, Q.map_comp]
    rfl
  rw [hQ_norm]
  have hnat_pH := pH.mapDerivedCategoryFactors.hom.naturality
    ((collectWhiskerRes D).hom ≫ collectQ.map (extendCommRes D).hom ≫ collectQ.map normD)
  dsimp only [Functor.comp_map] at hnat_pH
  erw [← Category.assoc (pH.mapDerivedCategoryFactors.hom.app _), ← hnat_pH]
  have hcombine :
      pH.mapDerivedCategory.map (rawToTaylorRestricted D) ≫
          pH.mapDerivedCategory.map ((valuewiseFactors (I := I) (res)).hom.app (collectQ.obj F_D)) ≫
          pH.mapDerivedCategory.map
            (Q.map ((collectWhiskerRes D).hom ≫ collectQ.map (extendCommRes D).hom ≫
              collectQ.map normD)) =
        pH.mapDerivedCategory.map (Q.map (collectQ.map altD)) := by
    have hq :
        Q.map ((collectWhiskerRes D).hom ≫ collectQ.map (extendCommRes D).hom ≫
            collectQ.map normD) =
          Q.map (collectWhiskerRes D).hom ≫ Q.map (collectQ.map (extendCommRes D).hom) ≫
            Q.map (collectQ.map normD) :=
      (Q.map_comp _ _).trans (congrArg (_ ≫ ·) (Q.map_comp _ _))
    rw [hq]
    exact (congrArg (_ ≫ ·) (pH.mapDerivedCategory.map_comp _ _).symm).trans
      ((pH.mapDerivedCategory.map_comp _ _).symm.trans
        (congrArg pH.mapDerivedCategory.map hfacD))
  erw [Category.assoc (pH.mapDerivedCategory.map (Q.map _)),
    ← Category.assoc (pH.mapDerivedCategory.map ((valuewiseFactors (I := I) (res)).hom.app _)),
    ← Category.assoc (pH.mapDerivedCategory.map (rawToTaylorRestricted D)), hcombine]
  have hnat_alt := pH.mapDerivedCategoryFactors.hom.naturality (collectQ.map altD)
  dsimp only [Functor.comp_map] at hnat_alt
  erw [Category.assoc, ← Category.assoc (pH.mapDerivedCategory.map (Q.map (collectQ.map altD))),
    hnat_alt, Category.assoc, ← Q.map_comp]
  have hchain_alt :
      (pH.mapHomologicalComplex (ComplexShape.up ℤ)).map (collectQ.map altD) ≫
          collectQ.map (Functor.whiskerRight φ
            (Hab.TaylorNatural.restrictedNerve ⋙ Alt ⋙ (emb).extendFunctor (ModuleCat.{0} Habiro))) =
        collectQ.map (Functor.whiskerRight φ rawHabiroComplexFunctor) ≫ collectQ.map altE := by
    ext n : 1
    apply NatTrans.ext
    funext j
    have ha := Hab.TaylorNatural.alternatingComparison.naturality (φ.app j)
    have hae := congrArg (fun τ => (HomologicalComplex.extendMap τ (emb)).f n) ha
    simp only [Functor.comp_map, HomologicalComplex.extendMap_comp, HomologicalComplex.comp_f] at hae
    exact hae.symm
  exact congrArg (pH.mapDerivedCategoryFactors.hom.app _ ≫ ·)
    ((congrArg Q.map hchain_alt).trans (Q.map_comp _ _))

/-- Naturality of `rawToTaylorTranspose` under reindexing `u : J ⥤ I` and `φ : u ⋙ D ⟶ E`. -/
theorem rawToTaylorTranspose_natural {I J : Type} [SmallCategory I] [SmallCategory J]
    (u : J ⥤ I) {D : I ⥤ SmoothZ} {E : J ⥤ SmoothZ} (φ : u ⋙ D ⟶ E) :
    ((Functor.whiskeringLeft J I (ModuleCat.{0} Sh)).obj u).mapDerivedCategory.map
          (rawToTaylorTranspose D) ≫
        rawTaylorDiagramPull u φ =
      (extendDiagramReindex taylor u).hom.app (rawHabiroDiagram D) ≫
        (extendDiagram J taylor).map (rawHabiroDiagramPull u φ) ≫
        rawToTaylorTranspose E := by
  apply (cancel_epi ((extendDiagramReindex taylor u).inv.app (rawHabiroDiagram D))).mp
  rw [Iso.inv_hom_id_app_assoc, rawToTaylorTranspose_def, rawToTaylorTranspose_def,
    ← Category.assoc, extendDiagramReindex_homEquiv_symm taylor u (rawToTaylorRestricted D),
    ← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_left_symm,
    Category.assoc]
  exact congrArg _ (rawToTaylorRestricted_natural u φ)

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance coherentLeg2aNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance coherentLeg2aComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "MP" => (ModuleCat (QBase.ring (QBase.period c)) : Type 2)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Remark 16.16. Naturality of
`diagramRawToTaylorIso` under any reindexing `u : J ⥤ I` and natural transformation
`φ : u ⋙ D ⟶ E` of diagrams of smooth `ℤ`-algebras. -/
theorem diagramRawToTaylorIso_natural {I J : Type} [SmallCategory I] [SmallCategory J]
    (u : J ⥤ I) {D : I ⥤ SmoothZ} {E : J ⥤ SmoothZ} (φ : u ⋙ D ⟶ E) :
    ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategory.map
          (diagramRawToTaylorIso c D).hom ≫
        (taylorPeriodChangeReindex c u).hom.app (rawTaylorDiagram D) ≫
        (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)).map
          ((completeDiagram J W PJ).map
            ((extendDiagram J PB).map (rawTaylorDiagramPull u φ))) =
      (periodChangeDiagramReindex c u).hom.app (rawHabiroDiagram D) ≫
        (periodChangeDiagram c J).map (rawHabiroDiagramPull u φ) ≫
        (diagramRawToTaylorIso c E).hom := by
  let pW0 := (Functor.whiskeringLeft J I (ModuleCat.{0} W)).obj u
  let pW1 := (Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u
  let UC_I := completeDiagram I W PJ ⋙ valuewise (I := I) (ModuleCat.uliftFunctor.{1,0} W)
  let UC_J := completeDiagram J W PJ ⋙ valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)
  let ucReindex : UC_I ⋙ pW1.mapDerivedCategory ≅ pW0.mapDerivedCategory ⋙ UC_J :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (completeDiagram I W PJ)
        (valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) u) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (completeDiagramReindex W PJ u)
        (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)) ≪≫
      Functor.associator _ _ _
  have hinner :
      pW0.mapDerivedCategory.map
            ((extendDiagramComp I taylor PB).inv.app (rawHabiroDiagram D) ≫
              (extendDiagram I PB).map (rawToTaylorTranspose D)) ≫
          (extendDiagramReindex PB u).hom.app (rawTaylorDiagram D) ≫
          (extendDiagram J PB).map (rawTaylorDiagramPull u φ) =
        (extendDiagramReindex ((PB).comp taylor) u).hom.app (rawHabiroDiagram D) ≫
          (extendDiagram J ((PB).comp taylor)).map (rawHabiroDiagramPull u φ) ≫
          (extendDiagramComp J taylor PB).inv.app (rawHabiroDiagram E) ≫
          (extendDiagram J PB).map (rawToTaylorTranspose E) := by
    rw [pW0.mapDerivedCategory.map_comp, Category.assoc]
    have hnatPB := (extendDiagramReindex PB u).hom.naturality (rawToTaylorTranspose D)
    dsimp only [Functor.comp_map] at hnatPB
    erw [← Category.assoc (pW0.mapDerivedCategory.map
      ((extendDiagram I PB).map (rawToTaylorTranspose D))), hnatPB, Category.assoc,
      ← (extendDiagram J PB).map_comp, rawToTaylorTranspose_natural u φ,
      (extendDiagram J PB).map_comp, (extendDiagram J PB).map_comp]
    have hcomp_step := extendDiagramComp_inv_reindex taylor PB u (rawHabiroDiagram D)
    have hcomp_step' :
        pW0.mapDerivedCategory.map
            ((extendDiagramComp I taylor PB).inv.app (rawHabiroDiagram D)) ≫
          (extendDiagramReindex PB u).hom.app ((extendDiagram I taylor).obj (rawHabiroDiagram D)) ≫
          (extendDiagram J PB).map ((extendDiagramReindex taylor u).hom.app (rawHabiroDiagram D)) ≫
          (extendDiagram J PB).map ((extendDiagram J taylor).map (rawHabiroDiagramPull u φ)) ≫
          (extendDiagram J PB).map (rawToTaylorTranspose E) =
        (extendDiagramReindex ((PB).comp taylor) u).hom.app (rawHabiroDiagram D) ≫
          (extendDiagramComp J taylor PB).inv.app
            (((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory.obj (rawHabiroDiagram D)) ≫
          (extendDiagram J PB).map ((extendDiagram J taylor).map (rawHabiroDiagramPull u φ)) ≫
          (extendDiagram J PB).map (rawToTaylorTranspose E) := by
      simpa only [Category.assoc] using congrArg
        (· ≫ (extendDiagram J PB).map ((extendDiagram J taylor).map (rawHabiroDiagramPull u φ)) ≫
          (extendDiagram J PB).map (rawToTaylorTranspose E)) hcomp_step
    erw [hcomp_step']
    have hnatComp := (extendDiagramComp J taylor PB).inv.naturality (rawHabiroDiagramPull u φ)
    dsimp only [Functor.comp_map] at hnatComp
    rw [← Category.assoc ((extendDiagramComp J taylor PB).inv.app _), ← hnatComp, Category.assoc]
  have hUC := congrArg UC_J.map hinner
  simp only [UC_J.map_comp] at hUC
  have hnatUC := ucReindex.hom.naturality
    ((extendDiagramComp I taylor PB).inv.app (rawHabiroDiagram D) ≫
      (extendDiagram I PB).map (rawToTaylorTranspose D))
  dsimp only [Functor.comp_map] at hnatUC
  have heq_I :
      ∀ (F₁ G₁ : DerivedCategory (I ⥤ MH) ⥤ DerivedCategory (I ⥤ MP)) (h : F₁ = G₁)
        (X : DerivedCategory (I ⥤ MH)),
        (Functor.isoWhiskerRight (eqToIso h) pW1.mapDerivedCategory).hom.app X =
          pW1.mapDerivedCategory.map (eqToHom (congrArg (fun H => H.obj X) h)) := by
    rintro F₁ _ rfl _
    rfl
  have heq_J :
      ∀ (F₁ G₁ : DerivedCategory (J ⥤ MH) ⥤ DerivedCategory (J ⥤ MP)) (h : F₁ = G₁)
        (X : DerivedCategory (I ⥤ MH)),
        (Functor.isoWhiskerLeft (((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory)
            (eqToIso h).symm).hom.app X =
          eqToHom (congrArg (fun H => H.obj
            (((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory.obj X)) h.symm) := by
    rintro F₁ _ rfl _
    rfl
  have hPC_reind :
      (periodChangeDiagramReindex c u).hom.app (rawHabiroDiagram D) =
        pW1.mapDerivedCategory.map
            (eqToHom (congrArg (fun F => F.obj (rawHabiroDiagram D))
              (periodChangeDiagram_eq c I))) ≫
          ucReindex.hom.app ((extendDiagram I ((PB).comp taylor)).obj (rawHabiroDiagram D)) ≫
          UC_J.map ((extendDiagramReindex ((PB).comp taylor) u).hom.app (rawHabiroDiagram D)) ≫
          eqToHom (congrArg (fun F => F.obj
            (((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory.obj (rawHabiroDiagram D)))
            (periodChangeDiagram_eq c J).symm) := by
    let iso1 := Functor.isoWhiskerRight (eqToIso (periodChangeDiagram_eq c I))
      pW1.mapDerivedCategory
    let mid := Functor.associator (extendDiagram I ((PB).comp taylor)) UC_I
        pW1.mapDerivedCategory ≪≫
      Functor.isoWhiskerLeft (extendDiagram I ((PB).comp taylor)) ucReindex ≪≫
      (Functor.associator (extendDiagram I ((PB).comp taylor)) pW0.mapDerivedCategory UC_J).symm ≪≫
      Functor.isoWhiskerRight (extendDiagramReindex ((PB).comp taylor) u) UC_J ≪≫
      Functor.associator (((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory)
        (extendDiagram J ((PB).comp taylor)) UC_J
    let iso2 := Functor.isoWhiskerLeft
      (((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory)
      (eqToIso (periodChangeDiagram_eq c J)).symm
    change iso1.hom.app (rawHabiroDiagram D) ≫
      mid.hom.app (rawHabiroDiagram D) ≫ iso2.hom.app (rawHabiroDiagram D) = _
    have h1 := heq_I (periodChangeDiagram c I) _ (periodChangeDiagram_eq c I) (rawHabiroDiagram D)
    have h2 := heq_J (periodChangeDiagram c J) _ (periodChangeDiagram_eq c J) (rawHabiroDiagram D)
    have hm : mid.hom.app (rawHabiroDiagram D) =
        ucReindex.hom.app ((extendDiagram I ((PB).comp taylor)).obj (rawHabiroDiagram D)) ≫
          UC_J.map ((extendDiagramReindex ((PB).comp taylor) u).hom.app (rawHabiroDiagram D)) := by
      dsimp only [mid, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
        Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.associator_hom_app,
        Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
      simp only [Category.id_comp, Category.comp_id]
    erw [h1, h2, hm, Category.assoc]
    rfl
  have hTay_reind :
      (taylorPeriodChangeReindex c u).hom.app (rawTaylorDiagram D) =
        ucReindex.hom.app ((extendDiagram I PB).obj (rawTaylorDiagram D)) ≫
          UC_J.map ((extendDiagramReindex PB u).hom.app (rawTaylorDiagram D)) := by
    unfold taylorPeriodChangeReindex
    dsimp only [ucReindex, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
    erw [Category.id_comp]
  have hnat_eqJ :
      eqToHom (congrArg (fun F => F.obj
          (((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory.obj (rawHabiroDiagram D)))
          (periodChangeDiagram_eq c J).symm) ≫
        (periodChangeDiagram c J).map (rawHabiroDiagramPull u φ) ≫
        eqToHom (congrArg (fun F => F.obj (rawHabiroDiagram E)) (periodChangeDiagram_eq c J)) =
      UC_J.map ((extendDiagram J ((PB).comp taylor)).map (rawHabiroDiagramPull u φ)) := by
    have aux : ∀ (F G : DerivedCategory (J ⥤ MH) ⥤ DerivedCategory (J ⥤ MP)) (h : F = G)
        {A B : DerivedCategory (J ⥤ MH)} (m : A ⟶ B),
        eqToHom (congrArg (fun H => H.obj A) h.symm) ≫ F.map m ≫
          eqToHom (congrArg (fun H => H.obj B) h) = G.map m := by
      rintro F _ rfl _ _ m
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact aux (periodChangeDiagram c J)
      (extendDiagram J ((PB).comp taylor) ⋙ UC_J) (periodChangeDiagram_eq c J)
      (rawHabiroDiagramPull u φ)
  have hRHS_eq :
      (periodChangeDiagramReindex c u).hom.app (rawHabiroDiagram D) ≫
          (periodChangeDiagram c J).map (rawHabiroDiagramPull u φ) ≫
          (diagramRawToTaylorIso c E).hom =
        pW1.mapDerivedCategory.map
            (eqToHom (congrArg (fun F => F.obj (rawHabiroDiagram D))
              (periodChangeDiagram_eq c I))) ≫
          ucReindex.hom.app ((extendDiagram I ((PB).comp taylor)).obj (rawHabiroDiagram D)) ≫
          UC_J.map ((extendDiagramReindex ((PB).comp taylor) u).hom.app (rawHabiroDiagram D)) ≫
          UC_J.map ((extendDiagram J ((PB).comp taylor)).map (rawHabiroDiagramPull u φ)) ≫
          UC_J.map ((extendDiagramComp J taylor PB).inv.app (rawHabiroDiagram E)) ≫
          UC_J.map ((extendDiagram J PB).map (rawToTaylorTranspose E)) := by
    have htail :
        eqToHom (congrArg (fun F => F.obj
            (((Functor.whiskeringLeft J I MH).obj u).mapDerivedCategory.obj (rawHabiroDiagram D)))
            (periodChangeDiagram_eq c J).symm) ≫
          (periodChangeDiagram c J).map (rawHabiroDiagramPull u φ) ≫
          eqToHom (congrArg (fun F => F.obj (rawHabiroDiagram E)) (periodChangeDiagram_eq c J)) ≫
          UC_J.map ((extendDiagramComp J taylor PB).inv.app (rawHabiroDiagram E)) ≫
          UC_J.map ((extendDiagram J PB).map (rawToTaylorTranspose E)) =
        UC_J.map ((extendDiagram J ((PB).comp taylor)).map (rawHabiroDiagramPull u φ)) ≫
          UC_J.map ((extendDiagramComp J taylor PB).inv.app (rawHabiroDiagram E)) ≫
          UC_J.map ((extendDiagram J PB).map (rawToTaylorTranspose E)) := by
      erw [← Category.assoc ((periodChangeDiagram c J).map _),
        ← Category.assoc (eqToHom _), hnat_eqJ]
    rw [diagramRawToTaylorIso_hom_def c E, hPC_reind]
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) htail)))))
  rw [hRHS_eq, diagramRawToTaylorIso_hom_def c D, hTay_reind]
  erw [pW1.mapDerivedCategory.map_comp, pW1.mapDerivedCategory.map_comp]
  simp only [Category.assoc]
  congr 1
  erw [← Category.assoc (pW1.mapDerivedCategory.map _), ← pW1.mapDerivedCategory.map_comp,
    ← UC_I.map_comp, ← Category.assoc (pW1.mapDerivedCategory.map (UC_I.map _)), hnatUC,
    Category.assoc]
  exact congrArg (ucReindex.hom.app _ ≫ ·) hUC

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Remark 16.16. Leg 2a: refinement
naturality of `coherentRawToTaylorIso` for any monotone `u : J ⥤ I` and `φ : u ⋙ D ⟶ E`. -/
theorem coherentRawToTaylorIso_natural {I J : Type} [PartialOrder I] [PartialOrder J]
    (u : J ⥤ I) {D : I ⥤ SmoothZ} {E : J ⥤ SmoothZ} (φ : u ⋙ D ⟶ E) :
    ((Functor.whiskeringLeft J I MP).obj u).mapDerivedCategory.map
          (diagramRawToTaylorIso c D).hom ≫
        taylorDiagramPull c u φ =
      (periodChangeDiagramReindex c u).hom.app (rawHabiroDiagram D) ≫
        (periodChangeDiagram c J).map (rawHabiroDiagramPull u φ) ≫
        (diagramRawToTaylorIso c E).hom := by
  rw [taylorDiagramPull_eq c u φ]
  exact diagramRawToTaylorIso_natural c u φ

end Leg2a

/-! ### Leg 2b and main theorem: refinement naturality of `coherentHabiroToTaylorIso_taylorDiagram` -/

section Leg2bAndMain

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance coherentMainNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance coherentMainComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "MP" => (ModuleCat (QBase.ring (QBase.period c)) : Type 2)

/-- Strict Habiro-level resolution pullback induced by `resolvedPull coverModel f r`
on the derived category of diagrams over `V.intersections`. -/
@[expose] def resolvedHabiroDiagramPull {X Y : SmSch} (f : X ⟶ Y)
    {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj} (r : Refinement V U f.hom) :
    ((Functor.whiskeringLeft V.intersections U.intersections MH).obj r.reindex).mapDerivedCategory.obj
        (Q.obj (collectQ.obj (resolved coverModel Y U))) ⟶
      Q.obj (collectQ.obj (resolved coverModel X V)) :=
  ((Functor.whiskeringLeft V.intersections U.intersections MH).obj
      r.reindex).mapDerivedCategoryFactors.hom.app (collectQ.obj (resolved coverModel Y U)) ≫
    Q.map (collectQ.map (resolvedPull coverModel f r))

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Canonical refinement pullback on the coherent
period diagram `periodDiagramCoherent c`, defined from `periodChangeDiagramReindex c r.reindex`
and `resolvedPull coverModel f r`. -/
def resolvedPeriodDiagramPull {X Y : SmSch} (f : X ⟶ Y)
    {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj} (r : Refinement V U f.hom) :
    ((Functor.whiskeringLeft V.intersections U.intersections MP).obj r.reindex).mapDerivedCategory.obj
        (periodDiagramCoherent c Y U) ⟶
      periodDiagramCoherent c X V :=
  ((Functor.whiskeringLeft V.intersections U.intersections MP).obj r.reindex).mapDerivedCategory.map
      (eqToHom (periodDiagramCoherent_eq c Y U)) ≫
    (periodChangeDiagramReindex c r.reindex).hom.app
      (Q.obj (collectQ.obj (resolved coverModel Y U))) ≫
    (periodChangeDiagram c V.intersections).map (resolvedHabiroDiagramPull f r) ≫
    eqToHom (periodDiagramCoherent_eq c X V).symm

/-- Unfolding lemma for `resolvedPeriodDiagramPull`. -/
theorem resolvedPeriodDiagramPull_def {X Y : SmSch} (f : X ⟶ Y)
    {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj} (r : Refinement V U f.hom) :
    resolvedPeriodDiagramPull c f r =
      ((Functor.whiskeringLeft V.intersections U.intersections MP).obj
          r.reindex).mapDerivedCategory.map (eqToHom (periodDiagramCoherent_eq c Y U)) ≫
        (periodChangeDiagramReindex c r.reindex).hom.app
          (Q.obj (collectQ.obj (resolved coverModel Y U))) ≫
        (periodChangeDiagram c V.intersections).map (resolvedHabiroDiagramPull f r) ≫
        eqToHom (periodDiagramCoherent_eq c X V).symm := by
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Leg 2b: refinement naturality of
`coherentRawToResolvedIso` via strict naturality of `completionsUnit` and
`resolvedPull_unit`. -/
theorem coherentRawToResolvedIso_natural {X Y : SmSch} (f : X ⟶ Y)
    {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj} (r : Refinement V U f.hom) :
    ((Functor.whiskeringLeft V.intersections U.intersections MP).obj
          r.reindex).mapDerivedCategory.map (coherentRawToResolvedIso c Y U).hom ≫
        resolvedPeriodDiagramPull c f r =
      (periodChangeDiagramReindex c r.reindex).hom.app (coherentRawDiagram Y U) ≫
        (periodChangeDiagram c V.intersections).map
          (rawHabiroDiagramPull r.reindex (r.ringMap f)) ≫
        (coherentRawToResolvedIso c X V).hom := by
  let pH := (Functor.whiskeringLeft V.intersections U.intersections MH).obj r.reindex
  let pP := (Functor.whiskeringLeft V.intersections U.intersections MP).obj r.reindex
  have hHab :
      pH.mapDerivedCategory.map
            (rawToCompletedHabiroMap (FiniteAffines.rings Y U) ≫
              Q.map (collectQ.map (CoverDiagram.unit coverModel Y U))) ≫
          resolvedHabiroDiagramPull f r =
        rawHabiroDiagramPull r.reindex (r.ringMap f) ≫
          rawToCompletedHabiroMap (FiniteAffines.rings X V) ≫
          Q.map (collectQ.map (CoverDiagram.unit coverModel X V)) := by
    let αY := Functor.whiskerLeft (FiniteAffines.rings Y U ⋙ rawHabiroComplexFunctor)
      Scholze.RelativeSheafBridge.completionsUnit ≫ CoverDiagram.unit coverModel Y U
    let αX := Functor.whiskerLeft (FiniteAffines.rings X V ⋙ rawHabiroComplexFunctor)
      Scholze.RelativeSheafBridge.completionsUnit ≫ CoverDiagram.unit coverModel X V
    have hL :
        rawToCompletedHabiroMap (FiniteAffines.rings Y U) ≫
            Q.map (collectQ.map (CoverDiagram.unit coverModel Y U)) =
          Q.map (collectQ.map αY) := by
      unfold rawToCompletedHabiroMap
      erw [← Q.map_comp, ← collectQ.map_comp]
      rfl
    have hR :
        rawToCompletedHabiroMap (FiniteAffines.rings X V) ≫
            Q.map (collectQ.map (CoverDiagram.unit coverModel X V)) =
          Q.map (collectQ.map αX) := by
      unfold rawToCompletedHabiroMap
      erw [← Q.map_comp, ← collectQ.map_comp]
      rfl
    rw [hL, hR]
    dsimp only [resolvedHabiroDiagramPull, rawHabiroDiagramPull]
    have hnat := pH.mapDerivedCategoryFactors.hom.naturality (collectQ.map αY)
    dsimp only [Functor.comp_map] at hnat
    erw [← Category.assoc, hnat, Category.assoc, Category.assoc, ← Q.map_comp, ← Q.map_comp]
    congr 2
    ext n : 1
    apply NatTrans.ext
    funext i
    have hcomp1 := Scholze.RelativeSheafBridge.completionsUnit.naturality
      (rawHabiroComplexFunctor.map ((r.ringMap f).app i))
    dsimp only [Functor.id_map] at hcomp1
    have hcomp2 := resolvedPull_unit coverModel f r i
    have hchain :
        (Scholze.RelativeSheafBridge.completionsUnit.app
            (rawHabiroComplexFunctor.obj ((FiniteAffines.rings Y U).obj (r.reindex.obj i))) ≫
          (CoverDiagram.unit coverModel Y U).app (r.reindex.obj i)) ≫
          (resolvedPull coverModel f r).app i =
        rawHabiroComplexFunctor.map ((r.ringMap f).app i) ≫
          (Scholze.RelativeSheafBridge.completionsUnit.app
            (rawHabiroComplexFunctor.obj ((FiniteAffines.rings X V).obj i)) ≫
          (CoverDiagram.unit coverModel X V).app i) := by
      erw [Category.assoc, hcomp2, ← Category.assoc]
      exact (congrArg (· ≫ (CoverDiagram.unit coverModel X V).app i) hcomp1.symm).trans
        (Category.assoc _ _ _)
    exact congrArg (fun τ => τ.f n) hchain
  rw [coherentRawToResolvedIso_hom_def c Y U, coherentRawToResolvedIso_hom_def c X V]
  dsimp only [resolvedPeriodDiagramPull]
  erw [pP.mapDerivedCategory.map_comp, pP.mapDerivedCategory.map_comp]
  simp only [Category.assoc]
  erw [← Category.assoc (pP.mapDerivedCategory.map (eqToHom (periodDiagramCoherent_eq c Y U).symm)),
    ← pP.mapDerivedCategory.map_comp, eqToHom_trans, eqToHom_refl, pP.mapDerivedCategory.map_id,
    Category.id_comp]
  have hnat := (periodChangeDiagramReindex c r.reindex).hom.naturality
    (rawToCompletedHabiroMap (FiniteAffines.rings Y U) ≫
      Q.map (collectQ.map (CoverDiagram.unit coverModel Y U)))
  dsimp only [Functor.comp_map] at hnat
  have hLHS_collapse :
      pP.mapDerivedCategory.map
            ((periodChangeDiagram c U.intersections).map
              (rawToCompletedHabiroMap (FiniteAffines.rings Y U))) ≫
          pP.mapDerivedCategory.map
            ((periodChangeDiagram c U.intersections).map
              (Q.map (collectQ.map (CoverDiagram.unit coverModel Y U)))) ≫
          (periodChangeDiagramReindex c r.reindex).hom.app
            (Q.obj (collectQ.obj (resolved coverModel Y U))) =
        (periodChangeDiagramReindex c r.reindex).hom.app (coherentRawDiagram Y U) ≫
          (periodChangeDiagram c V.intersections).map
            (pH.mapDerivedCategory.map
              (rawToCompletedHabiroMap (FiniteAffines.rings Y U) ≫
                Q.map (collectQ.map (CoverDiagram.unit coverModel Y U)))) := by
    erw [← pP.mapDerivedCategory.map_comp_assoc,
      ← (periodChangeDiagram c U.intersections).map_comp]
    exact hnat
  have hLHS_post := congrArg (· ≫
      (periodChangeDiagram c V.intersections).map (resolvedHabiroDiagramPull f r) ≫
      eqToHom (periodDiagramCoherent_eq c X V).symm) hLHS_collapse
  simp only [Category.assoc] at hLHS_post ⊢
  erw [hLHS_post]
  have hmapHab :
      (periodChangeDiagram c V.intersections).map
            (pH.mapDerivedCategory.map
              (rawToCompletedHabiroMap (FiniteAffines.rings Y U) ≫
                Q.map (collectQ.map (CoverDiagram.unit coverModel Y U)))) ≫
          (periodChangeDiagram c V.intersections).map (resolvedHabiroDiagramPull f r) =
        (periodChangeDiagram c V.intersections).map
            (rawHabiroDiagramPull r.reindex (r.ringMap f)) ≫
          (periodChangeDiagram c V.intersections).map
            (rawToCompletedHabiroMap (FiniteAffines.rings X V)) ≫
          (periodChangeDiagram c V.intersections).map
            (Q.map (collectQ.map (CoverDiagram.unit coverModel X V))) :=
    ((periodChangeDiagram c V.intersections).map_comp _ _).symm.trans
      ((congrArg (periodChangeDiagram c V.intersections).map hHab).trans
        (((periodChangeDiagram c V.intersections).map_comp _ _).trans
          (congrArg (_ ≫ ·) ((periodChangeDiagram c V.intersections).map_comp _ _))))
  have hmapHab' := congrArg (fun x =>
      (periodChangeDiagramReindex c r.reindex).hom.app (coherentRawDiagram Y U) ≫
        x ≫ eqToHom (periodDiagramCoherent_eq c X V).symm) hmapHab
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      (hmapHab'.trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Remark 16.16. Main theorem (Arrow 2
refinement naturality): `coherentHabiroToTaylorIso_taylorDiagram` intertwines
`resolvedPeriodDiagramPull` with `taylorDiagramPull` for every refinement `r` of finite affine
covers over a morphism `f : X ⟶ Y` of smooth schemes. -/
theorem coherentHabiroToTaylorIso_taylorDiagram_natural {X Y : SmSch} (f : X ⟶ Y)
    {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj} (r : Refinement V U f.hom) :
    ((Functor.whiskeringLeft V.intersections U.intersections MP).obj
          r.reindex).mapDerivedCategory.map
        (coherentHabiroToTaylorIso_taylorDiagram c Y U).hom ≫
        taylorDiagramPull c r.reindex (r.ringMap f) =
      resolvedPeriodDiagramPull c f r ≫
        (coherentHabiroToTaylorIso_taylorDiagram c X V).hom := by
  let pP := (Functor.whiskeringLeft V.intersections U.intersections MP).obj r.reindex
  have h2b := coherentRawToResolvedIso_natural c f r
  have h2b_inv :
      pP.mapDerivedCategory.map (coherentRawToResolvedIso c Y U).inv ≫
          (periodChangeDiagramReindex c r.reindex).hom.app (coherentRawDiagram Y U) ≫
          (periodChangeDiagram c V.intersections).map
            (rawHabiroDiagramPull r.reindex (r.ringMap f)) =
        resolvedPeriodDiagramPull c f r ≫ (coherentRawToResolvedIso c X V).inv :=
    (Iso.inv_comp_eq (pP.mapDerivedCategory.mapIso (coherentRawToResolvedIso c Y U))).mpr
      (((Iso.eq_comp_inv (coherentRawToResolvedIso c X V)).mpr
        ((Category.assoc _ _ _).trans h2b.symm)).trans (Category.assoc _ _ _))
  have h2a := coherentRawToTaylorIso_natural c r.reindex (r.ringMap f)
  have hhomY :
      (coherentHabiroToTaylorIso_taylorDiagram c Y U).hom =
        (coherentRawToResolvedIso c Y U).inv ≫
          (diagramRawToTaylorIso c (FiniteAffines.rings Y U)).hom := by
    rw [coherentHabiroToTaylorIso_taylorDiagram_def c Y U,
      coherentHabiroToTaylorIso_def c Y U, coherentRawToTaylorIso_def c Y U]
    change ((coherentRawToResolvedIso c Y U).inv ≫
        (diagramRawToTaylorIso c (FiniteAffines.rings Y U)).hom) ≫ 𝟙 _ = _
    exact Category.comp_id _
  have hhomX :
      (coherentHabiroToTaylorIso_taylorDiagram c X V).hom =
        (coherentRawToResolvedIso c X V).inv ≫
          (diagramRawToTaylorIso c (FiniteAffines.rings X V)).hom := by
    rw [coherentHabiroToTaylorIso_taylorDiagram_def c X V,
      coherentHabiroToTaylorIso_def c X V, coherentRawToTaylorIso_def c X V]
    change ((coherentRawToResolvedIso c X V).inv ≫
        (diagramRawToTaylorIso c (FiniteAffines.rings X V)).hom) ≫ 𝟙 _ = _
    exact Category.comp_id _
  erw [hhomY, hhomX, Functor.map_comp, Category.assoc, h2a,
    ← Category.assoc ((periodChangeDiagramReindex c r.reindex).hom.app _),
    ← Category.assoc (pP.mapDerivedCategory.map (coherentRawToResolvedIso c Y U).inv),
    h2b_inv, Category.assoc]
  rfl

end Leg2bAndMain

end Masullo.Foundations.PrismaticSite
