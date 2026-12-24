module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Commute
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Complete
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentHabiroToTaylor_Natural

/-!
# Reindexing compatibility of the three coefficient-change steps with Roos derived limits

Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104.

For a monotone functor `u : J ⥤ I` between finite posets, restriction of diagrams along `u`
commutes with each of the three valuewise coefficient-change functors of
`CoherentPeriodChangeLimit`, by the isomorphisms `CoherentChange.valuewiseReindex`,
`CoherentChange.completeDiagramReindex` and `CoherentChange.extendDiagramReindex` of
`CoherentHabiroToTaylor_Natural`. The commutation isomorphisms of each step with the Roos derived
limit (`valuewise_rlim_iso`, `completeDiagram_rlim_iso`, `extendDiagram_rlim_iso`) are natural for
the reindexing maps `roosDerivedLimitPull u`, up to these isomorphisms
(`valuewise_rlim_iso_pull`, `completeDiagram_rlim_iso_pull`, `extendDiagram_rlim_iso_pull`).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.RoosLimit

open CategoryTheory Limits DerivedCategory CoherentChange
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

section ExactReindex

universe v₁ v₂

variable {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂]
  (G : ModuleCat.{v₁} A₁ ⥤ ModuleCat.{v₂} A₂)
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {I J : Type} [PartialOrder I] [PartialOrder J] (u : J ⥤ I)

/-- Characterizing equation of `valuewise_rlim_iso` on a complex of diagrams: it is the strict
commutation `roosNormTotalCommAdditive` of `G` with the Roos total complex. -/
theorem valuewise_rlim_iso_hom_app_Q [Finite I] (K : CochainComplex (I ⥤ ModuleCat.{v₁} A₁) ℤ) :
    (valuewise_rlim_iso G I).hom.app (DerivedCategory.Q.obj K) =
      G.mapDerivedCategory.map ((roosDerivedLimitQ (A := A₁) I).hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((roosNormTotal (A := A₁) I).obj K) ≫
        DerivedCategory.Q.map ((roosNormTotalCommAdditive G I).hom.app K) ≫
        (roosDerivedLimitQ (A := A₂) I).inv.app
          ((((Functor.whiskeringRight I _ _).obj G).mapHomologicalComplex (.up ℤ)).obj K) ≫
        (roosDerivedLimit (A := A₂) I).map ((valuewiseFactors (I := I) G).inv.app K) := by
  have hf := congrArg (fun τ => τ.inv.app K) (valuewiseFactors_eq_of_eq (I := I) G)
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, eqToIso.inv, eqToHom_app] at hf
  rw [valuewise_rlim_iso_hom_app, exactWhiskering_rlim_iso_hom_app_Q, ← hf]
  simp only [Category.assoc, Functor.map_comp, eqToHom_map]

/-- `CoherentChange.valuewiseReindex` on a complex of diagrams, through the chain-level
factorizations. -/
private theorem valuewiseReindex_hom_app_Q_cancel (K : CochainComplex (I ⥤ ModuleCat.{v₁} A₁) ℤ) :
    ((Functor.whiskeringLeft J I (ModuleCat.{v₂} A₂)).obj u).mapDerivedCategoryFactors.inv.app
          ((((Functor.whiskeringRight I _ _).obj G).mapHomologicalComplex (.up ℤ)).obj K) ≫
        ((Functor.whiskeringLeft J I (ModuleCat.{v₂} A₂)).obj u).mapDerivedCategory.map
          ((valuewiseFactors (I := I) G).inv.app K) ≫
        (valuewiseReindex G u).hom.app (DerivedCategory.Q.obj K) =
      (valuewiseFactors (I := J) G).inv.app
          ((((Functor.whiskeringLeft J I (ModuleCat.{v₁} A₁)).obj u).mapHomologicalComplex
            (.up ℤ)).obj K) ≫
        (valuewise (I := J) G).map
          (((Functor.whiskeringLeft J I (ModuleCat.{v₁} A₁)).obj u).mapDerivedCategoryFactors.inv.app
            K) := by
  rw [valuewiseReindex_hom_app_Q G u K (𝟙 _) (fun _ _ => rfl)]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc,
    CategoryTheory.Functor.map_id, Category.id_comp]

variable [Finite I] [Finite J]

private theorem valuewise_rlim_iso_pull_Q (K : CochainComplex (I ⥤ ModuleCat.{v₁} A₁) ℤ) :
    G.mapDerivedCategory.map ((roosDerivedLimitPull (A := A₁) u).app (DerivedCategory.Q.obj K)) ≫
        (valuewise_rlim_iso G J).hom.app
          (((Functor.whiskeringLeft J I (ModuleCat.{v₁} A₁)).obj u).mapDerivedCategory.obj
            (DerivedCategory.Q.obj K)) =
      (valuewise_rlim_iso G I).hom.app (DerivedCategory.Q.obj K) ≫
        (roosDerivedLimitPull (A := A₂) u).app
          ((valuewise (I := I) G).obj (DerivedCategory.Q.obj K)) ≫
        (roosDerivedLimit (A := A₂) J).map
          ((valuewiseReindex G u).hom.app (DerivedCategory.Q.obj K)) := by
  have h1 := (valuewise_rlim_iso G J).hom.naturality
    (((Functor.whiskeringLeft J I (ModuleCat.{v₁} A₁)).obj u).mapDerivedCategoryFactors.inv.app K)
  have h2 := (roosDerivedLimitPull (A := A₂) u).naturality
    ((valuewiseFactors (I := I) G).inv.app K)
  dsimp only [Functor.comp_map, Functor.comp_obj] at h1 h2
  rw [roosDerivedLimitPull_app_Q, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, Category.assoc, h1, valuewise_rlim_iso_hom_app_Q,
    valuewise_rlim_iso_hom_app_Q]
  simp only [Category.assoc]
  rw [reassoc_of% h2, roosDerivedLimitPull_app_Q]
  have h3 := valuewiseReindex_hom_app_Q_cancel G u K
  simp only [← Functor.map_comp, Category.assoc, h3]
  simp only [Functor.map_comp, Iso.inv_hom_id_app_assoc]
  rw [← Functor.map_comp_assoc G.mapDerivedCategory ((roosDerivedLimitQ (A := A₁) J).inv.app _),
    Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  erw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc]
  rw [← Functor.map_comp_assoc, roosNormTotalCommAdditive_pull, Functor.map_comp_assoc]
  rfl

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The commutation `valuewise_rlim_iso` of the Roos
derived limit with an exact functor applied valuewise is natural for restriction along
`u : J ⥤ I`: it intertwines the reindexing maps `roosDerivedLimitPull u`, up to the commutation
`CoherentChange.valuewiseReindex` of restriction with valuewise application. -/
theorem valuewise_rlim_iso_pull (X : DerivedCategory (I ⥤ ModuleCat.{v₁} A₁)) :
    G.mapDerivedCategory.map ((roosDerivedLimitPull (A := A₁) u).app X) ≫
        (valuewise_rlim_iso G J).hom.app
          (((Functor.whiskeringLeft J I (ModuleCat.{v₁} A₁)).obj u).mapDerivedCategory.obj X) =
      (valuewise_rlim_iso G I).hom.app X ≫
        (roosDerivedLimitPull (A := A₂) u).app ((valuewise (I := I) G).obj X) ≫
        (roosDerivedLimit (A := A₂) J).map ((valuewiseReindex G u).hom.app X) := by
  let τ₁ : roosDerivedLimit (A := A₁) I ⋙ G.mapDerivedCategory ⟶
      (((Functor.whiskeringLeft J I (ModuleCat.{v₁} A₁)).obj u).mapDerivedCategory ⋙
        valuewise (I := J) G) ⋙ roosDerivedLimit (A := A₂) J :=
    Functor.whiskerRight (roosDerivedLimitPull (A := A₁) u) G.mapDerivedCategory ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft ((Functor.whiskeringLeft J I (ModuleCat.{v₁} A₁)).obj u).mapDerivedCategory
        (valuewise_rlim_iso G J).hom ≫
      (Functor.associator _ _ _).inv
  let τ₂ : roosDerivedLimit (A := A₁) I ⋙ G.mapDerivedCategory ⟶
      (((Functor.whiskeringLeft J I (ModuleCat.{v₁} A₁)).obj u).mapDerivedCategory ⋙
        valuewise (I := J) G) ⋙ roosDerivedLimit (A := A₂) J :=
    (valuewise_rlim_iso G I).hom ≫
      Functor.whiskerLeft (valuewise (I := I) G) (roosDerivedLimitPull (A := A₂) u) ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (valuewiseReindex G u).hom (roosDerivedLimit (A := A₂) J)
  have h : τ₁ = τ₂ := Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{v₁} A₁) (.up ℤ)) fun K => by
      simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
      exact valuewise_rlim_iso_pull_Q G u K
  have hX := congr_app h X
  simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id] at hX
  exact hX

end ExactReindex

section CompleteReindex

open DerivedCompletion StacksDraft.DerivedHom

variable (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)
  {I J : Type} [PartialOrder I] [PartialOrder J] (u : J ⥤ I)

local notation "cofc" => HomologicalComplex.complexOfFunctorsToFunctorToComplex
  (c := ComplexShape.up ℤ)

variable [Finite I] [Finite J]

/-- The valuewise functorial K-injective resolution of a complex of diagrams. -/
private def resK (I : Type) [PartialOrder I] (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    CochainComplex (I ⥤ ModuleCat.{0} A) ℤ :=
  ((cofc) ⋙ (Functor.whiskeringRight I _ _).obj
    (Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)) ⋙ collectQ).obj K

/-- The inclusion into the valuewise functorial K-injective resolution. -/
private def resKIncl (I : Type) [PartialOrder I] (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    K ⟶ resK A I K :=
  (Functor.whiskerRight (Functor.whiskerLeft (cofc)
    ((Functor.whiskeringRight I _ _).map
      (Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A)))) collectQ).app K

private theorem resK_kInj (I : Type) [PartialOrder I] [Finite I]
    (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    CochainComplex.IsKInjective ((roosNormTotal (A := A) I).obj (resK A I K)) :=
  roosNormTotal_kInjective I _ fun i =>
    inferInstanceAs (CochainComplex.IsKInjective
      ((Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)).obj
        ((((evaluation I (ModuleCat.{0} A)).obj i).mapHomologicalComplex (.up ℤ)).obj K)))

attribute [local instance] resK_kInj

@[reassoc]
private theorem completeDiagram_rlim_iso_hom_app_Q' (I : Type) [PartialOrder I] [Finite I]
    (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    (completeDiagram_rlim_iso A I f).hom.app (DerivedCategory.Q.obj K) =
      (derivedCompletionFunctor A f).map ((roosDerivedLimitQ (A := A) I).hom.app K) ≫
        (derivedCompletionFunctor A f).map (DerivedCategory.Q.map
          ((roosNormTotal (A := A) I).map (resKIncl A I K))) ≫
        ((derivedHomAdjunction (R := A)).homIso (cechCx A f)
          ((roosNormTotal (A := A) I).obj (resK A I K))).hom ≫
        DerivedCategory.Q.map ((homComplex_roosNormTotal_iso A I (cechCx A f)).hom.app
          (resK A I K)) ≫
        (roosDerivedLimitQ (A := A) I).inv.app ((completeValues I A f).obj K) ≫
        (roosDerivedLimit (A := A) I).map ((completeDiagramQ I A f).inv.app K) :=
  completeDiagram_rlim_iso_hom_app_Q A I f K

private theorem completeDiagram_rlim_iso_pull_Q (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    (derivedCompletionFunctor A f).map
        ((roosDerivedLimitPull (A := A) u).app (DerivedCategory.Q.obj K)) ≫
        (completeDiagram_rlim_iso A J f).hom.app
          (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory.obj
            (DerivedCategory.Q.obj K)) =
      (completeDiagram_rlim_iso A I f).hom.app (DerivedCategory.Q.obj K) ≫
        (roosDerivedLimitPull (A := A) u).app ((completeDiagram I A f).obj (DerivedCategory.Q.obj K)) ≫
        (roosDerivedLimit (A := A) J).map
          ((completeDiagramReindex A f u).hom.app (DerivedCategory.Q.obj K)) := by
  have h1 := (completeDiagram_rlim_iso A J f).hom.naturality
    (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategoryFactors.inv.app K)
  have h2 := (roosDerivedLimitPull (A := A) u).naturality ((completeDiagramQ I A f).inv.app K)
  dsimp only [Functor.comp_map, Functor.comp_obj] at h1 h2
  rw [roosDerivedLimitPull_app_Q, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, Category.assoc, h1, completeDiagram_rlim_iso_hom_app_Q'_assoc A f J,
    completeDiagram_rlim_iso_hom_app_Q'_assoc A f I]
  repeat erw [Category.assoc]
  rw [reassoc_of% h2, roosDerivedLimitPull_app_Q, completeDiagramReindex_hom_app_Q]
  repeat erw [Category.assoc]
  erw [Iso.inv_hom_id_app_assoc]
  have tail : ∀ {W : DerivedCategory (J ⥤ ModuleCat.{0} A)}
      (Z : DerivedCategory.Q.obj ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex (.up ℤ)).obj
        ((completeValues I A f).obj K)) ⟶ W),
      (roosDerivedLimit (A := A) J).map
          (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategoryFactors.inv.app ((completeValues I A f).obj K)) ≫
        (roosDerivedLimit (A := A) J).map
          (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory.map ((completeDiagramQ I A f).inv.app K)) ≫
        (roosDerivedLimit (A := A) J).map
          (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory.map ((completeDiagramQ I A f).hom.app K) ≫
            ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategoryFactors.hom.app ((completeValues I A f).obj K) ≫ Z) =
      (roosDerivedLimit (A := A) J).map Z := by
    intro W Z
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]
  erw [tail]
  have n1 : DerivedCategory.Q.map ((roosNormPull (A := A) u).app K) ≫
      DerivedCategory.Q.map ((roosNormTotal (A := A) J).map
        (resKIncl A J ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex (.up ℤ)).obj K))) =
      DerivedCategory.Q.map ((roosNormTotal (A := A) I).map (resKIncl A I K)) ≫
      DerivedCategory.Q.map ((roosNormPull (A := A) u).app (resK A I K)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg DerivedCategory.Q.map
      ((roosNormPull (A := A) u).naturality (resKIncl A I K)).symm
  have n2 : (derivedCompletionFunctor A f).map
        (DerivedCategory.Q.map ((roosNormPull (A := A) u).app (resK A I K))) ≫
      ((derivedHomAdjunction (R := A)).homIso (cechCx A f)
        ((roosNormTotal (A := A) J).obj
          (resK A J ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex (.up ℤ)).obj K)))).hom =
      ((derivedHomAdjunction (R := A)).homIso (cechCx A f)
        ((roosNormTotal (A := A) I).obj (resK A I K))).hom ≫
      DerivedCategory.Q.map (((Functor.curry.obj (Model.homComplexFunctor A)).obj
        (Opposite.op (cechCx A f))).map ((roosNormPull (A := A) u).app (resK A I K))) := by
    have : CochainComplex.IsKInjective ((roosNormTotal (A := A) J).obj
        ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex (.up ℤ)).obj (resK A I K))) :=
      resK_kInj A J ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex (.up ℤ)).obj K)
    have : CochainComplex.IsKInjective
        ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex (.up ℤ) ⋙
          roosNormTotal (A := A) J).obj (resK A I K)) :=
      resK_kInj A J ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex (.up ℤ)).obj K)
    have h := (derivedHomAdjunction (R := A)).homIso_naturality (𝟙 (cechCx A f))
      ((roosNormPull (A := A) u).app (resK A I K))
    rw [CategoryTheory.Functor.map_id, CategoryTheory.op_id] at h
    exact h
  have n2' : ∀ {W : DerivedCategory (ModuleCat.{0} A)} (h : DerivedCategory.Q.obj
      (((Functor.curry.obj (Model.homComplexFunctor A)).obj (Opposite.op (cechCx A f))).obj
        ((roosNormTotal (A := A) J).obj
          (resK A J ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex
            (.up ℤ)).obj K)))) ⟶ W),
      (derivedCompletionFunctor A f).map
          (DerivedCategory.Q.map ((roosNormPull (A := A) u).app (resK A I K))) ≫
        ((derivedHomAdjunction (R := A)).homIso (cechCx A f)
          ((roosNormTotal (A := A) J).obj
            (resK A J ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex
              (.up ℤ)).obj K)))).hom ≫ h =
      ((derivedHomAdjunction (R := A)).homIso (cechCx A f)
          ((roosNormTotal (A := A) I).obj (resK A I K))).hom ≫
        DerivedCategory.Q.map (((Functor.curry.obj (Model.homComplexFunctor A)).obj
          (Opposite.op (cechCx A f))).map ((roosNormPull (A := A) u).app (resK A I K))) ≫ h := by
    intro W h
    erw [← Category.assoc, n2, Category.assoc]
    rfl
  have n3 := homComplex_roosNormTotal_iso_pull (A := A) u (cechCx A f) (resK A I K)
  erw [← Functor.map_comp_assoc (derivedCompletionFunctor A f)
    ((roosDerivedLimitQ (A := A) J).inv.app _) ((roosDerivedLimitQ (A := A) J).hom.app _),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [← Functor.map_comp_assoc (derivedCompletionFunctor A f) (DerivedCategory.Q.map _)
    (DerivedCategory.Q.map _), n1, Functor.map_comp_assoc, n2',
    ← Functor.map_comp_assoc DerivedCategory.Q, n3, Functor.map_comp_assoc, Functor.map_comp]
  rfl

/-- Paper: Complete I.3.5.3.2, pp. 103–104 (refinement naturality of the coefficient change).
The commutation `completeDiagram_rlim_iso` of valuewise derived completion with the Roos derived
limit intertwines the reindexing maps `roosDerivedLimitPull u`, up to the commutation
`CoherentChange.completeDiagramReindex` of restriction with valuewise derived completion. -/
theorem completeDiagram_rlim_iso_pull (X : DerivedCategory (I ⥤ ModuleCat.{0} A)) :
    (derivedCompletionFunctor A f).map ((roosDerivedLimitPull (A := A) u).app X) ≫
        (completeDiagram_rlim_iso A J f).hom.app
          (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory.obj X) =
      (completeDiagram_rlim_iso A I f).hom.app X ≫
        (roosDerivedLimitPull (A := A) u).app ((completeDiagram I A f).obj X) ≫
        (roosDerivedLimit (A := A) J).map ((completeDiagramReindex A f u).hom.app X) := by
  let τ₁ : roosDerivedLimit (A := A) I ⋙ derivedCompletionFunctor A f ⟶
      (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory ⋙
        completeDiagram J A f) ⋙ roosDerivedLimit (A := A) J :=
    Functor.whiskerRight (roosDerivedLimitPull (A := A) u) (derivedCompletionFunctor A f) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory
        (completeDiagram_rlim_iso A J f).hom ≫
      (Functor.associator _ _ _).inv
  let τ₂ : roosDerivedLimit (A := A) I ⋙ derivedCompletionFunctor A f ⟶
      (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory ⋙
        completeDiagram J A f) ⋙ roosDerivedLimit (A := A) J :=
    (completeDiagram_rlim_iso A I f).hom ≫
      Functor.whiskerLeft (completeDiagram I A f) (roosDerivedLimitPull (A := A) u) ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (completeDiagramReindex A f u).hom (roosDerivedLimit (A := A) J)
  have h : τ₁ = τ₂ := Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} A) (.up ℤ)) fun K => by
      simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
      exact completeDiagram_rlim_iso_pull_Q A f u K
  have hX := congr_app h X
  simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id] at hX
  exact hX

end CompleteReindex

section PullQh

variable {A : Type} [CommRing A] {I J : Type} [PartialOrder I] [Finite I] [PartialOrder J]
  [Finite J] (u : J ⥤ I)

/-- `roosDerivedLimitPull u` on the image of a complex in the homotopy category: the reindexing
map `roosNormPull u` of Roos total complexes, through `quotientCompQhIso`. -/
theorem roosDerivedLimitPull_app_Qh (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    (roosDerivedLimitPull (A := A) u).app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} A) (.up ℤ)).obj K)) ≫
        (roosDerivedLimit (A := A) J).map (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} A) (.up ℤ)).obj K)) =
      (roosDerivedLimit (A := A) I).map
          ((DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} A)).hom.app K) ≫
        (roosDerivedLimitQ (A := A) I).hom.app K ≫
        DerivedCategory.Q.map ((roosNormPull (A := A) u).app K) ≫
        (roosDerivedLimitQ (A := A) J).inv.app ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex (.up ℤ)).obj K) ≫
        (roosDerivedLimit (A := A) J).map
          ((DerivedCategory.quotientCompQhIso (J ⥤ ModuleCat.{0} A)).inv.app
            ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex (.up ℤ)).obj K)) ≫
        (roosDerivedLimit (A := A) J).map
          (DerivedCategory.Qh.map ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomotopyCategoryFactors (.up ℤ)).inv.app K)) := by
  have n := (roosDerivedLimitPull (A := A) u).naturality
    ((DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} A)).hom.app K)
  dsimp only [Functor.comp_map] at n
  rw [Functor.mapDerivedCategoryFactorsh_hom_app, Functor.map_comp, ← reassoc_of% n,
    roosDerivedLimitPull_app_Q]
  simp only [Category.assoc]
  rw [← Functor.map_comp (roosDerivedLimit (A := A) J)
    (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategoryFactors.inv.app K), Iso.inv_hom_id_app_assoc]
  simp only [Functor.map_comp]

/-- `roosDerivedLimitPull_app_Qh`, solved for `roosDerivedLimitPull u`. -/
theorem roosDerivedLimitPull_app_Qh_eq (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    (roosDerivedLimitPull (A := A) u).app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} A) (.up ℤ)).obj K)) =
      (roosDerivedLimit (A := A) I).map
          ((DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} A)).hom.app K) ≫
        (roosDerivedLimitQ (A := A) I).hom.app K ≫
        DerivedCategory.Q.map ((roosNormPull (A := A) u).app K) ≫
        (roosDerivedLimitQ (A := A) J).inv.app ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex (.up ℤ)).obj K) ≫
        (roosDerivedLimit (A := A) J).map
          ((DerivedCategory.quotientCompQhIso (J ⥤ ModuleCat.{0} A)).inv.app
            ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex (.up ℤ)).obj K)) ≫
        (roosDerivedLimit (A := A) J).map
          (DerivedCategory.Qh.map ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomotopyCategoryFactors (.up ℤ)).inv.app K)) ≫
        (roosDerivedLimit (A := A) J).map (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} A) (.up ℤ)).obj K)) := by
  rw [← cancel_mono ((roosDerivedLimit (A := A) J).map
    (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient _ _).obj K)))]
  simp only [Category.assoc]
  rw [roosDerivedLimitPull_app_Qh u K, ← Functor.map_comp (roosDerivedLimit (A := A) J)
    (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategoryFactorsh.inv.app _) (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategoryFactorsh.hom.app _),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]

/-- Cancellation of `roosDerivedLimitQ` against `quotientCompQhIso`. -/
theorem roosDerivedLimitQ_quotientCompQhIso_cancel {I : Type} [PartialOrder I] [Finite I]
    (X : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    (roosDerivedLimitQ (A := A) I).inv.app X ≫
        (roosDerivedLimit (A := A) I).map
          ((DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} A)).inv.app X) ≫
        (roosDerivedLimit (A := A) I).map
          ((DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} A)).hom.app X) ≫
        (roosDerivedLimitQ (A := A) I).hom.app X = 𝟙 _ := by
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id_app]

end PullQh

section ExtendReindex

variable {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
  {I J : Type} [PartialOrder I] [PartialOrder J] (u : J ⥤ I)

private instance extendScalars_additive_reindex : (ModuleCat.extendScalars.{0,0,0} g).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).left_adjoint_additive

private theorem Qh_map_htpyFac_inv {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₂] (F : C₁ ⥤ C₂) [F.Additive]
    (K : CochainComplex C₁ ℤ) :
    DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K) = 𝟙 _ := by
  have : (F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K = 𝟙 _ := rfl
  rw [this, CategoryTheory.Functor.map_id]

variable [Finite I] [Finite J]

private theorem T_cancel {J : Type} [PartialOrder J] [Finite J]
    (X : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ) :
    (totalDerivedExtensionScalars.{0,0,0} g).functor.map ((roosDerivedLimitQ (A := R) J).inv.app X) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).functor.map ((roosDerivedLimit (A := R) J).map
          ((DerivedCategory.quotientCompQhIso (J ⥤ ModuleCat.{0} R)).inv.app X)) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).functor.map ((roosDerivedLimit (A := R) J).map
          ((DerivedCategory.quotientCompQhIso (J ⥤ ModuleCat.{0} R)).hom.app X)) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).functor.map ((roosDerivedLimitQ (A := R) J).hom.app X) = 𝟙 _ := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    roosDerivedLimitQ_quotientCompQhIso_cancel, CategoryTheory.Functor.map_id]

private theorem extendCore (K : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ)
    {Z : DerivedCategory (ModuleCat.{0} S)}
    (h : DerivedCategory.Q.obj ((roosNormTotal (A := S) J).obj
      (((extendValues J g).mapHomologicalComplex (.up ℤ)).obj
        ((((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomologicalComplex (.up ℤ)).obj K))) ⟶ Z) :
    (totalDerivedExtensionScalars.{0,0,0} g).functor.map (DerivedCategory.Q.map ((roosNormPull (A := R) u).app K)) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).comparison.app
          ((roosNormTotal (A := R) J).obj ((((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomologicalComplex (.up ℤ)).obj K)) ≫
        DerivedCategory.Q.map ((roosNormTotalCommAdditive (ModuleCat.extendScalars.{0,0,0} g) J).hom.app
          ((((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomologicalComplex (.up ℤ)).obj K)) ≫ h =
      (totalDerivedExtensionScalars.{0,0,0} g).comparison.app ((roosNormTotal (A := R) I).obj K) ≫
        DerivedCategory.Q.map ((roosNormTotalCommAdditive (ModuleCat.extendScalars.{0,0,0} g) I).hom.app K) ≫
        DerivedCategory.Q.map ((roosNormPull (A := S) u).app
          (((extendValues I g).mapHomologicalComplex (.up ℤ)).obj K)) ≫ h := by
  have c : (totalDerivedExtensionScalars.{0,0,0} g).functor.map (DerivedCategory.Q.map ((roosNormPull (A := R) u).app K)) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).comparison.app
          ((roosNormTotal (A := R) J).obj ((((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomologicalComplex (.up ℤ)).obj K)) =
      (totalDerivedExtensionScalars.{0,0,0} g).comparison.app ((roosNormTotal (A := R) I).obj K) ≫
        DerivedCategory.Q.map (((ModuleCat.extendScalars.{0,0,0} g).mapHomologicalComplex (.up ℤ)).map
          ((roosNormPull (A := R) u).app K)) :=
    (totalDerivedExtensionScalars.{0,0,0} g).comparison.naturality ((roosNormPull (A := R) u).app K)
  have p := roosNormTotalCommAdditive_pull (ModuleCat.extendScalars.{0,0,0} g) I u K
  have p' : DerivedCategory.Q.map (((ModuleCat.extendScalars.{0,0,0} g).mapHomologicalComplex
        (.up ℤ)).map ((roosNormPull (A := R) u).app K)) ≫
      DerivedCategory.Q.map ((roosNormTotalCommAdditive (ModuleCat.extendScalars.{0,0,0} g) J).hom.app
          ((((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomologicalComplex (.up ℤ)).obj K)) ≫ h =
      DerivedCategory.Q.map ((roosNormTotalCommAdditive (ModuleCat.extendScalars.{0,0,0} g) I).hom.app K) ≫
        DerivedCategory.Q.map ((roosNormPull (A := S) u).app
          (((extendValues I g).mapHomologicalComplex (.up ℤ)).obj K)) ≫ h := by
    erw [← Functor.map_comp_assoc, p, Functor.map_comp_assoc]
    rfl
  erw [reassoc_of% c]
  erw [Category.assoc, p']
  rfl

private theorem extendDiagram_rlim_iso_pull_Qh (K : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ) :
    (totalDerivedExtensionScalars.{0,0,0} g).functor.map ((roosDerivedLimitPull (A := R) u).app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj K))) ≫
        (extendDiagram_rlim_iso g J).hom.app
          (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory.obj (DerivedCategory.Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj K))) ≫
        (roosDerivedLimit (A := S) J).map
          ((extendDiagram J g).map (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj K)) ≫
            (extendDiagramCounit J g).app ((HomotopyCategory.quotient _ _).obj
              ((((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomologicalComplex (.up ℤ)).obj K)) ≫
            ((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.quotient _ _).obj
              (((extendValues I g).mapHomologicalComplex (.up ℤ)).obj K))) =
      (extendDiagram_rlim_iso g I).hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj K)) ≫
        (roosDerivedLimitPull (A := S) u).app
          ((extendDiagram I g).obj (DerivedCategory.Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj K))) ≫
        (roosDerivedLimit (A := S) J).map
          (((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory.map ((extendDiagramCounit I g).app ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj K))) := by
  -- right-hand side
  have n := (roosDerivedLimitPull (A := S) u).naturality ((extendDiagramCounit I g).app ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj K))
  dsimp only [Functor.comp_map, Functor.comp_obj] at n
  erw [← n, reassoc_of% extendDiagram_rlim_iso_hom_app_counit g I K]
  erw [roosDerivedLimitPull_app_Qh_eq u (((extendValues I g).mapHomologicalComplex (.up ℤ)).obj K)]
  -- left-hand side
  have m := (extendDiagram_rlim_iso g J).hom.naturality (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj K))
  dsimp only [Functor.comp_map, Functor.comp_obj] at m
  rw [Functor.map_comp, ← reassoc_of% m, ← Functor.map_comp_assoc, roosDerivedLimitPull_app_Qh u K]
  erw [Functor.map_comp (roosDerivedLimit (A := S) J) ((extendDiagramCounit J g).app _)]
  erw [reassoc_of% extendDiagram_rlim_iso_hom_app_counit g J ((((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapHomologicalComplex (.up ℤ)).obj K)]
  simp only [Functor.map_comp, Category.assoc, Qh_map_htpyFac_inv]
  repeat erw [Category.assoc]
  repeat erw [CategoryTheory.Functor.map_id]
  repeat erw [Category.id_comp]
  erw [reassoc_of% T_cancel g, reassoc_of% roosDerivedLimitQ_quotientCompQhIso_cancel,
    extendCore g u K]
  rfl

/-- Paper: Complete I.3.5.3.2, pp. 103–104 (refinement naturality of the coefficient change).
The commutation `extendDiagram_rlim_iso` of valuewise derived extension of scalars with the Roos
derived limit intertwines the reindexing maps `roosDerivedLimitPull u`, up to the commutation
`CoherentChange.extendDiagramReindex` of restriction with valuewise derived extension of
scalars. -/
theorem extendDiagram_rlim_iso_pull (X : DerivedCategory (I ⥤ ModuleCat.{0} R)) :
    (totalDerivedExtensionScalars.{0,0,0} g).functor.map ((roosDerivedLimitPull (A := R) u).app X) ≫
        (extendDiagram_rlim_iso g J).hom.app
          (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory.obj X) =
      (extendDiagram_rlim_iso g I).hom.app X ≫
        (roosDerivedLimitPull (A := S) u).app ((extendDiagram I g).obj X) ≫
        (roosDerivedLimit (A := S) J).map ((extendDiagramReindex g u).hom.app X) := by
  let τ₁ : roosDerivedLimit (A := R) I ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor ⟶
      (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory ⋙
        extendDiagram J g) ⋙ roosDerivedLimit (A := S) J :=
    Functor.whiskerRight (roosDerivedLimitPull (A := R) u)
        (totalDerivedExtensionScalars.{0,0,0} g).functor ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft ((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory
        (extendDiagram_rlim_iso g J).hom ≫
      (Functor.associator _ _ _).inv
  let τ₂ : roosDerivedLimit (A := R) I ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor ⟶
      (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory ⋙
        extendDiagram J g) ⋙ roosDerivedLimit (A := S) J :=
    (extendDiagram_rlim_iso g I).hom ≫
      Functor.whiskerLeft (extendDiagram I g) (roosDerivedLimitPull (A := S) u) ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (extendDiagramReindex g u).hom (roosDerivedLimit (A := S) J)
  let ρ : (((Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u).mapDerivedCategory ⋙
        extendDiagram J g) ⋙ roosDerivedLimit (A := S) J ≅
      extendDiagram I g ⋙ (((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory ⋙
        roosDerivedLimit (A := S) J) :=
    Functor.isoWhiskerRight (extendDiagramReindex g u).symm (roosDerivedLimit (A := S) J) ≪≫
      Functor.associator _ _ _
  have := extendDiagram_isLeftDerivedFunctor_postcomp I g
    (((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory ⋙
      roosDerivedLimit (A := S) J)
  have h : τ₁ ≫ ρ.hom = τ₂ ≫ ρ.hom := Functor.leftDerived_ext _
    ((DerivedCategory.Qh.associator (extendDiagram I g)
        (((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory ⋙
          roosDerivedLimit (A := S) J)).inv ≫
      Functor.whiskerRight (extendDiagramCounit I g)
        (((Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u).mapDerivedCategory ⋙
          roosDerivedLimit (A := S) J))
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (.up ℤ)) _ _ _ (by
      ext Y
      obtain ⟨K⟩ := Y
      have hB := extendDiagramReindex_hom_app_quotient_counit g u K
      have hB' := (Iso.inv_comp_eq ((extendDiagramReindex g u).app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj
          K)))).mpr hB.symm
      simp only [Iso.app_inv] at hB'
      simp only [τ₁, τ₂, ρ, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id,
        Iso.trans_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom, Functor.comp_map,
        Category.assoc]
      erw [← Functor.map_comp (roosDerivedLimit (A := S) J), hB']
      refine (extendDiagram_rlim_iso_pull_Qh g u K).trans ?_
      erw [← Functor.map_comp (roosDerivedLimit (A := S) J)]
      exact congrArg (fun t => (extendDiagram_rlim_iso g I).hom.app _ ≫
        (roosDerivedLimitPull (A := S) u).app _ ≫ (roosDerivedLimit (A := S) J).map t) hB.symm)
  rw [cancel_mono] at h
  have hX := congr_app h X
  simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id] at hX
  exact hX

end ExtendReindex

end Masullo.Foundations.PrismaticSite.RoosLimit
