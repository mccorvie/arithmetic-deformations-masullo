module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Flat
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentHabiroToTaylor_Derived_Imports

/-!
# Derived extension-restriction adjunction on coherent diagrams

Paper: Complete, Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104.
Valuewise derived extension of scalars `extendDiagram I g` is left adjoint to
valuewise derived restriction of scalars `valuewise (ModuleCat.restrictScalars g)`.
Consequently derived extension of diagrams composes along composable ring
homomorphisms, and the adjunction counit and transpose are compatible with
derived evaluation at every index of the diagram.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.CoherentChange

open CategoryTheory Limits DerivedCategory CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

section EvalAt

variable {I : Type*} [Category* I] {C : Type*} [Category* C] [Abelian C]
  [HasDerivedCategory C] [HasDerivedCategory (I ⥤ C)]
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] [HasDerivedCategory (I ⥤ D)]
  {F : DerivedCategory (I ⥤ C) ⥤ DerivedCategory (I ⥤ D)}
  {G : DerivedCategory C ⥤ DerivedCategory D}

/-- Explicit evaluation-commutation isomorphism at an index `i : I` from a diagramwise
derived evaluation isomorphism `e`. -/
@[expose] def evalAt
    (e : F ⋙ derivedEval I D ≅ derivedEval I C ⋙ (Functor.whiskeringRight I _ _).obj G) (i : I) :
    F ⋙ ((evaluation I D).obj i).mapDerivedCategory ≅
      ((evaluation I C).obj i).mapDerivedCategory ⋙ G :=
  NatIso.ofComponents
    (fun X =>
      (derivedEvalApp D i).symm.app (F.obj X) ≪≫
        (e.app X).app i ≪≫
        G.mapIso ((derivedEvalApp C i).app X))
    (fun {X Y} f => by
      have h1 := (derivedEvalApp D i).inv.naturality (F.map f)
      have h2 := congrArg (fun τ => τ.app i) (e.hom.naturality f)
      have h3 := congrArg G.map ((derivedEvalApp C i).hom.naturality f)
      dsimp only [Functor.comp_map, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
        Functor.mapIso_hom] at h1 h2 h3 ⊢
      simp only [Functor.map_comp, Category.assoc] at h3 ⊢
      rw [← Category.assoc, h1, Category.assoc]
      change (derivedEvalApp D i).inv.app (F.obj X) ≫
        ((derivedEval I D).map (F.map f)).app i ≫
          (e.hom.app Y).app i ≫ G.map ((derivedEvalApp C i).hom.app Y) = _
      rw [← Category.assoc ((derivedEval I D).map (F.map f) |>.app i), ← NatTrans.comp_app, h2,
        NatTrans.comp_app]
      dsimp only [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app]
      rw [Category.assoc]
      erw [h3])

end EvalAt

section Adjunction

variable (I : Type) [SmallCategory I] {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Valuewise restriction of scalars of diagrams of modules. -/
@[expose] def restrictValues (g : R →+* S) : (I ⥤ ModuleCat.{0} S) ⥤ (I ⥤ ModuleCat.{0} R) :=
  (Functor.whiskeringRight I (ModuleCat.{0} S) (ModuleCat.{0} R)).obj
    (ModuleCat.restrictScalars.{0,0,0} g)

/-- Valuewise restriction of scalars is additive. -/
instance restrictValues_additive (g : R →+* S) : (restrictValues I g).Additive where
  map_add {_ _ _ _} := NatTrans.ext (funext fun _ => (ModuleCat.restrictScalars.{0,0,0} g).map_add)

/-- Valuewise restriction of scalars preserves finite limits. -/
instance restrictValues_preservesFiniteLimits (g : R →+* S) :
    PreservesFiniteLimits (restrictValues I g) :=
  valuewise_preservesFiniteLimits (ModuleCat.restrictScalars.{0,0,0} g)

/-- Valuewise restriction of scalars preserves finite colimits. -/
instance restrictValues_preservesFiniteColimits (g : R →+* S) :
    PreservesFiniteColimits (restrictValues I g) :=
  valuewise_preservesFiniteColimits (ModuleCat.restrictScalars.{0,0,0} g)

/-- Valuewise extension of scalars is left adjoint to valuewise restriction of scalars. -/
def extendRestrictValuesAdj (g : R →+* S) : extendValues I g ⊣ restrictValues I g :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun F => Functor.whiskerLeft F (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).unit
          naturality := fun _ _ α => by
            apply NatTrans.ext
            funext i
            exact (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).unit.naturality (α.app i) }
      counit :=
        { app := fun F => Functor.whiskerLeft F
            (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).counit
          naturality := fun _ _ α => by
            apply NatTrans.ext
            funext i
            exact (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).counit.naturality (α.app i) }
      left_triangle := by
        apply NatTrans.ext
        funext F
        apply NatTrans.ext
        funext i
        exact (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).left_triangle_components (F.obj i)
      right_triangle := by
        apply NatTrans.ext
        funext F
        apply NatTrans.ext
        funext i
        exact (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).right_triangle_components (F.obj i) }

private def extendDiagramAdjMap (g : R →+* S) :
    extendDiagram I g ⊣ (restrictValues I g).mapDerivedCategory := by
  let α : Qh ⋙ extendDiagram I g ⟶
      (extendValues I g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh :=
    extendDiagramCounit I g
  have : (extendDiagram I g).IsLeftDerivedFunctor α
      (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) :=
    extendDiagram_isLeftDerivedFunctor I g
  have : (extendDiagram I g ⋙ (restrictValues I g).mapDerivedCategory).IsLeftDerivedFunctor
      ((Qh.associator (extendDiagram I g) (restrictValues I g).mapDerivedCategory).inv ≫
        Functor.whiskerRight α (restrictValues I g).mapDerivedCategory)
      (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) :=
    extendDiagram_isLeftDerivedFunctor_postcomp I g (restrictValues I g).mapDerivedCategory
  exact Adjunction.derivedMapDerivedCategoryOfAbsolute (extendRestrictValuesAdj I g) α

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103. Valuewise derived extension of scalars
is left adjoint to valuewise derived restriction of scalars on the derived category of diagrams. -/
def extendDiagramAdj (g : R →+* S) :
    extendDiagram I g ⊣ valuewise (I := I) (ModuleCat.restrictScalars.{0,0,0} g) :=
  (extendDiagramAdjMap I g).ofNatIsoRight
    (eqToIso (valuewise_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} g)).symm)

/-- Valuewise derived restriction of scalars composes along composable ring homomorphisms. -/
def valuewiseRestrictCompIso (g₁ : R →+* S) (g₂ : S →+* T) :
    valuewise (I := I) (ModuleCat.restrictScalars.{0,0,0} g₂) ⋙
        valuewise (I := I) (ModuleCat.restrictScalars.{0,0,0} g₁) ≅
      valuewise (I := I) (ModuleCat.restrictScalars.{0,0,0} (g₂.comp g₁)) := by
  let F := restrictValues I g₂
  let G := restrictValues I g₁
  let H := restrictValues I (g₂.comp g₁)
  let e : F ⋙ G ≅ H :=
    NatIso.ofComponents
      (fun D => Functor.isoWhiskerLeft D (ModuleCat.restrictScalarsComp g₁ g₂).symm)
      (fun {_ _} α => by
        apply NatTrans.ext
        funext i
        exact (ModuleCat.restrictScalarsComp g₁ g₂).inv.naturality (α.app i))
  have hFG :
      valuewise (I := I) (ModuleCat.restrictScalars.{0,0,0} g₂) ⋙
          valuewise (I := I) (ModuleCat.restrictScalars.{0,0,0} g₁) =
        F.mapDerivedCategory ⋙ G.mapDerivedCategory := by
    rw [valuewise_eq, valuewise_eq]
    rfl
  exact eqToIso hFG ≪≫
    Localization.liftNatIso Q
      (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} T) (ComplexShape.up ℤ))
      (Q ⋙ F.mapDerivedCategory ⋙ G.mapDerivedCategory)
      (Q ⋙ H.mapDerivedCategory)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) H.mapDerivedCategory
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)) _ ≪≫
        H.mapDerivedCategoryFactors.symm) ≪≫
    eqToIso (valuewise_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} (g₂.comp g₁))).symm

/-- Paper: Complete I.3.5.3.1, p. 102. Composition isomorphism for valuewise derived extension
of scalars along composable ring homomorphisms. -/
def extendDiagramComp (g₁ : R →+* S) (g₂ : S →+* T) :
    extendDiagram I g₁ ⋙ extendDiagram I g₂ ≅ extendDiagram I (g₂.comp g₁) :=
  Adjunction.leftAdjointUniq
    (((extendDiagramAdj I g₁).comp (extendDiagramAdj I g₂)).ofNatIsoRight
      (valuewiseRestrictCompIso I g₁ g₂))
    (extendDiagramAdj I (g₂.comp g₁))

/-- Component formula for `valuewiseRestrictCompIso` on `Q.obj K`. -/
theorem valuewiseRestrictCompIso_hom_app_Q (g₁ : R →+* S) (g₂ : S →+* T)
    (K : CochainComplex (I ⥤ ModuleCat.{0} T) ℤ)
    (w : ((restrictValues I g₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((restrictValues I g₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
      ((restrictValues I (g₂.comp g₁)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (hw : ∀ n i, (w.f n).app i =
      (ModuleCat.restrictScalarsComp g₁ g₂).inv.app ((K.X n).obj i)) :
    (valuewiseRestrictCompIso I g₁ g₂).hom.app (Q.obj K) =
      (valuewise (I := I) (ModuleCat.restrictScalars.{0,0,0} g₁)).map
          ((valuewiseFactors (I := I) (ModuleCat.restrictScalars.{0,0,0} g₂)).hom.app K) ≫
        (valuewiseFactors (I := I) (ModuleCat.restrictScalars.{0,0,0} g₁)).hom.app
          (((restrictValues I g₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        Q.map w ≫
        (valuewiseFactors (I := I) (ModuleCat.restrictScalars.{0,0,0} (g₂.comp g₁))).inv.app K := by
  let F := restrictValues I g₂
  let G := restrictValues I g₁
  let H := restrictValues I (g₂.comp g₁)
  let e : F ⋙ G ≅ H :=
    NatIso.ofComponents
      (fun D => Functor.isoWhiskerLeft D (ModuleCat.restrictScalarsComp g₁ g₂).symm)
      (fun {_ _} α => by
        apply NatTrans.ext
        funext i
        exact (ModuleCat.restrictScalarsComp g₁ g₂).inv.naturality (α.app i))
  have hw_eq : (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom.app K = w := by
    ext n : 1
    apply NatTrans.ext
    funext i
    exact (hw n i).symm
  have hf1 := congrArg (fun τ => τ.hom.app
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (valuewiseFactors_eq_of_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} g₁))
  have hf2 := congrArg (fun τ => τ.hom.app K)
    (valuewiseFactors_eq_of_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} g₂))
  have hf12 := congrArg (fun τ => τ.inv.app K)
    (valuewiseFactors_eq_of_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} (g₂.comp g₁)))
  simp only [Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, eqToIso.hom, eqToIso.inv] at hf1 hf2 hf12
  rw [← hf2, ← hf1, ← hf12, ← hw_eq]
  have aux : ∀ (V₁ : DerivedCategory (I ⥤ ModuleCat.{0} S) ⥤ DerivedCategory (I ⥤ ModuleCat.{0} R))
      (V₂ : DerivedCategory (I ⥤ ModuleCat.{0} T) ⥤ DerivedCategory (I ⥤ ModuleCat.{0} S))
      (V₁₂ : DerivedCategory (I ⥤ ModuleCat.{0} T) ⥤ DerivedCategory (I ⥤ ModuleCat.{0} R))
      (h1 : V₁ = G.mapDerivedCategory) (h2 : V₂ = F.mapDerivedCategory)
      (h12 : V₁₂ = H.mapDerivedCategory)
      (hFG : V₂ ⋙ V₁ = F.mapDerivedCategory ⋙ G.mapDerivedCategory)
      (f₂ : F.mapDerivedCategory.obj (Q.obj K) ⟶
        Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
      (f₁ : G.mapDerivedCategory.obj (Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ⟶
        Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)))
      (mw : Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ⟶
        Q.obj ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
      (f₁₂ : Q.obj ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
        H.mapDerivedCategory.obj (Q.obj K)),
      (eqToHom hFG).app (Q.obj K) ≫ G.mapDerivedCategory.map f₂ ≫ f₁ ≫ mw ≫ f₁₂ ≫
          (eqToHom h12.symm).app (Q.obj K) =
        V₁.map ((eqToHom h2).app (Q.obj K) ≫ f₂) ≫ ((eqToHom h1).app _ ≫ f₁) ≫ mw ≫
          (f₁₂ ≫ (eqToHom h12.symm).app (Q.obj K)) := by
    rintro _ _ _ rfl rfl rfl _ _ _ _ _
    simp only [eqToHom_refl, NatTrans.id_app, Category.id_comp, Category.comp_id]
  have hL : (valuewiseRestrictCompIso I g₁ g₂).hom.app (Q.obj K) =
      (eqToHom (show valuewise (I := I) (ModuleCat.restrictScalars.{0,0,0} g₂) ⋙
          valuewise (I := I) (ModuleCat.restrictScalars.{0,0,0} g₁) =
          F.mapDerivedCategory ⋙ G.mapDerivedCategory by
        rw [valuewise_eq, valuewise_eq]; rfl)).app (Q.obj K) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        Q.map ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom.app K) ≫
        H.mapDerivedCategoryFactors.inv.app K ≫
        (eqToHom (valuewise_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} (g₂.comp g₁))).symm).app
          (Q.obj K) := by
    simp only [valuewiseRestrictCompIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
      Localization.liftNatIso_hom, Localization.liftNatTrans_app, Localization.Lifting.compLeft_iso,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
      Category.id_comp, Category.comp_id, Category.assoc]
    rfl
  rw [hL]
  exact aux _ _ _ (valuewise_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} g₁))
    (valuewise_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} g₂))
    (valuewise_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} (g₂.comp g₁))) _ _ _ _ _

/-- Defining formula of `extendDiagramComp`. -/
theorem extendDiagramComp_def (g₁ : R →+* S) (g₂ : S →+* T) :
    extendDiagramComp I g₁ g₂ =
      Adjunction.leftAdjointUniq
        (((extendDiagramAdj I g₁).comp (extendDiagramAdj I g₂)).ofNatIsoRight
          (valuewiseRestrictCompIso I g₁ g₂))
        (extendDiagramAdj I (g₂.comp g₁)) := by
  rfl

end Adjunction

section EvaluationCompatibility

variable (I : Type) [SmallCategory I] {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)

local notation "cofc" => HomologicalComplex.complexOfFunctorsToFunctorToComplex
  (T := I) (c := ComplexShape.up ℤ)

private theorem extendDiagramAdj_counit_app_Qh
    (X : HomotopyCategory (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)) :
    (extendDiagram I g).map ((valuewiseFactorsh (ModuleCat.restrictScalars.{0,0,0} g)).inv.app X) ≫
        (extendDiagramAdj I g).counit.app (Qh.obj X) =
      (extendDiagramCounit I g).app
          (((restrictValues I g).mapHomotopyCategory (ComplexShape.up ℤ)).obj X) ≫
        Qh.map
          (((extendRestrictValuesAdj I g).mapHomotopyCategoryAdjunction
            (ComplexShape.up ℤ)).counit.app X) := by
  have : (extendDiagram I g).IsLeftDerivedFunctor
      (F := (extendValues I g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh)
      (extendDiagramCounit I g)
      (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) :=
    extendDiagram_isLeftDerivedFunctor I g
  have : (extendDiagram I g ⋙ (restrictValues I g).mapDerivedCategory).IsLeftDerivedFunctor
      (F := ((extendValues I g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh) ⋙
        (restrictValues I g).mapDerivedCategory)
      ((Qh.associator (extendDiagram I g) (restrictValues I g).mapDerivedCategory).inv ≫
        Functor.whiskerRight (extendDiagramCounit I g) (restrictValues I g).mapDerivedCategory)
      (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) :=
    extendDiagram_isLeftDerivedFunctor_postcomp I g (restrictValues I g).mapDerivedCategory
  have := Functor.isRightDerivedFunctor_mapDerivedCategory_of_exact (restrictValues I g)
  have := Functor.isRightDerivedFunctor_mapDerivedCategory_comp_of_exact
    (restrictValues I g) (extendDiagram I g)
  have hfac := congrArg (fun τ => τ.inv.app X)
    (valuewiseFactorsh_eq_of_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} g))
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, eqToIso.inv] at hfac
  have hc : (extendDiagramAdj I g).counit.app (Qh.obj X) =
      (extendDiagram I g).map
        ((eqToIso (valuewise_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} g))).hom.app
          (Qh.obj X)) ≫
      (extendDiagramAdjMap I g).counit.app (Qh.obj X) := rfl
  erw [hc, ← Category.assoc, ← (extendDiagram I g).map_comp]
  have hinv : (valuewiseFactorsh (ModuleCat.restrictScalars.{0,0,0} g)).inv.app X ≫
        (eqToIso (valuewise_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} g))).hom.app (Qh.obj X) =
      (restrictValues I g).mapDerivedCategoryFactorsh.inv.app X := by
    erw [← hfac, Category.assoc]
    have hEq :
        (eqToHom (valuewise_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} g)).symm).app (Qh.obj X) ≫
        (eqToIso (valuewise_eq (I := I) (ModuleCat.restrictScalars.{0,0,0} g))).hom.app
          (Qh.obj X) = 𝟙 _ := by
      simp
    erw [hEq, Category.comp_id]
    rfl
  erw [hinv]
  dsimp only [extendDiagramAdjMap, Adjunction.derivedMapDerivedCategoryOfAbsolute]
  exact ((extendRestrictValuesAdj I g).mapHomotopyCategoryAdjunction
    (ComplexShape.up ℤ)).derivedε_fac_app
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ))
    (extendDiagramCounit I g) (restrictValues I g).mapDerivedCategoryFactorsh.inv X

private theorem extendDiagramAdj_counit_app_Q (K : CochainComplex (I ⥤ ModuleCat.{0} S) ℤ) :
    (extendDiagram I g).map
        ((quotientCompQhIso (I ⥤ ModuleCat.{0} R)).hom.app
          (((restrictValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
      (extendDiagram I g).map
        ((valuewiseFactors (ModuleCat.restrictScalars.{0,0,0} g)).inv.app K) ≫
      (extendDiagramAdj I g).counit.app (Q.obj K) =
    (extendDiagramCounit I g).app
        ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).obj
          (((restrictValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
      Qh.map
        ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).map
          (((extendRestrictValuesAdj I g).mapHomologicalComplexAdjunction
            (ComplexShape.up ℤ)).counit.app K)) ≫
      (quotientCompQhIso (I ⥤ ModuleCat.{0} S)).hom.app K := by
  let qK := (HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K
  let P := ((restrictValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let qP := (HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).obj P
  have h1 := extendDiagramAdj_counit_app_Qh I g qK
  have hfh := valuewiseFactorsh_hom_app (I := I) (ModuleCat.restrictScalars.{0,0,0} g) K
  have hfh_inv :
      (valuewiseFactorsh (ModuleCat.restrictScalars.{0,0,0} g)).inv.app qK =
        (quotientCompQhIso (I ⥤ ModuleCat.{0} R)).hom.app P ≫
          (valuewiseFactors (ModuleCat.restrictScalars.{0,0,0} g)).inv.app K ≫
          (valuewise (ModuleCat.restrictScalars.{0,0,0} g)).map
            ((quotientCompQhIso (I ⥤ ModuleCat.{0} S)).inv.app K) := by
    have hmf :
        (((Functor.whiskeringRight I (ModuleCat.{0} S) (ModuleCat.{0} R)).obj
            (ModuleCat.restrictScalars.{0,0,0} g)).mapHomotopyCategoryFactors
              (ComplexShape.up ℤ)).inv.app K = 𝟙 qP := rfl
    erw [hmf, Qh.map_id, Category.comp_id] at hfh
    apply (cancel_epi ((valuewiseFactorsh (ModuleCat.restrictScalars.{0,0,0} g)).hom.app qK)).mp
    rw [Iso.hom_inv_id_app]
    symm
    rw [hfh]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
      ← Functor.map_comp, Iso.hom_inv_id_app]
    exact (valuewise (ModuleCat.restrictScalars.{0,0,0} g)).map_id _
  rw [hfh_inv] at h1
  erw [Functor.map_comp, Functor.map_comp] at h1
  have hnat := (extendDiagramAdj I g).counit.naturality
    ((quotientCompQhIso (I ⥤ ModuleCat.{0} S)).inv.app K)
  dsimp only [Functor.comp_map, Functor.id_map] at hnat
  erw [Category.assoc, Category.assoc, hnat] at h1
  have h2 := congrArg (· ≫ (quotientCompQhIso (I ⥤ ModuleCat.{0} S)).hom.app K) h1
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    Category.assoc] at h2
  exact h2

private theorem extendDiagramEval_counit_Q_app (K : CochainComplex (I ⥤ ModuleCat.{0} S) ℤ)
    (i : I) :
    ((extendDiagramEval I g).inv.app
          ((valuewise (ModuleCat.restrictScalars.{0,0,0} g)).obj (Q.obj K))).app i ≫
        ((derivedEval I (ModuleCat.{0} S)).map
          ((extendDiagramAdj I g).counit.app (Q.obj K))).app i ≫
        ((derivedEvalQ I (ModuleCat.{0} S)).hom.app K).app i =
      (totalDerivedExtensionScalars.{0,0,0} g).functor.map
          (((valuewiseEval (ModuleCat.restrictScalars.{0,0,0} g)).hom.app (Q.obj K)).app i) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).functor.map
          ((ModuleCat.restrictScalars.{0,0,0} g).mapDerivedCategory.map
            (((derivedEvalQ I (ModuleCat.{0} S)).hom.app K).app i)) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).adjunction.counit.app
          (Q.obj (((cofc).obj K).obj i)) := by
  let P := ((restrictValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let L := (totalDerivedExtensionScalars.{0,0,0} g).functor
  let RS := ModuleCat.restrictScalars.{0,0,0} g
  let α := (quotientCompQhIso (I ⥤ ModuleCat.{0} R)).hom.app P
  let β := (valuewiseFactors RS).inv.app K
  have hQ := congrArg (fun f => ((derivedEval I (ModuleCat.{0} S)).map f).app i)
    (extendDiagramAdj_counit_app_Q I g K)
  simp only [Functor.map_comp, NatTrans.comp_app] at hQ
  have hE0 := extendDiagramEval_hom_app_counit I g P
  have hmf : ((extendValues I g).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app P = 𝟙 _ :=
    rfl
  erw [hmf, Qh.map_id, Category.comp_id] at hE0
  have hE := congrArg (fun τ => τ.app i) hE0
  simp only [NatTrans.comp_app, Functor.whiskeringRight_obj_map, Functor.whiskerRight_app] at hE
  rw [← hE] at hQ
  have hnat1 := congrArg (fun τ => τ.app i) ((extendDiagramEval I g).hom.naturality α)
  have hnat2 := congrArg (fun τ => τ.app i) ((extendDiagramEval I g).hom.naturality β)
  simp only [Functor.comp_map, NatTrans.comp_app, Functor.whiskeringRight_obj_map,
    Functor.whiskerRight_app] at hnat1 hnat2
  have hnatQ := congrArg (fun τ => τ.app i)
    ((derivedEvalQ I (ModuleCat.{0} S)).hom.naturality
      (((extendRestrictValuesAdj I g).mapHomologicalComplexAdjunction
        (ComplexShape.up ℤ)).counit.app K))
  simp only [Functor.comp_map, NatTrans.comp_app, Functor.whiskeringRight_obj_map,
    Functor.whiskerRight_app] at hnatQ
  have hquot_map :
      Qh.map ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).map
          (((extendRestrictValuesAdj I g).mapHomologicalComplexAdjunction
            (ComplexShape.up ℤ)).counit.app K)) ≫
        (quotientCompQhIso (I ⥤ ModuleCat.{0} S)).hom.app K =
      (quotientCompQhIso (I ⥤ ModuleCat.{0} S)).hom.app
          (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        Q.map (((extendRestrictValuesAdj I g).mapHomologicalComplexAdjunction
          (ComplexShape.up ℤ)).counit.app K) :=
    (quotientCompQhIso (I ⥤ ModuleCat.{0} S)).hom.naturality _
  have hQ' :
      ((derivedEval I (ModuleCat.{0} S)).map ((extendDiagram I g).map α)).app i ≫
        ((derivedEval I (ModuleCat.{0} S)).map ((extendDiagram I g).map β)).app i ≫
        ((derivedEval I (ModuleCat.{0} S)).map ((extendDiagramAdj I g).counit.app (Q.obj K))).app i =
      ((extendDiagramEval I g).hom.app
          (Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R)
            (ComplexShape.up ℤ)).obj P))).app i ≫
        L.map (((derivedEval I (ModuleCat.{0} R)).map α).app i ≫
          ((derivedEvalQ I (ModuleCat.{0} R)).hom.app P).app i) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).comparison.app (((cofc).obj P).obj i) ≫
        ((derivedEvalQ I (ModuleCat.{0} S)).inv.app
          (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)).app i ≫
        ((derivedEval I (ModuleCat.{0} S)).map
          (Q.map (((extendRestrictValuesAdj I g).mapHomologicalComplexAdjunction
            (ComplexShape.up ℤ)).counit.app K))).app i := by
    erw [hQ]
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    congr 4
    erw [← NatTrans.comp_app, ← (derivedEval I (ModuleCat.{0} S)).map_comp, hquot_map,
      Iso.inv_hom_id_app_assoc]
  have hQ'' := congrArg (· ≫ ((derivedEvalQ I (ModuleCat.{0} S)).hom.app K).app i) hQ'
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc] at hQ''
  erw [hnatQ, ← Category.assoc (((derivedEvalQ I (ModuleCat.{0} S)).inv.app _).app i),
    Iso.inv_hom_id_app_app, Category.id_comp] at hQ''
  have hcmod :
      (totalDerivedExtensionScalars.{0,0,0} g).comparison.app (((cofc).obj P).obj i) ≫
        Q.map ((((cofc).map (((extendRestrictValuesAdj I g).mapHomologicalComplexAdjunction
          (ComplexShape.up ℤ)).counit.app K)).app i)) =
      L.map (RS.mapDerivedCategoryFactors.inv.app (((cofc).obj K).obj i)) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).adjunction.counit.app
          (Q.obj (((cofc).obj K).obj i)) := by
    let comp' : Q ⋙ L ⟶
        (ModuleCat.extendScalars.{0,0,0} g).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q :=
      (totalDerivedExtensionScalars.{0,0,0} g).comparison
    have : L.IsLeftDerivedFunctor comp'
        (HomologicalComplex.quasiIso (ModuleCat.{0} R) (ComplexShape.up ℤ)) :=
      (totalDerivedExtensionScalars.{0,0,0} g).isLeftDerived
    exact (derivedExtensionScalarsAdjunction_counit_app.{0,0,0} g L comp'
      (((cofc).obj K).obj i)).symm
  erw [hcmod] at hQ''
  have hval := congrArg (fun τ => τ.app i) (valuewiseEval_hom_app_Q (I := I) RS K)
  simp only [NatTrans.comp_app, Functor.whiskeringRight_obj_map] at hval
  have hval' :
      ((derivedEval I (ModuleCat.{0} R)).map β).app i ≫
        ((valuewiseEval RS).hom.app (Q.obj K)).app i ≫
        RS.mapDerivedCategory.map (((derivedEvalQ I (ModuleCat.{0} S)).hom.app K).app i) =
      ((derivedEvalQ I (ModuleCat.{0} R)).hom.app P).app i ≫
        RS.mapDerivedCategoryFactors.inv.app (((cofc).obj K).obj i) := by
    erw [hval, ← Category.assoc, ← Category.assoc, ← NatTrans.comp_app,
      ← (derivedEval I (ModuleCat.{0} R)).map_comp, Iso.inv_hom_id_app,
      (derivedEval I (ModuleCat.{0} R)).map_id, NatTrans.id_app, Category.id_comp]
    erw [Category.assoc, Category.assoc, ← RS.mapDerivedCategory.map_comp,
      Iso.inv_hom_id_app_app, RS.mapDerivedCategory.map_id, Category.comp_id]
    rfl
  have hL :
      ((derivedEval I (ModuleCat.{0} S)).map ((extendDiagram I g).map α)).app i ≫
        ((derivedEval I (ModuleCat.{0} S)).map ((extendDiagram I g).map β)).app i =
      ((extendDiagramEval I g).hom.app
          (Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R)
            (ComplexShape.up ℤ)).obj P))).app i ≫
        L.map (((derivedEval I (ModuleCat.{0} R)).map α).app i) ≫
        L.map (((derivedEval I (ModuleCat.{0} R)).map β).app i) ≫
        ((extendDiagramEval I g).inv.app ((valuewise RS).obj (Q.obj K))).app i := by
    have h1' :
        ((derivedEval I (ModuleCat.{0} S)).map ((extendDiagram I g).map α)).app i =
          ((extendDiagramEval I g).hom.app
              (Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R)
                (ComplexShape.up ℤ)).obj P))).app i ≫
            L.map (((derivedEval I (ModuleCat.{0} R)).map α).app i) ≫
            ((extendDiagramEval I g).inv.app (Q.obj P)).app i := by
      apply (cancel_mono (((extendDiagramEval I g).hom.app (Q.obj P)).app i)).mp
      erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_app, Category.comp_id]
      exact hnat1
    have h2' :
        ((derivedEval I (ModuleCat.{0} S)).map ((extendDiagram I g).map β)).app i =
          ((extendDiagramEval I g).hom.app (Q.obj P)).app i ≫
            L.map (((derivedEval I (ModuleCat.{0} R)).map β).app i) ≫
            ((extendDiagramEval I g).inv.app ((valuewise RS).obj (Q.obj K))).app i := by
      apply (cancel_mono (((extendDiagramEval I g).hom.app ((valuewise RS).obj (Q.obj K))).app i)).mp
      erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_app, Category.comp_id]
      exact hnat2
    rw [h1', h2']
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_app_assoc]
  erw [← Category.assoc, hL, Category.assoc, Category.assoc, Category.assoc] at hQ''
  have hcancel := (cancel_epi (((extendDiagramEval I g).hom.app
      (Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R)
        (ComplexShape.up ℤ)).obj P))).app i)).mp hQ''
  rw [L.map_comp] at hcancel
  erw [Category.assoc] at hcancel
  have hcancel2 := (cancel_epi (L.map (((derivedEval I (ModuleCat.{0} R)).map α).app i))).mp
    hcancel
  apply (cancel_epi (L.map (((derivedEval I (ModuleCat.{0} R)).map β).app i))).mp
  erw [hcancel2, ← L.map_comp_assoc, ← hval', L.map_comp_assoc, L.map_comp_assoc]
  rfl

/-- The derived extension-restriction adjunction counit on diagrams commutes with derived
evaluation at every index of the diagram. -/
theorem extendDiagramAdj_counit_eval (Y : DerivedCategory (I ⥤ ModuleCat.{0} S)) (i : I) :
    (evalAt (extendDiagramEval I g) i).inv.app
          ((valuewise (ModuleCat.restrictScalars.{0,0,0} g)).obj Y) ≫
        ((evaluation I (ModuleCat.{0} S)).obj i).mapDerivedCategory.map
          ((extendDiagramAdj I g).counit.app Y) =
      (totalDerivedExtensionScalars.{0,0,0} g).functor.map
          ((evalAt (valuewiseEval (ModuleCat.restrictScalars.{0,0,0} g)) i).hom.app Y) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).adjunction.counit.app
          (((evaluation I (ModuleCat.{0} S)).obj i).mapDerivedCategory.obj Y) := by
  let K := Q.objPreimage Y
  let e : Q.obj K ≅ Y := Q.objObjPreimageIso Y
  let φL := evalAt (extendDiagramEval I g) i
  let φR := evalAt (valuewiseEval (ModuleCat.restrictScalars.{0,0,0} g)) i
  let ES := ((evaluation I (ModuleCat.{0} S)).obj i).mapDerivedCategory
  let ER := ((evaluation I (ModuleCat.{0} R)).obj i).mapDerivedCategory
  let L := (totalDerivedExtensionScalars.{0,0,0} g).functor
  let RS := ModuleCat.restrictScalars.{0,0,0} g
  have hK :
      φL.inv.app ((valuewise RS).obj (Q.obj K)) ≫
          ES.map ((extendDiagramAdj I g).counit.app (Q.obj K)) =
        L.map (φR.hom.app (Q.obj K)) ≫
          (totalDerivedExtensionScalars.{0,0,0} g).adjunction.counit.app (ES.obj (Q.obj K)) := by
    have h := extendDiagramEval_counit_Q_app I g K i
    have hnatc := (totalDerivedExtensionScalars.{0,0,0} g).adjunction.counit.naturality
      ((derivedEvalApp (ModuleCat.{0} S) i).inv.app (Q.obj K) ≫
        ((derivedEvalQ I (ModuleCat.{0} S)).hom.app K).app i)
    dsimp only [Functor.comp_map, Functor.id_map] at hnatc
    have hφL : φL.inv.app ((valuewise RS).obj (Q.obj K)) =
        L.map ((derivedEvalApp (ModuleCat.{0} R) i).inv.app ((valuewise RS).obj (Q.obj K))) ≫
          ((extendDiagramEval I g).inv.app ((valuewise RS).obj (Q.obj K))).app i ≫
          (derivedEvalApp (ModuleCat.{0} S) i).hom.app
            ((extendDiagram I g).obj ((valuewise RS).obj (Q.obj K))) := by
      simp only [φL, evalAt, NatIso.ofComponents_inv_app, Iso.trans_inv, Iso.symm_inv,
        Iso.app_inv, Functor.mapIso_inv, Category.assoc]
      rfl
    have hφR : φR.hom.app (Q.obj K) =
        (derivedEvalApp (ModuleCat.{0} R) i).inv.app ((valuewise RS).obj (Q.obj K)) ≫
          ((valuewiseEval RS).hom.app (Q.obj K)).app i ≫
          RS.mapDerivedCategory.map ((derivedEvalApp (ModuleCat.{0} S) i).hom.app (Q.obj K)) := by
      simp only [φR, evalAt, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom,
        Iso.app_hom, Functor.mapIso_hom]
      rfl
    have hnatd := (derivedEvalApp (ModuleCat.{0} S) i).hom.naturality
      ((extendDiagramAdj I g).counit.app (Q.obj K))
    dsimp only [Functor.comp_map, Functor.id_obj] at hnatd
    apply (cancel_mono ((derivedEvalApp (ModuleCat.{0} S) i).inv.app (Q.obj K) ≫
      ((derivedEvalQ I (ModuleCat.{0} S)).hom.app K).app i)).mp
    rw [hφL, hφR]
    simp only [Category.assoc]
    erw [← Category.assoc ((derivedEvalApp (ModuleCat.{0} S) i).hom.app _), ← hnatd,
      Category.assoc]
    rw [← Category.assoc ((derivedEvalApp (ModuleCat.{0} S) i).hom.app (Q.obj K)),
      Iso.hom_inv_id_app, Category.id_comp]
    change L.map ((derivedEvalApp (ModuleCat.{0} R) i).inv.app ((valuewise RS).obj (Q.obj K))) ≫
      (((extendDiagramEval I g).inv.app ((valuewise RS).obj (Q.obj K))).app i ≫
        ((derivedEval I (ModuleCat.{0} S)).map ((extendDiagramAdj I g).counit.app (Q.obj K))).app i ≫
          ((derivedEvalQ I (ModuleCat.{0} S)).hom.app K).app i) = _
    rw [h]
    erw [← hnatc]
    simp only [L.map_comp, Category.assoc]
    congr 2
    erw [← L.map_comp_assoc, ← RS.mapDerivedCategory.map_comp, Iso.hom_inv_id_app_assoc]
    rfl
  apply (cancel_epi (L.map (ER.map ((valuewise RS).map e.hom)))).mp
  have h1 := φL.inv.naturality ((valuewise RS).map e.hom)
  dsimp only [Functor.comp_map] at h1
  have h2 := φR.hom.naturality e.hom
  dsimp only [Functor.comp_map] at h2
  have h3 := (extendDiagramAdj I g).counit.naturality e.hom
  dsimp only [Functor.comp_map, Functor.id_map] at h3
  have h4 := (totalDerivedExtensionScalars.{0,0,0} g).adjunction.counit.naturality (ES.map e.hom)
  dsimp only [Functor.comp_map, Functor.id_map] at h4
  erw [← Category.assoc, h1, Category.assoc, ← ES.map_comp, h3, ES.map_comp,
    ← Category.assoc, hK, Category.assoc, ← h4, ← Category.assoc, ← L.map_comp, ← h2,
    L.map_comp, Category.assoc]

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103. Taking the adjoint transpose along
`extendDiagramAdj I g` commutes with derived evaluation at every index of the diagram. -/
theorem extendDiagramAdj_homEquiv_symm_eval
    {X : DerivedCategory (I ⥤ ModuleCat.{0} R)} {Y : DerivedCategory (I ⥤ ModuleCat.{0} S)}
    (u : X ⟶ (valuewise (ModuleCat.restrictScalars.{0,0,0} g)).obj Y) (i : I) :
    (evalAt (extendDiagramEval I g) i).inv.app X ≫
        ((evaluation I (ModuleCat.{0} S)).obj i).mapDerivedCategory.map
          (((extendDiagramAdj I g).homEquiv X Y).symm u) =
      ((totalDerivedExtensionScalars.{0,0,0} g).adjunction.homEquiv
          (((evaluation I (ModuleCat.{0} R)).obj i).mapDerivedCategory.obj X)
          (((evaluation I (ModuleCat.{0} S)).obj i).mapDerivedCategory.obj Y)).symm
        (((evaluation I (ModuleCat.{0} R)).obj i).mapDerivedCategory.map u ≫
          (evalAt (valuewiseEval (ModuleCat.restrictScalars.{0,0,0} g)) i).hom.app Y) := by
  let φL := evalAt (extendDiagramEval I g) i
  let φR := evalAt (valuewiseEval (ModuleCat.restrictScalars.{0,0,0} g)) i
  let ES := ((evaluation I (ModuleCat.{0} S)).obj i).mapDerivedCategory
  let ER := ((evaluation I (ModuleCat.{0} R)).obj i).mapDerivedCategory
  let L := (totalDerivedExtensionScalars.{0,0,0} g).functor
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, ES.map_comp, L.map_comp,
    Category.assoc, ← extendDiagramAdj_counit_eval I g Y i, ← Category.assoc]
  have hnat := φL.inv.naturality u
  dsimp only [Functor.comp_map] at hnat
  rw [← Category.assoc, ← hnat, Category.assoc]

/-- Compatibility of the counit of `extendDiagramAdj` with `extendDiagramCounit` on objects
of the homotopy category. -/
theorem extendDiagramAdj_counit_Qh
    (K : CochainComplex (I ⥤ ModuleCat.{0} S) ℤ)
    (c : ((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((restrictValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶ K)
    (hc : ∀ n i, (c.f n).app i =
      (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).counit.app ((K.X n).obj i)) :
    (extendDiagram I g).map
        ((valuewiseFactorsh (ModuleCat.restrictScalars.{0,0,0} g)).inv.app
          ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K)) ≫
      (extendDiagramAdj I g).counit.app
        (Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K)) =
    (extendDiagramCounit I g).app
        (((restrictValues I g).mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K)) ≫
      Qh.map ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).map c) := by
  have hc_eq :
      c = ((extendRestrictValuesAdj I g).mapHomologicalComplexAdjunction
        (ComplexShape.up ℤ)).counit.app K := by
    ext n : 1
    apply NatTrans.ext
    funext i
    exact hc n i
  rw [hc_eq]
  exact extendDiagramAdj_counit_app_Qh I g
    ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K)

end EvaluationCompatibility

end Masullo.Foundations.PrismaticSite.CoherentChange
