module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Adjoint

/-!
# Composition of exact functors on bounded below derived categories

Paper: Complete, Theorem I.3.5.3.1, p. 102. A transformation from a composite of exact functors
is derived on bounded below complexes. Two comparisons of derived functors through commuting
squares paste compatibly with it.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits DerivedCategory.Plus ProperPullback
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Compose

variable {A₁ A₂ A₃ : Type 2} [Category.{1} A₁] [Category.{1} A₂] [Category.{1} A₃]
    [Abelian A₁] [Abelian A₂] [Abelian A₃] (F : A₁ ⥤ A₂) (G : A₂ ⥤ A₃) (H : A₁ ⥤ A₃)
    [F.Additive] [G.Additive] [H.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] (t : F ⋙ G ⟶ H)

/-- The derived transformation from a composite, on bounded below derived categories. -/
@[expose] def exactComposePlus :
    F.mapDerivedCategoryPlus ⋙ G.mapDerivedCategoryPlus ⟶ H.mapDerivedCategoryPlus where
  app X := ObjectProperty.homMk ((exactCompose F G H t).app X.obj)
  naturality X Y f := by
    apply ObjectProperty.hom_ext
    exact (exactCompose F G H t).naturality f.hom

/-- The bounded below transformation is the restriction of the unbounded one. -/
theorem ι_map_exactComposePlus (X : DerivedCategory.Plus A₁) :
    ι.map ((exactComposePlus F G H t).app X) = (exactCompose F G H t).app (ι.obj X) :=
  rfl

/-- The bounded below transformation on the image of a homotopy complex. -/
theorem exactComposePlus_app_Qh (X : HomotopyCategory.Plus A₁) :
    (exactComposePlus F G H t).app (Qh.obj X) ≫ H.mapDerivedCategoryPlusFactorsh.hom.app X =
      G.mapDerivedCategoryPlus.map (F.mapDerivedCategoryPlusFactorsh.hom.app X) ≫
        G.mapDerivedCategoryPlusFactorsh.hom.app (F.mapHomotopyCategoryPlus.obj X) ≫
          Qh.map ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom.app X ≫
            (NatTrans.mapHomotopyCategoryPlus t).app X) := by
  have hr : (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom.app X ≫
      (NatTrans.mapHomotopyCategoryPlus t).app X =
      (NatTrans.mapHomotopyCategoryPlus t).app X := by
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _
  rw [hr]
  apply ObjectProperty.hom_ext
  exact exactCompose_app_Qh F G H t X.obj

/-- The localization isomorphism of an exact functor on a bounded below complex. -/
@[expose] def plusFactor (X : CochainComplex.Plus A₁) :
    F.mapDerivedCategoryPlus.obj (Q.obj X) ⟶ Q.obj (F.mapCochainComplexPlus.obj X) :=
  ObjectProperty.homMk (F.mapDerivedCategoryFactors.hom.app X.obj)

/-- The transformation from a composite on a bounded below complex. -/
@[expose] def composeComplex (X : CochainComplex.Plus A₁) :
    G.mapCochainComplexPlus.obj (F.mapCochainComplexPlus.obj X) ⟶ H.mapCochainComplexPlus.obj X :=
  ObjectProperty.homMk (Y := H.mapCochainComplexPlus.obj X)
    ((NatTrans.mapHomologicalComplex t (.up ℤ)).app X.obj)

/-- The bounded below transformation on the image of a complex. -/
theorem exactComposePlus_app_Q (X : CochainComplex.Plus A₁) :
    (exactComposePlus F G H t).app (Q.obj X) ≫ plusFactor H X =
      G.mapDerivedCategoryPlus.map (plusFactor F X) ≫
        plusFactor G (F.mapCochainComplexPlus.obj X) ≫ Q.map (composeComplex F G H t X) := by
  apply ObjectProperty.hom_ext
  exact exactCompose_app_Q F G H t X.obj

end Compose

section Paste

variable {M₁ M₂ M₃ N₁ N₂ N₃ : Type 2} [Category.{1} M₁] [Category.{1} M₂] [Category.{1} M₃]
    [Category.{1} N₁] [Category.{1} N₂] [Category.{1} N₃]
    [Abelian M₁] [Abelian M₂] [Abelian M₃] [Abelian N₁] [Abelian N₂] [Abelian N₃]
    [EnoughInjectives M₁] [EnoughInjectives M₂] [EnoughInjectives M₃]
    (L₁ : M₁ ⥤ N₁) (L₂ : M₂ ⥤ N₂) (L₃ : M₃ ⥤ N₃) [L₁.Additive] [L₂.Additive] [L₃.Additive]
    (WF : M₁ ⥤ M₂) (WG : M₂ ⥤ M₃) (WH : M₁ ⥤ M₃) (F : N₁ ⥤ N₂) (G : N₂ ⥤ N₃) (H : N₁ ⥤ N₃)
    [WF.Additive] [WG.Additive] [WH.Additive] [F.Additive] [G.Additive] [H.Additive]
    [PreservesFiniteLimits WF] [PreservesFiniteColimits WF]
    [PreservesFiniteLimits WG] [PreservesFiniteColimits WG]
    [PreservesFiniteLimits WH] [PreservesFiniteColimits WH]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (eF : L₁ ⋙ F ⟶ WF ⋙ L₂) (eG : L₂ ⋙ G ⟶ WG ⋙ L₃) (eH : L₁ ⋙ H ⟶ WH ⋙ L₃)
    (t : F ⋙ G ⟶ H) (T : WF ⋙ WG ⟶ WH)

/-- Derived comparisons of two squares paste, on the image of a homotopy complex and after the
derived unit. -/
theorem boundedSquareModel_paste_unit
    (h : ∀ X, t.app (L₁.obj X) ≫ eH.app X =
      G.map (eF.app X) ≫ eG.app (WF.obj X) ≫ L₃.map (T.app X)) (K : HomotopyCategory.Plus M₁) :
    G.mapDerivedCategoryPlus.map (F.mapDerivedCategoryPlus.map
        (L₁.rightDerivedFunctorPlusUnith.app K)) ≫
      G.mapDerivedCategoryPlus.map ((boundedSquareModel L₁ L₂ WF F eF).app (Qh.obj K)) ≫
        (boundedSquareModel L₂ L₃ WG G eG).app (WF.mapDerivedCategoryPlus.obj (Qh.obj K)) ≫
          L₃.rightDerivedFunctorPlus.map ((exactComposePlus WF WG WH T).app (Qh.obj K)) =
    G.mapDerivedCategoryPlus.map (F.mapDerivedCategoryPlus.map
        (L₁.rightDerivedFunctorPlusUnith.app K)) ≫
      (exactComposePlus F G H t).app (L₁.rightDerivedFunctorPlus.obj (Qh.obj K)) ≫
        (boundedSquareModel L₁ L₃ WH H eH).app (Qh.obj K) := by
  let xF := (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (L₁ ⋙ F))).hom.app K ≫
    (NatTrans.mapHomotopyCategoryPlus eF).app K ≫
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (WF ⋙ L₂))).inv.app K
  let K₂ := WF.mapHomotopyCategoryPlus.obj K
  let xG := (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (L₂ ⋙ G))).hom.app K₂ ≫
    (NatTrans.mapHomotopyCategoryPlus eG).app K₂ ≫
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (WG ⋙ L₃))).inv.app K₂
  let xH := (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (L₁ ⋙ H))).hom.app K ≫
    (NatTrans.mapHomotopyCategoryPlus eH).app K ≫
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (WH ⋙ L₃))).inv.app K
  let xT := (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (WF ⋙ WG))).hom.app K ≫
    (NatTrans.mapHomotopyCategoryPlus T).app K
  let K₁ := L₁.mapHomotopyCategoryPlus.obj K
  let xt := (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom.app K₁ ≫
    (NatTrans.mapHomotopyCategoryPlus t).app K₁
  have hx : G.mapHomotopyCategoryPlus.map xF ≫ xG ≫ L₃.mapHomotopyCategoryPlus.map xT =
      xt ≫ xH := by
    obtain ⟨K, hK⟩ := K
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    have hs : (G.mapHomologicalComplex (.up ℤ)).map
          ((NatTrans.mapHomologicalComplex eF (.up ℤ)).app K) ≫
        (NatTrans.mapHomologicalComplex eG (.up ℤ)).app
          ((WF.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (L₃.mapHomologicalComplex (.up ℤ)).map
          ((NatTrans.mapHomologicalComplex T (.up ℤ)).app K) =
        (NatTrans.mapHomologicalComplex t (.up ℤ)).app
          ((L₁.mapHomologicalComplex (.up ℤ)).obj K) ≫
          (NatTrans.mapHomologicalComplex eH (.up ℤ)).app K := by
      apply HomologicalComplex.Hom.ext
      funext i
      exact (h (K.X i)).symm
    apply ObjectProperty.hom_ext
    have eF' : xF.hom = (HomotopyCategory.quotient N₂ (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex eF (.up ℤ)).app K) :=
      (Category.id_comp _).trans (Category.comp_id _)
    have eG' : xG.hom = (HomotopyCategory.quotient N₃ (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex eG (.up ℤ)).app
          ((WF.mapHomologicalComplex (.up ℤ)).obj K)) :=
      (Category.id_comp _).trans (Category.comp_id _)
    have eH' : xH.hom = (HomotopyCategory.quotient N₃ (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex eH (.up ℤ)).app K) :=
      (Category.id_comp _).trans (Category.comp_id _)
    have eT' : xT.hom = (HomotopyCategory.quotient M₃ (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex T (.up ℤ)).app K) := Category.id_comp _
    have et' : xt.hom = (HomotopyCategory.quotient N₃ (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex t (.up ℤ)).app
          ((L₁.mapHomologicalComplex (.up ℤ)).obj K)) := Category.id_comp _
    change (G.mapHomotopyCategory (.up ℤ)).map xF.hom ≫ xG.hom ≫
      (L₃.mapHomotopyCategory (.up ℤ)).map xT.hom = xt.hom ≫ xH.hom
    rw [eF', eG', eH', eT', et']
    exact congrArg (HomotopyCategory.quotient N₃ (.up ℤ)).map hs
  have fF := boundedSquareModel_fac_app L₁ L₂ WF F eF K
  have fG := boundedSquareModel_fac_app L₂ L₃ WG G eG K₂
  have fH := boundedSquareModel_fac_app L₁ L₃ WH H eH K
  have hW := exactComposePlus_app_Qh WF WG WH T K
  have hF := exactComposePlus_app_Qh F G H t K₁
  have n₁ : (boundedSquareModel L₂ L₃ WG G eG).app (WF.mapDerivedCategoryPlus.obj (Qh.obj K)) ≫
      L₃.rightDerivedFunctorPlus.map (WG.mapDerivedCategoryPlus.map
        (WF.mapDerivedCategoryPlusFactorsh.hom.app K)) =
      G.mapDerivedCategoryPlus.map (L₂.rightDerivedFunctorPlus.map
        (WF.mapDerivedCategoryPlusFactorsh.hom.app K)) ≫
        (boundedSquareModel L₂ L₃ WG G eG).app (Qh.obj K₂) :=
    ((boundedSquareModel L₂ L₃ WG G eG).naturality _).symm
  have n₂ : G.mapDerivedCategoryPlus.map (Qh.map xF) ≫ G.mapDerivedCategoryPlusFactorsh.hom.app
      (L₂.mapHomotopyCategoryPlus.obj K₂) =
      G.mapDerivedCategoryPlusFactorsh.hom.app (F.mapHomotopyCategoryPlus.obj K₁) ≫
        Qh.map (G.mapHomotopyCategoryPlus.map xF) :=
    G.mapDerivedCategoryPlusFactorsh.hom.naturality xF
  have n₃ : L₃.rightDerivedFunctorPlusUnith.app (WG.mapHomotopyCategoryPlus.obj K₂) ≫
      L₃.rightDerivedFunctorPlus.map (Qh.map xT) =
      Qh.map (L₃.mapHomotopyCategoryPlus.map xT) ≫
        L₃.rightDerivedFunctorPlusUnith.app (WH.mapHomotopyCategoryPlus.obj K) :=
    (L₃.rightDerivedFunctorPlusUnith.naturality xT).symm
  have n₄ : G.mapDerivedCategoryPlus.map (F.mapDerivedCategoryPlus.map
        (L₁.rightDerivedFunctorPlusUnith.app K)) ≫
      (exactComposePlus F G H t).app (L₁.rightDerivedFunctorPlus.obj (Qh.obj K)) =
      (exactComposePlus F G H t).app (Qh.obj K₁) ≫
        H.mapDerivedCategoryPlus.map (L₁.rightDerivedFunctorPlusUnith.app K) :=
    (exactComposePlus F G H t).naturality (L₁.rightDerivedFunctorPlusUnith.app K)
  have fF' : G.mapDerivedCategoryPlus.map (F.mapDerivedCategoryPlus.map
        (L₁.rightDerivedFunctorPlusUnith.app K)) ≫
      G.mapDerivedCategoryPlus.map ((boundedSquareModel L₁ L₂ WF F eF).app (Qh.obj K)) ≫
        G.mapDerivedCategoryPlus.map (L₂.rightDerivedFunctorPlus.map
          (WF.mapDerivedCategoryPlusFactorsh.hom.app K)) =
      G.mapDerivedCategoryPlus.map (F.mapDerivedCategoryPlusFactorsh.hom.app K₁) ≫
        G.mapDerivedCategoryPlus.map (Qh.map xF) ≫
          G.mapDerivedCategoryPlus.map (L₂.rightDerivedFunctorPlusUnith.app K₂) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg G.mapDerivedCategoryPlus.map fF
  rw [← cancel_mono (L₃.rightDerivedFunctorPlus.map (WH.mapDerivedCategoryPlusFactorsh.hom.app K))]
  trans G.mapDerivedCategoryPlus.map (F.mapDerivedCategoryPlusFactorsh.hom.app K₁) ≫
    G.mapDerivedCategoryPlusFactorsh.hom.app (F.mapHomotopyCategoryPlus.obj K₁) ≫
      Qh.map (xt ≫ xH) ≫ L₃.rightDerivedFunctorPlusUnith.app (WH.mapHomotopyCategoryPlus.obj K)
  · simp only [Category.assoc]
    rw [← L₃.rightDerivedFunctorPlus.map_comp, hW, L₃.rightDerivedFunctorPlus.map_comp,
      L₃.rightDerivedFunctorPlus.map_comp, reassoc_of% n₁, reassoc_of% fF']
    rw [reassoc_of% fG, n₃, reassoc_of% n₂, ← hx,
      Qh.map_comp (G.mapHomotopyCategoryPlus.map xF), Qh.map_comp xG]
    simp only [Category.assoc]
    rfl
  · simp only [Category.assoc]
    rw [reassoc_of% n₄, fH, reassoc_of% hF, Qh.map_comp xt]
    simp only [Category.assoc]
    rfl

/-- Derived comparisons of two squares paste along a transformation of exact functors. -/
theorem boundedSquareModel_paste
    (h : ∀ X, t.app (L₁.obj X) ≫ eH.app X =
      G.map (eF.app X) ≫ eG.app (WF.obj X) ≫ L₃.map (T.app X)) (K : DerivedCategory.Plus M₁) :
    G.mapDerivedCategoryPlus.map ((boundedSquareModel L₁ L₂ WF F eF).app K) ≫
        (boundedSquareModel L₂ L₃ WG G eG).app (WF.mapDerivedCategoryPlus.obj K) ≫
          L₃.rightDerivedFunctorPlus.map ((exactComposePlus WF WG WH T).app K) =
      (exactComposePlus F G H t).app (L₁.rightDerivedFunctorPlus.obj K) ≫
        (boundedSquareModel L₁ L₃ WH H eH).app K := by
  let T₁ : L₁.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus ⋙ G.mapDerivedCategoryPlus ⟶
      WH.mapDerivedCategoryPlus ⋙ L₃.rightDerivedFunctorPlus :=
    Functor.whiskerRight (boundedSquareModel L₁ L₂ WF F eF) G.mapDerivedCategoryPlus ≫
      Functor.whiskerLeft WF.mapDerivedCategoryPlus (boundedSquareModel L₂ L₃ WG G eG) ≫
        Functor.whiskerRight (exactComposePlus WF WG WH T) L₃.rightDerivedFunctorPlus
  let T₂ : L₁.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus ⋙ G.mapDerivedCategoryPlus ⟶
      WH.mapDerivedCategoryPlus ⋙ L₃.rightDerivedFunctorPlus :=
    Functor.whiskerLeft L₁.rightDerivedFunctorPlus (exactComposePlus F G H t) ≫
      boundedSquareModel L₁ L₃ WH H eH
  have hT : T₁ = T₂ := by
    apply Functor.rightDerived_ext
      (L₁.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus ⋙ G.mapDerivedCategoryPlus)
      (Functor.whiskerRight L₁.rightDerivedFunctorPlusUnith
        (F.mapDerivedCategoryPlus ⋙ G.mapDerivedCategoryPlus))
      (HomotopyCategory.Plus.quasiIso M₁)
    apply NatTrans.ext
    funext X
    exact boundedSquareModel_paste_unit L₁ L₂ L₃ WF WG WH F G H eF eG eH t T h X
  exact NatTrans.congr_app hT K

end Paste

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
