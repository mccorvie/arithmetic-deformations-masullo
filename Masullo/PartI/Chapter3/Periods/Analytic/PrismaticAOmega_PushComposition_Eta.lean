module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Represents

/-!
# Composition of reindexings of diagram décalage

Paper: Complete, Theorem I.3.5.3.1, p. 102. Reindexing diagrams commutes with décalage by the
identity on complexes of sections. A transformation of derived functors represented by a
transformation of functors on complexes is determined by the latter, so these comparisons
compose.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor
open ProperPullback Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

section Lift

variable {A₁ A₂ : Type 2} [Category.{1} A₁] [Category.{1} A₂] [Abelian A₁] [Abelian A₂]
    (F : A₁ ⥤ A₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {k : CochainComplex A₁ ℤ ⥤ CochainComplex A₁ ℤ} {l : CochainComplex A₂ ℤ ⥤ CochainComplex A₂ ℤ}

/-- Lift to derived categories a commutation of an exact functor with functors on complexes. -/
@[expose] def liftSquare
    (hk : (HomologicalComplex.quasiIso A₁ (.up ℤ)).IsInvertedBy (k ⋙ Q))
    (hl : (HomologicalComplex.quasiIso A₂ (.up ℤ)).IsInvertedBy (l ⋙ Q))
    (e : k ⋙ F.mapHomologicalComplex (.up ℤ) ≅ F.mapHomologicalComplex (.up ℤ) ⋙ l) :
    Localization.lift _ hk Q ⋙ F.mapDerivedCategory ≅
    F.mapDerivedCategory ⋙ Localization.lift _ hl Q := by
  let α := Localization.fac _ hk Q
  let β := Localization.fac _ hl Q
  refine Localization.liftNatIso Q (HomologicalComplex.quasiIso A₁ (.up ℤ))
    (Q ⋙ Localization.lift _ hk Q ⋙ F.mapDerivedCategory)
    (Q ⋙ F.mapDerivedCategory ⋙ Localization.lift _ hl Q)
    (Localization.lift _ hk Q ⋙ F.mapDerivedCategory)
    (F.mapDerivedCategory ⋙ Localization.lift _ hl Q) ?_
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight α F.mapDerivedCategory ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ F.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e Q ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ β.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.mapDerivedCategoryFactors.symm _ ≪≫
    Functor.associator _ _ _

/-- The lifted commutation is represented by the given one on complexes. -/
theorem represents_liftSquare
    (hk : (HomologicalComplex.quasiIso A₁ (.up ℤ)).IsInvertedBy (k ⋙ Q))
    (hl : (HomologicalComplex.quasiIso A₂ (.up ℤ)).IsInvertedBy (l ⋙ Q))
    (e : k ⋙ F.mapHomologicalComplex (.up ℤ) ≅ F.mapHomologicalComplex (.up ℤ) ⋙ l) :
    Represents (compFac (Localization.fac _ hk Q) F.mapDerivedCategoryFactors)
      (compFac F.mapDerivedCategoryFactors (Localization.fac _ hl Q))
      (liftSquare F hk hl e).hom e.hom := by
  intro K
  rw [compFac_hom_app, compFac_hom_app, liftSquare]
  dsimp only
  rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  let α := Localization.fac _ hk Q
  let β := Localization.fac _ hl Q
  change (𝟙 _ ≫ (𝟙 _ ≫ F.mapDerivedCategory.map (α.hom.app K) ≫ 𝟙 _ ≫
    F.mapDerivedCategoryFactors.hom.app (k.obj K) ≫ 𝟙 _ ≫ Q.map (e.hom.app K) ≫ 𝟙 _ ≫
    β.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫ 𝟙 _ ≫
    (Localization.lift _ hl Q).map (F.mapDerivedCategoryFactors.inv.app K) ≫ 𝟙 _) ≫ 𝟙 _) ≫ _ = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Functor.map_comp_assoc (Localization.lift _ hl Q), Iso.inv_hom_id_app]
  have hi (y : (Localization.lift _ hl Q).obj (Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K)) ⟶
      Q.obj (l.obj ((F.mapHomologicalComplex (.up ℤ)).obj K))) :
      (Localization.lift _ hl Q).map (𝟙 _) ≫ y = y :=
    (congrArg (fun z => z ≫ y) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
  refine congrArg (fun z => _ ≫ z) (congrArg (fun z => _ ≫ z) ?_)
  exact (congrArg (fun z => Q.map (e.hom.app K) ≫ β.inv.app _ ≫ z) (hi _)).trans
    ((congrArg (fun z => _ ≫ z) (β.inv_hom_id_app _)).trans (Category.comp_id _))

end Lift

section Diagrams

variable {S T : Type 1} [SmallCategory S] [SmallCategory T] (A : Type 1) [CommRing A]
    (u : T ⥤ S) (L : CochainComplex (ModuleCat.{1} A) ℤ ⥤ CochainComplex (ModuleCat.{1} A) ℤ)

local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F

/-- Apply an endofunctor of complexes at each object of a diagram. -/
@[expose] def applyDiagram (S : Type 1) [SmallCategory S] :
    CochainComplex (S ⥤ ModuleCat.{1} A) ℤ ⥤ CochainComplex (S ⥤ ModuleCat.{1} A) ℤ :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex ⋙
    (Functor.whiskeringRight _ _ _).obj L ⋙ assembleComplex S

/-- Applying a functor to each complex commutes strictly with reindexing. -/
@[expose] def applyReindex :
    applyDiagram A L S ⋙ H ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj u) ≅
      H ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj u) ⋙ applyDiagram A L T :=
  Iso.refl _

/-- An endofunctor of complexes whose application to diagrams preserves quasi-isomorphisms. -/
@[expose] def Inverts : Prop := ∀ (S : Type 1) [SmallCategory S],
  (HomologicalComplex.quasiIso (S ⥤ ModuleCat.{1} A) (.up ℤ)).IsInvertedBy (applyDiagram A L S ⋙ Q)

end Diagrams

section Presheaves

variable {C B T : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T] (A : Type 1)
    [CommRing A] (u : C ⥤ B) (v : B ⥤ T) (w : C ⥤ T) (e : u ⋙ v ≅ w)
    (L : CochainComplex (ModuleCat.{1} A) ℤ ⥤ CochainComplex (ModuleCat.{1} A) ℤ)

/-- Restriction of diagrams of modules along a functor. -/
local notation "ρ" X:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) X
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F

/-- Apply an endofunctor of complexes to a presheaf, with the adjusted indexing universe. -/
@[expose] def applyPresheaf (C : Type 1) [Category.{0} C] :
    CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ ⥤ CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ :=
  H (ρ (AsSmall.down : AsSmall.{1} Cᵒᵖ ⥤ Cᵒᵖ)) ⋙ applyDiagram A L (AsSmall.{1} Cᵒᵖ) ⋙
    H (ρ (AsSmall.up : Cᵒᵖ ⥤ AsSmall.{1} Cᵒᵖ))

/-- The derived functor of a pointwise endofunctor of complexes of presheaves. -/
@[expose] def derivedPresheaf (hL : Inverts A L) (C : Type 1) [Category.{0} C] :
    DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A) :=
  D (ρ (AsSmall.down : AsSmall.{1} Cᵒᵖ ⥤ Cᵒᵖ)) ⋙ Localization.lift _ (hL (AsSmall.{1} Cᵒᵖ)) Q ⋙
    D (ρ (AsSmall.up : Cᵒᵖ ⥤ AsSmall.{1} Cᵒᵖ))

/-- The factorization of the derived functor through complexes. -/
@[expose] def presheafFac (hL : Inverts A L) (C : Type 1) [Category.{0} C] :
    Q ⋙ derivedPresheaf A L hL C ≅ applyPresheaf A L C ⋙ Q :=
  compFac (φ (ρ (AsSmall.down : AsSmall.{1} Cᵒᵖ ⥤ Cᵒᵖ)))
    (compFac (Localization.fac _ (hL (AsSmall.{1} Cᵒᵖ)) Q)
      (φ (ρ (AsSmall.up : Cᵒᵖ ⥤ AsSmall.{1} Cᵒᵖ))))

/-- Pointwise endofunctors commute strictly with reindexing of presheaves. -/
@[expose] def applyPresheafReindex :
    H (ρ u.op) ⋙ applyPresheaf A L C ≅ applyPresheaf A L B ⋙ H (ρ u.op) :=
  Iso.refl _

/-- Pass a commutation with reindexing through the two changes of indexing universe. -/
@[expose] def derivedPresheafPaste (hL : Inverts A L)
    (z : Localization.lift _ (hL (AsSmall.{1} Bᵒᵖ)) Q ⋙
        D (ρ (AsSmall.down ⋙ u.op ⋙ AsSmall.up : AsSmall.{1} Cᵒᵖ ⥤ AsSmall.{1} Bᵒᵖ)) ≅
      D (ρ (AsSmall.down ⋙ u.op ⋙ AsSmall.up : AsSmall.{1} Cᵒᵖ ⥤ AsSmall.{1} Bᵒᵖ)) ⋙
        Localization.lift _ (hL (AsSmall.{1} Cᵒᵖ)) Q) :
    D (ρ u.op) ⋙ derivedPresheaf A L hL C ≅ derivedPresheaf A L hL B ⋙ D (ρ u.op) :=
  let v : AsSmall.{1} Cᵒᵖ ⥤ AsSmall.{1} Bᵒᵖ := AsSmall.down ⋙ u.op ⋙ AsSmall.up
  let R := (ρ u.op)
  let S := (ρ v)
  let i := (ρ (AsSmall.down : AsSmall.{1} Cᵒᵖ ⥤ Cᵒᵖ))
  let j := (ρ (AsSmall.down : AsSmall.{1} Bᵒᵖ ⥤ Bᵒᵖ))
  let r := (ρ (AsSmall.up : Cᵒᵖ ⥤ AsSmall.{1} Cᵒᵖ))
  let s := (ρ (AsSmall.up : Bᵒᵖ ⥤ AsSmall.{1} Bᵒᵖ))
  let a : D R ⋙ D i ≅ D j ⋙ D S :=
    (Functor.mapDerivedCategoryCompIso R i).trans (Functor.mapDerivedCategoryCompIso j S).symm
  let b : D S ⋙ D r ≅ D s ⋙ D R :=
    (Functor.mapDerivedCategoryCompIso S r).trans (Functor.mapDerivedCategoryCompIso s R).symm
  let b' := z.symm
  let d := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight b' (D r) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ b ≪≫ (Functor.associator _ _ _).symm
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ d ≪≫ (Functor.associator _ _ _).symm

/-- Reindexing of the derived functor of a pointwise endofunctor. -/
@[expose] def derivedPresheafReindex (hL : Inverts A L) :
    D (ρ u.op) ⋙ derivedPresheaf A L hL C ≅ derivedPresheaf A L hL B ⋙ D (ρ u.op) :=
  derivedPresheafPaste A u L hL (liftSquare _ (hL _) (hL _) (applyReindex A _ L))

/-- Reindexing of the derived functor is represented by the strict reindexing of complexes. -/
theorem represents_derivedPresheafReindex (hL : Inverts A L) :
    Represents (compFac (φ (ρ u.op)) (presheafFac A L hL C))
      (compFac (presheafFac A L hL B) (φ (ρ u.op))) (derivedPresheafReindex A u L hL).hom
      (applyPresheafReindex A u L).hom := by
  let v : AsSmall.{1} Cᵒᵖ ⥤ AsSmall.{1} Bᵒᵖ := AsSmall.down ⋙ u.op ⋙ AsSmall.up
  let R := (ρ u.op)
  let S := (ρ v)
  let i := (ρ (AsSmall.down : AsSmall.{1} Cᵒᵖ ⥤ Cᵒᵖ))
  let j := (ρ (AsSmall.down : AsSmall.{1} Bᵒᵖ ⥤ Bᵒᵖ))
  let r := (ρ (AsSmall.up : Cᵒᵖ ⥤ AsSmall.{1} Cᵒᵖ))
  let s := (ρ (AsSmall.up : Bᵒᵖ ⥤ AsSmall.{1} Bᵒᵖ))
  let sa : H R ⋙ H i ≅ H j ⋙ H S :=
    (Functor.mapHomologicalComplexCompIso (Iso.refl (R ⋙ i)) (.up ℤ)).trans
      (Functor.mapHomologicalComplexCompIso (Iso.refl (j ⋙ S)) (.up ℤ)).symm
  let sb : H S ⋙ H r ≅ H s ⋙ H R :=
    (Functor.mapHomologicalComplexCompIso (Iso.refl (S ⋙ r)) (.up ℤ)).trans
      (Functor.mapHomologicalComplexCompIso (Iso.refl (s ⋙ R)) (.up ℤ)).symm
  have ha : Represents (compFac (φ R) (φ i)) (compFac (φ j) (φ S))
      ((Functor.mapDerivedCategoryCompIso R i).trans
        (Functor.mapDerivedCategoryCompIso j S).symm).hom sa.hom :=
    (represents_comp R i).comp (represents_comp j S).symm
  have hb : Represents (compFac (φ S) (φ r)) (compFac (φ s) (φ R))
      ((Functor.mapDerivedCategoryCompIso S r).trans
        (Functor.mapDerivedCategoryCompIso s R).symm).hom sb.hom :=
    (represents_comp S r).comp (represents_comp s R).symm
  have hc := (represents_liftSquare S (hL (AsSmall.{1} Bᵒᵖ)) (hL (AsSmall.{1} Cᵒᵖ))
    (applyReindex A v L)).symm
  have he := represents_paste ha (represents_paste
    (a := (liftSquare S (hL (AsSmall.{1} Bᵒᵖ)) (hL (AsSmall.{1} Cᵒᵖ)) (applyReindex A v L)).symm)
    (s := (applyReindex A v L).symm) hc hb)
  refine he.congr ?_
  apply NatTrans.ext
  funext K
  apply HomologicalComplex.Hom.ext
  funext n
  apply NatTrans.ext
  funext c
  exact congrArg (fun z => HomologicalComplex.Hom.f z n) (L.map_id
    ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj K).obj (u.op.obj c)))

/-- The transformation of diagrams attached to a comparison of functors. -/
@[expose] def reindexMap : (ρ w.op) ⟶ (ρ v.op) ⋙ (ρ u.op) :=
  (Functor.whiskeringLeft _ _ _).map (NatTrans.op e.hom)

/-- Reindexing of a pointwise derived functor respects composition. -/
theorem derivedPresheafReindex_comp (hL : Inverts A L) :
    (derivedPresheafReindex A w L hL).hom ≫ Functor.whiskerLeft (derivedPresheaf A L hL T)
        (exactTransfer (ρ v.op) (ρ u.op) (ρ w.op) (reindexMap A u v w e)) =
      (Functor.whiskerRight (exactTransfer (ρ v.op) (ρ u.op) (ρ w.op) (reindexMap A u v w e))
        (derivedPresheaf A L hL C) ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (D (ρ v.op)) (derivedPresheafReindex A u L hL).hom ≫
          (Functor.associator _ _ _).inv ≫
            Functor.whiskerRight (derivedPresheafReindex A v L hL).hom (D (ρ u.op)) ≫
              (Functor.associator _ _ _).hom) := by
  have hr := represents_exactTransfer (ρ v.op) (ρ u.op)
    (ρ w.op) (reindexMap A u v w e)
  have hu := represents_derivedPresheafReindex A u L hL
  have hv := represents_derivedPresheafReindex A v L hL
  have hw := represents_derivedPresheafReindex A w L hL
  have hl := hw.comp (hr.whiskerLeft (presheafFac A L hL T))
  have hk := (hr.whiskerRight (presheafFac A L hL C)).comp ((represents_associator _ _ _).comp
    ((hu.whiskerLeft (φ (ρ v.op))).comp ((represents_associator _ _ _).symm.comp
      ((hv.whiskerRight (φ (ρ u.op))).comp (represents_associator _ _ _)))))
  refine hl.ext (hk.congr ?_)
  apply NatTrans.ext
  funext K
  apply HomologicalComplex.Hom.ext
  funext n
  apply NatTrans.ext
  funext c
  rfl

end Presheaves

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
