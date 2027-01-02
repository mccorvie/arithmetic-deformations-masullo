module

public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalagePeriods
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Eta
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Ready
import Masullo.PartI.Chapter3.Periods.Analytic.FormalCoverPullbackCompatibility
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactCompositionQhComparison

/-!
# Direct comparison of the fixed-frame map with the data of BS Theorem 17.2

Paper: Complete I.3.5.3.1, p. 102; BS Theorem 17.2, pp. 117–120; BMS
Theorem 9.4(iii), p. 70.

* `removeEta` removes the décalage after inverting μ, with a formula on complexes.
* `fixedFrame_localized` computes every fixed-frame map after inverting μ, up to
  an endomorphism `legTwoDefect` that does not depend on the frame or on the map.
* `limitProjection` is the projection of the unbounded derived limit to a vertex.
  It is compatible with restrictions and with all refinements.
* `affineIsoOfCoherent_natural` deduces naturality on affines from the coherent
  comparison, and `combined_iff_coherent` removes the affine and agreement fields.
* `FixedFrameObligations` and `CoherentMapData` state what remains to be proved.

The two hypotheses `FixedFrameUnfolded` and `LimitNormalized` are definitional
equations of upstream declarations whose bodies are not exposed. No theorem
of the literature is used here.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison

open CategoryTheory Limits DerivedCategory Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard

section Generic

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {F G : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The derived transformation on a complex up to homotopy is the degreewise one. -/
private theorem mapDerived_app_Qh (t : F ⟶ G) (k : HomotopyCategory A (.up ℤ)) :
    (NatTrans.mapDerivedCategory t).app (Qh.obj k) ≫ G.mapDerivedCategoryFactorsh.hom.app k =
      F.mapDerivedCategoryFactorsh.hom.app k ≫
        Qh.map ((NatTrans.mapHomotopyCategory t (.up ℤ)).app k) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective k
  refine (cancel_mono ((quotientCompQhIso B).hom.app
    ((G.mapHomologicalComplex (.up ℤ)).obj K))).mp ?_
  have h₁ := mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso F K
  have h₂ := mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso G K
  have h₃ := (quotientCompQhIso B).hom.naturality
    ((NatTrans.mapHomologicalComplex t (.up ℤ)).app K)
  have h₄ : (NatTrans.mapDerivedCategory t).app (Q.obj K) ≫
      G.mapDerivedCategoryFactors.hom.app K = F.mapDerivedCategoryFactors.hom.app K ≫
        Q.map ((NatTrans.mapHomologicalComplex t (.up ℤ)).app K) := by
    rw [NatTrans.mapDerivedCategory_app_Q_obj, Category.assoc, Category.assoc,
      Iso.inv_hom_id_app]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  refine ((NatTrans.mapDerivedCategory t).naturality_assoc
    ((quotientCompQhIso A).hom.app K) _).symm.trans ?_
  refine (congrArg (_ ≫ ·) h₄).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h₃).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _))

end Generic

section Paste

variable {C D : Type*} [Category* C] [Category* D] (E : C ⥤ D)

private theorem pasteProjection {X₀ X₁ L₁ L₂ S : D} {P P' : C}
    (r : X₀ ⟶ X₁) (e : X₁ ⟶ L₁) (l : L₁ ⟶ L₂) (y : L₂ ⟶ E.obj P') (m : E.obj P' ⟶ S)
    (a : P ⟶ P') (b : P' ⟶ P) (x : L₁ ⟶ E.obj P) {Z : D} (u : X₁ ⟶ Z) (v : Z ⟶ E.obj P)
    (v' : E.obj P ⟶ Z) (t : Z ⟶ S)
    (h₁ : l ≫ y = x ≫ E.map a) (h₂ : e ≫ x = u ≫ v) (h₃ : m = E.map b ≫ v' ≫ t)
    (hab : a ≫ b = 𝟙 _) (hv : v ≫ v' = 𝟙 _) :
    r ≫ e ≫ l ≫ y ≫ m = r ≫ u ≫ t := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, ← E.map_comp_assoc, hab, E.map_id, Category.id_comp,
    reassoc_of% hv]

private theorem pasteEvaluation {P P' P'' : C} {S₁ S₂ S₃ T₁ T₂ : D}
    (φ : P ⟶ P') (g : P' ⟶ P'') (F₂ : E.obj P'' ⟶ S₂) (l : S₂ ⟶ T₁) (F₁ : E.obj P' ⟶ S₁)
    (c : S₁ ⟶ S₂) (F₃ : S₁ ⟶ S₃) (F₃' : S₃ ⟶ S₁) (l' : S₁ ⟶ T₂) (m : T₂ ⟶ T₁)
    (k : E.obj P ⟶ S₃)
    (h₁ : E.map g ≫ F₂ = F₁ ≫ c) (h₂ : c ≫ l = l' ≫ m) (h₃ : k = E.map φ ≫ F₁ ≫ F₃)
    (hF : F₃ ≫ F₃' = 𝟙 _) :
    E.map (φ ≫ g) ≫ F₂ ≫ l = k ≫ (F₃' ≫ l') ≫ m := by
  rw [h₃, E.map_comp, Category.assoc, reassoc_of% h₁, h₂, Category.assoc, Category.assoc,
    Category.assoc, reassoc_of% hF]

private theorem pasteRestrict {X Y Y' Z Z' : D} (x : X ⟶ Y) (n : Y ⟶ Y') (a : Y ⟶ Z)
    (a' : Y' ⟶ Z') (m : Z ⟶ Z') (y : X ⟶ Y') (h₁ : n ≫ a' = a ≫ m) (h₂ : x ≫ n = y) :
    (x ≫ a) ≫ m = y ≫ a' := by
  rw [Category.assoc, ← h₁, reassoc_of% h₂]

private theorem pastePull {X Y Z P Q R S T : D} (u : X ⟶ Y) (v : Y ⟶ Z) (x : Z ⟶ P) (a : P ⟶ Q)
    (y : Y ⟶ R) (e : R ⟶ P) (i : R ⟶ S) (a' : S ⟶ T) (m : T ⟶ Q) (z : X ⟶ S)
    (h₁ : v ≫ x = y ≫ e) (h₂ : e ≫ a = i ≫ a' ≫ m) (h₃ : u ≫ y ≫ i = z) :
    u ≫ v ≫ x ≫ a = (z ≫ a') ≫ m := by
  rw [reassoc_of% h₁, h₂, ← h₃]
  simp only [Category.assoc]

private theorem pasteUnique {X Y Y' Z T T' : D} (x x' : X ⟶ Y) (y : Y ⟶ Z) (w : Z ⟶ Y')
    (w' : Y' ⟶ Z) (y' : Z ⟶ Y) (x'' : Y ⟶ X) (t : X ⟶ T) (t' : T ⟶ T')
    (h₁ : x = x') (h₂ : w ≫ w' = 𝟙 _) (h₃ : y ≫ y' = 𝟙 _) (h₄ : x ≫ x'' = 𝟙 _) :
    (x' ≫ y) ≫ w ≫ w' ≫ y' ≫ x'' ≫ t ≫ t' = t ≫ t' := by
  rw [Category.assoc, reassoc_of% h₂, reassoc_of% h₃, ← h₁, reassoc_of% h₄]

private theorem pasteNatural {LE LB L' SE SB S W W' FE FB : D}
    {eE : LE ⟶ W} {rE' : W ⟶ SE} {rE : SE ⟶ W} {aE : SE ⟶ FE} {cE : LE ⟶ FE}
    {eB : LB ⟶ W'} {rB' : W' ⟶ SB} {rB : SB ⟶ W'} {aB : SB ⟶ FB} {cB : LB ⟶ FB}
    {l : LE ⟶ L'} {m : L' ⟶ LB} {P : FE ⟶ FB} {z : W ⟶ S} {k : S ⟶ W'} {et : LE ⟶ S}
    {v : SE ⟶ SB} (he : IsIso eE) (hE : eE ≫ rE' ≫ aE = cE) (hB : eB ≫ rB' ≫ aB = cB)
    (hN : l ≫ m ≫ cB = cE ≫ P) (hev : l ≫ m ≫ eB = et ≫ k) (het : eE ≫ z = et)
    (hq : v ≫ rB = rE ≫ z ≫ k) (h₁ : rE' ≫ rE = 𝟙 _) (h₂ : rE ≫ rE' = 𝟙 _)
    (h₃ : rB ≫ rB' = 𝟙 _) : v ≫ aB = aE ≫ P := by
  have : IsIso rE' := ⟨rE, h₁, h₂⟩
  have hv : v = rE ≫ z ≫ k ≫ rB' := by
    rw [← Category.comp_id v, ← h₃, reassoc_of% hq]
  apply (cancel_epi (eE ≫ rE')).mp
  rw [Category.assoc, Category.assoc, hv]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% het, ← reassoc_of% hev, hB, hN, ← hE]
  simp only [Category.assoc]

private theorem pasteLocalized {X Y Z V : C} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ V)
    {A B' : D} (l : E.obj V ⟶ B') (r : E.obj Y ⟶ A) (r' : E.obj Z ⟶ B') (g' : A ⟶ B')
    (d : B' ⟶ B') (h₁ : E.map g ≫ r' = r ≫ g') (h₂ : r' ≫ d = E.map k ≫ l) :
    E.map ((f ≫ g) ≫ k) ≫ l = E.map f ≫ r ≫ g' ≫ d := by
  rw [E.map_comp, E.map_comp, Category.assoc, Category.assoc, ← h₂, reassoc_of% h₁]

private theorem pasteSource {X Y Z V K K' T' : C} (q : X ⟶ Y) (a : Y ⟶ V) (f : Y ⟶ Z)
    (r : E.obj Z ⟶ E.obj K) (i : K ⟶ K') (m : K' ⟶ T') (g : K ⟶ T') (l : E.obj V ⟶ E.obj T')
    (t : X ⟶ K') (h₁ : E.map a ≫ l = E.map f ≫ r ≫ E.map g ≫ 𝟙 _)
    (h₂ : E.map (q ≫ f) ≫ r ≫ E.map i = E.map t) (h₃ : i ≫ m = g) :
    E.map (q ≫ a) ≫ l = E.map (t ≫ m) := by
  rw [E.map_comp, Category.assoc, h₁, E.map_comp t m, ← h₂, ← h₃]
  simp only [E.map_comp, Category.assoc, Category.comp_id]

end Paste

section RemoveEta

open Masullo.ADI.Scholze InvertMu

variable {R : Type 1} [CommRing R] (x : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away x S]

local notation "L" => localizeModules x S

private theorem extendAdditive (T : Type 1) [CommRing T] (f : R →+* T) :
    (ModuleCat.extendScalars.{1,1,1} f).Additive := by
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).isLeftAdjoint
  exact (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).left_adjoint_additive

local instance (priority := 10000) directExtendAdditive :
    (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).Additive := extendAdditive S _

/-- Localization of modules away from `x` on a strict complex is termwise scalar extension. -/
@[expose] def localizeFactors :
    (Q : CochainComplex (ModuleCat.{1} R) ℤ ⥤ DerivedCategory (ModuleCat.{1} R)) ⋙
      localizeModules x S ≅
      (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).mapHomologicalComplex (.up ℤ) ⋙
        (Q : CochainComplex (ModuleCat.{1} S) ℤ ⥤ DerivedCategory (ModuleCat.{1} S)) := by
  have := localizationLex x S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  exact (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).mapDerivedCategoryFactors

/-- Paper: Complete A.7.6.11, p. 595. Derived décalage becomes the identity functor
after inverting its parameter. On complexes this is the first projection of the pair model. -/
def moduleRemoveEta : moduleLEta x ⋙ L ≅ L :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso (ModuleCat.{1} R) (.up ℤ))
    (Q ⋙ moduleLEta x ⋙ L) (Q ⋙ L) (moduleLEta x ⋙ L) L
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (moduleLEtaFactors x) L ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (etaComplex x) (localizeFactors x S) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (etaIso x S) Q ≪≫
      (localizeFactors x S).symm)

/-- The defining formula of `moduleRemoveEta` on a strict complex. -/
theorem moduleRemoveEta_hom_app_Q (K : CochainComplex (ModuleCat.{1} R) ℤ) :
    (moduleRemoveEta x S).hom.app (Q.obj K) =
      (L).map ((moduleLEtaFactors x).hom.app K) ≫
        (localizeFactors x S).hom.app ((etaComplex x).obj K) ≫
        Q.map ((etaIso x S).hom.app K) ≫ (localizeFactors x S).inv.app K := by
  rw [moduleRemoveEta, Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  erw [Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]

end RemoveEta

section Large

open InvertMu GlobalComparison Masullo.ADI.Scholze Masullo.Complete.EInfinity.BEDecalage

variable {R : Type} [CommRing R] (x : ULift.{1} R)

private def cancelLarge :
    (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := R)).toRingHom).mapDerivedCategory ≅
        𝟭 _ :=
  Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{1} (largeUp R))
    (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := R)).toRingHom) ≪≫
    Functor.mapDerivedCategoryIdIso (ModuleCat.{1} (ULift.{1} R))

/-- Paper: Complete I.3.5.3.2, p. 103. The natural isomorphism removing the décalage
`Lη_μ` on large modules over the original ring after μ is inverted. It uses neither
acyclicity nor any comparison with sheaves. -/
def removeEta : largeModuleLEta R x.down ⋙ invertMu x ≅ invertMu x :=
  let V := (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := R)).toRingHom).mapDerivedCategory
  let L := localizeModules x (Localization.Away x)
  Functor.isoWhiskerLeft (V ⋙ moduleLEta x) (Functor.isoWhiskerRight (cancelLarge (R := R)) L) ≪≫
    Functor.isoWhiskerLeft V (moduleRemoveEta x (Localization.Away x))

/-- The scalar cancellation followed by removal of the pair model. -/
theorem removeEta_hom_app (K : DerivedCategory (ModuleCat.{1} R)) :
    (removeEta x).hom.app K =
      (localizeModules x (Localization.Away x)).map ((scalarCancellation R).hom.app
        ((moduleLEta x).obj ((ModuleCat.restrictScalars.{1} (largeDown R)).mapDerivedCategory.obj K))) ≫
      (moduleRemoveEta x (Localization.Away x)).hom.app
        ((ModuleCat.restrictScalars.{1} (largeDown R)).mapDerivedCategory.obj K) := by
  rfl

end Large

section Localized

open InvertMu GlobalComparison Masullo.Foundations.ChartSite.NormalizedLimit IntegralQPeriod
open EnlargedKummer

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

local notation "μ" => periodMu c
local notation "D" => smoothModel c E
local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))

/-- Paper: BMS Proposition 9.14, pp. 77–78. The endomorphism of the localized pro-étale
sections measuring the second leg `proEtaleToFormalSections` against the removal of the
décalage. It depends only on the affine model `E`, not on a frame. -/
def legTwoDefect : (invertMu μ).obj (formalProEtaleSections c D) ⟶
    (invertMu μ).obj (formalProEtaleSections c D) :=
  (removeEta μ).inv.app (formalProEtaleSections c D) ≫
    (invertMu μ).map (proEtaleToFormalSections c D) ≫ (formalToProEtaleLocalized c E).hom

/-- The equation characterizing `legTwoDefect`. -/
theorem legTwoDefect_fac :
    (removeEta μ).hom.app (formalProEtaleSections c D) ≫ legTwoDefect c E =
      (invertMu μ).map (proEtaleToFormalSections c D) ≫ (formalToProEtaleLocalized c E).hom := by
  exact Iso.hom_inv_id_app_assoc (removeEta μ) _ _

variable (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

/-- Paper: Complete I.3.5.3.1, p. 102; BMS Theorem 9.4(iii), p. 70. After inverting μ the
fixed-frame map attached to any Čech arrow `g` is `g` itself, read through the removal of the
décalage and followed by the frame-independent `legTwoDefect`. No hypothesis is imposed on `g`. -/
theorem fixedFrame_localized (g : frameCochains c E F ⟶ formalProEtaleSections c D) :
    (invertMu μ).map (fixedFrameToFormalSections c E F g) ≫ (formalToProEtaleLocalized c E).hom =
      (invertMu μ).map (GlobalComparison.frameDecalageIso c E F).hom ≫
        (removeEta μ).hom.app (frameCochains c E F) ≫ (invertMu μ).map g ≫ legTwoDefect c E := by
  have h := (removeEta μ).hom.naturality g
  exact pasteLocalized (invertMu μ) _ _ _ _ _ _ _ _ h (legTwoDefect_fac c E)

/-- The defining equation of `canonicalFixedFrameToFormal`. The body of that definition is
not exposed, so the equation is an explicit hypothesis here. It holds by `rfl` upstream. -/
@[expose] def FixedFrameUnfolded : Prop :=
  canonicalFixedFrameToFormal c E F =
    fixedFrameToFormalSections c E F (canonicalFixedFrameCechArrow c E F)

/-- Paper: Complete I.3.5.3.1, p. 102. The localized value of the canonical fixed-frame map. -/
theorem canonicalFixedFrame_localized (h : FixedFrameUnfolded c E F) :
    (invertMu μ).map (canonicalFixedFrameToFormal c E F) ≫ (formalToProEtaleLocalized c E).hom =
      (invertMu μ).map (GlobalComparison.frameDecalageIso c E F).hom ≫
        (removeEta μ).hom.app (frameCochains c E F) ≫
          (invertMu μ).map (canonicalFixedFrameCechArrow c E F) ≫ legTwoDefect c E :=
  (congrArg (fun t => (invertMu μ).map t ≫ (formalToProEtaleLocalized c E).hom) h).trans
    (fixedFrame_localized c E F _)

/-- Paper: Complete I.3.5.3.1, p. 102; BS Theorem 17.2, pp. 117–120.
Reconstruction: the statements which together turn `canonicalFixedFrameToFormal` into the
affine comparison of BS Theorem 17.2 on one framed algebra, see `FixedFrameObligations.iso`
and `FixedFrameObligations.localized_eq`. This record asserts no existence. -/
structure FixedFrameObligations where
  /-- The integral comparison of the q-crystalline sections with décalage of the tower. -/
  source : (qSections (.period c)).obj E ≅ frameDecalage c E F
  /-- After inverting μ and inflating to any larger unit list, `source` is direct restriction. -/
  source_localized : ∀ (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))],
    (invertMu μ).map (source.hom ≫ (GlobalComparison.frameDecalageIso c E F).hom) ≫
        (removeEta μ).hom.app (frameCochains c E F) ≫
          (invertMu μ).map ((liftComplex (Ainf c)).map (frameInflate c F s)) =
      (invertMu μ).map (directContinuous c F s)
  /-- The Čech arrow of the tower is an isomorphism after décalage. -/
  leg_one : IsIso ((η).map (canonicalFixedFrameCechArrow c E F))
  /-- Décalage of pro-étale sections computes the sections of the formal sheaf. -/
  leg_two : IsIso (proEtaleToFormalSections c D)
  /-- The second leg is the removal of the décalage after inverting μ. -/
  leg_two_localized : legTwoDefect c E = 𝟙 _
  /-- The two Čech arrows agree under inflation from the frame to a larger unit list. -/
  refinement : ∀ (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))],
    (liftComplex (Ainf c)).map (frameInflate c F s) ≫ periodCechToModel c F s =
      canonicalFixedFrameCechArrow c E F

variable {c E F}

/-- The defining equation of `canonicalFixedFrameCechArrow`, whose body is not exposed.
It holds by `rfl` upstream. -/
@[expose] def CechUnfolded (c : Cyclo p) [PeriodPair c] (E : smoothZ.FullSubcategory)
    (F : VerySmallFrame E.obj)
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))] : Prop :=
  canonicalFixedFrameCechArrow c E F =
    FixedCech.fixedFrameCechArrowOfConstants c E F (FixedCech.preservesConstants c E F)

/-- Paper: BMS Lemma 5.6, p. 47 and Proposition 9.14, pp. 77–78. With the acyclicity statement
as an explicit premise, `leg_one` only concerns the ordinary Witt Čech complex. -/
theorem leg_one_iff (h : CechUnfolded c E F)
    (ha : AdmissibleTiltedAcyclicity c (affineGeneric_isLocallyNoetherianAnalytic c E)
      (FixedCech.affineGenericBase c E)) :
    IsIso ((η).map (canonicalFixedFrameCechArrow c E F)) ↔
      IsIso ((η).map (FixedCech.frameWittCechToModel c E F)) := by
  rw [show canonicalFixedFrameCechArrow c E F = _ from h]
  exact FixedCech.legOne_iff_of_acyclicity c E F _ ha

/-- The two legs give the integral isomorphism on the frame. -/
theorem FixedFrameObligations.isIso (o : FixedFrameObligations c E F)
    (h : FixedFrameUnfolded c E F) : IsIso (canonicalFixedFrameToFormal c E F) := by
  have := o.leg_one
  have := o.leg_two
  rw [show canonicalFixedFrameToFormal c E F = _ from h]
  unfold fixedFrameToFormalSections frameToProEtale
  infer_instance

/-- Paper: Complete I.3.5.3.1, p. 102. The direct affine isomorphism on a framed algebra. -/
def FixedFrameObligations.iso (o : FixedFrameObligations c E F) (h : FixedFrameUnfolded c E F) :
    (qSections (.period c)).obj E ≅ formalSections c D :=
  o.source ≪≫ @asIso _ _ _ _ _ (o.isIso h)

/-- The defining formula of `FixedFrameObligations.iso`. -/
theorem FixedFrameObligations.iso_hom (o : FixedFrameObligations c E F)
    (h : FixedFrameUnfolded c E F) :
    (o.iso h).hom = o.source.hom ≫ canonicalFixedFrameToFormal c E F := by
  rfl

/-- Paper: BS Theorem 17.2, p. 117. The direct isomorphism satisfies the normalization in the
field `localized_eq` of `PrismaticAOmegaComparisonData`, for every enlargement of the units. -/
theorem FixedFrameObligations.localized_eq (o : FixedFrameObligations c E F)
    (h : FixedFrameUnfolded c E F) (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))] :
    (invertMu μ).map (o.iso h).hom ≫ (formalToProEtaleLocalized c E).hom =
      (invertMu μ).map (directContinuous c F s ≫ periodCechToModel c F s) := by
  have h₁ := canonicalFixedFrame_localized c E F h
  have h₂ := o.source_localized s
  rw [o.leg_two_localized] at h₁
  rw [o.iso_hom h]
  exact pasteSource (invertMu μ) _ _ _ _ _ _ _ _ _ h₁ h₂ (o.refinement s)

/-- Any affine comparison data agree with the direct isomorphism after inverting μ. -/
theorem FixedFrameObligations.iso_localized (o : FixedFrameObligations c E F)
    (h : FixedFrameUnfolded c E F) (d : PrismaticAOmegaComparisonData c)
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))] :
    (invertMu μ).map (o.iso h).hom = (invertMu μ).map (d.iso E).hom :=
  (cancel_mono (formalToProEtaleLocalized c E).hom).mp
    ((o.localized_eq h s).trans (d.localized_eq F s).symm)

end Localized

section Projection

variable {I I' : Type} [SmallCategory I] [SmallCategory I'] (R : Type) [CommRing R]

local notation "M" => (ModuleCat R : Type 2)
local notation "ev(" i ")" => Functor.obj (evaluation _ (ModuleCat R : Type 2)) i
local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w
local notation "Rlim(" I ")" => coverDerivedLimit I R
local notation "η(" I ")" => Functor.totalRightDerivedUnit
  (homotopyMap (lim : (I ⥤ (ModuleCat R : Type 2)) ⥤ (ModuleCat R : Type 2))) DerivedCategory.Qh
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))

/-- The limit cone projection to one vertex, as a transformation of functors of the diagram. -/
@[expose] def coneProjection (i : I) : (lim : (I ⥤ M) ⥤ M) ⟶ ev(i) where
  app F := limit.π F i
  naturality _ _ a := limMap_π a i

/-- The degreewise projection, followed by the comparison for the exact evaluation functor. -/
@[expose] def projectionUnit (i : I) :
    homotopyMap (lim : (I ⥤ M) ⥤ M) ⟶ DerivedCategory.Qh ⋙ (ev(i)).mapDerivedCategory :=
  Functor.whiskerRight (NatTrans.mapHomotopyCategory (coneProjection R i) (.up ℤ))
      DerivedCategory.Qh ≫ (ev(i)).mapDerivedCategoryFactorsh.inv

/-- Paper: Complete I.3.5.3.2, p. 103. The projection of the unbounded derived limit of a
coherent diagram to the derived value at one vertex, from the universal property. -/
def limitProjection (i : I) : Rlim(I) ⟶ (ev(i)).mapDerivedCategory :=
  Functor.rightDerivedDesc _ η(I) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) _
    (projectionUnit R i)

/-- The defining equation of `limitProjection` against the derived unit. -/
theorem limitProjection_fac (i : I) :
    η(I) ≫ Functor.whiskerLeft DerivedCategory.Qh (limitProjection R i) = projectionUnit R i :=
  Functor.rightDerived_fac _ _ _ _ _

/-- The derived unit at a complex up to homotopy. -/
@[expose] def limitUnitAt (k : HomotopyCategory (I ⥤ M) (.up ℤ)) :
    Qh.obj (((lim : (I ⥤ M) ⥤ M).mapHomotopyCategory (.up ℤ)).obj k) ⟶
      (Rlim(I)).obj (Qh.obj k) := (η(I)).app k

/-- Evaluation of `limitProjection` on the derived unit. -/
theorem limitUnitAt_projection (i : I) (k : HomotopyCategory (I ⥤ M) (.up ℤ)) :
    limitUnitAt R k ≫ (limitProjection R i).app (Qh.obj k) =
      Qh.map ((NatTrans.mapHomotopyCategory (coneProjection R i) (.up ℤ)).app k) ≫
        (ev(i)).mapDerivedCategoryFactorsh.inv.app k :=
  NatTrans.congr_app (limitProjection_fac R i) k

/-- Transformations out of the derived limit are determined by the derived unit. -/
theorem limitUnitAt_ext {G : DerivedCategory (I ⥤ M) ⥤ DerivedCategory M} {a b : Rlim(I) ⟶ G}
    (h : ∀ k, limitUnitAt R k ≫ a.app (Qh.obj k) = limitUnitAt R k ≫ b.app (Qh.obj k)) :
    a = b := by
  refine Functor.rightDerived_ext _ η(I) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) _ _ _ ?_
  apply NatTrans.ext
  funext k
  exact h k

/-- The projections are compatible with the arrows of the index category. -/
theorem limitProjection_restrict {i j : I} (a : i ⟶ j) :
    limitProjection R i ≫ NatTrans.mapDerivedCategory ((evaluation I M).map a) =
      limitProjection R j := by
  apply limitUnitAt_ext
  intro k
  rw [NatTrans.comp_app, limitUnitAt_projection, ← Category.assoc, limitUnitAt_projection]
  refine (cancel_mono ((ev(j)).mapDerivedCategoryFactorsh.hom.app k)).mp ?_
  erw [Category.assoc, Category.assoc, Category.assoc, mapDerived_app_Qh, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  refine (Qh.map_comp _ _).symm.trans (congrArg Qh.map ?_)
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective k
  refine ((HomotopyCategory.quotient M (.up ℤ)).map_comp _ _).symm.trans
    (congrArg (HomotopyCategory.quotient M (.up ℤ)).map ?_)
  apply HomologicalComplex.Hom.ext
  funext n
  exact limit.w (K.X n) a

/-- Evaluation of `coverDerivedLimitPull` on the derived unit. -/
theorem limitUnitAt_pull (w : I' ⥤ I) (k : HomotopyCategory (I ⥤ M) (.up ℤ)) :
    limitUnitAt R k ≫ (coverDerivedLimitPull R w).app (Qh.obj k) =
      Qh.map ((NatTrans.mapHomotopyCategory (F := (lim : (I ⥤ M) ⥤ M)) (coverRestrict w)
          (.up ℤ)).app k) ≫
        limitUnitAt R (((pre(w)).mapHomotopyCategory (.up ℤ)).obj k) ≫
        (Rlim(I')).map ((pre(w)).mapDerivedCategoryFactorsh.inv.app k) := by
  refine (NatTrans.congr_app (coverDerivedLimitPull_fac R w) k).trans ?_
  simp only [coverPullUnit, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp]
  refine congrArg (_ ≫ ·) ?_
  exact ((congrArg (· ≫ _) (Qh.map_id _)).trans (Category.id_comp _)).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))

/-- Paper: Complete I.3.5.3.2, p. 103. Contravariance of the derived limit in the index
category carries the projection at `j` to the projection at its image. -/
theorem coverDerivedLimitPull_projection (w : I' ⥤ I) (j : I') :
    coverDerivedLimitPull R w ≫ Functor.whiskerLeft (pre(w)).mapDerivedCategory
        (limitProjection R j) ≫ (mapDerivedCategoryCompIso pre(w) ev(j)).hom =
      limitProjection R (w.obj j) := by
  apply limitUnitAt_ext
  intro k
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [← Category.assoc, limitUnitAt_pull]
  simp only [Category.assoc]
  refine Eq.trans ?_ (limitUnitAt_projection R (w.obj j) k).symm
  have h₁ := (limitProjection R j).naturality ((pre(w)).mapDerivedCategoryFactorsh.inv.app k)
  have h₂ := limitUnitAt_projection R j (((pre(w)).mapHomotopyCategory (.up ℤ)).obj k)
  have h₃ := mapDerivedCategoryCompIso_hom_app_Qh pre(w) ev(j) k
  refine (pasteProjection _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ (Iso.inv_hom_id_app _ _)
    (Iso.inv_hom_id_app _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (ev(w.obj j)).mapDerivedCategoryFactorsh.inv.app k)
      ((Qh.map_comp _ _).symm.trans (congrArg Qh.map ?_)))
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective k
  refine ((HomotopyCategory.quotient M (.up ℤ)).map_comp _ _).symm.trans
    (congrArg (HomotopyCategory.quotient M (.up ℤ)).map ?_)
  apply HomologicalComplex.Hom.ext
  funext n
  exact limit.pre_π (K.X n) w j

end Projection

section Initial

variable {I : Type} [SmallCategory I] (R : Type) [CommRing R] {i : I}

local notation "M" => (ModuleCat R : Type 2)

/-- At an initial vertex the projection is an isomorphism of functors. -/
theorem limitProjection_isIso (hi : IsInitial i) : IsIso (limitProjection R i) := by
  have h (F : I ⥤ M) : IsIso ((coneProjection R i).app F) := isIso_π_of_isInitial hi F
  have : IsIso (coneProjection R i) := NatIso.isIso_of_isIso_app _
  let e : (lim : (I ⥤ M) ⥤ M) ≅ (evaluation I M).obj i := asIso (coneProjection R i)
  have h' : IsIso (NatTrans.mapHomotopyCategory (coneProjection R i) (.up ℤ)) :=
    ⟨NatTrans.mapHomotopyCategory e.inv (.up ℤ), by
      rw [← NatTrans.mapHomotopyCategory_comp]
      exact (congrArg (fun t => NatTrans.mapHomotopyCategory t (.up ℤ)) e.hom_inv_id).trans
        (NatTrans.mapHomotopyCategory_id _ _), by
      rw [← NatTrans.mapHomotopyCategory_comp]
      exact (congrArg (fun t => NatTrans.mapHomotopyCategory t (.up ℤ)) e.inv_hom_id).trans
        (NatTrans.mapHomotopyCategory_id _ _)⟩
  have hu : IsIso (projectionUnit R i) := by unfold projectionUnit; infer_instance
  let G := ((evaluation I M).obj i).mapDerivedCategory
  have : G.IsRightDerivedFunctor (projectionUnit R i)
      (HomotopyCategory.quasiIso (I ⥤ M) (.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts _ G (asIso (projectionUnit R i)).symm
  exact (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    (totalRightDerived (lim : (I ⥤ M) ⥤ M)) _ _ G (projectionUnit R i)).mp this

end Initial

section Affine

open Opposite AlgebraicGeometry Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices
  FiniteAffines PullbackClosure InvertMu

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "SmoothR" => Affine.smoothRings.FullSubcategory
local notation "Sp(" R ")" => smoothSpec.obj (op R)

variable {p : Nat.Primes} [Fact p.val.Prime]

section Evaluate

variable (b : QBase p) {X Y : SmSch} (f : X ⟶ Y) {V : FiniteAffines X.obj}
  {U : FiniteAffines Y.obj} (r : Refinement V U f.hom) (j : V.intersections)

local notation "ev" => Functor.obj (evaluation _ (ModuleCat (QBase.ring b) : Type 2)) j
local notation "pre" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat (QBase.ring b) : Type 2))
  (Refinement.reindex r)

/-- Paper: Complete I.3.5.3.2, p. 103. A refinement acts on the values of the coherent
q-diagram by the restriction maps of q-crystalline sections. -/
theorem qDiagramPullMap_eval :
    (ev).mapDerivedCategory.map (qDiagramPullMap b f r) ≫ (qDiagramAt b X V j).hom =
      (mapDerivedCategoryCompIso pre ev).hom.app (qDiagram b Y U) ≫
        (qDiagramAt b Y U (r.reindex.obj j)).hom ≫ (qSections b).map ((r.ringMap f).app j) := by
  let K := collectQ.obj (rings Y U ⋙ qLowerComplex b)
  have h₁ := (ev).mapDerivedCategoryFactors.hom.naturality (collectQ.map (qCoverMap b f r))
  have h₂ := qCoverMap_restrict b f r j
  have h₃ := mapDerivedCategoryCompIso_hom_app_Q pre ev K
  rw [qDiagramAt_hom, qDiagramAt_hom]
  exact pasteEvaluation _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ (Iso.inv_hom_id_app _ _)

/-- Read the derived limit of the q-diagram at one intersection. -/
@[expose] def evaluateLimit (Y : SmSch) (U : FiniteAffines Y.obj) (i : U.intersections) :
    (coverDerivedLimit U.intersections b.ring).obj (qDiagram b Y U) ⟶
      (qSections b).obj ((rings Y U).obj i) :=
  (limitProjection b.ring i).app (qDiagram b Y U) ≫ (qDiagramAt b Y U i).hom

/-- Evaluation at intersections is compatible with further restriction. -/
theorem evaluateLimit_restrict (Y : SmSch) (U : FiniteAffines Y.obj) {i k : U.intersections}
    (a : i ⟶ k) :
    evaluateLimit b Y U i ≫ (qSections b).map ((rings Y U).map a) = evaluateLimit b Y U k := by
  have h := NatTrans.congr_app (limitProjection_restrict b.ring a) (qDiagram b Y U)
  exact pasteRestrict _ _ _ _ _ _ (qDiagramAt_natural b Y U a) h

/-- Evaluation at intersections is compatible with refinements of covers. -/
theorem evaluateLimit_pull :
    (coverDerivedLimitPull b.ring r.reindex).app (qDiagram b Y U) ≫
        (coverDerivedLimit V.intersections b.ring).map (qDiagramPullMap b f r) ≫
          evaluateLimit b X V j =
      evaluateLimit b Y U (r.reindex.obj j) ≫ (qSections b).map ((r.ringMap f).app j) := by
  have h₁ := (limitProjection b.ring j).naturality (qDiagramPullMap b f r)
  have h₂ := qDiagramPullMap_eval b f r j
  have h₃ := NatTrans.congr_app (coverDerivedLimitPull_projection b.ring r.reindex j)
    (qDiagram b Y U)
  exact pastePull _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃

end Evaluate

section Naturality

variable (c : Cyclo p)

/-- The isomorphism `coverDerivedLimitUniqueIso` used by `affineIsoOfCoherent` is the canonical
projection. Its construction is not exposed, so the equation is an explicit hypothesis. -/
@[expose] def LimitNormalized : Prop :=
  ∀ E : SmoothZ, (coverDerivedLimitUniqueIso c E).hom =
    limitProjection (Ainf c) (spectrumTop E)

/-- The refinement of one-chart covers over a map of smooth algebras. -/
@[expose] def spectrumRefinement {E B : SmoothZ} (u : E ⟶ B) :
    Refinement (spectrumCover B) (spectrumCover E) (smoothSpec.map u.op).hom :=
  ⟨fun _ => (), fun _ _ _ => trivial⟩

private theorem restriction_refinement {E B : SmoothR} (u : E ⟶ B)
    {V : FiniteAffines (Sp(B)).obj} {U : FiniteAffines (Sp(E)).obj}
    (r : Refinement V U (smoothSpec.map u.op).hom) (i : V.intersections) :
    u ≫ periodRestriction B V i =
      periodRestriction E U (r.reindex.obj i) ≫ (r.ringMap (smoothSpec.map u.op)).app i := by
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  change Spec.map (u.hom ≫ Spec.preimage ((charts Sp(B) V).obj i).unop.hom) =
    Spec.map (Spec.preimage ((charts Sp(E) U).obj (r.reindex.obj i)).unop.hom ≫
      ((r.ringMap (smoothSpec.map u.op)).app i).hom)
  erw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
  exact (r.square (smoothSpec.map u.op) i).symm

private theorem restriction_natural (E : SmoothR) (U : FiniteAffines (Sp(E)).obj)
    {i k : U.intersections} (a : i ⟶ k) :
    periodRestriction E U i ≫ (rings Sp(E) U).map a = periodRestriction E U k := by
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  have h := Masullo.Foundations.ChartSite.EtaleChart.affineEtale_w ((charts Sp(E) U).map a).unop
  exact (Spec.map_comp _ _).trans ((congrArg (_ ≫ ·) (Spec.map_preimage _)).trans
    (h.trans (Spec.map_preimage _).symm))

private theorem restriction_square {E B : SmoothR} (u : E ⟶ B)
    {V : FiniteAffines (Sp(B)).obj} {U : FiniteAffines (Sp(E)).obj}
    (r : Refinement V U (smoothSpec.map u.op).hom) (i : V.intersections) {s : U.intersections}
    (a : s ⟶ r.reindex.obj i) :
    (qSections (.period c)).map u ≫ (qSections (.period c)).map (periodRestriction B V i) =
      (qSections (.period c)).map (periodRestriction E U s) ≫
        (qSections (.period c)).map ((rings Sp(E) U).map a) ≫
          (qSections (.period c)).map ((r.ringMap (smoothSpec.map u.op)).app i) := by
  have h := (restriction_refinement u r i).trans
    ((congrArg (· ≫ _) (restriction_natural E U a).symm).trans (Category.assoc _ _ _))
  exact ((qSections (.period c)).map_comp _ _).symm.trans ((congrArg (qSections (.period c)).map
      h).trans (((qSections (.period c)).map_comp _ _).trans
        (congrArg (_ ≫ ·) ((qSections (.period c)).map_comp _ _))))

private theorem restriction_isIso (E : SmoothZ) : IsIso ((qSections (.period (p := p) c)).map
    (periodRestriction E (spectrumCover E) (spectrumTop E))) :=
  @Functor.map_isIso _ _ _ _ _ _ _ _ (spectrumTop_restriction_iso E)

variable {c}

private theorem coherent_evaluate (hu : LimitNormalized c)
    (a : CoherentPrismaticAOmegaComparisonData c) (E : SmoothZ) :
    evaluateLimit (.period c) Sp(E) (spectrumCover E) (spectrumTop E) ≫
        @inv _ _ _ _ ((qSections (.period c)).map
          (periodRestriction E (spectrumCover E) (spectrumTop E))) (restriction_isIso c E) ≫
          (affineIsoOfCoherent c a.iso E).hom =
      (a.coverComparison Sp(E) (spectrumCover E) (.ofAffine c E)).hom := by
  have := restriction_isIso c E
  have h := NatTrans.congr_app (hu E) (qDiagram (.period c) Sp(E) (spectrumCover E))
  rw [affineIsoOfCoherent_hom, a.coverComparison_hom]
  exact pasteUnique _ _ _ _ _ _ _ _ _ h (IsIso.inv_hom_id _) (Iso.hom_inv_id _)
    (Iso.hom_inv_id_app _ _)

/-- On the one-chart cover evaluation at the unique intersection is an isomorphism. -/
theorem evaluateLimit_spectrum_isIso (E : SmoothZ) :
    IsIso (evaluateLimit (.period c) Sp(E) (spectrumCover E) (spectrumTop E)) := by
  have := limitProjection_isIso (Ainf c) (spectrumTopInitial E)
  exact IsIso.comp_isIso' (Iso.isIso_hom ((@asIso _ _ _ _ _ this).app
    (qDiagram (.period c) Sp(E) (spectrumCover E)))) (Iso.isIso_hom _)

/-- Paper: BS Theorem 17.2, p. 117. Naturality of the affine isomorphism for all maps of smooth
integral algebras follows from naturality of the coherent comparison in refinements. -/
theorem affineIsoOfCoherent_natural (hu : LimitNormalized c)
    (a : CoherentPrismaticAOmegaComparisonData c) {E B : SmoothZ} (u : E ⟶ B) :
    (qSections (.period c)).map u ≫ (affineIsoOfCoherent c a.iso B).hom =
      (affineIsoOfCoherent c a.iso E).hom ≫
        formalSections_pullback c (smoothModel c B) (smoothModel c E)
          (smoothModelMap c u) (smoothModelMap_over c u) := by
  let r := spectrumRefinement u
  let t := r.reindex.obj (spectrumTop B)
  let k : spectrumTop E ⟶ t := (spectrumTopInitial E).to t
  have hE := restriction_isIso c E
  have hB := restriction_isIso c B
  exact pasteNatural (evaluateLimit_spectrum_isIso E) (coherent_evaluate hu a E)
    (coherent_evaluate hu a B)
    (a.coverComparison_natural (formalCoverPullbackCompatibility c) (smoothSpec.map u.op) r
      (.ofAffine c B) (.ofAffine c E) (smoothModelMap c u) (smoothModelMap_over c u)
      (smoothModelMap_projection c u))
    (evaluateLimit_pull (.period c) (smoothSpec.map u.op) r (spectrumTop B))
    (evaluateLimit_restrict (.period c) Sp(E) (spectrumCover E) k)
    (restriction_square c u r (spectrumTop B) k)
    (IsIso.inv_hom_id _) (IsIso.hom_inv_id _) (IsIso.hom_inv_id _)

/-- Paper: BS Theorem 17.2, pp. 117–120. The affine and agreement fields are consequences
of the coherent comparison. -/
def combinedOfCoherent (hu : LimitNormalized c) (a : CoherentPrismaticAOmegaComparisonData c) :
    CombinedPrismaticAOmegaComparisonData c where
  coherent := a
  affine :=
    { iso := affineIsoOfCoherent c a.iso
      natural := affineIsoOfCoherent_natural hu a
      localized_eq := a.localized_eq }
  agree _ := rfl

/-- The combined and the coherent form of BS Theorem 17.2 have the same content. -/
theorem combined_iff_coherent (hu : LimitNormalized c) :
    CombinedPrismaticAOmegaComparison c ↔ CoherentPrismaticAOmegaComparison c :=
  ⟨fun ⟨d⟩ => ⟨d.coherent⟩, fun ⟨a⟩ => ⟨combinedOfCoherent hu a⟩⟩

end Naturality

section CoherentMap

open IntegralQPeriod EnlargedKummer

variable (c : Cyclo p)

local notation "ev" U:max i:max => Functor.obj
  (evaluation (intersections U) (ModuleCat (Ainf c) : Type 2)) i

/-- A morphism of coherent diagrams is an isomorphism if all its derived values are. -/
theorem isIso_of_vertices {J : Type} [SmallCategory J] {R : Type} [CommRing R]
    {K L : DerivedCategory (J ⥤ ModuleCat.{1} R)} (f : K ⟶ L)
    (h : ∀ j, IsIso (((evaluation J (ModuleCat.{1} R)).obj j).mapDerivedCategory.map f)) :
    IsIso f := by
  apply (DerivedCategory.isIso_iff _ _).mpr
  intro n
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro j
  exact (((evaluation J (ModuleCat.{1} R)).obj j).isIso_mapDerivedCategory_map_iff f).mp (h j) n

/-- The isomorphisms of coherent diagrams given by vertexwise invertible maps. -/
@[expose] def isoOfMap
    (m : ∀ (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y),
      qDiagram (.period c) Y U ⟶ formalCoverDiagram c Y U D)
    (h : ∀ (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y) (i : U.intersections),
      IsIso (((evaluation U.intersections (ModuleCat.{1} (Ainf c))).obj i).mapDerivedCategory.map
        (m Y U D)))
    (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y) :
    qDiagram (.period c) Y U ≅ formalCoverDiagram c Y U D :=
  @asIso _ _ _ _ (m Y U D) (isIso_of_vertices (m Y U D) (h Y U D))

/-- Paper: Complete I.3.5.3.2, pp. 103–104; BS Theorem 17.2, pp. 117–120.
Reconstruction: what has to be constructed for the comparison of BS Theorem 17.2, with
invertibility stated on single intersections only. The affine comparison is not a
separate field, by `combined_iff_map`. This record asserts no existence. -/
structure CoherentMapData where
  /-- One map of coherent diagrams for each finite affine cover and integral model. -/
  map : ∀ (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y),
    qDiagram (.period c) Y U ⟶ formalCoverDiagram c Y U D
  /-- Its derived value on every intersection is an isomorphism. -/
  vertex : ∀ (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y) (i : U.intersections),
    IsIso (((evaluation U.intersections (ModuleCat.{1} (Ainf c))).obj i).mapDerivedCategory.map
      (map Y U D))
  /-- Compatibility with refinements over maps of schemes and of their models. -/
  natural : ∀ {X Y : SmSch} (f : X ⟶ Y) {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
    (r : Refinement V U f.hom) (D : QIntegralModel c X) (E : QIntegralModel c Y)
    (v : D.Z ⟶ E.Z) (ha : v ≫ E.a = D.a) (hπ : v ≫ E.π = D.π ≫ f.hom),
    qDiagramPullMap (.period c) f r ≫ map X V D =
      ((Functor.whiskeringLeft V.intersections U.intersections
        (ModuleCat.{1} (Ainf c))).obj r.reindex).mapDerivedCategory.map (map Y U E) ≫
      formalCoverPull c f r D E v ha hπ
  /-- The normalization after inverting μ on every enlarged frame of a one-chart cover. -/
  localized_eq : ∀ {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F)
      (periodUnits c F s))],
    (invertMu (periodMu c)).map (affineIsoOfCoherent c (isoOfMap c map vertex) E).hom ≫
        (formalToProEtaleLocalized c E).hom =
      (invertMu (periodMu c)).map
        (directContinuous c F s ≫ periodCechToModel c F s)

variable {c}

/-- Assemble the coherent comparison from vertexwise invertible maps. -/
def CoherentMapData.toCoherent (a : CoherentMapData c) :
    CoherentPrismaticAOmegaComparisonData c where
  iso := isoOfMap c a.map a.vertex
  natural := a.natural
  localized_eq := a.localized_eq

/-- Paper: BS Theorem 17.2, pp. 117–120. The combined comparison is equivalent to a natural,
normalized and vertexwise invertible family of maps of coherent diagrams. -/
theorem combined_iff_map (hu : LimitNormalized c) :
    CombinedPrismaticAOmegaComparison c ↔ Nonempty (CoherentMapData c) := by
  refine (combined_iff_coherent hu).trans ⟨fun ⟨a⟩ => ⟨?_⟩, fun ⟨a⟩ => ⟨a.toCoherent⟩⟩
  have hv (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y) (i : U.intersections) :
      IsIso (((evaluation U.intersections (ModuleCat.{1} (Ainf c))).obj i).mapDerivedCategory.map
        (a.iso Y U D).hom) :=
    @Functor.map_isIso _ _ _ _ _ _ _ _ (Iso.isIso_hom _)
  have h : isoOfMap c (fun Y U D => (a.iso Y U D).hom) hv = a.iso :=
    funext fun _ => funext fun _ => funext fun _ => Iso.ext rfl
  exact
    { map := fun Y U D => (a.iso Y U D).hom
      vertex := hv
      natural := a.natural
      localized_eq := by rw [h]; exact a.localized_eq }

end CoherentMap

end Affine

section Multiplicative

/-- Paper: Complete I.3.5.3.1, p. 102; BMS Proposition 6.7. Existence of the regular toric lift
needed by the multiplicative décalage `BEPeriods.etaComparison` on each frame. The data of
BS Theorem 17.2 in this library have no multiplicative field, so this is a separate input. -/
@[expose] def FrameLiftObligation : Prop :=
  ∀ (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj),
    Nonempty (Masullo.Complete.EInfinity.BEPeriods.FrameLiftData F)

end Multiplicative

section Unfold

open InvertMu GlobalComparison Masullo.ADI.Scholze Masullo.Complete.EInfinity.BEDecalage

/-- The formula defining `removeEta`. -/
theorem removeEta_eq {R : Type} [CommRing R] (x : ULift.{1} R) :
    let V := (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := R)).toRingHom).mapDerivedCategory
    removeEta x =
      Functor.isoWhiskerLeft (V ⋙ moduleLEta x) (Functor.isoWhiskerRight
          (Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{1} (largeUp R))
              (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := R)).toRingHom) ≪≫
            Functor.mapDerivedCategoryIdIso (ModuleCat.{1} (ULift.{1} R)))
          (localizeModules x (Localization.Away x))) ≪≫
        Functor.isoWhiskerLeft V (moduleRemoveEta x (Localization.Away x)) := by
  rfl

end Unfold

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison
