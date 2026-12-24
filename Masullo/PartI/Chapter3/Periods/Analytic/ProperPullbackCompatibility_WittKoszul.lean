module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_Completion_Adj
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Transfer
import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_WittKoszul_Imports

/-!
# Reduction of Koszul completion to quotient towers

Paper: Complete I.3.5.3.2, p. 104. Compute the square on cones in an
abelian category before applying the derived inverse limit.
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

section KoszulMirrors

variable {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
    (F : M ⥤ N) [F.Additive]

/-- Explicit formula of `FormalAOmegaPullback.powersMap`. -/
private def powersMapModel (p : ℕ) {X : M} {Y : N} (a : F.obj X ⟶ Y) :
    (levelwise F).obj (pPowerTower p X) ⟶ pPowerTower p Y where
  app _ := a
  naturality i j _ := by
    change F.map (p ^ (i.unop - j.unop) • 𝟙 X) ≫ a = a ≫ (p ^ (i.unop - j.unop) • 𝟙 Y)
    rw [Functor.map_nsmul, F.map_id, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, Category.comp_id]

/-- Explicit formula of `FormalAOmegaPullback.degreeZeroMap`. -/
@[expose] def degreeZeroMapModel {X : M} {Y : N} (a : F.obj X ⟶ Y) :
    (levelwise F).obj ((Functor.const ℕᵒᵖ).obj X) ⟶ (Functor.const ℕᵒᵖ).obj Y where
  app _ := a
  naturality _ _ _ := by
    change F.map (𝟙 X) ≫ a = a ≫ 𝟙 Y
    rw [F.map_id, Category.id_comp, Category.comp_id]

/-- Explicit formula of `FormalAOmegaPullback.powersSquare`. -/
private theorem powersSquareModel (p : ℕ) {X : M} {Y : N} (a : F.obj X ⟶ Y) :
    (levelwise F).map (pPowerDifferential p X) ≫ degreeZeroMapModel F a =
      powersMapModel F p a ≫ pPowerDifferential p Y := by
  apply NatTrans.ext
  funext i
  change F.map (p ^ i.unop • 𝟙 X) ≫ a = a ≫ (p ^ i.unop • 𝟙 Y)
  rw [Functor.map_nsmul, F.map_id, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_nsmul, Category.comp_id]

/-- Explicit formula of `FormalAOmegaPullback.twoTermMap`. -/
private def twoTermMapModel {C D : Type 2} [Category.{1} C] [Category.{1} D]
    [Abelian C] [Abelian D] (L : C ⥤ D) [L.Additive]
    {X₁ X₂ : C} {Y₁ Y₂ : D} (d : X₁ ⟶ X₂) (d' : Y₁ ⟶ Y₂)
    (u : L.obj X₁ ⟶ Y₁) (v : L.obj X₂ ⟶ Y₂) (h : L.map d ≫ v = u ≫ d') :
    (L.mapHomologicalComplex (.up ℤ)).obj
        (CochainComplex.mappingCone ((CochainComplex.singleFunctor C 0).map d)) ⟶
      CochainComplex.mappingCone ((CochainComplex.singleFunctor D 0).map d') := by
  let s := CochainComplex.singleFunctor D 0
  let e := (HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom
  refine (CochainComplex.mappingCone.mapHomologicalComplexIso _ L).hom ≫
    CochainComplex.mappingCone.map _ _ (e.app X₁ ≫ s.map u) (e.app X₂ ≫ s.map v) ?_
  have he : (L.mapHomologicalComplex (.up ℤ)).map ((CochainComplex.singleFunctor C 0).map d) ≫
      e.app X₂ = e.app X₁ ≫ s.map (L.map d) := e.naturality d
  rw [← Category.assoc, he, Category.assoc, ← s.map_comp, h, s.map_comp, Category.assoc]

/-- Explicit formula of `FormalAOmegaPullback.mapPKoszulTower`. -/
private def mapPKoszulTowerModel (p : ℕ) {X : M} {Y : N} (a : F.obj X ⟶ Y) :
    (levelwise F).mapCochainComplexPlus.obj (pKoszulTower p X) ⟶ pKoszulTower p Y :=
  ObjectProperty.homMk (twoTermMapModel (levelwise F)
    (pPowerDifferential p X) (pPowerDifferential p Y)
    (powersMapModel F p a) (degreeZeroMapModel F a) (powersSquareModel F p a))

/-- Explicit formula of `FormalAOmegaPullback.koszulCompletionChange`. -/
private def koszulCompletionChangeModel
    [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
    [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (p : ℕ) {X : M} {Y : N} (a : F.obj X ⟶ Y) :
    F.mapDerivedCategory.obj (koszulCompletion p X) ⟶ koszulCompletion p Y := by
  have : PreservesFiniteLimits (levelwise F) := levelLex F
  have : PreservesFiniteColimits (levelwise F) := levelRex F
  have : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive := Functor.additive_of_preserves_binary_products _
  have : (lim : (ℕᵒᵖ ⥤ N) ⥤ N).Additive := Functor.additive_of_preserves_binary_products _
  let T := pKoszulTower p X
  let b := boundedSquareModel lim lim (levelwise F) F (towerComparisonModel F)
  let h : (levelwise F).mapDerivedCategoryPlus.obj (Q.obj T) ⟶
      Q.obj ((levelwise F).mapCochainComplexPlus.obj T) :=
    ObjectProperty.homMk ((levelwise F).mapDerivedCategoryFactors.hom.app T.obj)
  exact ι.map (b.app (Q.obj T) ≫
    lim.rightDerivedFunctorPlus.map (h ≫ Q.map (mapPKoszulTowerModel F p a)))

private theorem mapTower_formula (p : ℕ) {X : M} {Y : N} (a : F.obj X ⟶ Y) :
    mapPKoszulTower F p a = mapPKoszulTowerModel F p a := by
  rw [mapPKoszulTower_eq]
  rfl

private theorem completionChange_formula
    [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
    [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (p : ℕ) {X : M} {Y : N} (a : F.obj X ⟶ Y) :
    koszulCompletionChange F p a = koszulCompletionChangeModel F p a := by
  rw [koszulCompletionChange_eq]
  dsimp only
  rw [mapTower_formula]
  rfl

private theorem twoTermMapModel_comp_descShortComplex
    {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
    (L : C ⥤ D) [L.Additive]
    {X₁ X₂ X₃ : C} {Y₁ Y₂ Y₃ : D}
    {d : X₁ ⟶ X₂} {q : X₂ ⟶ X₃} (hz : d ≫ q = 0)
    {d' : Y₁ ⟶ Y₂} {q' : Y₂ ⟶ Y₃} (hz' : d' ≫ q' = 0)
    (u : L.obj X₁ ⟶ Y₁) (v : L.obj X₂ ⟶ Y₂) (w : L.obj X₃ ⟶ Y₃)
    (h12 : L.map d ≫ v = u ≫ d') (h23 : L.map q ≫ w = v ≫ q') :
    let K := CochainComplex.singleFunctor C 0
    let K' := CochainComplex.singleFunctor D 0
    let S := (ShortComplex.mk d q hz).map K
    let S' := (ShortComplex.mk d' q' hz').map K'
    twoTermMapModel L d d' u v h12 ≫ CochainComplex.mappingCone.descShortComplex S' =
      (L.mapHomologicalComplex (.up ℤ)).map (CochainComplex.mappingCone.descShortComplex S) ≫
        (HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app X₃ ≫ K'.map w := by
  intro K K' S S'
  let e := (HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom
  let φ : S.map (L.mapHomologicalComplex (.up ℤ)) ⟶ S' :=
    { τ₁ := e.app X₁ ≫ K'.map u
      τ₂ := e.app X₂ ≫ K'.map v
      τ₃ := e.app X₃ ≫ K'.map w
      comm₁₂ := by
        dsimp only [S, S', ShortComplex.map, ShortComplex.mk]
        have hnat := e.naturality d
        dsimp only [Functor.comp_map] at hnat
        change (e.app X₁ ≫ K'.map u) ≫ K'.map d' =
          ((L.mapHomologicalComplex (.up ℤ)).map (K.map d)) ≫ e.app X₂ ≫ K'.map v
        rw [Category.assoc, ← K'.map_comp, ← h12, K'.map_comp, ← Category.assoc, ← hnat,
          Category.assoc]
      comm₂₃ := by
        dsimp only [S, S', ShortComplex.map, ShortComplex.mk]
        have hnat := e.naturality q
        dsimp only [Functor.comp_map] at hnat
        change (e.app X₂ ≫ K'.map v) ≫ K'.map q' =
          ((L.mapHomologicalComplex (.up ℤ)).map (K.map q)) ≫ e.app X₃ ≫ K'.map w
        rw [Category.assoc, ← K'.map_comp, ← h23, K'.map_comp, ← Category.assoc, ← hnat,
          Category.assoc] }
  dsimp only [twoTermMapModel]
  rw [Category.assoc]
  have hnat := CochainComplex.mappingCone.descShortComplex_naturality φ
  dsimp only [φ] at hnat
  erw [hnat]
  rw [← Category.assoc]
  change ((CochainComplex.mappingCone.mapHomologicalComplexIso S.f L).hom ≫
      CochainComplex.mappingCone.descShortComplex (S.map (L.mapHomologicalComplex (.up ℤ)))) ≫
      (e.app X₃ ≫ K'.map w) = _
  rw [CochainComplex.mappingCone.mapHomologicalComplexIso_hom_descShortComplex]

/-- Derived-category Koszul-truncation square in `DerivedCategory.Plus`. -/
private theorem koszul_truncate_square
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (p : ℕ) {X : M} {Y : N} {T₁ : ℕᵒᵖ ⥤ M} {T₂ : ℕᵒᵖ ⥤ N}
    (q₁ : (Functor.const ℕᵒᵖ).obj X ⟶ T₁) (hz₁ : pPowerDifferential p X ≫ q₁ = 0)
    (q₂ : (Functor.const ℕᵒᵖ).obj Y ⟶ T₂) (hz₂ : pPowerDifferential p Y ≫ q₂ = 0)
    (a : F.obj X ⟶ Y) (g : (levelwise F).obj T₁ ⟶ T₂)
    (hsq : (levelwise F).map q₁ ≫ g = degreeZeroMapModel F a ≫ q₂) :
    have : PreservesFiniteLimits (levelwise F) := ⟨fun _ => by unfold levelwise; infer_instance⟩
    have : PreservesFiniteColimits (levelwise F) := ⟨fun _ => by unfold levelwise; infer_instance⟩
    let d₁ : pKoszulTower p X ⟶ (inDegreeZero (ℕᵒᵖ ⥤ M)).obj T₁ :=
      ObjectProperty.homMk (CochainComplex.mappingCone.descShortComplex
        ((ShortComplex.mk (pPowerDifferential p X) q₁ hz₁).map (CochainComplex.singleFunctor _ 0)))
    let d₂ : pKoszulTower p Y ⟶ (inDegreeZero (ℕᵒᵖ ⥤ N)).obj T₂ :=
      ObjectProperty.homMk (CochainComplex.mappingCone.descShortComplex
        ((ShortComplex.mk (pPowerDifferential p Y) q₂ hz₂).map (CochainComplex.singleFunctor _ 0)))
    let hK : (levelwise F).mapDerivedCategoryPlus.obj (Q.obj (pKoszulTower p X)) ⟶
        Q.obj ((levelwise F).mapCochainComplexPlus.obj (pKoszulTower p X)) :=
      ObjectProperty.homMk ((levelwise F).mapDerivedCategoryFactors.hom.app (pKoszulTower p X).obj)
    let hT : (levelwise F).mapDerivedCategoryPlus.obj (Q.obj ((inDegreeZero _).obj T₁)) ⟶
        Q.obj ((levelwise F).mapCochainComplexPlus.obj ((inDegreeZero _).obj T₁)) :=
      ObjectProperty.homMk
        ((levelwise F).mapDerivedCategoryFactors.hom.app ((inDegreeZero _).obj T₁).obj)
    let s : (levelwise F).mapCochainComplexPlus.obj ((inDegreeZero _).obj T₁) ⟶
        (inDegreeZero _).obj T₂ :=
      ObjectProperty.homMk
        ((HomologicalComplex.singleMapHomologicalComplex (levelwise F) (.up ℤ) 0).hom.app T₁ ≫
          (CochainComplex.singleFunctor (ℕᵒᵖ ⥤ N) 0).map g)
    hK ≫ Q.map (mapPKoszulTowerModel F p a) ≫ Q.map d₂ =
      (levelwise F).mapDerivedCategoryPlus.map (Q.map d₁) ≫ hT ≫ Q.map s := by
  intro _ _ d₁ d₂ hK hT s
  apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_injective
  have hnat := (levelwise F).mapDerivedCategoryFactors.hom.naturality d₁.hom
  dsimp only [Functor.comp_map] at hnat
  have hchain : (mapPKoszulTowerModel F p a).hom ≫ d₂.hom =
      ((levelwise F).mapHomologicalComplex (.up ℤ)).map d₁.hom ≫ s.hom :=
    twoTermMapModel_comp_descShortComplex (levelwise F) hz₁ hz₂
      (powersMapModel F p a) (degreeZeroMapModel F a) g (powersSquareModel F p a) hsq
  change (levelwise F).mapDerivedCategoryFactors.hom.app (pKoszulTower p X).obj ≫
      DerivedCategory.Q.map (mapPKoszulTowerModel F p a).hom ≫ DerivedCategory.Q.map d₂.hom =
    (levelwise F).mapDerivedCategory.map (DerivedCategory.Q.map d₁.hom) ≫
      (levelwise F).mapDerivedCategoryFactors.hom.app ((inDegreeZero _).obj T₁).obj ≫
      DerivedCategory.Q.map s.hom
  rw [← DerivedCategory.Q.map_comp, hchain, DerivedCategory.Q.map_comp, ← Category.assoc,
    ← hnat, Category.assoc]

end KoszulMirrors


section Reduction

/-- Generic characterizing equation for a Koszul-truncation reduction isomorphism. -/
@[expose] def KoszulReductionHom {C : Type 2} [Category.{1} C] [Abelian C]
    (p : ℕ) (M : C) (W : ℕᵒᵖ ⥤ C)
    (q : (Functor.const ℕᵒᵖ).obj M ⟶ W)
    (e : Q.obj (pKoszulTower p M) ≅ Q.obj ((inDegreeZero _).obj W)) : Prop :=
  ∃ hz : pPowerDifferential p M ≫ q = 0,
    e.hom = Q.map (ObjectProperty.homMk (CochainComplex.mappingCone.descShortComplex
      ((ShortComplex.mk _ _ hz).map (CochainComplex.singleFunctor _ 0))))

/-- Abstract bounded-below Koszul completion pushforward morphism. -/
def phiPlusModel
    {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
    [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
    [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)] [EnoughInjectives N]
    (L : M ⥤ N) (V : N ⥤ M) [L.Additive] [V.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (au : L ⊣ V)
    (p : ℕ) {XE : M} {XD : N} (a : XE ⟶ V.obj XD) :
    have : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive := Functor.additive_of_preserves_binary_products _
    have : (lim : (ℕᵒᵖ ⥤ N) ⥤ N).Additive := Functor.additive_of_preserves_binary_products _
    lim.rightDerivedFunctorPlus.obj (Q.obj (pKoszulTower p XE)) ⟶
      V.rightDerivedFunctorPlus.obj (lim.rightDerivedFunctorPlus.obj (Q.obj (pKoszulTower p XD))) := by
  have : PreservesFiniteLimits (levelwise L) := levelLex L
  have : PreservesFiniteColimits (levelwise L) := levelRex L
  have : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive := Functor.additive_of_preserves_binary_products _
  have : (lim : (ℕᵒᵖ ⥤ N) ⥤ N).Additive := Functor.additive_of_preserves_binary_products _
  let a' : L.obj XE ⟶ XD := (au.homEquiv XE XD).symm a
  let b := boundedSquareModel lim lim (levelwise L) L (towerComparisonModel L)
  let hK : (levelwise L).mapDerivedCategoryPlus.obj (Q.obj (pKoszulTower p XE)) ⟶
      Q.obj ((levelwise L).mapCochainComplexPlus.obj (pKoszulTower p XE)) :=
    ObjectProperty.homMk ((levelwise L).mapDerivedCategoryFactors.hom.app (pKoszulTower p XE).obj)
  exact ((derivedAdjPlus au).homEquiv _ _)
    (b.app (Q.obj (pKoszulTower p XE)) ≫
      lim.rightDerivedFunctorPlus.map (hK ≫ Q.map (mapPKoszulTowerModel L p a')))

/-- Relating `koszulCompletionChangeModel` under `exactLeftAdjunctionModel` to `phiPlusModel`. -/
theorem koszulCompletionChange_transpose
    {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
    [IsGrothendieckAbelian.{1} N]
    [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
    [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)] [EnoughInjectives N]
    (L : M ⥤ N) (V : N ⥤ M) [L.Additive] [V.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (au : L ⊣ V)
    (p : ℕ) {XE : M} {XD : N} (a : XE ⟶ V.obj XD) :
    have : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive := Functor.additive_of_preserves_binary_products _
    have : (lim : (ℕᵒᵖ ⥤ N) ⥤ N).Additive := Functor.additive_of_preserves_binary_products _
    ((exactLeftAdjunctionModel L V au).homEquiv _ _)
      (koszulCompletionChange L p ((au.homEquiv XE XD).symm a)) =
    ι.map (phiPlusModel L V au p a) ≫
      (rightDerivedFunctorPlusCompιIso V).hom.app
        (lim.rightDerivedFunctorPlus.obj (Q.obj (pKoszulTower p XD))) := by
  intro _ _
  rw [completionChange_formula]
  unfold koszulCompletionChangeModel phiPlusModel
  exact derivedAdjPlus_homEquiv_comp_ι L V au _

/-- Compatibility of the bounded below map with reduction, computing `φPlus` conjugated by a Koszul-truncation reduction. -/
theorem koszulReduction_natural
    {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
    [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
    [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)] [EnoughInjectives N]
    (L : M ⥤ N) (V : N ⥤ M) [L.Additive] [V.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (au : L ⊣ V)
    (p : ℕ) {XE : M} {XD : N} {WE : ℕᵒᵖ ⥤ M} {WD : ℕᵒᵖ ⥤ N}
    (a : XE ⟶ V.obj XD) (cT : WE ⟶ (levelwise V).obj WD)
    (qE : (Functor.const ℕᵒᵖ).obj XE ⟶ WE) (qD : (Functor.const ℕᵒᵖ).obj XD ⟶ WD)
    (mrE : Q.obj (pKoszulTower p XE) ≅ Q.obj ((inDegreeZero _).obj WE))
    (mrD : Q.obj (pKoszulTower p XD) ≅ Q.obj ((inDegreeZero _).obj WD))
    (hmrE : KoszulReductionHom p XE WE qE mrE)
    (hmrD : KoszulReductionHom p XD WD qD mrD)
    (hsq : (levelwise L).map qE ≫ ((au.whiskerRight ℕᵒᵖ).homEquiv WE WD).symm cT =
      degreeZeroMapModel L ((au.homEquiv XE XD).symm a) ≫ qD) :
    have : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive := Functor.additive_of_preserves_binary_products _
    have : (lim : (ℕᵒᵖ ⥤ N) ⥤ N).Additive := Functor.additive_of_preserves_binary_products _
    lim.rightDerivedFunctorPlus.map mrE.inv ≫ phiPlusModel L V au p a ≫
        V.rightDerivedFunctorPlus.map (lim.rightDerivedFunctorPlus.map mrD.hom) =
      lim.rightDerivedFunctorPlus.map
          (Q.map (ConstantsAssembly.singleMap (levelwise V) cT) ≫
            (levelwise V).mapCochainComplexPlusDerivedUnit.app ((inDegreeZero _).obj WD)) ≫
        (commuteLimitModel L V au).hom.app (Q.obj ((inDegreeZero _).obj WD)) := by
  obtain ⟨hzE, hmrE_eq⟩ := hmrE
  obtain ⟨hzD, hmrD_eq⟩ := hmrD
  intro _ _
  have : PreservesFiniteLimits (levelwise L) := levelLex L
  have : PreservesFiniteColimits (levelwise L) := levelRex L
  let a' : L.obj XE ⟶ XD := (au.homEquiv XE XD).symm a
  let b := boundedSquareModel lim lim (levelwise L) L (towerComparisonModel L)
  let hK : (levelwise L).mapDerivedCategoryPlus.obj (Q.obj (pKoszulTower p XE)) ⟶
      Q.obj ((levelwise L).mapCochainComplexPlus.obj (pKoszulTower p XE)) :=
    ObjectProperty.homMk ((levelwise L).mapDerivedCategoryFactors.hom.app (pKoszulTower p XE).obj)
  let t : levelwise L ⊣ levelwise V := au.whiskerRight ℕᵒᵖ
  rw [← (lim.rightDerivedFunctorPlus.mapIso mrE).cancel_iso_hom_left]
  change lim.rightDerivedFunctorPlus.map mrE.hom ≫
      lim.rightDerivedFunctorPlus.map mrE.inv ≫ phiPlusModel L V au p a ≫
      V.rightDerivedFunctorPlus.map (lim.rightDerivedFunctorPlus.map mrD.hom) = _
  rw [← lim.rightDerivedFunctorPlus.map_comp_assoc, Iso.hom_inv_id,
    lim.rightDerivedFunctorPlus.map_id, Category.id_comp]
  unfold phiPlusModel
  dsimp only []
  rw [← (derivedAdjPlus au).homEquiv_naturality_right]
  rw [Category.assoc, ← lim.rightDerivedFunctorPlus.map_comp]
  have hkt := koszul_truncate_square L p qE hzE qD hzD a' ((t.homEquiv WE WD).symm cT) hsq
  dsimp only at hkt
  rw [← hmrE_eq, ← hmrD_eq] at hkt
  let hT : (levelwise L).mapDerivedCategoryPlus.obj (Q.obj ((inDegreeZero _).obj WE)) ⟶
      Q.obj ((levelwise L).mapCochainComplexPlus.obj ((inDegreeZero _).obj WE)) :=
    ObjectProperty.homMk
      ((levelwise L).mapDerivedCategoryFactors.hom.app ((inDegreeZero _).obj WE).obj)
  let s : (levelwise L).mapCochainComplexPlus.obj ((inDegreeZero _).obj WE) ⟶
      (inDegreeZero _).obj WD :=
    ObjectProperty.homMk
      ((HomologicalComplex.singleMapHomologicalComplex (levelwise L) (.up ℤ) 0).hom.app WE ≫
        (CochainComplex.singleFunctor _ 0).map ((t.homEquiv WE WD).symm cT))
  erw [Category.assoc hK, hkt]
  rw [(lim : (ℕᵒᵖ ⥤ N) ⥤ N).rightDerivedFunctorPlus.map_comp
    ((levelwise L).mapDerivedCategoryPlus.map mrE.hom), ← Category.assoc (b.app _)]
  have hnat_b := b.naturality mrE.hom
  dsimp only [Functor.comp_map] at hnat_b
  rw [← hnat_b, Category.assoc, (derivedAdjPlus au).homEquiv_naturality_left,
    (derivedAdjPlus au).homEquiv_naturality_right]
  have hbt := boundedSquare_transpose L V au (by intros; exact InvertMu.derivedIso_hom_app_Q _ _ _) (Q.obj ((inDegreeZero _).obj WE))
  dsimp only at hbt
  change lim.rightDerivedFunctorPlus.map mrE.hom ≫
      ((derivedAdjPlus au).homEquiv _ _) (b.app (Q.obj ((inDegreeZero _).obj WE))) ≫
      V.rightDerivedFunctorPlus.map (lim.rightDerivedFunctorPlus.map (hT ≫ Q.map s)) = _
  rw [hbt, Category.assoc]
  have hnat_cL := (commuteLimitModel L V au).hom.naturality (hT ≫ Q.map s)
  dsimp only [Functor.comp_map] at hnat_cL
  rw [← hnat_cL, ← Category.assoc (lim.rightDerivedFunctorPlus.map ((derivedAdjPlus t).unit.app _)),
    ← lim.rightDerivedFunctorPlus.map_comp]
  have hsm : ((derivedAdjPlus t).homEquiv _ _) (hT ≫ Q.map s) =
      Q.map (ConstantsAssembly.singleMap (levelwise V) cT) ≫
        (levelwise V).mapCochainComplexPlusDerivedUnit.app ((inDegreeZero _).obj WD) :=
    singleMap_transpose (levelwise L) (levelwise V) t cT
  have hsm' : (derivedAdjPlus t).unit.app (Q.obj ((inDegreeZero _).obj WE)) ≫
      (levelwise V).rightDerivedFunctorPlus.map (hT ≫ Q.map s) =
      Q.map (ConstantsAssembly.singleMap (levelwise V) cT) ≫
        (levelwise V).mapCochainComplexPlusDerivedUnit.app ((inDegreeZero _).obj WD) :=
    (Adjunction.homEquiv_unit (derivedAdjPlus t) _ _ _).symm.trans hsm
  rw [hsm']
  rfl

end Reduction

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback
