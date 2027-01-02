module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Precision

/-!
# Restriction of the comparison with the full precision diagram

Complete, Lemma II.2.1.2.1, p. 159, with the restriction maps of Theorem II.3.7.1.2, p. 202. For
a functor `U` of index categories and an isomorphism `D ∘ U ≅ D'` of diagrams of rings, the
comparisons of `D` and `D'` commute with restriction (`precisionComparison_reindex`).
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open Masullo.PartII.Chapter3.EtaleRestriction
open DerivedCategory.Plus (Q)
attribute [local instance] HasDerivedCategory.standard

universe u

/-! ### Derived restriction as a natural transformation -/

section Glue

variable {C : Type*} [Category* C]

private theorem pcr_glue {X W Y Z Z₀ V E : C} (a : X ⟶ Y) (u : W ⟶ Y) (hu : IsIso u) (r : Y ⟶ Z)
    (r₀ : X ⟶ Z₀) (b : Z₀ ⟶ Z) (q : W ⟶ V) (q' : V ⟶ Z) (c : Z ⟶ E) (e : Z₀ ⟶ E)
    (f : u ≫ r = q ≫ q') (n : a ≫ r = r₀ ≫ b) (h : b ≫ c = e) :
    (a ≫ inv u) ≫ q ≫ q' ≫ c = r₀ ≫ e := by
  rw [← h, ← reassoc_of% n, ← reassoc_of% f, Category.assoc, IsIso.inv_hom_id_assoc]

private theorem pcr_paste {X P L P₁ L₁ L₂ P₂ P₃ G G' : C} (c : X ⟶ P) (z : P ⟶ L) (e : P ⟶ P₁)
    (e' : L ⟶ L₁) (z₁ : P₁ ⟶ L₁) (m : L₁ ⟶ L₂) (μ : P₁ ⟶ P₂) (d : X ⟶ G) (g : G ⟶ G')
    (c₁ : G ⟶ P₂) (c₂ : G' ⟶ P₃) (q : P₂ ⟶ P₃) (z₂ : P₃ ⟶ L₂)
    (n : z ≫ e' = e ≫ z₁) (s : c ≫ e ≫ μ = d ≫ c₁) (t : g ≫ c₂ = c₁ ≫ q)
    (w : z₁ ≫ m = μ ≫ q ≫ z₂) : (c ≫ z) ≫ e' ≫ m = (d ≫ g) ≫ c₂ ≫ z₂ := by
  rw [Category.assoc, reassoc_of% n, w, Category.assoc, reassoc_of% t, ← reassoc_of% s]

end Glue

section Derived

variable {A : Type u} [CommRing A] {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
  (v : T ⥤ S) (J : GrothendieckTopology S) (K : GrothendieckTopology T)
  [v.IsContinuous K J] [v.IsCocontinuous K J]

local notation "R(" F ")" => Functor.rightDerivedFunctorPlus F
local notation "η(" F ")" => Functor.rightDerivedFunctorPlusUnit F

private theorem pcr_inverts : (CochainComplex.Plus.quasiIso _).IsInvertedBy
    ((sheafRestriction A v J K).mapCochainComplexPlus ⋙ Q ⋙ R(ChartSite.globalSections A K)) := by
  intro F F' i hi
  have (w : Sᵒᵖ) : HasLimitsOfShape (StructuredArrow w v.op) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  have : (sheafRestriction A v J K).IsLeftAdjoint :=
    (v.sheafAdjunctionCocontinuous (ModuleCat.{u} A) K J).isLeftAdjoint
  have : PreservesFiniteLimits (sheafRestriction A v J K) := by
    have : PreservesFiniteLimits (sheafRestriction A v J K ⋙ sheafToPresheaf K _) :=
      inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J (ModuleCat.{u} A) ⋙
        (Functor.whiskeringLeft _ _ _).obj v.op))
    exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf K _)
  have h : IsIso (Q.map ((sheafRestriction A v J K).mapCochainComplexPlus.map i)) :=
    exact_inverts (sheafRestriction A v J K) i hi
  exact Functor.map_isIso R(ChartSite.globalSections A K)
    (Q.map ((sheafRestriction A v J K).mapCochainComplexPlus.map i))

/-- Restriction of derived global sections along `v`, as a natural transformation in the complex
of sheaves. It is the one that extends restriction of ordinary sections. -/
def restrictionArrow : Q ⋙ R(ChartSite.globalSections A J) ⟶
    (sheafRestriction A v J K).mapCochainComplexPlus ⋙ Q ⋙ R(ChartSite.globalSections A K) :=
  derivedDesc (ChartSite.globalSections A J) _ (pcr_inverts v J K)
    (Functor.whiskerRight (NatTrans.mapCochainComplexPlus (sectionsRestriction A v J K)) Q ≫
      Functor.whiskerLeft (sheafRestriction A v J K).mapCochainComplexPlus
        η(ChartSite.globalSections A K))

/-- Characterizing lemma for `restrictionArrow`: its value on ordinary sections. -/
theorem restrictionArrow_fac (F : CochainComplex.Plus (Sheaf J (ModuleCat.{u} A))) :
    η(ChartSite.globalSections A J).app F ≫ (restrictionArrow v J K).app F =
      Q.map ((sectionsRestriction A v J K).mapCochainComplexPlus.app F) ≫
        η(ChartSite.globalSections A K).app
          ((sheafRestriction A v J K).mapCochainComplexPlus.obj F) :=
  NatTrans.congr_app (derivedDesc_fac _ _ (pcr_inverts v J K) _) F

/-- The map `derivedRestriction`, defined with the fixed injective resolution, is the natural
transformation `restrictionArrow` followed by the map of coefficients. -/
theorem derivedRestriction_eq {F : CochainComplex.Plus (Sheaf J (ModuleCat.{u} A))}
    {F' : CochainComplex.Plus (Sheaf K (ModuleCat.{u} A))}
    (φ : Q.obj ((sheafRestriction A v J K).mapCochainComplexPlus.obj F) ⟶ Q.obj F') :
    derivedRestriction v J K φ =
      (restrictionArrow v J K).app F ≫ R(ChartSite.globalSections A K).map φ := by
  let Γ₁ := ChartSite.globalSections A J
  let Γ₂ := ChartSite.globalSections A K
  let R₁ := (sheafRestriction A v J K).mapCochainComplexPlus
  let t := toInjectiveModel F
  have ht := sheafRestriction_inverts v J K F
  have hu : IsIso (η(Γ₁).app (injectiveModel F)) := isIso_unit_injectiveModel Γ₁ F
  have f := restrictionArrow_fac v J K (injectiveModel F)
  have n : R(Γ₁).map (Q.map t) ≫ (restrictionArrow v J K).app (injectiveModel F) =
      (restrictionArrow v J K).app F ≫ R(Γ₂).map (Q.map (R₁.map t)) :=
    (restrictionArrow v J K).naturality t
  have h : R(Γ₂).map (Q.map (R₁.map t)) ≫ R(Γ₂).map (inv (Q.map (R₁.map t)) ≫ φ) =
      R(Γ₂).map φ := by
    rw [← Functor.map_comp, IsIso.hom_inv_id_assoc]
  exact pcr_glue _ _ hu _ _ _ _ _ _ _ f n h

end Derived

section Zero

variable {B E B' E' : Type*} [Category* B] [Category* E] [Category* B'] [Category* E']
  [Abelian B] [Abelian E] [Abelian B'] [Abelian E']
  (P : B ⥤ E) (V : E ⥤ E') (F : B ⥤ B') (P' : B' ⥤ E')
  [P.Additive] [V.Additive] [F.Additive] [P'.Additive] (μ : P ⋙ V ⟶ F ⋙ P')

/-- A commutative square of objects gives a commutative square of complexes in degree zero. -/
theorem zeroMap_square {X : B} {Y : E} {X' : B'} {Y' : E'} (e : P.obj X ⟶ Y) (m : V.obj Y ⟶ Y')
    (c : F.obj X ⟶ X') (e' : P'.obj X' ⟶ Y')
    (h : V.map e ≫ m = μ.app X ≫ P'.map c ≫ e') :
    V.mapCochainComplexPlus.map (zeroMap P e) ≫ zeroMap V m =
      μ.mapCochainComplexPlus.app (ChartSite.inDegreeZero X) ≫
        P'.mapCochainComplexPlus.map (zeroMap F c) ≫ zeroMap P' e' := by
  refine to_inDegreeZero_ext ?_
  let x := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom
  have h₁ := zeroMap_zero P e
  have h₂ := zeroMap_zero V m
  have h₃ := zeroMap_zero F c
  have h₄ := zeroMap_zero P' e'
  have l : V.map ((zeroMap P e).hom.f 0) ≫ (zeroMap V m).hom.f 0 ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y').hom = V.map (P.map x) ≫ V.map e ≫ m := by
    rw [h₂]
    refine (V.map_comp_assoc _ _ _).symm.trans ?_
    exact (congrArg (fun t => V.map t ≫ m) h₁).trans (V.map_comp_assoc _ _ _)
  have r : P'.map ((zeroMap F c).hom.f 0) ≫ (zeroMap P' e').hom.f 0 ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y').hom =
        P'.map (F.map x) ≫ P'.map c ≫ e' := by
    rw [h₄]
    refine (P'.map_comp_assoc _ _ _).symm.trans ?_
    exact (congrArg (fun t => P'.map t ≫ e') h₃).trans (P'.map_comp_assoc _ _ _)
  refine (Category.assoc _ _ _).trans (l.trans ?_)
  rw [h]
  refine Eq.trans ?_ (congrArg (μ.app _ ≫ ·) r).symm |>.trans ?_
  · exact μ.naturality_assoc x _
  · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end Zero

/-! ### The square for objects in degree zero -/

section ZeroSquare

variable {B E B' E' M : Type*} [Category* B] [Category* E] [Category* B'] [Category* E']
  [Category* M] [Abelian B] [Abelian E] [Abelian B'] [Abelian E'] [Abelian M]
  [EnoughInjectives B] [EnoughInjectives E] [EnoughInjectives B'] [EnoughInjectives E']
  (Γ : B ⥤ M) (P : B ⥤ E) (L : E ⥤ M) [Γ.Additive] [P.Additive] [L.Additive] (ρ : Γ ⟶ P ⋙ L)
  (Γ' : B' ⥤ M) (P' : B' ⥤ E') (L' : E' ⥤ M) [Γ'.Additive] [P'.Additive] [L'.Additive]
  (ρ' : Γ' ⟶ P' ⋙ L')
  (R : B ⥤ B') (V : E ⥤ E') [R.Additive] [V.Additive]
  (s : Γ ⟶ R ⋙ Γ') (l : L ⟶ V ⋙ L') (μ : P ⋙ V ⟶ R ⋙ P')

local notation "R(" F ")" => Functor.rightDerivedFunctorPlus F
local notation "η(" F ")" => Functor.rightDerivedFunctorPlusUnit F
local notation "[" X "]₀" => ChartSite.inDegreeZero X

/-- The square `comparisonAlong_square` for objects in degree zero, followed by maps of objects:
`c` identifies the coefficients, and `e`, `e'` the values of `P` and `P'`. -/
theorem comparisonAlong_zero_square
    (sq : ∀ X, ρ.app X ≫ l.app (P.obj X) ≫ L'.map (μ.app X) = s.app X ≫ ρ'.app (R.obj X))
    (δ : Q ⋙ R(Γ) ⟶ R.mapCochainComplexPlus ⋙ Q ⋙ R(Γ'))
    (hδ : ∀ K, η(Γ).app K ≫ δ.app K = Q.map (s.mapCochainComplexPlus.app K) ≫
      η(Γ').app (R.mapCochainComplexPlus.obj K))
    (ε : Q ⋙ R(L) ⟶ V.mapCochainComplexPlus ⋙ Q ⋙ R(L'))
    (hε : ∀ K, η(L).app K ≫ ε.app K = Q.map (l.mapCochainComplexPlus.app K) ≫
      η(L').app (V.mapCochainComplexPlus.obj K))
    {X : B} {Y : E} {X' : B'} {Y' : E'} (e : P.obj X ⟶ Y) (m : V.obj Y ⟶ Y') (c : R.obj X ⟶ X')
    (hc : IsIso c) (e' : P'.obj X' ⟶ Y') (h₀ : V.map e ≫ m = μ.app X ≫ P'.map c ≫ e')
    (h : IsIso (η(P).app [X]₀)) (h' : IsIso (η(P').app [X']₀))
    (hR : IsIso (Q.map (R.mapCochainComplexPlus.map (toInjectiveModel [X]₀)))) :
    (comparisonAlong Γ P L ρ [X]₀ h ≫ R(L).map (Q.map (zeroMap P e))) ≫ ε.app [Y]₀ ≫
        R(L').map (Q.map (zeroMap V m)) =
      (δ.app [X]₀ ≫ R(Γ').map (Q.map (zeroMap R c))) ≫
        comparisonAlong Γ' P' L' ρ' [X']₀ h' ≫ R(L').map (Q.map (zeroMap P' e')) := by
  have hz : IsIso (zeroMap R c) := zeroMap_isIso R c hc
  have h₁ : IsIso (η(P').app (R.mapCochainComplexPlus.obj [X]₀)) :=
    (NatTrans.isIso_app_iff_of_iso η(P') (asIso (zeroMap R c))).mpr h'
  have q := comparisonAlong_square Γ P L ρ Γ' P' L' ρ' R V s l μ sq δ hδ ε hε [X]₀ h h₁ hR
  have t := comparisonAlong_natural Γ' P' L' ρ' (zeroMap R c) h₁ h'
  have n := ε.naturality (zeroMap P e)
  have w := congrArg (fun g => R(L').map (Q.map g)) (zeroMap_square P V R P' μ e m c e' h₀)
  refine pcr_paste _ _ _ _ _ _ _ _ _ _ _ _ _ n q t ?_
  refine (Functor.map_comp (Q ⋙ R(L')) _ _).symm.trans (w.trans ?_)
  refine (Functor.map_comp (Q ⋙ R(L')) _ _).trans (congrArg (_ ≫ ·) ?_)
  exact Functor.map_comp (Q ⋙ R(L')) _ _

end ZeroSquare

/-! ### Whole charts under reindexing -/

section Charts

variable {A : Type u} [CommRing A] {I I' : Type (u + 1)} [Category.{u} I] [Category.{u} I']
  {D : I ⥤ CommAlgCat.{u} A} {D' : I' ⥤ CommAlgCat.{u} A} (U : I' ⥤ I) (α : U ⋙ D ≅ D')

/-- The whole chart `T'_i`, regarded over `D`, is the whole chart `T_{U i}`. -/
@[expose] def wholeReindex (i : I') : (reindexCharts U α).obj (ChartSite.EtaleChart.whole D' i) ⟶
    ChartSite.EtaleChart.whole D (U.obj i) :=
  ⟨𝟙 _, CommRingCat.ofHom (α.hom.app i).hom.toRingHom, by
    erw [ChartSite.chartSchemeMap_id, Category.comp_id]⟩

attribute [local instance] reindexCharts_isContinuous reindexCharts_isCocontinuous

/-- The values of a sheaf on the whole charts of `D'`, computed over `D`. -/
@[expose] def wholeValuesReindex : wholeValues D ⋙ reindex A U ⟶
    sheafRestriction A (reindexCharts U α) (ChartSite.EtaleChart.topology D)
      (ChartSite.EtaleChart.topology D') ⋙ wholeValues D' where
  app X :=
    { app := fun i => X.obj.map (wholeReindex U α i).op
      naturality := fun i j g => by
        refine (X.obj.map_comp _ _).symm.trans (Eq.trans ?_ (X.obj.map_comp _ _))
        exact congrArg X.obj.map (Quiver.Hom.unop_inj (hom_whole_ext D
          ((Category.comp_id (U.map g)).trans (Category.id_comp (U.map g)).symm))) }
  naturality X Y g := NatTrans.ext (funext fun i => (g.hom.naturality (wholeReindex U α i).op).symm)

/-- The map of diagrams of `A`-modules underlying `α`. -/
@[expose] def levelsReindex :
    (reindex A U).obj (ChartSite.levelModules D) ⟶ ChartSite.levelModules D' :=
  Functor.whiskerRight α.hom
    (forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ _ (ModuleCat.{u} A))

/-- The structure sheaf of `D` restricts to the structure sheaf of `D'`. -/
@[expose] def sheafReindex : (sheafRestriction A (reindexCharts U α)
    (ChartSite.EtaleChart.topology D) (ChartSite.EtaleChart.topology D')).obj
      (ChartSite.EtaleChart.structureSheaf D) ⟶ ChartSite.EtaleChart.structureSheaf D' :=
  ⟨structureSheafPullback U α⟩

/-- On the whole charts, the restriction of functions is the map `α` of rings. -/
theorem wholeLevels_reindex : (reindex A U).map (wholeLevels D) ≫ levelsReindex U α =
    (wholeValuesReindex U α).app (ChartSite.EtaleChart.structureSheaf D) ≫
      (wholeValues D').map (sheafReindex U α) ≫ wholeLevels D' := by
  refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  rfl

variable [EssentiallySmall.{u} I] [EssentiallySmall.{u} I']

/-- The square of ordinary sections. -/
theorem sectionsToWhole_reindex
    (X : Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} A)) :
    (sectionsToWhole D).app X ≫ (limitRestriction (V := ModuleCat.{u} A) U).app
        ((wholeValues D).obj X) ≫ lim.map ((wholeValuesReindex U α).app X) =
      (sectionsRestriction A (reindexCharts U α) (ChartSite.EtaleChart.topology D)
        (ChartSite.EtaleChart.topology D')).app X ≫ (sectionsToWhole D').app
          ((sheafRestriction A (reindexCharts U α) (ChartSite.EtaleChart.topology D)
            (ChartSite.EtaleChart.topology D')).obj X) := by
  refine limit.hom_ext fun i => ?_
  have h₁ : (limitRestriction (V := ModuleCat.{u} A) U).app ((wholeValues D).obj X) ≫
      lim.map ((wholeValuesReindex U α).app X) ≫ limit.π _ i =
        limit.π ((wholeValues D).obj X) (U.obj i) ≫ X.obj.map (wholeReindex U α i).op :=
    (congrArg (_ ≫ ·) (limit.map_π _ i)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (limit.pre_π ((wholeValues D).obj X) U i)))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h₁)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (sectionsToWhole_π D X _)).trans ?_)
  refine (limit.w X.obj (wholeReindex U α i).op).trans (Eq.symm ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sectionsToWhole_π D' _ i)).trans
    (sectionsRestriction_π (reindexCharts U α) _ _ X (op (ChartSite.EtaleChart.whole D' i))))

/-- The map `sheafReindex`, for the complexes in degree zero. -/
@[expose] def complexReindex : (sheafRestriction A (reindexCharts U α)
    (ChartSite.EtaleChart.topology D) (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.obj
      (ChartSite.structureComplex D) ⟶ ChartSite.structureComplex D' :=
  zeroMap _ (sheafReindex U α)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159, with the restriction maps of Theorem II.3.7.1.2,
p. 202. The canonical comparisons with the full diagrams of `D` and of `D' ≅ D ∘ U`, precision
included, commute with restriction. -/
theorem precisionComparison_reindex :
    (precisionComparison D).hom ≫ (limitPullback A U).app
        (ChartSite.inDegreeZero (ChartSite.levelModules D)) ≫
          (ChartSite.derivedLimit A I').map (Q.map (zeroMap (reindex A U) (levelsReindex U α))) =
      derivedRestriction (reindexCharts U α) (ChartSite.EtaleChart.topology D)
        (ChartSite.EtaleChart.topology D') (Q.map (complexReindex U α)) ≫
          (precisionComparison D').hom := by
  let v := reindexCharts U α
  have hs : IsIso (sheafReindex U α) := by
    have : IsIso ((sheafToPresheaf _ (ModuleCat.{u} A)).map (sheafReindex U α)) :=
      structureSheafPullback_isIso U α
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  refine Eq.trans ?_ (congrArg (· ≫ (precisionComparison D').hom)
    (derivedRestriction_eq v _ _ (Q.map (complexReindex U α))).symm)
  exact comparisonAlong_zero_square _ (wholeValues D) lim (sectionsToWhole D)
    _ (wholeValues D') lim (sectionsToWhole D') (sheafRestriction A v _ _) (reindex A U)
    (sectionsRestriction A v _ _) (limitRestriction (V := ModuleCat.{u} A) U)
    (wholeValuesReindex U α) (sectionsToWhole_reindex U α)
    (restrictionArrow v _ _) (restrictionArrow_fac v _ _)
    (limitPullback A U) (fun M => NatTrans.congr_app (limitPullback_fac A U) M)
    (wholeLevels D) (levelsReindex U α) (sheafReindex U α) hs (wholeLevels D')
    (wholeLevels_reindex U α) (wholeValues_unit_isIso D) (wholeValues_unit_isIso D')
    (sheafRestriction_inverts v _ _ (ChartSite.structureComplex D))

end Charts

end Masullo.ADIV.PrimewiseComparisonUncompleted
