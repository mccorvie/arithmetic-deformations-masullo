module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Res
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Derived_Imports

/-!
# Derived limits via finite-width normalized Roos total complexes

Using the acyclic strict cobar resolution `strictCbTotal I` from
`CoherentPeriodChangeRoosLimit_Res`, we prove that the localized finite-width normalized Roos
total functor `roosDerivedLimit I : DerivedCategory (I ⥤ ModuleCat A) ⥤ DerivedCategory (ModuleCat A)`
is a total right derived functor of `lim` on unbounded complexes of diagrams over any finite poset
`I`, and that its bounded-below restriction `roosDerivedLimitPlus I` is a total right derived
functor of `lim` on `DerivedCategory.Plus`.

Consequently, whenever `I ⥤ ModuleCat A` has enough injectives (e.g. any finite poset `I`),
`roosDerivedLimit I` agrees canonically with `lim.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι`,
compatibly with the augmentation from ordinary limits, vertex projections, singleton covers, and
reindexing along poset functors `u : J ⥤ I`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.RoosLimit

open CategoryTheory Limits

section KanResolution

/-- A functorial `W`-resolution `(R, η)` of `C` such that `R ⋙ F` factors through the localization
`L : C ⥤ D` via `e : L ⋙ RF ≅ R ⋙ F` and `F.map (η.app (R.obj X))` is an isomorphism exhibits
`RF` as a right derived functor of `F` along `L` with unit `whiskerRight η F ≫ e.inv`. -/
theorem isRightDerivedFunctor_of_resolution
    {C D H : Type*} [Category* C] [Category* D] [Category* H]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    (F : C ⥤ H) (R : C ⥤ C) (η : 𝟭 C ⟶ R)
    (hη : ∀ X, W (η.app X))
    (RF : D ⥤ H) (e : L ⋙ RF ≅ R ⋙ F)
    (hR : ∀ X, IsIso (F.map (η.app (R.obj X)))) :
    RF.IsRightDerivedFunctor (Functor.whiskerRight η F ≫ e.inv) W := by
  rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension]
  let α : F ⟶ L ⋙ RF := Functor.whiskerRight η F ≫ e.inv
  let LηIso : L ≅ R ⋙ L :=
    NatIso.ofComponents
      (fun X => @asIso _ _ _ _ (L.map (η.app X)) (Localization.inverts L W _ (hη X)))
      (fun {X Y} f => by
        dsimp only [asIso_hom, Functor.comp_map]
        rw [← L.map_comp, ← L.map_comp]
        exact congrArg L.map (η.naturality f))
  let FηRIso : R ⋙ F ≅ R ⋙ R ⋙ F :=
    NatIso.ofComponents
      (fun X => @asIso _ _ _ _ (F.map (η.app (R.obj X))) (hR X))
      (fun {X Y} f => by
        dsimp only [asIso_hom, Functor.comp_map]
        rw [← F.map_comp, ← F.map_comp]
        exact congrArg F.map (η.naturality (R.map f)))
  have hdesc : ∀ T : Functor.LeftExtension L F,
      ∃ γ : RF ⟶ T.right, α ≫ Functor.whiskerLeft L γ = T.hom := by
    intro T
    let φ₀ : L ⋙ RF ⟶ L ⋙ T.right :=
      e.hom ≫ Functor.whiskerRight (Functor.whiskerRight η R) F ≫
        FηRIso.inv ≫ Functor.whiskerLeft R T.hom ≫ Functor.whiskerRight LηIso.inv T.right
    let γ : RF ⟶ T.right :=
      Localization.liftNatTrans L W (L ⋙ RF) (L ⋙ T.right) RF T.right φ₀
    refine ⟨γ, ?_⟩
    ext X
    have hγ : γ.app (L.obj X) = φ₀.app X := by
      simp [γ, Localization.Lifting.iso]
    dsimp only [α, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [hγ]
    dsimp only [φ₀, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [Category.assoc, Iso.inv_hom_id_app_assoc]
    have hη2 : F.map (η.app X) ≫ F.map (R.map (η.app X)) =
        F.map (η.app X) ≫ FηRIso.hom.app X := by
      dsimp only [FηRIso, NatIso.ofComponents_hom_app, asIso_hom]
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map (η.naturality (η.app X)).symm
    rw [← Category.assoc (F.map (η.app X)), hη2, Category.assoc,
      Iso.hom_inv_id_app_assoc]
    have hTnat := T.hom.naturality (η.app X)
    dsimp only [Functor.whiskeringLeft_obj_obj, Functor.comp_map, Functor.id_obj] at hTnat
    rw [← Category.assoc (F.map (η.app X)), hTnat, Category.assoc,
      ← T.right.map_comp]
    have hLcancel : L.map (η.app X) ≫ LηIso.inv.app X = 𝟙 (L.obj X) :=
      LηIso.hom_inv_id_app X
    rw [hLcancel, T.right.map_id]
    exact Category.comp_id _
  have huniq : ∀ (T : Functor.LeftExtension L F) (γ₁ γ₂ : RF ⟶ T.right),
      α ≫ Functor.whiskerLeft L γ₁ = T.hom →
      α ≫ Functor.whiskerLeft L γ₂ = T.hom → γ₁ = γ₂ := by
    intro T γ₁ γ₂ h₁ h₂
    refine Localization.natTrans_ext L W fun X => ?_
    have h1R : α.app (R.obj X) ≫ γ₁.app (L.obj (R.obj X)) = T.hom.app (R.obj X) :=
      congrArg (fun τ => τ.app (R.obj X)) h₁
    have h2R : α.app (R.obj X) ≫ γ₂.app (L.obj (R.obj X)) = T.hom.app (R.obj X) :=
      congrArg (fun τ => τ.app (R.obj X)) h₂
    have hαR_iso : IsIso (α.app (R.obj X)) := by
      have := hR X
      exact IsIso.comp_isIso' (hR X) inferInstance
    have hR_eq : γ₁.app (L.obj (R.obj X)) = γ₂.app (L.obj (R.obj X)) :=
      (cancel_epi (α.app (R.obj X))).mp (h1R.trans h2R.symm)
    have hnat1 := γ₁.naturality (L.map (η.app X))
    have hnat2 := γ₂.naturality (L.map (η.app X))
    dsimp only [Functor.id_obj] at hnat1 hnat2
    have hL_iso : IsIso (T.right.map (L.map (η.app X))) := by
      have : IsIso (L.map (η.app X)) := Localization.inverts L W _ (hη X)
      infer_instance
    exact (cancel_mono (T.right.map (L.map (η.app X)))).mp
      (hnat1.symm.trans (by rw [hR_eq, hnat2]))
  refine ⟨⟨IsInitial.ofUniqueHom
    (fun T => StructuredArrow.homMk (hdesc T).choose (by exact (hdesc T).choose_spec))
    (fun T m => ?_)⟩⟩
  ext : 1
  exact huniq T m.right (hdesc T).choose m.w (hdesc T).choose_spec

end KanResolution

attribute [local instance] HasDerivedCategory.standard

section UnboundedDerivedLimit

universe v

variable {A : Type} [CommRing A] (I : Type) [PartialOrder I] [Finite I]

/-- `roosNormTotal I ⋙ DerivedCategory.Q` inverts all quasi-isomorphisms of diagram complexes. -/
theorem roosNormTotal_inverts :
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{v} A) (.up ℤ)).IsInvertedBy
      (roosNormTotal (A := A) I ⋙ DerivedCategory.Q) := by
  intro K L f hf
  have : QuasiIso f := hf
  have : QuasiIso ((roosNormTotal (A := A) I).map f) := roosNormTotal_quasiIso I f
  exact Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{v} A) (.up ℤ)) _
    (HomologicalComplex.mem_quasiIso_iff _ |>.mpr inferInstance)

/-- The unbounded derived limit functor over a finite poset `I`, modeled by the finite-width
normalized Roos total complex `roosNormTotal I`. -/
def roosDerivedLimit :
    DerivedCategory (I ⥤ ModuleCat.{v} A) ⥤ DerivedCategory (ModuleCat.{v} A) :=
  Localization.lift (roosNormTotal (A := A) I ⋙ DerivedCategory.Q)
    (roosNormTotal_inverts (A := A) I) DerivedCategory.Q

/-- On any complex of diagrams `K`, `roosDerivedLimit I` computes `Q.obj (roosNormTotal I K)`. -/
def roosDerivedLimitQ :
    DerivedCategory.Q ⋙ roosDerivedLimit (A := A) I ≅
      roosNormTotal (A := A) I ⋙ DerivedCategory.Q :=
  Localization.fac (roosNormTotal (A := A) I ⋙ DerivedCategory.Q)
    (roosNormTotal_inverts (A := A) I) DerivedCategory.Q

/-- The canonical unit transformation `lim ⋙ Q ⟶ Q ⋙ roosDerivedLimit I`. -/
def roosDerivedLimitUnitQ :
    ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) ⟶
      DerivedCategory.Q ⋙ roosDerivedLimit (A := A) I :=
  Functor.whiskerRight (roosNormAug (A := A) I) DerivedCategory.Q ≫
    (roosDerivedLimitQ (A := A) I).inv

/-- `roosDerivedLimit I` is a total right derived functor of `lim` on the unbounded derived
category `DerivedCategory (I ⥤ ModuleCat A)`. -/
instance roosDerivedLimit_isRightDerivedFunctor :
    (roosDerivedLimit (A := A) I).IsRightDerivedFunctor
      (roosDerivedLimitUnitQ (A := A) I)
      (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{v} A) (.up ℤ)) := by
  let e : DerivedCategory.Q ⋙ roosDerivedLimit (A := A) I ≅
      strictCbTotal (A := A) I ⋙
        ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) :=
    roosDerivedLimitQ (A := A) I ≪≫
      Functor.isoWhiskerRight (limStrictCbIso (A := A) I).symm DerivedCategory.Q
  have hunit : Functor.whiskerRight (strictCbAug (A := A) I)
        ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) ≫
      e.inv = roosDerivedLimitUnitQ (A := A) I := by
    ext K
    dsimp only [e, roosDerivedLimitUnitQ, Iso.trans_inv, Functor.isoWhiskerRight_inv,
      Iso.symm_inv, NatTrans.comp_app, Functor.whiskerRight_app, Functor.comp_map]
    rw [← Category.assoc, ← DerivedCategory.Q.map_comp, limStrictCbIso_aug I K]
  rw [← hunit]
  refine isRightDerivedFunctor_of_resolution
    DerivedCategory.Q (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{v} A) (.up ℤ))
    ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (strictCbTotal (A := A) I) (strictCbAug (A := A) I)
    (fun K => (HomologicalComplex.mem_quasiIso_iff _).mpr (strictCbAug_quasiIso I K))
    (roosDerivedLimit (A := A) I) e ?_
  intro K
  have haug := limStrictCbIso_aug I ((strictCbTotal (A := A) I).obj K)
  have : QuasiIso ((roosNormAug (A := A) I).app ((strictCbTotal (A := A) I).obj K)) :=
    roosNormAug_strictCb_quasiIso I K
  have : QuasiIso
      (((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).map
        ((strictCbAug (A := A) I).app ((strictCbTotal (A := A) I).obj K))) := by
    have hcomp : QuasiIso ((((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).map
        ((strictCbAug (A := A) I).app ((strictCbTotal (A := A) I).obj K))) ≫
        (limStrictCbIso (A := A) I).hom.app ((strictCbTotal (A := A) I).obj K)) := by
      rw [haug]
      infer_instance
    exact quasiIso_of_comp_right _
      ((limStrictCbIso (A := A) I).hom.app ((strictCbTotal (A := A) I).obj K))
  exact Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{v} A) (.up ℤ)) _
    ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)

/-- `lim` admits a total right derived functor on the unbounded derived category of diagrams over
any finite poset `I`. -/
instance roosDerivedLimit_hasRightDerivedFunctor :
    ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ) ⋙
      DerivedCategory.Q).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{v} A) (.up ℤ)) :=
  Functor.HasRightDerivedFunctor.mk' (RF := roosDerivedLimit (A := A) I)
    (α := roosDerivedLimitUnitQ (A := A) I)

/-- Canonical isomorphism identifying `totalRightDerived lim` with `roosDerivedLimit I`. -/
def roosDerivedLimit_iso_totalRightDerived :
    ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ) ⋙
      DerivedCategory.Q).totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{v} A) (.up ℤ)) ≅
      roosDerivedLimit (A := A) I :=
  Functor.rightDerivedUnique _ (roosDerivedLimit (A := A) I)
    (((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ) ⋙
      DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q _)
    (roosDerivedLimitUnitQ (A := A) I)
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{v} A) (.up ℤ))

end UnboundedDerivedLimit

section Functoriality

universe v

variable {A : Type} [CommRing A]

/-- Reindexing morphism `roosDerivedLimit I ⟶ pre(u).mapDerivedCategory ⋙ roosDerivedLimit J`
for any monotone functor `u : J ⥤ I` between finite posets. -/
def roosDerivedLimitPull {I J : Type} [PartialOrder I] [Finite I] [PartialOrder J] [Finite J]
    (u : J ⥤ I) :
    roosDerivedLimit (A := A) I ⟶
      ((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapDerivedCategory ⋙
        roosDerivedLimit (A := A) J :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{v} A) (.up ℤ))
    (DerivedCategory.Q ⋙ roosDerivedLimit (A := A) I)
    (DerivedCategory.Q ⋙
      ((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapDerivedCategory ⋙
        roosDerivedLimit (A := A) J)
    (roosDerivedLimit (A := A) I)
    (((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapDerivedCategory ⋙
      roosDerivedLimit (A := A) J)
    ((roosDerivedLimitQ (A := A) I).hom ≫
      Functor.whiskerRight (roosNormPull (A := A) u) DerivedCategory.Q ≫
      Functor.whiskerLeft
        (((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapHomologicalComplex (.up ℤ))
        (roosDerivedLimitQ (A := A) J).inv ≫
      Functor.whiskerRight
        (((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapDerivedCategoryFactors).inv
        (roosDerivedLimit (A := A) J))

/-- Evaluation of `roosDerivedLimitPull u` on a complex `Q.obj K`. -/
theorem roosDerivedLimitPull_app_Q {I J : Type} [PartialOrder I] [Finite I]
    [PartialOrder J] [Finite J] (u : J ⥤ I) (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    (roosDerivedLimitPull (A := A) u).app (DerivedCategory.Q.obj K) =
      (roosDerivedLimitQ (A := A) I).hom.app K ≫
        DerivedCategory.Q.map ((roosNormPull (A := A) u).app K) ≫
        (roosDerivedLimitQ (A := A) J).inv.app
          ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapHomologicalComplex
            (.up ℤ)).obj K) ≫
        (roosDerivedLimit (A := A) J).map
          ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapDerivedCategoryFactors).inv.app
            K) := by
  simp [roosDerivedLimitPull, Localization.Lifting.iso]

/-- `roosDerivedLimitPull u` intertwines `roosDerivedLimitUnitQ` with `limPreComplex u`. -/
theorem roosDerivedLimitPull_unit {I J : Type} [PartialOrder I] [Finite I]
    [PartialOrder J] [Finite J] (u : J ⥤ I) (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    (roosDerivedLimitUnitQ (A := A) I).app K ≫
        (roosDerivedLimitPull (A := A) u).app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map (limPreComplex (A := A) u K) ≫
        (roosDerivedLimitUnitQ (A := A) J).app
          ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapHomologicalComplex
            (.up ℤ)).obj K) ≫
        (roosDerivedLimit (A := A) J).map
          ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapDerivedCategoryFactors).inv.app
            K) := by
  dsimp only [roosDerivedLimitUnitQ, NatTrans.comp_app, Functor.whiskerRight_app]
  rw [roosDerivedLimitPull_app_Q, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← DerivedCategory.Q.map_comp_assoc, roosNormAug_comp_pull u K,
    DerivedCategory.Q.map_comp, Category.assoc, Category.assoc]

/-- Vertex projection `roosDerivedLimit I ⟶ (ev i).mapDerivedCategory`. -/
def roosDerivedLimitProj {I : Type} [PartialOrder I] [Finite I] (i : I) :
    roosDerivedLimit (A := A) I ⟶
      ((evaluation I (ModuleCat.{v} A)).obj i).mapDerivedCategory :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{v} A) (.up ℤ))
    (DerivedCategory.Q ⋙ roosDerivedLimit (A := A) I)
    (DerivedCategory.Q ⋙ ((evaluation I (ModuleCat.{v} A)).obj i).mapDerivedCategory)
    (roosDerivedLimit (A := A) I)
    (((evaluation I (ModuleCat.{v} A)).obj i).mapDerivedCategory)
    ((roosDerivedLimitQ (A := A) I).hom ≫
      Functor.whiskerRight (roosNormProj (A := A) I i) DerivedCategory.Q ≫
      (((evaluation I (ModuleCat.{v} A)).obj i).mapDerivedCategoryFactors).inv)

/-- Evaluation of `roosDerivedLimitProj i` on a complex `Q.obj K`. -/
theorem roosDerivedLimitProj_app_Q {I : Type} [PartialOrder I] [Finite I] (i : I)
    (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    (roosDerivedLimitProj (A := A) i).app (DerivedCategory.Q.obj K) =
      (roosDerivedLimitQ (A := A) I).hom.app K ≫
        DerivedCategory.Q.map ((roosNormProj (A := A) I i).app K) ≫
        (((evaluation I (ModuleCat.{v} A)).obj i).mapDerivedCategoryFactors).inv.app K := by
  simp [roosDerivedLimitProj, Localization.Lifting.iso]

/-- `roosDerivedLimitUnitQ` followed by vertex projection `roosDerivedLimitProj i` is the limit
projection `limProjComplex I i`. -/
theorem roosDerivedLimitProj_unit {I : Type} [PartialOrder I] [Finite I] (i : I)
    (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    (roosDerivedLimitUnitQ (A := A) I).app K ≫
        (roosDerivedLimitProj (A := A) i).app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map (limProjComplex (A := A) I i K) ≫
        (((evaluation I (ModuleCat.{v} A)).obj i).mapDerivedCategoryFactors).inv.app K := by
  dsimp only [roosDerivedLimitUnitQ, NatTrans.comp_app, Functor.whiskerRight_app]
  rw [roosDerivedLimitProj_app_Q, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← DerivedCategory.Q.map_comp_assoc, roosNormAug_comp_proj I i K]

/-- Compatibility of `roosDerivedLimitPull u` with vertex projections `roosDerivedLimitProj j` on
a complex `Q.obj K`. -/
theorem roosDerivedLimitPull_comp_proj_Q {I J : Type} [PartialOrder I] [Finite I]
    [PartialOrder J] [Finite J] (u : J ⥤ I) (j : J)
    (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    (roosDerivedLimitPull (A := A) u).app (DerivedCategory.Q.obj K) ≫
        (roosDerivedLimitProj (A := A) j).app
          ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapDerivedCategory).obj
            (DerivedCategory.Q.obj K)) ≫
        (((evaluation J (ModuleCat.{v} A)).obj j).mapDerivedCategory).map
          ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapDerivedCategoryFactors).hom.app
            K) ≫
        (((evaluation J (ModuleCat.{v} A)).obj j).mapDerivedCategoryFactors).hom.app
          ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapHomologicalComplex
            (.up ℤ)).obj K) =
      (roosDerivedLimitProj (A := A) (u.obj j)).app (DerivedCategory.Q.obj K) ≫
        (((evaluation I (ModuleCat.{v} A)).obj (u.obj j)).mapDerivedCategoryFactors).hom.app K := by
  rw [roosDerivedLimitPull_app_Q, roosDerivedLimitProj_app_Q]
  simp only [Category.assoc]
  have hnat := (roosDerivedLimitProj (A := A) j).naturality
    ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapDerivedCategoryFactors).inv.app K)
  dsimp only [Functor.comp_obj] at hnat
  rw [← Category.assoc ((roosDerivedLimit (A := A) J).map _), hnat, Category.assoc]
  have hid : (((evaluation J (ModuleCat.{v} A)).obj j).mapDerivedCategory).map
      ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapDerivedCategoryFactors).inv.app K ≫
        (((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapDerivedCategoryFactors).hom.app K) =
      𝟙 _ := by
    rw [Iso.inv_hom_id_app]
    exact CategoryTheory.Functor.map_id _ _
  dsimp only [Functor.comp_obj] at hid
  rw [← Functor.map_comp_assoc, hid, Category.id_comp]
  rw [roosDerivedLimitProj_app_Q, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id, Category.comp_id, ← DerivedCategory.Q.map_comp,
    roosNormPull_comp_proj u j K]

/-- On a singleton poset (`Unique I`), `roosDerivedLimit I` is canonically isomorphic to evaluation
at `default`, with forward morphism `roosDerivedLimitProj default`. -/
def roosDerivedLimitSingletonIso (I : Type) [PartialOrder I] [Unique I] :
    roosDerivedLimit (A := A) I ≅
      ((evaluation I (ModuleCat.{v} A)).obj default).mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{v} A) (.up ℤ))
    (DerivedCategory.Q ⋙ roosDerivedLimit (A := A) I)
    (DerivedCategory.Q ⋙ ((evaluation I (ModuleCat.{v} A)).obj default).mapDerivedCategory)
    (roosDerivedLimit (A := A) I)
    (((evaluation I (ModuleCat.{v} A)).obj default).mapDerivedCategory)
    (roosDerivedLimitQ (A := A) I ≪≫
      Functor.isoWhiskerRight (roosNormTotalSingletonIso (A := A) I) DerivedCategory.Q ≪≫
      (((evaluation I (ModuleCat.{v} A)).obj default).mapDerivedCategoryFactors).symm)

theorem roosDerivedLimitSingletonIso_hom (I : Type) [PartialOrder I] [Unique I] :
    (roosDerivedLimitSingletonIso.{v} (A := A) I).hom =
      roosDerivedLimitProj.{v} (A := A) (default : I) := by
  refine Localization.natTrans_ext (DerivedCategory.Q (C := I ⥤ ModuleCat.{v} A))
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{v} A) (.up ℤ)) fun K => ?_
  rw [roosDerivedLimitProj_app_Q]
  simp [roosDerivedLimitSingletonIso, Localization.Lifting.iso]

end Functoriality

section BoundedBelowComparison

universe v

variable {A : Type} [CommRing A]

/-- `roosNormTotal I` preserves `IsStrictlyGE m` because every chain has non-negative length. -/
theorem roosNormTotal_isStrictlyGE (I : Type) [PartialOrder I]
    (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (m : ℤ) [K.IsStrictlyGE m] :
    ((roosNormTotal (A := A) I).obj K).IsStrictlyGE m := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun c => ?_)
  have hz : IsZero ((K.X (n - (c.1 : ℤ))).obj c.2.last) := by
    have hK : IsZero (K.X (n - (c.1 : ℤ))) :=
      K.isZero_of_isStrictlyGE m (n - (c.1 : ℤ)) (by omega)
    exact ((evaluation I (ModuleCat.{v} A)).obj c.2.last).map_isZero hK
  exact hz.eq_of_src (𝟙 _) 0 |> fun h => congrArg (fun g => g.hom (x c)) h

/-- `strictCbTotal I` preserves `IsStrictlyGE m` because every chain has non-negative length. -/
theorem strictCbTotal_isStrictlyGE (I : Type) [PartialOrder I]
    (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (m : ℤ) [K.IsStrictlyGE m] :
    ((strictCbTotal (A := A) I).obj K).IsStrictlyGE m := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  ext k : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun ⟨c, hc⟩ => ?_)
  have hz : IsZero ((K.X (n - (c.1 : ℤ))).obj c.2.last) := by
    have hK : IsZero (K.X (n - (c.1 : ℤ))) :=
      K.isZero_of_isStrictlyGE m (n - (c.1 : ℤ)) (by omega)
    exact ((evaluation I (ModuleCat.{v} A)).obj c.2.last).map_isZero hK
  exact hz.eq_of_src (𝟙 _) 0 |> fun h => congrArg (fun g => g.hom (x ⟨c, hc⟩)) h

/-- Bounded-below lift of `roosNormTotal I`. -/
@[expose] def roosNormTotalPlus (I : Type) [PartialOrder I] :
    CochainComplex.Plus (I ⥤ ModuleCat.{v} A) ⥤ CochainComplex.Plus (ModuleCat.{v} A) :=
  ObjectProperty.lift _ (CochainComplex.Plus.ι _ ⋙ roosNormTotal (A := A) I) fun K => by
    obtain ⟨m, hm⟩ := K.property
    exact ⟨m, roosNormTotal_isStrictlyGE I K.obj m⟩

/-- Bounded-below lift of `strictCbTotal I`. -/
@[expose] def strictCbTotalPlus (I : Type) [PartialOrder I] :
    CochainComplex.Plus (I ⥤ ModuleCat.{v} A) ⥤ CochainComplex.Plus (I ⥤ ModuleCat.{v} A) :=
  ObjectProperty.lift _ (CochainComplex.Plus.ι _ ⋙ strictCbTotal (A := A) I) fun K => by
    obtain ⟨m, hm⟩ := K.property
    exact ⟨m, strictCbTotal_isStrictlyGE I K.obj m⟩

/-- Bounded-below lift of `strictCbAug I`. -/
def strictCbAugPlus (I : Type) [PartialOrder I] :
    𝟭 (CochainComplex.Plus (I ⥤ ModuleCat.{v} A)) ⟶ strictCbTotalPlus (A := A) I where
  app K := ObjectProperty.homMk ((strictCbAug (A := A) I).app K.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ ((strictCbAug (A := A) I).naturality f.hom)

/-- Bounded-below lift of `roosNormAug I`. -/
def roosNormAugPlus (I : Type) [PartialOrder I] :
    (lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapCochainComplexPlus ⟶ roosNormTotalPlus (A := A) I where
  app K := ObjectProperty.homMk ((roosNormAug (A := A) I).app K.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ ((roosNormAug (A := A) I).naturality f.hom)

/-- Bounded-below lift of `limStrictCbIso I`. -/
def limStrictCbIsoPlus (I : Type) [PartialOrder I] :
    strictCbTotalPlus (A := A) I ⋙ (lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapCochainComplexPlus ≅
      roosNormTotalPlus (A := A) I :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk _ ((limStrictCbIso (A := A) I).app K.obj))
    (fun f => ObjectProperty.hom_ext _ ((limStrictCbIso (A := A) I).hom.naturality f.hom))

/-- Bounded-below lift of `roosNormPull u`. -/
def roosNormPullPlus {I J : Type} [PartialOrder I] [PartialOrder J] (u : J ⥤ I) :
    roosNormTotalPlus (A := A) I ⟶
      ((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapCochainComplexPlus ⋙
        roosNormTotalPlus (A := A) J where
  app K := ObjectProperty.homMk ((roosNormPull (A := A) u).app K.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ ((roosNormPull (A := A) u).naturality f.hom)

variable (I : Type) [PartialOrder I] [Finite I]

/-- `roosNormTotalPlus I ⋙ DerivedCategory.Plus.Q` inverts bounded-below quasi-isomorphisms. -/
theorem roosNormTotalPlus_inverts :
    (CochainComplex.Plus.quasiIso (I ⥤ ModuleCat.{v} A)).IsInvertedBy
      (roosNormTotalPlus (A := A) I ⋙ DerivedCategory.Plus.Q) := by
  intro K L f hf
  have : QuasiIso f.hom := hf
  exact Localization.inverts DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso (ModuleCat.{v} A)) _
    (show QuasiIso ((roosNormTotalPlus (A := A) I).map f).hom from roosNormTotal_quasiIso I f.hom)

/-- Bounded-below derived limit modeled by `roosNormTotalPlus I`. -/
def roosDerivedLimitPlus :
    DerivedCategory.Plus (I ⥤ ModuleCat.{v} A) ⥤ DerivedCategory.Plus (ModuleCat.{v} A) :=
  Localization.lift (roosNormTotalPlus (A := A) I ⋙ DerivedCategory.Plus.Q)
    (roosNormTotalPlus_inverts (A := A) I) DerivedCategory.Plus.Q

/-- On a bounded-below complex `K`, `roosDerivedLimitPlus I` computes
`Plus.Q.obj (roosNormTotalPlus I K)`. -/
def roosDerivedLimitPlusQ :
    DerivedCategory.Plus.Q ⋙ roosDerivedLimitPlus (A := A) I ≅
      roosNormTotalPlus (A := A) I ⋙ DerivedCategory.Plus.Q :=
  Localization.fac (roosNormTotalPlus (A := A) I ⋙ DerivedCategory.Plus.Q)
    (roosNormTotalPlus_inverts (A := A) I) DerivedCategory.Plus.Q

/-- Canonical unit `lim.mapCochainComplexPlus ⋙ Plus.Q ⟶ Plus.Q ⋙ roosDerivedLimitPlus I`. -/
def roosDerivedLimitPlusUnit :
    ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⟶
      DerivedCategory.Plus.Q ⋙ roosDerivedLimitPlus (A := A) I :=
  Functor.whiskerRight (roosNormAugPlus (A := A) I) DerivedCategory.Plus.Q ≫
    (roosDerivedLimitPlusQ (A := A) I).inv

/-- `roosDerivedLimitPlus I` is a total right derived functor of `lim` on `DerivedCategory.Plus`. -/
instance roosDerivedLimitPlus_isRightDerivedFunctor :
    (roosDerivedLimitPlus (A := A) I).IsRightDerivedFunctor
      (roosDerivedLimitPlusUnit (A := A) I)
      (CochainComplex.Plus.quasiIso (I ⥤ ModuleCat.{v} A)) := by
  let e : DerivedCategory.Plus.Q ⋙ roosDerivedLimitPlus (A := A) I ≅
      strictCbTotalPlus (A := A) I ⋙
        ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) :=
    roosDerivedLimitPlusQ (A := A) I ≪≫
      Functor.isoWhiskerRight (limStrictCbIsoPlus (A := A) I).symm DerivedCategory.Plus.Q
  have hunit : Functor.whiskerRight (strictCbAugPlus (A := A) I)
        ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ≫
      e.inv = roosDerivedLimitPlusUnit (A := A) I := by
    refine NatTrans.ext (funext fun K => ?_)
    dsimp only [e, roosDerivedLimitPlusUnit, Iso.trans_inv, Functor.isoWhiskerRight_inv,
      Iso.symm_inv, NatTrans.comp_app, Functor.whiskerRight_app, Functor.comp_map]
    rw [← Category.assoc, ← DerivedCategory.Plus.Q.map_comp]
    exact congrArg (fun g => DerivedCategory.Plus.Q.map g ≫ (roosDerivedLimitPlusQ (A := A) I).inv.app K)
      (ObjectProperty.hom_ext _ (limStrictCbIso_aug I K.obj))
  rw [← hunit]
  refine isRightDerivedFunctor_of_resolution
    DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso (I ⥤ ModuleCat.{v} A))
    ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q)
    (strictCbTotalPlus (A := A) I) (strictCbAugPlus (A := A) I)
    (fun K => show QuasiIso ((strictCbAug (A := A) I).app K.obj) from strictCbAug_quasiIso I K.obj)
    (roosDerivedLimitPlus (A := A) I) e ?_
  intro K
  have haug := limStrictCbIso_aug I ((strictCbTotal (A := A) I).obj K.obj)
  have : QuasiIso ((roosNormAug (A := A) I).app ((strictCbTotal (A := A) I).obj K.obj)) :=
    roosNormAug_strictCb_quasiIso I K.obj
  have : QuasiIso
      (((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).map
        ((strictCbAug (A := A) I).app ((strictCbTotal (A := A) I).obj K.obj))) := by
    have hcomp : QuasiIso ((((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).map
        ((strictCbAug (A := A) I).app ((strictCbTotal (A := A) I).obj K.obj))) ≫
        (limStrictCbIso (A := A) I).hom.app ((strictCbTotal (A := A) I).obj K.obj)) := by
      rw [haug]
      infer_instance
    exact quasiIso_of_comp_right _
      ((limStrictCbIso (A := A) I).hom.app ((strictCbTotal (A := A) I).obj K.obj))
  exact Localization.inverts DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso (ModuleCat.{v} A)) _
    (show QuasiIso (((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).map
      ((strictCbAug (A := A) I).app ((strictCbTotal (A := A) I).obj K.obj))) from inferInstance)

/-- `roosDerivedLimitPlus I` agrees with `roosDerivedLimit I` via the inclusion `Plus.ι`. -/
def roosDerivedLimitPlusCompιIso :
    roosDerivedLimitPlus (A := A) I ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ roosDerivedLimit (A := A) I :=
  Localization.liftNatIso DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso (I ⥤ ModuleCat.{v} A))
    (DerivedCategory.Plus.Q ⋙ roosDerivedLimitPlus (A := A) I ⋙ DerivedCategory.Plus.ι)
    (DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.ι ⋙ roosDerivedLimit (A := A) I)
    (roosDerivedLimitPlus (A := A) I ⋙ DerivedCategory.Plus.ι)
    (DerivedCategory.Plus.ι ⋙ roosDerivedLimit (A := A) I)
    (Functor.isoWhiskerRight (roosDerivedLimitPlusQ (A := A) I) DerivedCategory.Plus.ι ≪≫
      Functor.isoWhiskerLeft (roosNormTotalPlus (A := A) I)
        (DerivedCategory.Plus.QCompιIso (ModuleCat.{v} A)) ≪≫
      Functor.isoWhiskerLeft (CochainComplex.Plus.ι _) (roosDerivedLimitQ (A := A) I).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso (I ⥤ ModuleCat.{v} A)).symm
        (roosDerivedLimit (A := A) I))

/-- Canonical isomorphism `lim.rightDerivedFunctorPlus ≅ roosDerivedLimitPlus I` whenever
`I ⥤ ModuleCat A` has enough injectives. -/
def rightDerivedFunctorPlus_iso_roosDerivedLimitPlus
    [(lim : (I ⥤ ModuleCat.{v} A) ⥤ _).Additive]
    [EnoughInjectives (I ⥤ ModuleCat.{v} A)] :
    (lim : (I ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlus ≅
      roosDerivedLimitPlus (A := A) I :=
  Functor.rightDerivedUnique
    (lim : (I ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlus
    (roosDerivedLimitPlus (A := A) I)
    (lim : (I ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlusUnit
    (roosDerivedLimitPlusUnit (A := A) I)
    (CochainComplex.Plus.quasiIso (I ⥤ ModuleCat.{v} A))

/-- Compatibility of `rightDerivedFunctorPlus_iso_roosDerivedLimitPlus` with the units. -/
theorem rightDerivedFunctorPlus_iso_roosDerivedLimitPlus_unit
    [(lim : (I ⥤ ModuleCat.{v} A) ⥤ _).Additive]
    [EnoughInjectives (I ⥤ ModuleCat.{v} A)] (K : CochainComplex.Plus (I ⥤ ModuleCat.{v} A)) :
    (lim : (I ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedFunctorPlus_iso_roosDerivedLimitPlus (A := A) I).hom.app
          (DerivedCategory.Plus.Q.obj K) =
      (roosDerivedLimitPlusUnit (A := A) I).app K := by
  dsimp [rightDerivedFunctorPlus_iso_roosDerivedLimitPlus]
  simp

/-- Main bounded-below/unbounded comparison: for any finite poset `I` such that
`I ⥤ ModuleCat A` has enough injectives, `lim.rightDerivedFunctorPlus ⋙ Plus.ι` is naturally
isomorphic to `Plus.ι ⋙ roosDerivedLimit I`. -/
def roosDerivedLimit_plus_iso
    [(lim : (I ⥤ ModuleCat.{v} A) ⥤ _).Additive]
    [EnoughInjectives (I ⥤ ModuleCat.{v} A)] :
    (lim : (I ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ roosDerivedLimit (A := A) I :=
  Functor.isoWhiskerRight (rightDerivedFunctorPlus_iso_roosDerivedLimitPlus (A := A) I)
      DerivedCategory.Plus.ι ≪≫
    roosDerivedLimitPlusCompιIso (A := A) I

/-- Evaluation of `roosDerivedLimitPlusCompιIso` on `Plus.Q.obj K`. -/
private theorem roosDerivedLimitPlusCompιIso_hom_app_Q (K : CochainComplex.Plus (I ⥤ ModuleCat.{v} A)) :
    (roosDerivedLimitPlusCompιIso (A := A) I).hom.app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.ι.map ((roosDerivedLimitPlusQ (A := A) I).hom.app K) ≫
        (DerivedCategory.Plus.QCompιIso (ModuleCat.{v} A)).hom.app
          ((roosNormTotalPlus (A := A) I).obj K) ≫
        (roosDerivedLimitQ (A := A) I).inv.app K.obj ≫
        (roosDerivedLimit (A := A) I).map
          ((DerivedCategory.Plus.QCompιIso (I ⥤ ModuleCat.{v} A)).inv.app K) := by
  have h := Localization.liftNatTrans_app DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso (I ⥤ ModuleCat.{v} A))
    (DerivedCategory.Plus.Q ⋙ roosDerivedLimitPlus (A := A) I ⋙ DerivedCategory.Plus.ι)
    (DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.ι ⋙ roosDerivedLimit (A := A) I)
    (roosDerivedLimitPlus (A := A) I ⋙ DerivedCategory.Plus.ι)
    (DerivedCategory.Plus.ι ⋙ roosDerivedLimit (A := A) I)
    ((Functor.isoWhiskerRight (roosDerivedLimitPlusQ (A := A) I) DerivedCategory.Plus.ι ≪≫
      Functor.isoWhiskerLeft (roosNormTotalPlus (A := A) I)
        (DerivedCategory.Plus.QCompιIso (ModuleCat.{v} A)) ≪≫
      Functor.isoWhiskerLeft (CochainComplex.Plus.ι _) (roosDerivedLimitQ (A := A) I).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso (I ⥤ ModuleCat.{v} A)).symm
        (roosDerivedLimit (A := A) I)).hom) K
  change (Localization.liftNatTrans _ _ _ _ _ _ _).app (DerivedCategory.Plus.Q.obj K) = _
  rw [h]
  dsimp only [Localization.Lifting.iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app]
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- `roosDerivedLimit_plus_iso` intertwines `lim.rightDerivedFunctorPlusUnit` with
`roosDerivedLimitUnitQ`. -/
theorem roosDerivedLimit_plus_iso_unit
    [(lim : (I ⥤ ModuleCat.{v} A) ⥤ _).Additive]
    [EnoughInjectives (I ⥤ ModuleCat.{v} A)]
    (K : CochainComplex.Plus (I ⥤ ModuleCat.{v} A)) :
    DerivedCategory.Plus.ι.map ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlusUnit.app K) ≫
        (roosDerivedLimit_plus_iso (A := A) I).hom.app (DerivedCategory.Plus.Q.obj K) =
      (DerivedCategory.Plus.QCompιIso (ModuleCat.{v} A)).hom.app
          ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapCochainComplexPlus.obj K) ≫
        (roosDerivedLimitUnitQ (A := A) I).app K.obj ≫
        (roosDerivedLimit (A := A) I).map
          ((DerivedCategory.Plus.QCompιIso (I ⥤ ModuleCat.{v} A)).inv.app K) := by
  dsimp only [roosDerivedLimit_plus_iso, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    NatTrans.comp_app, Functor.whiskerRight_app]
  rw [← Category.assoc, ← DerivedCategory.Plus.ι.map_comp,
    rightDerivedFunctorPlus_iso_roosDerivedLimitPlus_unit I K]
  dsimp only [roosDerivedLimitPlusUnit, NatTrans.comp_app, Functor.whiskerRight_app]
  rw [roosDerivedLimitPlusCompιIso_hom_app_Q I K]
  have hcancel :
      DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map ((roosNormAugPlus (A := A) I).app K) ≫
          (roosDerivedLimitPlusQ (A := A) I).inv.app K) ≫
        DerivedCategory.Plus.ι.map ((roosDerivedLimitPlusQ (A := A) I).hom.app K) =
      DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map ((roosNormAugPlus (A := A) I).app K)) := by
    rw [← DerivedCategory.Plus.ι.map_comp, Category.assoc, Iso.inv_hom_id_app]
    simp
  rw [← Category.assoc, hcancel]
  have hQ := (DerivedCategory.Plus.QCompιIso (ModuleCat.{v} A)).hom.naturality
    ((roosNormAugPlus (A := A) I).app K)
  dsimp only [Functor.comp_map] at hQ
  rw [← Category.assoc, hQ, Category.assoc]
  exact congrArg (_ ≫ ·) (by
    dsimp only [roosDerivedLimitUnitQ, NatTrans.comp_app, Functor.whiskerRight_app]
    exact (Category.assoc _ _ _).symm)

/-- Bounded-below/unbounded comparison for an exact functor lifted to `DerivedCategory.Plus`. -/
def exactPlusCompιIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (eG : DerivedCategory.Plus.Q ⋙ G ≅ P.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) :
    G ⋙ DerivedCategory.Plus.ι ≅ DerivedCategory.Plus.ι ⋙ P.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
    (DerivedCategory.Plus.Q ⋙ G ⋙ DerivedCategory.Plus.ι)
    (DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.ι ⋙ P.mapDerivedCategory)
    (G ⋙ DerivedCategory.Plus.ι)
    (DerivedCategory.Plus.ι ⋙ P.mapDerivedCategory)
    (Functor.isoWhiskerRight eG DerivedCategory.Plus.ι ≪≫
      Functor.isoWhiskerLeft P.mapCochainComplexPlus (DerivedCategory.Plus.QCompιIso D) ≪≫
      Functor.isoWhiskerLeft (CochainComplex.Plus.ι C) P.mapDerivedCategoryFactors.symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso C).symm P.mapDerivedCategory)

/-- Characterizing equation of `exactPlusCompιIso` on a bounded-below complex. -/
theorem exactPlusCompιIso_hom_app_Q {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (eG : DerivedCategory.Plus.Q ⋙ G ≅ P.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q)
    (K : CochainComplex.Plus C) :
    (exactPlusCompιIso P G eG).hom.app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.ι.map (eG.hom.app K) ≫
        (DerivedCategory.Plus.QCompιIso D).hom.app (P.mapCochainComplexPlus.obj K) ≫
        P.mapDerivedCategoryFactors.inv.app K.obj ≫
        P.mapDerivedCategory.map ((DerivedCategory.Plus.QCompιIso C).inv.app K) := by
  simp [exactPlusCompιIso, Localization.Lifting.iso]

/-- Compatibility of `roosDerivedLimit_plus_iso` with any bounded-below derived restriction
`δ : lim.rightDerivedFunctorPlus ⟶ G ⋙ lim.rightDerivedFunctorPlus` induced by `limit.pre`
along a poset functor `u : J ⥤ I`. -/
theorem roosDerivedLimit_plus_iso_pull {J : Type} [PartialOrder J] [Finite J] (u : J ⥤ I)
    [(lim : (I ⥤ ModuleCat.{v} A) ⥤ _).Additive]
    [(lim : (J ⥤ ModuleCat.{v} A) ⥤ _).Additive]
    [EnoughInjectives (I ⥤ ModuleCat.{v} A)] [EnoughInjectives (J ⥤ ModuleCat.{v} A)]
    (G : DerivedCategory.Plus (I ⥤ ModuleCat.{v} A) ⥤ DerivedCategory.Plus (J ⥤ ModuleCat.{v} A))
    (eG : DerivedCategory.Plus.Q ⋙ G ≅
      ((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapCochainComplexPlus ⋙
        DerivedCategory.Plus.Q)
    (δ : (lim : (I ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlus ⟶
      G ⋙ (lim : (J ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlus)
    (hδ : ∀ K : CochainComplex.Plus (I ⥤ ModuleCat.{v} A),
      (lim : (I ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlusUnit.app K ≫
          δ.app (DerivedCategory.Plus.Q.obj K) =
        DerivedCategory.Plus.Q.map (ObjectProperty.homMk (limPreComplex (A := A) u K.obj)) ≫
          (lim : (J ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlusUnit.app
            ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapCochainComplexPlus).obj K) ≫
          (lim : (J ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlus.map (eG.inv.app K))
    (X : DerivedCategory.Plus (I ⥤ ModuleCat.{v} A)) :
    DerivedCategory.Plus.ι.map (δ.app X) ≫
        (roosDerivedLimit_plus_iso (A := A) J).hom.app (G.obj X) ≫
        (roosDerivedLimit (A := A) J).map
          ((exactPlusCompιIso ((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u) G eG).hom.app
            X) =
      (roosDerivedLimit_plus_iso (A := A) I).hom.app X ≫
        (roosDerivedLimitPull (A := A) u).app (DerivedCategory.Plus.ι.obj X) := by
  let pre := (Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u
  let δRoos : roosDerivedLimitPlus (A := A) I ⟶ G ⋙ roosDerivedLimitPlus (A := A) J :=
    Localization.liftNatTrans DerivedCategory.Plus.Q
      (CochainComplex.Plus.quasiIso (I ⥤ ModuleCat.{v} A))
      (DerivedCategory.Plus.Q ⋙ roosDerivedLimitPlus (A := A) I)
      (DerivedCategory.Plus.Q ⋙ G ⋙ roosDerivedLimitPlus (A := A) J)
      (roosDerivedLimitPlus (A := A) I)
      (G ⋙ roosDerivedLimitPlus (A := A) J)
      ((roosDerivedLimitPlusQ (A := A) I).hom ≫
        Functor.whiskerRight (roosNormPullPlus (A := A) u) DerivedCategory.Plus.Q ≫
        Functor.whiskerLeft pre.mapCochainComplexPlus (roosDerivedLimitPlusQ (A := A) J).inv ≫
        Functor.whiskerRight eG.inv (roosDerivedLimitPlus (A := A) J))
  have h1 : δ ≫ Functor.whiskerLeft G
        (rightDerivedFunctorPlus_iso_roosDerivedLimitPlus (A := A) J).hom =
      (rightDerivedFunctorPlus_iso_roosDerivedLimitPlus (A := A) I).hom ≫ δRoos := by
    refine Functor.rightDerived_ext
      (lim : (I ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlus
      (lim : (I ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso (I ⥤ ModuleCat.{v} A))
      (G ⋙ roosDerivedLimitPlus (A := A) J) _ _ ?_
    refine NatTrans.ext (funext fun K => ?_)
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app]
    rw [← Category.assoc, hδ K, Category.assoc, Category.assoc]
    have hnatJ := (rightDerivedFunctorPlus_iso_roosDerivedLimitPlus (A := A) J).hom.naturality
      (eG.inv.app K)
    dsimp only [Functor.comp_obj] at hnatJ
    rw [hnatJ, ← Category.assoc ((lim : (J ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlusUnit.app _),
      rightDerivedFunctorPlus_iso_roosDerivedLimitPlus_unit J]
    rw [← Category.assoc ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).rightDerivedFunctorPlusUnit.app K),
      rightDerivedFunctorPlus_iso_roosDerivedLimitPlus_unit I K]
    have hδR : δRoos.app (DerivedCategory.Plus.Q.obj K) =
        (roosDerivedLimitPlusQ (A := A) I).hom.app K ≫
          DerivedCategory.Plus.Q.map ((roosNormPullPlus (A := A) u).app K) ≫
          (roosDerivedLimitPlusQ (A := A) J).inv.app (pre.mapCochainComplexPlus.obj K) ≫
          (roosDerivedLimitPlus (A := A) J).map (eG.inv.app K) := by
      simp [δRoos, Localization.Lifting.iso]
    rw [hδR]
    dsimp only [roosDerivedLimitPlusUnit, NatTrans.comp_app, Functor.whiskerRight_app]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← DerivedCategory.Plus.Q.map_comp_assoc, ← DerivedCategory.Plus.Q.map_comp_assoc]
    congr 2
    exact ObjectProperty.hom_ext _ (roosNormAug_comp_pull u K.obj).symm
  have h2 : Functor.whiskerRight δRoos DerivedCategory.Plus.ι ≫
        Functor.whiskerLeft G (roosDerivedLimitPlusCompιIso (A := A) J).hom ≫
        Functor.whiskerRight (exactPlusCompιIso pre G eG).hom (roosDerivedLimit (A := A) J) =
      (roosDerivedLimitPlusCompιIso (A := A) I).hom ≫
        Functor.whiskerLeft DerivedCategory.Plus.ι (roosDerivedLimitPull (A := A) u) := by
    refine Localization.natTrans_ext DerivedCategory.Plus.Q
      (CochainComplex.Plus.quasiIso (I ⥤ ModuleCat.{v} A)) fun K => ?_
    dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    have hδR : δRoos.app (DerivedCategory.Plus.Q.obj K) =
        (roosDerivedLimitPlusQ (A := A) I).hom.app K ≫
          DerivedCategory.Plus.Q.map ((roosNormPullPlus (A := A) u).app K) ≫
          (roosDerivedLimitPlusQ (A := A) J).inv.app (pre.mapCochainComplexPlus.obj K) ≫
          (roosDerivedLimitPlus (A := A) J).map (eG.inv.app K) := by
      simp [δRoos, Localization.Lifting.iso]
    have hI := roosDerivedLimitPlusCompιIso_hom_app_Q I K
    have hJ := roosDerivedLimitPlusCompιIso_hom_app_Q J (pre.mapCochainComplexPlus.obj K)
    have hG : (exactPlusCompιIso pre G eG).hom.app (DerivedCategory.Plus.Q.obj K) =
        DerivedCategory.Plus.ι.map (eG.hom.app K) ≫
          (DerivedCategory.Plus.QCompιIso (J ⥤ ModuleCat.{v} A)).hom.app
            (pre.mapCochainComplexPlus.obj K) ≫
          pre.mapDerivedCategoryFactors.inv.app K.obj ≫
          pre.mapDerivedCategory.map
            ((DerivedCategory.Plus.QCompιIso (I ⥤ ModuleCat.{v} A)).inv.app K) := by
      simp [exactPlusCompιIso, Localization.Lifting.iso]
    have hnatJ := (roosDerivedLimitPlusCompιIso (A := A) J).hom.naturality (eG.inv.app K)
    dsimp only [Functor.comp_map, Functor.comp_obj] at hnatJ
    rw [hδR, DerivedCategory.Plus.ι.map_comp, DerivedCategory.Plus.ι.map_comp,
      DerivedCategory.Plus.ι.map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (DerivedCategory.Plus.ι.map ((roosDerivedLimitPlus (A := A) J).map _)),
      hnatJ, Category.assoc]
    change DerivedCategory.Plus.ι.map ((roosDerivedLimitPlusQ (A := A) I).hom.app K) ≫
        DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map ((roosNormPullPlus (A := A) u).app K)) ≫
        DerivedCategory.Plus.ι.map ((roosDerivedLimitPlusQ (A := A) J).inv.app (pre.mapCochainComplexPlus.obj K)) ≫
        (roosDerivedLimitPlusCompιIso (A := A) J).hom.app (DerivedCategory.Plus.Q.obj (pre.mapCochainComplexPlus.obj K)) ≫
        (roosDerivedLimit (A := A) J).map (DerivedCategory.Plus.ι.map (eG.inv.app K)) ≫
        (roosDerivedLimit (A := A) J).map ((exactPlusCompιIso pre G eG).hom.app (DerivedCategory.Plus.Q.obj K)) =
      (roosDerivedLimitPlusCompιIso (A := A) I).hom.app (DerivedCategory.Plus.Q.obj K) ≫
        (roosDerivedLimitPull (A := A) u).app (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj K))
    rw [← Functor.map_comp, hG]
    have hcancelG :
        DerivedCategory.Plus.ι.map (eG.inv.app K) ≫ DerivedCategory.Plus.ι.map (eG.hom.app K) =
          𝟙 _ := by
      rw [← DerivedCategory.Plus.ι.map_comp, Iso.inv_hom_id_app, DerivedCategory.Plus.ι.map_id]
    rw [← Category.assoc (DerivedCategory.Plus.ι.map (eG.inv.app K)), hcancelG, Category.id_comp]
    rw [hJ, hI]
    simp only [Category.assoc]
    have hcancelJ :
        DerivedCategory.Plus.ι.map ((roosDerivedLimitPlusQ (A := A) J).inv.app (pre.mapCochainComplexPlus.obj K)) ≫
          DerivedCategory.Plus.ι.map ((roosDerivedLimitPlusQ (A := A) J).hom.app (pre.mapCochainComplexPlus.obj K)) =
        𝟙 _ := by
      rw [← DerivedCategory.Plus.ι.map_comp, Iso.inv_hom_id_app, DerivedCategory.Plus.ι.map_id]
    rw [← Category.assoc (DerivedCategory.Plus.ι.map ((roosDerivedLimitPlusQ (A := A) J).inv.app _)),
      hcancelJ, Category.id_comp]
    refine congrArg (DerivedCategory.Plus.ι.map ((roosDerivedLimitPlusQ (A := A) I).hom.app K) ≫ ·) ?_
    simp only [DerivedCategory.Plus.QCompιIso_hom_app, DerivedCategory.Plus.QCompιIso_inv_app,
      CategoryTheory.Functor.map_id]
    change DerivedCategory.Q.map ((roosNormPull (A := A) u).app K.obj) ≫
        𝟙 _ ≫ ((roosDerivedLimitQ (A := A) J).inv.app
          ((pre.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫ 𝟙 _) ≫
        (roosDerivedLimit (A := A) J).map
          (𝟙 _ ≫ pre.mapDerivedCategoryFactors.inv.app K.obj ≫ 𝟙 _) =
      𝟙 _ ≫ ((roosDerivedLimitQ (A := A) I).inv.app K.obj ≫ 𝟙 _) ≫
        (roosDerivedLimitPull (A := A) u).app (DerivedCategory.Q.obj K.obj)
    simp only [Category.id_comp, Category.comp_id]
    rw [roosDerivedLimitPull_app_Q, Iso.inv_hom_id_app_assoc]
  have h1X := congrArg (fun τ => DerivedCategory.Plus.ι.map (τ.app X)) h1
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h1X
  rw [DerivedCategory.Plus.ι.map_comp, DerivedCategory.Plus.ι.map_comp] at h1X
  have h2X := congrArg (fun τ => τ.app X) h2
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h2X
  dsimp only [roosDerivedLimit_plus_iso, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    NatTrans.comp_app, Functor.whiskerRight_app]
  simp only [Category.assoc]
  rw [← Category.assoc (DerivedCategory.Plus.ι.map (δ.app X)), h1X, Category.assoc]
  exact congrArg (_ ≫ ·) h2X

end BoundedBelowComparison

end Masullo.Foundations.PrismaticSite.RoosLimit
