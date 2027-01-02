module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Evaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Bounded
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_LocalizedDirect
import StacksFrontier.Topology.Sheaves.Cohomology.ExtensionByZero.DerivedAdjunction

/-!
# Sections of décalage after inverting the parameter

Paper: BMS Proposition 9.14, pp. 77–78; Complete I.3.5.3.2, p. 103.
On a Noetherian space the map from décalage of derived sections to derived sections of
décalage becomes, once the parameter is inverted, the removal of the décalage. The proof
represents the removal of presheaf décalage by two integral maps with a common target.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory TopologicalSpace
open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly Analytification
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 10000] directSheafify

section Reflection

private theorem restrictFull {R : Type 1} [CommRing R] (x : R)
    (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away x S] :
    (ModuleCat.restrictScalars.{1} (algebraMap R S)).Full where
  map_surjective {M N} f := by
    let g : M → N := fun v => f.hom v
    have hg (r : R) (v : M) : g (algebraMap R S r • v) = algebraMap R S r • g v :=
      f.hom.map_smul r v
    refine ⟨ModuleCat.ofHom (X := M) (Y := N)
      { toFun := g
        map_add' := fun v w => f.hom.map_add v w
        map_smul' := ?_ }, ?_⟩
    · intro s v
      obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (Submonoid.powers x) s
      change g (s • v) = s • g v
      have t := IsLocalization.map_units S b
      apply sub_eq_zero.mp
      apply (t.smul_eq_zero).mp
      rw [smul_sub, sub_eq_zero]
      rw [← hg, smul_smul, smul_smul, mul_comm, h, hg]
    · exact ConcreteCategory.hom_ext _ _ fun _ => rfl

private theorem derivedCounit {A B : Type 2} [Category.{1} A] [Category.{1} B]
    [Abelian A] [Abelian B] {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (a : F ⊣ G) [IsIso a.counit] : IsIso a.mapDerivedCategory.counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  apply (NatTrans.isIso_app_iff_of_iso _ (DerivedCategory.Q.objObjPreimageIso M)).mp
  let Y := DerivedCategory.Q.objPreimage M
  have e : a.mapDerivedCategory.counit.app (DerivedCategory.Q.obj Y) =
      F.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app Y) ≫
        F.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj Y) ≫
        DerivedCategory.Q.map ((a.counit.mapHomologicalComplex (.up ℤ)).app Y) := by
    simp only [Adjunction.mapDerivedCategory, Adjunction.localization_counit_app]
    rfl
  have : IsIso ((a.counit.mapHomologicalComplex (.up ℤ)).app Y) :=
    inferInstanceAs (IsIso ((NatIso.mapHomologicalComplex (asIso a.counit) (.up ℤ)).hom.app Y))
  rw [e]
  infer_instance

private theorem liftLocalizedMap {A B : Type 2} [Category.{1} A] [Category.{1} B]
    [Abelian A] [Abelian B] {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (a : F ⊣ G) [IsIso a.counit] {P Q : DerivedCategory A}
    (h : DerivedCategory.TStructure.t.plus P)
    (f : F.mapDerivedCategory.obj Q ⟶ F.mapDerivedCategory.obj P) :
    ∃ (W : DerivedCategory.Plus A) (u : P ⟶ W.obj) (b : Q ⟶ W.obj),
      IsIso (F.mapDerivedCategory.map u) ∧
      F.mapDerivedCategory.map b = f ≫ F.mapDerivedCategory.map u := by
  let t := a.mapDerivedCategory
  have : IsIso t.counit := derivedCounit a
  let W := G.mapDerivedCategoryPlus.obj (F.mapDerivedCategoryPlus.obj ⟨P, h⟩)
  refine ⟨W, t.unit.app P, t.homEquiv Q (F.mapDerivedCategory.obj P) f, ?_, ?_⟩
  · erw [← isIso_comp_right_iff _ (t.counit.app (F.mapDerivedCategory.obj P)),
      t.left_triangle_components]
    infer_instance
  · erw [← cancel_mono (t.counit.app (F.mapDerivedCategory.obj P)),
      Category.assoc, t.left_triangle_components, Category.comp_id]
    exact (t.homEquiv _ _).symm_apply_apply f

end Reflection

section Diagrams

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  {R : Type 1} [CommRing R] (x : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away x S]

local notation "LP" D:max => localizePresheafModel x S (Opposite D)
local notation "E" D:max => presheafEta D R x
local notation "α" D:max => presheafRemoveEta x S D
private theorem presheafLift (P : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} R))
    (hP : DerivedCategory.TStructure.t.plus P) :
    ∃ (W : DerivedCategory.Plus (Bᵒᵖ ⥤ ModuleCat.{1} R)) (a : P ⟶ W.obj)
      (b : (E B).obj P ⟶ W.obj), IsIso ((LP B).map a) ∧
      (LP B).map b = (α B).hom.app P ≫ (LP B).map a := by
  let F := ModuleCat.extendScalars.{1,1,1} (algebraMap R S)
  let G := ModuleCat.restrictScalars.{1} (algebraMap R S)
  let L := (Functor.whiskeringRight Bᵒᵖ _ _).obj F
  let U := (Functor.whiskeringRight Bᵒᵖ _ _).obj G
  let adj := ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)
  have : F.Additive := adj.left_adjoint_additive
  have : F.IsLeftAdjoint := adj.isLeftAdjoint
  have : PreservesFiniteLimits F := localizationLex x S
  have : PreservesFiniteLimits L := ⟨fun _ => by unfold L; infer_instance⟩
  have : G.IsRightAdjoint := adj.isRightAdjoint
  have : PreservesFiniteLimits U := ⟨fun _ => by unfold U; infer_instance⟩
  have : G.IsLeftAdjoint := (ModuleCat.restrictCoextendScalarsAdj.{1,1,1} (algebraMap R
      S)).isLeftAdjoint
  have : G.Full := restrictFull x S
  let t : L ⊣ U := adj.whiskerRight Bᵒᵖ
  exact liftLocalizedMap t (Q := (E B).obj P) hP ((α B).hom.app P)

end Diagrams

private theorem transferLift {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    (F : A ⥤ B) (G : C ⥤ D) (U : A ⥤ C) (V : B ⥤ D)
    (e : F ⋙ V ≅ U ⋙ G) {P Q W : A} {M : B} (t : F.obj P ⟶ M) [IsIso t]
    (a : P ⟶ W) (b : Q ⟶ W) (r : U.obj Q ⟶ U.obj P)
    (h : U.map b = r ≫ U.map a) :
    V.map (F.map b) = (e.hom.app Q ≫ G.map r ≫ e.inv.app P ≫ V.map t) ≫
      V.map (inv t ≫ F.map a) := by
  have na := e.inv.naturality a
  have nb := e.hom.naturality b
  dsimp only [Functor.comp_map] at na nb
  rw [V.map_comp, Category.assoc, Category.assoc, Category.assoc, ← V.map_comp_assoc,
    IsIso.hom_inv_id, V.map_id, Category.id_comp, ← na, ← G.map_comp_assoc, ← h,
    ← Category.assoc, ← nb, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

private theorem invertLift {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {X Y Z : A} (a : X ⟶ Y) [IsIso a] (b : X ⟶ Z)
    (h : IsIso (F.map b)) : IsIso (F.map (inv a ≫ b)) := by
  rw [F.map_comp]
  infer_instance

section Sheaves

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  {R : Type 1} [CommRing R] (x : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away x S]

local instance legBaseGrothendieck : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} R)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

local notation "LP" => localizePresheafModel x S Cᵒᵖ
local notation "LS" => localizeSheaf J x S
local notation "F" A:max => Functor.mapDerivedCategory (presheafToSheaf J (ModuleCat A : Type 2))
local notation "T" => totalRightDerived (sheafToPresheaf J (ModuleCat R : Type 2))
local notation "counit" => Adjunction.counit (derivedSheafificationAdj J R)

private theorem counitIso (M : DerivedCategory (Sheaf J (ModuleCat.{1} R))) :
    IsIso ((counit).app M) := by
  rw [derivedSheafificationAdj_eq]
  have h := retractionModel_eq_counit (presheafToSheaf J (ModuleCat.{1} R))
    (sheafToPresheaf J (ModuleCat.{1} R)) (sheafificationAdjunction J (ModuleCat.{1} R))
  exact (NatTrans.congr_app h M) ▸ inferInstanceAs (IsIso
    ((retractionModel (sheafToPresheaf J (ModuleCat.{1} R))
      (presheafToSheaf J (ModuleCat.{1} R))
      (asIso (sheafificationAdjunction J _).counit)).hom.app M))

private theorem sheafLift {M : DerivedCategory (Sheaf J (ModuleCat.{1} R))}
    {W : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} R)}
    (a : (T).obj M ⟶ W) (b : (presheafEta C R x).obj ((T).obj M) ⟶ W)
    (h : (LP).map b = (presheafRemoveEta x S C).hom.app ((T).obj M) ≫ (LP).map a) :
    have := counitIso J M
    (LS).map ((F R).map b) =
      (sheafIso J x S).hom.app M ≫ (LS).map (inv ((counit).app M) ≫ (F R).map a) := by
  intro hc
  rw [sheafIso_eq_presheafRemoveEta]
  exact transferLift (F R) (F S) LP LS (switchSheafificationModel J x S)
    ((counit).app M) a b _ h

end Sheaves

section Sections

variable {X : Type} [TopologicalSpace X] [NoetherianSpace X]
    {R : Type 1} [CommRing R] (x : R)
    (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away x S]

local notation "J" => liftedTopology X
local notation "L" => localizeModules x S
local notation "T" => localizeSheaf J x S
local notation "D" => DerivedCategory.Plus (Sheaf J (ModuleCat R : Type 2))
local notation "η" => sheafDecalage J x

private def localSectionsIso :
    DerivedCategory.Plus.ι ⋙ RΓ J R ⋙ L ≅
    DerivedCategory.Plus.ι ⋙ T ⋙ globalSections J S :=
  Functor.isoWhiskerLeft DerivedCategory.Plus.ι
    (Functor.isoWhiskerRight (eqToIso (sections_eq J R)) L) ≪≫ commute x S

private def removal (M : D) :
    (L).obj ((RΓ J R).obj ((η).obj M.obj)) ≅ (L).obj ((RΓ J R).obj M.obj) :=
  (localSectionsIso x S).app ⟨_, sheafBound J x M.obj M.property⟩ ≪≫
    (globalSections J S).mapIso ((sheafIso J x S).app M.obj) ≪≫
    (localSectionsIso x S).symm.app M

private theorem removal_test (M W : D) (a : M.obj ⟶ W.obj)
    (b : (η).obj M.obj ⟶ W.obj)
    (h : (T).map b = (sheafIso J x S).hom.app M.obj ≫ (T).map a) :
    (removal x S M).hom ≫ (L).map ((RΓ J R).map a) = (L).map ((RΓ J R).map b) := by
  let e := localSectionsIso (X := X) x S
  let P : D := ⟨_, sheafBound J x M.obj M.property⟩
  have na : (L).map ((RΓ J R).map a) ≫ e.hom.app W =
      e.hom.app M ≫ (globalSections J S).map ((T).map a) :=
    e.hom.naturality (ObjectProperty.homMk a : M ⟶ W)
  have nb : (L).map ((RΓ J R).map b) ≫ e.hom.app W =
      e.hom.app P ≫ (globalSections J S).map ((T).map b) :=
    e.hom.naturality (ObjectProperty.homMk b : P ⟶ W)
  rw [← cancel_mono (e.hom.app W), Category.assoc, na, nb, h, Functor.map_comp]
  change (e.hom.app P ≫ _ ≫ e.inv.app M) ≫ _ = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl

private theorem sections_iso (M W : D) (a : M.obj ⟶ W.obj) (h : IsIso ((T).map a)) :
    IsIso ((L).map ((RΓ J R).map a)) :=
  (NatIso.isIso_map_iff (localSectionsIso x S) (ObjectProperty.homMk a : M ⟶ W)).mpr
    (inferInstanceAs (IsIso ((globalSections J S).map ((T).map a))))

private theorem removal_eq (M : D) :
    (removal x S M).hom =
      (L).map ((eqToIso (sections_eq J R)).hom.app ((η).obj M.obj)) ≫
        (decalageSections x S).hom.app M ≫
        (L).map ((eqToIso (sections_eq J R)).inv.app M.obj) := by
  rw [decalageSections_hom_app x S M (sheafBound J x M.obj M.property)]
  simp only [removal, localSectionsIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.app_hom, NatTrans.comp_app, Functor.mapIso_hom, Category.assoc]
  rfl

end Sections

section SectionsModel

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (A : Type 1) [CommRing A]
    (x : A) (t : C)

local instance legSheafGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

local notation "V" => Functor.mapDerivedCategory
  (Functor.obj (evaluation _ (ModuleCat A : Type 2)) (op t))
local notation "T" => totalRightDerived (sheafToPresheaf J (ModuleCat A : Type 2))

/-- Paper: BMS Proposition 9.14, pp. 77–78. Décalage of derived sections, followed by the
unit of derived sheafification on the presheaf décalage. The isomorphism `a` computes derived
global sections as derived sections on the object `t`. -/
@[expose] def etaSectionsModel (a : RΓ J A ≅ T ⋙ V) :
    RΓ J A ⋙ moduleLEta x ⟶ sheafifiedEta J A x ⋙ RΓ J A :=
  (Functor.isoWhiskerRight a (moduleLEta x)).hom ≫
    (Functor.isoWhiskerLeft T (presheafEtaEvaluationModel x (op t))).inv ≫
    Functor.whiskerLeft (T ⋙ presheafEta C A x)
      (Functor.whiskerRight (derivedSheafificationAdj J A).unit V) ≫
    (Functor.isoWhiskerLeft (sheafifiedEta J A x) a).inv

end SectionsModel

section PasteRemoval

variable {P M N L : Type*} [Category* P] [Category* M] [Category* N] [Category* L]

private theorem pasteLift (E : P ⥤ P) (V : P ⥤ N) (V' : L ⥤ M) (F : N ⥤ M) (G : P ⥤ L)
    (κ : G ⋙ V' ≅ V ⋙ F) {X W : P} (a : X ⟶ W) (b : E.obj X ⟶ W)
    (r : G.obj (E.obj X) ⟶ G.obj X) {Y : N} (ε : V.obj (E.obj X) ⟶ Y)
    (m : F.obj Y ⟶ F.obj (V.obj X)) (h : G.map b = r ≫ G.map a)
    (hr : V'.map r ≫ κ.hom.app X = κ.hom.app (E.obj X) ≫ F.map ε ≫ m) :
    F.map (V.map b) = F.map ε ≫ m ≫ F.map (V.map a) := by
  have nb := κ.hom.naturality b
  have na := κ.hom.naturality a
  dsimp only [Functor.comp_map] at na nb
  rw [← cancel_epi (κ.hom.app (E.obj X)), ← nb, h, V'.map_comp, Category.assoc, na,
    reassoc_of% hr]

private theorem pasteCore (Γ : M ⥤ N) (T : M ⥤ P) (G : P ⥤ M) (adj : G ⊣ T) (V : P ⥤ N)
    (α : Γ ≅ T ⋙ V) (F : N ⥤ L) (H : N ⥤ N) (ρ : H ⋙ F ⟶ F) (E : P ⥤ P)
    (ε : E ⋙ V ≅ V ⋙ H) (X : M) [IsIso (adj.counit.app X)] {W : P} (a : T.obj X ⟶ W)
    (b : E.obj (T.obj X) ⟶ W)
    (h : F.map (V.map b) =
      F.map (ε.hom.app (T.obj X)) ≫ ρ.app (V.obj (T.obj X)) ≫ F.map (V.map a)) :
    F.map (H.map (α.hom.app X) ≫ ε.inv.app (T.obj X) ≫ V.map (adj.unit.app (E.obj (T.obj X))) ≫
        α.inv.app (G.obj (E.obj (T.obj X)))) ≫ F.map (Γ.map (G.map b)) =
      ρ.app (Γ.obj X) ≫ F.map (Γ.map (inv (adj.counit.app X) ≫ G.map a)) := by
  have hb := adj.unit.naturality b
  have ha := adj.unit.naturality a
  have ib := α.inv.naturality (G.map b)
  have ii : V.map (T.map (inv (adj.counit.app X) ≫ G.map a)) ≫ α.inv.app (G.obj W) =
    α.inv.app X ≫ Γ.map (inv (adj.counit.app X) ≫ G.map a) := α.inv.naturality _
  have hρ := ρ.naturality (α.hom.app X)
  dsimp only [Functor.comp_map, Functor.id_map] at hb ha ib hρ
  have ht : T.map (inv (adj.counit.app X)) = adj.unit.app (T.obj X) :=
    (cancel_mono (T.map (adj.counit.app X))).mp ((T.map_comp _ _).symm.trans
      ((congrArg T.map (IsIso.inv_hom_id _)).trans ((T.map_id _).trans
        (adj.right_triangle_components X).symm)))
  have hi : Γ.map (inv (adj.counit.app X) ≫ G.map a) =
      α.hom.app X ≫ V.map a ≫ V.map (adj.unit.app W) ≫ α.inv.app (G.obj W) := by
    rw [← cancel_epi (α.inv.app X), ← ii, T.map_comp, ht, ← ha, V.map_comp, Category.assoc,
      Iso.inv_hom_id_app_assoc]
  have hk : (H.map (α.hom.app X) ≫ ε.inv.app (T.obj X) ≫
      V.map (adj.unit.app (E.obj (T.obj X))) ≫ α.inv.app (G.obj (E.obj (T.obj X)))) ≫
        Γ.map (G.map b) = H.map (α.hom.app X) ≫ ε.inv.app (T.obj X) ≫ V.map b ≫
          V.map (adj.unit.app W) ≫ α.inv.app (G.obj W) := by
    simp only [Category.assoc]
    rw [← ib, ← V.map_comp_assoc, ← hb, V.map_comp_assoc]
  have hz : F.map (ε.inv.app (T.obj X)) ≫ F.map (ε.hom.app (T.obj X)) = 𝟙 _ := by
    rw [← F.map_comp, Iso.inv_hom_id_app, F.map_id]
  rw [← F.map_comp, hk, hi]
  simp only [F.map_comp]
  rw [h]
  simp only [Category.assoc]
  rw [reassoc_of% hz, reassoc_of% hρ]

end PasteRemoval

section Main

attribute [local instance] legSheafGrothendieck

variable {X : Type} [TopologicalSpace X] [NoetherianSpace X]
    {R : Type 1} [CommRing R] (x : R)
    (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away x S]

local notation "J" => liftedTopology X
local notation "L" => localizeModules x S
local notation "V" => Functor.mapDerivedCategory
  (Functor.obj (evaluation _ (ModuleCat R : Type 2)) (op (⟨⊤⟩ : FormalOpens X)))
local notation "T" => totalRightDerived (sheafToPresheaf J (ModuleCat R : Type 2))

/-- Paper: BMS Proposition 9.14, pp. 77–78; Complete I.3.5.3.2, p. 103. After inverting the
parameter, the map from décalage of sections to sections of décalage followed by the removal
of décalage on the sheaf is the removal of décalage on the complex of sections. -/
theorem etaSectionsModel_localized (a : RΓ J R ≅ T ⋙ V)
    (M : DerivedCategory.Plus (Sheaf J (ModuleCat.{1} R))) :
    (L).map ((etaSectionsModel J R x ⟨⊤⟩ a).app M.obj) ≫
        (L).map ((eqToIso (sections_eq J R)).hom.app ((sheafDecalage J x).obj M.obj)) ≫
        (decalageSections x S).hom.app M ≫
        (L).map ((eqToIso (sections_eq J R)).inv.app M.obj) =
      (moduleRemoveEta x S).hom.app ((RΓ J R).obj M.obj) := by
  refine (congrArg (_ ≫ ·) (removal_eq x S M).symm).trans ?_
  let F := presheafToSheaf J (ModuleCat.{1} R)
  have hP : DerivedCategory.TStructure.t.plus ((T).obj M.obj) :=
    rightBound (sheafToPresheaf J (ModuleCat.{1} R)) M.obj M.property
  obtain ⟨W, u, b, hu, hb⟩ := presheafLift x S ((T).obj M.obj) hP
  have := counitIso J M.obj
  let i := inv ((derivedSheafificationAdj J R).counit.app M.obj) ≫ F.mapDerivedCategory.map u
  let WJ := F.mapDerivedCategoryPlus.obj W
  have hi : IsIso ((L).map ((RΓ J R).map i)) := by
    apply sections_iso x S M WJ i
    have : IsIso ((localizeSheaf J x S).map (F.mapDerivedCategory.map u)) :=
      (NatIso.isIso_map_iff (switchSheafificationModel J x S) u).mpr
        (inferInstanceAs (IsIso ((presheafToSheaf J (ModuleCat.{1} S)).mapDerivedCategory.map
          ((localizePresheafModel x S (FormalOpens X)ᵒᵖ).map u))))
    exact invertLift (localizeSheaf J x S) ((derivedSheafificationAdj J R).counit.app M.obj)
      (F.mapDerivedCategory.map u) this
  have hr := removal_test x S M WJ i (F.mapDerivedCategory.map b) (sheafLift J x S u b hb)
  apply (cancel_mono ((L).map ((RΓ J R).map i))).mp
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hr).trans ?_)
  let t : FormalOpens X := ⟨⊤⟩
  have h := pasteLift (presheafEta (FormalOpens X) R x) V _ L
    (localizePresheafModel x S (FormalOpens X)ᵒᵖ) (evalSwitch x S (op t)) u b _ _ _ hb
    (presheafRemoveEta_evaluation x S (op t) _)
  exact pasteCore (RΓ J R) T F.mapDerivedCategory (derivedSheafificationAdj J R) V a L
    (moduleLEta x) (moduleRemoveEta x S).hom (presheafEta (FormalOpens X) R x)
    (presheafEtaEvaluationModel x (op t)) M.obj u b h

/-- The case of the standard localization away from the parameter. -/
theorem etaSectionsModel_away (a : RΓ J R ≅ T ⋙ V)
    (M : DerivedCategory.Plus (Sheaf J (ModuleCat.{1} R))) :
    (localizeModules x (Localization.Away x)).map ((etaSectionsModel J R x ⟨⊤⟩ a).app M.obj) ≫
        (localizeModules x (Localization.Away x)).map
          ((eqToIso (sections_eq J R)).hom.app ((sheafDecalage J x).obj M.obj)) ≫
        (decalageSections x (Localization.Away x)).hom.app M ≫
        (localizeModules x (Localization.Away x)).map
          ((eqToIso (sections_eq J R)).inv.app M.obj) =
      (moduleRemoveEta x (Localization.Away x)).hom.app ((RΓ J R).obj M.obj) :=
  etaSectionsModel_localized x (Localization.Away x) a M

end Main

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
