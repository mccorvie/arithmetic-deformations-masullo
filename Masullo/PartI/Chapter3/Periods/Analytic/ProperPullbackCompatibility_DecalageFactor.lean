module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_LocalizedDirect
import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_DecalageFactor_Imports

/-!
# Removal of décalage on localized sections

Paper: Complete I.3.5.3.2, p. 104. Represent a map of localized diagrams
by a pair of integral maps with common target. Reindex these maps before
taking the sheafification mate. This only uses commutation with localization
on one site at a time.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ProperPullback
open CategoryTheory CategoryTheory.Limits Opposite Stacks.DerivedFunctor
open TopologicalSpace
open InvertMu PullbackClosure PullbackFinal Analytification ProEtale ConstantsAssembly
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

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
local notation "v" A:max u:max =>
  Functor.mapDerivedCategory (Functor.obj (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ ((ModuleCat A : Type 2)))
    (Functor.op u))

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
  have : G.IsLeftAdjoint := (ModuleCat.restrictCoextendScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have : G.Full := restrictFull x S
  let t : L ⊣ U := adj.whiskerRight Bᵒᵖ
  exact liftLocalizedMap t (Q := (E B).obj P) hP ((α B).hom.app P)

private theorem reindexLift (u : C ⥤ B)
    {M : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} R)}
    {P W : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} R)}
    (g : M ⟶ (v R u).obj P) (a : P ⟶ W) (b : (E B).obj P ⟶ W)
    (h : (LP B).map b = (α B).hom.app P ≫ (LP B).map a) :
    (LP C).map ((E C).map g ≫ (presheafEtaReindex R x u).hom.app P ≫ (v R u).map b) =
      (α C).hom.app M ≫ (LP C).map (g ≫ (v R u).map a) := by
  let e := switchPresheafPull x S u
  have nb := e.hom.naturality b
  have na := e.hom.naturality a
  have ng := (α C).hom.naturality g
  dsimp only [Functor.comp_map] at nb na ng
  rw [← cancel_mono (e.hom.app W), Functor.map_comp, Functor.map_comp, Functor.map_comp]
  have h₁ := presheafRemoveEta_reindex x S u P
  dsimp only at h₁
  simp only [Category.assoc]
  erw [nb, h, Functor.map_comp, reassoc_of% h₁, ← na, ← Category.assoc, ng,
    Category.assoc, Category.assoc]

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

local instance wittSheafGroth : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} R)) :=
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

section Transfer

private theorem pasteTests {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    {A B A' B' U V : C} (a : A ⟶ B) (e : A' ⟶ B') (w : U ⟶ V)
    (r : L.obj A' ⟶ L.obj A) (s : L.obj B' ⟶ L.obj B)
    (i : A ⟶ U) (j : B ⟶ V) (k : A' ⟶ U) (l : B' ⟶ V)
    (hi : r ≫ L.map i = L.map k) (hj : s ≫ L.map j = L.map l)
    (hm : IsIso (L.map j)) (ha : a ≫ j = i ≫ w) (he : e ≫ l = k ≫ w) :
    L.map e ≫ s = r ≫ L.map a := by
  rw [← cancel_mono (L.map j), Category.assoc, hj, ← L.map_comp, he, L.map_comp,
    ← hi, Category.assoc, ← L.map_comp, ← ha, L.map_comp, Category.assoc]

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (J : GrothendieckTopology C) (K : GrothendieckTopology B)
  (R : Type 1) [CommRing R] (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u]

private theorem sections_test
    {M W : DerivedCategory (Sheaf J (ModuleCat.{1} R))}
    {N Z : DerivedCategory (Sheaf K (ModuleCat.{1} R))}
    (a : M ⟶ (derivedPush J K R u).obj N) (d : W ⟶ (derivedPush J K R u).obj Z)
    (i : M ⟶ W) (j : N ⟶ Z) (h : a ≫ (derivedPush J K R u).map j = i ≫ d) :
    sectionsMap J K R u a ≫ (RΓ K R).map j =
      (RΓ J R).map i ≫ sectionsMap J K R u d := by
  have n := (sectionsPush J K R u).inv.naturality j
  dsimp only [Functor.comp_map] at n
  unfold sectionsMap
  rw [Category.assoc, ← n, ← Category.assoc, ← Functor.map_comp, h, Functor.map_comp,
    Category.assoc]

end Transfer

section Mates

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {L : C ⥤ D} {T : D ⥤ C} {L' : E ⥤ F} {T' : F ⥤ E}
  (s : L ⊣ T) (t : L' ⊣ T') (v : C ⥤ E) (U : D ⥤ F) (e : U ⋙ T' ≅ T ⋙ v)

private theorem ordinary_test {M : F} {N : D} {W : C} (f : M ⟶ U.obj N) (a : T.obj N ⟶ W)
    [IsIso (s.counit.app N)] [IsIso (t.counit.app M)] :
    f ≫ U.map (inv (s.counit.app N) ≫ L.map a) =
      (inv (t.counit.app M) ≫ L'.map ((T'.map f ≫ e.hom.app N) ≫ v.map a)) ≫
        ((mateEquiv (G := v) (H := U) s t).symm e.inv).app W := by
  let d := (mateEquiv (G := v) (H := U) s t).symm e.inv
  have n := d.naturality a
  have c := mateEquiv_counit_symm (G := v) (H := U) s t e.inv N
  have m := t.counit.naturality f
  dsimp only [Functor.comp_map, Functor.id_map] at n m
  have z : d.app (T.obj N) =
      L'.map (e.inv.app N) ≫ t.counit.app (U.obj N) ≫ U.map (inv (s.counit.app N)) := by
    erw [← Category.assoc, c, Category.assoc, ← U.map_comp, IsIso.hom_inv_id, U.map_id,
      Category.comp_id]
  rw [← cancel_epi (t.counit.app M), ← Category.assoc, ← m, U.map_comp, Category.assoc,
    ← Category.assoc (t.counit.app M), IsIso.hom_inv_id_assoc, L'.map_comp, Category.assoc,
    n, z, Category.assoc, Category.assoc, L'.map_comp, Category.assoc,
    ← L'.map_comp_assoc (e.hom.app N), Iso.hom_inv_id_app, L'.map_id, Category.id_comp]

private theorem eta_test (P : E ⥤ E) (Q : C ⥤ C) (r : v ⋙ P ≅ Q ⋙ v)
    (d : v ⋙ L' ⟶ L ⋙ U) {M : F} {N : D} {W : C} (f : M ⟶ U.obj N)
    (b : Q.obj (T.obj N) ⟶ W) :
    (T' ⋙ P ⋙ L').map f ≫
      (L'.map (P.map (e.hom.app N) ≫ r.hom.app (T.obj N)) ≫ d.app (Q.obj (T.obj N))) ≫
        U.map (L.map b) =
      L'.map (P.map (T'.map f ≫ e.hom.app N) ≫ r.hom.app (T.obj N) ≫ v.map b) ≫
        d.app W := by
  have n := d.naturality b
  dsimp only [Functor.comp_map] at n ⊢
  simp only [Functor.map_comp, Category.assoc, n]

end Mates

section Naturality

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NoetherianSpace X] [NoetherianSpace Y] {R : Type 1} [CommRing R] (x : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away x S]

local notation "J" => liftedTopology X
local notation "K" => liftedTopology Y
local notation "L" => localizeModules x S

private theorem removal_natural (u : FormalOpens X ⥤ FormalOpens Y)
    [u.IsContinuous J K] [RepresentablyFlat u]
    (M : DerivedCategory.Plus (Sheaf J (ModuleCat.{1} R)))
    (N : DerivedCategory.Plus (Sheaf K (ModuleCat.{1} R)))
    (f : M.obj ⟶ (derivedPush J K R u).obj N.obj) :
    (L).map (sectionsMap J K R u ((sheafifiedEta J R x).map f ≫
        (sheafifiedEtaPush J K R x u).app N.obj)) ≫ (removal x S N).hom =
      (removal x S M).hom ≫ (L).map (sectionsMap J K R u f) := by
  let F := presheafToSheaf J (ModuleCat.{1} R)
  let G := presheafToSheaf K (ModuleCat.{1} R)
  have : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} R)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _
  have : IsGrothendieckAbelian.{1} (Sheaf K (ModuleCat.{1} R)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} K _
  let T := totalRightDerived (sheafToPresheaf J (ModuleCat.{1} R))
  let P := (totalRightDerived (sheafToPresheaf K (ModuleCat.{1} R))).obj N.obj
  have hP : DerivedCategory.TStructure.t.plus P :=
    rightBound (sheafToPresheaf K (ModuleCat.{1} R)) N.obj N.property
  obtain ⟨W, a, b, ha, hb⟩ := presheafLift x S P hP
  let V := (Functor.whiskeringLeft _ _ (ModuleCat.{1} R)).obj u.op
  let v := V.mapDerivedCategory
  let U := derivedPush J K R u
  let e := sectionsReindex J K R u
  let g := T.map f ≫ e.hom.app N.obj
  let d := (mateEquiv (G := v) (H := U) (derivedSheafificationAdj K R)
    (derivedSheafificationAdj J R)).symm e.inv
  have := counitIso J M.obj
  have := counitIso K N.obj
  let i := inv ((derivedSheafificationAdj J R).counit.app M.obj) ≫
    F.mapDerivedCategory.map (g ≫ v.map a)
  let j := inv ((derivedSheafificationAdj K R).counit.app N.obj) ≫ G.mapDerivedCategory.map a
  let k := F.mapDerivedCategory.map ((presheafEta _ R x).map g ≫
    (presheafEtaReindex R x u).hom.app P ≫ v.map b)
  let l := G.mapDerivedCategory.map b
  let WJ := F.mapDerivedCategoryPlus.obj (V.mapDerivedCategoryPlus.obj W)
  let WK := G.mapDerivedCategoryPlus.obj W
  refine pasteTests L _ _ (sectionsMap J K R u (d.app W.obj)) _ _
    ((RΓ J R).map i) ((RΓ K R).map j) ((RΓ J R).map k) ((RΓ K R).map l)
    (removal_test x S M WJ i k (sheafLift J x S _ _ (reindexLift x S u g a b hb)))
    (removal_test x S N WK j l (sheafLift K x S _ _ hb)) ?_ ?_ ?_
  · apply sections_iso x S N WK j
    have : IsIso ((localizeSheaf K x S).map (G.mapDerivedCategory.map a)) :=
      (NatIso.isIso_map_iff (switchSheafificationModel K x S) a).mpr
        (inferInstanceAs (IsIso ((presheafToSheaf K (ModuleCat.{1} S)).mapDerivedCategory.map
          ((localizePresheafModel x S (FormalOpens Y)ᵒᵖ).map a))))
    exact invertLift (localizeSheaf K x S) ((derivedSheafificationAdj K R).counit.app N.obj)
      (G.mapDerivedCategory.map a) this
  · exact sections_test J K R u f (d.app W.obj) i j
      (ordinary_test (derivedSheafificationAdj K R) (derivedSheafificationAdj J R) v U e f a)
  · apply sections_test J K R u _ (d.app W.obj) k l
    rw [sheafifiedEtaPush_app]
    erw [Category.assoc]
    exact eta_test v U e (presheafEta _ R x) (presheafEta _ R x)
      (presheafEtaReindex R x u) d f b

end Naturality

section Presentation

private theorem presentComparison {C D V W : Type*}
    [Category* C] [Category* D] [Category* V] [Category* W]
    (P : C ⥤ D) {F F' : D ⥤ D} {G G' : D ⥤ V} {B B' : C ⥤ V}
    {X X' : C} (hF : F = F') (hG : G = G') (hB : B = B') (hX : X = X')
    {K L : V ⥤ W} (t : K ≅ L) (Q : D → Prop) (h : Q (P.obj X)) (h' : Q (P.obj X'))
    (e : ∀ Y : D, Q Y → (L.obj (G'.obj (F'.obj Y)) ≅ L.obj (G'.obj Y)))
    (s : P ⋙ G' ≅ B') (w : B ≅ P ⋙ G)
    (hw : (eqToIso hG).hom.app (P.obj X) ≫ s.hom.app X ≫ (eqToIso hB).inv.app X =
      w.inv.app X) :
    K.map (G.map ((eqToIso hF).inv.app (P.obj X))) ≫
      (t.app (G.obj (F.obj (P.obj X))) ≪≫
        (show L.obj (G.obj (F.obj (P.obj X))) ≅ L.obj (B.obj X) by
          rw [hF, hG, hB, hX]
          exact e _ h' ≪≫ L.mapIso (s.app X'))).hom ≫ L.map (w.hom.app X) =
    t.hom.app (G.obj (F'.obj (P.obj X))) ≫
      L.map ((eqToIso hG).hom.app (F'.obj (P.obj X))) ≫ (e _ h).hom ≫
        L.map ((eqToIso hG).inv.app (P.obj X)) := by
  cases hF
  cases hG
  cases hB
  cases hX
  change 𝟙 (G.obj (P.obj X)) ≫ s.hom.app X ≫ 𝟙 (B.obj X) = w.inv.app X at hw
  erw [Category.id_comp, Category.comp_id] at hw
  change K.map (G.map (𝟙 (F.obj (P.obj X)))) ≫
    (t.hom.app (G.obj (F.obj (P.obj X))) ≫ (e _ h).hom ≫ L.map (s.hom.app X)) ≫
      L.map (w.hom.app X) =
    t.hom.app (G.obj (F.obj (P.obj X))) ≫ L.map (𝟙 (G.obj (F.obj (P.obj X)))) ≫
      (e _ h).hom ≫ L.map (𝟙 (G.obj (P.obj X)))
  erw [G.map_id, K.map_id, Category.id_comp, Category.assoc, Category.assoc,
    hw, ← L.map_comp, Iso.inv_hom_id_app, L.map_id, Category.comp_id, L.map_id,
    Category.id_comp]

private theorem changeSource {C D : Type*} [Category* C] [Category* D]
    {K L : C ⥤ D} (t : K ≅ L) {W X Y Z : C} (a : W ⟶ X) (b : Y ⟶ Z)
    (r : L.obj W ⟶ L.obj Y) (s : L.obj X ⟶ L.obj Z)
    (h : L.map a ≫ s = r ≫ L.map b) :
    K.map a ≫ t.hom.app X ≫ s = (t.hom.app W ≫ r) ≫ L.map b := by
  rw [← Category.assoc, t.hom.naturality, Category.assoc, h, Category.assoc]

end Presentation

section Models

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsProper q]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "S" => Localization.Away (periodMu c)
local notation "L" => localizeModules (periodMu c) S
local notation "U" => Functor.mapDerivedCategory (ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := Ainf c)))))
local notation "K" => (U ⋙ invertMu (periodMu c))
local notation "JD" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "ZD" => formalZariski p
local notation "ZE" => formalZariski q

private def undoLift : K ≅ L := by
  let e : ModuleCat.{1} (Ainf c) ≌ ModuleCat.{1} A :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv
  let I := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := Ainf c)).symm.toRingHom
  let V := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := Ainf c)).toRingHom
  exact Functor.isoWhiskerRight
    (Functor.mapDerivedCategoryCompIso I V ≪≫ InvertMu.derivedIso (I ⋙ V) (𝟭 _) e.counitIso ≪≫
      Functor.mapDerivedCategoryIdIso _) L

private theorem formalBound :
    DerivedCategory.TStructure.t.plus ((RνFormal A D).obj (completedPeriod c D).obj) := by
  have : IsGrothendieckAbelian.{1} (Sheaf JD (ModuleCat.{1} A)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} JD _
  exact rightBound ((ν_formal D).sheafPushforwardContinuous (ModuleCat.{1} A) ZD JD)
    _ (completedPeriod c D).property

private def formalObject : DerivedCategory.Plus (Sheaf ZD (ModuleCat.{1} A)) :=
  ⟨(RνFormal A D).obj (formalPeriodComplex c D), by rw [period_eq]; exact formalBound c D⟩

private theorem removeFormalEta_eq :
    have := formalNoetherian c p
    (removeFormalEta c D).hom =
      (undoLift c).hom.app (etaSections c D) ≫
        (removal (X := formalSpace p) (periodMu c) S (formalObject c D)).hom := by
  intro hn
  have h := pushSections_hom_eq_sectionsPush_inv ZD JD A (ν_formal D)
    (fun X => sectionsPush_unit_app ZD JD A (ν_formal D) X)
    (fun X => pushSections_inv_unit ZD JD A (ν_formal D) X) (formalPeriodComplex c D)
  rw [removeFormalEta, formalGeneric_eq, formalSectionsComparison_decalage _ _ _ _ _ _
    (formalBound c D), removal_eq (X := formalSpace p) (periodMu c) S (formalObject c D)]
  have hs : (eqToIso (sections_eq ZD A)).hom.app ((RνFormal A D).obj
      (formalPeriodComplex c D)) ≫ (formalPushSections A D).hom.app (formalPeriodComplex c D) ≫
        (eqToIso (sections_eq JD A)).inv.app (formalPeriodComplex c D) =
      (sectionsPush ZD JD A (ν_formal D)).inv.app (formalPeriodComplex c D) := by
    rw [formalPushSections_eq]
    exact h
  exact presentComparison (RνFormal A D) (decalage_eq ZD A (periodMu c)) (sections_eq ZD A)
    (sections_eq JD A) (period_eq c D) (undoLift c) DerivedCategory.TStructure.t.plus
    (formalObject c D).property (formalBound c D)
    (fun M hm => (decalageSections (X := formalSpace p) (periodMu c) S).app ⟨M, hm⟩)
    (formalPushSections A D) (sectionsPush ZD JD A (ν_formal D)) hs

/-- Paper: Complete I.3.5.3.2, p. 104. Removal of décalage on localized
sections commutes with the direct image map of formal models. -/
theorem removeFormalEta_natural (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (K).map (etaTransfer c D E f hf) ≫ (removeFormalEta c D).hom =
      (removeFormalEta c E).hom ≫ (L).map
        (sectionsMap ZE ZD A (formalOpenMap f hf) (beforeEtaPush c D E f hf)) := by
  have := formalNoetherian c p
  have := formalNoetherian c q
  have : (formalOpenMap f hf).IsContinuous (liftedTopology (formalSpace q))
      (liftedTopology (formalSpace p)) := inferInstanceAs ((formalOpenMap f hf).IsContinuous ZE ZD)
  rw [removeFormalEta_eq, removeFormalEta_eq]
  exact changeSource (undoLift c) (etaTransfer c D E f hf)
    (sectionsMap ZE ZD A (formalOpenMap f hf) (beforeEtaPush c D E f hf)) _ _
    (removal_natural (X := formalSpace q) (Y := formalSpace p) (periodMu c) S
      (formalOpenMap f hf) (formalObject c E) (formalObject c D) (beforeEtaPush c D E f hf))

end Models

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback
