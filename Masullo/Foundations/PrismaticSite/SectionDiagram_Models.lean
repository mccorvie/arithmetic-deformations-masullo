module

public import Masullo.Foundations.PrismaticSite.TestSections
public import Masullo.Foundations.PrismaticSite.BaseChange.Scalars
public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Compare
import Masullo.Foundations.PrismaticSite.SectionDiagram_Models_Imports

/-!
# Models for derived sections of pointed tests

The augmented cobar complex computes the derived limit by the acyclicity
of its columns. We track the derived unit explicitly through reindexing,
restriction of scalars and passage from presheaves to sheaves.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.SectionModels

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.Foundations.ChartSite
attribute [local instance] HasDerivedCategory.standard

universe u

open Masullo.Roos HomologicalComplex
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "mz" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "df" F:arg => CategoryTheory.Functor.mapDerivedCategory F
local notation:max "fac" F:arg => CategoryTheory.Functor.mapDerivedCategoryFactors F

section Components
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex C c) (e : c.Embedding c')

/-- On a degree in the image of the embedding, the comparison is the identity
under the two extension identifications. -/
private theorem extend_component {i : ι} {i' : ι'} (h : e.f i = i') :
    (mapExtendIso F K e).hom.f i' ≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e h).hom =
    F.map (K.extendXIso e h).hom := by
  rw [mapExtendIso_hom_f]
  suffices ∀ (o : Option ι) (ho : o = some i),
      (mapExtendXIso F K o).hom ≫
        (extend.XIso ((F.mapHomologicalComplex c).obj K) ho).hom =
      F.map (extend.XIso K ho).hom from this _ (e.r_eq_some h)
  rintro _ rfl
  rw [mapExtendXIso_hom_some]
  exact (Category.id_comp _).trans (F.map_id _).symm

end Components
section Transport
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]

/-- Extend a cochain map and commute its target functor past extension by zero. -/
@[expose] def extendAfter (F : C ⥤ D) [F.Additive] {K : CochainComplex D ℕ}
    {L : CochainComplex C ℕ} (f : K ⟶ (mc F).obj L) :
    K.extend emb ⟶ (mz F).obj (L.extend emb) :=
  extendMap f emb ≫ (mapExtendIso F L emb).inv

/-- Component formula for the extended map at an original degree. -/
theorem extendAfter_f (F : C ⥤ D) [F.Additive] {K : CochainComplex D ℕ}
    {L : CochainComplex C ℕ} (f : K ⟶ (mc F).obj L) (n : ℕ) :
    (extendAfter F f).f (n : ℤ) ≫ F.map (L.extendXIso emb (i := n) rfl).hom =
      (K.extendXIso emb (i := n) rfl).hom ≫ f.f n := by
  erw [extendAfter, comp_f, Category.assoc, ← extend_component,
    ← Category.assoc ((mapExtendIso F L emb).inv.f _), ← comp_f, Iso.inv_hom_id, id_f,
    Category.id_comp, extendMap_f f emb (i := n) rfl, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Maps out of an extension by zero are determined by their nonnegative components. -/
theorem ext_nat {K : CochainComplex C ℕ} {L : CochainComplex C ℤ}
    {f g : K.extend emb ⟶ L} (h : ∀ n : ℕ, f.f n = g.f n) : f = g := by
  ext i
  rcases lt_or_ge i 0 with hi|hi
  · exact (isZero_extend_X_neg K _ hi).eq_of_src _ _
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  exact h n

private theorem extendAfter_comp (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    {K : CochainComplex E ℕ} {L : CochainComplex D ℕ} {M : CochainComplex C ℕ}
    (f : K ⟶ (mc G).obj L) (g : L ⟶ (mc F).obj M) :
    extendAfter G f ≫ (mz G).map (extendAfter F g) =
      extendAfter (F ⋙ G) (f ≫ (mc G).map g) := by
  apply ext_nat
  intro n
  rw [← cancel_mono ((F ⋙ G).map (M.extendXIso emb (i := n) rfl).hom), extendAfter_f,
    comp_f, Category.assoc, Functor.comp_map, Functor.mapHomologicalComplex_map_f,
    ← G.map_comp, extendAfter_f, G.map_comp, ← Category.assoc, extendAfter_f, Category.assoc]
  rfl

private theorem extendAfter_nat {F G : C ⥤ D} [F.Additive] [G.Additive]
    (t : F ⟶ G) {K : CochainComplex D ℕ} {L : CochainComplex C ℕ}
    (f : K ⟶ (mc F).obj L) :
    extendAfter F f ≫ (t.mapHomologicalComplex (.up ℤ)).app (L.extend emb) =
      extendAfter G (f ≫ (t.mapHomologicalComplex (.up ℕ)).app L) := by
  apply ext_nat
  intro n
  rw [← cancel_mono (G.map (L.extendXIso emb (i := n) rfl).hom), extendAfter_f,
    comp_f, Category.assoc, NatTrans.mapHomologicalComplex_app_f, ← t.naturality,
    ← Category.assoc, extendAfter_f, Category.assoc]
  rfl

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Realize an exact functor acting on the target of a map of nonnegative complexes. -/
@[expose] def act {K : CochainComplex D ℕ} {L : CochainComplex C ℕ}
    (f : K ⟶ (mc F).obj L) :
    Q.obj (K.extend emb) ⟶ (df F).obj (Q.obj (L.extend emb)) :=
  Q.map (extendAfter F f) ≫ (fac F).inv.app (L.extend emb)

/-- Realization commutes with pasting two such maps. -/
theorem act_comp {K : CochainComplex E ℕ} {L : CochainComplex D ℕ}
    {M : CochainComplex C ℕ} (f : K ⟶ (mc G).obj L) (g : L ⟶ (mc F).obj M) :
    act G f ≫ (df G).map (act F g) ≫ (F.mapDerivedCategoryCompIso G).hom.app
      (Q.obj (M.extend emb)) = act (F ⋙ G) (f ≫ (mc G).map g) := by
  have hi : (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app
      (M.extend emb) = 𝟙 _ := by ext; rfl
  erw [act, act, act, G.mapDerivedCategory.map_comp, Functor.mapDerivedCategoryCompIso_hom_app_Q_obj,
    hi, Q.map_id, Category.id_comp, Category.assoc, Category.assoc, ← Functor.map_comp_assoc _ ((fac F).inv.app _),
    Iso.inv_hom_id_app, (df G).map_id, Category.id_comp,
    Functor.mapDerivedCategoryFactors_hom_naturality_assoc, Iso.inv_hom_id_app_assoc,
    ← Q.map_comp_assoc, extendAfter_comp]

/-- Compatibility of realization with a natural transformation of exact functors. -/
theorem act_nat {F H : C ⥤ D} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (t : F ⟶ H) {K : CochainComplex D ℕ} {L : CochainComplex C ℕ}
    (f : K ⟶ (mc F).obj L) :
    act F f ≫ (NatTrans.mapDerivedCategory t).app (Q.obj (L.extend emb)) =
    act H (f ≫ (t.mapHomologicalComplex (.up ℕ)).app L) := by
  rw [act, act, NatTrans.mapDerivedCategory_app_Q_obj, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← Q.map_comp_assoc, extendAfter_nat]

end Transport

section Models
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
/-- The bounded below extension by zero of a nonnegative complex. -/
@[expose] def pos (K : CochainComplex A ℕ) : CochainComplex.Plus A :=
  ⟨K.extend emb, ⟨0, ⟨fun k hk => K.isZero_extend_X emb k (fun n h =>
      hk n ((zero_add (n : ℤ)).trans h))⟩⟩⟩

/-- The map of bounded below extensions induced by a cochain map. -/
@[expose] def posMap {K L : CochainComplex A ℕ} (f : K ⟶ L) : pos K ⟶ pos L :=
  ObjectProperty.homMk (extendMap f emb)

/-- Extension by zero with a functor applied on the target side. -/
@[expose] def posAfter (F : A ⥤ B) [F.Additive] {K : CochainComplex B ℕ}
    {L : CochainComplex A ℕ} (f : K ⟶ (mc F).obj L) :
    pos K ⟶ F.mapCochainComplexPlus.obj (pos L) :=
  ObjectProperty.homMk (extendAfter F f)

/-- Extend the augmentation of a resolution, identifying the source with a complex in degree zero. -/
@[expose] def augPos {M : A} {K : CochainComplex A ℕ}
    (a : (CochainComplex.single₀ A).obj M ⟶ K) :
    inDegreeZero M ⟶ pos K :=
  ObjectProperty.homMk ((extendSingleIso emb M 0 0 rfl).inv ≫ extendMap a emb)

/-- The degree-zero formula for the extended augmentation. -/
theorem augPos_f {M : A} {K : CochainComplex A ℕ}
    (a : (CochainComplex.single₀ A).obj M ⟶ K) :
    (augPos a).hom.f 0 = (singleObjXSelf (.up ℤ) 0 M).hom ≫ a.f 0 ≫
      (K.extendXIso emb (i := 0) (i' := 0) rfl).inv := by
  dsimp only [augPos, ObjectProperty.homMk_hom]
  erw [comp_f, extendSingleIso_inv_f, extendMap_f a emb (i := 0) (i' := 0) rfl,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  have e : (singleObjXSelf (.up ℕ) 0 M).inv = 𝟙 M := rfl
  erw [e, Category.id_comp]
  rfl

private theorem augPos_iso {M : A} {K : CochainComplex A ℕ}
    (a : (CochainComplex.single₀ A).obj M ⟶ K) [QuasiIso a] :
    IsIso (Plus.Q.map (augPos a)) := by
  have := (quasiIso_extendMap_iff a emb).mpr inferInstance
  apply Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _)
  exact inferInstanceAs (QuasiIso ((extendSingleIso emb M 0 0 rfl).inv ≫ extendMap a emb))

variable [EnoughInjectives A] [EnoughInjectives B]
local notation:max "rf" F:arg => CategoryTheory.Functor.rightDerivedFunctorPlus F
local notation:max "un" F:arg => CategoryTheory.Functor.rightDerivedFunctorPlusUnit F
local notation:max "mp" F:arg => CategoryTheory.Functor.mapCochainComplexPlus F
variable (F : A ⥤ C) [F.Additive] (G : B ⥤ C) [G.Additive]
  (L : A ⥤ B) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- Compare a complex with the right derived functor via the unit and an inverted augmentation. -/
@[expose] def realMap {M : A} {K : CochainComplex.Plus A} (a : inDegreeZero M ⟶ K)
    [IsIso (Plus.Q.map a)] :
    Plus.Q.obj ((mp F).obj K) ⟶ (rf F).obj (Plus.Q.obj (inDegreeZero M)) :=
  (un F).app K ≫ (rf F).map (inv (Plus.Q.map a))

/-- The comparison recovers the derived unit on the augmentation. -/
theorem realMap_aug {M : A} {K : CochainComplex.Plus A} (a : inDegreeZero M ⟶ K)
    [IsIso (Plus.Q.map a)] :
    Plus.Q.map ((mp F).map a) ≫ realMap F a = (un F).app (inDegreeZero M) := by
  erw [realMap, ← Category.assoc, (un F).naturality a, Functor.comp_map, Category.assoc,
    ← Functor.map_comp, IsIso.hom_inv_id, (rf F).map_id, Category.comp_id]

/-- A map between augmented models induces the corresponding map of derived functors. -/
theorem realMap_transfer (t : F ⟶ L ⋙ G) {M : A} {N : B}
    {K : CochainComplex.Plus A} {T : CochainComplex.Plus B}
    (a : inDegreeZero M ⟶ K) (b : inDegreeZero N ⟶ T)
    [IsIso (Plus.Q.map a)] [IsIso (Plus.Q.map b)]
    (v : L.obj M ⟶ N) (w : (mp L).obj K ⟶ T)
    (hw : (mp L).map a ≫ w = singleMap L v ≫ b) :
    realMap F a ≫ transferZero F G L t v =
      Plus.Q.map (t.mapCochainComplexPlus.app K ≫ (mp G).map w) ≫ realMap G b := by
  have he : (rf F).map (inv (Plus.Q.map a)) ≫ transferZero F G L t v =
      (transfer F G L t).app K ≫ (rf G).map (Plus.Q.map w) ≫
        (rf G).map (inv (Plus.Q.map b)) := by
    apply (cancel_epi ((rf F).map (Plus.Q.map a))).mp
    erw [← Functor.map_comp_assoc, IsIso.hom_inv_id, (rf F).map_id, Category.id_comp,
      ← Category.assoc, (transfer F G L t).naturality a, Functor.comp_map, Functor.comp_map, Category.assoc, ← Functor.map_comp_assoc,
      ← Plus.Q.map_comp, hw, Plus.Q.map_comp, ← Functor.map_comp, Category.assoc (Plus.Q.map _),
      IsIso.hom_inv_id, Category.comp_id]
    rfl
  rw [realMap, Category.assoc, he, ← Category.assoc, transfer_unit, Category.assoc]
  erw [← Category.assoc ((un G).app _), ← (un G).naturality w, Category.assoc,
    Plus.Q.map_comp, realMap, Category.assoc]
  rfl
end Models

section CobarModels
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
variable {B : Type (u+1)} [CommRing B] {J : Type (u+1)} [SmallCategory J]
  (M : J ⥤ ModuleCat.{u+1} B)

private theorem cobarUnitIso :
    IsIso (lim.rightDerivedFunctorPlusUnit.app (pos (cobar M))) := by
  let K := pos (cobar M)
  have : K.obj.IsStrictlyGE 0 := ⟨fun i hi =>
    (cobar M).isZero_extend_X emb i (fun n h => hi n ((zero_add (n : ℤ)).trans h))⟩
  obtain ⟨I, -, hI⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 K.obj
  let T : CochainComplex.Plus (J ⥤ ModuleCat.{u+1} B) := ⟨I.cocomplex, I.boundedBelow⟩
  let f : K ⟶ T := ObjectProperty.homMk I.ι
  have qi : QuasiIso ((mz lim).map f.hom) :=
    lim_quasiIso I.ι (isZero_extend_X_neg _) (fun i hi => I.cocomplex.isZero_of_isStrictlyGE 0 i hi)
      (roAcyclic_extend_X _ (roAcyclic_cbObj M)) (fun i => roAcyclic_injective _)
  have h₁ : IsIso (Plus.Q.map (lim.mapCochainComplexPlus.map f)) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _ qi
  have h₂ : IsIso (Plus.Q.map f) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _ (inferInstanceAs (QuasiIso I.ι))
  have h₃ : IsIso (lim.rightDerivedFunctorPlusUnit.app T) :=
    acyclicUnit lim T (fun i => lim.rightAcyclic_of_injective (I.cocomplex.X i))
  rw [← isIso_comp_right_iff _ (lim.rightDerivedFunctorPlus.map (Plus.Q.map f))]
  erw [← lim.rightDerivedFunctorPlusUnit.naturality f]
  exact IsIso.comp_isIso' h₁ h₃

instance augCobarIso : IsIso (Plus.Q.map (augPos (cobarι M))) :=
  augPos_iso _

/-- Compute derived diagram sections by applying the limit functor to the augmented cobar resolution. -/
@[expose] def roosLim :
    Plus.Q.obj (pos (complexFunctor.obj M)) ⟶ testDiagramSections M :=
  Plus.Q.map (posAfter lim (limCobarIso M).inv) ≫ realMap lim (augPos (cobarι M))

instance roosLimIso : IsIso (roosLim M) := by
  have h : IsIso (posAfter lim (limCobarIso M).inv) := by
    have : IsIso ((CochainComplex.Plus.ι _).map (posAfter lim (limCobarIso M).inv)) :=
      IsIso.comp_isIso' (((emb).extendFunctor _).map_isIso (limCobarIso M).inv)
        (inferInstanceAs (IsIso (mapExtendIso lim (cobar M) emb).inv))
    exact isIso_of_reflects_iso _ (CochainComplex.Plus.ι _)
  have := cobarUnitIso M
  exact IsIso.comp_isIso' (Plus.Q.map_isIso (posAfter lim (limCobarIso M).inv))
    (IsIso.comp_isIso' this (lim.rightDerivedFunctorPlus.map_isIso
      (inv (Plus.Q.map (augPos (cobarι M))))))

end CobarModels

section TransportModels
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]

local notation:max "mp" F:arg => CategoryTheory.Functor.mapCochainComplexPlus F

/-- Extension by zero with a functor applied on the source side. -/
def posBefore (L : A ⥤ B) [L.Additive] {K : CochainComplex A ℕ}
    {T : CochainComplex B ℕ} (w : (mc L).obj K ⟶ T) :
    (mp L).obj (pos K) ⟶ pos T :=
  ObjectProperty.homMk ((mapExtendIso L K emb).hom ≫ extendMap w emb)

private theorem posBefore_f (L : A ⥤ B) [L.Additive] {K : CochainComplex A ℕ}
    {T : CochainComplex B ℕ} (w : (mc L).obj K ⟶ T) (n : ℕ) :
    (posBefore L w).hom.f n ≫ (T.extendXIso emb (i := n) rfl).hom =
      L.map (K.extendXIso emb (i := n) rfl).hom ≫ w.f n := by
  unfold posBefore
  erw [ObjectProperty.homMk_hom, comp_f, extendMap_f w emb (i := n) rfl, Category.assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Category.assoc,
    extend_component]
  rfl

/-- The extended square of augmentations commutes when its degree-zero square does. -/
theorem posBefore_aug (L : A ⥤ B) [L.Additive] {K : CochainComplex A ℕ}
    {T : CochainComplex B ℕ} {M : A} {N : B}
    (a : (CochainComplex.single₀ A).obj M ⟶ K)
    (b : (CochainComplex.single₀ B).obj N ⟶ T)
    (v : L.obj M ⟶ N) (w : (mc L).obj K ⟶ T)
    (hw : L.map (a.f 0) ≫ w.f 0 = v ≫ b.f 0) :
    (mp L).map (augPos a) ≫ posBefore L w = singleMap L v ≫ augPos b := by
  apply ObjectProperty.hom_ext
  ext i
  by_cases hi : i = 0
  · subst i
    change ((mz L).map (augPos a).hom ≫ (posBefore L w).hom).f 0 =
      (((singleMapHomologicalComplex L (.up ℤ) 0).hom.app M ≫ (single _ (.up ℤ) 0).map v) ≫
        (augPos b).hom).f 0
    erw [← cancel_mono (T.extendXIso emb (i := 0) (i' := 0) rfl).hom, comp_f _ (posBefore L w).hom,
      comp_f _ (augPos b).hom, comp_f _ ((single _ (.up ℤ) 0).map v),
      Category.assoc, posBefore_f L w 0, Functor.mapHomologicalComplex_map_f, augPos_f,
      ← L.map_comp_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      L.map_comp, Category.assoc, hw, augPos_f,
      Category.assoc _ _ (T.extendXIso emb (i := 0) (i' := 0) rfl).hom,
      Category.assoc _ (b.f 0 ≫ _), Category.assoc (b.f 0), Iso.inv_hom_id,
      Category.comp_id (b.f 0)]
    have h : ((singleMapHomologicalComplex L (.up ℤ) 0).hom.app M).f 0 ≫
        ((single B (.up ℤ) 0).map v).f 0 ≫ (singleObjXSelf (.up ℤ) 0 N).hom =
        L.map (singleObjXSelf (.up ℤ) 0 M).hom ≫ v := by
      rw [singleMapHomologicalComplex_hom_app_self, single_map_f_self]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    erw [Category.assoc (((singleMapHomologicalComplex L (.up ℤ) 0).hom.app M).f 0),
      ← Category.assoc _ (singleObjXSelf (.up ℤ) 0 N).hom, ← Category.assoc _ (_ ≫
        (singleObjXSelf (.up ℤ) 0 N).hom), h, Category.assoc]
    rfl
  · exact (L.map_isZero (isZero_single_obj_X (.up ℤ) 0 M _ hi)).eq_of_src _ _

/-- Compare the two extensions by zero of a commuting square of complexes. -/
theorem posAfter_transfer (F : A ⥤ C) [F.Additive] (G : B ⥤ C) [G.Additive]
    (L : A ⥤ B) [L.Additive] (t : F ⟶ L ⋙ G)
    {K : CochainComplex A ℕ} {T : CochainComplex B ℕ}
    {R R' : CochainComplex C ℕ}
    (w : (mc L).obj K ⟶ T) (x : R ⟶ (mc F).obj K) (y : R' ⟶ (mc G).obj T) (r : R ⟶ R')
    (h : ∀ n, x.f n ≫ t.app (K.X n) ≫ G.map (w.f n) = r.f n ≫ y.f n) :
    posAfter F x ≫ t.mapCochainComplexPlus.app (pos K) ≫ (mp G).map (posBefore L w) =
      posMap r ≫ posAfter G y := by
  apply ObjectProperty.hom_ext
  change extendAfter F x ≫ (t.mapHomologicalComplex (.up ℤ)).app (K.extend emb) ≫
      (mz G).map (posBefore L w).hom = extendMap r emb ≫ extendAfter G y
  apply ext_nat
  intro n
  erw [← cancel_mono (G.map (T.extendXIso emb (i := n) rfl).hom), comp_f (extendAfter F x),
    comp_f _ ((mz G).map (posBefore L w).hom), comp_f _ (extendAfter G y),
    Category.assoc ((extendAfter F x).f _), Category.assoc (((t.mapHomologicalComplex (.up ℤ)).app _).f _), Functor.mapHomologicalComplex_map_f, ← G.map_comp,
    posBefore_f, G.map_comp, NatTrans.mapHomologicalComplex_app_f,
    ← Category.assoc (t.app _), ← Functor.comp_map L G, ← t.naturality,
    ← Category.assoc, ← Category.assoc, extendAfter_f, Category.assoc, Category.assoc, h,
    Category.assoc ((extendMap r emb).f _), extendAfter_f, extendMap_f r emb (i := n) rfl,
    Category.assoc ((R.extendXIso emb (i := n) rfl).hom) _ (_ ≫ _),
    Category.assoc (r.f n), Iso.inv_hom_id_assoc]

end TransportModels

section CobarPull
variable {B : Type (u+1)} [CommRing B] {J J' : Type (u+1)} [SmallCategory J] [SmallCategory J']
  {M : J ⥤ ModuleCat.{u+1} B} {N : J' ⥤ ModuleCat.{u+1} B}
  (F : J' ⥤ J) (e : F ⋙ M ⟶ N)

/-- Restrict a cobar cochain by applying the index functor to its string and initial arrow. -/
@[expose] def cbRes (n : ℕ) : F ⋙ cbObj M n ⟶ cbObj N n where
  app k := ModuleCat.ofHom (X := (cbObj M n).obj (F.obj k)) (Y := (cbObj N n).obj k)
    (LinearMap.pi fun σ => LinearMap.pi fun g =>
      (e.app (σ.obj (Fin.last n))).hom.comp (cbEv M (σ ⋙ F) (F.map g)))
  naturality k l a := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => cbObj_ext N fun σ g => ?_)
    change (e.app _).hom (cbEv M (σ ⋙ F) (F.map a ≫ F.map g) x) =
      (e.app _).hom (cbEv M (σ ⋙ F) (F.map (a ≫ g)) x)
    rw [F.map_comp]

/-- Restriction of the full cobar complex, allowing a map of coefficients. -/
@[expose] def cbPull :
    (mc ((Functor.whiskeringLeft _ _ _).obj F)).obj (cobar M) ⟶ cobar N where
  f n := cbRes F e n
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      cbObj_ext N fun σ g => ?_))
    change cbEv N σ g (cbDₗ N n k (((cbRes F e n).app k).hom x)) =
      (e.app _).hom (cbEv M (σ ⋙ F) (F.map g) (cbDₗ M n (F.obj k) x))
    erw [cbEv_cobar_d, cbEv_cobar_d, map_sum]
    dsimp only
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    apply congrArg (_ • ·)
    let θ := (SimplexCategory.δ j).toOrderHom
    let t := σ.map (homOfLE (Fin.zero_le (θ 0)))
    let v := σ.map (homOfLE (Fin.le_last (θ (Fin.last n))))
    change (N.map v).hom ((e.app _).hom
      (cbEv M ((θ.monotone.functor ⋙ σ) ⋙ F) (F.map (g ≫ t)) x)) =
        (e.app _).hom ((M.map (F.map v)).hom
          (cbEv M ((θ.monotone.functor ⋙ σ) ⋙ F) (F.map g ≫ F.map t) x))
    rw [F.map_comp]
    exact ConcreteCategory.congr_hom (e.naturality v).symm _

/-- Restriction carries the cobar augmentation to the augmentation of the new coefficients. -/
theorem cbRes_aug : Functor.whiskerLeft F (cbAug M) ≫ cbRes F e 0 = e ≫ cbAug N := by
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
    cbObj_ext N fun σ g => ?_))
  exact ConcreteCategory.congr_hom (e.naturality g) x

end CobarPull

section ScalarCobar
variable {B D : Type (u+1)} [CommRing B] [CommRing D] {J : Type (u+1)} [SmallCategory J]
  (σ : B →+* D) (N : J ⥤ ModuleCat.{u+1} D)

/-- The canonical scalar comparison on Roos cochains, with identity underlying maps. -/
@[expose] def roosSc :
    complexFunctor.obj (N ⋙ ModuleCat.restrictScalars.{u+1} σ) ⟶ (mc (ModuleCat.restrictScalars.{u+1} σ)).obj
      (complexFunctor.obj N) where
  f n := ModuleCat.ofHom
    (X := (complexFunctor.obj (N ⋙ ModuleCat.restrictScalars.{u+1} σ)).X n)
    (Y := (ModuleCat.restrictScalars.{u+1} σ).obj ((complexFunctor.obj N).X n))
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext s
    exact (dₗ_apply N n x s).trans (dₗ_apply (N ⋙ ModuleCat.restrictScalars.{u+1} σ) n x s).symm

private def cbSc : (mc ((Functor.whiskeringRight J _ _).obj (ModuleCat.restrictScalars.{u+1} σ))).obj
    (cobar N) ⟶ cobar (N ⋙ ModuleCat.restrictScalars.{u+1} σ) where
  f n :=
    { app k := ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u+1} σ).obj ((cbObj N n).obj k))
        (Y := (cbObj (N ⋙ ModuleCat.restrictScalars.{u+1} σ) n).obj k)
        { toFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality _ _ _ := by apply ModuleCat.hom_ext; rfl }
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      cbObj_ext (N ⋙ ModuleCat.restrictScalars.{u+1} σ) fun s g => ?_))
    exact (cbEv_cobar_d (N ⋙ ModuleCat.restrictScalars.{u+1} σ) n x s g).trans (cbEv_cobar_d N n x s g).symm

/-- Restriction of scalars preserves limits by the extension and restriction adjunction. -/
theorem scalarRight : (ModuleCat.restrictScalars.{u+1} σ).IsRightAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{u+1} σ).isRightAdjoint

attribute [local instance] scalarRight

private theorem cbSc_lim (n : ℕ) :
    ((roosSc σ N).f n ≫ (ModuleCat.restrictScalars.{u+1} σ).map (limCobarXIso N n).inv) ≫ (preservesLimitNatIso (ModuleCat.restrictScalars.{u+1} σ)).hom.app (cbObj N n) ≫
      lim.map ((cbSc σ N).f n) =
    𝟙 _ ≫ (limCobarXIso (N ⋙ ModuleCat.restrictScalars.{u+1} σ) n).inv := by
  refine limit.hom_ext fun k => ?_
  have h : (limCobarXIso N n).inv ≫ limit.π (cbObj N n) k = (limCone N n).π.app k :=
    limit.isoLimitCone_inv_π _ _
  have h' : (limCobarXIso (N ⋙ ModuleCat.restrictScalars.{u+1} σ) n).inv ≫ limit.π (cbObj (N ⋙ ModuleCat.restrictScalars.{u+1} σ) n) k =
      (limCone (N ⋙ ModuleCat.restrictScalars.{u+1} σ) n).π.app k := limit.isoLimitCone_inv_π _ _
  erw [Category.assoc, Category.assoc ((preservesLimitNatIso (ModuleCat.restrictScalars.{u+1} σ)).hom.app _), lim_map,
    limMap_π, preservesLimitNatIso_hom_app, preservesLimitIso_hom_π_assoc, ← Category.assoc, Category.assoc ((roosSc σ N).f n),
    ← Functor.map_comp, h, Category.id_comp, h']
  refine ModuleCat.hom_ext (LinearMap.ext fun x => cbObj_ext (N ⋙ ModuleCat.restrictScalars.{u+1} σ) fun s g => ?_)
  rfl
end ScalarCobar

section ScalarTransfers
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive] (U : B ⥤ C) [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

private theorem realMap_post {M : A} {K : CochainComplex.Plus A}
    (a : inDegreeZero M ⟶ K) [IsIso (Plus.Q.map a)] :
    realMap (F ⋙ U) a ≫ (postDerived F U).app (Plus.Q.obj (inDegreeZero M)) =
      (plusFactors U).inv.app (F.mapCochainComplexPlus.obj K) ≫
        U.mapDerivedCategoryPlus.map (realMap F a) := by
  have h := (postDerived F U).naturality (inv (Plus.Q.map a))
  dsimp only [Functor.comp_map] at h
  rw [realMap, realMap, Category.assoc, h, ← Category.assoc, postDerived_unit,
    Category.assoc, Functor.map_comp]

private theorem posAfter_comp (G : B ⥤ C) [G.Additive]
    {K : CochainComplex C ℕ} {L : CochainComplex B ℕ} {M : CochainComplex A ℕ}
    (f : K ⟶ (mc G).obj L) (g : L ⟶ (mc F).obj M) :
    posAfter G f ≫ G.mapCochainComplexPlus.map (posAfter F g) =
      posAfter (F ⋙ G) (f ≫ (mc G).map g) :=
  ObjectProperty.hom_ext _ (extendAfter_comp F G f g)

end ScalarTransfers

section ScalarCobar
variable {B D : Type (u+1)} [CommRing B] [CommRing D] {J : Type (u+1)} [SmallCategory J]
  (σ : B →+* D) (N : J ⥤ ModuleCat.{u+1} D)
attribute [local instance] scalarRight

private def rSc :
    Plus.Q.obj (pos (complexFunctor.obj (N ⋙ ModuleCat.restrictScalars.{u+1} σ))) ⟶
      (lim ⋙ ModuleCat.restrictScalars.{u+1} σ).rightDerivedFunctorPlus.obj
        (Plus.Q.obj (inDegreeZero N)) :=
  Plus.Q.map (posAfter (lim ⋙ ModuleCat.restrictScalars.{u+1} σ)
    (L := cobar N) (roosSc σ N ≫ (mc (ModuleCat.restrictScalars.{u+1} σ)).map (limCobarIso N).inv)) ≫
    realMap _ (augPos (cobarι N))

variable [PreservesFiniteLimits ((Functor.whiskeringRight J _ _).obj
  (ModuleCat.restrictScalars.{u+1} σ))] [PreservesFiniteColimits ((Functor.whiskeringRight J _ _).obj
  (ModuleCat.restrictScalars.{u+1} σ))]

private theorem rSc_transfer :
    rSc σ N ≫ transferZero (lim ⋙ ModuleCat.restrictScalars.{u+1} σ) lim
        ((Functor.whiskeringRight J _ _).obj (ModuleCat.restrictScalars.{u+1} σ))
        (preservesLimitNatIso _).hom (M := N) (𝟙 _) =
      roosLim (N ⋙ ModuleCat.restrictScalars.{u+1} σ) := by
  let U := ModuleCat.restrictScalars.{u+1} σ
  let L := (Functor.whiskeringRight J _ _).obj U
  have hw := posBefore_aug L (cobarι N) (cobarι (N ⋙ U)) (𝟙 _) (cbSc σ N) (by
    rw [Category.id_comp]
    apply NatTrans.ext; funext k
    apply ModuleCat.hom_ext; rfl)
  have h := realMap_transfer (lim ⋙ U) lim L (preservesLimitNatIso U).hom _ _ (𝟙 _) _ hw
  have ht := posAfter_transfer (lim ⋙ U) lim L (preservesLimitNatIso U).hom (cbSc σ N)
    (roosSc σ N ≫ (mc U).map (limCobarIso N).inv) (limCobarIso (N ⋙ U)).inv
    (𝟙 _) (cbSc_lim σ N)
  unfold rSc roosLim
  erw [Category.assoc, h, ← Category.assoc, ← Plus.Q.map_comp, ht]
  have hi (K : CochainComplex (ModuleCat.{u+1} B) ℕ) : posMap (𝟙 K) = 𝟙 _ :=
    ObjectProperty.hom_ext _ (((emb).extendFunctor _).map_id K)
  erw [hi, Category.id_comp]
  rfl

private theorem rSc_post :
    rSc σ N ≫ (postDerived lim (ModuleCat.restrictScalars.{u+1} σ)).app
      (Plus.Q.obj (inDegreeZero N)) =
    Plus.Q.map (posAfter (ModuleCat.restrictScalars.{u+1} σ) (roosSc σ N)) ≫
      (plusFactors (ModuleCat.restrictScalars.{u+1} σ)).inv.app (pos (complexFunctor.obj N)) ≫
      (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategoryPlus.map (roosLim N) := by
  let U := ModuleCat.restrictScalars.{u+1} σ
  have h := (plusFactors U).inv.naturality (posAfter lim (limCobarIso N).inv)
  dsimp only [Functor.comp_map] at h
  unfold rSc roosLim
  erw [Category.assoc, realMap_post, ← posAfter_comp, Plus.Q.map_comp, Category.assoc,
    ← Category.assoc (Plus.Q.map (U.mapCochainComplexPlus.map _)), h, Category.assoc, Functor.map_comp _ (Plus.Q.map (posAfter lim _))]
  rfl
end ScalarCobar

section ScalarSheaf
variable {B D : Type (u+1)} [CommRing B] [CommRing D] {J : Type (u+1)} [SmallCategory J]
  (T : GrothendieckTopology J) (σ : B →+* D) (N : Jᵒᵖ ⥤ ModuleCat.{u+1} D)
attribute [local instance] scalarRight

/-- Compare sheafifying after restriction of scalars with restricting the associated sheaf. -/
@[expose] def scSheaf :
    ((Functor.whiskeringRight Jᵒᵖ _ _).obj (ModuleCat.restrictScalars.{u+1} σ)) ⋙
      presheafToSheaf T (ModuleCat.{u+1} B) ⟶
    presheafToSheaf T (ModuleCat.{u+1} D) ⋙ sheafCompose T (ModuleCat.restrictScalars.{u+1} σ) :=
  sheafComposeNatTrans T (ModuleCat.restrictScalars.{u+1} σ)
    (sheafificationAdjunction T _) (sheafificationAdjunction T _)

private theorem scSheaf_unit :
    toSheafify T (N ⋙ (ModuleCat.restrictScalars.{u+1} σ)) ≫ ((scSheaf T σ).app N).hom =
      Functor.whiskerRight (toSheafify T N) (ModuleCat.restrictScalars.{u+1} σ) :=
  sheafComposeNatTrans_fac T (ModuleCat.restrictScalars.{u+1} σ)
    (sheafificationAdjunction T _) (sheafificationAdjunction T _) N

private theorem scSheaf_cone :
    ((preservesLimitNatIso (ModuleCat.restrictScalars.{u+1} σ)).hom ≫
      Functor.whiskerLeft ((Functor.whiskeringRight Jᵒᵖ _ _).obj (ModuleCat.restrictScalars.{u+1} σ))
        (testSheafCone T B)) ≫
      Functor.whiskerRight (scSheaf T σ) (globalSections B T) =
    Functor.whiskerRight (testSheafCone T D) (ModuleCat.restrictScalars.{u+1} σ) ≫
      Functor.whiskerLeft (presheafToSheaf T (ModuleCat.{u+1} D)) (restrictLimit T B D σ).hom := by
  apply NatTrans.ext; funext M
  change ((preservesLimitNatIso (ModuleCat.restrictScalars.{u+1} σ)).hom.app M ≫
      lim.map (toSheafify T (M ⋙ (ModuleCat.restrictScalars.{u+1} σ)))) ≫
      lim.map ((scSheaf T σ).app M).hom =
    (ModuleCat.restrictScalars.{u+1} σ).map (lim.map (toSheafify T M)) ≫
      (preservesLimitNatIso (ModuleCat.restrictScalars.{u+1} σ)).hom.app (sheafify T M)
  erw [Category.assoc, ← lim.map_comp, scSheaf_unit]
  exact ((preservesLimitNatIso (ModuleCat.restrictScalars.{u+1} σ)).hom.naturality (toSheafify T M)).symm

variable
  [PreservesFiniteLimits ((Functor.whiskeringRight Jᵒᵖ _ _).obj (ModuleCat.restrictScalars.{u+1} σ))]
  [PreservesFiniteColimits ((Functor.whiskeringRight Jᵒᵖ _ _).obj (ModuleCat.restrictScalars.{u+1} σ))]

private theorem scSheaf_square :
    transferZero (lim ⋙ (ModuleCat.restrictScalars.{u+1} σ)) lim
        ((Functor.whiskeringRight Jᵒᵖ _ _).obj (ModuleCat.restrictScalars.{u+1} σ))
        (preservesLimitNatIso (ModuleCat.restrictScalars.{u+1} σ)).hom (M := N) (𝟙 _) ≫
      transferZero lim (globalSections B T) (presheafToSheaf T (ModuleCat.{u+1} B)) (testSheafCone T B)
        (M := N ⋙ (ModuleCat.restrictScalars.{u+1} σ)) ((scSheaf T σ).app N) =
    transferZero (lim ⋙ (ModuleCat.restrictScalars.{u+1} σ))
        (globalSections D T ⋙ ModuleCat.restrictScalars.{u+1} σ) (presheafToSheaf T (ModuleCat.{u+1} D))
        (Functor.whiskerRight (testSheafCone T D) (ModuleCat.restrictScalars.{u+1} σ)) (M := N) (𝟙 _) ≫
      resTransfer T B D σ ((presheafToSheaf T (ModuleCat.{u+1} D)).obj N) := by
  let U := ModuleCat.restrictScalars.{u+1} σ
  let W := (Functor.whiskeringRight Jᵒᵖ _ _).obj U
  let SB := presheafToSheaf T (ModuleCat.{u+1} B)
  let SD := presheafToSheaf T (ModuleCat.{u+1} D)
  have h := transferZero_change (lim ⋙ U) (globalSections B T) (W ⋙ SB)
    (SD ⋙ sheafCompose T U) _ (scSheaf T σ) _ (scSheaf_cone T σ) (M := N) (𝟙 _)
  have h₁ := transferZero_comp (lim ⋙ U) lim W (preservesLimitNatIso U).hom
    (globalSections B T) SB (testSheafCone T B) (M := N) (𝟙 _) ((scSheaf T σ).app N)
  have h₂ := transferZero_comp (lim ⋙ U) (globalSections D T ⋙ U) SD
    (Functor.whiskerRight (testSheafCone T D) U) (globalSections B T) (sheafCompose T U)
    (restrictLimit T B D σ).hom (M := N) (𝟙 _) (𝟙 _)
  erw [Category.comp_id] at h
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at h₁ h₂
  exact h₁.symm.trans (h.trans h₂)

end ScalarSheaf

section ScalarFormula
variable {B D : Type (u+1)} [CommRing B] [CommRing D] {J : Type (u+1)} [SmallCategory J]
  (T : GrothendieckTopology J) (σ : B →+* D) (N : Jᵒᵖ ⥤ ModuleCat.{u+1} D)
attribute [local instance] scalarRight
variable [PreservesFiniteLimits ((Functor.whiskeringRight Jᵒᵖ _ _).obj
    (ModuleCat.restrictScalars.{u+1} σ))]
  [PreservesFiniteColimits ((Functor.whiskeringRight Jᵒᵖ _ _).obj
    (ModuleCat.restrictScalars.{u+1} σ))]

/-- The Roos comparison intertwines scalar restriction on presheaves and associated sheaves. -/
theorem scalarFormula :
    roosLim (N ⋙ ModuleCat.restrictScalars.{u+1} σ) ≫
      transferZero lim (globalSections B T) (presheafToSheaf T _) (testSheafCone T B)
        (M := N ⋙ ModuleCat.restrictScalars.{u+1} σ) ((scSheaf T σ).app N) ≫
      resSections T B D σ ((presheafToSheaf T _).obj N) =
    Plus.Q.map (posAfter (ModuleCat.restrictScalars.{u+1} σ) (roosSc σ N)) ≫
      (plusFactors (ModuleCat.restrictScalars.{u+1} σ)).inv.app (pos (complexFunctor.obj N)) ≫
      (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategoryPlus.map
        (roosLim N ≫ testSheafComparison T D N) := by
  let U := ModuleCat.restrictScalars.{u+1} σ
  have h := transferZero_postDerived lim (globalSections D T) (presheafToSheaf T _) U
    (testSheafCone T D) (M := N) (𝟙 _)
  unfold resSections
  erw [← rSc_transfer σ N, Category.assoc, ← Category.assoc (transferZero _ _ _ _ _),
    scSheaf_square, Category.assoc _ (resTransfer _ _ _ _ _), IsIso.hom_inv_id_assoc, h, ← Category.assoc (rSc σ N),
    rSc_post, Category.assoc _ ((plusFactors _).inv.app _ ≫ _), Category.assoc ((plusFactors _).inv.app _), U.mapDerivedCategoryPlus.map_comp (roosLim N)]
  rfl

/-- The sheaf coefficient map is determined by its restriction to the generating presheaf. -/
theorem scCoeff {M : Jᵒᵖ ⥤ ModuleCat.{u+1} B} (e : M ⟶ N ⋙ ModuleCat.restrictScalars.{u+1} σ)
    (v : (presheafToSheaf T _).obj M ⟶
      (sheafCompose T (ModuleCat.restrictScalars.{u+1} σ)).obj ((presheafToSheaf T _).obj N))
    (hv : toSheafify T M ≫ v.hom =
      e ≫ Functor.whiskerRight (toSheafify T N) (ModuleCat.restrictScalars.{u+1} σ)) :
    (presheafToSheaf T _).map e ≫ (scSheaf T σ).app N = v := by
  apply ObjectProperty.hom_ext
  apply sheafify_hom_ext _ _ _ ((sheafCompose T (ModuleCat.restrictScalars.{u+1} σ)).obj
      ((presheafToSheaf T _).obj N)).property
  change toSheafify T M ≫ sheafifyMap T e ≫ ((scSheaf T σ).app N).hom = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc, scSheaf_unit, hv]

end ScalarFormula

section CoeffTransfer
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (F : A ⥤ D) (G : B ⥤ D) (H : C ⥤ D) [F.Additive] [G.Additive] [H.Additive]
  (L : A ⥤ B) (S : B ⥤ C) [L.Additive] [S.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]

/-- Move a coefficient map through a composite of two derived transfers. -/
theorem transfer_coeff (t : F ⟶ L ⋙ G) (s : G ⟶ S ⋙ H)
    {M : A} {N : B} {Z : C} (v : L.obj M ⟶ N) (w : S.obj N ⟶ Z) :
    transferZero F G L t (M := M) (𝟙 _) ≫
      transferZero G H S s (M := L.obj M) (S.map v ≫ w) =
    transferZero F G L t v ≫ transferZero G H S s w := by
  erw [← transferZero_comp, ← transferZero_comp, S.map_id, Category.id_comp]

/-- A final coefficient transfer can be absorbed into the preceding transfer. -/
theorem transfer_end (t : F ⟶ L ⋙ G)
    {M : A} {N : B} (v : L.obj M ⟶ N) :
    transferZero F G L t (M := M) (𝟙 _) ≫ transferZero G G (𝟭 _) (𝟙 _) v =
      transferZero F G L t v := by
  have h : t ≫ Functor.whiskerLeft L (𝟙 G) = t := by
    exact Category.comp_id _
  erw [← transferZero_comp, h, Functor.id_map, Category.id_comp]
  rfl
end CoeffTransfer

section Squares
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : B ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : A ⥤ C) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (I : C ⥤ D) [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]

/-- Realize a commutative square of maps with exact functors on each edge. -/
theorem act_square (t : F ⋙ G ⟶ H ⋙ I)
    {K : CochainComplex D ℕ} {L : CochainComplex B ℕ}
    {L' : CochainComplex C ℕ} {M : CochainComplex A ℕ}
    (f : K ⟶ (mc G).obj L) (g : L ⟶ (mc F).obj M)
    (h : K ⟶ (mc I).obj L') (k : L' ⟶ (mc H).obj M)
    (w : (f ≫ (mc G).map g) ≫ (t.mapHomologicalComplex (.up ℕ)).app M =
      h ≫ (mc I).map k)
    {Z : DerivedCategory A} (z : Q.obj (M.extend emb) ⟶ Z) :
    act G f ≫ (df G).map (act F g ≫ (df F).map z) ≫
        (F.mapDerivedCategoryCompIso G).hom.app Z ≫ (NatTrans.mapDerivedCategory t).app Z ≫
        (H.mapDerivedCategoryCompIso I).inv.app Z =
      act I h ≫ (df I).map (act H k ≫ (df H).map z) := by
  have hx := (F.mapDerivedCategoryCompIso G).hom.naturality z
  have hy := (NatTrans.mapDerivedCategory t).naturality z
  have hz := (H.mapDerivedCategoryCompIso I).inv.naturality z
  dsimp only [Functor.comp_map] at hx hz
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, ← Category.assoc ((df G).map
    ((df F).map z)), hx, Category.assoc, ← Category.assoc ((df (F ⋙ G)).map z), hy,
    Category.assoc, hz, reassoc_of% act_comp, reassoc_of% act_nat, w, ← act_comp,
    Category.assoc, Category.assoc, Iso.hom_inv_id_app_assoc]

/-- Precomposition before realization agrees with precomposition by the extended map. -/
theorem act_pre {K L : CochainComplex B ℕ} {M : CochainComplex A ℕ}
    (f : K ⟶ L) (g : L ⟶ (mc F).obj M) :
    Q.map (extendMap f emb) ≫ act F g = act F (f ≫ g) := by
  rw [act, act, extendAfter, extendAfter, extendMap_comp, Category.assoc, ← Q.map_comp_assoc]

end Squares

section Strings
variable {C : Type (u+1)} [Category.{u} C] (F : C ⥤ Type u)

/-- Apply a functor to a string equipped with an arrow to its first vertex. -/
def stringsMap {A B : Type*} [Category* A] [Category* B] (H : A ⥤ B) (k : A) (n : ℕ) :
    (Σ σ : Fin (n+1) ⥤ A, k ⟶ σ.obj 0) → Σ σ : Fin (n+1) ⥤ B, H.obj k ⟶ σ.obj 0 :=
  fun p => ⟨p.1 ⋙ H, H.map p.2⟩

private def stringLift (k : (AsSmall.{u+1} F.Elements)ᵒᵖᵒᵖ) (n : ℕ)
    (p : Σ σ : Fin (n+1) ⥤ C, (ULift.down k.unop.unop).obj ⟶ σ.obj 0) :
    Σ σ : Fin (n+1) ⥤ (AsSmall.{u+1} F.Elements)ᵒᵖᵒᵖ, k ⟶ σ.obj 0 := by
  let g (i : Fin (n+1)) := p.2 ≫ p.1.map (homOfLE (Fin.zero_le i))
  let σ : Fin (n+1) ⥤ (AsSmall.{u+1} F.Elements)ᵒᵖᵒᵖ :=
    { obj := fun i => op (op (AsSmall.up.obj
        (F.elementsMk (p.1.obj i) (F.map (g i) (ULift.down k.unop.unop).val))))
      map := fun {i j} f => Quiver.Hom.op (Quiver.Hom.op (ULift.up
        (Functor.Elements.homMk (p.1.map f) (by
          change F.map (p.1.map f) (F.map (g i) (ULift.down k.unop.unop).val) = F.map (g j) (ULift.down k.unop.unop).val
          unfold g
          rw [← Functor.map_comp_apply, Category.assoc, ← p.1.map_comp]
          rfl))))
      map_id := fun i => by
        apply Quiver.Hom.unop_inj; apply Quiver.Hom.unop_inj; apply ULift.ext
        exact Functor.Elements.hom_ext (p.1.map_id i)
      map_comp := fun f h => by
        apply Quiver.Hom.unop_inj; apply Quiver.Hom.unop_inj; apply ULift.ext
        exact Functor.Elements.hom_ext (p.1.map_comp f h) }
  exact ⟨σ, Quiver.Hom.op (Quiver.Hom.op (ULift.up
    (Functor.Elements.homMk p.2 (by
      change _ = F.map (p.2 ≫ p.1.map (𝟙 (0 : Fin (n+1)))) (ULift.down k.unop.unop).val
      rw [p.1.map_id, Category.comp_id]
      rfl))))⟩

private theorem point_conj {A B A' B' : (AsSmall.{u+1} F.Elements)ᵒᵖᵒᵖ}
    (hA : A = A') (hB : B' = B) (f : A' ⟶ B') (g : A ⟶ B)
    (hg : HEq g.unop.unop.down.hom f.unop.unop.down.hom) :
    g = eqToHom hA ≫ f ≫ eqToHom hB := by
  subst hA; subst hB
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Quiver.Hom.unop_inj; apply Quiver.Hom.unop_inj; apply ULift.ext
  exact Functor.Elements.hom_ext (eq_of_heq hg)

private theorem point_heq {A B B' : (AsSmall.{u+1} F.Elements)ᵒᵖᵒᵖ}
    (h : B = B') (f : A ⟶ B) (g : A ⟶ B')
    (hg : HEq f.unop.unop.down.hom g.unop.unop.down.hom) : HEq f g := by
  subst h
  apply heq_of_eq
  apply Quiver.Hom.unop_inj; apply Quiver.Hom.unop_inj; apply ULift.ext
  exact Functor.Elements.hom_ext (eq_of_heq hg)

private theorem strings_forget (k : (AsSmall.{u+1} F.Elements)ᵒᵖᵒᵖ) (n : ℕ) :
    Function.Bijective (stringsMap (forgetPoint F).leftOp k n) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨stringLift F k n, ?_, fun p => rfl⟩
  rintro ⟨σ,g⟩
  refine Sigma.ext ?_ ?_
  · refine CategoryTheory.Functor.ext ?_ ?_
    · intro i
      apply Opposite.unop_injective; apply Opposite.unop_injective; apply ULift.ext
      refine Functor.Elements.ext _ _ rfl ?_
      exact (ConcreteCategory.congr_hom (F.map_id _) _).trans
        (g ≫ σ.map (homOfLE (Fin.zero_le i))).unop.unop.down.map_val
    · intro i j f
      exact point_conj F _ _ _ _ HEq.rfl
  · refine point_heq F ?_ _ _ HEq.rfl
    apply Opposite.unop_injective; apply Opposite.unop_injective; apply ULift.ext
    refine Functor.Elements.ext _ _ rfl ?_
    exact (ConcreteCategory.congr_hom (F.map_id _) _).trans
      (g ≫ σ.map (𝟙 _)).unop.unop.down.map_val

/-- A point at the source of the extra arrow determines all points along the string. -/
theorem strings_points {F G : C ⥤ Type u} (η : F ⟶ G) (k : (AsSmall.{u+1} F.Elements)ᵒᵖᵒᵖ) (n : ℕ) :
    Function.Bijective (stringsMap (onPoints η).op k n) :=
  ((strings_forget G ((onPoints η).op.obj k) n).of_comp_iff' _).mp (strings_forget F k n)
end Strings

section SliceIso
variable {B : Type (u+1)} [CommRing B] {J J' : Type (u+1)} [SmallCategory J] [SmallCategory J']
    (M : J ⥤ ModuleCat.{u+1} B) (F : J' ⥤ J)

private theorem cbPull_iso (h : ∀ k n, Function.Bijective (stringsMap F k n)) : IsIso (cbPull F (M := M) (𝟙 _)) := by
  refine @Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro n
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (cbRes F (M := M) (𝟙 _) n) ?_
  intro k
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  let e := Equiv.ofBijective _ (h k n)
  let T (σ : Fin (n+1) ⥤ J) (_ : F.obj k ⟶ σ.obj 0) := ↥(M.obj (σ.obj (Fin.last n)))
  exact (((Equiv.piCurry T).symm.trans
    (Equiv.piCongrLeft (fun p : Σ σ : Fin (n+1) ⥤ J, F.obj k ⟶ σ.obj 0 => T p.1 p.2) e).symm).trans
      (Equiv.piCurry (fun (σ : Fin (n+1) ⥤ J') (_ : k ⟶ σ.obj 0) => ↥(M.obj (F.obj (σ.obj (Fin.last n))))))).bijective

/-- For functors lifting pointed strings uniquely, restricting the cobar model computes Roos cochains. -/
def sliceIso (h : ∀ (k : J') (n : ℕ), Function.Bijective (stringsMap F k n)) :
    (mc lim).obj ((mc ((Functor.whiskeringLeft _ _ _).obj F)).obj (cobar M)) ≅
      complexFunctor.obj (F ⋙ M) :=
  have := cbPull_iso M F h
  (mc lim).mapIso (asIso (cbPull F (M := M) (𝟙 _))) ≪≫ limCobarIso _
end SliceIso

section SliceNaturality
variable {B : Type (u+1)} [CommRing B] {J C D : Type (u+1)}
    [SmallCategory J] [SmallCategory C] [SmallCategory D]
    (M : J ⥤ ModuleCat.{u+1} B) {a : C ⥤ J} {b : D ⥤ J}

private theorem slice_apply (ha : ∀ k n, Function.Bijective (stringsMap a k n))
    (n : ℕ) (x : ↥(limit (a ⋙ cbObj M n))) (σ : Fin (n+1) ⥤ C) :
    ((sliceIso M a ha).hom.f n).hom x σ =
    cbEv M (σ ⋙ a) (a.map (𝟙 _)) ((limit.π (a ⋙ cbObj M n) (σ.obj 0)).hom x) := by
  let r := cbRes a (M := M) (𝟙 _) n
  change (limCobarXIso (a ⋙ M) n).hom.hom ((limMap r).hom x) σ = _
  rw [limCobarXIso_hom_apply]
  have h := ConcreteCategory.congr_hom (limMap_π r (σ.obj 0)) x
  change (limit.π (cbObj (a ⋙ M) n) (σ.obj 0)).hom ((limMap r).hom x) = _ at h
  rw [h]
  rfl

/-- The slice isomorphism sends restriction of compatible families to restriction of strings. -/
theorem slice_family (ha : ∀ k n, Function.Bijective (stringsMap a k n))
    (hb : ∀ k n, Function.Bijective (stringsMap b k n))
    (f : C ⥤ D) (hf : f ⋙ b = a) (n : ℕ) (x : ↥(limit (b ⋙ cbObj M n)))
    (σ : Fin (n+1) ⥤ C) :
    HEq (((sliceIso M a ha).hom.f n).hom ((familyMap (cbObj M n) f hf).hom x) σ)
      (((sliceIso M b hb).hom.f n).hom x (σ ⋙ f)) := by
  subst a
  rw [slice_apply, slice_apply, familyMap, eqToHom_refl, Category.comp_id]
  have h := ConcreteCategory.congr_hom (limit.pre_π (b ⋙ cbObj M n) f (σ.obj 0)) x
  change (limit.π (f ⋙ b ⋙ cbObj M n) (σ.obj 0)).hom ((limit.pre (b ⋙ cbObj M n) f).hom x) = _ at h
  erw [h, Functor.comp_map, f.map_id]
  rfl
end SliceNaturality

section Presheaves
variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)
    (R : Type (u+1)) [CommRing R]

/-- Compatible families of presheaf sections over all charts. -/
@[expose] def preFamilies (M : (Site P X)ᵒᵖ ⥤ ModuleCat.{u+1} R) :
    (FormalEt X)ᵒᵖ ⥤ ModuleCat.{u+1} R where
  obj V := limit ((siteMap V.unop.hom).op ⋙ M)
  map f := familyMap M _ (triangle X f.unop)
  map_id V := familyMap_id M _ (triangle X (𝟙 V).unop)
    (congrArg Functor.op (siteMap_id V.unop.obj))
  map_comp f g := familyMap_comp M _ _ _ (triangle X g.unop) (triangle X f.unop)
    (triangle X (f ≫ g).unop) (congrArg Functor.op (siteMap_comp g.unop.left f.unop.left))

/-- The presheaf version of the slice section functor. -/
@[expose] def preSections :
    ((Site P X)ᵒᵖ ⥤ ModuleCat.{u+1} R) ⥤ (FormalEt X)ᵒᵖ ⥤ ModuleCat.{u+1} R where
  obj := preFamilies X R
  map v :=
    { app := fun V => lim.map (Functor.whiskerLeft (siteMap V.unop.hom).op v)
      naturality := fun _ _ f => familyMap_naturality v _ (triangle X f.unop) }
  map_id M := by
    apply NatTrans.ext
    funext V
    exact lim.map_id ((siteMap V.unop.hom).op ⋙ M)
  map_comp f g := by
    apply NatTrans.ext
    funext V
    exact lim.map_comp (Functor.whiskerLeft (siteMap V.unop.hom).op f)
      (Functor.whiskerLeft (siteMap V.unop.hom).op g)

instance instPreSectionsAdditive : (preSections X R).Additive where
  map_add {M N} f g := by
    apply NatTrans.ext
    funext V
    exact lim.map_add (f := Functor.whiskerLeft (siteMap V.unop.hom).op f)
      (g := Functor.whiskerLeft (siteMap V.unop.hom).op g)

private def preSheaf : preSections X R ⟶ presheafToSheaf (flatTopology P X) _ ⋙ sliceSections X R where
  app M := (preSections X R).map (toSheafify (flatTopology P X) M)
  naturality M N f := by
    change _ = _ ≫ (preSections X R).map ((presheafToSheaf (flatTopology P X) _).map f).hom
    erw [← Functor.map_comp, ← Functor.map_comp, toSheafify_naturality]

end Presheaves

section Diagram
variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l) (X : PadicFormalTarget P)

/-- The Roos model of a chart as the evaluation of a single cobar model over the base. -/
@[expose] def μ (V : FormalEt X) :
    (mc ((evaluation _ (ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier))).obj (op V))).obj
        ((mc (preSections X _)).obj (cobar (deltaPre P X))) ≅
      complexFunctor.obj (deltaPre P V.obj) :=
  sliceIso (deltaPre P X) (siteMap V.hom).op (strings_points (pointMap V.hom))

end Diagram

section ModelsOnSlices
variable {B : Type (u+1)} [CommRing B] {J J' : Type (u+1)} [SmallCategory J] [SmallCategory J']
    (M : J ⥤ ModuleCat.{u+1} B) (F : J' ⥤ J)

private theorem slice_transfer (h : ∀ k n, Function.Bijective (stringsMap F k n)) :
    let L := (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} B)).obj F
    Plus.Q.map (posAfter (L ⋙ lim) (K := complexFunctor.obj (F ⋙ M)) (L := cobar M)
      (sliceIso M F h).inv) ≫ realMap (L ⋙ lim) (augPos (cobarι M)) ≫
      transferZero (L ⋙ lim) lim L (𝟙 _) (M := M) (𝟙 _) = roosLim (F ⋙ M) := by
  intro L
  let w := cbPull F (M := M) (𝟙 _)
  have hw := posBefore_aug L (cobarι M) (cobarι (F ⋙ M)) (𝟙 _) w (cbRes_aug F (𝟙 _))
  have hx := realMap_transfer (L ⋙ lim) lim L (𝟙 _) _ _ _ _ hw
  have hh := cbPull_iso M F h
  have ht := posAfter_transfer (L ⋙ lim) lim L (𝟙 _) w (sliceIso M F h).inv
    (limCobarIso (F ⋙ M)).inv (𝟙 _) (by
      intro n
      erw [NatTrans.id_app, Category.id_comp, id_f, Category.id_comp]
      have i : (sliceIso M F h).inv ≫ (mc lim).map w = (limCobarIso _).inv := by
        exact (Category.assoc _ ((mc lim).mapIso (asIso w)).inv _).trans
          ((congrArg ((limCobarIso (F ⋙ M)).inv ≫ ·) (Iso.inv_hom_id _)).trans
            (Category.comp_id _))
      exact congrArg (fun f => f.f n) i)
  have i : posMap (𝟙 (complexFunctor.obj (F ⋙ M))) = 𝟙 _ :=
    ObjectProperty.hom_ext _ ((emb).extendFunctor _ |>.map_id _)
  erw [hx, ← Category.assoc, ← Plus.Q.map_comp, ht, i, Category.id_comp]
  rfl
end ModelsOnSlices

section BaseUnits
open Stacks.Cohomology.BoundedBelowComplexes
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

-- The bounded-below base change formula on homotopy categories, as in ScalarUnit.

section
variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B]
  (α : A ⥤ A') [α.Additive] [PreservesFiniteLimits α] [PreservesFiniteColimits α]
  (β : B ⥤ B') [β.Additive] [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  (F : A ⥤ B) [F.Additive] (G : A' ⥤ B') [G.Additive]

local notation:max "mh" P:arg => Functor.mapHomotopyCategoryPlus P
local notation:max "un" P:arg => Functor.rightDerivedFunctorPlusUnith P
local notation:max "rf" P:arg => Functor.rightDerivedFunctorPlus P
local notation:max "pdf" P:arg => Functor.mapDerivedCategoryPlus P
local notation:max "hfac" P:arg => Functor.mapDerivedCategoryPlusFactorsh P
local notation:max "cf" P:arg => Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus P

private theorem bcFirst (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I))
    (K : HomotopyCategory.Plus A) :
    (un G).app ((mh α).obj K) ≫ (rf G).map ((hfac α).inv.app K) ≫
        (rf G).map ((cf α).inv.app (Plus.Qh.obj K)) ≫
          (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic α G ha).inv.app
            (Plus.Qh.obj K) =
      (un (α ⋙ G)).app K := by
  erw [← Category.assoc ((rf G).map _), ← Functor.map_comp,
    ← Functor.unit_comp_rightDerivedFunctorPlusIsoMapDerivedCategoryPlus_hom_app α K,
    Category.assoc, Iso.hom_inv_id_app, Category.comp_id, ← Category.assoc,
    ← Functor.unit_comp_rightDerivedFunctorPlusComp_app α G K]
  erw [Category.assoc, Iso.hom_inv_id_app
    (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic α G ha), Category.comp_id]

private theorem bcLast (K : HomotopyCategory.Plus A) :
    (un (F ⋙ β)).app K ≫
      (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic F β
        (fun I _ => Functor.rightAcyclic_of_exact β (F.obj I))).hom.app (Plus.Qh.obj K) ≫
      (cf β).hom.app ((rf F).obj (Plus.Qh.obj K)) =
    (hfac β).inv.app ((mh F).obj K) ≫ (pdf β).map ((un F).app K) := by
  erw [← Category.assoc, Functor.unit_comp_rightDerivedFunctorPlusComp_app F β K,
    Category.assoc, (cf β).hom.naturality, ← Category.assoc,
    Functor.unit_comp_rightDerivedFunctorPlusIsoMapDerivedCategoryPlus_hom_app β]

/-- The scalar comparison on an underived family followed by the unit
agrees with its derived comparison after the unit. -/
private theorem scalar_unit (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) (K : HomotopyCategory.Plus A) :
    (un G).app ((mh α).obj K) ≫ (rf G).map ((hfac α).inv.app K) ≫
        (derivedBaseChangePlusIso α β F G e ha).hom.app (Plus.Qh.obj K) =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatIso e).hom.app K) ≫
        (hfac β).inv.app ((mh F).obj K) ≫ (pdf β).map ((un F).app K) := by
  simp only [derivedBaseChangePlusIso, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Iso.symm_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  erw [← Category.assoc ((rf G).map ((cf α).inv.app _)),
    ← Category.assoc ((rf G).map ((hfac α).inv.app _)), ← Category.assoc, bcFirst α G ha,
    ← Category.assoc, Functor.rightDerivedFunctorPlusNatIso_hom_fac_app, Category.assoc,
    bcLast β F]

end

local notation:max "rf" F:arg => CategoryTheory.Functor.rightDerivedFunctorPlus F
local notation:max "mp" F:arg => CategoryTheory.Functor.mapCochainComplexPlus F
local notation:max "ru" F:arg => CategoryTheory.Functor.rightDerivedFunctorPlusUnit F
local notation:max "un" F:arg => CategoryTheory.Functor.rightDerivedFunctorPlusUnith F
local notation:max "loc" F:arg => Plus.quotientCompQhIso F
local notation:max "qh" K:arg => CategoryTheory.Functor.obj (HomotopyCategory.Plus.quotient _) K
local notation:max "hfac" F:arg => CategoryTheory.Functor.mapDerivedCategoryPlusFactorsh F
local notation:max "pdf" F:arg => CategoryTheory.Functor.mapDerivedCategoryPlus F
section
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive]

private theorem factorPlus [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex.Plus A) :
    (loc B).inv.app ((mp F).obj K) ≫ (hfac F).inv.app (qh K) =
      (plusFactors F).inv.app K ≫ (pdf F).map ((loc A).inv.app K) := by
  apply Plus.ι.map_injective
  rw [Functor.map_comp, Functor.map_comp]
  have h := Stacks.DerivedCategoryComparisons.mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom F K.obj
  have eh : (F.mapDerivedCategoryFactorsh.app
        ((HomotopyCategory.quotient _ _).obj K.obj) ≪≫
          (quotientCompQhIso B).app ((mz F).obj K.obj)) =
      F.mapDerivedCategory.mapIso ((quotientCompQhIso A).app K.obj) ≪≫ F.mapDerivedCategoryFactors.app K.obj :=
    Iso.ext h
  exact congrArg Iso.inv eh

private theorem unitPlus [EnoughInjectives A] (K : CochainComplex.Plus A) :
    (ru F).app K = (loc B).inv.app ((mp F).obj K) ≫ (un F).app (qh K) ≫
      (rf F).map ((loc A).hom.app K) := by
  have h : F.quotientCompMapHomotopyCategoryPlusIso.inv.app K = 𝟙 _ := rfl
  have aux : (ru F).app K = (loc B).inv.app ((mp F).obj K) ≫
      Plus.Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K) ≫
      (un F).app (qh K) ≫ (rf F).map ((loc A).hom.app K) :=
    F.rightDerivedFunctorPlusUnit_app K
  rw [aux]
  erw [h, Plus.Qh.map_id, Category.id_comp]
end

section
variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B]
  (α : A ⥤ A') [α.Additive] [PreservesFiniteLimits α] [PreservesFiniteColimits α]
  (β : B ⥤ B') [β.Additive] [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  (F : A ⥤ B) [F.Additive] (G : A' ⥤ B') [G.Additive]

private theorem factorPlus' (K : CochainComplex.Plus A) :
    (loc A').hom.app ((mp α).obj K) ≫ (plusFactors α).inv.app K =
      (hfac α).inv.app (qh K) ≫ (pdf α).map ((loc A).hom.app K) := by
  apply (cancel_epi ((loc A').inv.app ((mp α).obj K))).mp
  erw [Iso.inv_hom_id_app_assoc, ← Category.assoc, factorPlus, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, (pdf α).map_id, Category.comp_id]

private theorem unit_exchange (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) (K : CochainComplex.Plus A) :
    (ru G).app ((mp α).obj K) ≫ (rf G).map ((plusFactors α).inv.app K) ≫
        (derivedBaseChangePlusIso α β F G e ha).hom.app (Plus.Q.obj K) =
      Plus.Q.map (e.hom.mapCochainComplexPlus.app K) ≫
        (plusFactors β).inv.app ((mp F).obj K) ≫ (pdf β).map ((ru F).app K) := by
  let d := derivedBaseChangePlusIso α β F G e ha
  have hd := d.hom.naturality ((loc A).hom.app K)
  dsimp only [Functor.comp_map] at hd
  have he := (loc B').inv.naturality (e.hom.mapCochainComplexPlus.app K)
  dsimp only [Functor.comp_map] at he
  have h := scalar_unit α β F G e ha (qh K)
  erw [unitPlus G, unitPlus F, Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
    factorPlus', Functor.map_comp, Category.assoc ((rf G).map _), hd,
    ← Category.assoc _ (d.hom.app _), ← Category.assoc ((un G).app _), h]
  erw [← Category.assoc, ← Category.assoc, ← he, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc ((loc B').inv.app _), factorPlus β ((mp F).obj K),
    Category.assoc, (pdf β).map_comp ((loc B).inv.app _), (pdf β).map_comp ((un F).app _)]
end

section
variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B]
  (α : A ⥤ A') [α.Additive] [PreservesFiniteLimits α] [PreservesFiniteColimits α]
  (β : B ⥤ B') [β.Additive] [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  (F : A ⥤ B) [F.Additive] (G : A' ⥤ B') [G.Additive]

private theorem post_exchange (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) :
    Functor.whiskerLeft Plus.Q (postDerived F β) ≫
      Functor.whiskerLeft Plus.Q (derivedBaseChangePlusIso α β F G e ha).inv ≫
      Functor.whiskerRight (plusFactors α).hom (rf G) =
    transfer (F ⋙ β) G α e.inv := by
  apply transfer_ext
  intro K
  let b := derivedBaseChangePlusIso α β F G e ha
  have h := unit_exchange α β F G e ha K
  have hc : e.inv.mapCochainComplexPlus.app K ≫ e.hom.mapCochainComplexPlus.app K = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    change (e.inv.mapHomologicalComplex (.up ℤ)).app K.obj ≫
      (e.hom.mapHomologicalComplex (.up ℤ)).app K.obj = 𝟙 _
    rw [← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp, e.inv_hom_id,
      NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
  rw [transfer_unit, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, ← Category.assoc, postDerived_unit,
    ← Category.assoc]
  apply (cancel_mono ((rf G).map ((plusFactors α).inv.app K))).mp
  apply (cancel_mono (b.hom.app (Plus.Q.obj K))).mp
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc _ ((plusFactors α).hom.app K), Iso.hom_inv_id_app,
    (rf G).map_id, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id, h,
    ← Plus.Q.map_comp_assoc, hc, Plus.Q.map_id, Category.id_comp]

private theorem post_exchange_zero (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I))
    {M : A} {N : A'} (v : α.obj M ≅ N) :
    (postDerived F β).app (Plus.Q.obj (inDegreeZero M)) ≫
      (derivedBaseChangePlusIso α β F G e ha).inv.app (Plus.Q.obj (inDegreeZero M)) ≫
      (rf G).map (singleTransport α v).hom =
    transferZero (F ⋙ β) G α e.inv v.hom := by
  have h := NatTrans.congr_app (post_exchange α β F G e ha) (inDegreeZero M)
  have h' : (singleTransport α v).hom =
      (plusFactors α).hom.app (inDegreeZero M) ≫ Plus.Q.map (singleMap α v.hom) := rfl
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  rw [h', Functor.map_comp, transferZero, ← h]
  simp only [Category.assoc]
end

end BaseUnits

section Post
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive] (U : B ⥤ C) [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

private theorem realize_post {M : A} {K : CochainComplex A ℕ} {N : CochainComplex C ℕ}
    (a : inDegreeZero M ⟶ pos K) [IsIso (Plus.Q.map a)]
    (x : N ⟶ (mc U).obj ((mc F).obj K)) :
    Plus.Q.map (posAfter U x) ≫ (plusFactors U).inv.app (pos ((mc F).obj K)) ≫
      U.mapDerivedCategoryPlus.map (Plus.Q.map (posAfter F (L := K) (𝟙 _)) ≫ realMap F a) =
    Plus.Q.map (posAfter (F ⋙ U) (L := K) x) ≫
      realMap (F ⋙ U) a ≫ (postDerived F U).app (Plus.Q.obj (inDegreeZero M)) := by
  have h := (plusFactors U).inv.naturality (posAfter F (L := K) (𝟙 _))
  dsimp only [Functor.comp_map] at h
  have c := posAfter_comp F U x (L := (mc F).obj K) (M := K) (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at c
  erw [U.mapDerivedCategoryPlus.map_comp, ← Category.assoc ((plusFactors U).inv.app _), ← h,
    Category.assoc (Plus.Q.map (U.mapCochainComplexPlus.map _)),
    ← Category.assoc, ← Plus.Q.map_comp, c, realMap_post]
end Post

section CompareSlices
variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l) (X : PadicFormalTarget P)
  (V : FormalEt X)
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem slice_exchange :
    let R := ULift.{u+1} P.obj.carrier
    let E := (evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} R)).obj (op V)
    let T := sliceSections X R
    let A : Sheaf (flatTopology P X) (ModuleCat.{u+1} R) ⥤
        Sheaf (flatTopology P V.obj) (ModuleCat.{u+1} R) :=
      restrictPoints (testTopology P) R (pointMap V.hom)
    let G := globalSections R (flatTopology P V.obj)
    letI : A.Additive := instAdditiveRestrictPoints (testTopology P) R (pointMap V.hom)
    letI : PreservesFiniteLimits A := instLeftExactRestrictPoints (testTopology P) R (pointMap V.hom)
    letI : PreservesFiniteColimits A := instRightExactRestrictPoints (testTopology P) R (pointMap V.hom)
    letI : T.Additive := instSliceSectionsAdditive X R
    (postDerived T E).app (Plus.Q.obj (inDegreeZero (deltaO P X))) ≫
      (sliceBaseChange X R V).hom.app (Plus.Q.obj (inDegreeZero (deltaO P X))) ≫
      (G).rightDerivedFunctorPlus.map (singleTransport A (deltaOPullback P V.hom)).hom =
    transferZero (T ⋙ E) G A (𝟙 _) (M := deltaO P X) (deltaOPullback P V.hom).hom :=
  by
    intro R E T A G
    exact @post_exchange_zero (Sheaf (flatTopology P X) (ModuleCat.{u+1} R))
      (Sheaf (flatTopology P V.obj) (ModuleCat.{u+1} R)) _ _ _ _ _ _ _ _ _ _ _ _ _ A
      (instAdditiveRestrictPoints (testTopology P) R (pointMap V.hom))
      (instLeftExactRestrictPoints (testTopology P) R (pointMap V.hom))
      (instRightExactRestrictPoints (testTopology P) R (pointMap V.hom)) E _ _ _
      T (instSliceSectionsAdditive X R) G _ (eqToIso (sliceSections_eval X R V).symm)
      (slice_acyclic X R V) _ _ (deltaOPullback P V.hom)

private theorem slice_sheaf :
    let R := ULift.{u+1} P.obj.carrier
    let E := (evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} R)).obj (op V)
    let T := sliceSections X R
    let A : Sheaf (flatTopology P X) (ModuleCat.{u+1} R) ⥤
        Sheaf (flatTopology P V.obj) (ModuleCat.{u+1} R) :=
      restrictPoints (testTopology P) R (pointMap V.hom)
    let G := globalSections R (flatTopology P V.obj)
    letI : A.Additive := instAdditiveRestrictPoints (testTopology P) R (pointMap V.hom)
    letI : PreservesFiniteLimits A := instLeftExactRestrictPoints (testTopology P) R (pointMap V.hom)
    letI : PreservesFiniteColimits A := instRightExactRestrictPoints (testTopology P) R (pointMap V.hom)
    letI : T.Additive := instSliceSectionsAdditive X R
    let S := preSections X R
    let L := (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} R)).obj (siteMap V.hom).op
    let SX := presheafToSheaf (flatTopology P X) (ModuleCat.{u+1} R)
    transferZero (S ⋙ E) (T ⋙ E) SX (Functor.whiskerRight (preSheaf X R) E) (M := (deltaPre P X)) (𝟙 _) ≫
      transferZero (T ⋙ E) G A (𝟙 _) (M := deltaO P X) (deltaOPullback P V.hom).hom =
    transferZero (L ⋙ lim) lim L (𝟙 _) (M := (deltaPre P X)) (𝟙 _) ≫
      testSheafComparison (flatTopology P V.obj) R (deltaPre P V.obj) := by
  intro R E T A G S L SX
  have : A.Additive := instAdditiveRestrictPoints (testTopology P) R (pointMap V.hom)
  have : PreservesFiniteLimits A := instLeftExactRestrictPoints (testTopology P) R (pointMap V.hom)
  have : PreservesFiniteColimits A := instRightExactRestrictPoints (testTopology P) R (pointMap V.hom)
  let SV := presheafToSheaf (flatTopology P V.obj) (ModuleCat.{u+1} R)
  let a := (siteMap V.hom).pushforwardContinuousSheafificationCompatibility
    (ModuleCat.{u+1} R) (flatTopology P V.obj) (flatTopology P X)
  have w : ((𝟙 (L ⋙ lim)) ≫ Functor.whiskerLeft L (testSheafCone (flatTopology P V.obj) R)) ≫
        Functor.whiskerRight a.hom G =
      Functor.whiskerRight (preSheaf X R) E ≫ Functor.whiskerLeft SX (𝟙 (T ⋙ E)) := by
    refine NatTrans.ext (funext fun Y => ?_)
    change (𝟙 _ ≫ lim.map (toSheafify (flatTopology P V.obj) ((L).obj Y))) ≫
      lim.map (a.hom.app Y).hom =
      lim.map (Functor.whiskerLeft (siteMap V.hom).op (toSheafify (flatTopology P X) Y)) ≫ 𝟙 _
    erw [Category.id_comp, Category.comp_id, ← lim.map_comp,
      (siteMap V.hom).toSheafify_pullbackSheafificationCompatibility]
    rfl
  have h := transferZero_change (L ⋙ lim) G (L ⋙ SV) (SX ⋙ A)
    _ a.hom _ w (M := (deltaPre P X)) (a.inv.app (deltaPre P X))
  erw [a.hom_inv_id_app] at h
  have h₁ := transferZero_comp (L ⋙ lim) lim L (𝟙 _) G SV (testSheafCone (flatTopology P V.obj) R)
    (𝟙 ((L).obj (deltaPre P X))) (𝟙 ((SV).obj ((L).obj (deltaPre P X))))
  have h₂ := transferZero_comp (S ⋙ E) (T ⋙ E) SX
    (Functor.whiskerRight (preSheaf X R) E) G A (𝟙 _) (𝟙 ((SX).obj (deltaPre P X))) (a.inv.app (deltaPre P X))
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at h₁ h₂
  exact h₂.symm.trans (h.symm.trans h₁)

/-- Apply the derived unit and sheafification to all charts simultaneously. -/
def sliceMap :
    Plus.Q.obj (pos ((mc (preSections X _)).obj (cobar (deltaPre P X)))) ⟶
      (sliceSections X (ULift.{u+1} P.obj.carrier)).rightDerivedFunctorPlus.obj
        (Plus.Q.obj (inDegreeZero (deltaO P X))) :=
  let R := ULift.{u+1} P.obj.carrier
  let S := preSections X R
  (Plus.Q.map (posAfter S (L := cobar (deltaPre P X)) (𝟙 _)) ≫
    realMap S (augPos (cobarι (deltaPre P X)))) ≫
      transferZero S (sliceSections X R) (presheafToSheaf (flatTopology P X) _)
        (preSheaf X R) (M := deltaPre P X) (𝟙 _)

/-- The single slice comparison evaluates to the prescribed sheaf comparison on every chart. -/
theorem slice_eval :
    let R := ULift.{u+1} P.obj.carrier
    let E := (evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} R)).obj (op V)
    let A := restrictPoints (testTopology P) R (pointMap V.hom)
    let G := globalSections R (flatTopology P V.obj)
    Plus.Q.map (posAfter E (μ P X V).inv) ≫
      (plusFactors E).inv.app (pos ((mc (preSections X R)).obj (cobar (deltaPre P X)))) ≫
      E.mapDerivedCategoryPlus.map (sliceMap P X) ≫
      (sliceBaseChange X R V).hom.app (Plus.Q.obj (inDegreeZero (deltaO P X))) ≫
      G.rightDerivedFunctorPlus.map (singleTransport A (deltaOPullback P V.hom)).hom =
    roosLim (deltaPre P V.obj) ≫ testSheafComparison (flatTopology P V.obj) R (deltaPre P V.obj) := by
  intro R E A G
  let T := sliceSections X R
  let S := preSections X R
  let SX := presheafToSheaf (flatTopology P X) (ModuleCat.{u+1} R)
  have h := transferZero_postDerived S T SX E (preSheaf X R) (M := deltaPre P X) (𝟙 _)
  have e := realize_post S E (augPos (cobarι (deltaPre P X))) (μ P X V).inv
  have d := slice_transfer (deltaPre P X) (siteMap V.hom).op (strings_points (pointMap V.hom))
  unfold sliceMap
  erw [E.mapDerivedCategoryPlus.map_comp, Category.assoc (E.mapDerivedCategoryPlus.map _),
    ← Category.assoc ((plusFactors E).inv.app _), ← Category.assoc (Plus.Q.map _), e,
    Category.assoc (Plus.Q.map _), Category.assoc (realMap _ _),
    ← Category.assoc ((postDerived S E).app _), ← h,
    Category.assoc (transferZero _ _ _ _ _), slice_exchange, slice_sheaf,
    ← Category.assoc (realMap _ _), ← Category.assoc (Plus.Q.map _), d]
  rfl
end CompareSlices

section Detection
variable {J C : Type*} [Category* J] [Category* C] [Abelian C]

private theorem detectQ {K L : CochainComplex (J ⥤ C) ℤ} (f : Q.obj K ⟶ Q.obj L)
    (h : ∀ j, IsIso ((df ((evaluation J C).obj j)).map f)) : IsIso f := by
  obtain ⟨K', s, hs, g, rfl⟩ := DerivedCategory.right_fac f
  suffices IsIso (Q.map g) by infer_instance
  refine (isIso_Q_map_iff_quasiIso _ g).mpr ((quasiIso_iff_evaluation _).mpr fun j => ?_)
  let E := (evaluation J C).obj j
  have hg : IsIso ((df E).map (Q.map g)) := by
    have w := h j
    rw [CategoryTheory.Functor.map_comp] at w
    exact IsIso.of_isIso_comp_left ((df E).map (inv (Q.map s))) _
  have w := (fac E).hom.naturality g
  dsimp only [Functor.comp_map] at w
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  have hi : IsIso ((fac E).hom.app K' ≫ Q.map ((mz E).map g)) := by rw [← w]; infer_instance
  exact IsIso.of_isIso_comp_left ((fac E).hom.app K') _

/-- A morphism of derived diagrams is invertible if its evaluations are invertible. -/
theorem detect {K L : DerivedCategory (J ⥤ C)} (f : K ⟶ L)
    (h : ∀ j, IsIso ((df ((evaluation J C).obj j)).map f)) : IsIso f := by
  let a := Q.objObjPreimageIso K
  let b := Q.objObjPreimageIso L
  have i := detectQ (a.hom ≫ f ≫ b.inv) (by
    intro j
    have := h j
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    infer_instance)
  have := IsIso.of_isIso_comp_left a.hom (f ≫ b.inv)
  exact IsIso.of_isIso_comp_right f b.inv
end Detection

end Masullo.Foundations.PrismaticSite.SectionModels

end
end
