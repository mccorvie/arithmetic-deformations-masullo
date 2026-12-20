module

public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.DirectImage
import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.LevelShift_Imports

/-! Complete III.4.2.4.4, p. 324. A uniform shift of the factorial level.

At x take the filtered colimit of sections over arrows x → y raising the level by at
least m. After sheafification this gives an exact functor with a restriction map to
the identity. On sections over a subsite admitting the same refinements, restriction
has a natural section. This lets us kill a kernel after applying derived sections
without choosing compatible lifts of arbitrary étale objects to higher levels.

For the deformation site, a common refinement is obtained by pulling back to
the chart of level r + m and using the étale diagonal. The finite quotient
calculation of Lemma III.4.2.4.3 passes to the stalks by flatness. -/

noncomputable section

namespace Masullo.ADIII.LevelShift
open CategoryTheory Limits Opposite

section Resolution
open HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

private def q (A : Type*) [Category* A] [Abelian A] :
    CochainComplex A ℕ ⥤ DerivedCategory A :=
  ComplexShape.embeddingUpNat.extendFunctor A ⋙ HomotopyCategory.quotient A (.up ℤ) ⋙
    DerivedCategory.Qh

private theorem q_iso {K L : CochainComplex A ℕ} (f : K ⟶ L) [QuasiIso f] :
    IsIso ((q A).map f) := by
  let g := extendMap f ComplexShape.embeddingUpNat
  have : QuasiIso g := by dsimp only [g]; infer_instance
  exact (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) g).mpr (by infer_instance)

private theorem q_full {K L : CochainComplex A ℕ} [∀ i, Injective (L.X i)]
    (u : (q A).obj K ⟶ (q A).obj L) : ∃ f : K ⟶ L, (q A).map f = u := by
  let E := ComplexShape.embeddingUpNat.extendFunctor A
  obtain ⟨a, ha⟩ := (CochainComplex.IsKInjective.Qh_map_bijective _
    (L.extend ComplexShape.embeddingUpNat)).surjective u
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient A (.up ℤ)).map_surjective a
  obtain ⟨f, rfl⟩ := E.map_surjective g
  exact ⟨f, ha⟩

private theorem q_injective {K L : CochainComplex A ℕ} [∀ i, Injective (L.X i)]
    {f g : K ⟶ L} (h : (q A).map f = (q A).map g) : Nonempty (Homotopy f g) := by
  let E := ComplexShape.embeddingUpNat.extendFunctor A
  refine ⟨Homotopy.ofExtend (e := ComplexShape.embeddingUpNat)
    (HomotopyCategory.homotopyOfEq _ _ ?_)⟩
  exact (CochainComplex.IsKInjective.Qh_map_bijective _
    (L.extend ComplexShape.embeddingUpNat)).injective h

private def eMap {T : A ⥤ A} [T.Additive] (e : T ⟶ 𝟭 _) :
    T.mapHomologicalComplex (.up ℕ) ⟶ 𝟭 _ :=
  e.mapHomologicalComplex _ ≫ (Functor.mapHomologicalComplexIdIso _ _).hom

private theorem eMap_single {T : A ⥤ A} [T.Additive] (e : T ⟶ 𝟭 _) (X : A)
    (hz : e.app X = 0) : (eMap e).app ((CochainComplex.single₀ A).obj X) = 0 := by
  simp only [eMap, NatTrans.comp_app, CochainComplex.single₀,
    natTransMapHomologicalComplex_app_single_obj, hz, Functor.map_zero, zero_comp, comp_zero]

private theorem factor_of_zero {D : Type*} [Category* D] [Abelian D]
    (S : A ⥤ D) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (T : D ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (e : T ⟶ 𝟭 _) {X Y : A} (f : X ⟶ Y) [Epi f] (hz : e.app (S.obj (kernel f)) = 0) :
    ∃ g : T.obj (S.obj Y) ⟶ S.obj X,
      T.map (S.map f) ≫ g = e.app (S.obj X) ∧ g ≫ S.map f = e.app (S.obj Y) := by
  have he : (S ⋙ T).map (kernel.ι f) ≫ e.app (S.obj X) = 0 := by
    rw [Functor.comp_map, e.naturality, hz, zero_comp]
  have hk : kernel.ι ((S ⋙ T).map f) ≫ e.app (S.obj X) = 0 := by
    apply (cancel_epi (kernelComparison f (S ⋙ T))).mp
    rw [kernelComparison_comp_ι_assoc, he, comp_zero]
  let g := Abelian.epiDesc ((S ⋙ T).map f) _ hk
  have hg : T.map (S.map f) ≫ g = e.app (S.obj X) := Abelian.comp_epiDesc _ _ _
  refine ⟨g, hg, (cancel_epi (T.map (S.map f))).mp ?_⟩
  rw [← Category.assoc, hg, e.naturality, Functor.id_map]

-- Lift the factorization along the augmentation into bounded below complexes of injectives.
private theorem factor_resolution (I : Resolutions A)
    (T : A ⥤ A) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (e : T ⟶ 𝟭 _) {X Y : A} (f : X ⟶ Y) [Epi f] (hz : e.app (kernel f) = 0) :
    let E := T.mapHomologicalComplex (ComplexShape.up ℕ)
    ∃ d : E.obj (I.I.obj Y) ⟶ I.I.obj X,
      Nonempty (Homotopy (E.map (I.I.map f) ≫ d) ((eMap e).app (I.I.obj X))) ∧
      Nonempty (Homotopy (d ≫ I.I.map f) ((eMap e).app (I.I.obj Y))) := by
  intro E
  have := I.inj X
  have := I.inj Y
  have := I.qi X
  have := I.qi Y
  have he (Z : A) : QuasiIso (E.map (I.ι.app Z)) := by
    have := I.qi Z
    dsimp only [E]
    infer_instance
  have := q_iso (E.map (I.ι.app X))
  have := q_iso (E.map (I.ι.app Y))
  obtain ⟨g, hg, hg'⟩ := factor_of_zero (CochainComplex.single₀ A) E (eMap e) f
    (eMap_single e _ hz)
  obtain ⟨d, hd⟩ := q_full (K := E.obj (I.I.obj Y)) (L := I.I.obj X)
    (inv ((q A).map (E.map (I.ι.app Y))) ≫ (q A).map (g ≫ I.ι.app X))
  have hd' : (q A).map (E.map (I.ι.app Y) ≫ d) = (q A).map (g ≫ I.ι.app X) := by
    rw [Functor.map_comp, hd, IsIso.hom_inv_id_assoc]
  refine ⟨d, q_injective ?_, q_injective ?_⟩
  · apply (cancel_epi ((q A).map (E.map (I.ι.app X)))).mp
    rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp,
      ← I.ι.naturality, Functor.map_comp E, Category.assoc, Functor.map_comp, hd',
      ← Functor.map_comp, ← Category.assoc, hg]
    exact congrArg (q A).map ((eMap e).naturality _).symm
  · apply (cancel_epi ((q A).map (E.map (I.ι.app Y)))).mp
    rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, Functor.map_comp, hd',
      ← Functor.map_comp, Category.assoc, ← I.ι.naturality, ← Category.assoc, hg']
    exact congrArg (q A).map ((eMap e).naturality _).symm

private theorem resolution_quasi (I : Resolutions A)
    (T : A ⥤ A) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (e : T ⟶ 𝟭 _) {X Y : A} (f : X ⟶ Y) [Epi f] (hz : e.app (kernel f) = 0)
    (G : A ⥤ B) [G.Additive] (s : G ⟶ T ⋙ G)
    (hs : ∀ Z, s.app Z ≫ G.map (e.app Z) = 𝟙 _) :
    QuasiIso ((G.mapHomologicalComplex (.up ℕ)).map (I.I.map f)) := by
  let E := T.mapHomologicalComplex (.up ℕ)
  let F := G.mapHomologicalComplex (.up ℕ)
  let t (K : CochainComplex A ℕ) : F.obj K ⟶ F.obj (E.obj K) :=
    (s.mapHomologicalComplex _).app K
  have ht (K : CochainComplex A ℕ) :
      t K ≫ F.map ((eMap e).app K) = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro i
    change s.app (K.X i) ≫ G.map (e.app (K.X i) ≫ 𝟙 _) = 𝟙 _
    rw [Category.comp_id]
    exact hs _
  obtain ⟨d, ⟨hd⟩, ⟨hd'⟩⟩ := factor_resolution I T e f hz
  let p := I.I.map f
  let v := t (I.I.obj Y) ≫ F.map d
  have hn : F.map p ≫ t (I.I.obj Y) = t (I.I.obj X) ≫ F.map (E.map p) :=
    s.mapHomologicalComplex_naturality p
  have hh : Homotopy (F.map p ≫ v) (𝟙 _) := by
    dsimp only [v]
    rw [← Category.assoc, hn, Category.assoc, ← F.map_comp]
    exact ((G.mapHomotopy hd).compLeft _).trans (.ofEq (ht _))
  have hh' : Homotopy (v ≫ F.map p) (𝟙 _) := by
    dsimp only [v]
    rw [Category.assoc, ← F.map_comp]
    exact ((G.mapHomotopy hd').compLeft _).trans (.ofEq (ht _))
  let h : HomotopyEquiv (F.obj (I.I.obj X)) (F.obj (I.I.obj Y)) := ⟨F.map p, v, hh, hh'⟩
  exact homotopyEquivalences_le_quasiIso _ _ _ h.homotopyEquivalences_hom

end Resolution

variable {C : Type 1} [Category.{0} C] (l : C ⥤ ℕ) (m : ℕ)

/-- Arrows to objects at least m levels higher. -/
structure Higher (x : C) where
  y : C
  f : x ⟶ y
  high : l.obj x + m ≤ l.obj y

variable {l m}

instance instCategoryHigher (x : C) : Category.{0} (Higher l m x) where
  Hom a b := {g : a.y ⟶ b.y // a.f ≫ g = b.f}
  id a := ⟨𝟙 _, Category.comp_id _⟩
  comp g h := ⟨g.val ≫ h.val, by rw [← Category.assoc, g.property, h.property]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

private def Higher.pre {x x' : C} (a : Higher l m x) (g : x' ⟶ x) : Higher l m x' :=
  ⟨a.y, g ≫ a.f, (Nat.add_le_add_right (leOfHom (l.map g)) m).trans a.high⟩

private def tgt (l : C ⥤ ℕ) (m : ℕ) (x : C) : Higher l m x ⥤ C where
  obj a := a.y
  map g := g.val

variable {R : Type 1} [CommRing R]

-- Form the filtered colimit before sheafification.
private def germsAt (l : C ⥤ ℕ) (m : ℕ) (x : C) : (Cᵒᵖ ⥤ (ModuleCat.{1} R)) ⥤ (ModuleCat.{1} R) :=
  (Functor.whiskeringLeft _ _ (ModuleCat.{1} R)).obj (tgt l m x).op ⋙ colim

private def incl (P : Cᵒᵖ ⥤ (ModuleCat.{1} R)) {x : C} (a : Higher l m x) :
    P.obj (op a.y) ⟶ (germsAt l m x).obj P :=
  colimit.ι ((tgt l m x).op ⋙ P) (op a)

private theorem incl_ext (P : Cᵒᵖ ⥤ (ModuleCat.{1} R)) {x : C} {Y : (ModuleCat.{1} R)}
    {f g : (germsAt l m x).obj P ⟶ Y}
    (h : ∀ a : Higher l m x, incl P a ≫ f = incl P a ≫ g) : f = g :=
  colimit.hom_ext (fun i ↦ h i.unop)

@[reassoc]
private theorem incl_w (P : Cᵒᵖ ⥤ (ModuleCat.{1} R)) {x : C} (a b : Higher l m x)
    (f : a.y ⟶ b.y) (hf : a.f ≫ f = b.f) :
    P.map f.op ≫ incl P a = incl P b :=
  colimit.w ((tgt l m x).op ⋙ P) (Quiver.Hom.op (show a ⟶ b from ⟨f,hf⟩))

@[reassoc]
private theorem incl_map {P Q : Cᵒᵖ ⥤ (ModuleCat.{1} R)} (u : P ⟶ Q) {x : C} (a : Higher l m x) :
    incl P a ≫ (germsAt l m x).map u = u.app (op a.y) ≫ incl Q a :=
  ι_colimMap (Functor.whiskerLeft (tgt l m x).op u) (op a)

private def restrict (l : C ⥤ ℕ) (m : ℕ) (P : Cᵒᵖ ⥤ (ModuleCat.{1} R)) {x x' : C} (g : x' ⟶ x) :
    (germsAt l m x).obj P ⟶ (germsAt l m x').obj P :=
  colimit.desc ((tgt l m x).op ⋙ P)
    { pt := (germsAt l m x').obj P
      ι := { app := fun a ↦ incl P (a.unop.pre g)
             naturality := by
               intro a b f
               erw [Functor.const_obj_map, Category.comp_id]
               exact incl_w P (b.unop.pre g) (a.unop.pre g) f.unop.val
                 ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) f.unop.property)) } }

@[reassoc]
private theorem incl_restrict (P : Cᵒᵖ ⥤ (ModuleCat.{1} R)) {x x' : C} (a : Higher l m x) (g : x' ⟶ x) :
    incl P a ≫ restrict l m P g = incl P (a.pre g) :=
  colimit.ι_desc _ _

private def germs (l : C ⥤ ℕ) (m : ℕ) : (Cᵒᵖ ⥤ (ModuleCat.{1} R)) ⥤ (Cᵒᵖ ⥤ (ModuleCat.{1} R)) where
  obj P := {
    obj x := (germsAt l m x.unop).obj P
    map g := restrict l m P g.unop
    map_id x := by
      apply incl_ext
      intro a
      rw [incl_restrict, Category.comp_id]
      have e := incl_w P (a.pre (𝟙 _)) a (𝟙 _) (by simp only [Higher.pre, Category.id_comp, Category.comp_id])
      erw [op_id, P.map_id, Category.id_comp] at e
      exact e
    map_comp g h := by
      apply incl_ext
      intro a
      erw [incl_restrict, incl_restrict_assoc, incl_restrict]
      have e := incl_w P (a.pre (g ≫ h).unop) ((a.pre g.unop).pre h.unop) (𝟙 _) (by
        simp only [Higher.pre, unop_comp, Category.assoc, Category.comp_id])
      erw [op_id, P.map_id, Category.id_comp] at e
      exact e }
  map u := {
    app x := (germsAt l m x.unop).map u
    naturality := by
      intro x y g
      apply incl_ext
      intro a
      erw [incl_restrict_assoc, incl_map, incl_map_assoc, incl_restrict]
      rfl }
  map_id P := NatTrans.ext (funext fun x ↦ (germsAt l m x.unop).map_id P)
  map_comp u v := NatTrans.ext (funext fun x ↦ (germsAt l m x.unop).map_comp u v)

private def toValue (l : C ⥤ ℕ) (m : ℕ) (P : Cᵒᵖ ⥤ (ModuleCat.{1} R)) (x : C) :
    (germsAt l m x).obj P ⟶ P.obj (op x) :=
  colimit.desc ((tgt l m x).op ⋙ P)
    { pt := P.obj (op x)
      ι := { app := fun a ↦ P.map a.unop.f.op
             naturality := by
               intro a b f
               erw [Functor.const_obj_map, Category.comp_id]
               exact (P.map_comp _ _).symm.trans (congrArg P.map
                 (congrArg Quiver.Hom.op f.unop.property)) } }

@[reassoc]
private theorem incl_toValue (P : Cᵒᵖ ⥤ (ModuleCat.{1} R)) {x : C} (a : Higher l m x) :
    incl P a ≫ toValue l m P x = P.map a.f.op :=
  colimit.ι_desc _ _

private def restrictNat (l : C ⥤ ℕ) (m : ℕ) : germs (R := R) l m ⟶ 𝟭 _ where
  app P := {
    app x := toValue l m P x.unop
    naturality := by
      intro x y g
      apply incl_ext
      intro a
      change incl P a ≫ restrict l m P g.unop ≫ toValue l m P y.unop =
        incl P a ≫ toValue l m P x.unop ≫ P.map g
      erw [incl_restrict_assoc, incl_toValue, incl_toValue_assoc]
      exact P.map_comp a.f.op g }
  naturality P Q u := by
    apply NatTrans.ext
    funext x
    apply incl_ext
    intro a
    change incl P a ≫ (germsAt l m x.unop).map u ≫ toValue l m Q x.unop =
      incl P a ≫ toValue l m P x.unop ≫ u.app x
    rw [incl_map_assoc, incl_toValue, incl_toValue_assoc, u.naturality]

private theorem leftExact (l : C ⥤ ℕ) (m : ℕ) [∀ x, IsCofiltered (Higher l m x)] :
    PreservesFiniteLimits (germs (R := R) l m) := by
  apply preservesFiniteLimits_of_evaluation
  intro x
  have : IsCofiltered (Higher l m x.unop) := inferInstance
  have : AB5OfSize.{0,1} (ModuleCat.{1} R) := AB5OfSize_of_univLE.{0, 1, 1, 1} _
  exact inferInstanceAs (PreservesFiniteLimits
    ((Functor.whiskeringLeft _ _ (ModuleCat.{1} R)).obj (tgt l m x.unop).op ⋙ colim))

variable (l m) (J : GrothendieckTopology C)

private def shiftSheaf : Sheaf J (ModuleCat.{1} R) ⥤ Sheaf J (ModuleCat.{1} R) :=
  sheafToPresheaf J _ ⋙ germs l m ⋙ presheafToSheaf J _

private def epsilon : shiftSheaf (R := R) l m J ⟶ 𝟭 _ where
  app F := InducedCategory.homMk (sheafifyLift J ((restrictNat l m).app F.obj) F.property)
  naturality F G f := by
    apply InducedCategory.hom_ext
    exact (sheafifyMap_sheafifyLift J ((germs l m).map f.hom)
      ((restrictNat l m).app G.obj) G.property).trans
      ((congrArg (fun t ↦ sheafifyLift J t G.property) ((restrictNat l m).naturality f.hom)).trans
        (sheafifyLift_comp J _ F.property f.hom G.property))

/-- Every covering of the higher object can be pulled back using lifts that still
raise the factorial level by at least m. -/
def LiftsCovers : Prop :=
  ∀ (x : C) (a : Higher l m x) (s : Sieve a.y), s ∈ J a.y →
    ∀ t : Sieve x, (∀ {z : C} (g : z ⟶ x) (b : Higher l m z)
      (p : b.y ⟶ a.y), s p → b.f ≫ p = g ≫ a.f → t g) → t ∈ J x

variable [∀ x, IsCofiltered (Higher l m x)]

private theorem germs_surjective (hc : LiftsCovers l m J)
    {P Q : Cᵒᵖ ⥤ ModuleCat.{1} R} (u : P ⟶ Q) [Presheaf.IsLocallySurjective J u] :
    Presheaf.IsLocallySurjective J ((germs l m).map u) := by
  constructor
  intro x y
  have : PreservesFilteredColimitsOfSize.{0,1} (forget (ModuleCat.{1} R)) :=
    preservesFilteredColimitsOfSize_of_univLE.{1, 1} _
  obtain ⟨a, v, hv⟩ := Concrete.colimit_exists_rep ((tgt l m x).op ⋙ Q) y
  change Q.obj (op a.unop.y) at v
  change incl Q a.unop v = y at hv
  apply hc x a.unop (Presheaf.imageSieve u v) (Presheaf.imageSieve_mem J u v)
  intro z g b p hp he
  obtain ⟨w, hw⟩ := hp
  refine ⟨incl P b w, ?_⟩
  rw [← hv]
  change ((germsAt l m z).map u) (incl P b w) = restrict l m Q g (incl Q a.unop v)
  rw [← ModuleCat.comp_apply, incl_map, ModuleCat.comp_apply, hw]
  exact congrArg (fun q : Q.obj (op a.unop.y) ⟶ (germsAt l m z).obj Q ↦ q v)
    ((incl_w Q b (a.unop.pre g) p he).trans (incl_restrict Q a.unop g).symm)

private theorem shift_exact (hc : LiftsCovers l m J) :
    PreservesFiniteLimits (shiftSheaf (R := R) l m J) ∧
      PreservesFiniteColimits (shiftSheaf (R := R) l m J) := by
  have := leftExact (R := R) l m
  have hl : PreservesFiniteLimits (shiftSheaf (R := R) l m J) := by
    dsimp only [shiftSheaf]
    infer_instance
  have : (shiftSheaf (R := R) l m J).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ hl
  have : (shiftSheaf (R := R) l m J).PreservesEpimorphisms := by
    constructor
    intro P Q u hu
    have hs := (Sheaf.isLocallySurjective_iff_epi' _ u).mpr hu
    rw [← Sheaf.isLocallySurjective_iff_epi']
    exact (Presheaf.isLocallySurjective_presheafToSheaf_map_iff J _).mpr
      (germs_surjective l m J hc u.hom)
  have : (shiftSheaf (R := R) l m J).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact ⟨hl, Functor.preservesFiniteColimits_of_preservesHomology _⟩

section Sections
attribute [local instance] ModuleCat.hasLimitsOfShape
variable {D : Type 1} [Category.{0} D] (u : D ⥤ C)
  [∀ x, IsCofiltered (Higher (u ⋙ l) m x)]

private def liftAt (P : Cᵒᵖ ⥤ ModuleCat.{1} R) {x : D} (a : Higher (u ⋙ l) m x) :
    limit (u.op ⋙ P) ⟶ (germsAt l m (u.obj x)).obj P :=
  limit.π (u.op ⋙ P) (op a.y) ≫ incl P (l := l) (m := m) ⟨u.obj a.y, u.map a.f, a.high⟩

private theorem liftAt_eq_of_hom (P : Cᵒᵖ ⥤ ModuleCat.{1} R) {x : D}
    {a b : Higher (u ⋙ l) m x} (f : a ⟶ b) :
    liftAt l m u P a = liftAt l m u P b := by
  let a' : Higher l m (u.obj x) := ⟨u.obj a.y, u.map a.f, a.high⟩
  let b' : Higher l m (u.obj x) := ⟨u.obj b.y, u.map b.f, b.high⟩
  have h := incl_w P a' b' (u.map f.val)
    ((u.map_comp _ _).symm.trans (congrArg u.map f.property))
  exact (congrArg (· ≫ incl P a') (limit.w (u.op ⋙ P) f.val.op).symm).trans
    ((Category.assoc _ _ _).trans (congrArg (limit.π (u.op ⋙ P) (op b.y) ≫ ·) h))

private theorem liftAt_eq (P : Cᵒᵖ ⥤ ModuleCat.{1} R) {x : D} (a b : Higher (u ⋙ l) m x) :
    liftAt l m u P a = liftAt l m u P b := by
  obtain ⟨d, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs a b
  exact (liftAt_eq_of_hom l m u P f).symm.trans (liftAt_eq_of_hom l m u P g)

private def someHigher (x : D) : Higher (u ⋙ l) m x := (IsCofiltered.nonempty (C := Higher (u ⋙ l) m x)).some

private def liftSections (P : Cᵒᵖ ⥤ ModuleCat.{1} R) :
    limit (u.op ⋙ P) ⟶ limit (u.op ⋙ (germs l m).obj P) :=
  limit.lift (u.op ⋙ (germs l m).obj P) {
    pt := limit (u.op ⋙ P)
    π := {
      app x := liftAt l m u P (someHigher l m u x.unop)
      naturality := by
        intro x y g
        let a := someHigher l m u x.unop
        let a' : Higher l m (u.obj x.unop) := ⟨u.obj a.y, u.map a.f, a.high⟩
        change 𝟙 _ ≫ liftAt l m u P (someHigher l m u y.unop) =
          (limit.π (u.op ⋙ P) (op a.y) ≫ incl P a') ≫ restrict l m P (u.map g.unop)
        rw [Category.id_comp, Category.assoc, incl_restrict, liftAt_eq l m u P _ (a.pre g.unop)]
        dsimp only [liftAt, Higher.pre]
        rw [u.map_comp] } }

private theorem liftSections_π (P : Cᵒᵖ ⥤ ModuleCat.{1} R) (x : Dᵒᵖ) :
    liftSections l m u P ≫ limit.π (u.op ⋙ (germs l m).obj P) x =
      liftAt l m u P (someHigher l m u x.unop) := by unfold liftSections; exact limit.lift_π _ _

private def sections : Sheaf J (ModuleCat.{1} R) ⥤ ModuleCat.{1} R :=
  sheafToPresheaf J _ ⋙ (Functor.whiskeringLeft _ _ _).obj u.op ⋙ lim

private def germSection :
    sections (R := R) J u ⟶ shiftSheaf l m J ⋙ sections J u where
  app F := liftSections l m u F.obj ≫ limMap (Functor.whiskerLeft u.op
    (toSheafify J ((germs l m).obj F.obj)))
  naturality := by
    intro F G f
    let t := (Functor.whiskeringLeft _ _ (ModuleCat.{1} R)).obj u.op ⋙ lim
    have hn : t.map f.hom ≫ liftSections l m u G.obj =
        liftSections l m u F.obj ≫ t.map ((germs l m).map f.hom) := by
      apply limit.hom_ext
      intro x
      dsimp only [t, Functor.comp_map, lim_map, Functor.whiskeringLeft_obj_map]
      erw [Category.assoc, liftSections_π, Category.assoc, limMap_π, ← Category.assoc (liftSections l m u F.obj), liftSections_π]
      dsimp only [liftAt]
      erw [limMap_π_assoc, Category.assoc, incl_map]
      rfl
    have eq := congrArg t.map (toSheafify_naturality J ((germs l m).map f.hom))
    rw [Functor.map_comp, Functor.map_comp] at eq
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.map (toSheafify J _)) hn).trans
      ((Category.assoc _ _ _).trans ((congrArg (liftSections l m u F.obj ≫ ·) eq).trans
        (Category.assoc _ _ _).symm)))

private theorem germSection_split (F : Sheaf J (ModuleCat.{1} R)) :
    (germSection l m J u).app F ≫ (sections J u).map ((epsilon l m J).app F) = 𝟙 _ := by
  let t := (Functor.whiskeringLeft _ _ (ModuleCat.{1} R)).obj u.op ⋙ lim
  have he := congrArg t.map
    (toSheafify_sheafifyLift J ((restrictNat l m).app F.obj) F.property)
  rw [Functor.map_comp] at he
  refine (Category.assoc _ _ _).trans ((congrArg (liftSections l m u F.obj ≫ ·) he).trans ?_)
  apply limit.hom_ext
  intro x
  let a := someHigher l m u x.unop
  dsimp only [t, Functor.comp_map, lim_map, Functor.whiskeringLeft_obj_map]
  erw [Category.assoc, limMap_π, ← Category.assoc, liftSections_π, Category.id_comp]
  dsimp only [liftAt, Functor.whiskerLeft_app, restrictNat]
  erw [Category.assoc, incl_toValue]
  exact limit.w (u.op ⋙ F.obj) a.f.op

private theorem epsilon_zero (K : Sheaf J (ModuleCat.{1} R))
    (h : ∀ x (a : Higher l m x), K.obj.map a.f.op = 0) :
    (epsilon l m J).app K = 0 := by
  have hz : (restrictNat l m).app K.obj = 0 := by
    apply NatTrans.ext
    funext x
    apply incl_ext
    intro a
    change incl K.obj a ≫ toValue l m K.obj _ = incl K.obj a ≫ 0
    rw [incl_toValue, h, comp_zero]
  apply InducedCategory.hom_ext
  apply sheafify_hom_ext J _ _ K.property
  change toSheafify J _ ≫ sheafifyLift J ((restrictNat l m).app K.obj) K.property =
    toSheafify J _ ≫ 0
  rw [toSheafify_sheafifyLift, hz, comp_zero]

private theorem sections_additive : (sections (R := R) J u).Additive := by
  constructor
  intro F G s t
  apply limit.hom_ext
  intro i
  dsimp only [sections, Functor.comp_map, Functor.whiskeringLeft_obj_map, lim_map]
  erw [limMap_π, Preadditive.add_comp, limMap_π, limMap_π]
  exact Preadditive.comp_add _ _ _ _ _ _

/-- A uniform bound on the transitions in an epimorphism's kernel suffices for
invertibility on the complex of restricted sections of a common resolution. -/
theorem quasiIso_sections (hc : LiftsCovers l m J)
    (I : Resolutions (Sheaf J (ModuleCat.{1} R))) {X Y : Sheaf J (ModuleCat.{1} R)}
    (f : X ⟶ Y) [Epi f] (hz : ∀ x (a : Higher l m x), (kernel f).obj.map a.f.op = 0)
    (G : Sheaf J (ModuleCat.{1} R) ⥤ ModuleCat.{1} R) [G.PreservesZeroMorphisms]
    (hG : G = sheafToPresheaf J _ ⋙ (Functor.whiskeringLeft _ _ _).obj u.op ⋙ lim) :
    QuasiIso ((G.mapHomologicalComplex (.up ℕ)).map (I.I.map f)) := by
  subst G
  obtain ⟨hl, hr⟩ := shift_exact (R := R) l m J hc
  have : (shiftSheaf (R := R) l m J).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ hl
  have := sections_additive (R := R) J u
  exact resolution_quasi I (shiftSheaf l m J) (epsilon l m J) f (epsilon_zero l m J _ hz) (sections J u)
    (germSection l m J u) (germSection_split l m J u)

end Sections

end Masullo.ADIII.LevelShift

/-! ### Higher neighbourhoods in the deformation site -/

namespace Masullo.ADIII.DeformationShift
open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry LevelShift

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {X : (smoothBSchemes H).FullSubcategory}

def level (X : (smoothBSchemes H).FullSubcategory) : DeformationSiteObj M X ⥤ ℕ where
  obj x := x.chart.r.val
  map f := homOfLE f.chartHom.levelLE

private def whole (ch : DeformationChart X) : DeformationSiteObj M X :=
  ⟨ch, MorphismProperty.Over.mk ⊤ (𝟙 _) inferInstance⟩

private def wholeMap {a b : DeformationChart X} (f : a ⟶ b) : whole M a ⟶ whole M b :=
  ⟨f, deformationChartSchemeMap M f, (Category.comp_id _).trans (Category.id_comp _).symm⟩

private theorem map_id (a : DeformationChart X) :
    deformationChartSchemeMap M (𝟙 a) = 𝟙 _ := by
  have h := DeformationSiteHom.comm (𝟙 (whole M a))
  exact (Category.id_comp _).symm.trans (h.symm.trans (Category.id_comp _))

private theorem map_comp {a b d : DeformationChart X} (f : a ⟶ b) (g : b ⟶ d) :
    deformationChartSchemeMap M (f ≫ g) =
      deformationChartSchemeMap M f ≫ deformationChartSchemeMap M g := by
  have h := (wholeMap M f ≫ wholeMap M g).comm
  exact (Category.id_comp _).symm.trans (h.symm.trans (Category.comp_id _))

@[reducible] private def raise (m : ℕ) (ch : DeformationChart X) : DeformationChart X :=
  { ch with r := ⟨ch.r.val + m, Nat.add_pos_left ch.r.property _⟩ }

private def raiseHom (m : ℕ) (ch : DeformationChart X) : ch ⟶ raise m ch :=
  ⟨𝟙 ch.Y, fun _ h ↦ h, 𝟙 ch.a, Nat.le_add_right _ _⟩

private theorem raise_factor {a b : DeformationChart X} (f : a ⟶ b)
    (m : ℕ) (h : a.r.val + m ≤ b.r.val) :
    ∃ q : raise m a ⟶ b, raiseHom m a ≫ q = f := by
  refine ⟨⟨f.y, f.genMap, f.θ, h⟩, ?_⟩
  exact DeformationChartHom.ext (Category.id_comp f.y) (Category.comp_id f.θ)

variable {M} {m : ℕ} {x : DeformationSiteObj M X}

-- The chart of a lift of this kind admits a unique comparison to every other
-- lifted chart. This property survives refining the étale part of the lift.
private def Good (a : Higher (level M X) m x) : Prop :=
  ∀ b : Higher (level M X) m x, ∃! q : a.y.chart ⟶ b.y.chart, a.f.chartHom ≫ q = b.f.chartHom

private theorem start (m : ℕ) (x : DeformationSiteObj M X) :
    ∃ a : Higher (level M X) m x, Good a := by
  let c := raise m x.chart
  let i := raiseHom m x.chart
  let f : x ⟶ whole M c := ⟨i, x.etale.hom ≫ deformationChartSchemeMap M i, Category.comp_id _⟩
  refine ⟨⟨whole M c, f, le_rfl⟩, fun b ↦ ?_⟩
  obtain ⟨q, hq⟩ := raise_factor b.f.chartHom m b.high
  refine ⟨q, hq, fun q' hq' ↦ ?_⟩
  have h : i ≫ q' = i ≫ q := hq'.trans hq.symm
  apply DeformationChartHom.ext
  · exact (Category.id_comp q'.y).symm.trans
      ((congrArg (fun k ↦ k.y) h).trans (Category.id_comp q.y))
  · exact (Category.comp_id q'.θ).symm.trans
      ((congrArg (fun k ↦ k.θ) h).trans (Category.comp_id q.θ))

-- Pull an arbitrary higher neighbourhood back to the chosen chart.
private theorem refine_pair {a : Higher (level M X) m x} (ha : Good a)
    (b : Higher (level M X) m x) :
    ∃ d : Higher (level M X) m x, Good d ∧ Nonempty (d ⟶ a) ∧ Nonempty (d ⟶ b) := by
  obtain ⟨q, hq, _⟩ := ha b
  let p := a.y.etale.hom ≫ deformationChartSchemeMap M q
  let u := pullback.fst p b.y.etale.hom
  let v := pullback.snd p b.y.etale.hom
  have hu : AlgebraicGeometry.Etale u :=
    inferInstanceAs (AlgebraicGeometry.Etale (pullback.fst p b.y.etale.hom))
  let W : (deformationChartScheme M a.y.chart).Etale :=
    MorphismProperty.Over.mk ⊤ (u ≫ a.y.etale.hom) inferInstance
  let z : DeformationSiteObj M X := ⟨a.y.chart, W⟩
  have hab : a.f.schemeHom ≫ p = b.f.schemeHom ≫ b.y.etale.hom := by
    dsimp only [p]
    rw [← Category.assoc, a.f.comm, b.f.comm, Category.assoc, ← map_comp, hq]
  let t := pullback.lift _ _ hab
  let f : x ⟶ z := ⟨a.f.chartHom, t, by
    change t ≫ u ≫ a.y.etale.hom = _
    rw [← Category.assoc, show t ≫ u = a.f.schemeHom from pullback.lift_fst _ _ hab, a.f.comm]⟩
  let g : z ⟶ a.y := ⟨𝟙 _, u, by
    rw [map_id]
    exact (Category.comp_id (u ≫ a.y.etale.hom)).symm⟩
  let k : z ⟶ b.y := ⟨q, v, by
    change v ≫ b.y.etale.hom = (u ≫ a.y.etale.hom) ≫ deformationChartSchemeMap M q
    rw [Category.assoc]
    exact pullback.condition.symm⟩
  refine ⟨⟨z, f, a.high⟩, ha, ⟨⟨g, ?_⟩⟩, ⟨⟨k, ?_⟩⟩⟩
  · exact DeformationSiteHom.ext (Category.comp_id _) (pullback.lift_fst _ _ hab)
  · exact DeformationSiteHom.ext hq (pullback.lift_snd _ _ hab)

-- Equalize the two scheme maps by base change along the étale diagonal.
private theorem etale_equalizer {W Y Z T : Scheme.{0}} (f : W ⟶ Y)
    (a b : Y ⟶ Z) (p : Z ⟶ T) [AlgebraicGeometry.Etale p]
    (h : a ≫ p = b ≫ p) (hf : f ≫ a = f ≫ b) :
    ∃ (D : Scheme.{0}) (u : D ⟶ Y) (_ : AlgebraicGeometry.Etale u) (g : W ⟶ D),
      g ≫ u = f ∧ u ≫ a = u ≫ b := by
  let t := pullback.lift a b h
  let d := pullback.diagonal p
  have hh : f ≫ t = (f ≫ a) ≫ d := by
    dsimp only [t, d]
    apply pullback.hom_ext <;> simp [hf]
  refine ⟨_, pullback.fst t d, inferInstance, pullback.lift _ _ hh, pullback.lift_fst _ _ hh, ?_⟩
  have h₁ := congrArg (· ≫ pullback.fst p p) (pullback.condition (f := t) (g := d))
  have h₂ := congrArg (· ≫ pullback.snd p p) (pullback.condition (f := t) (g := d))
  simp [t, d] at h₁ h₂
  exact h₁.trans h₂.symm

private theorem equalize {a b : Higher (level M X) m x} (ha : Good a) (f g : a ⟶ b) :
    ∃ (d : Higher (level M X) m x) (p : d ⟶ a), p ≫ f = p ≫ g := by
  have hq : f.val.chartHom = g.val.chartHom := (ha b).unique
    (congrArg (fun k ↦ k.chartHom) f.property) (congrArg (fun k ↦ k.chartHom) g.property)
  have hh : f.val.schemeHom ≫ b.y.etale.hom = g.val.schemeHom ≫ b.y.etale.hom := by
    rw [f.val.comm, g.val.comm, hq]
  have hf : a.f.schemeHom ≫ f.val.schemeHom = a.f.schemeHom ≫ g.val.schemeHom :=
    congrArg (fun k ↦ k.schemeHom) (f.property.trans g.property.symm)
  obtain ⟨D, u, hu, t, ht, he⟩ := etale_equalizer _ _ _ _ hh hf
  let W : (deformationChartScheme M a.y.chart).Etale :=
    MorphismProperty.Over.mk ⊤ (u ≫ a.y.etale.hom) inferInstance
  let z : DeformationSiteObj M X := ⟨a.y.chart, W⟩
  let h : x ⟶ z := ⟨a.f.chartHom, t, by
    change t ≫ u ≫ a.y.etale.hom = _
    rw [← Category.assoc, ht, a.f.comm]⟩
  let k : z ⟶ a.y := ⟨𝟙 _, u, by
    rw [map_id]
    exact (Category.comp_id (u ≫ a.y.etale.hom)).symm⟩
  refine ⟨⟨z, h, a.high⟩, ⟨k, DeformationSiteHom.ext (Category.comp_id _) ht⟩, ?_⟩
  exact Subtype.ext (DeformationSiteHom.ext (congrArg (k.chartHom ≫ ·) hq) he)

theorem cofiltered (m : ℕ) (x : DeformationSiteObj M X) :
    IsCofiltered (Higher (level M X) m x) where
  nonempty := ⟨(start m x).choose⟩
  cone_objs a b := by
    obtain ⟨z, hz⟩ := start m x
    obtain ⟨d, hd, _, ⟨p⟩⟩ := refine_pair hz a
    obtain ⟨e, _, ⟨q⟩, ⟨r⟩⟩ := refine_pair hd b
    exact ⟨e, q ≫ p, r, trivial⟩
  cone_maps a b f g := by
    obtain ⟨z, hz⟩ := start m x
    obtain ⟨d, hd, _, ⟨p⟩⟩ := refine_pair hz a
    obtain ⟨e, q, hq⟩ := equalize hd (p ≫ f) (p ≫ g)
    exact ⟨e, q ≫ p, by rw [Category.assoc, Category.assoc, hq]⟩

variable (M)
-- Pull back a fixed-chart arrow along any site arrow. The new object is
-- étale over the source chart via the first projection.
private theorem square {A T : DeformationSiteObj M X} (f : A ⟶ T)
    {W : (deformationChartScheme M T.chart).Etale}
    (g : DeformationSiteHom M ⟨T.chart, W⟩ T) (hi : g.chartHom = 𝟙 T.chart)
    (he : AlgebraicGeometry.Etale g.schemeHom) :
    ∃ (V : (deformationChartScheme M A.chart).Etale)
      (p : DeformationSiteHom M ⟨A.chart, V⟩ A)
      (q : DeformationSiteHom M ⟨A.chart, V⟩ ⟨T.chart, W⟩),
      p ≫ f = q ≫ g ∧ p.chartHom = 𝟙 A.chart ∧ AlgebraicGeometry.Etale p.schemeHom ∧
      IsPullback p.schemeHom q.schemeHom f.schemeHom g.schemeHom := by
  let u := pullback.fst f.schemeHom g.schemeHom
  let v := pullback.snd f.schemeHom g.schemeHom
  have hu : AlgebraicGeometry.Etale u :=
    inferInstanceAs (AlgebraicGeometry.Etale (pullback.fst f.schemeHom g.schemeHom))
  let V : (deformationChartScheme M A.chart).Etale :=
    MorphismProperty.Over.mk ⊤ (u ≫ A.etale.hom) inferInstance
  have hg : g.schemeHom ≫ T.etale.hom = W.hom := by
    rw [g.comm, hi, map_id]
    exact Category.comp_id W.hom
  have huv : u ≫ f.schemeHom = v ≫ g.schemeHom := pullback.condition
  let p : DeformationSiteHom M ⟨A.chart, V⟩ A :=
    ⟨𝟙 A.chart, u, by
      rw [map_id]
      exact (Category.comp_id (u ≫ A.etale.hom)).symm⟩
  let q : DeformationSiteHom M ⟨A.chart, V⟩ ⟨T.chart, W⟩ :=
    ⟨f.chartHom, v, by
      change v ≫ W.hom = (u ≫ A.etale.hom) ≫ deformationChartSchemeMap M f.chartHom
      rw [← hg, ← Category.assoc, ← huv, Category.assoc, f.comm, Category.assoc]⟩
  refine ⟨V, p, q, DeformationSiteHom.ext ?_ huv, rfl, hu, IsPullback.of_hasPullback _ _⟩
  change 𝟙 A.chart ≫ f.chartHom = f.chartHom ≫ g.chartHom
  rw [hi, Category.id_comp, Category.comp_id]

private theorem pullbackCover {A T : DeformationSiteObj M X} (s : Sieve T)
    (hs : ContainsDeformationCover M T s) (f : A ⟶ T) :
    ContainsDeformationCover M A (s.pullback f) := by
  intro x
  obtain ⟨W, g, hg, hi, he, y, hy⟩ := hs (f.schemeHom.base x)
  obtain ⟨V, p, q, h, hp, ep, H⟩ := square M f g hi he
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback H x y hy.symm
  refine ⟨V, p, ?_, hp, ep, z, hz⟩
  rw [Sieve.pullback_apply, h]
  exact s.downward_closed hg q

-- The fixed-chart covers already satisfy the Grothendieck topology axioms.
private theorem contains {x : DeformationSiteObj M X} {s : Sieve x}
    (hs : s ∈ deformationSiteTopology M X x) : ContainsDeformationCover M x s := by
  let K : GrothendieckTopology (DeformationSiteObj M X) := {
    sieves := fun o ↦ {s | ContainsDeformationCover M o s}
    top_mem' := by
      intro o i
      exact ⟨o.etale, 𝟙 o, trivial, rfl, inferInstanceAs (AlgebraicGeometry.Etale (𝟙 o.etale.left)), i, rfl⟩
    pullback_stable' := fun _ _ s f h ↦ pullbackCover M s h f
    transitive' := by
      intro o s hs t ht i
      obtain ⟨W, g, hg, hi, he, y, hy⟩ := hs i
      obtain ⟨V, f, hf, hj, hd, z, hz⟩ := ht hg y
      let u : (⟨o.chart, V⟩ : DeformationSiteObj M X) ⟶ ⟨o.chart, W⟩ := f
      let v : (⟨o.chart, W⟩ : DeformationSiteObj M X) ⟶ o := g
      refine ⟨V, u ≫ v, hf, ?_, ?_, z, ?_⟩
      · change f.chartHom ≫ g.chartHom = _
        rw [hi, hj, Category.id_comp]
      · exact inferInstanceAs (AlgebraicGeometry.Etale (f.schemeHom ≫ g.schemeHom))
      · exact (congrArg g.schemeHom.base hz).trans hy }
  exact (GrothendieckTopology.mem_sInf _ _).mp hs K (fun _ _ h ↦ h)

theorem lifts (m : ℕ) (X : (smoothBSchemes H).FullSubcategory) :
    LiftsCovers (level M X) m (deformationSiteTopology M X) := by
  intro x a s hs t ht
  apply (GrothendieckTopology.mem_sInf _ _).mpr
  intro J hJ
  apply hJ
  intro i
  obtain ⟨W, g, hg, hi, he, y, hy⟩ := contains M hs (a.f.schemeHom.base i)
  obtain ⟨V, p, q, h, hp, ep, H⟩ := square M a.f g hi he
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback H i y hy.symm
  exact ⟨V, p, ht p ⟨⟨a.y.chart, W⟩, q, a.high⟩ g hg h.symm, hp, ep, z, hz⟩

local notation "S" => PowerSeries (𝓞 H)
/-! ### Torsion on charts and their étale neighbourhoods -/

private theorem chart_smooth {X : (smoothBSchemes H).FullSubcategory} (ch : DeformationChart X) :
    letI : Algebra (𝓞 H) ch.Y.left.unop :=
      (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    Algebra.Smooth (𝓞 H) ch.Y.left.unop := by
  let f := Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)
  let : Algebra (𝓞 H) ch.Y.left.unop := f.unop.hom.toAlgebra
  have hX : AlgebraicGeometry.Smooth X.obj.hom := X.property
  have hY : AlgebraicGeometry.Etale ch.Y.hom := ch.Y.prop
  have hY' : AlgebraicGeometry.Smooth ch.Y.hom := SmoothOfRelativeDimension.smooth 0 ch.Y.hom
  have hsm : AlgebraicGeometry.Smooth (ch.Y.hom ≫ X.obj.hom) :=
    MorphismProperty.comp_mem @AlgebraicGeometry.Smooth _ _ hY' hX
  have hsm' : AlgebraicGeometry.Smooth (Spec.map f.unop) := by
    have h : Spec.map f.unop = ch.Y.hom ≫ X.obj.hom :=
      Scheme.Spec.map_preimage (ch.Y.hom ≫ X.obj.hom)
    rw [h]
    exact hsm
  rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)] at hsm'
  exact RingHom.smooth_algebraMap.mp hsm'

private theorem chart_presentation_surjective {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) :
    letI : Algebra (𝓞 H) ch.Y.left.unop :=
      (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    Function.Surjective (presentationMap H (fun p : Fin (ch.a.len + 1) × ch.U ↦ p.2.val)) := by
  let : Algebra (𝓞 H) ch.Y.left.unop :=
    (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  let u : Fin (ch.a.len + 1) × ch.U → ch.Y.left.unop := fun p ↦ p.2.val
  have hr : Set.range u = (ch.U : Set ch.Y.left.unop) := by
    ext z
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2.property, fun hz ↦ ⟨(0, ⟨z, hz⟩), rfl⟩⟩
  have hgen : Algebra.adjoin (𝓞 H) (Set.range u) = ⊤ := hr ▸ ch.gen
  intro y
  have hy : y ∈ (⊤ : Subalgebra (𝓞 H) ch.Y.left.unop) := trivial
  rw [← hgen, Algebra.adjoin_range_eq_range_aeval] at hy
  obtain ⟨p, hp⟩ := hy
  refine ⟨MvPolynomial.map PowerSeries.C p, ?_⟩
  rw [← hp, presentationMap, MvPolynomial.eval₂Hom_map_hom]
  simp only [MvPolynomial.coe_eval₂Hom]
  have hc : ((algebraMap (𝓞 H) ch.Y.left.unop).comp PowerSeries.constantCoeff).comp
      (PowerSeries.C (R := 𝓞 H)) = algebraMap (𝓞 H) ch.Y.left.unop := by
    ext b
    simp only [RingHom.comp_apply, PowerSeries.constantCoeff_C]
  rw [hc]
  rfl

private theorem for_choice {α : Type} {P Q : α → Prop} (h : ∃ a, P a)
    (hs : ∀ a, P a → Q a) : Q h.choose := hs _ h.choose_spec

private theorem equiv_zero {A B : Type} [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
    (e : A ≃ₐ[S] B) {z : A} (hz : z = 0) : e z = 0 := (congrArg e hz).trans (map_zero e)

-- The chart map for the change of level alone is the quotient transition.
private theorem raise_kills (m : ℕ) (ch : DeformationChart X)
    (z : deformationChartRing M (raise m ch)) (hz : (PowerSeries.X ^ m : S) • z = 0) :
    deformationChartRingHom M (raiseHom m ch) z = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, one_smul] at hz
    rw [hz, map_zero]
  let : Algebra (𝓞 H) ch.Y.left.unop :=
    (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  rw [deformationChartRingHom_def]
  refine for_choice (Q := fun ψ : deformationChartRing M (raise m ch) →ₐ[S]
    deformationChartRing M ch ↦ ψ z = 0) _ ?_
  rintro ψ ⟨ρ, hρ, hd, hval, _, hquot⟩
  have hloc : IsLocalization.map _ _ hd =
      RingHom.id (Localization (allDenoms M (Fin (ch.a.len + 1) × ch.U))) := by
    apply IsLocalization.ringHom_ext (allDenoms M (Fin (ch.a.len + 1) × ch.U))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, IsLocalization.map_eq, RingHom.id_apply]
    have hφ : (fun p : Fin (ch.a.len + 1) × ch.U ↦
        ((raiseHom m ch).θ.toOrderHom p.1,
          ⟨(raiseHom m ch).y.left.unop.hom p.2.val,
            (raiseHom m ch).genMap p.2.val p.2.property⟩)) = id := by
      funext i
      exact Prod.ext rfl (Subtype.ext rfl)
    rw [hφ]
    exact congrArg (algebraMap _ _) (MvPolynomial.rename_id_apply p)
  have hρid (x : adamsEnvelope M (deformationChartKer ch)) : ρ x = x :=
    Subtype.ext (by simpa only [hloc, RingHom.id_apply] using hval x)
  let e := deformationChartRingEquiv M (raise m ch)
  have hv : (PowerSeries.X ^ m : S) • e.symm z = 0 := by
    exact (e.symm.map_smul' _ _).symm.trans ((congrArg e.symm hz).trans (map_zero e.symm.toRingEquiv))
  have ht := finiteQuot_hTorsion_transition_zero M (chart_smooth ch)
    (fun p : Fin (ch.a.len + 1) × ch.U ↦ p.2.val) (chart_presentation_surjective ch)
    m ch.r.val hm ch.r.property (e.symm z) hv
  rw [hquot]
  exact equiv_zero (deformationChartRingEquiv M ch) (z := (Ideal.quotientMapₐ _ ρ hρ) (e.symm z)) (by
    refine Eq.trans ?_ ht
    generalize e.symm z = w
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective w
    exact congrArg (Ideal.Quotient.mk _) (hρid v))

private theorem chart_kills {a b : DeformationChart X} (f : a ⟶ b)
    (m : ℕ) (h : a.r.val + m ≤ b.r.val)
    (z : deformationChartRing M b) (hz : (PowerSeries.X ^ m : S) • z = 0) :
    deformationChartRingHom M f z = 0 := by
  obtain ⟨q, rfl⟩ := raise_factor f m h
  let j {u v : DeformationChart X} (g : u ⟶ v) :
      CommRingCat.of (deformationChartRing M v) ⟶ CommRingCat.of (deformationChartRing M u) :=
    CommRingCat.ofHom (deformationChartRingHom M g).toRingHom
  have he : j (raiseHom m a ≫ q) = j q ≫ j (raiseHom m a) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    exact map_comp M _ _
  have hv : (PowerSeries.X ^ m : S) • deformationChartRingHom M q z = 0 := by
    rw [← map_smul, hz, map_zero]
  exact (congrArg (fun k ↦ k.hom z) he).trans (raise_kills M m a _ hv)

-- The equational criterion for flatness expresses any r-torsion element of B
-- as a sum of multiples of r-torsion elements of A.
private theorem flat_kills {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (i : A →+* B) (hi : i.Flat) (j : B →+* C) (r : A)
    (hk : ∀ a, r * a = 0 → j (i a) = 0) (z : B) (hz : i r * z = 0) : j z = 0 := by
  let : Algebra A B := i.toAlgebra
  have : Module.Flat A B := hi
  obtain ⟨n, a, y, ha, hy⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit ↦ r) (x := fun _ ↦ z) (by simpa only [Fintype.sum_unique] using
      (show r • z = 0 from hz))
  dsimp only at ha
  rw [ha (), map_sum]
  apply Finset.sum_eq_zero
  intro k _
  have h : r * a () k = 0 := by simpa only [Fintype.sum_unique] using hy k
  change j (i (a () k) * y k) = 0
  rw [map_mul, hk _ h, zero_mul]

private theorem flat_germ (T : Scheme.{0}) [IsAffine T] (x : T) :
    (T.presheaf.germ ⊤ x trivial).hom.Flat := by
  let p : (⊤ : T.Opens) := ⟨x, trivial⟩
  let : Algebra Γ(T, ⊤) (T.presheaf.stalk p.val) := TopCat.Presheaf.algebra_section_stalk T.presheaf p
  have hl := (isAffineOpen_top T).isLocalization_stalk p
  exact RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat (T.presheaf.stalk p.val) ((isAffineOpen_top T).primeIdealOf p).asIdeal.primeCompl)

private theorem flat_to_stalk {T Y : Scheme.{0}} [IsAffine T] (q : Y ⟶ T)
    [AlgebraicGeometry.Flat q] (y : Y) :
    (q.appTop ≫ Y.presheaf.germ ⊤ y trivial).hom.Flat := by
  have h : T.presheaf.germ ⊤ (q y) trivial ≫ q.stalkMap y = q.appTop ≫ Y.presheaf.germ ⊤ y trivial :=
    q.germ_stalkMap ⊤ y trivial
  rw [← h]
  exact (flat_germ T (q y)).comp (AlgebraicGeometry.Flat.stalkMap q y)

private theorem kills_sections {A : CommRingCat.{0}} {X Y : Scheme.{0}} (f : X ⟶ Y)
    (q : Y ⟶ Spec A) [AlgebraicGeometry.Flat q] (r : A)
    (hk : ∀ a, r * a = 0 → f.appTop.hom (q.appTop.hom ((Scheme.ΓSpecIso A).inv.hom a)) = 0)
    (z : Γ(Y, ⊤)) (hz : q.appTop.hom ((Scheme.ΓSpecIso A).inv.hom r) * z = 0) :
    f.appTop.hom z = 0 := by
  apply TopCat.Presheaf.section_ext X.sheaf
  intro x _
  let u := (Y.presheaf.germ ⊤ (f x) trivial).hom
  let v := (X.presheaf.germ ⊤ x trivial).hom
  have he (w : Γ(Y, ⊤)) : (f.stalkMap x).hom (u w) = v (f.appTop.hom w) :=
    f.germ_stalkMap_apply ⊤ x trivial w
  change v (f.appTop.hom z) = v 0
  rw [map_zero, ← he]
  let i := (Scheme.ΓSpecIso A).inv.hom
  have hi : i.Flat := RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  refine flat_kills _ (hi.comp (flat_to_stalk q (f x))) _ r ?_ (u z) ?_
  · intro a ha
    exact (he _).trans ((congrArg v (hk a ha)).trans (map_zero v))
  · exact (map_mul u _ _).symm.trans ((congrArg u hz).trans (map_zero u))

private theorem sections_killed {x y : DeformationSiteObj M X} (f : x ⟶ y)
    (m : ℕ) (h : x.chart.r.val + m ≤ y.chart.r.val) (z : Γ(y.etale.left, ⊤))
    (hz : deformationObjAlgMap M y (PowerSeries.X ^ m) * z = 0) :
    f.schemeHom.appTop.hom z = 0 := by
  let R (ch : DeformationChart X) := CommRingCat.of (deformationChartRing M ch)
  let j : R y.chart ⟶ R x.chart := CommRingCat.ofHom
    (deformationChartRingHom M f.chartHom).toRingHom
  let i (ch : DeformationChart X) := (Scheme.ΓSpecIso (R ch)).inv
  have hi : i y.chart ≫ (deformationChartSchemeMap M f.chartHom).appTop = j ≫ i x.chart :=
    (Scheme.ΓSpecIso_inv_naturality j).symm
  have hc : y.etale.hom.appTop ≫ f.schemeHom.appTop =
      (deformationChartSchemeMap M f.chartHom).appTop ≫ x.etale.hom.appTop := by
    simpa only [Scheme.Hom.comp_appTop] using congrArg (fun k ↦ k.appTop) f.comm
  have he : i y.chart ≫ y.etale.hom.appTop ≫ f.schemeHom.appTop =
      j ≫ i x.chart ≫ x.etale.hom.appTop := by
    exact (congrArg (i y.chart ≫ ·) hc).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ x.etale.hom.appTop) hi).trans (Category.assoc _ _ _)))
  have hflat : AlgebraicGeometry.Flat y.etale.hom := by
    have : AlgebraicGeometry.Etale y.etale.hom := y.etale.prop
    infer_instance
  refine @kills_sections (R y.chart) x.etale.left y.etale.left f.schemeHom y.etale.hom hflat
    (algebraMap S (deformationChartRing M y.chart) (PowerSeries.X ^ m)) ?_ z hz
  intro a ha
  have hj : j.hom a = 0 := chart_kills M f.chartHom m h a ((Algebra.smul_def _ _).trans ha)
  exact (congrArg (fun k ↦ k.hom a) he).trans
    ((congrArg (i x.chart ≫ x.etale.hom.appTop).hom hj).trans (map_zero _))

private theorem sheaf_killed {x y : DeformationSiteObj M X} (f : x ⟶ y)
    (m : ℕ) (h : x.chart.r.val + m ≤ y.chart.r.val)
    (z : (deformationStructureSheaf M X).obj.obj (op y))
    (hz : ULift.up (PowerSeries.X ^ m : S) • z = 0) :
    (deformationStructureSheaf M X).obj.map f.op z = 0 := by
  let e := deformationStructureSheaf_obj_iso M y
  have hz' : ULift.up (PowerSeries.X ^ m : S) • e.hom z = 0 := by
    rw [← map_smul, hz, map_zero]
  apply (ConcreteCategory.bijective_of_isIso (deformationStructureSheaf_obj_iso M x).hom).injective
  rw [map_zero]
  apply ULift.ext
  rw [deformationStructureSheaf_map_apply]
  exact sections_killed M f m h _ (congrArg ULift.down hz')

private theorem epi_image {C : Type*} [Category* C] [Abelian C] {a b : Arrow C}
    (sq : a ⟶ b) (h : Epi sq.left) : Epi (image.map sq) :=
  epi_of_epi_fac (image.factor_map sq)

private theorem epi_fromZero (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    Epi (hPowerSubsheafFromZero M X m) := by
  rw [hPowerSubsheafFromZero_def]
  refine epi_image _ ?_
  exact inferInstanceAs (Epi (𝟙 (deformationStructureSheaf M X)))

-- Use the embedding of the kernel in the structure sheaf to test restriction.
private theorem kernel_killed (m : ℕ) (x : DeformationSiteObj M X)
    (a : Higher (level M X) m x) :
    (kernel (hPowerSubsheafFromZero M X m)).obj.map a.f.op = 0 := by
  let O := deformationStructureSheaf M X
  let s (n : ℕ) := (ULift.up (PowerSeries.X ^ n : S)) • 𝟙 O
  let i (n : ℕ) : hPowerSubsheaf M X n ⟶ O := image.ι (s n)
  let f := hPowerSubsheafFromZero M X m
  have hi : f ≫ i m = i 0 ≫ s m := by
    dsimp only [f]
    rw [hPowerSubsheafFromZero_def]
    exact Limits.image.map_ι _
  let j := kernel.ι f ≫ i 0
  have hj : j ≫ s m = 0 := by
    rw [show j = kernel.ι f ≫ i 0 from rfl, Category.assoc, ← hi, ← Category.assoc,
      kernel.condition, zero_comp]
  have : Mono (i 0) := inferInstanceAs (Mono (image.ι (s 0)))
  have : Mono j := inferInstanceAs (Mono (kernel.ι f ≫ i 0))
  have : Mono (j.hom.app (op x)) :=
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op x)).map_mono j
  apply (cancel_mono (j.hom.app (op x))).mp
  rw [zero_comp, j.hom.naturality]
  ext u
  apply sheaf_killed M a.f m a.high
  exact congrArg (fun k ↦ k.hom.app (op a.y) u) hj

private theorem restricted_cofiltered (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) (m : ℕ) :
    ∀ x, IsCofiltered (Higher (deformationRestrictFunctor M X U ⋙ level M X) m x) := by
  have he : deformationRestrictFunctor M X U ⋙ level M X = level M (etaleSmoothBSubscheme X U) := by
    refine CategoryTheory.Functor.ext (fun x ↦ congrArg (fun r ↦ r.val) (deformationRestrictFunctor_level M X U x)) ?_
    intros
    apply Subsingleton.elim
  rw [he]
  exact cofiltered m

/-- The map to the image of multiplication by h^m becomes a quasi-isomorphism
on sections of the common resolution over every étale object. -/
public theorem quasiIso_fromZero_sections (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) (m : ℕ)
    (I : Resolutions (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))))
    (G : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) ⥤
      ModuleCat.{1} (ULift.{1} S)) [G.PreservesZeroMorphisms]
    (hG : G = sheafToPresheaf (deformationSiteTopology M X) _ ⋙
      (Functor.whiskeringLeft _ _ _).obj (deformationRestrictFunctor M X U).op ⋙ lim) :
    QuasiIso ((G.mapHomologicalComplex (.up ℕ)).map (I.I.map (hPowerSubsheafFromZero M X m))) := by
  have := epi_fromZero M X m
  have : ∀ x, IsCofiltered (Higher (level M X) m x) := cofiltered m
  have := restricted_cofiltered M X U m
  exact LevelShift.quasiIso_sections (level M X) m _ (deformationRestrictFunctor M X U)
    (lifts M m X) I _ (kernel_killed M m) G hG

end Masullo.ADIII.DeformationShift
