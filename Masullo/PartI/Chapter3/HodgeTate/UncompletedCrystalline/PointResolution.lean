module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PointSections
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Elements
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PointResolution_Imports

/-! # Compatible values of a resolution and point cochains

Resolve the coefficient diagram once, independently of the test functor.
The complex obtained by taking point cochains at each representable
is another resolution. Its terms are products of coinduced modules.
Resolving the factors separately proves that those terms are acyclic
for compatible values over any category of elements.

The map between the resolutions therefore remains a quasi-isomorphism
on compatible values. Evaluating each family at identity arrows identifies
the source with the given point cochains, naturally in the test functor.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.PointResolution

open CategoryTheory Limits Opposite AlgebraicTopology HomologicalComplex
open scoped Simplicial
attribute [local instance] ModuleCat.hasLimitsOfSize AffineCris.cochainSigns
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
local notation "M" => (ModuleCat ℤ : Type 2)
local notation "S" => (ModuleCat ℤ : Type 1)
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
variable {T : Type 1} [Category.{0} T]

section Values
variable (P : T ⥤ Type)

/-- Compatible values in a module diagram on all points of a test functor. -/
@[expose] public def values : (T ⥤ M) ⥤ M :=
  (Functor.whiskeringLeft _ _ _).obj (Functor.Elements.π P) ⋙ lim

instance values_limits : PreservesLimitsOfSize.{0,0} (values P) :=
  inferInstanceAs (PreservesLimitsOfSize.{0,0}
    ((Functor.whiskeringLeft _ _ M).obj (Functor.Elements.π P) ⋙ lim))

/-- Evaluation of a compatible family. -/
@[expose] public def ev (I : T ⥤ M) (t : T) (p : P.obj t) :
    (values P).obj I ⟶ I.obj t := limit.π _ (P.elementsMk t p)

private theorem ev_map {I J : T ⥤ M} (a : I ⟶ J) (t : T) (p : P.obj t) :
    (values P).map a ≫ ev P J t p = ev P I t p ≫ a.app t :=
  limMap_π (Functor.whiskerLeft (Functor.Elements.π P) a) _

/-- Values respect restriction of points. -/
public theorem ev_res (I : T ⥤ M) {t s : T} (f : t ⟶ s) (p : P.obj t) :
    ev P I t p ≫ I.map f = ev P I s (P.map f p) :=
  limit.w (Functor.Elements.π P ⋙ I)
    (show P.elementsMk t p ⟶ P.elementsMk s (P.map f p) from ⟨f,rfl⟩)

/-- All evaluations together determine a section. -/
public theorem ext (I : T ⥤ M) {x y : (values P).obj I}
    (h : ∀ t p, ev P I t p x = ev P I t p y) : x = y :=
  Concrete.limit_ext (Functor.Elements.π P ⋙ I) x y (fun t => h t.obj t.val)

/-- Construct a section from a compatible family. -/
public theorem assemble (I : T ⥤ M) (z : ∀ t, P.obj t → I.obj t)
    (h : ∀ {t s} (f : t ⟶ s) p, I.map f (z t p) = z s (P.map f p)) :
    ∃ x : (values P).obj I, ∀ t p, ev P I t p x = z t p := by
  let D := Functor.Elements.π P ⋙ I
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget M) (limit.isLimit D))
  let y : (D ⋙ forget M).sections := ⟨fun a => z a.obj a.val, fun {a b} f =>
    (h f.hom a.val).trans (congrArg (z b.obj) f.map_val)⟩
  exact ⟨e.symm y, fun t p => congrFun (congrArg Subtype.val (e.apply_symm_apply y))
    (P.elementsMk t p)⟩

/-- Pull back values along a map of test functors. -/
@[expose] public def pull {Q : T ⥤ Type} (a : Q ⟶ P) : values P ⟶ values Q where
  app I := limit.pre (Functor.Elements.π P ⋙ I) a.mapElements
  naturality I J f := by
    apply limit.hom_ext
    intro t
    erw [Category.assoc, limit.pre_π, limMap_π, Category.assoc, limMap_π, limit.pre_π_assoc]
    rfl

/-- Evaluate a pullback at the image point. -/
public theorem pull_ev {Q : T ⥤ Type} (a : Q ⟶ P) (I : T ⥤ M) (t : T) (p : Q.obj t) :
    (pull P a).app I ≫ ev Q I t p = ev P I t (a.app t p) :=
  limit.pre_π _ _ _

end Values

section Coinduced
variable {K : Type 1} (a : K → T)

/-- Products of right adjoints to the evaluation functors. -/
private def co (V : K → M) : T ⥤ M where
  obj t := ModuleCat.of ℤ (∀ k, (t ⟶ a k) → V k)
  map f := ModuleCat.ofHom
    { toFun := fun z k g => z k (f ≫ g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun z => funext fun k => funext fun g =>
    congrArg (z k) (Category.id_comp g))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun z => funext fun k => funext fun g =>
    congrArg (z k) (Category.assoc _ _ g))

variable {V W Z : K → M}

private def intHom {X Y : M} (f : X →+ Y) : X ⟶ Y := ModuleCat.ofHom
  { toFun := f
    map_add' := map_add f
    map_smul' := fun n x => by simpa using map_intCast_smul f ℤ ℤ n x }

private def coMap (f : ∀ k, V k ⟶ W k) : co a V ⟶ co a W where
  app _ := intHom
    { toFun := fun z k p => f k (z k p)
      map_zero' := funext fun k => funext fun _ => map_zero (f k).hom
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _ }
  naturality _ _ _ := rfl

private theorem co_zero (f : ∀ k, V k ⟶ W k) (g : ∀ k, W k ⟶ Z k)
    (h : ∀ k, f k ≫ g k = 0) : coMap a f ≫ coMap a g = 0 :=
  NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun z =>
    funext fun k => funext fun p => ConcreteCategory.congr_hom (h k) (z k p)))

private def atId (k : K) : (co a V).obj (a k) ⟶ V k := intHom
  { toFun := fun z => z k (𝟙 _)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

private theorem co_injective (h : ∀ k, Injective (V k)) : Injective (co a V) where
  factors {F G} u v hv := by
    let t (k) : F.obj (a k) ⟶ V k := u.app _ ≫ atId a k
    have hm (k) : Mono (v.app (a k)) := (NatTrans.mono_iff_mono_app v).mp hv _
    let l (k) := Injective.factorThru (t k) (v.app (a k))
    let w : G ⟶ co a V := {
      app s := intHom
        { toFun := fun z k p => l k (G.map p z)
          map_zero' := funext fun k => funext fun p => map_zero (G.map p ≫ l k).hom
          map_add' := fun _ _ => funext fun k => funext fun p => map_add (G.map p ≫ l k).hom _ _ }
      naturality s t f := ModuleCat.hom_ext (LinearMap.ext fun z =>
        funext fun k => funext fun p => congrArg (l k) (ConcreteCategory.congr_hom
          (G.map_comp f p).symm z)) }
    refine ⟨w, NatTrans.ext (funext fun s => ModuleCat.hom_ext
      (LinearMap.ext fun z => funext fun k => funext fun p => ?_))⟩
    change l k (G.map p (v.app s z)) = u.app s z k p
    rw [← ConcreteCategory.comp_apply (g := G.map p), ← v.naturality, ConcreteCategory.comp_apply]
    have e := ConcreteCategory.congr_hom (Injective.comp_factorThru (t k) (v.app (a k))) (F.map p z)
    refine e.trans ?_
    change u.app _ (F.map p z) k (𝟙 _) = _
    rw [← ConcreteCategory.comp_apply, u.naturality, ConcreteCategory.comp_apply]
    exact congrArg (u.app s z k) (Category.comp_id p)

private theorem co_exact (f : ∀ k, V k ⟶ W k) (g : ∀ k, W k ⟶ Z k)
    (h : ∀ k, f k ≫ g k = 0) (he : ∀ k, (ShortComplex.mk _ _ (h k)).Exact) :
    (ShortComplex.mk _ _ (co_zero a f g h)).Exact := by
  let D := ShortComplex.mk _ _ (co_zero a f g h)
  apply D.exact_iff_isZero_homology.mpr
  apply (Functor.isZero_iff _).mpr
  intro t
  let E := (evaluation _ M).obj t
  apply IsZero.of_iso _ (D.mapHomologyIso E).symm
  apply (D.map E).exact_iff_isZero_homology.mp
  apply (ShortComplex.moduleCat_exact_iff_ker_sub_range _).mpr
  intro x hx
  have key (k) (p : t ⟶ a k) : g k (x k p) = 0 := congrFun (congrFun hx k) p
  choose y hy using fun k p =>
    (ShortComplex.moduleCat_exact_iff_ker_sub_range _).mp (he k) (key k p)
  exact ⟨y, funext fun k => funext fun p => hy k p⟩

private theorem co_values_exact (P : T ⥤ Type)
    (f : ∀ k, V k ⟶ W k) (g : ∀ k, W k ⟶ Z k)
    (h : ∀ k, f k ≫ g k = 0) (he : ∀ k, (ShortComplex.mk _ _ (h k)).Exact) :
    ((ShortComplex.mk _ _ (co_zero a f g h)).map (values P)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff_ker_sub_range _).mpr
  intro x hx
  change (values P).map (coMap a g) x = 0 at hx
  let r (k) (p : P.obj (a k)) := ev P (co a W) (a k) p x k (𝟙 _)
  have key (k) (p : P.obj (a k)) : g k (r k p) = 0 := by
    have h' := ConcreteCategory.congr_hom (ev_map P (coMap a g) (a k) p).symm x
    rw [ConcreteCategory.comp_apply (g := ev _ _ _ _), hx, map_zero] at h'
    exact congrFun (congrFun h' k) (𝟙 _)
  choose y hy using fun k p =>
    (ShortComplex.moduleCat_exact_iff_ker_sub_range _).mp (he k) (key k p)
  let z (t) (p : P.obj t) : (co a V).obj t := fun k u => y k (P.map u p)
  have hz {t s} (u : t ⟶ s) (p : P.obj t) :
      (co a V).map u (z t p) = z s (P.map u p) := by
    refine funext fun k => funext fun v => ?_
    exact congrArg (y k) (ConcreteCategory.congr_hom (P.map_comp u v) p)
  obtain ⟨w,hw⟩ := assemble P (co a V) z hz
  refine ⟨w, ext P _ ?_⟩
  intro t p
  change ev P _ _ _ ((values P).map (coMap a f) w) = _
  rw [← ConcreteCategory.comp_apply, ev_map, ConcreteCategory.comp_apply, hw]
  refine funext fun k => funext fun u => (hy k (P.map u p)).trans ?_
  dsimp only [r]
  rw [← ev_res, ConcreteCategory.comp_apply]
  exact congrArg (ev P (co a W) t p x k) (Category.comp_id u)

/-- Resolve each factor by injectives. Evaluating a cocycle at the identity
gives a primitive for each factor and each point. Pull these primitives
back along all arrows to obtain a compatible primitive. -/
private theorem co_acyclic [EnoughInjectives (T ⥤ M)] (P : T ⥤ Type)
    (V : K → M) (p : ℕ) : IsZero (((values P).rightDerived (p+1)).obj (co a V)) := by
  have : AB5 (ModuleCat.{1} ℤ) := ⟨fun J _ _ => HasExactColimitsOfShape.domain_of_functor J
    (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})⟩
  have : IsGrothendieckAbelian.{1} (ModuleCat.{1} ℤ) := {}
  let I (k : K) := injectiveResolution (V k)
  let U (n : ℕ) (k : K) := (I k).cocomplex.X n
  let d (n : ℕ) (k : K) : U n k ⟶ U (n+1) k := (I k).cocomplex.d n (n+1)
  let t (k : K) : V k ⟶ U 0 k := (I k).ι.f 0
  have w (n : ℕ) (k : K) : d n k ≫ d (n+1) k = 0 := (I k).cocomplex.d_comp_d _ _ _
  let R := CochainComplex.of (fun n => co a (U n)) (fun n => coMap a (d n))
    (fun n => co_zero a _ _ (w n))
  have hd (n : ℕ) : R.d n (n+1) = coMap a (d n) :=
    CochainComplex.of_d (fun n => co a (U n)) (fun n => coMap a (d n)) n
  have h₀ (k : K) : t k ≫ d 0 k = 0 := (I k).ι_f_zero_comp_complex_d
  let m := (CochainComplex.fromSingle₀Equiv R (co a V)).symm
    ⟨coMap a t, by rw [hd]; exact co_zero a _ _ h₀⟩
  have hm : m.f 0 = coMap a t := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have hq : QuasiIso m := by
    constructor
    rintro (_|n)
    · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨co_exact a _ _ h₀ (fun k => (I k).exact₀), ?_⟩
        · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by simp [hm]) (by simp [hd])
        · change Mono (coMap a t)
          refine (NatTrans.mono_iff_mono_app _).mpr fun s =>
            (ModuleCat.mono_iff_injective _).mpr ?_
          intro x y h
          exact funext fun k => funext fun u =>
            (ModuleCat.mono_iff_injective ((I k).ι.f 0)).mp inferInstance
              (congrFun (congrFun h k) u)
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)]
      rw [exactAt_iff' R n (n+1) (n+2) (by simp) (by simp)]
      simp only [sc', shortComplexFunctor', hd]
      exact co_exact a _ _ (w n) fun k => (I k).exact_succ n
  let J : InjectiveResolution (co a V) := {
    cocomplex := R
    ι := m
    injective n := co_injective a (fun k => (I k).injective n) }
  refine IsZero.of_iso ?_ (J.isoRightDerivedObj (values P) (p+1))
  erw [← exactAt_iff_isZero_homology, exactAt_iff' _ p (p+1) (p+2) (by simp) (by simp)]
  change ((R.sc' p (p+1) (p+2)).map (values P)).Exact
  simp only [sc', shortComplexFunctor', hd]
  exact co_values_exact a P _ _ (w p) fun k => (I k).exact_succ p
end Coinduced

section Bar
variable (F : T ⥤ S)
local notation "coef" => (F ⋙ CochainComplex.single₀ S)
local notation "D" => (HomologicalComplex.X (termDiagrams coef) 0)
local notation "Y" => (Functor.rightOp (coyoneda (C := T)))
local notation "row" => (pointBicomplex coef ⋙ HomologicalComplex.eval _ upN 0)
local notation "emb" => ComplexShape.embeddingUpNat

private def bar : CochainComplex (T ⥤ M) ℕ where
  X n := (Y ⋙ row) ⋙ HomologicalComplex.eval _ upN n
  d i j := Functor.whiskerLeft (Y ⋙ row) (HomologicalComplex.dNatTrans _ _ i j)
  shape i j h := NatTrans.ext (funext fun t => ((Y ⋙ row).obj t).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun t => ((Y ⋙ row).obj t).d_comp_d i j k)

private def family : PointFamily coef Y coef where
  map _ _ p := (coef).map p
  map_arrow _ _ _ g x := ((coef).map_comp x g).symm
  map_index g _ x := ((coef).map_comp g x).symm

private def aug : (CochainComplex.single₀ _).obj (D ⋙ liftModules) ⟶ bar F :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨{ app t := (family F).cochain t 0
       naturality t s g := by
         refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => funext fun p => ?_)
         exact ConcreteCategory.congr_hom ((D).map_comp g p).symm x.down },
     NatTrans.ext (funext fun t => (family F).cochain_d t 0)⟩

private def singleStage (t : T) : SequentialPoints.Stages (coyoneda.obj (op t)) where
  X _ := t
  u _ := 𝟙 _
  inj _ _ f g h := (Category.id_comp f).symm.trans (h.trans (Category.id_comp g))
  step _ := 𝟙 _
  fac _ := Category.id_comp _
  covers _ p := ⟨0,p,Category.id_comp _⟩

/-- Contract the augmented complex at a representable by the constant
sequence of stages with its identity point. -/
private theorem aug_weak : QuasiIso (aug F) := by
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro t
  let E := (evaluation T M).obj t
  let e := (HomologicalComplex.singleMapHomologicalComplex E upN 0).app (D ⋙ liftModules)
  have h : e.inv ≫ (E.mapHomologicalComplex upN).map (aug F) =
      (family F).edge t 0 := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    change e.inv.f 0 ≫ ((aug F).f 0).app t = ((family F).edge t 0).f 0
    dsimp only [aug]
    rw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero,
      PointFamily.edge_f]
    exact (Category.id_comp _)
  change QuasiIso ((E.mapHomologicalComplex upN).map (aug F))
  erw [← quasiIso_iff_comp_left e.inv, h]
  refine (singleStage t).quasiIso D ((family F).edge t 0) (fun _ x => x)
    (fun _ => Function.surjective_id) (fun _ _ h => h 0) ?_ ?_
  · intro x hx
    refine ⟨x 0, fun n => ?_⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : (D).map (𝟙 t) (x (n+1)) = x n := hx n
      rw [(D).map_id] at h
      exact ih.trans h.symm
  · intro x n
    rw [PointFamily.edge_f]
    exact ConcreteCategory.congr_hom ((D).map_id t) x.down

private def cells (n : ℕ) :
    (bar F).X n ≅ co (fun σ : ComposableArrows T n => σ.obj 0)
      (fun σ => liftModules.obj ((D).obj (σ.obj (Fin.last n)))) :=
  NatIso.ofComponents (fun _ =>
    { hom := intHom {
        toFun := fun x σ p => ULift.up (x σ p)
        map_add' := fun _ _ => rfl
        map_zero' := rfl }
      inv := intHom {
        toFun := fun x σ p => (x σ p).down
        map_add' := fun _ _ => rfl
        map_zero' := rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)

private theorem enough : EnoughInjectives (T ⥤ M) := by
  have : AB5 (ModuleCat.{1} ℤ) := ⟨fun J _ _ => HasExactColimitsOfShape.domain_of_functor J
    (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})⟩
  have : IsGrothendieckAbelian.{1} (ModuleCat.{1} ℤ) := {}
  let e := equivSmallModel.{1} Tᵒᵖ
  have : IsGrothendieckAbelian.{1} ((SmallModel.{1} Tᵒᵖ)ᵒᵖ ⥤ M) :=
    IsGrothendieckAbelian.of_equivalence (sheafBotEquivalence (C := SmallModel.{1} Tᵒᵖ) M)
  have : IsGrothendieckAbelian.{1} (T ⥤ M) :=
    IsGrothendieckAbelian.of_equivalence (e.rightOp.congrLeft (E := M)).symm
  infer_instance

attribute [local instance] enough

private theorem bar_acyclic (P : T ⥤ Type) (n : ℤ) (p : ℕ) (hp : 0 < p) :
    IsZero (((values P).rightDerived p).obj (((bar F).extend emb).X n)) := by
  rcases lt_or_ge n 0 with hn|hn
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have := (CochainComplex.isZero_of_isStrictlyGE ((bar F).extend emb) 0 _ hn).injective
    exact Functor.isZero_rightDerived_obj_injective_succ _ _ _
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact IsZero.of_iso (co_acyclic _ P _ m) (((values P).rightDerived (m+1)).mapIso
    ((bar F).extendXIso emb rfl ≪≫ cells F q))

variable (I : InjectiveResolution (F ⋙ liftModules))

private theorem ext_inj (n : ℤ) : Injective ((I.cocomplex.extend emb).X n) := by
  rcases lt_or_ge n 0 with hn|hn
  · exact (CochainComplex.isZero_of_isStrictlyGE (I.cocomplex.extend emb) 0 _ hn).injective
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le hn
  exact Injective.of_iso (I.cocomplex.extendXIso emb rfl).symm (I.injective q)

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

/-- Choose the comparison once on the indexing category. Both complexes
have acyclic terms for every test functor. -/
private theorem comparison :
    ∃ u : bar F ⟶ I.cocomplex, ∀ P : T ⥤ Type,
      QuasiIso (((values P).mapHomologicalComplex upN).map u) := by
  let e : D ≅ F := Functor.isoWhiskerLeft F
    (HomologicalComplex.singleCompEvalIsoSelf _ upN 0) ≪≫ F.rightUnitor
  let i := (CochainComplex.single₀ _).map (Functor.whiskerRight e.hom liftModules) ≫ I.ι
  have (n : ℤ) := ext_inj F I n
  have : CochainComplex.IsKInjective (I.cocomplex.extend emb) :=
    CochainComplex.isKInjective_of_injective _ 0
  have : QuasiIso (extendMap (aug F) emb) := (quasiIso_extendMap_iff _ _).mpr (aug_weak F)
  obtain ⟨f,⟨h⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    (extendMap (aug F) emb) (extendMap i emb)).1
  have : QuasiIso (extendMap i emb) := by
    rw [quasiIso_extendMap_iff]
    dsimp only [i]
    infer_instance
  have : QuasiIso f := by
    rw [← quasiIso_iff_comp_left (extendMap (aug F) emb), ← isIso_Q_map_iff_quasiIso _,
      Q_map_eq_of_homotopy _ h]
    exact (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  let U := (emb).extendFunctor (T ⥤ M)
  refine ⟨U.preimage f, fun P => ?_⟩
  have he : extendMap (U.preimage f) emb = f := U.map_preimage _
  rw [← quasiIso_mapHomologicalComplex_map_extendMap_iff _ emb, he]
  apply Functor.quasiIso_mapHomologicalComplex_of_isZero_rightDerived _
    _ ⟨0,inferInstance⟩ ⟨0,inferInstance⟩ (bar_acyclic F P)
  rintro n (_|p) hp
  · exact (lt_irrefl _ hp).elim
  · exact Functor.isZero_rightDerived_obj_injective_succ _ _ _

variable (P : T ⥤ Type)

private def part (n : ℕ) : ((row).obj (op P)).X n ⟶ (values P).obj ((bar F).X n) :=
  limit.lift (Functor.Elements.π P ⋙ (bar F).X n) {
    pt := ((row).obj (op P)).X n
    π := {
      app p := ((row).map (coyonedaEquiv.symm p.val).op).f n
      naturality p q f := by
        erw [Functor.const_obj_map, Category.id_comp]
        change ((row).map (coyonedaEquiv.symm q.val).op).f n =
          ((row).map (coyonedaEquiv.symm p.val).op).f n ≫ ((row).map ((Y).map f.hom)).f n
        erw [← HomologicalComplex.comp_f, ← Functor.map_comp]
        have hp : coyonedaEquiv.symm q.val = ((Y).map f.hom).unop ≫ coyonedaEquiv.symm p.val := by
          rw [← f.map_val]
          exact coyonedaEquiv_symm_map _ _
        rw [hp]
        rfl } }

private theorem part_ev (n : ℕ) (t : T) (p : P.obj t) :
    part F P n ≫ ev P ((bar F).X n) t p =
      ((row).map (coyonedaEquiv.symm p).op).f n := limit.lift_π _ _

private def pack : (row).obj (op P) ⟶ ((values P).mapHomologicalComplex upN).obj (bar F) where
  f := part F P
  comm' n m _ := by
    apply limit.hom_ext
    intro p
    symm
    change _ ≫ ev P _ _ _ = (part F P n ≫ (values P).map ((bar F).d n m)) ≫
      ev P _ p.obj p.val
    erw [Category.assoc, Category.assoc, ev_map, ← Category.assoc (part F P n), part_ev, part_ev]
    exact (((row).map (coyonedaEquiv.symm p.val).op).comm n m).symm

/-- The inverse reads the compatible family at the first vertex of the
chain and the identity arrow of that vertex. -/
private theorem part_bij (n : ℕ) : Function.Bijective (part F P n) := by
  have he (x : PointCochain P D ⦋n⦌) (t : T) (p : P.obj t)
      (σ : ComposableArrows T n) (u : t ⟶ σ.obj 0) :
      ev P ((bar F).X n) t p (part F P n x) σ u = x σ (P.map u p) :=
    congrFun (congrFun (ConcreteCategory.congr_hom (part_ev F P n t p) x) σ) u
  constructor
  · intro x y e
    refine funext fun σ => funext fun p => ?_
    have h := (he x _ p σ (𝟙 _)).symm.trans ((congrArg
      (fun a => ev P ((bar F).X n) _ p a σ (𝟙 _)) e).trans (he y _ p σ (𝟙 _)))
    rw [P.map_id] at h
    exact h
  · intro y
    let x : PointCochain P D ⦋n⦌ := fun σ p => ev P ((bar F).X n) _ p y σ (𝟙 _)
    refine ⟨x, ext P _ ?_⟩
    intro t p
    refine funext fun σ => funext fun u => (he x t p σ u).trans ?_
    dsimp only [x]
    rw [← ev_res, ConcreteCategory.comp_apply]
    exact congrArg (ev P ((bar F).X n) t p y σ) (Category.comp_id u)

private theorem pack_iso : IsIso (pack F P) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (part_bij F P n)

public instance values_additive (p : T ⥤ Type) : (values p).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The diagram of compatible values of a single complex of module diagrams. -/
@[expose] public def diagram (K : CochainComplex (T ⥤ M) ℕ) :
    (T ⥤ Type)ᵒᵖ ⥤ CochainComplex M ℕ where
  obj x := ((values x.unop).mapHomologicalComplex upN).obj K
  map f := (NatTrans.mapHomologicalComplex (pull _ f.unop) upN).app K
  map_id x := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    apply limit.hom_ext
    intro p
    erw [limit.pre_π, Category.id_comp]
    rfl
  map_comp f g := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    apply limit.hom_ext
    intro p
    erw [limit.pre_π, Category.assoc, limit.pre_π, limit.pre_π]
    rfl

private def packed : row ⟶ diagram (bar F) where
  app p := pack F p.unop
  naturality p q f := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    apply limit.hom_ext
    intro t
    change (((row).map f).f n ≫ part F q.unop n) ≫ ev _ _ t.obj t.val =
      (part F p.unop n ≫ (pull _ f.unop).app _) ≫ ev _ _ t.obj t.val
    erw [Category.assoc, part_ev, Category.assoc, pull_ev, part_ev,
      ← HomologicalComplex.comp_f, ← Functor.map_comp]
    have e : coyonedaEquiv.symm t.val ≫ f.unop =
        coyonedaEquiv.symm (f.unop.app t.obj t.val) := by
      apply NatTrans.ext
      funext s
      exact ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom (f.unop.naturality x) _
    rw [← e]
    rfl

private def diagramMap {K L : CochainComplex (T ⥤ M) ℕ} (u : K ⟶ L) :
    diagram K ⟶ diagram L where
  app p := ((values p.unop).mapHomologicalComplex upN).map u
  naturality _ _ f := ((NatTrans.mapHomologicalComplex (pull _ f.unop) upN).naturality u).symm

open HomologicalComplex₂ Preadditive
section
variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
  (B : HomologicalComplex₂ V upN upN)

private theorem singleColumn (hz : ∀ p, p ≠ 0 → IsZero (B.X p)) :
    ∃ t : B.X 0 ⟶ B.total upN, IsIso t ∧
      ∀ n, t.f n = B.ιTotal upN 0 n n (Nat.zero_add n) := by
  let t : B.X 0 ⟶ B.total upN :=
    CochainComplex.ofHom (fun q => B.ιTotal upN 0 q q (Nat.zero_add q)) (fun q => by
      symm
      rw [total_d, comp_add, B.ι_D₁, B.ι_D₂,
        B.d₁_eq upN (show (upN).Rel 0 1 from rfl) q (q+1) (Nat.add_comm 1 q),
        B.d₂_eq upN 0 (show (upN).Rel q (q+1) from rfl) (q+1) (Nat.zero_add _),
        (hz 1 one_ne_zero).eq_of_tgt (B.d 0 1) 0, HomologicalComplex.zero_f, zero_comp,
        smul_zero, zero_add]
      exact one_smul ℤˣ _)
  have : IsIso t := by
    apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
    intro n
    let r (p q : ℕ) (h : p + q = n) : (B.X p).X q ⟶ (B.X 0).X n :=
      if hp : p = 0 then eqToHom (by rw [hp, show q = n by omega]) else 0
    change IsIso (B.ιTotal upN 0 n n (Nat.zero_add n))
    refine ⟨B.totalDesc r, ?_, ?_⟩
    · rw [ι_totalDesc]
      simp only [r, dite_true, eqToHom_refl]
    · apply total.hom_ext upN
      intro p q h
      rw [← Category.assoc, ι_totalDesc, Category.comp_id]
      by_cases hp : p = 0
      · subst p
        have : q = n := (Nat.zero_add q).symm.trans h
        subst q
        simp only [r, dite_true, eqToHom_refl, Category.id_comp]
      · exact ((HomologicalComplex.eval _ upN q).map_isZero (hz p hp)).eq_of_src _ _
  exact ⟨t, inferInstance, fun _ => rfl⟩
end

local notation "totalN" => HomologicalComplex₂.totalFunctor M upN upN upN

private theorem one_column : Nonempty (row ≅ pointBicomplex coef ⋙ totalN) := by
  let B := pointBicomplex coef
  have hz (p : (T ⥤ Type)ᵒᵖ) (n : ℕ) (hn : n ≠ 0) : IsZero ((B.obj p).X n) := by
    have h : IsZero ((termDiagrams coef).X n) :=
      (Functor.isZero_iff _).mpr fun t => HomologicalComplex.isZero_single_obj_X upN 0 (F.obj t) n hn
    exact (pointComplex p.unop).map_isZero h
  choose t ht he using fun p => singleColumn (B.obj p) (hz p)
  refine ⟨NatIso.ofComponents (fun p => @asIso _ _ _ _ (t p) (ht p)) ?_⟩
  intro p q f
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  change ((B.map f).f 0).f n ≫ (t q).f n =
    (t p).f n ≫ ((totalN).map (B.map f)).f n
  rw [he, he]
  exact (ιTotal_map _ _ (B.map f) upN 0 n n (Nat.zero_add n)).symm

/-- The point cochains with coefficients in degree zero map naturally to the
compatible values of any injective resolution. This is a quasi-isomorphism
at every test functor, with no restriction on the size of its category of
elements beyond the given universe bounds. -/
public theorem resolve :
    ∃ t : pointBicomplex coef ⋙ totalN ⟶ diagram I.cocomplex, ∀ p, QuasiIso (t.app p) := by
  obtain ⟨u,hu⟩ := comparison F I
  obtain ⟨e⟩ := one_column F
  refine ⟨e.inv ≫ packed F ≫ diagramMap u, fun p => ?_⟩
  have := pack_iso F p.unop
  exact quasiIso_comp _ _ (hφ := quasiIso_of_isIso (e.inv.app p)) (hφ' := quasiIso_comp _ _
    (hφ := quasiIso_of_isIso (pack F p.unop)) (hφ' := hu p.unop))

end Bar
end Masullo.Complete.UncompletedCrystalline.PointResolution
