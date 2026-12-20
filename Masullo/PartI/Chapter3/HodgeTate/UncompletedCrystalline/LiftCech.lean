module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PointSections
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.LiftCech_Imports

/-! # Resolving a bar by choices of lifts of its points

Over the first vertex of a fixed chain of test objects the new direction is
the Čech nerve of a surjection of sets. A choice of lift in this one fibre
contracts it. The augmentation itself is independent of that choice.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.LiftCech

open CategoryTheory Limits Opposite AlgebraicTopology HomologicalComplex₂
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns

local notation "SMod" => (ModuleCat ℤ : Type 1)
local notation "BMod" => (ModuleCat ℤ : Type 2)
local notation "upN" => ComplexShape.up ℕ
local notation "Bic" => HomologicalComplex₂ BMod upN upN
local notation "single" => CochainComplex.single₀ SMod
local notation "C" => CochainComplex BMod ℕ

variable {J T : Type 1} [Category.{0} J] [Category.{0} T]
  {L P : Jᵒᵖ ⥤ T ⥤ Type} (u : L ⟶ P)
local notation "pts(" j ")" => P.obj (op j)
local notation "src(" j ")" => L.obj (op j)

/-- A point on the base with a tuple of lifts. -/
public structure Tuple (j : J) (n : ℕ) (t : T) where
  base : (pts(j)).obj t
  lift : Fin (n+1) → (src(j)).obj t
  fac : ∀ i, (u.app (op j)).app t (lift i) = base

namespace Tuple
variable {u} {j k : J} {n m : ℕ} {t t' : T}

/-- Transport a tuple along a map of test objects. -/
@[expose] public def push (x : Tuple u j n t) (f : t ⟶ t') : Tuple u j n t' where
  base := (pts(j)).map f x.base
  lift i := (src(j)).map f (x.lift i)
  fac i := (ConcreteCategory.congr_hom ((u.app (op j)).naturality f) (x.lift i)).trans
    (congrArg ((pts(j)).map f) (x.fac i))

/-- Precompose all lifts in a tuple. -/
@[expose] public def pull (x : Tuple u j n t) (f : k ⟶ j) : Tuple u k n t where
  base := (P.map f.op).app t x.base
  lift i := (L.map f.op).app t (x.lift i)
  fac i := (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality f.op) t) (x.lift i)).trans
    (congrArg ((P.map f.op).app t) (x.fac i))

/-- Select the indicated lifts, allowing repetitions. -/
@[expose] public def select (x : Tuple u j n t) (v : Fin (m+1) → Fin (n+1)) : Tuple u j m t :=
  ⟨x.base, x.lift ∘ v, fun i => x.fac (v i)⟩

/-- Tuples agree if the base and every lift agree. -/
public theorem ext {x y : Tuple u j n t} (h : x.base = y.base)
    (e : ∀ i, x.lift i = y.lift i) : x = y := by
  cases x
  cases y
  cases h
  cases funext e
  rfl
end Tuple

/-- The presheaf of tuples on the test category. -/
@[expose] public def points (j : J) (n : ℕ) : T ⥤ Type where
  obj t := Tuple u j n t
  map f := ↾fun x => x.push f
  map_id t := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Tuple.ext ?_ (fun i => ?_)
    · exact ConcreteCategory.congr_hom ((pts(j)).map_id t) x.base
    · exact ConcreteCategory.congr_hom ((src(j)).map_id t) (x.lift i)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Tuple.ext ?_ (fun i => ?_)
    · exact ConcreteCategory.congr_hom ((pts(j)).map_comp f g) x.base
    · exact ConcreteCategory.congr_hom ((src(j)).map_comp f g) (x.lift i)

variable (F : T ⥤ SMod)
local notation "coeff" => HomologicalComplex.X (termDiagrams (F ⋙ single)) 0

/-- Relabel a tuple by a simplicial operator. -/
@[expose] public def relabel (j : J) {a b : SimplexCategory} (θ : a ⟶ b) :
    points u j b.len ⟶ points u j a.len where
  app _ := ↾fun x => (show Tuple _ _ _ _ from x).select θ.toOrderHom
  naturality _ _ _ := rfl

/-- Change the base of the lifted points. -/
@[expose] public def changeBase {j k : J} (f : j ⟶ k) (n : ℕ) : points u k n ⟶ points u j n where
  app t := ↾fun x => (show Tuple _ _ _ _ from x).pull f
  naturality t t' g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Tuple.ext
    · exact ConcreteCategory.congr_hom ((P.map f.op).naturality g) x.base
    · intro i
      exact ConcreteCategory.congr_hom ((L.map f.op).naturality g) (x.lift i)

/-- Point cochains in each simplicial degree. -/
@[expose] public def cells (j : J) : CosimplicialObject C where
  obj a := (pointComplex (points u j a.len)).obj coeff
  map θ := (pointComplexPullback (relabel u j θ)).app coeff
  map_id _ := HomologicalComplex.Hom.ext (funext fun _ => rfl)
  map_comp _ _ := HomologicalComplex.Hom.ext (funext fun _ => rfl)

/-- Change of base on the cosimplicial diagram. -/
@[expose] public def cellMap {j k : J} (f : j ⟶ k) : cells u F j ⟶ cells u F k where
  app a := (pointComplexPullback (changeBase u f a.len)).app coeff
  naturality _ _ _ := HomologicalComplex.Hom.ext (funext fun _ => rfl)

/-- The cosimplicial point cochains as a diagram in the base. -/
@[expose] public def cellDiagram : J ⥤ CosimplicialObject C where
  obj := cells u F
  map := cellMap u F
  map_id j := by
    refine NatTrans.ext (funext fun a => HomologicalComplex.Hom.ext (funext fun q =>
      ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => funext fun y => ?_)))
    refine congrArg (x σ) (Tuple.ext ?_ (fun i => ?_))
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (P.map_id _) _) y.base
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (L.map_id _) _) (y.lift i)
  map_comp f g := by
    refine NatTrans.ext (funext fun a => HomologicalComplex.Hom.ext (funext fun q =>
      ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => funext fun y => ?_)))
    refine congrArg (x σ) (Tuple.ext ?_ (fun i => ?_))
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (P.map_comp g.op f.op) _) y.base
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (L.map_comp g.op f.op) _) (y.lift i)

/-- Horizontal degree counts extra lifts. Vertical degree counts arrows of test objects. -/
@[expose] public def bicomplex : J ⥤ Bic := cellDiagram u F ⋙ alternatingCofaceMapComplex C

private def forget (j : J) : points u j 0 ⟶ pts(j) where
  app t := ↾fun x => x.base

local notation "bar" => (Functor.rightOp P ⋙ pointBicomplex (F ⋙ single))

private def toLifts (j : J) : (bar).obj j ⟶ (bicomplex u F).obj j :=
  CochainComplex.ofHom (fun
    | 0 => (pointComplexPullback (forget u j)).app coeff
    | _+1 => 0) (fun n => by
      cases n with
      | succ n => rw [comp_zero, zero_comp]
      | zero =>
        rw [comp_zero]
        change _ = _ ≫ ((alternatingCofaceMapComplex _).obj (cells u F j)).d 0 1
        erw [cofaceComplex_d_zero, Preadditive.comp_sub, eq_comm, sub_eq_zero]
        exact HomologicalComplex.Hom.ext (funext fun _ => rfl))

/-- The augmentation forgets all the choices. -/
public def augmentation : bar ⟶ bicomplex u F where
  app := toLifts u F
  naturality j k f := by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => exact HomologicalComplex.Hom.ext (funext fun _ => rfl)
    | succ n =>
      change _ ≫ (0 : _ ⟶ _) = (0 : _ ⟶ _) ≫ _
      rw [comp_zero, zero_comp]

section Exact

variable (j : J) (q : ℕ)
local notation "row" => HomologicalComplex.X (HomologicalComplex₂.flip (Functor.obj (bicomplex u F) j)) q
local notation "X(" n ")" => PointCochain (points u j n) (coeff) (SimplexCategory.mk q)

private theorem differential {n : ℕ} (x : X(n)) (σ : ComposableArrows T q)
    (y : Tuple u j (n+1) (σ.obj 0)) :
    (show X(n+1) from (row).d n (n+1) x) σ y =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • x σ (y.select i.succAbove) := by
  let E := cells u F j
  let ev : (E.obj ⦋n⦌ ⟶ E.obj ⦋n+1⦌) →+ (coeff).obj (σ.obj (Fin.last q)) :=
    { toFun := fun f => (show X(n+1) from f.f q x) σ y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have e : (AlternatingCofaceMapComplex.obj E).d n (n+1) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • E.δ i :=
    CochainComplex.of_d (fun k => E.obj ⦋k⦌) (AlternatingCofaceMapComplex.objD E) n
  refine (congrArg ev e).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul ev _ _

private def prepend (s : ∀ t, (pts(j)).obj t → (src(j)).obj t)
    (hs : ∀ t x, (u.app (op j)).app t (s t x) = x)
    {n : ℕ} {t : T} (x : Tuple u j n t) : Tuple u j (n+1) t where
  base := x.base
  lift := Fin.cons (s t x.base) x.lift
  fac := Fin.cases (hs t x.base) (fun i => by rw [Fin.cons_succ]; exact x.fac i)

private theorem prepend_succ (s : ∀ t, (pts(j)).obj t → (src(j)).obj t)
    (hs : ∀ t x, (u.app (op j)).app t (s t x) = x)
    {n : ℕ} {t : T} (y : Tuple u j (n+1) t) (i : Fin (n+2)) :
    (prepend u j s hs y).select i.succ.succAbove =
      prepend u j s hs (y.select i.succAbove) := by
  refine Tuple.ext ?_ ?_ <;> try rfl
  intro k
  change Fin.cons (α := fun _ => (src(j)).obj t) (s t y.base) y.lift (i.succ.succAbove k) =
    Fin.cons (α := fun _ => (src(j)).obj t) (s t y.base) (y.lift ∘ i.succAbove) k
  cases k using Fin.cases with
  | zero => rw [Fin.succ_succAbove_zero, Fin.cons_zero, Fin.cons_zero]
  | succ k => rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]; rfl

private theorem exact_succ (s : ∀ t, (pts(j)).obj t → (src(j)).obj t)
    (hs : ∀ t x, (u.app (op j)).app t (s t x) = x)
    {n : ℕ} (x : X(n+1)) (hx : (row).d (n+1) (n+2) x = 0) :
    ∃ z : X(n), (row).d n (n+1) z = x := by
  let z : X(n) := fun σ y => x σ (prepend u j s hs y)
  refine ⟨z, funext fun σ => funext fun y => ?_⟩
  let w := prepend u j s hs y
  have eq := (differential u F j q x σ w).symm.trans (congrFun (congrFun hx σ) w)
  rw [Fin.sum_univ_succ] at eq
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, mul_neg_one,
    neg_zsmul, Finset.sum_neg_distrib, ← sub_eq_add_neg] at eq
  have h₀ : w.select (0 : Fin (n+3)).succAbove = y :=
    Tuple.ext rfl (fun i => Fin.cons_succ (α := fun _ => (src(j)).obj (σ.obj 0)) (s _ y.base) y.lift i)
  refine (differential u F j q z σ y).trans ?_
  refine Eq.trans ?_ ((sub_eq_zero.mp eq).symm.trans (congrArg (x σ) h₀))
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun t => (-1 : ℤ) ^ i.val • x σ t) (prepend_succ u j s hs y i).symm

private theorem exact_zero (s : ∀ t, (pts(j)).obj t → (src(j)).obj t)
    (hs : ∀ t x, (u.app (op j)).app t (s t x) = x)
    (x : X(0)) (hx : (row).d 0 1 x = 0)
    (σ : ComposableArrows T q) (y : Tuple u j 0 (σ.obj 0)) :
    x σ ⟨y.base, fun _ => s _ y.base, fun _ => hs _ y.base⟩ = x σ y := by
  let w := prepend u j s hs y
  have eq := (differential u F j q x σ w).symm.trans (congrFun (congrFun hx σ) w)
  rw [Fin.sum_univ_two] at eq
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    ← sub_eq_add_neg] at eq
  have he : w.select (1 : Fin 2).succAbove =
      ⟨y.base, fun _ => s _ y.base, fun _ => hs _ y.base⟩ := by
    refine Tuple.ext ?_ ?_ <;> try rfl
    intro i
    have h : i = 0 := Fin.ext (by change i.val = 0; omega)
    subst i
    rfl
  have h₀ : w.select (0 : Fin 2).succAbove = y := Tuple.ext rfl (fun i => Fin.cons_succ (α := fun _ => (src(j)).obj (σ.obj 0)) (s _ y.base) y.lift i)
  exact (congrArg (x σ) he.symm).trans ((sub_eq_zero.mp eq).symm.trans (congrArg (x σ) h₀))

end Exact

/-- The point bar of coefficients in degree zero has just one column. -/
public theorem vanishing (P : T ⥤ Type) (n : ℕ) :
    IsZero (((pointBicomplex (F ⋙ single)).obj (op P)).X (n+1)) := by
  let K := termDiagrams (F ⋙ single)
  have hz : IsZero (K.X (n+1)) :=
    (Functor.isZero_iff _).mpr fun t => HomologicalComplex.isZero_single_obj_X upN 0 (F.obj t)
      (n+1) (Nat.succ_ne_zero _)
  exact (pointComplex P).map_isZero hz

private theorem row_exact (j : J) (hu : ∀ t, Function.Surjective ((u.app (op j)).app t)) (q : ℕ) :
    QuasiIso (((flipFunctor BMod upN upN).map ((augmentation u F).app j)).f q) := by
  choose s hs using fun t x => hu t x
  let K := ((bar).obj j).flip.X q
  let D := ((bicomplex u F).obj j).flip.X q
  let a : K ⟶ D := ((flipFunctor BMod upN upN).map ((augmentation u F).app j)).f q
  have hz (n : ℕ) : IsZero (K.X (n+1)) :=
    (HomologicalComplex.eval _ upN q).map_isZero (vanishing F (pts(j)) n)
  have ha (x : PointCochain (pts(j)) (coeff) ⦋q⦌) (σ : ComposableArrows T q)
      (y : Tuple u j 0 (σ.obj 0)) :
      (show PointCochain (points u j 0) (coeff) ⦋q⦌ from a.f 0 x) σ y = x σ y.base := rfl
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _
      (K.shape _ _ (by decide)) ((hz 0).eq_of_tgt (K.d 0 1) 0) (D.shape _ _ (by decide))]
    constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      let y : PointCochain (pts(j)) (coeff) ⦋q⦌ := fun σ z =>
        (show PointCochain (points u j 0) (coeff) ⦋q⦌ from x) σ
          ⟨z, fun _ => s _ z, fun _ => hs _ z⟩
      refine ⟨y, funext fun σ => funext fun z => ?_⟩
      exact (ha y σ z).trans (exact_zero u F j q s hs x hx σ z)
    · apply (ModuleCat.mono_iff_injective (a.f 0)).mpr
      intro x y e
      refine funext fun σ => funext fun z => ?_
      let w : Tuple u j 0 (σ.obj 0) := ⟨z, fun _ => s _ z, fun _ => hs _ z⟩
      exact (ha x σ w).symm.trans ((congrFun (congrFun e σ) w).trans (ha y σ w))
  | succ n =>
    apply (quasiIsoAt_iff_exactAt a (n+1) (ShortComplex.exact_of_isZero_X₂ _ (hz n))).mpr
    apply (HomologicalComplex.exactAt_iff' D n (n+1) (n+2) (by simp) (by simp)).mpr
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => exact_succ u F j q s hs x hx

/-- A pointwise surjection suffices for the augmentation to be a
quasi-isomorphism after totalization. -/
public theorem quasiIso_augmentation (j : J)
    (hu : ∀ t, Function.Surjective ((u.app (op j)).app t)) :
    QuasiIso (total.map ((augmentation u F).app j) upN) :=
  Masullo.ADII.Descent.quasiIso_totalMap_of_rows _ (row_exact u F j hu)

section Restriction

variable {S : Type 1} [Category.{0} S] (i : S ⥤ T)
  {R : Jᵒᵖ ⥤ S ⥤ Type} (w : R ⟶ P ⋙ (Functor.whiskeringLeft _ _ Type).obj i)

local notation "target" => (Functor.rightOp R ⋙ pointBicomplex (i ⋙ F ⋙ single))

private theorem tuple_unique (j : J) (s : S)
    (hi : Function.Bijective ((u.app (op j)).app (i.obj s)))
    {x y : Tuple u j 0 (i.obj s)} (h : x.base = y.base) : x = y :=
  Tuple.ext h fun a => hi.injective ((x.fac a).trans (h.trans (y.fac a).symm))

private def sectionAt
    (hi : ∀ j s, Function.Bijective ((u.app (op j)).app (i.obj s))) (j : J) :
    R.obj (op j) ⟶ i ⋙ points u j 0 where
  app s := ↾fun y => (⟨(w.app (op j)).app s y,
    fun _ => ((hi j s).surjective ((w.app (op j)).app s y)).choose,
    fun _ => ((hi j s).surjective ((w.app (op j)).app s y)).choose_spec⟩ : Tuple u j 0 (i.obj s))
  naturality s t f := by
    apply ConcreteCategory.hom_ext
    intro y
    have e := ConcreteCategory.congr_hom ((w.app (op j)).naturality f) y
    exact tuple_unique u i j t (hi j t) e

private def restrictAt
    (hi : ∀ j s, Function.Bijective ((u.app (op j)).app (i.obj s))) (j : J) :
    (bicomplex u F).obj j ⟶ (target).obj j :=
  CochainComplex.ofHom (fun
    | 0 => (alternatingCofaceMapComplex _).map
        (pointCochainsRestrict i (points u j 0) (coeff)) ≫
      (pointComplexPullback (sectionAt u i w hi j)).app (i ⋙ (coeff))
    | _+1 => 0) (fun n => by
      exact (vanishing (i ⋙ F) (R.obj (op j)) n).eq_of_tgt _ _)

/-- On test objects admitting unique lifts, restrict by using the resulting
section in horizontal degree zero. -/
public def restrict
    (hi : ∀ j s, Function.Bijective ((u.app (op j)).app (i.obj s))) :
    bicomplex u F ⟶ target where
  app := restrictAt u F i w hi
  naturality j k f := by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | succ n => exact (vanishing (i ⋙ F) (R.obj (op k)) n).eq_of_tgt _ _
    | zero =>
      refine HomologicalComplex.Hom.ext (funext fun q =>
        ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => funext fun y => ?_))
      refine congrArg (x (σ ⋙ i)) (tuple_unique u i j _ (hi j _) ?_)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (w.naturality f.op) _) y).symm

/-- After augmentation, evaluation on unique lifts is ordinary restriction
to these test objects. -/
public theorem augmentation_restrict
    (hi : ∀ j s, Function.Bijective ((u.app (op j)).app (i.obj s))) (j : J) :
    (augmentation u F).app j ≫ (restrict u F i w hi).app j =
      (pointBicomplexRestrict i (F ⋙ single)).app (op (pts(j))) ≫
      (pointBicomplex (i ⋙ F ⋙ single)).map (w.app (op j)).op := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero => exact HomologicalComplex.Hom.ext (funext fun _ => rfl)
  | succ n => exact (vanishing (i ⋙ F) (R.obj (op j)) n).eq_of_tgt _ _

/-- Formula for the restriction on an arbitrary cochain in column zero. -/
public theorem restrict_apply
    (hi : ∀ j s, Function.Bijective ((u.app (op j)).app (i.obj s))) (j : J)
    (q : ℕ) (x : PointCochain (points u j 0) (coeff) ⦋q⦌)
    (σ : ComposableArrows S q) (y : (R.obj (op j)).obj (σ.obj 0))
    (z : Tuple u j 0 (i.obj (σ.obj 0))) (hz : z.base = (w.app (op j)).app _ y) :
    (show PointCochain (R.obj (op j)) (i ⋙ (coeff)) ⦋q⦌ from
      (((restrict u F i w hi).app j).f 0).f q x) σ y = x (σ ⋙ i) z :=
  congrArg (x (σ ⋙ i)) (tuple_unique u i j _ (hi j _)
    (x := (sectionAt u i w hi j).app _ y) (y := z) hz.symm)

end Restriction

end Masullo.Complete.UncompletedCrystalline.LiftCech
