module

public import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation_Transport

/-! # Evaluation at one label

The common receiving labels are functorial. Extension to them gives
the uniqueness test for all comparison maps, including maps over
nonidentity arrows of the chart category.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.ListDescent

open CategoryTheory Opposite Masullo.ADII.Site Masullo.ADII.Site.Lifting
open scoped CategoryTheory.Prod
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
local notation "pt" k:arg => op (op k)
local notation:max "over" A:arg => Equivalence.functor (opOpEquivalence _) ⋙ A
variable {I K : Type} [SmallCategory I] [SmallCategory K] (F : I × K ⥤ CommRingCat.{0})

/-- Fibres in the second variable and substitutions in the first. -/
@[expose] def rows : I ⥤ Kᵒᵖᵒᵖ ⥤ CommRingCat.{0} :=
  Functor.curry.obj F ⋙ (Functor.whiskeringLeft _ _ _).obj (opOpEquivalence K).functor

/-- Evaluation at a label retains the entire diagram of the second variable. -/
@[expose] def atRow (i : I) : Cart (over F) ⥤ Cart ((rows F).obj i) :=
  restrict (CategoryTheory.Prod.sectR i K).op (over F)

variable {F} {i j l : I}

private theorem map_id {C : Type} [SmallCategory C] {A : Cᵒᵖ ⥤ CommRingCat.{0}}
    (X : Cart A) (i : Cᵒᵖ) (x : X.obj.obj i) : X.obj.map (𝟙 i) x = x := by
  simp only [PresheafOfModules.map_id]
  rfl

private theorem map_pair (X : Cart (over F)) (f : i ⟶ j) (g : j ⟶ l)
    {k m n : K} (u : k ⟶ m) (v : m ⟶ n) (x : X.obj.obj (pt (i,k))) :
    X.obj.map ((f ≫ g) ×ₘ (u ≫ v)).op.op x =
      X.obj.map (g ×ₘ v).op.op (X.obj.map (f ×ₘ u).op.op x) :=
  PresheafOfModules.map_comp_apply X.obj (f ×ₘ u).op.op (g ×ₘ v).op.op x

/-- An actual transition on the input system. -/
@[expose] def step (X : Cart (over F)) (f : i ⟶ j) :
    Move ((rows F).map f) ((atRow F i).obj X) ((atRow F j).obj X) where
  app k x := X.obj.map (f ×ₘ 𝟙 k.unop.unop).op.op x
  base k := (base_iff _ _).mpr (X.property.1 (f ×ₘ 𝟙 k.unop.unop).op.op)
  nat {k m} u x := by
    let t := u.unop.unop
    refine (map_pair X f (𝟙 _) (𝟙 _) t x).symm.trans (Eq.trans ?_
      (map_pair X (𝟙 _) f t (𝟙 _) x))
    rw [Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]

theorem step_nat {X Y : Cart (over F)} (p : X ⟶ Y) (f : i ⟶ j) :
    (step X f).Square (step Y f) ((atRow F i).map p) ((atRow F j).map p) :=
  fun k x => PresheafOfModules.naturality_apply p.hom (f ×ₘ 𝟙 k.unop.unop).op.op x

private theorem step_square (X : Cart (over F)) {m : I} {f : i ⟶ j} {g : j ⟶ m}
    {h : i ⟶ l} {r : l ⟶ m} (w : f ≫ g = h ≫ r) (k x) :
    (step X g).app k ((step X f).app k x) = (step X r).app k ((step X h).app k x) := by
  refine (map_pair X f g (𝟙 _) (𝟙 _) x).symm.trans (Eq.trans ?_
    (map_pair X h r (𝟙 _) (𝟙 _) x))
  rw [w]

private theorem joint (X : Cart (over F)) (f : i ⟶ j) {k m : K} (g : k ⟶ m)
    (x : X.obj.obj (pt (i,k))) :
    X.obj.map (f ×ₘ g).op.op x =
      ((atRow F j).obj X).obj.map g.op.op ((step X f).app (pt k) x) := by
  refine Eq.trans ?_ (map_pair X f (𝟙 j) (𝟙 k) g x)
  rw [Category.comp_id, Category.id_comp]

private def joinMap {X Y : Cart (over F)}
    (p : ∀ i, (atRow F i).obj X ⟶ (atRow F i).obj Y)
    (hp : ∀ {i j} (f : i ⟶ j), (step X f).Square (step Y f) (p i) (p j)) : X ⟶ Y :=
  ObjectProperty.homMk {
    app t := (p t.unop.unop.1).hom.app (pt t.unop.unop.2)
    naturality := by
      intro t u v
      apply ModuleCat.hom_ext
      let f := v.unop.unop.1
      let g := v.unop.unop.2
      let j := u.unop.unop.1
      refine LinearMap.ext fun x => (congrArg ((p j).hom.app (pt u.unop.unop.2))
        (joint X f g x)).trans ?_
      exact (PresheafOfModules.naturality_apply (p j).hom g.op.op _).trans
        ((congrArg (fun y => (Y.obj.map (𝟙 j ×ₘ g).op.op y : Y.obj.obj u))
          (hp f (pt t.unop.unop.2) x)).trans (joint Y f g _).symm) }

section Assembly

variable (Y : (i : I) → Cart ((rows F).obj i))
  (a : {i j : I} → (f : i ⟶ j) → Move ((rows F).map f) (Y i) (Y j))

private def val (i : I) (k : K) : ModuleCat.{0} (F.obj (i,k)) := (Y i).obj.obj (pt k)

private def run (f : i ⟶ j) {k m : K} (g : k ⟶ m) (x : val Y i k) : val Y j m :=
  (Y j).obj.map g.op.op ((a f).app (pt k) x)

private theorem run_base (f : i ⟶ j) {k m : K} (g : k ⟶ m) :
    Base (F.map (f ×ₘ g)).hom (run Y a f g) := by
  apply ((a f).base (pt k)).comp ((base_iff _ _).mpr ((Y j).property.1 g.op.op))
  apply congrArg CommRingCat.Hom.hom
  change F.map (f ×ₘ 𝟙 k) ≫ F.map (𝟙 j ×ₘ g) = _
  rw [← F.map_comp]
  change F.map ((f ≫ 𝟙 _) ×ₘ (𝟙 _ ≫ g)) = _
  rw [Category.comp_id, Category.id_comp]

private theorem run_comp
    (hc : ∀ {i j l} (f : i ⟶ j) (g : j ⟶ l) k x,
      (a (f ≫ g)).app k x = (a g).app k ((a f).app k x))
    (f : i ⟶ j) (g : j ⟶ l) {k m n : K} (u : k ⟶ m) (v : m ⟶ n) (x : val Y i k) :
    run Y a (f ≫ g) (u ≫ v) x = run Y a g v (run Y a f u x) := by
  refine (PresheafOfModules.map_comp_apply (Y l).obj u.op.op v.op.op _).trans ?_
  refine congrArg (fun z => ((Y l).obj.map v.op.op z : val Y l n)) ?_
  exact (congrArg (fun y => ((Y l).obj.map u.op.op y : val Y l m)) (hc f g _ x)).trans
    ((a g).nat u.op.op _)

private theorem assemble
    (hi : ∀ i k x, (a (𝟙 i)).app k x = x)
    (hc : ∀ {i j l} (f : i ⟶ j) (g : j ⟶ l) k x,
      (a (f ≫ g)).app k x = (a g).app k ((a f).app k x)) (o : I) :
    ∃ X : Cart (over F), Nonempty ((atRow F o).obj X ≅ Y o) := by
  let M : PresheafOfModulesOfCommRing.{0} (over F) :=
    PresheafOfModulesOfCommRing.mk
      (fun t => val Y t.unop.unop.1 t.unop.unop.2)
      (fun f => (run_base Y a f.unop.unop.1 f.unop.unop.2).hom.choose)
      (fun t => by
        apply ModuleCat.hom_ext
        let i := t.unop.unop.1
        let k := t.unop.unop.2
        refine LinearMap.ext fun x => ((run_base Y a (𝟙 i) (𝟙 k)).hom.choose_spec x).trans ?_
        exact (map_id (Y i) _ _).trans (hi i _ x))
      (fun f g => by
        apply ModuleCat.hom_ext
        let p := f.unop.unop
        let q := g.unop.unop
        refine LinearMap.ext fun x =>
          ((run_base Y a (p.1 ≫ q.1) (p.2 ≫ q.2)).hom.choose_spec x).trans ?_
        exact (run_comp Y a hc p.1 q.1 p.2 q.2 x).trans
          ((congrArg (run Y a q.1 q.2) ((run_base Y a p.1 p.2).hom.choose_spec x).symm).trans
            ((run_base Y a q.1 q.2).hom.choose_spec _).symm))
  let X : Cart (over F) := ⟨M, fun _ _ f => (base_iff _ _).mp
    ((funext (run_base Y a f.unop.unop.1 f.unop.unop.2).hom.choose_spec).symm ▸
      (run_base Y a f.unop.unop.1 f.unop.unop.2)),
    fun t => (Y t.unop.unop.1).property.2 (pt t.unop.unop.2)⟩
  refine ⟨X, ⟨(finiteCartesian _).isoMk (PresheafOfModules.isoMk (fun _ => Iso.refl _) ?_)⟩⟩
  intro k m g
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => ((run_base Y a (𝟙 o) g.unop.unop).hom.choose_spec x).trans
    (congrArg (fun y => ((Y o).obj.map g y : (Y o).obj.obj m)) (hi o k x))

end Assembly

/-- A common enlargement of each label with the reference label. -/
structure UnionData (F : I × K ⥤ CommRingCat.{0}) (o : I) where
  T : I ⥤ I
  η : 𝟭 I ⟶ T
  σ : (Functor.const I).obj o ⟶ T
  same : η.app o = σ.app o
  eff (i : I) : Effective ((rows F).map (η.app i))

namespace UnionData
variable {o : I} (D : UnionData F o)

private theorem left (f : i ⟶ j) : D.σ.app i ≫ D.T.map f = D.σ.app j :=
  (D.σ.naturality f).symm.trans (Category.id_comp _)

private theorem right (f : i ⟶ j) :
    D.η.app i ≫ D.T.map f = f ≫ D.η.app j := (D.η.naturality f).symm

private theorem edge {X Y : Cart (over F)} (p : (atRow F o).obj X ⟶ (atRow F o).obj Y)
    (r : ∀ i, (atRow F (D.T.obj i)).obj X ⟶ (atRow F (D.T.obj i)).obj Y)
    (hr : ∀ i, (step X (D.σ.app i)).Square (step Y (D.σ.app i)) p (r i))
    (f : i ⟶ j) : (step X (D.T.map f)).Square (step Y (D.T.map f)) (r i) (r j) := by
  intro k
  refine square_ext ((step X (D.σ.app i)).base k) ((step X (D.T.map f)).base k)
    ((step Y (D.T.map f)).base k) ((r i).hom.app k) ((r j).hom.app k) ?_
  intro x
  have w := (D.left f).trans (Category.id_comp _).symm
  have hx := step_square X w k x
  have hy := step_square Y w k (p.hom.app k x)
  have h (M : Cart (over F)) (y : ((atRow F o).obj M).obj.obj k) :
      (step M (𝟙 o)).app k y = y := map_id M _ y
  erw [h] at hx hy
  exact (congrArg ((r j).hom.app k) hx).trans ((hr j k x).trans
    (hy.symm.trans (congrArg ((step Y (D.T.map f)).app k) (hr i k x).symm)))

include D in
private theorem full : (atRow F o).Full where
  map_surjective {X Y} p := by
    choose r hr using fun i => (step X (D.σ.app i)).push (step Y (D.σ.app i)) p
    choose q hq using fun i =>
      ((step X (D.η.app i)).reflect (step Y (D.η.app i)) (D.eff i) (r i)).exists
    have w {i j} (f : i ⟶ j) : (step X f).Square (step Y f) (q i) (q j) := by
      apply (step X f).detectSquare (step Y f) (step X (D.η.app j)) (step Y (D.η.app j)) (D.eff j)
      intro k x
      exact (hq j k _).symm.trans ((congrArg ((r j).hom.app k)
        (step_square X (D.right f) k x).symm).trans
        ((D.edge p r hr f k _).trans ((congrArg ((step Y (D.T.map f)).app k)
          (hq i k x)).trans (step_square Y (D.right f) k _))))
    refine ⟨joinMap q w, ?_⟩
    have ho := hr o
    rw [← D.same] at ho
    exact ((step X (D.η.app o)).reflect (step Y (D.η.app o)) (D.eff o) (r o)).unique (hq o) ho

include D in
private theorem faithful : (atRow F o).Faithful where
  map_injective {X Y} p q e := by
    have eq (i) : (atRow F i).map p = (atRow F i).map q := by
      have h : (atRow F (D.T.obj i)).map p = (atRow F (D.T.obj i)).map q := by
        apply (step X (D.σ.app i)).ext
        intro k x
        have hp := step_nat p (D.σ.app i) k x
        erw [e] at hp
        exact hp.trans (step_nat q (D.σ.app i) k x).symm
      apply (step X (D.η.app i)).detect (step Y (D.η.app i)) (D.eff i)
      intro k x
      have hp := step_nat p (D.η.app i) k x
      rw [h] at hp
      exact hp.symm.trans (step_nat q (D.η.app i) k x)
    refine ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun t => ?_)
    exact congrArg (fun g => g.hom.app (pt t.unop.unop.2)) (eq t.unop.unop.1)

private def identity (Y : Cart ((rows F).obj i)) : Move ((rows F).map (𝟙 i)) Y Y where
  app _ x := x
  nat _ _ := rfl
  base k := by
    have e : ((rows F).map (𝟙 i)).app k = ((rows F).obj i).map (𝟙 k) := by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl
    rw [e]
    have a := (base_iff _ _).mpr (Y.property.1 (𝟙 k))
    exact (funext (map_id Y k)) ▸ a

private theorem glue (X : Cart ((rows F).obj o))
    (Z : ∀ i, Cart ((rows F).obj (D.T.obj i))) (Y : ∀ i, Cart ((rows F).obj i))
    (s : ∀ i, Move ((rows F).map (D.σ.app i)) X (Z i))
    (b : ∀ i, Move ((rows F).map (D.η.app i)) (Y i) (Z i)) :
    ∃ M : Cart (over F), Nonempty ((atRow F o).obj M ≅ X) := by
  have lift (i j : I) (f : i ⟶ j) :=
    (s i).factor (s j) (g := (rows F).map (D.T.map f))
      (((rows F).map_comp _ _).symm.trans (congrArg (rows F).map (D.left f)))
  choose t ht using @lift
  have lift' (i j : I) (f : i ⟶ j) :=
    (b j).descend (D.eff j)
      ((b i).comp (t i j f) (h := (rows F).map (f ≫ D.η.app j))
        (((rows F).map_comp _ _).symm.trans (congrArg (rows F).map (D.right f))))
      ((rows F).map_comp f (D.η.app j)).symm
  choose a ha using @lift'
  have hi (i k x) : (a i i (𝟙 i)).app k x = x := by
    refine (a i i (𝟙 i)).cancel (identity (Y i)) (b i) (D.eff i) ?_ k x
    intro m y
    refine (ha i i _ m y).trans ?_
    have h : (rows F).map (D.T.map (𝟙 i)) = (rows F).map (𝟙 _) :=
      congrArg (rows F).map (D.T.map_id i)
    have id_base : Base (((rows F).map (D.T.map (𝟙 i))).app m).hom
        (fun x : (Z i).obj.obj m => x) := by
      rw [h]
      exact (identity (Z i)).base m
    exact ((s i).base m).unique ((t i i (𝟙 i)).base m) id_base (ht i i _ m) _
  have hc {i j l} (f : i ⟶ j) (g : j ⟶ l) k x :
      (a i l (f ≫ g)).app k x = (a j l g).app k ((a i j f).app k x) := by
    refine (a i l (f ≫ g)).cancel ((a i j f).comp (a j l g) ((rows F).map_comp f g).symm)
      (b l) (D.eff l) ?_ k x
    intro m y
    let v := (t i j f).comp (t j l g) (h := (rows F).map (D.T.map (f ≫ g))) (by
      rw [D.T.map_comp, CategoryTheory.Functor.map_comp])
    have hv (z) : v.app m ((s i).app m z) = (s l).app m z :=
      (congrArg ((t j l g).app m) (ht i j f m z)).trans (ht j l g m z)
    refine (ha i l _ m y).trans ?_
    refine (((s i).base m).unique ((t i l (f ≫ g)).base m) (v.base m)
      (fun z => (ht i l _ m z).trans (hv z).symm) _).trans ?_
    exact (congrArg ((t j l g).app m) (ha i j f m y).symm).trans (ha j l g m _).symm
  obtain ⟨M, ⟨e⟩⟩ := assemble Y (fun {_ _} f => a _ _ f) hi hc o
  have so := s o
  rw [← D.same] at so
  obtain ⟨d, _⟩ := (b o).reflectIso so (D.eff o) (Iso.refl _)
  exact ⟨M, ⟨e ≪≫ d⟩⟩

include D in
private theorem ess : (atRow F o).EssSurj where
  mem_essImage X := by
    let P i := (exists_extension ((rows F).map (D.σ.app i))).some
    let Z i := (P i).push.obj X
    choose Y b using fun i => Move.chooseSource (D.eff i) (Z i)
    exact D.glue X Z Y (fun i => Move.unit (P i) X) (fun i => (b i).some)

include D in
/-- Paper: Complete Theorem I.3.4.2.1, p. 97. A cartesian family is
reconstructed by extension from the reference label to each common
enlargement, then descent by the equivalence at the receiving label. -/
theorem equiv : (atRow F o).IsEquivalence := ⟨D.faithful, D.full, D.ess⟩

end UnionData
end Masullo.Complete.Crystals.ListDescent
