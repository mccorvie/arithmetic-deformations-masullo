module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Coaction

/-! # Ordinary Čech descent of cartesian systems

An isomorphism between the pullbacks to the double overlap is written as
two identifications with a common object. Its cocycle is expressed by the
existence of a common target on the triple making the three triangles
commute. No coactions are part of the input.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FramedEtale
open CategoryTheory Limits Opposite Masullo.ADII.Site Masullo.ADII.Site.Lifting
open ListDescent EtaleDescent
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

variable {K : Type} [SmallCategory K]
  {A B D T : Kᵒᵖ ⥤ CommRingCat.{0}}

/-- The projections to the vertices and edges of a Čech nerve. -/
structure Cech (A B D T : Kᵒᵖ ⥤ CommRingCat.{0}) where
  p : A ⟶ B
  i : B ⟶ D
  j : B ⟶ D
  k : D ⟶ T
  l : D ⟶ T
  m : D ⟶ T
  flat (s) : (p.app s).hom.FaithfullyFlat
  double (s) : IsPushout (p.app s) (p.app s) (i.app s) (j.app s)
  triple (s) : IsPushout (p.app s) (p.app s ≫ i.app s) (i.app s ≫ k.app s) (m.app s)
  zero : i ≫ l = i ≫ k
  one : j ≫ k = i ≫ m
  two : j ≫ l = j ≫ m

namespace Cech
variable (c : Cech A B D T)

/-- The three pullbacks of the overlap identification agree on the
triple. The target and maps here are existential, not chosen data. -/
@[expose] def Cocycle {Y : Cart B} {W : Cart D} (a : Move c.i Y W) (b : Move c.j Y W) : Prop :=
  ∃ (Z : Cart T) (u : Move c.k W Z) (v : Move c.l W Z) (z : Move c.m W Z),
    (∀ s x, u.app s (a.app s x) = v.app s (a.app s x)) ∧
    (∀ s x, u.app s (b.app s x) = z.app s (a.app s x)) ∧
    ∀ s x, v.app s (b.app s x) = z.app s (b.app s x)

/-- Ordinary descent datum in the common-target presentation. -/
structure Data where
  obj : Cart B
  overlap : Cart D
  left : Move c.i obj overlap
  right : Move c.j obj overlap
  cocycle : c.Cocycle left right

variable {c}
namespace Data

/-- Morphisms commute with the overlap isomorphism. -/
def Respects (X Y : c.Data) (f : X.obj ⟶ Y.obj) : Prop :=
  ∃ g : X.overlap ⟶ Y.overlap,
    Move.Square X.left Y.left f g ∧ Move.Square X.right Y.right f g

instance categoryData : Category c.Data where
  Hom X Y := {f : X.obj ⟶ Y.obj // Respects X Y f}
  id X := ⟨𝟙 _, by exact ⟨𝟙 _, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  comp f g := ⟨f.val ≫ g.val, by
    obtain ⟨u,hu,ku⟩ := f.property
    obtain ⟨v,hv,kv⟩ := g.property
    exact ⟨u ≫ v, fun i x => (congrArg (v.hom.app i) (hu i x)).trans (hv i _),
      fun i x => (congrArg (v.hom.app i) (ku i x)).trans (kv i _)⟩⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- Compatibility of sections can be read on the geometric double. -/
@[expose] def Matches (X : c.Data) (s) (x : X.obj.obj.obj s) : Prop :=
  X.left.app s x = X.right.app s x

theorem preserves {X Y : c.Data} (f : X ⟶ Y) (s) (x) (h : X.Matches s x) :
    Y.Matches s (f.val.hom.app s x) := by
  obtain ⟨g,hg,kg⟩ := f.property
  exact (hg s x).symm.trans ((congrArg (g.hom.app s) h).trans (kg s x))

theorem compatible (X : c.Data) :
    ∃ d : Compatible c.p X.obj, ∀ s x, (d.coact s).Fixed x ↔ X.Matches s x := by
  obtain ⟨Z,u,v,z,h₀,h₁,h₂⟩ := X.cocycle
  choose co h using fun s => ofCocycle (c.flat s) (c.double s) (c.triple s)
    (NatTrans.congr_app c.zero s) (X.overlap.property.2 s) (X.left.base s) (X.right.base s)
    (u.base s) (v.base s) (z.base s) (h₀ s) (h₁ s) (h₂ s)
  refine ⟨⟨co, ?_⟩, h⟩
  intro s t g x hx
  exact (h t _).mpr ((X.left.nat g x).symm.trans
    ((congrArg (fun y => (X.overlap.obj.map g y : X.overlap.obj.obj t))
      ((h s x).mp hx)).trans (X.right.nat g x)))

/-- Effective descent in every degree and at every precision. -/
theorem effective (X : c.Data) :
    ∃ (M : Cart A) (r : Move c.p M X.obj), ∀ s x, X.Matches s (r.app s x) := by
  obtain ⟨d,h⟩ := X.compatible
  obtain ⟨M,⟨a⟩⟩ := d.effective c.flat
  exact ⟨M,a.move,fun s x => (h s _).mp ((a.range s _).mp ⟨x,rfl⟩)⟩

private theorem respects_of_square {X Y : c.Data} {M N : Cart A}
    (a : Move c.p M X.obj) (b : Move c.p N Y.obj)
    (ha : ∀ s x, X.Matches s (a.app s x)) (hb : ∀ s x, Y.Matches s (b.app s x))
    (f : M ⟶ N) (g : X.obj ⟶ Y.obj) (h : Move.Square a b f g) :
    Respects X Y g := by
  obtain ⟨r,hr⟩ := Move.push X.left Y.left g
  refine ⟨r,hr,fun s => square_ext (a.base s) (X.right.base s) (Y.right.base s)
    (g.hom.app s) (r.hom.app s) ?_⟩
  intro x
  exact (congrArg (r.hom.app s) (ha s x).symm).trans ((hr s _).trans
    ((congrArg (Y.left.app s) (h s x)).trans
      ((hb s _).trans (congrArg (Y.right.app s) (h s x).symm))))

end Data

variable (c)

private theorem induced {M : Cart A} {Y : Cart B} (a : Move c.p M Y) :
    ∃ (W : Cart D) (r : Move c.i Y W) (s : Move c.j Y W), c.Cocycle r s ∧
      ∀ t x, r.app t (a.app t x) = s.app t (a.app t x) := by
  have e : c.p ≫ c.i = c.p ≫ c.j := NatTrans.ext (funext fun t => (c.double t).w)
  let b := Move.unit (exists_extension (c.p ≫ c.i)).some M
  let d := Move.unit (exists_extension ((c.p ≫ c.i) ≫ c.k)).some M
  obtain ⟨r,hr⟩ := a.factor b (g := c.i) rfl
  obtain ⟨s,hs⟩ := a.factor b e.symm
  obtain ⟨u,hu⟩ := b.factor d (g := c.k) rfl
  obtain ⟨v,hv⟩ := b.factor d (g := c.l) (by rw [Category.assoc, c.zero, Category.assoc])
  obtain ⟨z,hz⟩ := b.factor d (g := c.m)
    (NatTrans.ext (funext fun t => ((c.triple t).w).symm.trans
      (Category.assoc _ _ _).symm))
  refine ⟨_,r,s,⟨_,u,v,z,?_,?_,?_⟩,fun t x => (hr t x).trans (hs t x).symm⟩
  · intro t
    apply (a.base t).unique ((r.comp u rfl).base t) ((r.comp v c.zero).base t)
    intro x
    exact (congrArg (u.app t) (hr t x)).trans ((hu t x).trans
      ((hv t x).symm.trans (congrArg (v.app t) (hr t x).symm)))
  · intro t
    apply (a.base t).unique ((s.comp u c.one).base t) ((r.comp z rfl).base t)
    intro x
    exact (congrArg (u.app t) (hs t x)).trans ((hu t x).trans
      ((hz t x).symm.trans (congrArg (z.app t) (hr t x).symm)))
  · intro t
    apply (a.base t).unique ((s.comp v c.two).base t) ((s.comp z rfl).base t)
    intro x
    exact (congrArg (v.app t) (hs t x)).trans ((hv t x).trans
      ((hz t x).symm.trans (congrArg (z.app t) (hs t x).symm)))

variable (P : Extension c.p)

private def canonicalData (M : Cart A) : c.Data :=
  let w := c.induced (Move.unit P M)
  ⟨_,w.choose,w.choose_spec.choose,w.choose_spec.choose_spec.choose,
    w.choose_spec.choose_spec.choose_spec.1⟩

private theorem matched (M : Cart A) (t) (x) :
    (c.canonicalData P M).Matches t ((Move.unit P M).app t x) :=
  (c.induced (Move.unit P M)).choose_spec.choose_spec.choose_spec.2 t x

/-- Restriction to a cover, equipped with its canonical overlap isomorphism. -/
def comparison : Cart A ⥤ c.Data where
  obj := c.canonicalData P
  map {M N} f := ⟨P.push.map f, Data.respects_of_square
    (X := c.canonicalData P M) (Y := c.canonicalData P N) (Move.unit P M) (Move.unit P N)
    (c.matched P M) (c.matched P N) f _ (P.on_maps f)⟩
  map_id M := Subtype.ext (P.push.map_id M)
  map_comp f g := Subtype.ext (P.push.map_comp f g)

private def canonicalCoact (M : Cart A) (s : Kᵒᵖ) :=
  (canonical (c.flat s) ((P.push.obj M).property.2 s) ((Move.unit P M).base s)).choose

private theorem matches_iff (M : Cart A) (s) (x) :
    (c.canonicalCoact P M s).Fixed x ↔ (c.canonicalData P M).Matches s x :=
  fixed_iff (c.double s) ((c.canonicalData P M).left.base s)
    ((c.canonicalData P M).right.base s) ((Move.unit P M).base s)
    (c.matched P M s) _ (fun y =>
      ((canonical (c.flat s) ((P.push.obj M).property.2 s)
        ((Move.unit P M).base s)).choose_spec.2 _).mp ⟨y,rfl⟩) x

private def canonicalSystem (M : Cart A) : Compatible c.p (P.push.obj M) where
  coact := c.canonicalCoact P M
  along {i j} g x hx := by
    let X := c.canonicalData P M
    exact (c.matches_iff P M j _).mpr ((X.left.nat g x).symm.trans
      ((congrArg (fun y => (X.overlap.obj.map g y : X.overlap.obj.obj j))
        ((c.matches_iff P M i x).mp hx)).trans (X.right.nat g x)))

private def realizes (M : Cart A) : Realizes (c.canonicalSystem P M) M where
  move := Move.unit P M
  inj s := (canonical (c.flat s) ((P.push.obj M).property.2 s)
    ((Move.unit P M).base s)).choose_spec.1
  range s := (canonical (c.flat s) ((P.push.obj M).property.2 s)
    ((Move.unit P M).base s)).choose_spec.2

/-- Any identification with matching generators is an isomorphism of descent data. -/
theorem comparisonIso (Y : c.Data) {M : Cart A} (b : Move c.p M Y.obj)
    (hb : ∀ s x, Y.Matches s (b.app s x)) : Nonempty ((c.comparison P).obj M ≅ Y) := by
    let a := Move.unit P M
    obtain ⟨e,he⟩ := a.compare b
    have hi : Move.Square b a (𝟙 M) e.inv := by
      intro i x
      let v := (finiteCartesian B).ι ⋙ PresheafOfModules.evaluation (B ⋙ forget₂ _ RingCat) i
      exact (congrArg (e.inv.hom.app i) (he i x).symm).trans
        (CategoryTheory.congr_fun (v.mapIso e).hom_inv_id _)
    exact ⟨⟨⟨e.hom,Data.respects_of_square (X := c.canonicalData P M) (Y := Y) a b (c.matched P M) hb (𝟙 M) _ he⟩,
      ⟨e.inv,Data.respects_of_square (X := Y) (Y := c.canonicalData P M) b a hb (c.matched P M) (𝟙 M) _ hi⟩,
      Subtype.ext e.hom_inv_id,Subtype.ext e.inv_hom_id⟩⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Effective descent of
objects and morphisms from the ordinary Čech diagram. -/
theorem comparison_isEquivalence : (c.comparison P).IsEquivalence where
  full := ⟨by
    intro M N f
    let a := c.realizes P M
    let b := c.realizes P N
    obtain ⟨l,hl,_⟩ := a.descendMap b f.val (fun s x h =>
      (c.matches_iff P N s _).mpr (Data.preserves f s x ((c.matches_iff P M s x).mp h)))
    exact ⟨l, Subtype.ext (a.move.ext _ _ fun i x =>
      (P.on_maps l i x).trans (hl i x).symm)⟩⟩
  faithful := ⟨by
    intro M N l k w
    let b := c.realizes P N
    have e : P.push.map l = P.push.map k := congrArg Subtype.val w
    exact ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i =>
      ModuleCat.hom_ext (LinearMap.ext fun x => b.inj i ((P.on_maps l i x).symm.trans
        ((congrArg (fun r => r.hom.app i ((Move.unit P M).app i x)) e).trans
          (P.on_maps k i x)))))⟩
  essSurj := ⟨fun Y => by
    obtain ⟨M,b,hb⟩ := Y.effective
    exact ⟨M,c.comparisonIso P Y b hb⟩⟩

/-- Forgetting the overlap recovers the system on the cover. -/
@[expose] def forgetOverlap : c.Data ⥤ Cart B where
  obj X := X.obj
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

theorem comparison_forget : c.comparison P ⋙ c.forgetOverlap = P.push := by rfl

end Cech
end Masullo.Complete.Crystals.FramedEtale
