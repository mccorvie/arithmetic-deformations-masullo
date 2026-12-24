module

public import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation_Reduction

/-! # Comparing scalar extensions of cartesian diagrams

Use maps on elements to state the comparison squares. In particular
the cancellation lemma below requires faithfulness on cartesian diagrams,
without any injectivity hypothesis on a substitution of rings.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.ListDescent

open CategoryTheory Opposite ModuleCat Masullo.ADII.Site Masullo.ADII.Site.Lifting
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

variable {K : Type} [SmallCategory K] {A B D : Kᵒᵖ ⥤ CommRingCat.{0}}

/-- Restriction of the modules and all their transition maps. -/
@[expose] def restrict {I : Type} [SmallCategory I] (F : I ⥤ K) (A : Kᵒᵖ ⥤ CommRingCat.{0}) :
    Cart A ⥤ Cart (F.op ⋙ A) :=
  (finiteCartesian _).lift ((finiteCartesian A).ι ⋙
    PresheafOfModulesOfCommRing.pushforward₀ F A)
    (fun X => ⟨fun _ _ f => X.property.1 (F.op.map f), fun i => X.property.2 (F.op.obj i)⟩)

/-- The generators exhibiting one cartesian system as an extension of another. -/
structure Move (f : A ⟶ B) (X : Cart A) (Y : Cart B) where
  app (i : Kᵒᵖ) : X.obj.obj i → Y.obj.obj i
  base (i) : Base (f.app i).hom (app i)
  nat {i j : Kᵒᵖ} (g : i ⟶ j) (x : X.obj.obj i) :
    Y.obj.map g (app i x) = app j (X.obj.map g x)

/-- Every choice of extensions on this arrow gives an equivalence. -/
@[expose] def Effective (f : A ⟶ B) : Prop := ∀ P : Extension f, P.push.IsEquivalence

variable {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ D}
  {X Y : Cart A} {X' Y' : Cart B} {Z : Cart D}

namespace Move

@[expose] def unit (P : Extension f) (X : Cart A) : Move f X (P.push.obj X) where
  app i x := P.unit X i x
  base i := (base_iff _ _).mpr (P.baseChange X i)
  nat a x := P.natural X a x

@[expose] def comp (a : Move f X X') (b : Move g X' Z) (w : f ≫ g = h) : Move h X Z where
  app i x := b.app i (a.app i x)
  base i := (a.base i).comp (b.base i) (congrArg CommRingCat.Hom.hom (NatTrans.congr_app w i))
  nat t x := (b.nat t _).trans (congrArg (b.app _) (a.nat t x))

@[expose] def post (a : Move f X X') (e : X' ≅ Y') : Move f X Y' where
  app i x := e.hom.hom.app i (a.app i x)
  base i := by
    obtain ⟨k, hk⟩ := a.base i
    let v := (finiteCartesian B).ι ⋙ PresheafOfModules.evaluation (B ⋙ forget₂ _ RingCat) i
    exact ⟨k ≪≫ v.mapIso e, fun x => congrArg (e.hom.hom.app i) (hk x)⟩
  nat t x := (PresheafOfModules.naturality_apply e.hom.hom t _).symm.trans
    (congrArg (e.hom.hom.app _) (a.nat t x))

@[expose] def pull {I : Type} [SmallCategory I] (a : Move f X X') (F : I ⥤ K) :
    Move (Functor.whiskerLeft F.op f) ((restrict F A).obj X) ((restrict F B).obj X') where
  app i := a.app (F.op.obj i)
  base i := a.base (F.op.obj i)
  nat t x := a.nat (F.op.map t) x

/-- Uniqueness of scalar extension with its specified generators. -/
theorem compare (a : Move f X X') (b : Move f X Y') :
    ∃ e : X' ≅ Y', ∀ i x, e.hom.hom.app i (a.app i x) = b.app i x := by
  choose e he using fun i => (a.base i).compare (b.base i)
  refine ⟨(finiteCartesian B).isoMk (PresheafOfModules.isoMk e ?_), he⟩
  intro i j t
  apply ModuleCat.hom_ext
  refine LinearMap.ext (square_ext (a.base i) ((base_iff _ _).mpr (X'.property.1 t))
    ((base_iff _ _).mpr (Y'.property.1 t)) (e i).hom (e j).hom ?_)
  intro x
  exact (congrArg (e j).hom (a.nat t x)).trans ((he j _).trans
    ((b.nat t x).symm.trans (congrArg (fun y => (Y'.obj.map t y : Y'.obj.obj j)) (he i x).symm)))

theorem ext (a : Move f X X') (l r : X' ⟶ Y')
    (w : ∀ i x, l.hom.app i (a.app i x) = r.hom.app i (a.app i x)) : l = r :=
  ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i => base_ext (a.base i) _ _ (w i))

theorem factor (a : Move f X X') (c : Move h X Z) (w : f ≫ g = h) :
    ∃ b : Move g X' Z, ∀ i x, b.app i (a.app i x) = c.app i x := by
  let b := unit (exists_extension g).some X'
  obtain ⟨e, he⟩ := (a.comp b w).compare c
  exact ⟨b.post e, he⟩

theorem chooseSource (hf : Effective f) (X' : Cart B) :
    ∃ X : Cart A, Nonempty (Move f X X') := by
  let P := (exists_extension f).some
  have := hf P
  exact ⟨P.push.objPreimage X', ⟨(unit P _).post (P.push.objObjPreimageIso X')⟩⟩

/-- The square for a map between two extensions. -/
@[expose] def Square (a : Move f X X') (b : Move f Y Y') (l : X ⟶ Y) (r : X' ⟶ Y') : Prop :=
  ∀ i x, r.hom.app i (a.app i x) = b.app i (l.hom.app i x)

theorem push (a : Move f X X') (b : Move f Y Y') (l : X ⟶ Y) :
    ∃ r : X' ⟶ Y', Square a b l r := by
  let P := (exists_extension f).some
  obtain ⟨e, he⟩ := a.compare (unit P X)
  obtain ⟨d, hd⟩ := (unit P Y).compare b
  exact ⟨e.hom ≫ P.push.map l ≫ d.hom, fun i x =>
    (congrArg ((P.push.map l ≫ d.hom).hom.app i) (he i x)).trans
      ((congrArg (d.hom.hom.app i) (P.on_maps l i x)).trans (hd i _))⟩

theorem reflect (a : Move f X X') (b : Move f Y Y') (hf : Effective f) (r : X' ⟶ Y') :
    ∃! l : X ⟶ Y, Square a b l r := by
  let P := (exists_extension f).some
  have := hf P
  obtain ⟨e, he⟩ := (unit P X).compare a
  obtain ⟨d, hd⟩ := b.compare (unit P Y)
  let t := e.hom ≫ r ≫ d.hom
  have eq (i x) : t.hom.app i ((unit P X).app i x) =
      d.hom.hom.app i (r.hom.app i (a.app i x)) :=
    congrArg ((r ≫ d.hom).hom.app i) (he i x)
  obtain ⟨l, hl⟩ := P.push.map_surjective t
  refine ⟨l, fun i x => ?_, fun k hk => P.push.map_injective ?_⟩
  · have inj : Function.Injective (d.hom.hom.app i) :=
      (( (finiteCartesian B).ι ⋙ PresheafOfModules.evaluation (B ⋙ forget₂ _ RingCat) i
        ).mapIso d).toLinearEquiv.injective
    apply inj
    refine (eq i x).symm.trans ?_
    rw [← hl]
    exact (P.on_maps l i x).trans (hd i _).symm
  · rw [hl]
    apply (unit P X).ext
    intro i x
    exact (P.on_maps k i x).trans ((hd i _).symm.trans
      ((congrArg (d.hom.hom.app i) (hk i x).symm).trans (eq i x).symm))

/-- Descend an isomorphism of extended objects. -/
theorem reflectIso (a : Move f X X') (b : Move f Y Y') (hf : Effective f) (r : X' ≅ Y') :
    ∃ l : X ≅ Y, Square a b l.hom r.hom := by
  let P := (exists_extension f).some
  have := hf P
  obtain ⟨e, he⟩ := (unit P X).compare a
  obtain ⟨d, hd⟩ := b.compare (unit P Y)
  let l := P.push.preimageIso (e ≪≫ r ≪≫ d)
  have hl : P.push.map l.hom = e.hom ≫ r.hom ≫ d.hom := P.push.map_preimage _
  refine ⟨l, fun i x => ?_⟩
  have inj : Function.Injective (d.hom.hom.app i) :=
    (((finiteCartesian B).ι ⋙ PresheafOfModules.evaluation (B ⋙ forget₂ _ RingCat) i
      ).mapIso d).toLinearEquiv.injective
  apply inj
  refine (congrArg ((r.hom ≫ d.hom).hom.app i) (he i x).symm).trans ?_
  exact (congrArg (fun k => k.hom.app i ((unit P X).app i x)) hl.symm).trans
    ((P.on_maps l.hom i x).trans (hd i _).symm)

/-- Construct a transport by full faithfulness at the receiving list. -/
theorem descend (b : Move g X' Z) (hg : Effective g) (c : Move h X Z) (w : f ≫ g = h) :
    ∃ a : Move f X X', ∀ i x, b.app i (a.app i x) = c.app i x := by
  let a := unit (exists_extension f).some X
  let d := unit (exists_extension g).some ((exists_extension f).some.push.obj X)
  obtain ⟨r, hr⟩ := (a.comp d w).compare c
  obtain ⟨l, hl⟩ := d.reflectIso b hg r
  exact ⟨a.post l, fun i x => (hl i _).symm.trans (hr i x)⟩

theorem detect (a : Move f X X') (b : Move f Y Y') (hf : Effective f)
    {l r : X ⟶ Y} (w : ∀ i x, b.app i (l.hom.app i x) = b.app i (r.hom.app i x)) : l = r := by
  obtain ⟨t, ht⟩ := a.push b l
  exact (a.reflect b hf t).unique ht (fun i x => (ht i x).trans (w i x))

/-- Check a square over a substitution after enlarging its codomain. -/
theorem detectSquare {Z' : Cart D} (a : Move f X X') (b : Move f Y Y')
    (c : Move g X' Z) (d : Move g Y' Z') (hg : Effective g)
    (l : X ⟶ Y) (r : X' ⟶ Y')
    (w : ∀ i x, d.app i (r.hom.app i (a.app i x)) = d.app i (b.app i (l.hom.app i x))) :
    Square a b l r := by
  obtain ⟨t, ht⟩ := a.push b l
  have e : r = t := by
    obtain ⟨p, hp⟩ := c.push d r
    obtain ⟨q, hq⟩ := c.push d t
    have pq : p = q := (a.comp c rfl).ext _ _ fun i x =>
      (hp i _).trans ((w i x).trans ((congrArg (d.app i) (ht i x).symm).trans (hq i _).symm))
    exact (c.reflect d hg p).unique hp (pq.symm ▸ hq)
  exact e.symm ▸ ht

theorem cancel (a b : Move f X X') (c : Move g X' Z) (hg : Effective g)
    (w : ∀ i x, c.app i (a.app i x) = c.app i (b.app i x)) (i x) :
    a.app i x = b.app i x := by
  obtain ⟨e, he⟩ := a.compare b
  have heq := a.detectSquare a c c hg (𝟙 X) e.hom
    (fun j y => (congrArg (c.app j) (he j y)).trans (w j y).symm)
  exact (heq i x).symm.trans (he i x)

end Move

/-- Assemble pointwise comparisons into a natural isomorphism. -/
def compareFunctor {C : Type*} [Category* C] {F : C ⥤ Cart A} {G H : C ⥤ Cart B}
    (a : ∀ X, Move f (F.obj X) (G.obj X)) (b : ∀ X, Move f (F.obj X) (H.obj X))
    (ha : ∀ {X Y} (l : X ⟶ Y), Move.Square (a X) (a Y) (F.map l) (G.map l))
    (hb : ∀ {X Y} (l : X ⟶ Y), Move.Square (b X) (b Y) (F.map l) (H.map l)) :
    G ≅ H := by
  choose e he using fun X => (a X).compare (b X)
  refine NatIso.ofComponents e fun {X Y} l => (a X).ext _ _ fun i x => ?_
  exact (congrArg ((e Y).hom.hom.app i) (ha l i x)).trans ((he Y i _).trans
    ((hb l i x).symm.trans (congrArg ((H.map l).hom.app i) (he X i x).symm)))

end Masullo.Complete.Crystals.ListDescent
