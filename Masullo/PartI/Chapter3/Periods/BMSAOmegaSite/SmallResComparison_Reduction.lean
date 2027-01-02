module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_Blocks

/-!
# Reduction of the small q-crystalline nerve to one variable

BS, Remark 16.16, pp. 112–113. Restriction of derived sections to the small
nerve is invertible as soon as one δ-constant lift can be adjoined to every
pointed q-PD test, with a unit which is split on coefficients. The splitting
is only natural in the tests under a fixed one. A global splitting would
force the higher cohomology to vanish.

This replaces the comparison of the free and small nerves by classical
crystalline cohomology. The statement holds for every base and every choice
of envelopes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite SplitDescent
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "SmoothZ" => smoothZ.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p) (R : SmoothZ)
local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints b) (op R))

/-- The pointed test receives the class of a target element compatibly. -/
theorem point_map {E F : Tests} (f : E ⟶ F) (s : (qTarget b).obj R) {y : E.obj.U.right.obj.carrier}
    (h : Ideal.Quotient.mk E.obj.J y = qPointHom b (R := R) (E := E.obj) E.val s) :
    Ideal.Quotient.mk F.obj.J (f.hom.map.right.hom.toRingHom y) =
      qPointHom b (R := R) (E := F.obj) F.val s := by
  rw [← QTest.modJ_mk b f.hom y, h, ← f.map_val]
  rfl

/-- Paper: BS Remark 16.16, pp. 112–113. Lifts x of one element s of the
target with δ(x) = 0, on all pointed q-PD tests. -/
@[expose] def constantLifts (s : (qTarget b).obj R) : Tests ⥤ Type where
  obj E := {y : E.obj.U.right.obj.carrier // DeltaRing.delta p.val y = 0 ∧
    Ideal.Quotient.mk E.obj.J y = qPointHom b (R := R) (E := E.obj) E.val s}
  map {E F} f := TypeCat.ofHom fun y => ⟨f.hom.map.right.hom.toRingHom y.val,
    (f.hom.map.right.hom.isDeltaMap.map_delta y.val).symm.trans
      ((congrArg _ y.property.1).trans (map_zero _)),
    point_map b R f s y.property.2⟩
  map_id E := by
    ext y
    exact Prism.Hom.id_apply _ _
  map_comp f g := by
    ext y
    exact Prism.Hom.comp_apply g.hom.map.right.hom f.hom.map.right.hom y.val

/-- The underlying coefficient module of a pointed test. -/
@[expose] def testValues : Tests ⥤ ModuleCat.{0} b.ring :=
  Functor.Elements.π _ ⋙ QTest.forget b ⋙ underAlgebras b.P ⋙
    forget₂ (CommAlgCat.{0} b.ring) (AlgCat.{0} b.ring) ⋙
      forget₂ (AlgCat.{0} b.ring) (ModuleCat.{0} b.ring)

variable (t : QPresentation b R) [s : SmallEnvelopes b R t]

/-- One block of δ-constant lifts of all coordinates. -/
@[expose] def blockLift : Tests ⥤ Type :=
  familyPoints fun j : Fin t.n => constantLifts b R (t.coord b R j)

namespace SmallEnvelopes

/-- The last block of the small nerve. -/
@[expose] def lastBlock (m : SimplexCategory) (i : Fin (m.len + 1)) :
    (blockLift b R t).obj (s.env m).test :=
  fun j => ⟨(s.env m).lift.x i j, (s.env m).lift.delta i j, (s.env m).lift.reduce i j⟩

theorem operator_block {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 1)) :
    (blockLift b R t).map (operator b R t f) (lastBlock b R t m i) =
      lastBlock b R t n (f.toOrderHom i) :=
  funext fun j => Subtype.ext (operator_apply b R t f i j)

/-- An arrow out of an envelope is determined by its blocks. -/
theorem env_ext {m : SimplexCategory} {E : Tests} {f g : (s.env m).test ⟶ E}
    (h : ∀ i, (blockLift b R t).map f (lastBlock b R t m i) =
      (blockLift b R t).map g (lastBlock b R t m i)) : f = g := by
  let y : QLifts b R t m E :=
    { x := fun i j => ((blockLift b R t).map g (lastBlock b R t m i) j).val
      delta := fun i j => ((blockLift b R t).map g (lastBlock b R t m i) j).property.1
      reduce := fun i j => ((blockLift b R t).map g (lastBlock b R t m i) j).property.2 }
  exact ((s.env m).universal E y).unique
    (fun i j => congrArg Subtype.val (congrFun (h i) j)) (fun _ _ => rfl)

theorem exists_env {m : SimplexCategory} {E : Tests}
    (y : Fin (m.len + 1) → (blockLift b R t).obj E) :
    ∃ f : (s.env m).test ⟶ E, ∀ i, (blockLift b R t).map f (lastBlock b R t m i) = y i := by
  obtain ⟨f, hf, -⟩ := (s.env m).universal E
    { x := fun i j => (y i j).val
      delta := fun i j => (y i j).property.1
      reduce := fun i j => (y i j).property.2 }
  exact ⟨f, fun i => funext fun j => Subtype.ext (hf i j)⟩

/-- The small nerve with the last block chosen. -/
@[expose] def pointedNerve : MaxSimplex ⥤ (blockLift b R t).Elements where
  obj m := (blockLift b R t).elementsMk (s.env m.base).test (lastBlock b R t m.base (Fin.last _))
  map f := ⟨operator b R t f.map, (operator_block b R t f.map _).trans
    (congrArg (lastBlock b R t _) f.last)⟩
  map_id m := Functor.Elements.Hom.ext ((tests b R t).map_id m.base)
  map_comp f g := Functor.Elements.Hom.ext ((tests b R t).map_comp f.map g.map)

/-- In degree zero a chosen block has no further automorphisms. -/
@[expose] def pointedNerveInitial : IsInitial ((pointedNerve b R t).obj MaxSimplex.point) :=
  IsInitial.ofUniqueHom
    (fun X => ⟨(exists_env b R t (m := SimplexCategory.mk 0) (fun _ => X.val)).choose,
      (exists_env b R t (m := SimplexCategory.mk 0) (fun _ => X.val)).choose_spec _⟩)
    (fun X f => by
      apply Functor.Elements.Hom.ext
      apply env_ext b R t
      intro i
      have hi : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
      rw [hi]
      exact f.map_val.trans
        ((exists_env b R t (m := SimplexCategory.mk 0) (fun _ => X.val)).choose_spec _).symm)

variable (a : Adjoined (blockLift b R t))

private theorem block_comp {E F G : Tests} (f : E ⟶ F) (g : F ⟶ G)
    (y : (blockLift b R t).obj E) :
    (blockLift b R t).map (f ≫ g) y = (blockLift b R t).map g ((blockLift b R t).map f y) := by
  rw [(blockLift b R t).map_comp]
  rfl

/-- The coproduct of an envelope with one block is the shifted envelope. -/
@[expose] def toShift (m : SimplexCategory) :
    a.obj (s.env m).test ⟶ (s.env (SimplexCategory.mk (m.len + 1))).test :=
  a.lift (operator b R t (MaxSimplex.face m)) (lastBlock b R t _ (Fin.last _))

theorem toShift_isIso (m : SimplexCategory) : IsIso (toShift b R t a m) := by
  let y : Fin (m.len + 1 + 1) → (blockLift b R t).obj (a.obj (s.env m).test) :=
    Fin.lastCases (a.block _)
      (fun i => (blockLift b R t).map (a.unit _) (lastBlock b R t m i))
  have hl : y (Fin.last _) = a.block _ := Fin.lastCases_last
  have hc (i) : y (Fin.castSucc i) =
      (blockLift b R t).map (a.unit _) (lastBlock b R t m i) := Fin.lastCases_castSucc _
  obtain ⟨g, hg⟩ := exists_env b R t (m := SimplexCategory.mk (m.len + 1)) y
  have hu : a.unit _ ≫ toShift b R t a m = operator b R t (MaxSimplex.face m) := a.unit_lift _ _
  have hb : (blockLift b R t).map (toShift b R t a m) (a.block _) = _ := a.lift_block _ _
  have hf : operator b R t (MaxSimplex.face m) ≫ g = a.unit _ := by
    apply env_ext b R t
    intro i
    rw [block_comp, operator_block]
    exact (hg _).trans (hc i)
  refine ⟨g, ?_, ?_⟩
  · apply a.ext
    · rw [← Category.assoc, hu, hf, Category.comp_id]
    · rw [block_comp, hb, hg]
      refine hl.trans ?_
      rw [(blockLift b R t).map_id]
      rfl
  · apply env_ext b R t
    intro i
    rw [block_comp, hg, (blockLift b R t).map_id]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact (congrArg _ hl).trans hb
    · refine (congrArg _ (hc i)).trans ((block_comp b R t _ _ _).symm.trans ?_)
      rw [hu, operator_block]
      rfl

/-- The inverse of the comparison with the shifted envelope. -/
@[expose] def fromShift (m : SimplexCategory) :
    (s.env (SimplexCategory.mk (m.len + 1))).test ⟶ a.obj (s.env m).test :=
  have := toShift_isIso b R t a m
  inv (toShift b R t a m)

theorem toShift_fromShift (m : SimplexCategory) :
    toShift b R t a m ≫ fromShift b R t a m = 𝟙 _ :=
  have := toShift_isIso b R t a m
  IsIso.hom_inv_id (toShift b R t a m)

theorem fromShift_toShift (m : SimplexCategory) :
    fromShift b R t a m ≫ toShift b R t a m = 𝟙 _ :=
  have := toShift_isIso b R t a m
  IsIso.inv_hom_id (toShift b R t a m)

theorem toShift_block (m : SimplexCategory) :
    (blockLift b R t).map (toShift b R t a m) (a.block _) = lastBlock b R t _ (Fin.last _) :=
  a.lift_block _ _

theorem fromShift_block (m : SimplexCategory) :
    (blockLift b R t).map (fromShift b R t a m) (lastBlock b R t _ (Fin.last _)) = a.block _ := by
  rw [← toShift_block, ← block_comp, toShift_fromShift, (blockLift b R t).map_id]
  rfl

/-- The comparison with the shifted envelope, with its last block. -/
@[expose] def shiftComponent (m : SimplexCategory) :
    a.functor.obj ((tests b R t).obj m) ≅ (pointedNerve b R t).obj (MaxSimplex.shift.obj m) where
  hom := ⟨toShift b R t a m, toShift_block b R t a m⟩
  inv := ⟨fromShift b R t a m, fromShift_block b R t a m⟩
  hom_inv_id := Functor.Elements.Hom.ext (toShift_fromShift b R t a m)
  inv_hom_id := Functor.Elements.Hom.ext (fromShift_toShift b R t a m)

/-- Shifting the small nerve is adjoining one block to each term. -/
@[expose] def shiftIso : tests b R t ⋙ a.functor ≅ MaxSimplex.shift ⋙ pointedNerve b R t :=
  NatIso.ofComponents (shiftComponent b R t a)
    (fun {m n} f => by
      apply Functor.Elements.Hom.ext
      apply a.ext
      · change a.unit _ ≫ a.map (operator b R t f) ≫ toShift b R t a n =
          a.unit _ ≫ toShift b R t a m ≫ operator b R t (MaxSimplex.shift.map f).map
        have h (m) : a.unit _ ≫ toShift b R t a m = operator b R t (MaxSimplex.face m) :=
          a.unit_lift _ _
        rw [← Category.assoc, a.unit_map, Category.assoc, h, ← Category.assoc, h]
        exact ((tests b R t).map_comp _ _).symm.trans
          ((congrArg (tests b R t).map (MaxSimplex.face_shift f)).symm.trans
            ((tests b R t).map_comp _ _))
      · change (blockLift b R t).map (a.map (operator b R t f) ≫ toShift b R t a n) _ =
          (blockLift b R t).map (toShift b R t a m ≫ operator b R t (MaxSimplex.shift.map f).map) _
        exact ((block_comp b R t _ _ _).trans ((congrArg _ (a.map_block _)).trans
          (toShift_block b R t a n))).trans ((block_comp b R t _ _ _).trans
            ((congrArg _ (toShift_block b R t a m)).trans ((operator_block b R t _ _).trans
              (congrArg (lastBlock b R t _) (MaxSimplex.shift.map f).last)))).symm)

end SmallEnvelopes

open SmallEnvelopes

/-- The square of shifts for the small nerve, in the universe of the site. -/
@[expose] def smallSquare (a : Adjoined (blockLift b R t)) :
    Square (C₁ := AsSmall.{1} (blockLift b R t).Elements) (D₁ := AsSmall.{1} MaxSimplex)
      (AsSmall.down.{0,0,1} ⋙ SmallEnvelopes.tests b R t ⋙ AsSmall.up.{0,1,1}) where
  G := AsSmall.down ⋙ a.functor ⋙ AsSmall.up
  U := AsSmall.down ⋙ Functor.Elements.π _ ⋙ AsSmall.up
  adj := raiseAdjunction a.adjunction
  o := AsSmall.up.obj ((pointedNerve b R t).obj MaxSimplex.point)
  ho := (pointedNerveInitial b R t).isInitialObj AsSmall.equiv.functor _
  J := AsSmall.down ⋙ MaxSimplex.shift ⋙ AsSmall.up
  V := AsSmall.down ⋙ MaxSimplex.forget ⋙ AsSmall.up
  adjD := raiseAdjunction MaxSimplex.adjunction
  pointD := AsSmall.up.obj MaxSimplex.point
  initialD := MaxSimplex.pointInitial.isInitialObj AsSmall.equiv.functor _
  functorD := AsSmall.down ⋙ pointedNerve b R t ⋙ AsSmall.up
  initialF := (pointedNerveInitial b R t).isInitialObj AsSmall.equiv.functor _
  θ := Functor.isoWhiskerLeft AsSmall.down (Functor.isoWhiskerRight (shiftIso b R t a) AsSmall.up)

section Opposite

variable {C : Type 1} [SmallCategory C] {A : Type 1} [CommRing A]

/-- Restriction along the double opposite is invertible. -/
theorem diagramRestriction_opOp (M : Cᵒᵖᵒᵖ ⥤ ModuleCat.{1} A) :
    IsIso (diagramRestriction M (opOpEquivalence C).inverse) := by
  let e := opOpEquivalence C
  refine ⟨diagramRestriction (e.inverse ⋙ M) e.functor, ?_, ?_⟩
  · exact (diagramRestriction_comp M e.functor e.inverse).symm.trans (diagramRestriction_id M)
  · exact (diagramRestriction_comp (e.inverse ⋙ M) e.inverse e.functor).symm.trans
      (diagramRestriction_id (e.inverse ⋙ M))

end Opposite

/-- Paper: BS Remark 16.16, pp. 112–113, by split descent. Suppose every
pointed q-PD test has a coproduct with one δ-constant block, whose unit is
split on coefficients naturally in the tests under each fixed one. Then
restriction to the small nerve is invertible, for every choice of envelopes.
There is no hypothesis comparing the free and small nerves, no completeness
hypothesis and no reduction to q = 1. -/
theorem smallRes_isIso_of_splits (a : Adjoined (blockLift b R t)) (h : a.Splits (testValues b R)) :
    IsIso (smallRes b R t) := by
  let F := AsSmall.down.{0,0,1} ⋙ SmallEnvelopes.tests b R t ⋙ AsSmall.up.{0,1,1}
  let e : AsSmall.{1} Tests ⥤ (QSite b R)ᵒᵖ := (opOpEquivalence (AsSmall.{1} Tests)).inverse
  let M : AsSmall.{1} Tests ⥤ ModuleCat.{1} (ULift.{1} b.ring) := e ⋙ (qO b R).obj
  let W : ModuleCat.{0} b.ring ⥤ ModuleCat.{1} (ULift.{1} b.ring) :=
    ModuleCat.uliftFunctor.{1,0} b.ring ⋙
      ModuleCat.restrictScalars (ULift.ringEquiv (R := b.ring)).toRingHom
  have hM : splitCoefficients (smallSquare b R t a).adj M := by
    intro c
    obtain ⟨r, hn, hr⟩ := h.comp a W (ULift.down c)
    let u (x : Under c) : Under (ULift.down c) := Under.mk (ULift.down x.hom)
    exact ⟨fun x => r (u x), fun {x y} f => hn (Under.homMk (U := u x) (V := u y)
      (ULift.down f.right) (congrArg ULift.down (Under.w f))), fun x => hr (u x)⟩
  have h₁ : IsIso (diagramRestriction M F) := (smallSquare b R t a).diagramRestriction_isIso M hM
  have h₂ : IsIso (diagramRestriction (qO b R).obj e) := diagramRestriction_opOp _
  have h₃ : IsIso (diagramRestriction (qO b R).obj (F ⋙ e)) := by
    have h₄ := diagramRestriction_comp (qO b R).obj F e
    rw [h₄]
    exact IsIso.comp_isIso' h₂ h₁
  exact inferInstanceAs (IsIso ((lowerSections b.ring).map
    (diagramRestriction (qO b R).obj (F ⋙ e))))

/-- It is enough to adjoin δ-constant lifts of one element at a time. -/
theorem smallRes_isIso_of_one_variable
    (h : ∀ s, ∃ a : Adjoined (constantLifts b R s), a.Splits (testValues b R)) :
    IsIso (smallRes b R t) := by
  obtain ⟨a, ha⟩ := exists_family (testValues b R) t.n
    (fun j => constantLifts b R (t.coord b R j)) (fun j => h _)
  exact smallRes_isIso_of_splits b R t a ha

/-- With no variables, restriction to the nerve is invertible without any
condition on the base, the target or the envelopes. -/
theorem smallRes_isIso_of_no_variables (hn : t.n = 0) : IsIso (smallRes b R t) := by
  obtain ⟨a, ha⟩ := exists_family (testValues b R) t.n
    (fun j => constantLifts b R (t.coord b R j)) (fun j => (Fin.cast hn j).elim0)
  exact smallRes_isIso_of_splits b R t a ha

end Masullo.Foundations.PrismaticSite
