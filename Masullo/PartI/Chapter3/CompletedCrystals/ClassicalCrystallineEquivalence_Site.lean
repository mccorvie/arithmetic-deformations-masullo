module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.Crystalline
import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalence_Site_Imports

/-! # The classical thickenings of a smooth affine

Complete I.3.4.2, p. 96. The diagram consists of actual objects of the
affine basis of GB §6.1. Over an arbitrary affine open and base open,
a simplex of lifts gives a map to a finite order of the diagram.
Raising the order and adjoining a fixed lift contracts these choices.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.ClassicalSite

open CategoryTheory AlgebraicGeometry Opposite Crystalline Masullo.ADII Masullo.ADII.Affine
  ClassicalCech Masullo.Complete.UncompletedCrystalline
open scoped Simplicial Pointwise
local notation "Sm" => smoothRings.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Idx" => Δ × J
local notation "site(" U ")" => integralSituation (Spec (ObjectProperty.FullSubcategory.obj U))
local notation "Obj(" U ")" => GlobalCris.Object site(U)

section Residue
variable (U : Sm) (a : Δ)

/-- The envelope of the diagonal before taking factorial quotients. -/
@[expose] def ambient := (envelope U a.len).object

private def collapse : ambient U a ⟶ botDPRing U.obj := (exists_collapse U a.len).choose

private theorem collapse_vertex (i : Fin (a.len+1)) (x : U.obj) :
    collapse U a (vertex U i x) = x := (exists_collapse U a.len).choose_spec i x

private theorem residue (x : ambient U a) :
    let v : U.obj →+* ambient U a := vertex U (0 : Fin (a.len+1))
    x - v ((collapse U a).toRingHom x) ∈ (ambient U a).ideal := by
  let D := ambient U a
  let T := botDPRing (D ⧸ D.ideal)
  let q : D →+* T := Ideal.Quotient.mk D.ideal
  have hq : D.dividedPowers.IsDPMorphism T.dividedPowers q := by
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨(Ideal.map_quotient_self D.ideal).le, fun k hk z hz => ?_⟩
    rw [show q z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz,
      T.dividedPowers.dpow_eval_zero hk]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (D.dividedPowers.dpow_mem hk hz)).symm
  let p := q.comp (vertex U (0 : Fin (a.len+1)))
  have hp : (botDPRing U.obj).dividedPowers.IsDPMorphism T.dividedPowers p :=
    DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm
      (fun _ h => (Set.notMem_empty _ h).elim) (fun _ h => (Set.notMem_empty _ h).elim)
  have he : (DividedPowers.DPMorphism.mk' hq : D ⟶ T) =
      collapse U a ≫ DividedPowers.DPMorphism.mk' hp := by
    apply vertex_ext
    intro j y
    exact (vertex_mod (A := U) j (0 : Fin (a.len+1)) y).trans
      (congrArg p (collapse_vertex U a j y).symm)
  exact Ideal.Quotient.eq.mp (congrArg (fun f : D ⟶ T => f.toRingHom x) he)

private theorem collapse_ker : RingHom.ker (collapse U a).toRingHom = (ambient U a).ideal := by
  apply le_antisymm
  · intro x hx
    have h := residue U a x
    let v : U.obj →+* ambient U a := vertex U (0 : Fin (a.len+1))
    change x - v ((collapse U a).toRingHom x) ∈ _ at h
    erw [RingHom.mem_ker.mp hx, map_zero v, sub_zero] at h
    exact h
  · exact fun _ hx => (collapse U a).isDPMorphism.ideal_comp (Ideal.mem_map_of_mem (collapse U a).toRingHom hx)

end Residue

/-- The base and closed opens are both the whole affine. -/
@[expose] def whole (U : Sm) : GlobalCris.Chart site(U) where
  V := ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of ℤ))⟩
  U := ⟨⊤, isAffineOpen_top (Spec U.obj)⟩
  over := fun _ _ => trivial

private theorem base_ext (U : Sm) {B : Type} [CommRing B] (f g : (whole U).A →+* B) :
    f = g := by
  let e : (whole U).A ≃+* ℤ := (Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv
  exact RingHom.ext fun x => by
    obtain ⟨z, rfl⟩ := e.symm.surjective x
    exact RingHom.congr_fun (RingHom.ext_int (f.comp e.symm.toRingHom) (g.comp e.symm.toRingHom)) z

private theorem compatible (U : Sm) (D : DividedPowerRing.{0}) (f : (whole U).A →+* D) :
    DividedPowerRing.IsCompatible (whole U).A D f := by
  have h : (whole U).A.ideal = ⊥ := SheafOfModules.Submodule.bot_obj _ _
  have hd : (whole U).A.dividedPowers.IsDPMorphism D.dividedPowers f :=
    DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm)
      (fun _ hx => (Set.notMem_empty _ hx).elim) (fun _ hx => (Set.notMem_empty _ hx).elim)
  show ∃ δ : DividedPowers (D.ideal + (whole U).A.ideal.map f), _
  rw [Ideal.add_eq_sup, sup_eq_left.mpr hd.ideal_comp]
  exact ⟨_, hd, (DividedPowers.DPMorphism.id _).isDPMorphism⟩

section Levels
variable (U : Sm) (a : Δ) (n : ℕ+)
local notation "D" => ambient U a
local notation "K" => Masullo.System.level (pdSystem (DividedPowerRing.dividedPowers (ambient U a))) (PNat.val n)

/-- The PD structure on the actual quotient by n! J^[n]. -/
@[expose] def ring : DividedPowerRing.{0} :=
  .of (D ⧸ K) _ (pdProjection_dividedPowers D n.val).choose

/-- The canonical quotient PD morphism. -/
@[expose] def π : D ⟶ ring U a n :=
  DividedPowers.DPMorphism.mk' (pdProjection_dividedPowers D n.val).choose_spec.1

theorem π_surjective : Function.Surjective (π U a n).toRingHom :=
  Ideal.Quotient.mk_surjective (I := K)

theorem bound : (pdSystem (ring U a n).dividedPowers).level n.val = ⊥ :=
  (pdProjection_dividedPowers D n.val).choose_spec.2.2

private def ε : D →+* (whole U).base.R :=
  (Scheme.ΓSpecIso U.obj).inv.hom.comp (collapse U a).toRingHom

private theorem ker_ε : RingHom.ker (ε U a) = (ambient U a).ideal := by
  rw [← collapse_ker]
  apply Ideal.ext
  intro x
  exact (Scheme.ΓSpecIso U.obj).commRingCatIsoToRingEquiv.symm.map_eq_zero_iff

def aug : ring U a n →+* (whole U).base.R :=
  Ideal.Quotient.lift K (ε U a) (fun _ hx => RingHom.mem_ker.mp ((ker_ε U a).ge
    ((factorialLevel_one D).le ((pdSystem (ambient U a).dividedPowers).anti n.pos hx))))

private theorem ker_aug : RingHom.ker (aug U a n) = (ring U a n).ideal := by
  have h := RingHom.comap_ker (aug U a n) (π U a n).toRingHom
  rw [show (aug U a n).comp (π U a n).toRingHom = ε U a from rfl, ker_ε] at h
  exact (Ideal.map_comap_of_surjective _ (π_surjective U a n) _).symm.trans
    (congrArg (Ideal.map (π U a n).toRingHom) h)

/-- Paper: Complete I.3.4.2, p. 96. The order n thickening of the diagonal
is an object of the GB small crystalline site over the integral base. -/
@[expose] def thickening : Obj(U) :=
  let f := (algebraMap ℤ (ring U a n)).comp (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom.hom
  letI : Algebra (whole U).A (ring U a n) := f.toAlgebra
  ⟨whole U, {
    B := ring U a n
    compatible := by exact compatible U _ f
    augmentation := { toRingHom := aug U a n
                      commutes' := by exact RingHom.congr_fun (base_ext U ((aug U a n).comp f) _) }
    surjective := fun x => by
      obtain ⟨y, rfl⟩ := (Scheme.ΓSpecIso U.obj).commRingCatIsoToRingEquiv.symm.surjective x
      exact ⟨π U a n (vertex U (0 : Fin (a.len+1)) y),
        congrArg (Scheme.ΓSpecIso U.obj).inv (collapse_vertex U a 0 y)⟩
    ker_eq := by exact ker_aug U a n
    bounded := ⟨⟨n.val.factorial, Nat.factorial_pos _⟩, n, bound U a n⟩ }⟩

/-- The map from one copy of the smooth algebra. -/
@[expose] def point (k : Fin (a.len+1)) : U.obj →+* (thickening U a n).D.B :=
  (π U a n).toRingHom.comp (vertex U k)

theorem point_aug (k : Fin (a.len+1)) (x : U.obj) :
    (thickening U a n).D.augmentation (point U a n k x) = (Scheme.ΓSpecIso U.obj).inv x :=
  congrArg (Scheme.ΓSpecIso U.obj).inv (collapse_vertex U a k x)

end Levels

section Maps
variable {U : Sm} {a : Δ} {n : ℕ+} {T : Obj(U)}

theorem hom_ext {f g : T ⟶ thickening U a n}
    (w : ∀ k x, f.ring (point U a n k x) = g.ring (point U a n k x)) : f = g := by
  let p := π U a n
  have he : p ≫ (DividedPowers.DPMorphism.mk' f.pd : ring U a n ⟶ T.D.B) =
      p ≫ DividedPowers.DPMorphism.mk' g.pd := vertex_ext _ _ w
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := π_surjective U a n x
  exact congrArg (fun k => k.toRingHom y) he

/-- Restriction of functions to the closed affine open of a test object. -/
@[expose] def closedMap (U : Sm) (T : Obj(U)) : U.obj →+* T.chart.base.R :=
  ((Spec U.obj).presheaf.map (homOfLE (le_top : T.chart.U.1 ≤ ⊤)).op).hom.comp
    (Scheme.ΓSpecIso U.obj).inv.hom

private theorem testMap (T : Obj(U)) (f : ambient U a ⟶ T.D.B)
    (h : (pdSystem T.D.B.dividedPowers).level n.val = ⊥)
    (hf : ∀ (k : Fin (a.len+1)) x, T.D.augmentation (f (vertex U k x)) = closedMap U T x) :
    ∃ g : T ⟶ thickening U a n, ∀ x, g.ring (π U a n x) = f x := by
  let D := ambient U a
  let q := (π U a n).toRingHom
  let g : ring U a n →+* T.D.B :=
    Ideal.Quotient.lift ((pdSystem D.dividedPowers).level n.val) f.toRingHom
      (fun _ hx => Ideal.mem_bot.mp (h.le (pd_le f.isDPMorphism n.val hx)))
  have hg : (ring U a n).dividedPowers.IsDPMorphism T.D.B.dividedPowers g :=
    DividedPowers.IsDPMorphism.of_comp _ _ _ q g rfl (π U a n).isDPMorphism f.isDPMorphism
  refine ⟨⟨le_top, le_top, g, hg, ?_, ?_⟩, fun _ => rfl⟩
  · exact RingHom.congr_fun (base_ext U (g.comp (algebraMap (thickening U a n).chart.A (thickening U a n).D.B))
      ((algebraMap T.chart.A T.D.B).comp ((site(U)).S.scheme.presheaf.map
        (homOfLE (le_top : T.chart.V.1 ≤ ⊤)).op).hom))
  · intro b
    obtain ⟨x, rfl⟩ := π_surjective U a n b
    let v : U.obj →+* D := vertex U (0 : Fin (a.len+1))
    have hx : x - v ((collapse U a).toRingHom x) ∈ D.ideal := residue U a x
    have hz : f.toRingHom (x - v ((collapse U a).toRingHom x)) ∈
        RingHom.ker T.D.augmentation.toRingHom :=
      T.D.ker_eq.ge (f.isDPMorphism.ideal_comp (Ideal.mem_map_of_mem f.toRingHom hx))
    rw [RingHom.mem_ker, map_sub, map_sub, sub_eq_zero] at hz
    exact hz.trans (hf 0 _)

theorem lift (T : Obj(U)) (a : Δ) (n : ℕ+)
    (h : (pdSystem T.D.B.dividedPowers).level n.val = ⊥)
    (l : Fin (a.len+1) → U.obj →+* T.D.B)
    (hl : ∀ k x, T.D.augmentation (l k x) = closedMap U T x) :
    ∃ g : T ⟶ thickening U a n, ∀ k x, g.ring (point U a n k x) = l k x := by
  obtain ⟨f, hf⟩ := exists_vertexLift U (vertex_eq_tensorInclusion U) T.D.B l (by
    intro i j x
    apply Ideal.Quotient.eq.mpr
    rw [← T.D.ker_eq, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (hl i x).trans (hl j x).symm)
  obtain ⟨g, hg⟩ := testMap T (a := a) f h (fun k x =>
    (congrArg T.D.augmentation (hf k x)).trans (hl k x))
  exact ⟨g, fun k x => (hg _).trans (hf k x)⟩

end Maps

section Diagram
variable (U : Sm) {i j : Idx}

theorem transition (t : i ⟶ j) :
    ∃ g : thickening U j.1 j.2.unop ⟶ thickening U i.1 i.2.unop,
      ∀ x, g.ring (π U i.1 i.2.unop x) = π U j.1 j.2.unop ((nerveEnvelopes U).map t.1 x) := by
  let T := thickening U j.1 j.2.unop
  have h : (pdSystem T.D.B.dividedPowers).level i.2.unop.val = ⊥ :=
    le_bot_iff.mp (((pdSystem T.D.B.dividedPowers).anti
      (show j.2.unop.val ≤ i.2.unop.val from leOfHom t.2.unop)).trans (bound U j.1 j.2.unop).le)
  apply testMap T (a := i.1) ((nerveEnvelopes U).map t.1 ≫ π U j.1 j.2.unop) h
  intro k x
  have he : (nerveEnvelopes U).map t.1 (vertex U k x) = vertex U (t.1.toOrderHom k) x :=
    reindex_vertex (𝟙 U) t.1.toOrderHom k x
  refine (congrArg (fun y => T.D.augmentation (π U j.1 j.2.unop y)) he).trans
    ((point_aug U j.1 j.2.unop _ x).trans ?_)
  exact (ConcreteCategory.congr_hom ((Spec U.obj).presheaf.map_id (op ⊤)) _).symm

theorem transition_point (t : i ⟶ j) (k : Fin (i.1.len+1)) (x : U.obj) :
    (transition U t).choose.ring (point U i.1 i.2.unop k x) =
      point U j.1 j.2.unop (t.1.toOrderHom k) x :=
  ((transition U t).choose_spec (vertex U k x)).trans
    (congrArg (π U j.1 j.2.unop) (reindex_vertex (𝟙 U) t.1.toOrderHom k x))

/-- The simplicial diagram of all the positive factorial orders. -/
@[expose] def diagram : (Idx)ᵒᵖ ⥤ Obj(U) where
  obj i := thickening U i.unop.1 i.unop.2.unop
  map t := (transition U t.unop).choose
  map_id i := by exact hom_ext (fun k x => transition_point U (𝟙 i.unop) k x)
  map_comp s t := hom_ext fun k x =>
    (transition_point U (t.unop ≫ s.unop) k x).trans
      ((congrArg (transition U s.unop).choose.ring (transition_point U t.unop k x)).trans
        (transition_point U s.unop _ x)).symm

theorem diagram_map (t : i ⟶ j) (x : ambient U i.1) :
    ((diagram U).map t.op).ring (π U i.1 i.2.unop x) =
      π U j.1 j.2.unop ((nerveEnvelopes U).map t.1 x) :=
  (transition U t).choose_spec x

end Diagram

section Contraction
variable {U : Sm} {T : Obj(U)}
local notation "I(" T ")" => CostructuredArrow (Functor.op (diagram U)) (op T)
local notation "idx(" s ")" => Opposite.unop (Opposite.unop (CostructuredArrow.left s))

private def val (s : I(T)) (k : Fin ((idx(s)).1.len+1)) : U.obj →+* T.D.B :=
  s.hom.unop.ring.comp (point U (idx(s)).1 (idx(s)).2.unop k)

private theorem val_over (s : I(T)) (k : Fin ((idx(s)).1.len+1)) (x : U.obj) :
    T.D.augmentation (val s k x) = closedMap U T x :=
  (s.hom.unop.aug_comm _).trans (congrArg _ (point_aug U _ _ k x))

private def step (s t : I(T)) (θ : (idx(s)).1 ⟶ (idx(t)).1)
    (hn : (idx(t)).2.unop ≤ (idx(s)).2.unop)
    (w : ∀ k, val t (θ.toOrderHom k) = val s k) : s ⟶ t :=
  let p : idx(s) ⟶ idx(t) := (θ, (homOfLE hn).op)
  CostructuredArrow.homMk p.op.op (by
    apply Quiver.Hom.unop_inj
    refine hom_ext (fun k x => ?_)
    exact (congrArg t.hom.unop.ring (transition_point U p k x)).trans (RingHom.congr_fun (w k) x))

private theorem step_val {s t : I(T)} (p : s ⟶ t) (k : Fin ((idx(s)).1.len+1)) :
    val t (p.left.unop.unop.1.toOrderHom k) = val s k :=
  RingHom.ext fun x =>
    (congrArg t.hom.unop.ring (transition_point U p.left.unop.unop k x)).symm.trans
      (congrArg (fun g => g.unop.ring (point U (idx(s)).1 (idx(s)).2.unop k x))
        (CostructuredArrow.w p))

private theorem arrow_ext {s t : I(T)} {p q : s ⟶ t}
    (h : p.left.unop.unop.1 = q.left.unop.unop.1) : p = q := by
  apply CostructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  exact Prod.ext h (Subsingleton.elim _ _)

private def level (T : Obj(U)) : ℕ+ := T.factorial_bound.choose

private theorem reference_exists (T : Obj(U)) :
    ∃ f : U.obj →+* T.D.B, ∀ x, T.D.augmentation (f x) = closedMap U T x := by
  have : Algebra.Smooth ℤ U.obj := U.property
  let p := T.D.augmentation.toRingHom
  have hp : Function.Surjective p := T.D.surjective
  have hn : Ideal.IsLocallyNilpotent (RingHom.ker p) := by
    rw [show RingHom.ker p = _ from T.D.ker_eq]
    exact PDFrame.nil (D := T.D.B) (n := (level T).val) T.factorial_bound.choose_spec
  let e := RingHom.quotientKerEquivOfSurjective hp
  obtain ⟨f, hf⟩ := main_theorem07K4 ℤ U.obj T.D.B _ hn (e.symm.toRingHom.comp
    (closedMap U T)).toIntAlgHom
  exact ⟨f.toRingHom, fun x =>
    (RingHom.quotientKerEquivOfSurjective_apply_mk hp (f x)).symm.trans
      ((congrArg e (AlgHom.congr_fun hf x)).trans (e.apply_symm_apply _))⟩

private theorem high (T : Obj(U)) {n : ℕ+} (hn : level T ≤ n) :
    (pdSystem T.D.B.dividedPowers).level n.val = ⊥ :=
  le_bot_iff.mp (((pdSystem T.D.B.dividedPowers).anti
    (show (level T).val ≤ n.val from hn)).trans T.factorial_bound.choose_spec.le)

private def make (T : Obj(U)) (a : Δ) (n : ℕ+) (hn : level T ≤ n)
    (l : Fin (a.len+1) → U.obj →+* T.D.B)
    (hl : ∀ k x, T.D.augmentation (l k x) = closedMap U T x) : I(T) :=
  CostructuredArrow.mk (Y := op (op (a, op n))) (lift T a n (high T hn) l hl).choose.op

private theorem make_val (T : Obj(U)) (a : Δ) (n : ℕ+) (hn : level T ≤ n)
    (l : Fin (a.len+1) → U.obj →+* T.D.B)
    (hl : ∀ k x, T.D.augmentation (l k x) = closedMap U T x) (k) :
    val (make T a n hn l hl) k = l k :=
  RingHom.ext ((lift T a n (high T hn) l hl).choose_spec k)

private def refPt (T : Obj(U)) (n : ℕ+) (hn : level T ≤ n) : I(T) :=
  make T ⦋0⦌ n hn (fun _ => (reference_exists T).choose) (fun _ => (reference_exists T).choose_spec)

private theorem ref_val (n : ℕ+) (hn : level T ≤ n) (k) :
    val (refPt T n hn) k = (reference_exists T).choose :=
  make_val T ⦋0⦌ n hn _ (fun _ => (reference_exists T).choose_spec) k

private def refMap {n m : ℕ+} {hn : level T ≤ n} {hm : level T ≤ m} (h : m ≤ n) :
    refPt T n hn ⟶ refPt T m hm :=
  step _ _ (𝟙 _) h (fun k => (ref_val m hm k).trans (ref_val n hn k).symm)

private def height (s : I(T)) := max (level T) (idx(s)).2.unop

private def raised (s : I(T)) : I(T) :=
  make T (idx(s)).1 (height s) (le_max_left _ _) (val s) (val_over s)

private theorem raised_val (s : I(T)) (k) : val (raised s) k = val s k :=
  make_val T _ (height s) (le_max_left _ _) _ (val_over s) k

private def longer (s : I(T)) : Fin ((idx(s)).1.len+2) → U.obj →+* T.D.B :=
  Fin.cons (α := fun _ => U.obj →+* T.D.B) (reference_exists T).choose (val s)

private theorem longer_over (s : I(T)) (k) (x : U.obj) :
    T.D.augmentation (longer s k x) = closedMap U T x := by
  cases k using Fin.cases with
  | zero => exact (reference_exists T).choose_spec x
  | succ k => exact val_over s k x

private def both (s : I(T)) : I(T) :=
  make T ⦋(idx(s)).1.len+1⦌ (height s) (le_max_left _ _) _ (longer_over s)

private theorem both_val (s : I(T)) (k) : val (both s) k = longer s k :=
  make_val T ⦋(idx(s)).1.len+1⦌ (height s) (le_max_left _ _) _ (longer_over s) k

private def skipFirst (a : Δ) : a ⟶ ⦋a.len+1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.succ, Fin.strictMono_succ.monotone⟩

private def prepend {a b : Δ} (θ : a ⟶ b) : ⦋a.len+1⦌ ⟶ ⦋b.len+1⦌ :=
  SimplexCategory.mkHom ⟨Fin.cons 0 (fun i => (θ.toOrderHom i).succ), by
    intro i j hij
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim ((not_le.mpr (Fin.succ_pos i)) hij)
      | succ j =>
        exact Fin.succ_le_succ_iff.mpr (θ.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hij))⟩

private def origin (T : Obj(U)) : I(T) := refPt T (level T) le_rfl

private def first (s : I(T)) : I(T) := refPt T (height s) (le_max_left _ _)

private def lower (s : I(T)) : raised s ⟶ s :=
  step _ _ (𝟙 _) (le_max_right _ _) fun k => (raised_val s k).symm

private def includeTail (s : I(T)) : raised s ⟶ both s :=
  step _ _ (skipFirst _) le_rfl fun k => (both_val s k.succ).trans (raised_val s k).symm

private def includeFirst (s : I(T)) : first s ⟶ both s :=
  step _ _ (SimplexCategory.const _ _ 0) le_rfl fun k =>
    (both_val s 0).trans (ref_val (height s) (le_max_left _ _) k).symm

private def toOrigin (s : I(T)) : first s ⟶ origin T := refMap (le_max_left _ _)

/-- Every affine test admits a lift, and any two choices are connected by
the arrows of the simplex of lifts, after increasing precision. -/
theorem initial : (diagram U).op.Initial := by
  constructor
  intro Y
  let T := Y.unop
  have : Nonempty (CostructuredArrow (diagram U).op Y) := ⟨origin T⟩
  apply IsConnected.of_constant_of_preserves_morphisms
  intro α F h
  have eq (s : I(T)) : F s = F (origin T) :=
    (h (lower s)).symm.trans ((h (includeTail s)).trans
      ((h (includeFirst s)).symm.trans (h (toOrigin s))))
  exact fun s t => (eq s).trans (eq t).symm

private theorem squares {s t : I(T)} (p : s ⟶ t) :
    ∃ (u : raised s ⟶ raised t) (v : both s ⟶ both t) (w : first s ⟶ first t),
      lower s ≫ p = u ≫ lower t ∧ includeTail s ≫ v = u ≫ includeTail t ∧
      includeFirst s ≫ v = w ≫ includeFirst t ∧ toOrigin s = w ≫ toOrigin t := by
  let θ := p.left.unop.unop.1
  have hn : height t ≤ height s := max_le_max le_rfl (leOfHom p.left.unop.unop.2.unop)
  have hv (k) : val (both t) ((prepend θ).toOrderHom k) = val (both s) k := by
    refine (both_val t _).trans (Eq.trans ?_ (both_val s _).symm)
    cases k using Fin.cases with
    | zero => rfl
    | succ k => exact step_val p k
  refine ⟨step _ _ θ hn (fun k => (raised_val t _).trans
    ((step_val p k).trans (raised_val s _).symm)), step _ _ (prepend θ) hn hv,
    refMap hn, ?_, ?_, ?_, ?_⟩
  · exact arrow_ext ((Category.id_comp θ).trans (Category.comp_id θ).symm)
  · apply arrow_ext
    rfl
  · apply arrow_ext
    rfl
  · apply arrow_ext
    exact (Category.id_comp _).symm

/-- Paper: Complete I.3.4.2, p. 96. The comparison of evaluations on two
lifts is independent of the choices. This form applies to the modules
after scalar extension to the test ring, including all morphisms of lifts. -/
theorem trivialize (T : Obj(U)) {L : Type*} [Category* L] (F : I(T) ⥤ L)
    [∀ {x y} (p : x ⟶ y), IsIso (F.map p)] :
    ∃ (M : L) (e : ∀ s, F.obj s ≅ M), ∀ {s t} (p : s ⟶ t), F.map p ≫ (e t).hom = (e s).hom := by
  refine ⟨F.obj (origin T), fun s => (asIso (F.map (lower s))).symm ≪≫
    asIso (F.map (includeTail s)) ≪≫ (asIso (F.map (includeFirst s))).symm ≪≫
    asIso (F.map (toOrigin s)), ?_⟩
  intro s t p
  obtain ⟨u,v,w,hl,ha,hb,hr⟩ := squares p
  have sq {x y z b : I(T)} (f : x ⟶ y) (g : y ⟶ b) (h : x ⟶ z) (k : z ⟶ b)
      (hs : f ≫ g = h ≫ k) :
      asIso (F.map f) ≪≫ asIso (F.map g) = asIso (F.map h) ≪≫ asIso (F.map k) :=
    Iso.ext ((F.map_comp f g).symm.trans ((congrArg F.map hs).trans (F.map_comp h k)))
  exact congrArg Iso.hom (Masullo.ADIV.ChartDescent.square_chain
    _ _ _ (asIso (F.map (toOrigin s))) _ _ _ (asIso (F.map (toOrigin t)))
    _ _ _ _ (sq _ _ _ _ hl) (sq _ _ _ _ ha) (sq _ _ _ _ hb)
    ((congrArg F.map hr).trans (F.map_comp _ _)))

end Contraction
end Masullo.Complete.Crystals.ClassicalSite
