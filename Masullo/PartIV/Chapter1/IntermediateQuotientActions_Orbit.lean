module

public import Masullo.PartIV.Chapter1.IntermediateQuotientGeometry
public import Mathlib.Topology.ContinuousMap.Algebra
import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Orbit_Imports

/-! Complete §IV.1.8.3, p. 399. Tests of continuous functions on a compact
parameter, with projection and parameterized translation pullbacks. -/

public section

noncomputable section
namespace Masullo.PartIV.Chapter1.IntermediateQuotient
open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory LocalCompletion
open scoped TensorProduct
universe u

section OrbitConstruction
variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "V" => D.w.w.adicCompletionIntegers H

section

open Filter Huber
open scoped Pointwise

variable {R L : Type u} [CommRing R] [TopologicalSpace L] [CompactSpace L]
  [T2Space L] (T : UniformTateTest R)

/-- Evaluation on the ring of continuous functions with values in a test ring. -/
@[expose] def sectionEval (a : L) : C(L, T.carrier) →+* T.carrier where
  toFun f := f a
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Continuous functions with values in the plus ring of the test. -/
@[expose] def sectionPlus (L : Type u) [TopologicalSpace L] : Subring C(L, T.carrier) where
  carrier := {f | ∀ a, f a ∈ T.plus}
  zero_mem' _ := T.plus.zero_mem
  one_mem' _ := T.plus.one_mem
  add_mem' hf hg a := T.plus.add_mem (hf a) (hg a)
  neg_mem' hf a := T.plus.neg_mem (hf a)
  mul_mem' hf hg a := T.plus.mul_mem (hf a) (hg a)

/-- On a compact parameter space, functions valued in the power-bounded subring
form a bounded family. -/
theorem sectionBounded {s : Set C(L, T.carrier)}
    (hs : ∀ f ∈ s, ∀ a, f a ∈ powerBoundedSubring T.carrier) : IsBounded s := by
  have hb := (nhds (0 : T.carrier)).basis_sets.nhds_continuousMapConst (X := L)
  refine isBounded_iff.mpr fun U hU ↦ ?_
  obtain ⟨⟨K', W⟩, ⟨_, hw⟩, hsub⟩ := hb.mem_iff.mp hU
  obtain ⟨V', hv, hmul⟩ := isBounded_iff.mp (IsUniform.isBounded_powerBoundedSubring (A := T.carrier)) W hw
  refine ⟨_, hb.mem_iff.mpr ⟨(Set.univ, V'), ⟨isCompact_univ, hv⟩, Set.Subset.rfl⟩, ?_⟩
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact hsub fun a _ ↦ hmul (Set.mul_mem_mul (hf (Set.mem_univ a)) (hs g hg a))

/-- Continuous functions on a compact Hausdorff parameter space form a uniform Tate test. -/
@[expose] def sectionTest (L : Type u) [TopologicalSpace L] [CompactSpace L] [T2Space L] :
    UniformTateTest R := by
  let i : T.carrier →+* C(L, T.carrier) := ContinuousMap.C
  have hi : Continuous i := ContinuousMap.continuous_const'
  have ho : IsOpen (sectionPlus T L : Set C(L, T.carrier)) := by
    have h := ContinuousMap.isOpen_setOfPred_range_subset (X := L) T.isOpen_plus
    simp only [Set.range_subset_iff] at h
    exact h
  have hb : IsBounded (sectionPlus T L : Set C(L, T.carrier)) :=
    sectionBounded T fun _ hf a ↦ T.le_powerBounded (hf a)
  have ht := (IsTateRing.exists_isPseudoUniformizer (A := T.carrier)).choose_spec
  have ht' : IsPseudoUniformizer (i _) := ht.map (φ := i) hi
  have : IsTateRing C(L, T.carrier) := IsTateRing.of_isOpen_isBounded _ ho hb ht'
  have : IsUniform C(L, T.carrier) := by
    refine ⟨sectionBounded T fun f hf a ↦ mem_powerBoundedSubring.mpr ?_⟩
    exact IsPowerBounded.map_of_isPseudoUniformizer ht' (φ := sectionEval T a)
      (continuous_eval_const a).continuousAt hf
  have : IsUniformAddGroup C(L, T.carrier) := by
    have he := ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact (α := L) (β := T.carrier)
    exact ⟨he.uniformContinuous_iff.mpr ((he.uniformContinuous.comp uniformContinuous_fst).sub
      (he.uniformContinuous.comp uniformContinuous_snd))⟩
  refine { carrier := C(L, T.carrier)
           plus := sectionPlus T L
           isOpen_plus := ho
           le_powerBounded := ?_
           isIntegrallyClosed_plus := ?_
           algebraMapB := i.comp T.algebraMapB
           map_mem_plus := fun b _ ↦ T.map_mem_plus b }
  · intro f hf
    exact mem_powerBoundedSubring.mpr (isPowerBounded_iff.mpr
      (hb.subset (Set.range_subset_iff.mpr fun n ↦ (sectionPlus T L).pow_mem hf n)))
  · intro f hf a
    let j := ((sectionEval T a).comp (sectionPlus T L).subtype).codRestrict T.plus
      (fun h ↦ h.property a)
    exact T.isIntegrallyClosed_plus _ (hf.map_of_comp_eq j (sectionEval T a) rfl)

end

section

open Filter Huber

variable {R L : Type u} [CommRing R] [TopologicalSpace L] (T : UniformTateTest R)

private theorem sectionNilpotent (f : C(L, T.carrier)) {x : T.carrier}
    (hx : IsTopologicallyNilpotent x) (h : ∀ a, ∃ u : T.plusˣ, f a = x * (u.val : T.carrier)) :
    IsTopologicallyNilpotent f := by
  have hb := (nhds (0 : T.carrier)).basis_sets.nhds_continuousMapConst (X := L)
  refine hb.tendsto_right_iff.mpr ?_
  rintro ⟨K', W⟩ ⟨_, hw⟩
  obtain ⟨V', hv, hmul⟩ := isBounded_iff.mp
    (IsUniform.isBounded_powerBoundedSubring (A := T.carrier)) W hw
  filter_upwards [hx.eventually_mem hv] with n hn
  intro a _
  obtain ⟨u, hu⟩ := h a
  rw [pow_apply, hu, mul_pow]
  exact hmul (Set.mul_mem_mul hn (T.le_powerBounded (T.plus.pow_mem u.val.property n)))

-- The pointwise unit factors need not be chosen continuously. Their inverses
-- lie in the bounded plus ring, so the difference of two inverses tends to zero.
private theorem sectionUnit (f : C(L, T.carrier)) {x : T.carrier}
    (hx : IsUnit x) (h : ∀ a, ∃ u : T.plusˣ, f a = x * (u.val : T.carrier)) :
    IsUnit f := by
  choose u hu using h
  let v (a : L) : T.carrier := (↑(u a)⁻¹ : T.plus)
  let b (a : L) : T.carrier := (↑hx.unit⁻¹ : T.carrier) * v a
  have he (a : L) : f a * b a = 1 := by
    rw [hu, mul_mul_mul_comm, hx.mul_val_inv, one_mul]
    exact congrArg Subtype.val (u a).val_inv
  have hc : Continuous b := by
    refine continuous_iff_continuousAt.mpr fun a ↦ ?_
    have hd : Tendsto (fun y ↦ f a - f y) (nhds a) (nhds 0) :=
      sub_self (f a) ▸ (tendsto_const_nhds (x := f a)).sub (f.continuous.tendsto a)
    have ht := (IsUniform.isBounded_powerBoundedSubring (A := T.carrier)).tendsto_mul hd
      (b := v) (Eventually.of_forall fun y ↦ T.le_powerBounded (↑(u y)⁻¹ : T.plus).property)
    have heq : b = fun y ↦ b a + b a * (↑hx.unit⁻¹ : T.carrier) * ((f a - f y) * v y) := by
      funext y
      calc
        b y = b a + b a * (f a - f y) * b y := by
          rw [mul_sub, sub_mul, mul_comm (b a) (f a), he, one_mul, mul_assoc, he, mul_one,
            add_sub_cancel]
        _ = _ := by dsimp only [b]; ring
    have ht' := (tendsto_const_nhds (x := b a)).add
      ((tendsto_const_nhds (x := b a * (↑hx.unit⁻¹ : T.carrier))).mul ht)
    rw [mul_zero, add_zero] at ht'
    exact ht'.congr' (Eventually.of_forall fun y ↦ (congrFun heq y).symm)
  let g : C(L, T.carrier) := ⟨b, hc⟩
  have hfg : f * g = 1 := ContinuousMap.ext he
  exact ⟨⟨f, g, hfg, (mul_comm _ _).trans hfg⟩, rfl⟩

end

section

private theorem orbit_multiple (W : IntegralLocalTest M D.w.w) (m : ℕ+) (a : Eˣ) (ha : a ∈ D.units) :
    ∃ u : W.test.plusˣ, (translate D a W).pt.coord m = W.pt.coord m * (u.val : W.test.carrier) := by
  let : Algebra O V := D.loc.intMap.toAlgebra
  obtain ⟨b, hb⟩ := ha
  let f := series D M (b : O)
  have h0 : f.constantCoeff = 0 := ((completedAction D M).act (b : O)).zero_constantCoeff
  obtain ⟨P, hP⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hP₁ : P.constantCoeff = D.loc.intMap (b : O) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_succ_X_mul 0, ← hP]
    exact (completedAction D M).coeff_one_act (b : O)
  have hp : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (hP₁ ▸ b.isUnit.map D.loc.intMap)
  let ι : V →+* W.test.plus := W.toV.codRestrict W.test.plus W.map_plus
  obtain ⟨ψ, hψ, _, hs⟩ := chart_eval_series_plus W.test ι (W.pt.isTopologicallyNilpotent m)
  have hb' : ((b : O) : E) = (a : E) * (D.w.p : E) ^ 0 := by
    rw [pow_zero, mul_one]
    exact congrArg Units.val hb
  have htrans := translate_spec D a W 0 (b : O) hb' m
  have hseries : HasSum (fun n : ℕ ↦ W.toV (PowerSeries.coeff n f) * W.pt.coord m ^ n)
      ((translate D a W).pt.coord m : W.test.carrier) := by
    simpa only [pow_zero, PNat.mk_one, mul_one] using htrans
  obtain ⟨u, hu⟩ := hp.map ψ
  refine ⟨u, ?_⟩
  have he : (ψ f : W.test.carrier) = (translate D a W).pt.coord m := (hs f).unique hseries
  rw [← he, hP, map_mul, Subring.coe_mul, hψ, hu]

end

section

variable {L : Type u} [TopologicalSpace L] [CompactSpace L] [T2Space L]

private def parameterEvalHom (T : UniformTateTest (𝓞 H)) (l : L) :
    sectionTest T L ⟶ T where
  toRingHom := sectionEval T l
  continuous_toRingHom := (show Continuous (fun f : C(L, T.carrier) ↦ f l) from
    continuous_eval_const l)
  map_mem_plus _ hf := hf l
  commutes := rfl

private def parameterCoord (α : C(L, D.units)) (W : IntegralLocalTest M D.w.w) (n : ℕ+) :
    C(L, W.test.carrier) :=
  ⟨fun l ↦ (translate D (α l).val W).pt.coord n,
    (translate_continuous D W n).comp (continuous_subtypeVal.comp α.continuous)⟩

/-- The division coordinates on the test of continuous functions vary by the parameterized units. -/
def parameterPoint (α : C(L, D.units)) (W : IntegralLocalTest M D.w.w) :
    PuncturedTowerPoint M.action (sectionTest W.test L) where
  coord := parameterCoord α W
  isTopologicallyNilpotent n := sectionNilpotent W.test _ (W.pt.isTopologicallyNilpotent n)
    (fun l : L ↦ orbit_multiple W n (α l).val (α l).property)
  compat n r := by
    apply ContinuousMap.ext
    intro l
    have he := UniformTateTest.evalFormalEndo_map (parameterEvalHom W.test l)
      (M.action.act (r : 𝓞 F)) (parameterCoord α W (n * r))
      (sectionNilpotent W.test _ (W.pt.isTopologicallyNilpotent (n * r))
        (fun l : L ↦ orbit_multiple W (n * r) (α l).val (α l).property))
    exact ((translate D (α l).val W).pt.compat n r).trans he.symm
  punctured := by
    obtain ⟨n, hn⟩ := W.pt.exists_isUnit
    have hu := sectionUnit W.test (parameterCoord α W n) hn
      (fun l : L ↦ orbit_multiple W n (α l).val (α l).property)
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self n)) hu

variable {B : Base D} (W : X M B)

/-- The pullback of a test along the parameterized translation, with functions on the compact parameter. -/
@[expose] def parameterTest (α : C(L, D.units)) : X M B where
  test := sectionTest W.test L
  pt := parameterPoint α W.toIntegralLocalTest
  toV := ContinuousMap.C.comp W.toV
  continuous_toV := ContinuousMap.continuous_const'.comp W.continuous_toV
  map_plus b _ := W.map_plus b
  commutes := congrArg
    (RingHom.comp (ContinuousMap.C : W.test.carrier →+* C(L, W.test.carrier))) W.commutes
  coeff := ContinuousMap.C.comp W.coeff
  cont := ContinuousMap.continuous_const'.comp W.cont
  bounded b hb _ := W.bounded b hb
  comm := congrArg (RingHom.comp (ContinuousMap.C : W.test.carrier →+* C(L, W.test.carrier))) W.comm

private def parameterAt (α : C(L, D.units)) (l : L) : IntegralLocalTest.Hom
    (parameterTest W α).toIntegralLocalTest (translate D (α l).val W.toIntegralLocalTest) where
  hom := parameterEvalHom W.test l
  map_pt := rfl
  comm_toV := rfl

end

section
variable [CompactSpace D.units] {B : Base D} (W : X M B)

private def orbitEval (T : UniformTateTest (𝓞 H)) (u : D.units) : sectionTest T D.units ⟶ T :=
  parameterEvalHom T u

private def orbitTest : X M B := parameterTest W (ContinuousMap.id D.units)

private def orbitAt (a : D.units) : IntegralLocalTest.Hom
    (orbitTest W).toIntegralLocalTest (translate D a.val W.toIntegralLocalTest) :=
  parameterAt W (ContinuousMap.id D.units) a

end

section

variable [CompactSpace D.units] {B : Base D} (U : X M B)

private theorem orbit_coord_congr {W W' : IntegralLocalTest M D.w.w} (h : W = W') (n : ℕ+) :
    HEq (W.pt.coord n) (W'.pt.coord n) := by
  cases h
  rfl

private def orbitArrow (G : Subgroup Eˣ) (a : D.units) (ha : a.val ∈ G) :
    LocalCompletion.Arrow ⟨B, G⟩ (orbitTest U) (orbitTest U) where
  a := a.val
  allowed := ha
  φ :=
    { toRingHom := (ContinuousMap.compRightAlgHom U.test.carrier U.test.carrier
        (⟨fun b ↦ a * b,
          ((continuous_const (y := a.val)).mul continuous_subtypeVal).subtype_mk _⟩ : C(D.units, D.units))).toRingHom
      continuous_toRingHom := ContinuousMap.compRightAlgHom_continuous _ _ _
      map_mem_plus := fun _ hf b ↦ hf (a * b)
      commutes := rfl }
  coeff := rfl
  point := by
    apply PuncturedTowerPoint.ext
    funext n
    apply ContinuousMap.ext
    intro b
    have h := congrArg (fun p ↦ p.coord n) (translate_natural D a.val (orbitAt U b))
    exact (eq_of_heq (orbit_coord_congr (translate_mul D a.val b.val U.toIntegralLocalTest) n)).trans h.symm

end

/-- The functions on the compact unit orbit form a test, with evaluations and translations. -/
structure UnitOrbit {B : Base D} (W : X M B) where
  test : X M B
  eval : D.units → LocalCompletion.Arrow ⟨B, ⊤⟩ test W
  eval_scalar : ∀ u, (eval u).a = u.val
  eval_continuous : ∀ b, Continuous (fun u ↦ (eval u).φ.toRingHom b)
  act : D.units → LocalCompletion.Arrow ⟨B, ⊤⟩ test test
  scalar : ∀ u, (act u).a = u.val
  one : (act 1).φ = 𝟙 test.test
  mul : ∀ u v, (act (u * v)).φ = (act u).φ ≫ (act v).φ
  continuous : ∀ b, Continuous (fun u ↦ (act u).φ.toRingHom b)

/-- The stable test of continuous functions on the unit group evaluates onto the original test. -/
theorem unitOrbit_nonempty {B : Base D} (W : X M B) : Nonempty (UnitOrbit W) := by
  let : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  refine ⟨{ test := orbitTest W
            eval := fun u ↦ ⟨u.val, Subgroup.mem_top _, orbitEval W.test u, rfl, rfl⟩
            eval_scalar := fun _ ↦ rfl
            eval_continuous := fun b ↦ (b : C(D.units,W.test.carrier)).continuous
            act := fun u ↦ orbitArrow W ⊤ u (Subgroup.mem_top _)
            scalar := fun _ ↦ rfl
            one := ?_
            mul := ?_
            continuous := ?_ }⟩
  · apply UniformTateTest.Hom.ext
    apply RingHom.ext
    intro f
    apply ContinuousMap.ext
    intro b
    exact congrArg (fun c : D.units ↦ sectionEval W.test c f) (one_mul b)
  · intro u v
    apply UniformTateTest.Hom.ext
    apply RingHom.ext
    intro f
    apply ContinuousMap.ext
    intro d
    exact congrArg (fun c : D.units ↦ sectionEval W.test c f) (mul_assoc u v d)
  · intro f
    exact ContinuousMap.continuous_of_continuous_uncurry _
      ((f : C(D.units,W.test.carrier)).continuous.comp continuous_mul)


end OrbitConstruction

section ProductArrows

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
  {a : Generator D} {B : Base D}

private theorem point_one (W : X M B) : (translate D 1 W.toIntegralLocalTest).pt = W.pt := by
  obtain ⟨f, ha, hφ⟩ := (arrow_laws (Q := (⟨B, ⊤⟩ : Presentation D)) W).1
  have he := f.point.symm
  rw [ha, hφ, PuncturedTowerPoint.map_id] at he
  exact he

variable {L : Type} [TopologicalSpace L] [CompactSpace L] [T2Space L]

/-- Evaluation of the parameterized translation at a parameter, retaining its scalar label. -/
def parameterEval (W : X M B) (α : C(L,D.units)) (l : L) :
    LocalCompletion.Arrow ⟨B, ⊤⟩ (parameterTest W α) W :=
  ⟨(α l).val, Subgroup.mem_top _, parameterEvalHom W.test l, rfl, rfl⟩

theorem parameterEval_scalar (W : X M B) (α : C(L,D.units)) (l : L) :
    (parameterEval W α l).a = (α l).val := by rfl

theorem parameterEval_apply (W : X M B) (α : C(L,D.units)) (l : L)
    (r : (parameterTest W α).test.carrier) :
    (parameterEval W α l).φ.toRingHom r = (show C(L,W.test.carrier) from r).toFun l := by rfl

/-- Evaluation with the unit factor moved to the translated target test. -/
def parameterEvalShift (W : X M B) (α : C(L,D.units)) (l : L) :
    LocalCompletion.Arrow (cyclic a B) (parameterTest W α) (shift (α l) W) :=
  ⟨1, (cyclic a B).scalars.one_mem, parameterEvalHom W.test l, rfl,
    (parameterAt W α l).map_pt.trans (point_one (shift (α l) W)).symm⟩

theorem parameterEvalShift_scalar (W : X M B) (α : C(L,D.units)) (l : L) :
    (parameterEvalShift (a := a) W α l).a = 1 := by rfl

theorem parameterEvalShift_phi (W : X M B) (α : C(L,D.units)) (l : L) :
    (parameterEvalShift (a := a) W α l).φ = (parameterEval W α l).φ := by rfl

/-- The projection pullback uses the constant unit parameter. -/
@[expose] def projectionTest (W : X M B) (L : Type) [TopologicalSpace L] [CompactSpace L] [T2Space L] : X M B :=
  parameterTest W (ContinuousMap.const L (1 : D.units))

/-- Evaluation of the projection pullback is an ordinary arrow. -/
def projectionEval (W : X M B) (l : L) : LocalCompletion.Arrow (cyclic a B) (projectionTest W L) W :=
  let f := parameterEval W (ContinuousMap.const L (1 : D.units)) l
  ⟨1, (cyclic a B).scalars.one_mem, f.φ, f.coeff, f.point⟩

private def constantHom (T : UniformTateTest (𝓞 H)) (L : Type)
    [TopologicalSpace L] [CompactSpace L] [T2Space L] : T ⟶ sectionTest T L where
  toRingHom := ContinuousMap.C
  continuous_toRingHom := ContinuousMap.continuous_const'
  map_mem_plus _ h _ := h
  commutes := rfl

private def projectionConstant (W : X M B) (L : Type) [TopologicalSpace L] [CompactSpace L] [T2Space L] :
    LocalCompletion.Arrow (cyclic a B) W (projectionTest W L) := by
  refine ⟨1, (cyclic a B).scalars.one_mem, constantHom W.test L, rfl, ?_⟩
  refine Eq.trans ?_ (point_one (projectionTest W L)).symm
  apply PuncturedTowerPoint.ext
  funext n
  apply ContinuousMap.ext
  intro l
  exact congrArg (fun p ↦ p.coord n) (point_one W).symm

variable {L' : Type} [TopologicalSpace L'] [CompactSpace L'] [T2Space L']

/-- Reindexing the parameter gives an ordinary transition of product tests. -/
def parameterRestrict (W : X M B) (α : C(L,D.units)) (θ : C(L',L)) :
    LocalCompletion.Arrow (cyclic a B) (parameterTest W α) (parameterTest W (α.comp θ)) where
  a := 1
  allowed := (cyclic a B).scalars.one_mem
  φ :=
    { toRingHom := (ContinuousMap.compRightAlgHom W.test.carrier W.test.carrier θ).toRingHom
      continuous_toRingHom := ContinuousMap.compRightAlgHom_continuous _ _ _
      map_mem_plus := fun _ hf l ↦ hf (θ l)
      commutes := rfl }
  coeff := rfl
  point := by
    refine Eq.trans ?_ (point_one (parameterTest W (α.comp θ))).symm
    apply PuncturedTowerPoint.ext
    funext n
    apply ContinuousMap.ext
    intro l
    rfl

theorem parameterRestrict_scalar (W : X M B) (α : C(L,D.units)) (θ : C(L',L)) :
    (parameterRestrict (a := a) W α θ).a = 1 := by rfl

theorem parameterRestrict_ringHom (W : X M B) (α : C(L,D.units)) (θ : C(L',L)) :
    (parameterRestrict (a := a) W α θ).φ.toRingHom =
      (ContinuousMap.compRightAlgHom W.test.carrier W.test.carrier θ).toRingHom := by rfl

theorem parameterRestrict_eval (W : X M B) (α : C(L,D.units)) (θ : C(L',L)) (l : L') :
    (parameterEval W α (θ l)).φ = (parameterRestrict (a := a) W α θ).φ ≫
      (parameterEval W (α.comp θ) l).φ := by
  apply UniformTateTest.Hom.ext
  apply RingHom.ext
  intro x
  rfl

/-- A continuous family of arrows whose label is the given parameter bundles into
an ordinary arrow into the action product test. -/
def parameterBundle {Y Z : X M B} (α : C(L,D.units))
    (f : L → LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z) (hs : ∀ l, (f l).a = (α l).val)
    (hf : ∀ b, Continuous (fun l ↦ (f l).φ.toRingHom b)) :
    LocalCompletion.Arrow (cyclic a B) Y (parameterTest Z α) where
  a := 1
  allowed := (cyclic a B).scalars.one_mem
  φ :=
    { toRingHom :=
        { toFun := fun b ↦ (⟨_, hf b⟩ : C(L, Z.test.carrier))
          map_zero' := ContinuousMap.ext fun l ↦ map_zero (f l).φ.toRingHom
          map_one' := ContinuousMap.ext fun l ↦ map_one (f l).φ.toRingHom
          map_add' := fun x y ↦ ContinuousMap.ext fun l ↦ map_add (f l).φ.toRingHom x y
          map_mul' := fun x y ↦ ContinuousMap.ext fun l ↦ map_mul (f l).φ.toRingHom x y }
      continuous_toRingHom := ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_varying_test_map (fun p : Y.test.carrier × L ↦ (f p.2).φ)
          (fun b ↦ (hf b).comp continuous_snd) Prod.fst continuous_fst)
      map_mem_plus := fun b hb l ↦ (f l).φ.map_mem_plus b hb
      commutes := RingHom.ext fun b ↦ ContinuousMap.ext fun l ↦ RingHom.congr_fun (f l).φ.commutes b }
  coeff := RingHom.ext fun b ↦ ContinuousMap.ext fun l ↦ RingHom.congr_fun (f l).coeff b
  point := by
    refine Eq.trans ?_ (point_one (parameterTest Z α)).symm
    apply PuncturedTowerPoint.ext
    funext n
    apply ContinuousMap.ext
    intro l
    have hp := (f l).point
    rw [hs l] at hp
    exact congrArg (fun p ↦ p.coord n) hp

theorem parameterBundle_scalar {Y Z : X M B} (α : C(L,D.units))
    (f : L → LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z) (hs : ∀ l, (f l).a = (α l).val)
    (hf : ∀ b, Continuous (fun l ↦ (f l).φ.toRingHom b)) :
    (parameterBundle (a := a) α f hs hf).a = 1 := by rfl

theorem parameterBundle_eval {Y Z : X M B} (α : C(L,D.units))
    (f : L → LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z) (hs : ∀ l, (f l).a = (α l).val)
    (hf : ∀ b, Continuous (fun l ↦ (f l).φ.toRingHom b)) (l : L) :
    (f l).φ = (parameterBundle (a := a) α f hs hf).φ ≫ (parameterEval Z α l).φ := by
  apply UniformTateTest.Hom.ext
  apply RingHom.ext
  intro b
  rfl

private theorem cover_pull_smul (T : Cover M (cyclic a B)) {Y Z : X M B}
    (f : LocalCompletion.Arrow (cyclic a B) Y Z) (r : Y.test.carrier) (x : (T.alg Y).obj) :
    T.pull f (r • x) = f.φ.toRingHom r • T.pull f x := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := T.descent.cartesian f
  rw [← he, ← he, ← map_smul]
  calc
    _ = e ((r • (1 : Z.test.carrier)) ⊗ₜ[Y.test.carrier] x) := congrArg e (TensorProduct.tmul_smul _ _ _)
    _ = _ := by rw [Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl

/-- Evaluation on sections of the projection pullback is continuous in the parameter. -/
theorem projectionEval_continuous (T : Cover M (cyclic a B)) (W : X M B)
    (z : (T.alg (projectionTest W L)).obj) :
    letI := moduleTopology W.test.carrier (T.alg W).obj
    Continuous (fun l : L ↦ T.pull (projectionEval W l) z) := by
  let := moduleTopology W.test.carrier (T.alg W).obj
  have := IsModuleTopology.toContinuousAdd W.test.carrier (T.alg W).obj
  let j := projectionConstant (a := a) W L
  let := j.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := T.descent.cartesian j
  obtain ⟨w, rfl⟩ := e.surjective z
  induction w using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨k, hk, hk'⟩ := (arrow_laws (Q := cyclic a B) W).1
    have h (l : L) := T.descent.composition j (projectionEval W l) k
      (hk.trans (one_mul _).symm) hk'
    have hi (l : L) := (RingHom.congr_fun (h l).symm x).trans
      (RingHom.congr_fun (T.descent.identity k hk hk') x)
    let r' : C(L,W.test.carrier) := r
    refine (r'.continuous.smul (continuous_const (y := x))).congr fun l ↦ ?_
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, he]
    exact (congrArg (r' l • ·) (hi l).symm).trans
      (cover_pull_smul T (projectionEval W l) r (T.pull j x)).symm
  | add x y hx hy => simp only [map_add]; exact hx.add hy

end ProductArrows
section ProductMap

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
  {a : Generator D} {B : Base D}
  {L : Type} [TopologicalSpace L] [CompactSpace L] [T2Space L]

/-- Apply a cyclic transition on each fibre of a parameterized test. -/
def parameterMap (α : C(L,D.units)) {Y Z : X M B}
    (f : LocalCompletion.Arrow (cyclic a B) Y Z) :
    LocalCompletion.Arrow (cyclic a B) (parameterTest Y α) (parameterTest Z α) where
  a := f.a
  allowed := f.allowed
  φ :=
    { toRingHom := f.φ.toRingHom.compLeftContinuous L f.φ.continuous_toRingHom
      continuous_toRingHom := ContinuousMap.continuous_of_continuous_uncurry _
        (f.φ.continuous_toRingHom.comp (continuous_eval : Continuous fun p : C(L,Y.test.carrier) × L ↦ p.1 p.2))
      map_mem_plus := fun _ hx l ↦ f.φ.map_mem_plus _ (hx l)
      commutes := RingHom.ext fun b ↦ ContinuousMap.ext fun _ ↦ RingHom.congr_fun f.φ.commutes b }
  coeff := RingHom.ext fun b ↦ ContinuousMap.ext fun _ ↦ RingHom.congr_fun f.coeff b
  point := by
    apply PuncturedTowerPoint.ext
    funext n
    apply ContinuousMap.ext
    intro l
    have h := shift_point a (α l) f
    have he := translate_natural D f.a (parameterAt Z α l)
    exact (congrArg (fun p ↦ p.coord n) h).trans (congrArg (fun p ↦ p.coord n) he).symm

theorem parameterMap_scalar (α : C(L,D.units)) {Y Z : X M B}
    (f : LocalCompletion.Arrow (cyclic a B) Y Z) : (parameterMap α f).a = f.a := by rfl

theorem parameterMap_evalShift (α : C(L,D.units)) {Y Z : X M B}
    (f : LocalCompletion.Arrow (cyclic a B) Y Z) (l : L) :
    (parameterMap α f).φ ≫ (parameterEvalShift Z α l).φ =
      (parameterEvalShift Y α l).φ ≫ (shiftArrow a (α l) f).φ := by
  apply UniformTateTest.Hom.ext
  apply RingHom.ext
  intro x
  rfl

theorem projectionMap_eval {Y Z : X M B} (f : LocalCompletion.Arrow (cyclic a B) Y Z) (l : L) :
    (parameterMap (ContinuousMap.const L (1 : D.units)) f).φ ≫ (projectionEval Z l).φ =
      (projectionEval Y l).φ ≫ f.φ := by
  apply UniformTateTest.Hom.ext
  apply RingHom.ext
  intro x
  rfl

/-- The evaluation arrow on a parameter with trivial unit label is cyclic. -/
def parameterEvalOne (W : X M B) (α : C(L,D.units)) (l : L) (h : α l = 1) :
    LocalCompletion.Arrow (cyclic a B) (parameterTest W α) W :=
  let f := parameterEval W α l
  ⟨f.a, by rw [parameterEval_scalar, h]; exact Subgroup.one_mem _, f.φ, f.coeff, f.point⟩

theorem parameterEvalOne_scalar (W : X M B) (α : C(L,D.units)) (l : L) (h : α l = 1) :
    (parameterEvalOne (a := a) W α l h).a = 1 := by
  rw [parameterEvalOne, parameterEval_scalar, h]
  rfl

theorem parameterEvalOne_phi (W : X M B) (α : C(L,D.units)) (l : L) (h : α l = 1) :
    (parameterEvalOne (a := a) W α l h).φ = (parameterEvalShift (a := a) W α l).φ := by rfl

theorem parameterEvalOne_restrict {L' : Type} [TopologicalSpace L'] [CompactSpace L'] [T2Space L']
    (W : X M B) (α : C(L,D.units)) (θ : C(L',L)) (l : L') (h : α (θ l) = 1) :
    (parameterEvalOne (a := a) W α (θ l) h).φ = (parameterRestrict (a := a) W α θ).φ ≫
      (parameterEvalOne (a := a) W (α.comp θ) l h).φ := by
  exact (parameterEvalOne_phi W α (θ l) h).trans ((parameterEvalShift_phi W α (θ l)).trans
    ((parameterRestrict_eval W α θ l).trans (congrArg ((parameterRestrict (a := a) W α θ).φ ≫ ·)
      ((parameterEvalOne_phi W (α.comp θ) l h).trans (parameterEvalShift_phi W (α.comp θ) l)).symm)))

theorem projectionEval_scalar (W : X M B) (l : L) : (projectionEval (a := a) W l).a = 1 := by rfl

theorem projectionEval_ringHom (W : X M B) (α : C(L,D.units)) (l : L) :
    (projectionEval (a := a) W l).φ.toRingHom = (parameterEvalShift (a := a) W α l).φ.toRingHom := by
  apply RingHom.ext
  intro x
  rfl

theorem projectionEval_restrict {L' : Type} [TopologicalSpace L'] [CompactSpace L'] [T2Space L']
    (W : X M B) (θ : C(L',L)) (l : L') :
    (projectionEval (a := a) W (θ l)).φ =
      (parameterRestrict (a := a) W (ContinuousMap.const L (1 : D.units)) θ).φ ≫
        (projectionEval (a := a) W l).φ := by
  apply UniformTateTest.Hom.ext
  apply RingHom.ext
  intro x
  rfl

theorem parameterEvalShift_surjective (W : X M B) (α : C(L,D.units)) (l : L) :
    Function.Surjective (parameterEvalShift (a := a) W α l).φ.toRingHom := by
  intro x
  exact ⟨ContinuousMap.const L x, rfl⟩

end ProductMap
end Masullo.PartIV.Chapter1.IntermediateQuotient
