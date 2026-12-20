module

public import Masullo.PartIV.Chapter1.LocalCompletionQuotients
import Masullo.PartIV.Chapter1.LocalCompletionRestriction_Imports

/-! Complete IV.1.6 (2026-12-13), restriction, density and germs (pp. 391–394). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V

/-- Maps of presentations, in the geometric direction. -/
structure Map (P Q : Presentation D) where
  coeff : Change Q.base P.base
  le : P.scalars ≤ Q.scalars

variable {P Q : Presentation D} (i : Map P Q)

/-- Forget the extra coefficients without changing the division coordinates. -/
@[expose] def Map.onTest (U : X M P.base) : X M Q.base where
  toIntegralLocalTest := U.toIntegralLocalTest
  coeff := U.coeff.comp i.coeff.hom
  cont := U.cont.comp i.coeff.cont
  bounded b h := U.bounded _ (i.coeff.bounded b h)
  comm := (congrArg U.coeff.comp i.coeff.comm).trans U.comm

/-- The same scalar and underlying affinoid morphism after restriction. -/
@[expose] def Map.onArrow {U W : X M P.base} (f : Arrow P U W) :
    Arrow Q (i.onTest U) (i.onTest W) where
  a := f.a
  allowed := i.le f.allowed
  φ := f.φ
  coeff := congrArg (fun t ↦ t.comp i.coeff.hom) f.coeff
  point := f.point

/-- Restriction on the actual section algebras and all their transition maps. -/
@[expose] def Map.family (Y : Cover M Q) : Family M P where
  alg U := Y.alg (i.onTest U)
  pull f := Y.pull (i.onArrow f)

-- Take the orbit of a test under the compact open unit group. Functions on that
-- group carry the translation action, and the coefficient maps are constant.

section

open Filter Huber
open scoped Pointwise

variable {R L : Type u} [CommRing R] [TopologicalSpace L] [CompactSpace L]
  [T2Space L] (T : UniformTateTest R)

private def sectionEval (a : L) : C(L, T.carrier) →+* T.carrier where
  toFun f := f a
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def sectionPlus (L : Type u) [TopologicalSpace L] : Subring C(L, T.carrier) where
  carrier := {f | ∀ a, f a ∈ T.plus}
  zero_mem' _ := T.plus.zero_mem
  one_mem' _ := T.plus.one_mem
  add_mem' hf hg a := T.plus.add_mem (hf a) (hg a)
  neg_mem' hf a := T.plus.neg_mem (hf a)
  mul_mem' hf hg a := T.plus.mul_mem (hf a) (hg a)

private theorem sectionBounded {s : Set C(L, T.carrier)}
    (hs : ∀ f ∈ s, ∀ a, f a ∈ powerBoundedSubring T.carrier) : IsBounded s := by
  have hb := (nhds (0 : T.carrier)).basis_sets.nhds_continuousMapConst (X := L)
  refine isBounded_iff.mpr fun U hU ↦ ?_
  obtain ⟨⟨K', W⟩, ⟨_, hw⟩, hsub⟩ := hb.mem_iff.mp hU
  obtain ⟨V', hv, hmul⟩ := isBounded_iff.mp (IsUniform.isBounded_powerBoundedSubring (A := T.carrier)) W hw
  refine ⟨_, hb.mem_iff.mpr ⟨(Set.univ, V'), ⟨isCompact_univ, hv⟩, Set.Subset.rfl⟩, ?_⟩
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact hsub fun a _ ↦ hmul (Set.mul_mem_mul (hf (Set.mem_univ a)) (hs g hg a))

private def sectionTest (L : Type u) [TopologicalSpace L] [CompactSpace L] [T2Space L] :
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

variable [CompactSpace D.units]

private def orbitEval (T : UniformTateTest (𝓞 H)) (a : D.units) :
    sectionTest T D.units ⟶ T where
  toRingHom := sectionEval T a
  continuous_toRingHom := (show Continuous (fun f : C(D.units, T.carrier) ↦ f a) from
    continuous_eval_const a)
  map_mem_plus _ hf := hf a
  commutes := rfl

private def orbitCoord (W : IntegralLocalTest M D.w.w) (n : ℕ+) :
    C(D.units, W.test.carrier) :=
  ⟨fun a ↦ (translate D a.val W).pt.coord n,
    (translate_continuous D W n).comp continuous_subtypeVal⟩

private def orbitPoint (W : IntegralLocalTest M D.w.w) :
    PuncturedTowerPoint M.action (sectionTest W.test D.units) where
  coord := orbitCoord (D := D) W
  isTopologicallyNilpotent n := sectionNilpotent W.test _ (W.pt.isTopologicallyNilpotent n)
    (fun a : D.units ↦ orbit_multiple W n a.val a.property)
  compat n r := by
    apply ContinuousMap.ext
    intro a
    have he := UniformTateTest.evalFormalEndo_map (orbitEval (D := D) W.test a)
      (M.action.act (r : 𝓞 F)) (orbitCoord (D := D) W (n * r))
      (sectionNilpotent W.test _ (W.pt.isTopologicallyNilpotent (n * r))
        (fun b : D.units ↦ orbit_multiple W (n * r) b.val b.property))
    exact ((translate D a.val W).pt.compat n r).trans he.symm
  punctured := by
    obtain ⟨n, hn⟩ := W.pt.exists_isUnit
    have hu := sectionUnit W.test (orbitCoord (D := D) W n) hn
      (fun a ↦ orbit_multiple W n a.val a.property)
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self n)) hu

variable {B : Base D} (U : X M B)

private def orbitTest : X M B where
  test := sectionTest U.test D.units
  pt := orbitPoint U.toIntegralLocalTest
  toV := ContinuousMap.C.comp U.toV
  continuous_toV := ContinuousMap.continuous_const'.comp U.continuous_toV
  map_plus b _ := U.map_plus b
  commutes := congrArg
    (RingHom.comp (ContinuousMap.C : U.test.carrier →+* C(D.units, U.test.carrier))) U.commutes
  coeff := ContinuousMap.C.comp U.coeff
  cont := ContinuousMap.continuous_const'.comp U.cont
  bounded b hb _ := U.bounded b hb
  comm := congrArg (RingHom.comp (ContinuousMap.C : U.test.carrier →+* C(D.units, U.test.carrier))) U.comm

private def orbitAt (a : D.units) : IntegralLocalTest.Hom
    (orbitTest U).toIntegralLocalTest (translate D a.val U.toIntegralLocalTest) where
  hom := orbitEval U.test a
  map_pt := rfl
  comm_toV := rfl

end

section

variable [CompactSpace D.units] {B : Base D} (U : X M B)

private theorem orbit_coord_congr {W W' : IntegralLocalTest M D.w.w} (h : W = W') (n : ℕ+) :
    HEq (W.pt.coord n) (W'.pt.coord n) := by
  cases h
  rfl

private def orbitArrow (G : Subgroup Eˣ) (a : D.units) (ha : a.val ∈ G) :
    Arrow ⟨B, G⟩ (orbitTest U) (orbitTest U) where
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

private def orbitStable (J : Subgroup Eˣ) : Stable ⟨B, J⟩ (orbitTest U) where
  group := D.units.comap J.subtype
  isOpen := D.density.2.2.1.preimage continuous_subtypeVal
  act a := orbitArrow U J ⟨a.val.val, a.property⟩ a.val.property
  scalar _ := rfl
  one := by
    apply UniformTateTest.Hom.ext
    apply RingHom.ext
    intro f
    apply ContinuousMap.ext
    intro b
    exact congrArg (fun c : D.units ↦ sectionEval U.test c f) (one_mul b)
  mul a b := by
    apply UniformTateTest.Hom.ext
    apply RingHom.ext
    intro f
    apply ContinuousMap.ext
    intro d
    exact congrArg (fun c : D.units ↦ sectionEval U.test c f)
      (mul_assoc (⟨a.val.val, a.property⟩ : D.units) ⟨b.val.val, b.property⟩ d)
  continuous f := by
    let G := D.units.comap J.subtype
    let i : G → D.units := fun a ↦ ⟨a.val.val, a.property⟩
    have hi : Continuous i := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact ContinuousMap.continuous_of_continuous_uncurry _
      ((f : C(D.units, U.test.carrier)).continuous.comp
        (((continuous_subtypeVal.comp (hi.comp continuous_fst)).mul
          (continuous_subtypeVal.comp continuous_snd)).subtype_mk _))

end

section

variable {U W : X M Q.base} (Y : Cover M Q)

private theorem pull_smul (f : Arrow Q U W) (r : U.test.carrier) (x : (Y.alg U).obj) :
    Y.pull f (r • x) = f.φ.toRingHom r • Y.pull f x := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  rw [← he, ← he, ← map_smul]
  calc
    _ = e ((r • (1 : W.test.carrier)) ⊗ₜ[U.test.carrier] x) :=
      congrArg e (TensorProduct.tmul_smul _ _ _)
    _ = _ := by rw [Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl

private theorem pull_induction (f : Arrow Q U W) {p : (Y.alg W).obj → Prop}
    (ha : ∀ x y, p x → p y → p (x + y))
    (ht : ∀ (r : W.test.carrier) x, p (r • Y.pull f x)) (z : (Y.alg W).obj) : p z := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  obtain ⟨w, rfl⟩ := e.surjective z
  induction w using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul r x =>
    have h := ht r x
    rwa [← he, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h

private theorem pull_continuous (f : Arrow Q U W) :
    let := moduleTopology U.test.carrier (Y.alg U).obj
    let := moduleTopology W.test.carrier (Y.alg W).obj
    Continuous (Y.pull f) := by
  let := moduleTopology U.test.carrier (Y.alg U).obj
  let := moduleTopology W.test.carrier (Y.alg W).obj
  have := IsModuleTopology.toContinuousAdd W.test.carrier (Y.alg W).obj
  let l : (Y.alg U).obj →ₛₗ[f.φ.toRingHom] (Y.alg W).obj :=
    ⟨(Y.pull f).toAddMonoidHom, pull_smul Y f⟩
  exact IsModuleTopology.continuous_of_linearMapₛₗ f.φ.continuous_toRingHom l

private theorem pull_vary {L : Type u} [TopologicalSpace L] (f : L → Arrow Q U W)
    (hφ : ∀ b : C(L, U.test.carrier), Continuous (fun a ↦ (f a).φ.toRingHom (b a)))
    (hc : ∀ x, letI := moduleTopology W.test.carrier (Y.alg W).obj
      Continuous (fun a ↦ Y.pull (f a) x)) (z : L → (Y.alg U).obj)
    (hz : letI := moduleTopology U.test.carrier (Y.alg U).obj
          Continuous z) :
    let := moduleTopology W.test.carrier (Y.alg W).obj
    Continuous (fun a ↦ Y.pull (f a) (z a)) := by
  let := moduleTopology U.test.carrier (Y.alg U).obj
  let := moduleTopology W.test.carrier (Y.alg W).obj
  have := IsModuleTopology.toContinuousAdd W.test.carrier (Y.alg W).obj
  have : Module.FinitePresentation U.test.carrier (Y.alg U).obj :=
    .of_finite_of_finitePresentation _ _
  have : Module.Projective U.test.carrier (Y.alg U).obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, p, j, _, _, hj⟩ := Module.Finite.exists_comp_eq_id_of_projective U.test.carrier (Y.alg U).obj
  let b (i : Fin n) : C(L, U.test.carrier) := ⟨fun a ↦ j (z a) i,
    (continuous_apply i).comp ((IsModuleTopology.continuous_of_linearMap j).comp hz)⟩
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    (hφ (b i)).smul (hc (p (Pi.single i 1)))).congr fun a ↦ ?_
  have he : ∑ i, b i a • Pi.single i (1 : U.test.carrier) = j (z a) := by
    ext t
    simp [Finset.sum_apply, Pi.single_apply, b]
  calc
    _ = Y.pull (f a) (p (∑ i, b i a • Pi.single i (1 : U.test.carrier))) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, pull_smul]; rfl
    _ = _ := by rw [he]; exact congrArg (Y.pull (f a)) (LinearMap.congr_fun hj (z a))

end

section

open Filter Huber
open scoped Pointwise

variable {L : Type u} [TopologicalSpace L] {U W : X M Q.base}

/-- Pointwise continuity of a family of bounded maps implies joint continuity.
Near any parameter one small unit works for the entire neighbourhood. -/
private theorem vary_test {R : Type u} [CommRing R] {S T : UniformTateTest R}
    (f : L → (S ⟶ T)) (hf : ∀ b, Continuous (fun a ↦ (f a).toRingHom b))
    (x : L → S.carrier) (hx : Continuous x) :
    Continuous (fun a ↦ (f a).toRingHom (x a)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hd : Tendsto (fun b ↦ (f b).toRingHom (x b - x a)) (nhds a) (nhds 0) := by
    intro s hs
    rw [Filter.mem_map]
    obtain ⟨V', hv, hm⟩ := isBounded_iff.mp
      (IsUniform.isBounded_powerBoundedSubring (A := T.carrier)) s hs
    obtain ⟨t, hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := S.carrier)
    have ht := hu.isUnit
    have hn := hu.isTopologicallyNilpotent
    obtain ⟨V'', hsub, ho, h0⟩ := mem_nhds_iff.mp hv
    obtain ⟨n, hn'⟩ := ((hn.map (f a).continuous_toRingHom).eventually_mem
      (ho.mem_nhds h0)).exists
    have hn'' : (f a).toRingHom (t ^ n) ∈ V'' := by rw [map_pow]; exact hn'
    have hz : (0 : S.carrier) ∈ (ht.unit ^ n) • (S.plus : Set S.carrier) :=
      ⟨0, S.plus.zero_mem, smul_zero _⟩
    have hlim := (hx.sub (continuous_const (y := x a))).tendsto a
    simp only [Pi.sub_apply, sub_self] at hlim
    filter_upwards [(hf _).continuousAt.preimage_mem_nhds (ho.mem_nhds hn''),
      hlim.eventually_mem ((S.isOpen_plus.smul _).mem_nhds hz)] with b hb hb'
    obtain ⟨y, hy, he⟩ := hb'
    have he' : t ^ n * y = x b - x a := he
    rw [Set.mem_preimage]
    rw [← he', map_mul]
    exact hm (Set.mul_mem_mul (hsub hb) (T.le_powerBounded ((f b).map_mem_plus _ hy)))
  have h := hd.add ((hf (x a)).tendsto a)
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun b ↦ by rw [map_sub, sub_add_cancel])

private theorem point_one (W : X M Q.base) :
    (translate D 1 W.toIntegralLocalTest).pt = W.pt := by
  obtain ⟨f, ha, hφ⟩ := (arrow_laws (Q := Q) W).1
  have he := f.point.symm
  rw [ha, hφ, PuncturedTowerPoint.map_id] at he
  exact he

variable [CompactSpace L] [T2Space L]

private def constantHom (T : UniformTateTest (𝓞 H)) (L : Type u)
    [TopologicalSpace L] [CompactSpace L] [T2Space L] : T ⟶ sectionTest T L where
  toRingHom := ContinuousMap.C
  continuous_toRingHom := ContinuousMap.continuous_const'
  map_mem_plus _ h _ := h
  commutes := rfl

private def constantTest (W : X M Q.base) (L : Type u)
    [TopologicalSpace L] [CompactSpace L] [T2Space L] : X M Q.base where
  test := sectionTest W.test L
  pt := W.pt.map (constantHom W.test L)
  toV := ContinuousMap.C.comp W.toV
  continuous_toV := ContinuousMap.continuous_const'.comp W.continuous_toV
  map_plus b _ := W.map_plus b
  commutes := congrArg (RingHom.comp (ContinuousMap.C : W.test.carrier →+* C(L, W.test.carrier))) W.commutes
  coeff := ContinuousMap.C.comp W.coeff
  cont := ContinuousMap.continuous_const'.comp W.cont
  bounded b hb _ := W.bounded b hb
  comm := congrArg (RingHom.comp (ContinuousMap.C : W.test.carrier →+* C(L, W.test.carrier))) W.comm

private def sectionArrow (W : X M Q.base) (a : L) : Arrow Q (constantTest (Q := Q) W L) W where
  a := 1
  allowed := Q.scalars.one_mem
  φ := ⟨sectionEval W.test a,
    (show Continuous (fun f : C(L, W.test.carrier) ↦ f a) from continuous_eval_const a), fun _ h ↦ h a, rfl⟩
  coeff := rfl
  point := (point_one (Q := Q) W).symm

private def bundleArrow (f : L → Arrow Q U W) (h : ∀ a, (f a).a = 1)
    (hf : ∀ b, Continuous (fun a ↦ (f a).φ.toRingHom b)) :
    Arrow Q U (constantTest (Q := Q) W L) where
  a := 1
  allowed := Q.scalars.one_mem
  φ :=
    { toRingHom :=
        { toFun := fun b ↦ (⟨_, hf b⟩ : C(L, W.test.carrier))
          map_zero' := ContinuousMap.ext fun a ↦ map_zero (f a).φ.toRingHom
          map_one' := ContinuousMap.ext fun a ↦ map_one (f a).φ.toRingHom
          map_add' := fun x y ↦ ContinuousMap.ext fun a ↦ map_add (f a).φ.toRingHom x y
          map_mul' := fun x y ↦ ContinuousMap.ext fun a ↦ map_mul (f a).φ.toRingHom x y }
      continuous_toRingHom := ContinuousMap.continuous_of_continuous_uncurry _
        (vary_test (fun p : U.test.carrier × L ↦ (f p.2).φ)
          (fun b ↦ (hf b).comp continuous_snd) Prod.fst continuous_fst)
      map_mem_plus := fun b hb a ↦ (f a).φ.map_mem_plus b hb
      commutes := RingHom.ext fun b ↦ ContinuousMap.ext fun a ↦ RingHom.congr_fun (f a).φ.commutes b }
  coeff := RingHom.ext fun b ↦ ContinuousMap.ext fun a ↦ RingHom.congr_fun (f a).coeff b
  point := by
    rw [point_one (Q := Q)]
    apply PuncturedTowerPoint.ext
    funext n
    apply ContinuousMap.ext
    intro a
    have hp := (f a).point
    rw [h a, point_one (Q := Q)] at hp
    exact congrArg (fun p ↦ p.coord n) hp

end

section

variable {L : Type u} [TopologicalSpace L] {U W : X M Q.base} (Y : Cover M Q)

private theorem section_continuous [CompactSpace L] [T2Space L]
    (z : (Y.alg (constantTest (Q := Q) W L)).obj) :
    letI := moduleTopology W.test.carrier (Y.alg W).obj
    Continuous (fun a : L ↦ Y.pull (sectionArrow W a) z) := by
  let := moduleTopology W.test.carrier (Y.alg W).obj
  have := IsModuleTopology.toContinuousAdd W.test.carrier (Y.alg W).obj
  let j : Arrow Q W (constantTest (Q := Q) W L) :=
    ⟨1, Q.scalars.one_mem, constantHom W.test L, rfl, (point_one (Q := Q) _).symm⟩
  refine pull_induction Y j (p := fun x ↦ Continuous (fun a : L ↦
    Y.pull (sectionArrow W a) x)) ?_ ?_ z
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy
  · intro b x
    obtain ⟨e, he, hφ⟩ := (arrow_laws (Q := Q) W).1
    refine ((b : C(L, W.test.carrier)).continuous.smul (continuous_const (y := x))).congr fun a ↦ ?_
    have h := Y.descent.composition j (sectionArrow W a) e (he.trans (one_mul _).symm) hφ
    rw [Y.descent.identity e he hφ] at h
    rw [pull_smul]
    exact congrArg (fun y ↦ sectionEval W.test a b • y) (RingHom.congr_fun h x)

private theorem unit_label_continuous [T2Space L] [CompactlyCoherentSpace L]
    (f : L → Arrow Q U W) (h : ∀ a, (f a).a = 1)
    (hf : ∀ b, Continuous (fun a ↦ (f a).φ.toRingHom b)) (x : (Y.alg U).obj) :
    letI := moduleTopology W.test.carrier (Y.alg W).obj
    Continuous (fun a ↦ Y.pull (f a) x) := by
  let := moduleTopology W.test.carrier (Y.alg W).obj
  apply CompactlyCoherentSpace.isCoherentWith.continuous_iff.mpr
  intro s hs
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  apply continuousOn_iff_continuous_domRestrict.mpr
  let j := bundleArrow (fun a : s ↦ f a.val) (fun a ↦ h _) (fun b ↦ (hf b).comp continuous_subtypeVal)
  refine (section_continuous Y (Y.pull j x)).congr fun a ↦ ?_
  exact (RingHom.congr_fun (Y.descent.composition j (sectionArrow W a)
    (f a.val) ((h _).trans (one_mul _).symm) rfl) x).symm

end

section

variable [CompactSpace D.units]

private def orbitOrigin {Q : Presentation D} (U : X M Q.base) :
    Arrow Q (orbitTest U) U :=
  ⟨1, Q.scalars.one_mem, orbitEval U.test 1, rfl, rfl⟩

/-- Move a unit factor of the scalar to the stable orbit test. -/
private theorem orbit_factor {U W : X M Q.base} (f : Arrow Q U W)
    (a : (orbitStable U Q.scalars).group) :
    ∃ v : Arrow Q (orbitTest U) W, v.a = a.val.val⁻¹ * f.a ∧
      v.φ = ((orbitStable U Q.scalars).act a⁻¹).φ ≫ (orbitOrigin (Q := Q) U).φ ≫ f.φ ∧
      ∀ Y : Cover M Q, (Y.pull f).comp (Y.pull (orbitOrigin U)) =
        (Y.pull v).comp (Y.pull ((orbitStable U Q.scalars).act a)) := by
  let S := orbitStable U Q.scalars
  let e := orbitOrigin (Q := Q) U
  obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := Q) _).2 e f
  obtain ⟨v, hv, hv'⟩ := (arrow_laws (Q := Q) _).2 (S.act a⁻¹) j
  have hv1 : v.a = a.val.val⁻¹ * f.a := by
    rw [hv, S.scalar, hj]
    exact congrArg ((a.val.val)⁻¹ * ·) (one_mul f.a)
  refine ⟨v, hv1, hv'.trans (congrArg ((S.act a⁻¹).φ ≫ ·) hj'), fun Y ↦ ?_⟩
  rw [← Y.descent.composition e f j hj hj']
  apply Y.descent.composition
  · rw [hj, S.scalar, hv1, mul_inv_cancel_left]
    exact one_mul _
  · rw [hv', ← Category.assoc, ← S.mul, mul_inv_cancel, S.one, Category.id_comp]

end

section

variable {L : Type u} [TopologicalSpace L] [T2Space L] [CompactlyCoherentSpace L]
    {U W : X M Q.base}

/-- Descent is continuous on every continuous family of unit-labelled arrows. -/
private theorem continuous_unit_arrows (Y : Cover M Q) (f : L → Arrow Q U W)
    (hu : ∀ a, (f a).a ∈ D.units) (ha : Continuous (fun a ↦ (f a).a))
    (hf : ∀ b, Continuous (fun a ↦ (f a).φ.toRingHom b)) (x : (Y.alg U).obj) :
    letI := moduleTopology W.test.carrier (Y.alg W).obj
    Continuous (fun a ↦ Y.pull (f a) x) := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  let S := orbitStable U Q.scalars
  let t : L → S.group := fun a ↦ ⟨⟨(f a).a, (f a).allowed⟩, hu a⟩
  have ht : Continuous t := (ha.subtype_mk _).subtype_mk _
  have hti : Continuous (fun a ↦ (t a)⁻¹) := (ha.inv.subtype_mk _).subtype_mk _
  let e := orbitOrigin (Q := Q) U
  choose v hv hv' hc using fun a ↦ orbit_factor (f a) (t a)
  have hv1 (a) : (v a).a = 1 := (hv a).trans (inv_mul_cancel _)
  have hvφ (b) : Continuous (fun a ↦ (v a).φ.toRingHom b) := by
    simp only [hv']
    exact vary_test (fun a ↦ (f a).φ) hf _
      (e.φ.continuous_toRingHom.comp ((S.continuous b).comp hti))
  let := moduleTopology W.test.carrier (Y.alg W).obj
  have := IsModuleTopology.toContinuousAdd W.test.carrier (Y.alg W).obj
  refine pull_induction Y e (p := fun y ↦ Continuous (fun a ↦ Y.pull (f a) y)) ?_ ?_ x
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy
  · intro r z
    let := moduleTopology (orbitTest U).test.carrier (Y.alg (orbitTest U)).obj
    have hz := (Y.descent.continuous _ S z).comp ht
    have h := pull_vary Y v (fun b ↦ vary_test (fun a ↦ (v a).φ) hvφ b b.continuous)
      (unit_label_continuous Y v hv1 hvφ) _ hz
    refine ((hf r).smul h).congr fun a ↦ ?_
    rw [pull_smul]
    exact congrArg ((f a).φ.toRingHom r • ·) (RingHom.congr_fun (hc a Y) z).symm

end

section

private theorem restrict_action (Y : Cover M Q) (U : X M P.base) (S : Stable P U)
    (x : (Y.alg (i.onTest U)).obj) :
    letI := moduleTopology (i.onTest U).test.carrier (Y.alg (i.onTest U)).obj
    Continuous (fun a ↦ Y.pull (i.onArrow (S.act a)) x) := by
  let := moduleTopology (i.onTest U).test.carrier (Y.alg (i.onTest U)).obj
  have ht : Continuous (fun a : S.group ↦ (S.act a).a) := by
    simp only [S.scalar]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  let L := (fun a : S.group ↦ (S.act a).a) ⁻¹' (D.units : Set Eˣ)
  have hopen : IsOpen L := D.density.2.2.1.preimage ht
  have h1 : (1 : S.group) ∈ L := by
    rw [Set.mem_preimage, S.scalar]
    exact D.units.one_mem
  have : FirstCountableTopology E := by
    have : Countable (WithZero (Multiplicative ℤ)) :=
      inferInstanceAs (Countable (Option ℤ))
    have : Countable (Valued.v (R := E)).ValueGroup₀ˣ :=
      Function.Injective.countable
        ((MonoidWithZeroHom.ValueGroup₀.embedding_injective
          (f := (Valued.v (R := E) : E →*₀ WithZero (Multiplicative ℤ)))).comp Units.val_injective)
    have := (Valued.hasBasis_nhds_zero E _).isCountablyGenerated
    constructor
    intro x
    rw [← nhds_translation_add_neg x]
    infer_instance
  have : FirstCountableTopology Eˣ :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.firstCountableTopology
  have near (y : (Y.alg (i.onTest U)).obj) :
      ContinuousAt (fun a ↦ Y.pull (i.onArrow (S.act a)) y) 1 := by
    refine ContinuousOn.continuousAt (s := L) ?_ (hopen.mem_nhds h1)
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_unit_arrows Y (fun a : L ↦ i.onArrow (S.act a.val)) (fun a ↦ a.property)
      (ht.comp continuous_subtypeVal) (fun b ↦ (S.continuous b).comp continuous_subtypeVal) y
  apply continuous_iff_continuousAt.mpr
  intro a
  have hc : Continuous (fun b : S.group ↦ a⁻¹ * b) :=
    ((continuous_const (y := a.val.val⁻¹)).mul
      (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _ |>.subtype_mk _
  have h := near (Y.pull (i.onArrow (S.act a)) x)
  rw [← inv_mul_cancel a] at h
  refine (h.comp (hc.continuousAt (x := a))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun b ↦ ?_)
  have he := Y.descent.composition (i.onArrow (S.act a)) (i.onArrow (S.act (a⁻¹ * b)))
    (i.onArrow (S.act b))
    (by
      simp only [Map.onArrow, S.scalar]
      exact congrArg (fun t : S.group ↦ t.val.val) (mul_inv_cancel_left a b).symm)
    (by
      have he := S.mul a (a⁻¹ * b)
      rw [mul_inv_cancel_left] at he
      exact he)
  exact RingHom.congr_fun he x

end

/-- Restricting the finite algebras preserves base change and continuous descent. -/
theorem Map.descent (Y : Cover M Q) : (i.family Y).Descent := by
  exact
    { cartesian := fun f ↦ Y.descent.cartesian (i.onArrow f)
      identity := fun f ↦ Y.descent.identity (i.onArrow f)
      composition := fun f h j ↦ Y.descent.composition (i.onArrow f) (i.onArrow h) (i.onArrow j)
      continuous := restrict_action i Y }

/-- Paper: Complete IV.1.6.2–4, pp. 391–393. Restriction of covers along
a change of coefficients or inclusion of acting groups. -/
@[expose] def Map.restrict (M : IntegralModel c) : Cover M Q ⥤ Cover M P where
  obj Y := ⟨i.family Y, i.descent Y⟩
  map f := ⟨fun U ↦ f.app (i.onTest U), fun a x ↦ f.natural (i.onArrow a) x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete IV.1.6.2, p. 391. Inclusion of the dense subgroup. -/
@[expose] def denseMap (B : Base D) : Map (Zv B) ⟨B, ⊤⟩ := ⟨Change.refl B, le_top⟩

/-- Paper: Complete IV.1.6.2, p. 391. The three cases of (IV.1.6.1.1). -/
@[expose] def MainBase (B : Base D) : Prop :=
  B = integral D ∨ B = generic D ∨ ∃ A : ClosureData D, B = geometric A

section

variable {B : Base D} {Y Y' : Cover M ⟨B, ⊤⟩}

private theorem dense_natural (m :
    ((denseMap B).restrict M).obj Y ⟶ ((denseMap B).restrict M).obj Y') {U W : X M B}
    (f : Arrow ⟨B, ⊤⟩ U W) (h : f.a ∈ D.denseScalars) (x : (Y'.alg U).obj) :
    m.app W (Y'.pull f x) = Y.pull f (m.app U x) :=
  m.natural (⟨f.a, h, f.φ, f.coeff, f.point⟩ : Arrow (Zv B) U W) x

private theorem finiteEtale_t2 {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] (T : CommAlgCat.FiniteEtale.{u} A) :
    letI := moduleTopology A T.obj
    T2Space T.obj := by
  let := moduleTopology A T.obj
  have : Module.FinitePresentation A T.obj := .of_finite_of_finitePresentation _ _
  have : Module.Projective A T.obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨_, _, j, _, hj, _⟩ := Module.Finite.exists_comp_eq_id_of_projective A T.obj
  exact .of_injective_continuous hj (IsModuleTopology.continuous_of_linearMap j)

/-- On a stable test the commutation identity is closed in the acting subgroup. -/
private theorem stable_natural (m :
    ((denseMap B).restrict M).obj Y ⟶ ((denseMap B).restrict M).obj Y') {U : X M B}
    (S : Stable ⟨B, ⊤⟩ U) (a : S.group) (x : (Y'.alg U).obj) :
    m.app U (Y'.pull (S.act a) x) = Y.pull (S.act a) (m.app U x) := by
  let := moduleTopology U.test.carrier (Y.alg U).obj
  let := moduleTopology U.test.carrier (Y'.alg U).obj
  have := finiteEtale_t2 (Y.alg U)
  have := IsModuleTopology.toContinuousAdd U.test.carrier (Y.alg U).obj
  let l : (Y'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj := m.app U
  have hc : Continuous l := IsModuleTopology.continuous_of_linearMap l.toLinearMap
  have hd : Dense {b : S.group | b.val.val ∈ D.denseScalars} :=
    D.density.1.preimage ((isOpen_univ.isOpenMap_subtypeVal).comp S.isOpen.isOpenMap_subtypeVal)
  have he : Set.EqOn (fun b ↦ l (Y'.pull (S.act b) x))
      (fun b ↦ Y.pull (S.act b) (l x)) {b : S.group | b.val.val ∈ D.denseScalars} :=
    fun b hb ↦ dense_natural m (S.act b) (by rw [S.scalar]; exact hb) x
  exact he.closure (hc.comp (Y'.descent.continuous U S x))
    (Y.descent.continuous U S (l x)) (hd a)

private theorem full_natural (m :
    ((denseMap B).restrict M).obj Y ⟶ ((denseMap B).restrict M).obj Y') {U W : X M B}
    (f : Arrow ⟨B, ⊤⟩ U W) (x : (Y'.alg U).obj) :
    m.app W (Y'.pull f x) = Y.pull f (m.app U x) := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  obtain ⟨d, hd, _, hsurj⟩ := D.generator
  obtain ⟨⟨n, u⟩, hu⟩ := hsurj.surjective f.a
  let S := orbitStable U ⊤
  let a : S.group := ⟨⟨u.val, Subgroup.mem_top _⟩, u.property⟩
  let e := orbitOrigin (Q := ⟨B, ⊤⟩) U
  obtain ⟨v, hv, _, hc⟩ := orbit_factor (Q := ⟨B, ⊤⟩) f a
  have hvd : v.a ∈ D.denseScalars := by
    have hu' : d ^ n * u.val = f.a := hu
    rw [hv, ← hu', mul_comm (d ^ n)]
    exact (inv_mul_cancel_left u.val (d ^ n)).symm ▸ D.denseScalars.zpow_mem hd n
  let l (T : X M B) : (Y'.alg T).obj →ₐ[T.test.carrier] (Y.alg T).obj := m.app T
  have he (z : (Y'.alg (orbitTest U)).obj) :
      l W (Y'.pull f (Y'.pull e z)) = Y.pull f (l U (Y'.pull e z)) := by
    calc
      _ = l W (Y'.pull v (Y'.pull (S.act a) z)) := congrArg (l W) (RingHom.congr_fun (hc Y') z)
      _ = Y.pull v (l _ (Y'.pull (S.act a) z)) := dense_natural m v hvd _
      _ = Y.pull v (Y.pull (S.act a) (l _ z)) := congrArg (Y.pull v) (stable_natural m S a z)
      _ = Y.pull f (Y.pull e (l _ z)) := (RingHom.congr_fun (hc Y) _).symm
      _ = _ := congrArg (Y.pull f) (dense_natural m e D.denseScalars.one_mem z).symm
  refine pull_induction Y' e (p := fun y ↦ l W (Y'.pull f y) = Y.pull f (l U y)) ?_ ?_ x
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]
  · intro r z
    rw [pull_smul, map_smul, map_smul, pull_smul, he]

end

section

open Filter Topology

/-- Joint continuity near (1,0) suffices to control differences. Translate
both indices of a Cauchy pair by the same fixed element of the dense group. -/
private theorem action_cauchy {G J A : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup J] [TopologicalSpace J] [IsTopologicalGroup J]
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    (j : J →* G) (hj : IsDenseInducing j) (p : J → A →+* A)
    (h1 : p 1 = RingHom.id A) (hm : ∀ a b, p (a * b) = (p b).comp (p a))
    (hc : Continuous (fun u : J × A ↦ p u.1 u.2))
    (hV : ∃ V' ∈ 𝓝 (0 : A), ∀ W ∈ 𝓝 (0 : A), ∃ c : Aˣ,
      (∀ a, p a c = c) ∧ ∀ y ∈ V', (c : A) * y ∈ W) (x : A) (a : G) :
    Cauchy (map (fun t ↦ p t x) (comap j (𝓝 a))) := by
  let l := comap j (𝓝 a)
  have hl : l.NeBot := hj.comap_nhds_neBot a
  have ht : Tendsto j l (𝓝 a) := tendsto_comap
  have hd : Tendsto (fun w : J × J ↦ w.1 / w.2) (l ×ˢ l) (𝓝 1) := by
    rw [hj.nhds_eq_comap, tendsto_comap_iff]
    simpa only [Function.comp_def, map_div, map_one, div_self'] using
      (ht.comp tendsto_fst).div' (ht.comp tendsto_snd)
  have hs : Tendsto (fun w : J × J ↦ p (w.1 / w.2) x - x) (l ×ˢ l) (𝓝 0) := by
    have h := (hc.continuousAt.tendsto.comp
      (hd.prodMk_nhds (tendsto_const_nhds (x := x)))).sub (tendsto_const_nhds (x := x))
    simpa only [Function.comp_def, h1, RingHom.id_apply, sub_self] using h
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
  refine ⟨hl, ?_⟩
  suffices h : ∃ b : J, Tendsto (fun w : J × J ↦ p (w.2 / b) (p (w.1 / w.2) x - x))
      (l ×ˢ l) (𝓝 0) by
    obtain ⟨b, hb⟩ := h
    have hpc : Continuous (p b) := hc.comp (continuous_const.prodMk continuous_id)
    have h := (hpc.tendsto 0).comp hb
    rw [map_zero] at h
    exact h.congr' (Eventually.of_forall fun w ↦ by
      simp only [Function.comp_apply, map_sub, ← RingHom.comp_apply, ← hm, mul_assoc, div_mul_cancel])
  obtain ⟨V', hV', hscale⟩ := hV
  have h0 : (fun u : J × A ↦ p u.1 u.2) ⁻¹' V' ∈ 𝓝 ((1 : J), (0 : A)) :=
    hc.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using hV')
  rw [nhds_prod_eq] at h0
  obtain ⟨s, hs', t, ht', hst⟩ := mem_prod_iff.mp h0
  obtain ⟨m, hm', n, hn, hmn⟩ := mem_prod_iff.mp (hd hs')
  obtain ⟨b, hb⟩ := Filter.nonempty_of_mem (f := l) hn
  refine ⟨b, ?_⟩
  intro W hW
  obtain ⟨c, hc', hsub⟩ := hscale W hW
  have hδ := (tendsto_const_nhds (x := (↑c⁻¹ : A))).mul hs
  rw [mul_zero] at hδ
  rw [mem_map]
  filter_upwards [hδ.eventually_mem ht', tendsto_snd.eventually_mem hm'] with w hw hw'
  let y := p (w.2 / b) ((↑c⁻¹ : A) * (p (w.1 / w.2) x - x))
  have hy : y ∈ V' := hst (a := (w.2 / b, _)) ⟨hmn (a := (w.2, b)) ⟨hw', hb⟩, hw⟩
  have he : (c : A) * y = p (w.2 / b) (p (w.1 / w.2) x - x) := by
    dsimp only [y]
    rw [← hc' (w.2 / b), ← map_mul, ← mul_assoc, c.mul_inv, one_mul]
  rw [Set.mem_preimage, ← he]
  exact hsub y hy

private theorem bounded_ball {J : Type u} (T : UniformTateTest (𝓞 H))
    (A : CommAlgCat.FiniteEtale.{u} T.carrier) (p : J → A.obj →+* A.obj)
    (t : T.carrierˣ) (ht : IsTopologicallyNilpotent (t : T.carrier))
    (hp : ∀ a, p a (algebraMap T.carrier A.obj t) = algebraMap T.carrier A.obj t) :
    letI := moduleTopology T.carrier A.obj
    ∃ V' ∈ 𝓝 (0 : A.obj), ∀ W ∈ 𝓝 (0 : A.obj), ∃ c : A.objˣ,
      (∀ a, p a c = c) ∧ ∀ y ∈ V', (c : A.obj) * y ∈ W := by
  let := moduleTopology T.carrier A.obj
  have := IsModuleTopology.toContinuousAdd T.carrier A.obj
  have : Module.FinitePresentation T.carrier A.obj := .of_finite_of_finitePresentation _ _
  have : Module.Projective T.carrier A.obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, r, s, _, _, he⟩ := Module.Finite.exists_comp_eq_id_of_projective T.carrier A.obj
  have hr := IsModuleTopology.continuous_of_linearMap r
  have hs := IsModuleTopology.continuous_of_linearMap s
  refine ⟨{y | ∀ i, s y i ∈ T.plus}, ?_, fun W hw ↦ ?_⟩
  · exact eventually_all.mpr fun i ↦ ((continuous_apply i).comp hs).continuousAt.preimage_mem_nhds
      (T.isOpen_plus.mem_nhds (by simp))
  have hW : r ⁻¹' W ∈ 𝓝 0 := hr.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  let L := {y : A.obj // ∀ i, s y i ∈ T.plus}
  have hnil : Tendsto (fun w : ℕ × L ↦ (t : T.carrier) ^ w.1 • s w.2.val)
      (atTop ×ˢ (⊤ : Filter L)) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact (Huber.IsUniform.isBounded_powerBoundedSubring (A := T.carrier)).tendsto_mul
      (ht.comp tendsto_fst) (b := fun w : ℕ × L ↦ s w.2.val i)
      (Eventually.of_forall fun w ↦ T.le_powerBounded (w.2.property i))
  obtain ⟨_, hN, _, hL, hsub⟩ := eventually_prod_iff.mp (hnil.eventually_mem hW)
  obtain ⟨N, hN⟩ := hN.exists
  refine ⟨Units.map (algebraMap T.carrier A.obj).toMonoidHom (t ^ N), ?_, fun y hy ↦ ?_⟩
  · intro a
    simp only [Units.coe_map, Units.val_pow_eq_pow_val, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, map_pow, hp]
  · have hmem : r ((t : T.carrier) ^ N • s y) ∈ W :=
      hsub hN (y := (⟨y, hy⟩ : L)) (eventually_top.mp hL _)
    have heq : r (s y) = y := LinearMap.congr_fun he y
    rw [map_smul, heq, Algebra.smul_def] at hmem
    exact hmem

private theorem extend_operators {G J : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup J] [TopologicalSpace J] [IsTopologicalGroup J]
    (j : J →* G) (hj : IsDenseInducing j) (T : UniformTateTest (𝓞 H))
    (A : CommAlgCat.FiniteEtale.{u} T.carrier) (p : J → A.obj →+* A.obj)
    (h1 : p 1 = RingHom.id _) (hm : ∀ a b, p (a * b) = (p b).comp (p a))
    (hc : letI := moduleTopology T.carrier A.obj
          Continuous (fun u : J × A.obj ↦ p u.1 u.2))
    (t : T.carrierˣ) (ht : IsTopologicallyNilpotent (t : T.carrier))
    (hp : ∀ a, p a (algebraMap T.carrier A.obj t) = algebraMap T.carrier A.obj t) :
    ∃ q : G → A.obj →+* A.obj, (∀ a, q (j a) = p a) ∧
      ∀ x, letI := moduleTopology T.carrier A.obj
           Continuous (fun a ↦ q a x) := by
  let := moduleTopology T.carrier A.obj
  have := IsModuleTopology.isTopologicalRing T.carrier A.obj
  let := IsTopologicalAddGroup.rightUniformSpace A.obj
  have : IsUniformAddGroup A.obj := isUniformAddGroup_of_addCommGroup
  have : Module.FinitePresentation T.carrier A.obj := .of_finite_of_finitePresentation _ _
  have : Module.Projective T.carrier A.obj := Module.Flat.projective_of_finitePresentation
  have := Module.Finite.completeSpace_of_isModuleTopology T.carrier A.obj
  have := finiteEtale_t2 A
  have hV := bounded_ball T A p t ht hp
  let q (x : A.obj) := hj.extend (fun a ↦ p a x)
  have hq (x) : Continuous (q x) := hj.continuous_extend fun a ↦ by
    have := hj.comap_nhds_neBot a
    exact cauchy_map_iff_exists_tendsto.mp (action_cauchy j hj p h1 hm hc hV x a)
  have eq (x a) : q x (j a) = p a x :=
    hj.extend_eq (hc.comp (continuous_id.prodMk continuous_const)) a
  refine ⟨fun a ↦ { toFun := fun x ↦ q x a
                    map_zero' := ?_
                    map_one' := ?_
                    map_add' := ?_
                    map_mul' := ?_ }, fun a ↦ RingHom.ext fun x ↦ eq x a, hq⟩
  · exact hj.dense.induction_on a (isClosed_eq (hq 1) continuous_const)
      fun b ↦ (eq _ b).trans (map_one _)
  · exact fun x y ↦ hj.dense.induction_on a (isClosed_eq (hq _) ((hq x).mul (hq y)))
      fun b ↦ by simp only [eq, map_mul]
  · exact hj.dense.induction_on a (isClosed_eq (hq 0) continuous_const)
      fun b ↦ (eq _ b).trans (map_zero _)
  · exact fun x y ↦ hj.dense.induction_on a (isClosed_eq (hq _) ((hq x).add (hq y)))
      fun b ↦ by simp only [eq, map_add]

end

section

variable {B : Base D} [CompactSpace D.units] (U : X M B)

private def orbitInclusion : (orbitStable U D.denseScalars).group →* D.units where
  toFun a := ⟨a.val.val, a.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem orbitInclusion_dense : IsDenseInducing (orbitInclusion U) := by
  have hi : Topology.IsInducing (fun a : (orbitStable U D.denseScalars).group ↦ a.val.val) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  refine ⟨Topology.IsInducing.subtypeVal.of_comp_iff.mp hi, ?_⟩
  have hd : Dense {a : D.units | a.val ∈ D.denseScalars} :=
    D.density.1.preimage D.density.2.2.1.isOpenMap_subtypeVal
  exact hd.mono fun a ha ↦ ⟨⟨⟨a.val, ha⟩, a.property⟩, rfl⟩

end

section

private theorem stable_joint {Q : Presentation D} (Z : Cover M Q) {W : X M Q.base}
    (S : Stable Q W) :
    letI := moduleTopology W.test.carrier (Z.alg W).obj
    Continuous (fun w : S.group × (Z.alg W).obj ↦ Z.pull (S.act w.1) w.2) := by
  let := moduleTopology W.test.carrier (Z.alg W).obj
  refine pull_vary Z (fun w ↦ S.act w.1) ?_ ?_ Prod.snd continuous_snd
  · intro b
    exact vary_test (fun w : S.group × (Z.alg W).obj ↦ (S.act w.1).φ)
      (fun x ↦ (S.continuous x).comp continuous_fst)
      b b.continuous
  · exact fun x ↦ (Z.descent.continuous _ S x).comp continuous_fst

/-- The restriction determines the entire cover strictly, including the
dependent family of pullback maps. This leaves only existence in dense_extension. -/
private theorem dense_restrict_injective {B : Base D} :
    Function.Injective ((denseMap B).restrict M).obj := by
  rintro ⟨⟨A, p⟩, hp⟩ ⟨⟨A', p'⟩, hp'⟩ he
  have ha : A = A' := congrArg (fun Y ↦ Y.alg) he
  subst A'
  let Y : Cover M ⟨B, ⊤⟩ := ⟨⟨A, p⟩, hp⟩
  let Y' : Cover M ⟨B, ⊤⟩ := ⟨⟨A, p'⟩, hp'⟩
  let d := (denseMap B).restrict M
  have eq : (d.obj Y).toFamily = (d.obj Y').toFamily := congrArg Cover.toFamily he
  have hr : (fun {U W} (f : Arrow (Zv B) U W) ↦ p ((denseMap B).onArrow f)) =
      (fun {U W} (f : Arrow (Zv B) U W) ↦ p' ((denseMap B).onArrow f)) :=
    (Family.mk.inj eq).2.eq
  let m : d.obj Y ⟶ d.obj Y' :=
    ⟨fun U ↦ AlgHom.id _ _, fun {U W} f x ↦
      RingHom.congr_fun (congrFun (congrFun (congrFun hr U) W) f).symm x⟩
  have h : @p = @p' := by
    funext U W f
    exact RingHom.ext fun x ↦ (full_natural (Y := Y) (Y' := Y') m f x).symm
  subst p'
  rfl

/-- The dense action on a stable test extends to a continuous action by
ring maps if the base has a fixed pseudo-uniformizer. The two uses of
density in the product identity require only separate continuity. -/
private theorem stable_extension {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Y : Cover M Q) {U : X M Q.base} (S : Stable Q U)
    (j : S.group →* G) (hj : IsDenseInducing j) (t : U.test.carrierˣ)
    (ht : IsTopologicallyNilpotent (t : U.test.carrier))
    (hf : ∀ a, (S.act a).φ.toRingHom t = t) :
    ∃ q : G → (Y.alg U).obj →+* (Y.alg U).obj,
      (∀ a, q (j a) = Y.pull (S.act a)) ∧
      (∀ x, letI := moduleTopology U.test.carrier (Y.alg U).obj
            Continuous (fun a ↦ q a x)) ∧
      q 1 = RingHom.id _ ∧ ∀ a b, q (a * b) = (q b).comp (q a) := by
  let := moduleTopology U.test.carrier (Y.alg U).obj
  have := finiteEtale_t2 (Y.alg U)
  have h1 := Y.descent.identity (S.act 1) (S.scalar 1) S.one
  have hm (a b) : Y.pull (S.act (a * b)) = (Y.pull (S.act b)).comp (Y.pull (S.act a)) :=
    Y.descent.composition _ _ _ (by rw [S.scalar, S.scalar, S.scalar]; rfl) (S.mul a b)
  have hp (a) : Y.pull (S.act a) (algebraMap U.test.carrier (Y.alg U).obj t) =
      algebraMap U.test.carrier (Y.alg U).obj t := by
    rw [Algebra.algebraMap_eq_smul_one, pull_smul, hf, map_one]
  obtain ⟨q, eq, hc⟩ := extend_operators j hj U.test (Y.alg U) (fun a ↦ Y.pull (S.act a))
    h1 hm (stable_joint Y S) t ht hp
  refine ⟨q, eq, hc, (congrArg q (map_one j).symm).trans ((eq 1).trans h1), ?_⟩
  intro a b
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply]
  refine hj.dense.induction_on b (isClosed_eq
    ((hc x).comp (continuous_const.mul continuous_id)) (hc (q a x))) fun d ↦ ?_
  rw [eq d]
  refine hj.dense.induction_on a (isClosed_eq
    ((hc x).comp (continuous_id.mul continuous_const)) ((pull_continuous Y (S.act d)).comp (hc x)))
    fun e ↦ ?_
  rw [← map_mul, eq, eq]
  exact RingHom.congr_fun (hm e d) x

end

section

/-- The compact unit orbit has an invariant pseudo-uniformizer given by
a constant function, so the stable extension applies to every test. -/
private theorem orbit_action {B : Base D} [CompactSpace D.units]
    (Y : Cover M (Zv B)) (U : X M B) :
    ∃ q : D.units → (Y.alg (orbitTest U)).obj →+* (Y.alg (orbitTest U)).obj,
      (∀ a, q (orbitInclusion U a) = Y.pull ((orbitStable U D.denseScalars).act a)) ∧
      (∀ x, letI := moduleTopology (orbitTest (B := (Zv B).base) U).test.carrier
              (Y.alg (orbitTest U)).obj
            Continuous (fun a ↦ q a x)) ∧
      q 1 = RingHom.id _ ∧ ∀ a b, q (a * b) = (q b).comp (q a) := by
  obtain ⟨t, ht⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := U.test.carrier)
  let l : U.test.carrier →+* (orbitTest U).test.carrier := ContinuousMap.C
  have hl : Continuous l := ContinuousMap.continuous_const'
  exact stable_extension Y (orbitStable U D.denseScalars) (orbitInclusion U)
    (orbitInclusion_dense U) (Units.map l.toMonoidHom ht.isUnit.unit)
    (ht.isTopologicallyNilpotent.map hl) (fun _ ↦ rfl)

end

-- For an arrow f, write its scalar as a global power times a unit u.
-- On orbit tests, precompose with translation by u⁻¹ to obtain an arrow
-- with global scalar. Apply the extended operator for u before pulling
-- along that arrow. The two translations then cancel on functions, so
-- evaluation at 1 descends the pullback to the original tests.
section

/-- Projection to the unit factor using a global element of valuation one. -/
private structure UnitSplit (D : Place g) where
  unit : (D.v.adicCompletion F)ˣ →* D.units
  globalPart : ∀ a, (unit a).val⁻¹ * a ∈ D.denseScalars
  fixed : ∀ a : D.units, unit a.val = a

private theorem unitSplit_nonempty (D : Place g) : Nonempty (UnitSplit D) := by
  obtain ⟨d, hd, _, hj⟩ := D.generator
  choose z hz using hj.surjective
  have hm (a b : (D.v.adicCompletion F)ˣ) : z (a * b) = ((z a).1 + (z b).1, (z a).2 * (z b).2) := by
    apply hj.injective
    rw [hz]
    simp only [Subgroup.coe_mul, zpow_add]
    rw [mul_mul_mul_comm]
    exact (congrArg₂ (· * ·) (hz a) (hz b)).symm
  have hu (a : D.units) : z a.val = (0, a) := by
    apply hj.injective
    rw [hz]
    simp only [zpow_zero, one_mul]
  let j : (D.v.adicCompletion F)ˣ →* D.units :=
    { toFun := fun a ↦ (z a).2
      map_one' := congrArg Prod.snd (hu 1)
      map_mul' := fun a b ↦ congrArg Prod.snd (hm a b) }
  refine ⟨⟨j, ?_, fun a ↦ congrArg Prod.snd (hu a)⟩⟩
  intro a
  have he : d ^ (z a).1 * (z a).2.val = a := hz a
  have ht : (z a).2.val⁻¹ * a = d ^ (z a).1 := by
    conv_lhs => rhs; rw [← he]
    rw [mul_comm (d ^ _), inv_mul_cancel_left]
  exact (congrArg (· ∈ D.denseScalars) ht).mpr (D.denseScalars.zpow_mem hd _)

/-- A map out of an orbit algebra which is linear over evaluation at one
factors through the algebra of the original test. -/
private theorem factor_evaluation {R S A C Z : Type u} [CommRing R] [CommRing S]
    [CommRing A] [CommRing C] [CommRing Z] [Algebra R A] [Algebra S C]
    (r : R →+* S) (s : S →+* Z) (p : A →+* C) (q : A →+* Z)
    (hc : letI := r.toAlgebra
          ∃ e : (S ⊗[R] A) ≃ₐ[S] C, ∀ x, e (1 ⊗ₜ[R] x) = p x)
    (hq : ∀ b, q (algebraMap R A b) = s (r b)) :
    ∃ l : C →+* Z, (∀ x, l (p x) = q x) ∧ ∀ b, l (algebraMap S C b) = s b := by
  let := r.toAlgebra
  let := s.toAlgebra
  let := (s.comp r).toAlgebra
  have : IsScalarTower R S Z := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨e, he⟩ := hc
  let l := (AlgHom.liftEquiv R S A Z { toRingHom := q, commutes' := hq }).comp e.symm.toAlgHom
  refine ⟨l.toRingHom, fun x ↦ ?_, l.commutes⟩
  rw [← he]
  exact (congrArg (AlgHom.liftEquiv R S A Z { toRingHom := q, commutes' := hq })
    (e.symm_apply_apply _)).trans (one_smul S (q x))

end

section

variable [CompactSpace D.units] {B : Base D} {U W T : X M B} (Y : Cover M (Zv B))

private def denseOrigin (U : X M B) : Arrow (Zv B) (orbitTest U) U :=
  orbitOrigin (Q := Zv B) U

private theorem origin_surjective (U : X M B) :
    Function.Surjective (Y.pull (denseOrigin U)) := by
  let e := denseOrigin U
  intro x
  refine pull_induction Y e (p := fun z ↦ ∃ y, Y.pull e y = z) ?_ ?_ x
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  · intro r z
    let b : (orbitTest (B := (Zv B).base) U).test.carrier :=
      (ContinuousMap.C r : C(D.units, U.test.carrier))
    exact ⟨b • z, pull_smul Y e b z⟩

private def orbitOperator (U : X M B) := (orbit_action Y U).choose

private def orbitShift (U : X M B) (a : D.units) :
    (orbitTest (B := (Zv B).base) U).test.carrier →+*
      (orbitTest (B := (Zv B).base) U).test.carrier :=
  (orbitArrow U ⊤ a (Subgroup.mem_top _)).φ.toRingHom

private theorem orbitShift_continuous (U : X M B)
    (b : (orbitTest (B := (Zv B).base) U).test.carrier) :
    Continuous (fun a : D.units ↦ orbitShift U a b) := by
  let f : C(D.units, U.test.carrier) := b
  have h : Continuous (fun a : D.units ↦ (⟨fun t : D.units ↦ f (a * t),
      f.continuous.comp (continuous_const.mul continuous_id)⟩ : C(D.units, U.test.carrier))) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (f.continuous.comp (continuous_fst.mul continuous_snd))
  exact h

/-- Remove the unit part of the label by translating the argument of an
orbit function. This gives a genuine arrow for the original dense group. -/
private def orbitLift (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W) :
    Arrow (Zv B) (orbitTest U) (orbitTest W) where
  a := (s.unit f.a).val⁻¹ * f.a
  allowed := s.globalPart _
  φ := (orbitArrow U ⊤ (s.unit f.a)⁻¹ (Subgroup.mem_top _)).φ ≫
    { toRingHom := RingHom.compLeftContinuous D.units f.φ.toRingHom f.φ.continuous_toRingHom
      continuous_toRingHom := ContinuousMap.continuous_postcomp
        (⟨_, f.φ.continuous_toRingHom⟩ : C(U.test.carrier, W.test.carrier))
      map_mem_plus := fun _ hb t ↦ f.φ.map_mem_plus _ (hb t)
      commutes := RingHom.ext fun b ↦ ContinuousMap.ext fun _ ↦ RingHom.congr_fun f.φ.commutes b }
  coeff := RingHom.ext fun b ↦ ContinuousMap.ext fun _ ↦ RingHom.congr_fun f.coeff b
  point := by
    have hV : f.φ.toRingHom.comp U.toV = W.toV := by
      rw [← U.comm, ← RingHom.comp_assoc, f.coeff, W.comm]
    let h : IntegralLocalTest.Hom U.toIntegralLocalTest (translate D f.a W.toIntegralLocalTest) :=
      ⟨⟨f.φ, f.point⟩, hV⟩
    apply PuncturedTowerPoint.ext
    funext n
    apply ContinuousMap.ext
    intro t
    let a := (s.unit f.a).val⁻¹
    have he : translate D (a * t.val) (translate D f.a W.toIntegralLocalTest) =
        translate D (a * f.a) (translate D t.val W.toIntegralLocalTest) := by
      rw [← translate_mul, ← translate_mul, mul_right_comm]
    exact (congrArg (fun p ↦ p.coord n) (translate_natural D (a * t.val) h)).trans
      ((eq_of_heq (orbit_coord_congr he n)).trans
        (congrArg (fun p ↦ p.coord n) (translate_natural D (a * f.a) (orbitAt W t))).symm)

private theorem orbitLift_apply (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W)
    (b : C(D.units, U.test.carrier)) (t : D.units) :
    sectionEval W.test t ((orbitLift s f).φ.toRingHom b) =
      f.φ.toRingHom (b ((s.unit f.a)⁻¹ * t)) := rfl

end

section

private theorem pull_base (Y : Cover M Q) {U W : X M Q.base} (f : Arrow Q U W)
    (b : U.test.carrier) :
    Y.pull f (algebraMap U.test.carrier (Y.alg U).obj b) =
      algebraMap W.test.carrier (Y.alg W).obj (f.φ.toRingHom b) := by
  rw [Algebra.algebraMap_eq_smul_one, pull_smul, map_one, Algebra.algebraMap_eq_smul_one]

private theorem pull_square (Y : Cover M Q) {U W W' T : X M Q.base}
    (f : Arrow Q U W) (h : Arrow Q W T) (j : Arrow Q U W') (l : Arrow Q W' T)
    (ha : f.a * h.a = j.a * l.a) (he : f.φ ≫ h.φ = j.φ ≫ l.φ)
    (x : (Y.alg U).obj) : Y.pull h (Y.pull f x) = Y.pull l (Y.pull j x) := by
  obtain ⟨v, hv, hv'⟩ := (arrow_laws (Q := Q) _).2 f h
  exact RingHom.congr_fun ((Y.descent.composition f h v hv hv').symm.trans
    (Y.descent.composition j l v (hv.trans ha) (hv'.trans he))) x

end

section

variable [CompactSpace D.units] {B : Base D} {U W T : X M B} (Y : Cover M (Zv B))

private theorem operator_continuous (U : X M B)
    (x : (Y.alg (orbitTest U)).obj) :
    letI := moduleTopology (orbitTest (B := (Zv B).base) U).test.carrier (Y.alg (orbitTest U)).obj
    Continuous (fun a ↦ orbitOperator Y U a x) :=
  (orbit_action Y U).choose_spec.2.1 x

private theorem operator_dense (U : X M B) (a : (orbitStable U D.denseScalars).group) :
    orbitOperator Y U (orbitInclusion U a) = Y.pull ((orbitStable U D.denseScalars).act a) :=
  (orbit_action Y U).choose_spec.1 a

private theorem operator_mul (U : X M B) (a b : D.units)
    (x : (Y.alg (orbitTest U)).obj) :
    orbitOperator Y U (a * b) x = orbitOperator Y U b (orbitOperator Y U a x) :=
  RingHom.congr_fun ((orbit_action Y U).choose_spec.2.2.2 a b) x

/-- Semilinearity of the extended operators follows by testing on scalars. -/
private theorem operator_base (U : X M B) (a : D.units)
    (b : (orbitTest (B := (Zv B).base) U).test.carrier) :
    orbitOperator Y U a (algebraMap (orbitTest (B := (Zv B).base) U).test.carrier
      (Y.alg (orbitTest U)).obj b) =
    algebraMap (orbitTest (B := (Zv B).base) U).test.carrier
      (Y.alg (orbitTest U)).obj (orbitShift U a b) := by
  let R := (orbitTest (B := (Zv B).base) U).test.carrier
  let A := (Y.alg (orbitTest U)).obj
  let := moduleTopology R A
  have := finiteEtale_t2 (Y.alg (orbitTest U))
  have hc : Continuous (algebraMap R A) := by
    have := IsModuleTopology.toContinuousAdd R A
    exact IsModuleTopology.continuous_of_linearMap (Algebra.linearMap R A)
  refine (orbitInclusion_dense U).dense.induction_on a
    (isClosed_eq (operator_continuous Y U _) (hc.comp (orbitShift_continuous U b))) fun d ↦ ?_
  exact (RingHom.congr_fun (operator_dense Y U d) _).trans
    (pull_base Y ((orbitStable U D.denseScalars).act d) b)

/-- Translation commutes with the lifted pullback, first on the dense subgroup,
then everywhere by continuity. -/
private theorem operator_natural (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W)
    (a : D.units) (x : (Y.alg (orbitTest U)).obj) :
    Y.pull (orbitLift s f) (orbitOperator Y U a x) =
      orbitOperator Y W a (Y.pull (orbitLift s f) x) := by
  let := moduleTopology (orbitTest (B := (Zv B).base) U).test.carrier (Y.alg (orbitTest U)).obj
  let := moduleTopology (orbitTest (B := (Zv B).base) W).test.carrier (Y.alg (orbitTest W)).obj
  have := finiteEtale_t2 (Y.alg (orbitTest W))
  refine (orbitInclusion_dense U).dense.induction_on a (isClosed_eq
    ((pull_continuous Y (orbitLift s f)).comp (operator_continuous Y U x))
    (operator_continuous Y W _)) fun d ↦ ?_
  have he : ((orbitStable U D.denseScalars).act d).φ ≫ (orbitLift s f).φ =
      (orbitLift s f).φ ≫ ((orbitStable W D.denseScalars).act d).φ := by
    apply UniformTateTest.Hom.ext
    apply RingHom.ext
    intro b
    let z : C(D.units, U.test.carrier) := b
    exact ContinuousMap.ext fun t ↦ congrArg (fun u ↦ f.φ.toRingHom (z u))
      (mul_left_comm (orbitInclusion U d) (s.unit f.a)⁻¹ t)

  have h := pull_square Y ((orbitStable U D.denseScalars).act d) (orbitLift s f)
    (orbitLift s f) ((orbitStable W D.denseScalars).act d) (mul_comm _ _) he x
  exact (congrArg (Y.pull (orbitLift s f)) (RingHom.congr_fun (operator_dense Y U d) x)).trans
    (h.trans (RingHom.congr_fun (operator_dense Y W d) _).symm)

private theorem lift_composition (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W)
    (h : Arrow ⟨B, ⊤⟩ W T) (j : Arrow ⟨B, ⊤⟩ U T)
    (ha : j.a = f.a * h.a) (he : j.φ = f.φ ≫ h.φ) :
    Y.pull (orbitLift s j) = (Y.pull (orbitLift s h)).comp (Y.pull (orbitLift s f)) := by
  apply Y.descent.composition
  · simp only [orbitLift, ha, map_mul, Subgroup.coe_mul, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  · apply UniformTateTest.Hom.ext
    apply RingHom.ext
    intro b
    let z : C(D.units, U.test.carrier) := b
    refine ContinuousMap.ext fun t ↦ (orbitLift_apply s j z t).trans ?_
    rw [ha, he, map_mul s.unit, mul_inv, mul_assoc]
    rfl

end

section

variable [CompactSpace D.units] {B : Base D} {U W T : X M B} (Y : Cover M (Zv B))

private def projectLift (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W) : Arrow (Zv B) (orbitTest U) W :=
  ((arrow_laws (Q := Zv B) _).2 (orbitLift s f) (denseOrigin W)).choose

private theorem project_spec (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W) :
    (projectLift s f).a = (s.unit f.a).val⁻¹ * f.a ∧
      (projectLift s f).φ = (orbitLift s f).φ ≫ (denseOrigin W).φ := by
  obtain ⟨ha, he⟩ := ((arrow_laws (Q := Zv B) _).2 (orbitLift s f) (denseOrigin W)).choose_spec
  exact ⟨ha.trans (mul_one _), he⟩

private theorem project_apply (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W) (b : C(D.units, U.test.carrier)) :
    (projectLift s f).φ.toRingHom b = f.φ.toRingHom (b ((s.unit f.a)⁻¹ * 1)) := by
  exact congrArg (fun l : (orbitTest (B := (Zv B).base) U).test ⟶ W.test ↦ l.toRingHom b)
    (project_spec s f).2

private theorem project_pull (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W)
    (x : (Y.alg (orbitTest U)).obj) :
    Y.pull (projectLift s f) x = Y.pull (denseOrigin W) (Y.pull (orbitLift s f) x) :=
  RingHom.congr_fun (Y.descent.composition (orbitLift s f) (denseOrigin W) (projectLift s f)
    ((project_spec s f).1.trans (mul_one _).symm) (project_spec s f).2) x

/-- The shift on the base cancels the inverse shift in the adjusted arrow,
so evaluation at one gives a map out of the original algebra. -/
private theorem exists_extended_pull (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W) :
    ∃ l : (Y.alg U).obj →+* (Y.alg W).obj,
      (∀ x, l (Y.pull (denseOrigin U) x) =
        Y.pull (projectLift s f) (orbitOperator Y U (s.unit f.a) x)) ∧
      ∀ b, l (algebraMap U.test.carrier (Y.alg U).obj b) =
        algebraMap W.test.carrier (Y.alg W).obj (f.φ.toRingHom b) := by
  let e := denseOrigin U
  let v := projectLift s f
  let u := s.unit f.a
  refine factor_evaluation e.φ.toRingHom
    ((algebraMap W.test.carrier (Y.alg W).obj).comp f.φ.toRingHom) (Y.pull e)
    ((Y.pull v).comp (orbitOperator Y U u)) (Y.descent.cartesian e) ?_
  intro b
  let z : C(D.units, U.test.carrier) := b
  refine (congrArg (Y.pull v) (operator_base Y U u b)).trans
    ((pull_base Y v (orbitShift U u b)).trans (congrArg
      (algebraMap W.test.carrier (Y.alg W).obj) ?_))
  let y : C(D.units, U.test.carrier) := orbitShift U u b
  exact (project_apply s f y).trans
    (congrArg (fun t ↦ f.φ.toRingHom (z t)) (mul_inv_cancel_left u (1 : D.units)))

private def extendedPull (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W) := (exists_extended_pull Y s f).choose

private theorem extended_project (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W)
    (x : (Y.alg (orbitTest U)).obj) :
    extendedPull Y s f (Y.pull (denseOrigin U) x) =
      Y.pull (projectLift s f) (orbitOperator Y U (s.unit f.a) x) :=
  (exists_extended_pull Y s f).choose_spec.1 x

private theorem extended_origin (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W)
    (x : (Y.alg (orbitTest U)).obj) :
    extendedPull Y s f (Y.pull (denseOrigin U) x) =
      Y.pull (denseOrigin W) (Y.pull (orbitLift s f) (orbitOperator Y U (s.unit f.a) x)) :=
  (extended_project Y s f x).trans (project_pull Y s f _)

private theorem extended_composition (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W) (h : Arrow ⟨B, ⊤⟩ W T)
    (j : Arrow ⟨B, ⊤⟩ U T) (ha : j.a = f.a * h.a) (he : j.φ = f.φ ≫ h.φ) :
    extendedPull Y s j = (extendedPull Y s h).comp (extendedPull Y s f) := by
  apply RingHom.ext
  intro x
  obtain ⟨z, rfl⟩ := origin_surjective Y U x
  rw [RingHom.comp_apply, extended_origin, extended_origin, extended_origin,
    lift_composition Y s f h j ha he, RingHom.comp_apply, ha, map_mul s.unit, operator_mul,
    operator_natural]

private theorem extended_dense (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W) (hf : f.a ∈ D.denseScalars) :
    extendedPull Y s f = Y.pull (⟨f.a, hf, f.φ, f.coeff, f.point⟩ : Arrow (Zv B) U W) := by
  let j : Arrow (Zv B) U W := ⟨f.a, hf, f.φ, f.coeff, f.point⟩
  let u := s.unit f.a
  have hu : u.val ∈ D.denseScalars := by
    have h : u.val⁻¹ * f.a ∈ D.denseScalars := s.globalPart _
    exact D.denseScalars.inv_mem_iff.mp ((D.denseScalars.mul_mem_cancel_right hf).mp h)
  let d : (orbitStable U D.denseScalars).group := ⟨⟨u.val, hu⟩, u.property⟩
  let a := (orbitStable U D.denseScalars).act d
  have hs : a.a * (projectLift s f).a = (denseOrigin U).a * j.a := by
    rw [(project_spec s f).1]
    exact (mul_inv_cancel_left u.val f.a).trans (one_mul _).symm
  have he : a.φ ≫ (projectLift s f).φ = (denseOrigin U).φ ≫ j.φ := by
    apply UniformTateTest.Hom.ext
    apply RingHom.ext
    intro b
    let z : C(D.units, U.test.carrier) := b
    let y : C(D.units, U.test.carrier) := a.φ.toRingHom b
    exact (project_apply s f y).trans
      (congrArg (fun t ↦ f.φ.toRingHom (z t)) (mul_inv_cancel_left u (1 : D.units)))
  apply RingHom.ext
  intro x
  obtain ⟨z, rfl⟩ := origin_surjective Y U x
  exact (extended_project Y s f z).trans
    ((congrArg (Y.pull (projectLift s f)) (RingHom.congr_fun (operator_dense Y U d) z)).trans
      (pull_square Y a (projectLift s f) (denseOrigin U) j hs he z))

end

section

variable [CompactSpace D.units] {B : Base D} {U W : X M B} (Y : Cover M (Zv B))

private theorem extended_identity (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U U)
    (ha : f.a = 1) (he : f.φ = 𝟙 U.test) :
    extendedPull Y s f = RingHom.id _ := by
  have hf : f.a ∈ D.denseScalars := by rw [ha]; exact D.denseScalars.one_mem
  exact (extended_dense Y s f hf).trans (Y.descent.identity _ ha he)

private theorem extended_cancel (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W) (h : Arrow ⟨B, ⊤⟩ W U)
    (ha : f.a * h.a = 1) (he : f.φ ≫ h.φ = 𝟙 U.test) :
    Function.LeftInverse (extendedPull Y s h) (extendedPull Y s f) := by
  obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) _).2 f h
  exact fun x ↦ RingHom.congr_fun ((extended_composition Y s f h j hj hj').symm.trans
    (extended_identity Y s j (hj.trans ha) (hj'.trans he))) x

private def translatedTest (W : X M B) (a : Eˣ) : X M B :=
  ⟨translate D a W.toIntegralLocalTest, W.coeff, W.cont, W.bounded, W.comm⟩

private def scalarArrow (W : X M B) (a : Eˣ) :
    Arrow ⟨B, ⊤⟩ (translatedTest W a) W :=
  ⟨a, Subgroup.mem_top _, 𝟙 W.test, RingHom.id_comp _, PuncturedTowerPoint.map_id _⟩

private def scalarInverse (W : X M B) (a : Eˣ) :
    Arrow ⟨B, ⊤⟩ W (translatedTest W a) where
  a := a⁻¹
  allowed := Subgroup.mem_top _
  φ := 𝟙 W.test
  coeff := RingHom.id_comp _
  point := by
    refine (PuncturedTowerPoint.map_id W.pt).trans ?_
    have h : translate D 1 W.toIntegralLocalTest =
        translate D a⁻¹ (translate D a W.toIntegralLocalTest) := by
      rw [← translate_mul, inv_mul_cancel]
    apply PuncturedTowerPoint.ext
    funext n
    exact (congrArg (fun p ↦ p.coord n) (point_one (Q := ⟨B, ⊤⟩) W)).symm.trans
      (eq_of_heq (orbit_coord_congr h n))

private theorem cartesian_post {R : Presentation D} {X₁ X₂ : X M R.base}
    (f : Arrow R X₁ X₂) (A : CommAlgCat.FiniteEtale.{u} X₁.test.carrier)
    (C C' : CommAlgCat.FiniteEtale.{u} X₂.test.carrier) (p : A.obj →+* C.obj)
    (q : C.obj →+* C'.obj) (r : A.obj →+* C'.obj)
    (hp : Cartesian (R := A) (S := C) f p)
    (hq : ∀ b, q (algebraMap X₂.test.carrier C.obj b) = algebraMap X₂.test.carrier C'.obj b)
    (hb : Function.Bijective q) (hr : r = q.comp p) :
    Cartesian (R := A) (S := C') f r := by
  let := f.φ.toRingHom.toAlgebra
  let l : C.obj →ₐ[X₂.test.carrier] C'.obj := { toRingHom := q, commutes' := hq }
  obtain ⟨e, he⟩ := hp
  exact ⟨e.trans (AlgEquiv.ofBijective l hb), fun x ↦
    (congrArg q (he x)).trans (RingHom.congr_fun hr x).symm⟩

/-- Separate the change of test from the invertible scalar arrow. -/
private theorem extended_cartesian (s : UnitSplit D) (f : Arrow ⟨B, ⊤⟩ U W) :
    Cartesian (R := Y.alg U) (S := Y.alg W) f (extendedPull Y s f) := by
  let V' := translatedTest W f.a
  let j : Arrow ⟨B, ⊤⟩ U V' := ⟨1, Subgroup.mem_top _, f.φ, f.coeff,
    f.point.trans (point_one (Q := ⟨B, ⊤⟩) V').symm⟩
  let d : Arrow (Zv B) U V' := ⟨1, D.denseScalars.one_mem, j.φ, j.coeff, j.point⟩
  have hd : extendedPull Y s j = Y.pull d := extended_dense Y s j D.denseScalars.one_mem
  have hc := extended_composition Y s j (scalarArrow W f.a) f (one_mul _).symm rfl
  rw [hd] at hc
  let v := scalarArrow W f.a
  let h := scalarInverse W f.a
  exact cartesian_post f (Y.alg U) (Y.alg V') (Y.alg W) (Y.pull d)
    (extendedPull Y s v) (extendedPull Y s f) (Y.descent.cartesian d)
    ((exists_extended_pull Y s v).choose_spec.2)
    ⟨(extended_cancel Y s v h (mul_inv_cancel f.a) rfl).injective,
      (extended_cancel Y s h v (inv_mul_cancel f.a) rfl).surjective⟩ hc

end

section

variable [CompactSpace D.units] {B : Base D} {U W : X M B} (Y : Cover M (Zv B))

/-- On the open unit subgroup the adjusted scalar is one. This lets us
bundle a varying family of adjusted arrows and evaluate continuously. -/
private theorem extended_units (s : UnitSplit D) {L : Type u} [TopologicalSpace L] [T2Space L]
    [CompactlyCoherentSpace L] (f : L → Arrow ⟨B, ⊤⟩ U W)
    (hu : ∀ a, (f a).a ∈ D.units) (ha : Continuous (fun a ↦ (f a).a))
    (hf : ∀ b, Continuous (fun a ↦ (f a).φ.toRingHom b)) (x : (Y.alg U).obj) :
    letI := moduleTopology W.test.carrier (Y.alg W).obj
    Continuous (fun a ↦ extendedPull Y s (f a) x) := by
  let := moduleTopology W.test.carrier (Y.alg W).obj
  let := moduleTopology (orbitTest (B := (Zv B).base) U).test.carrier (Y.alg (orbitTest U)).obj
  let u (a : L) : D.units := ⟨(f a).a, hu a⟩
  have he (a) : s.unit (f a).a = u a := s.fixed (u a)
  have hc : Continuous (fun a ↦ s.unit (f a).a) :=
    (show Continuous u from ha.subtype_mk _).congr fun a ↦ (he a).symm
  let v (a : L) := projectLift s (f a)
  have hv (a) : (v a).a = 1 := by
    dsimp only [v]
    rw [(project_spec s (f a)).1, he]
    exact inv_mul_cancel _
  have hp (b : (orbitTest (B := (Zv B).base) U).test.carrier) :
      Continuous (fun a ↦ (v a).φ.toRingHom b) := by
    let z : C(D.units, U.test.carrier) := b
    have ht : Continuous (fun a ↦ (s.unit (f a).a)⁻¹ * (1 : D.units)) :=
      hc.inv.mul continuous_const
    exact (vary_test (fun a ↦ (f a).φ) hf _ (z.continuous.comp ht)).congr
      fun a ↦ (project_apply s (f a) z).symm
  obtain ⟨z, rfl⟩ := origin_surjective Y U x
  have h := pull_vary Y v (fun b ↦ vary_test (fun a ↦ (v a).φ) hp b b.continuous)
    (unit_label_continuous Y v hv hp) _ ((operator_continuous Y U z).comp hc)
  exact h.congr fun a ↦ (extended_project Y s (f a) z).symm

private theorem extended_continuous (s : UnitSplit D) (U : X M B) (S : Stable ⟨B, ⊤⟩ U)
    (x : (Y.alg U).obj) :
    letI := moduleTopology U.test.carrier (Y.alg U).obj
    Continuous (fun a ↦ extendedPull Y s (S.act a) x) := by
  let := moduleTopology U.test.carrier (Y.alg U).obj
  have ht : Continuous (fun a : S.group ↦ (S.act a).a) := by
    simp only [S.scalar]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  let L := (fun a : S.group ↦ (S.act a).a) ⁻¹' (D.units : Set Eˣ)
  have hopen : IsOpen L := D.density.2.2.1.preimage ht
  have h1 : (1 : S.group) ∈ L := by
    rw [Set.mem_preimage, S.scalar]
    exact D.units.one_mem
  have : FirstCountableTopology E := by
    have : Countable (WithZero (Multiplicative ℤ)) :=
      inferInstanceAs (Countable (Option ℤ))
    have : Countable (Valued.v (R := E)).ValueGroup₀ˣ :=
      Function.Injective.countable
        ((MonoidWithZeroHom.ValueGroup₀.embedding_injective
          (f := (Valued.v (R := E) : E →*₀ WithZero (Multiplicative ℤ)))).comp Units.val_injective)
    have := (Valued.hasBasis_nhds_zero E _).isCountablyGenerated
    constructor
    intro x
    rw [← nhds_translation_add_neg x]
    infer_instance
  have : FirstCountableTopology Eˣ :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.firstCountableTopology
  have near (y : (Y.alg U).obj) :
      ContinuousAt (fun a ↦ extendedPull Y s (S.act a) y) 1 := by
    refine ContinuousOn.continuousAt (s := L) ?_ (hopen.mem_nhds h1)
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact extended_units Y s (fun a : L ↦ S.act a.val) (fun a ↦ a.property)
      (ht.comp continuous_subtypeVal) (fun b ↦ (S.continuous b).comp continuous_subtypeVal) y
  apply continuous_iff_continuousAt.mpr
  intro a
  have hc : Continuous (fun b : S.group ↦ a⁻¹ * b) :=
    ((continuous_const (y := a.val.val⁻¹)).mul
      (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _ |>.subtype_mk _
  have h := near (extendedPull Y s (S.act a) x)
  rw [← inv_mul_cancel a] at h
  refine (h.comp (hc.continuousAt (x := a))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun b ↦ ?_)
  have he := extended_composition Y s (S.act a) (S.act (a⁻¹ * b))
    (S.act b)
    (by
      simp only [S.scalar]
      exact congrArg (fun t : S.group ↦ t.val.val) (mul_inv_cancel_left a b).symm)
    (by
      have he := S.mul a (a⁻¹ * b)
      rw [mul_inv_cancel_left] at he
      exact he)
  exact RingHom.congr_fun he x

end

section

private theorem cover_eq_of_family {Y Y' : Cover M Q} (h : Y.toFamily = Y'.toFamily) : Y = Y' := by
  cases Y
  cases Y'
  cases h
  rfl

end

/-- Paper: Complete Proposition IV.1.6.2.1, p. 391. On the same finite
algebras there is a unique continuous extension of the dense descent datum,
including its agreement along all arrows of tests. -/
theorem dense_extension {B : Base D} (hB : MainBase B) (Y : Cover M (Zv B)) :
    ∃! Y' : Cover M ⟨B, ⊤⟩, ((denseMap B).restrict M).obj Y' = Y := by
  -- The orbit construction works over any coefficient pair.
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  obtain ⟨s⟩ := unitSplit_nonempty D
  let Y' : Cover M ⟨B, ⊤⟩ :=
    { alg := Y.alg
      pull := fun f ↦ extendedPull Y s f
      descent :=
        { cartesian := fun f ↦ extended_cartesian Y s f
          identity := fun f ↦ extended_identity Y s f
          composition := fun f h j ↦ extended_composition Y s f h j
          continuous := extended_continuous Y s } }
  have he : ((denseMap B).restrict M).obj Y' = Y := by
    apply cover_eq_of_family
    refine congrArg (Family.mk (Q := Zv B) (M := M) Y.alg) ?_
    funext U W f
    exact extended_dense Y s ((denseMap B).onArrow f) f.allowed
  exact ⟨Y', he, fun Z h ↦ dense_restrict_injective (h.trans he.symm)⟩

/-- Paper: Complete Proposition IV.1.6.2.1, p. 391. Every morphism
commuting with the dense descent data commutes with the extended one. -/
theorem dense_morphisms {B : Base D} (hB : MainBase B) (Y Y' : Cover M ⟨B, ⊤⟩) :
    Function.Bijective (fun f : Y ⟶ Y' ↦ ((denseMap B).restrict M).map f) := by
  -- The orbit construction applies over any coefficient pair.
  constructor
  · intro f h he
    exact Cover.Hom.ext (funext fun U ↦ congrArg (fun m ↦ m.app U) he)
  · intro m
    exact ⟨⟨m.app, fun f x ↦ full_natural m f x⟩, Cover.Hom.ext rfl⟩

/-- Paper: Complete Proposition IV.1.6.2.1 (iv:dense), p. 391. Restriction
is an equivalence for each of X_w, X_{w,η} and X_{w,η,C}. -/
theorem dense (M : IntegralModel c) {B : Base D} (hB : MainBase B) :
    ((denseMap B).restrict M).IsEquivalence := by
  let R := (denseMap B).restrict M
  have hmap (Y Y' : Cover M ⟨B, ⊤⟩) : Function.Bijective (R.map (X := Y) (Y := Y')) :=
    dense_morphisms hB Y Y'
  exact
    { faithful := ⟨fun {Y Y'} ↦ (hmap Y Y').injective⟩
      full := ⟨fun {Y Y'} ↦ (hmap Y Y').surjective⟩
      essSurj := R.essSurj_of_surj fun Y ↦ (dense_extension hB Y).exists }

/-- Paper: Complete IV.1.6.3, p. 392. The generic open in Z_w. -/
@[expose] def ηToV (D : Place g) : Map (Zη D) (Z D) := ⟨invert D, le_rfl⟩

/-- Paper: Complete IV.1.6.3, p. 392. The special fibre in Z_w. -/
@[expose] def sToV (D : Place g) : Map (Zs D) (Z D) := ⟨reduce D, le_rfl⟩

/-- Paper: Complete IV.1.6.3, p. 392. Geometric to arithmetic generic fibre. -/
@[expose] def cToη (A : ClosureData D) : Map (ZC A) (Zη D) := ⟨extendGeneric A, le_rfl⟩

/-- Paper: Complete IV.1.6.4, p. 393. Geometric to arithmetic special fibre. -/
@[expose] def barToS (D : Place g) : Map (Zbar D) (Zs D) := ⟨extendSpecial D, le_rfl⟩

/-- Paper: Complete IV.1.6.4, p. 394. Integral base change. -/
@[expose] def ocToV (A : ClosureData D) : Map (ZOC A) (Z D) := ⟨extendIntegral A, le_rfl⟩

/-- Paper: Complete IV.1.6.4, p. 394. Geometric generic open over 𝓞_C. -/
@[expose] def cToOC (A : ClosureData D) : Map (ZC A) (ZOC A) := ⟨invertGeometric A, le_rfl⟩

/-- Paper: Complete IV.1.6.4, p. 394. Geometric special fibre over 𝓞_C. -/
@[expose] def barToOC (A : ClosureData D) : Map (Zbar D) (ZOC A) := ⟨reduceGeometric A, le_rfl⟩

section

/-- On an integral band a finite flat module with zero closed fibre has
rank zero everywhere, by comparison with the generic point. -/
private theorem band_subsingleton {R S L : Type u} [CommRing R] [IsDomain R] [CommRing S]
    [Nontrivial S] [Algebra R S] [AddCommGroup L] [Module R L] [Module.Finite R L]
    [Module.Flat R L] [Subsingleton (S ⊗[R] L)] : Subsingleton L := by
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum S))
  have h := congrFun (Module.rankAtStalk_eq_zero_of_subsingleton (R := S) (M := S ⊗[R] L)) q
  rw [Module.rankAtStalk_baseChange, Pi.zero_apply] at h
  apply (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R) (M := L)).mp
  funext p
  let o : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  have ho (r : PrimeSpectrum R) : o ≤ r := (bot_le : (⊥ : Ideal R) ≤ r.asIdeal)
  exact (Module.rankAtStalk_eq_of_le_of_finite_of_flat L (ho p)).symm.trans
    ((Module.rankAtStalk_eq_of_le_of_finite_of_flat L (ho _)).trans h)

/-- The complement of the equalizer of two étale algebra maps is
cut out by an idempotent. Its fibre detects whether it is empty. -/
private theorem band_idempotent {R S A : Type u} [CommRing R] [IsDomain R] [CommRing S]
    [Nontrivial S] [Algebra R S] [CommRing A] [Algebra R A] [Algebra.Etale R A]
    [Module.Finite R A] {e : A} (he : IsIdempotentElem e)
    (hz : (1 ⊗ₜ[R] e : S ⊗[R] A) = 0) : e = 0 := by
  let I : Ideal A := Ideal.span {1 - e}
  let L := A ⧸ I
  have : IsLocalization.Away e L :=
    IsLocalization.away_of_isIdempotentElem he Ideal.mk_ker Ideal.Quotient.mk_surjective
  have : Algebra.Etale A L := Algebra.Etale.of_isLocalizationAway e
  have : Algebra.Etale R L := Algebra.Etale.comp R A L
  let q : A →ₐ[R] L := Ideal.Quotient.mkₐ R I
  have : Module.Finite R L := Module.Finite.of_surjective q.toLinearMap
    (Ideal.Quotient.mkₐ_surjective R I)
  have hq : q e = 1 := by
    have h : q (1 - e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)
    rwa [map_sub, map_one, sub_eq_zero, eq_comm] at h
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id R S) q) hz
  rw [Algebra.TensorProduct.map_tmul, map_one, hq, ← Algebra.TensorProduct.one_def, map_zero] at h
  have : Subsingleton (S ⊗[R] L) := subsingleton_of_zero_eq_one h.symm
  have : Subsingleton L := band_subsingleton (R := R) (S := S)
  have hI : 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _ : q 1 = 0)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hI
  have hy := congrArg (e * ·) hx
  rwa [mul_one, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul] at hy

private theorem app_eq_of_fiber {Y Y' : Cover M Q} (m n : Y ⟶ Y')
    {U W : X M Q.base} [IsDomain U.test.carrier] [Nontrivial W.test.carrier]
    (f : Arrow Q U W) (h : m.app W = n.app W) : m.app U = n.app U := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  let j : (Y.alg U).obj →ₐ[U.test.carrier] W.test.carrier ⊗[U.test.carrier] (Y.alg U).obj :=
    Algebra.TensorProduct.includeRight
  have hcomp : j.comp (m.app U) = j.comp (n.app U) := by
    apply AlgHom.ext
    intro x
    apply e.injective
    exact (he _).trans (((m.natural f x).symm.trans
      ((congrArg (fun l ↦ l (Y'.pull f x)) h).trans (n.natural f x))).trans (he _).symm)
  let d := Algebra.FormallyUnramified.equalizerIdempotent (m.app U) (n.app U)
  have hd : IsIdempotentElem (1 - d) :=
    (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent _ _).one_sub
  have hzero : j (1 - d) = 0 := by
    dsimp only [d]
    rw [map_sub, map_one, Algebra.FormallyUnramified.map_equalizerIdempotent, hcomp,
      Algebra.FormallyUnramified.equalizerIdempotent_self, sub_self]
  exact Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff.mp
    (sub_eq_zero.mp (band_idempotent (R := U.test.carrier) (S := W.test.carrier) hd hzero)).symm

end

section

private theorem faithful_of_chart (U : X M Q.base) [IsDomain U.test.carrier]
    (hU : ∀ W : X M Q.base, Nonempty (Arrow Q U W))
    (W : X M P.base) [Nontrivial W.test.carrier] (f : Arrow Q U (i.onTest W)) :
    (i.restrict M).Faithful := by
  constructor
  intro Y Y' m n he
  have h : m.app (i.onTest W) = n.app (i.onTest W) := congrArg (fun l ↦ l.app W) he
  have : Nontrivial (i.onTest W).test.carrier := (inferInstance : Nontrivial W.test.carrier)
  have h0 := app_eq_of_fiber m n f h
  apply Cover.Hom.ext
  funext Z
  obtain ⟨a⟩ := hU Z
  apply AlgHom.ext
  intro x
  refine pull_induction Y' a (p := fun y ↦ m.app Z y = n.app Z y) ?_ ?_ x
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro r z
    rw [map_smul, map_smul, m.natural, n.natural, h0]

private theorem test_eq {B : Base D} (U W : X M B)
    (h : U.toIntegralLocalTest = W.toIntegralLocalTest) (hc : HEq U.coeff W.coeff) : U = W := by
  cases U
  cases W
  cases h
  cases hc
  rfl

private def integralTest (U : IntegralLocalTest M D.w.w) : X M (integral D) :=
  ⟨U, U.toV, U.continuous_toV, fun b _ ↦ U.map_plus b, RingHom.comp_id _⟩

private theorem chart_special_arrow {T : TowerParameter D.w M}
    {A : LocalChart.LaurentChart (LocalChart.baseField D.w) (.integral 2 (by decide))}
    (x : LocalChart.ChartPoint T A) :
    ∃ W : X M (special D), Nontrivial W.test.carrier ∧
      Nonempty (Arrow (Z D) (integralTest (D := D) x.testOverV) ((sToV D).onTest W)) := by
  obtain ⟨z, hz, _⟩ := LocalChart.unique_special_point x
  let : NormedField z.CompletedResidueField := RankOneSpectrum.instNormedFieldCompletedResidueField z
  have hp : (1 : ℝ) < D.w.p := by exact_mod_cast D.w.prime.one_lt
  have hρ := inv_pos.mpr (zero_lt_one.trans hp)
  have hρ' := inv_lt_one_of_one_lt₀ hp
  let q := z.residueFieldTestHom hρ hρ'
  let W : IntegralLocalTest M D.w.w :=
    ⟨⟨_, x.pt.map q⟩, q.toRingHom.comp x.toV,
      q.continuous_toRingHom.comp x.continuous, fun b ↦ q.map_mem_plus _ (x.plus b),
      (RingHom.comp_assoc _ _ _).symm.trans ((congrArg q.toRingHom.comp x.commutes).trans q.commutes)⟩
  have hz' : W.toV D.w.π = 0 := by
    have hq := RingHom.congr_fun (z.residueFieldTestHom_toRingHom hρ hρ') (x.toV D.w.π)
    exact hq.trans (norm_eq_zero.mp ((z.norm_residueMap _).trans hz))
  obtain ⟨U, hu⟩ := (special_iff (D := D) W).mpr hz'
  have hh : (sToV D).onTest U = integralTest (D := D) W := by
    have h : (sToV D).onTest U = integralTest (D := D) U.toIntegralLocalTest :=
      test_eq _ _ rfl (heq_of_eq U.comm)
    exact h.trans (congrArg (integralTest (D := D)) hu)
  refine ⟨U, ?_, ?_⟩
  · have h : Nontrivial U.toIntegralLocalTest.test.carrier := by
      rw [hu]
      exact (inferInstance : Nontrivial z.CompletedResidueField)
    exact h
  · rw [hh]
    exact ⟨⟨1, Subgroup.mem_top _, q, rfl, (point_one (Q := Z D) _).symm⟩⟩

end

section

/-- Faithfulness in (IV.1.6.3.5) needs only the exhaustion by translates
of the first band. No descent of objects or of maps is needed here. -/
private theorem germs_faithful_of_exhaust (T : TowerParameter D.w M)
    (h : ∀ U : IntegralLocalTest M D.w.w, ∃ a : Eˣ, Band T 2 (translate D a U)) :
    ((sToV D).restrict M).Faithful := by
  obtain ⟨A⟩ := LocalChart.laurentChart_nonempty (LocalChart.baseField D.w) (.integral 2 (by decide))
  obtain ⟨x⟩ := LocalChart.chartPoint_nonempty T A
  let U := integralTest (D := D) x.testOverV
  have : IsDomain U.test.carrier := A.domain
  obtain ⟨W, hW, ⟨f⟩⟩ := chart_special_arrow (D := D) x
  refine faithful_of_chart (sToV D) U (fun Z' ↦ ?_) W f
  obtain ⟨a, _, ha⟩ := h Z'.toIntegralLocalTest
  obtain ⟨φ⟩ := (x.factor_iff _).mp ha
  have hz : Z'.coeff = Z'.toV := Z'.comm
  exact ⟨⟨a, Subgroup.mem_top _, φ.hom, φ.comm_toV.trans hz.symm, φ.map_pt⟩⟩

end

-- The shift argument of IV.1.4.2 (LocalChartIntegral) works for the
-- original formal module, with no choice of a Frobenius parameter.
section

open Filter
variable {v : ChartPlace H}

private theorem evalNatEndo_eq_quadratic {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} (S : UniformTateTest (𝓞 H)) (p : ℕ)
    (y : S.carrier) (hy : IsTopologicallyNilpotent y) :
    ∃ b ∈ S.plus, S.evalFormalEndo (M.action.act (p : 𝓞 F)) y hy = y * (p + y * b) := by
  let P := (M.action.act (p : 𝓞 F)).toPowerSeries
  have hP₀ : P.constantCoeff = 0 := (M.action.act (p : 𝓞 F)).zero_constantCoeff
  have hP₁ : PowerSeries.coeff 1 P = (p : 𝓞 H) := by
    rw [M.action.coeff_one_act, map_natCast]
  let Q := PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 2) P)
  have hPQ : P = PowerSeries.C (p : 𝓞 H) * PowerSeries.X + Q * PowerSeries.X ^ 2 := by
    have h₁ := PowerSeries.eq_shift_mul_X_add_const P
    rw [hP₀, map_zero, add_zero] at h₁
    have h₂ := PowerSeries.eq_shift_mul_X_add_const (PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1) P))
    rw [PowerSeries.constantCoeff_mk, zero_add, hP₁] at h₂
    have hQ : PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1)
        (PowerSeries.mk (fun i ↦ PowerSeries.coeff (i + 1) P))) = Q := by
      ext n
      simp only [Q, PowerSeries.coeff_mk, Nat.add_assoc, one_add_one_eq_two]
    rw [h₁, h₂, hQ]
    ring
  obtain ⟨φ, hX, _, hφ⟩ := chart_eval_series_plus S S.plusRingHom hy
  have hEval := (S.hasSum_evalFormalEndo (M.action.act (p : 𝓞 F)) y hy).unique (hφ P)
  refine ⟨φ Q, (φ Q).property, ?_⟩
  rw [hEval, hPQ, map_add, map_mul, map_mul, map_pow, map_natCast, map_natCast,
    Subring.coe_add, Subring.coe_mul, Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast, hX]
  ring

private def hcoord (W : IntegralLocalTest M v.w) (m : ℕ+) : W.test.plus :=
  ⟨W.pt.coord m, W.test.mem_plus_of_isTopologicallyNilpotent (W.pt.isTopologicallyNilpotent m)⟩

private theorem hstep (W : IntegralLocalTest M v.w) (m r : ℕ+) :
    ∃ b : W.test.plus, hcoord W m = hcoord W (m * r) * ((r : ℕ) + hcoord W (m * r) * b) := by
  obtain ⟨b,hb,he⟩ := evalNatEndo_eq_quadratic (M := M) W.test r _
    (W.pt.isTopologicallyNilpotent (m * r))
  refine ⟨⟨b,hb⟩, Subtype.ext ?_⟩
  simp only [Subring.coe_mul, Subring.coe_add, Subring.coe_natCast]
  exact (W.pt.compat m r).trans he

-- Continuity controls the quotient in the tower even when π is a zero divisor on the test.
private theorem root_sq (T : TowerParameter v M) (W : IntegralLocalTest M v.w) :
    ∃ b ∈ W.test.plus, (T.root W 0 - W.pt.coord 1)^2 = W.toV v.π * b := by
  let φ := (existsUnique_towerEvaluation v W).exists.choose
  have hφ : IsTowerEvaluation v W φ := (existsUnique_towerEvaluation v W).exists.choose_spec
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp T.mod_pi
  have he : T.root W 0 - W.pt.coord 1 = W.toV v.π * φ z := by
    have h := congrArg φ hz
    rw [map_sub, map_mul, hφ.constants, hφ.coord] at h
    exact h
  obtain ⟨n,hn⟩ := hφ.continuous _ (W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem)
  let a := towerStage v.π (divisionStep v M) 0 (PowerSeries.C v.π)
  have ha : a ∈ towerIdeal v.π (divisionStep v M) := Ideal.subset_span (Set.mem_insert _ _)
  have hp := hn _ (Ideal.pow_le_pow_right (Nat.le_succ n)
    (Ideal.pow_mem_pow (Ideal.mul_mem_right (z ^ 2) _ ha) (n+1)))
  rw [map_pow, map_mul, map_pow, show φ a = _ from hφ.constants v.π] at hp
  exact ⟨_, W.test.isIntegrallyClosed_plus _ (IsIntegral.of_pow (Nat.succ_pos n)
    (isIntegral_algebraMap (R := W.test.plus) (A := W.test.carrier) (x := ⟨_,hp⟩))),
    by rw [he]; ring⟩

private theorem bound_of_power {B : Type u} [CommRing B] (S : UniformTateTest B)
    (a t : S.plus) (ha : IsTopologicallyNilpotent a) (ht : IsUnit (t : S.carrier))
    (d : ℕ) (hk : 0 < d) (h : a ^ d ∈ (Ideal.span {a} ⊔ Ideal.span {t}) ^ (d+1+2*d)) :
    ∃ b ∈ S.plus, (a : S.carrier) = (t : S.carrier)^2 * b := by
  have hh := Ideal.sup_pow_add_le_pow_sup_pow h
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow] at hh
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : CompleteSpace S.plus := S.completeSpace_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have := IsLinearTopology.nonarchimedeanAddGroup S.plus (M := S.plus)
  have hn : IsTopologicallyNilpotent (b*a) := by
    simp only [IsTopologicallyNilpotent, mul_pow]
    exact IsLinearTopology.tendsto_mul_zero_of_right _ _ ha
  have hdiv : t^(2*d) ∣ a^d := by
    have hd : t^(2*d) ∣ a^d * (1 - b*a) := by
      rw [show a^d * (1 - b*a) = y by linear_combination -he]
      exact Ideal.mem_span_singleton.mp hy
    exact (hn.isUnit_one_sub.dvd_mul_right).mp hd
  obtain ⟨z,hd⟩ := hdiv
  obtain ⟨u,hu⟩ := (ht.pow 2).exists_right_inv
  have heq : ((a : S.carrier) * u)^d = z := by
    rw [mul_pow, ← Subring.coe_pow, hd, pow_mul, Subring.coe_mul, Subring.coe_pow,
      Subring.coe_pow, mul_right_comm, ← mul_pow, hu, one_pow, one_mul]
  refine ⟨(a : S.carrier) * u, S.isIntegrallyClosed_plus _ (IsIntegral.of_pow hk ?_), ?_⟩
  · rw [heq]
    exact isIntegral_algebraMap (R := S.plus) (A := S.carrier) (x := z)
  · rw [mul_left_comm, hu, mul_one]

private def pp (v : ChartPlace H) (n : ℕ) : ℕ+ := ⟨v.p^n,pow_pos v.prime.pos n⟩

-- Each multiplication by p gains a power of the ideal once the squared input belongs to it.
private theorem gain (W : IntegralLocalTest M v.w) (I : Ideal W.test.plus)
    (hp : (v.p : W.test.plus) ∈ I) (n : ℕ) (m : ℕ+)
    (hy : hcoord W (m * pp v (n+1)) ^ 2 ∈ I) :
    hcoord W m ∈ I ^ (n+1) := by
  let p : ℕ+ := ⟨v.p,v.prime.pos⟩
  induction n generalizing m with
  | zero =>
    rw [show pp v (0+1) = p from Subtype.ext (pow_one _)] at hy
    rw [pow_one]
    obtain ⟨b,hb⟩ := hstep W m p
    rw [hb, mul_add, ← mul_assoc, ← sq]
    exact I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_right _ hy)
  | succ n ih =>
    rw [show pp v (n+1+1) = p * pp v (n+1) from Subtype.ext (pow_succ' _ _), ← mul_assoc] at hy
    have hi := ih (m*p) hy
    obtain ⟨b,hb⟩ := hstep W m p
    rw [hb, pow_succ _ (n+1)]
    exact Ideal.mul_mem_mul hi (I.add_mem hp (I.mul_mem_right _ (Ideal.pow_le_self (by omega) hi)))

private theorem unit_dvd_power {B : Type u} [CommRing B] (S : UniformTateTest B)
    (a y : S.plus) (ha : IsTopologicallyNilpotent a) (hy : IsUnit (y : S.carrier)) :
    ∃ d : ℕ, 0 < d ∧ y ∣ a^d := by
  obtain ⟨u,hu⟩ := hy.exists_right_inv
  have ht : Tendsto (fun n : ℕ ↦ u * (a : S.carrier)^n) atTop (nhds 0) := by
    simpa only [mul_zero] using!
      (tendsto_const_nhds (x := u)).mul (ha.map (φ := S.plus.subtype) continuous_subtypeVal)
  obtain ⟨d,hk,hpos⟩ := ((ht.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)).and
    (eventually_gt_atTop 0)).exists
  exact ⟨d,hpos,⟨_,hk⟩, Subtype.ext (by
    simp only [Subring.coe_pow, Subring.coe_mul, ← mul_assoc, hu, one_mul])⟩

private theorem enter_first_band (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w) :
    ∃ a : Eˣ, Band T 2 (translate D a W) := by
  let j := W.toV.codRestrict W.test.plus W.map_plus
  let π := j D.w.π
  have hπ : IsTopologicallyNilpotent π := by
    have hv : IsTopologicallyNilpotent D.w.π := tendsto_subtype_rng.mpr
      (Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le)
    exact W.test.isTopologicallyNilpotent_plus (hv.map W.continuous_toV)
  obtain ⟨m, hm⟩ := W.pt.exists_isUnit
  obtain ⟨d, hk, b, hb⟩ := unit_dvd_power W.test π (hcoord W m) hπ hm
  let n := d+1+2*d
  let l := m * pp D.w (n+1)
  let a := (Units.mk0 (l : F) (by exact_mod_cast l.ne_zero))⁻¹
  have ha : (a : F) = (l : F)⁻¹ := Units.val_inv_eq_inv_val _
  refine ⟨Units.map (algebraMap F E).toMonoidHom a, by decide, ?_⟩
  rw [translate_global]
  let U := W.scalarAct a
  let t : W.test.plus := ⟨T.root U 0, U.test.mem_plus_of_isTopologicallyNilpotent
    (T.punctured U).isTopologicallyNilpotent⟩
  let I : Ideal W.test.plus := Ideal.span {π} ⊔ Ideal.span {t}
  have hI : π ∈ I := (show Ideal.span {π} ≤ I from le_sup_left) (Ideal.mem_span_singleton_self _)
  have ht : t ∈ I := (show Ideal.span {t} ≤ I from le_sup_right) (Ideal.mem_span_singleton_self _)
  have hp : (D.w.p : W.test.plus) ∈ I := by
    have hh : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
      (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
    have h : (D.w.p : V) ∈ Ideal.span {D.w.π} := by
      rw [← hh]
      exact (IsLocalRing.mem_maximalIdeal _).mpr fun h ↦
        (D.w.w.isUnit_natCast_adicCompletionIntegers_iff D.w.p).mp h D.w.above
    rw [← map_natCast j]
    obtain ⟨q,hq⟩ := map_dvd j (Ideal.mem_span_singleton.mp h)
    rw [hq]
    exact I.mul_mem_right _ hI
  have hsq : hcoord W l ^ 2 ∈ I := by
    obtain ⟨z,hz,he⟩ := root_sq T U
    have he' : (t - hcoord W l)^2 = π * (⟨z,hz⟩ : W.test.plus) := by
      apply Subtype.ext
      have hf : U.pt.coord 1 = W.pt.coord l := by
        simpa only [mul_one] using! scalarAct_inv_nat M W.test W.pt l a ha 1
      rw [hf] at he
      exact he
    rw [show hcoord W l ^ 2 = π * (⟨z,hz⟩ : W.test.plus) +
      t * (2*hcoord W l - t) by rw [← he']; ring]
    exact I.add_mem (I.mul_mem_right _ hI) (I.mul_mem_right _ ht)
  apply bound_of_power W.test π t hπ (T.punctured U).isUnit d hk
  rw [hb]
  exact (I ^ n).mul_mem_right _ (Ideal.pow_le_pow_right (Nat.le_succ n) (gain W I hp n m hsq))

end

section

private theorem germs_faithful (D : Place g) (M : IntegralModel c) :
    ((sToV D).restrict M).Faithful := by
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  exact germs_faithful_of_exhaust T (enter_first_band T)

end

section

open Algebra.TensorProduct

variable {R S L : Type u} [CommRing R] [CommRing S] [CommRing L]

/-- The comparison of two base changes identifying their original sections
also respects a further specialization on which those sections agree. -/
private theorem compare_specialization (r : R →+* S) (t : S →+* L)
    {A : CommAlgCat.FiniteEtale.{u} R} {B B' : CommAlgCat.FiniteEtale.{u} S}
    {C : CommAlgCat.FiniteEtale.{u} L}
    {a : A.obj →+* B.obj} {a' : A.obj →+* B'.obj}
    {b : B.obj →+* C.obj} {b' : B'.obj →+* C.obj}
    (ha : Bands.Pull r A B a) (ha' : Bands.Pull r A B' a')
    (hb : Bands.Pull t B C b) (hb' : Bands.Pull t B' C b')
    (h : b.comp a = b'.comp a') :
    ∃ e : B.obj ≃ₐ[S] B'.obj, ∀ x, b' (e x) = b x := by
  let := r.toAlgebra
  let := t.toAlgebra
  let := Algebra.compHom C.obj t
  let := Algebra.compHom C.obj r
  have : IsScalarTower R S C.obj := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨e, he⟩ := ha
  obtain ⟨e', he'⟩ := ha'
  have comm {Z : CommAlgCat.FiniteEtale.{u} S} {p : Z.obj →+* C.obj}
      (hp : Bands.Pull t Z C p) (s : S) :
      p (algebraMap S Z.obj s) = algebraMap S C.obj s := by
    obtain ⟨d, hd⟩ := hp
    rw [← hd, ← algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
    exact d.commutes (t s)
  let f : B.obj →ₐ[S] C.obj := { toRingHom := b, commutes' := comm hb }
  let f' : B'.obj →ₐ[S] C.obj := { toRingHom := b', commutes' := comm hb' }
  have hh : f.comp e.toAlgHom = f'.comp e'.toAlgHom := by
    apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    apply AlgHom.ext
    intro x
    exact (congrArg b (he x)).trans ((RingHom.congr_fun h x).trans (congrArg b' (he' x)).symm)
  refine ⟨e.symm.trans e', fun x ↦ ?_⟩
  exact (AlgHom.congr_fun hh (e.symm x)).symm.trans (congrArg b (e.apply_symm_apply x))

end

section

/-- Keep the prescribed models when descending a morphism. Two cartesian
models at the smaller stage have a comparison respecting specialization. -/
private theorem descend_prescribed {T : TowerParameter D.w M} (Bds : Bands (D := D) T)
    (n : ℕ) (hn : n ≤ 2)
    (A B : ∀ i : ℕ, CommAlgCat.FiniteEtale.{u} C(Fin n → D.units, (Bds.U i).point.testOverV.test.carrier))
    (A₀ B₀ : CommAlgCat.FiniteEtale.{u} C(Fin n → D.units, Bds.S.test.carrier))
    (a : ∀ i : ℕ, (A i).obj →+* A₀.obj) (b : ∀ i : ℕ, (B i).obj →+* B₀.obj)
    (ha : ∀ i : ℕ, Bands.Pull (Bds.closed n i) (A i) A₀ (a i))
    (hb : ∀ i : ℕ, Bands.Pull (Bds.closed n i) (B i) B₀ (b i))
    (ta : ∀ i : ℕ, ∃ p, Bands.Pull (Bds.shrink n (Nat.zero_le i)) (A 0) (A i) p ∧
      (a i).comp p = a 0)
    (tb : ∀ i : ℕ, ∃ p, Bands.Pull (Bds.shrink n (Nat.zero_le i)) (B 0) (B i) p ∧
      (b i).comp p = b 0)
    (f : A₀.obj →ₐ[C(Fin n → D.units, Bds.S.test.carrier)] B₀.obj) :
    ∃ (i : ℕ) (l : (A i).obj →ₐ[C(Fin n → D.units, (Bds.U i).point.testOverV.test.carrier)] (B i).obj),
      ∀ x, b i (l x) = f (a i x) := by
  obtain ⟨j, _, _, _, _, _, _, _, l, ha', hb', hα, hβ, ea, eb, hl⟩ :=
    Bds.descend_map n hn 0 (A 0) (B 0) A₀ B₀ (a 0) (b 0) (ha 0) (hb 0) f
  obtain ⟨p, hp, ep⟩ := ta j
  obtain ⟨q, hq, eq⟩ := tb j
  obtain ⟨u, hu⟩ := compare_specialization _ _ hp ha' (ha j) hα (ep.trans ea.symm)
  obtain ⟨v, hv⟩ := compare_specialization _ _ hb' hq hβ (hb j) (eb.trans eq.symm)
  exact ⟨j, v.toAlgHom.comp (l.comp u.toAlgHom), fun x ↦
    (hv (l (u x))).trans ((RingHom.congr_fun hl (u x)).trans (congrArg f (hu x)))⟩

end

-- First transport a morphism along any quotient arrow, then glue over nested translates.
section

variable {Y Z' : Cover M Q} {U W T : X M Q.base}

private def CommutesAlong (f : Arrow Q U W)
    (p : (Z'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj)
    (q : (Z'.alg W).obj →ₐ[W.test.carrier] (Y.alg W).obj) : Prop :=
  ∀ x, q (Z'.pull f x) = Y.pull f (p x)

/-- A map of section algebras pulls back uniquely along any quotient arrow. -/
private theorem transport_map (f : Arrow Q U W)
    (p : (Z'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj) :
    ∃! q, CommutesAlong (Y := Y) (Z' := Z') f p q := by
  obtain ⟨l, hl, hl'⟩ := factor_evaluation f.φ.toRingHom
    (algebraMap W.test.carrier (Y.alg W).obj) (Z'.pull f) ((Y.pull f).comp p.toRingHom)
    (Z'.descent.cartesian f) (fun b ↦ (congrArg (Y.pull f) (p.commutes b)).trans (pull_base Y f b))
  let q : (Z'.alg W).obj →ₐ[W.test.carrier] (Y.alg W).obj := { toRingHom := l, commutes' := hl' }
  refine ⟨q, hl, fun r hr ↦ AlgHom.ext fun x ↦ ?_⟩
  refine pull_induction Z' f (p := fun y ↦ r y = q y) ?_ ?_ x
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro b y
    rw [map_smul, map_smul]
    exact congrArg (b • ·) ((hr y).trans (hl y).symm)

private theorem commute_comp {f : Arrow Q U W} {h : Arrow Q W T} {j : Arrow Q U T}
    {p : (Z'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj}
    {q : (Z'.alg W).obj →ₐ[W.test.carrier] (Y.alg W).obj}
    {r : (Z'.alg T).obj →ₐ[T.test.carrier] (Y.alg T).obj}
    (hf : CommutesAlong (Y := Y) (Z' := Z') f p q)
    (hh : CommutesAlong (Y := Y) (Z' := Z') h q r)
    (ha : j.a = f.a * h.a) (he : j.φ = f.φ ≫ h.φ) :
    CommutesAlong (Y := Y) (Z' := Z') j p r := by
  intro x
  rw [Z'.descent.composition f h j ha he, Y.descent.composition f h j ha he,
    RingHom.comp_apply, RingHom.comp_apply, hh _, hf _]

/-- If two ways of reaching the same test differ by a chart endomorphism,
an equivariant map gives the same answer along both ways. -/
private theorem compare_transport {p : (Z'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj}
    (hp : ∀ f : Arrow Q U U, CommutesAlong (Y := Y) (Z' := Z') f p p)
    {q r : (Z'.alg W).obj →ₐ[W.test.carrier] (Y.alg W).obj}
    {f h : Arrow Q U W} (hf : CommutesAlong (Y := Y) (Z' := Z') f p q)
    (hh : CommutesAlong (Y := Y) (Z' := Z') h p r)
    (he : ∃ e : Arrow Q U U, h.a = e.a * f.a ∧ h.φ = e.φ ≫ f.φ) :
    q = r := by
  obtain ⟨e, ha, he⟩ := he
  exact (transport_map (Y := Y) (Z' := Z') h p).unique (commute_comp (hp e) hf ha he) hh

/-- The translates of a band are nested. A map on that band commuting
with its endomorphisms therefore extends across all translates. -/
private theorem glue_chart_map (p : (Z'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj)
    (hp : ∀ f : Arrow Q U U, CommutesAlong (Y := Y) (Z' := Z') f p p)
    (reach : ∀ W, Nonempty (Arrow Q U W))
    (nested : ∀ W (f h : Arrow Q U W),
      (∃ e : Arrow Q U U, h.a = e.a * f.a ∧ h.φ = e.φ ≫ f.φ) ∨
      (∃ e : Arrow Q U U, f.a = e.a * h.a ∧ f.φ = e.φ ≫ h.φ)) :
    ∃ l : Y ⟶ Z', ∀ W (f : Arrow Q U W), CommutesAlong (Y := Y) (Z' := Z') f p (l.app W) := by
  let a (W) := Classical.choice (reach W)
  choose q hq using fun W ↦ (transport_map (Y := Y) (Z' := Z') (a W) p).exists
  have eq (W) (f : Arrow Q U W) : CommutesAlong (Y := Y) (Z' := Z') f p (q W) := by
    obtain ⟨r, hr⟩ := (transport_map (Y := Y) (Z' := Z') f p).exists
    have h : q W = r := (nested W (a W) f).elim (compare_transport hp (hq W) hr)
      (fun he ↦ (compare_transport hp hr (hq W) he).symm)
    exact h.symm ▸ hr
  refine ⟨⟨q, ?_⟩, eq⟩
  intro W T f
  obtain ⟨r, hr⟩ := (transport_map (Y := Y) (Z' := Z') f (q W)).exists
  obtain ⟨j, ha, he⟩ := (arrow_laws (Q := Q) _).2 (a W) f
  have h := (transport_map (Y := Y) (Z' := Z') j p).unique
    (commute_comp (hq W) hr ha he) (eq T j)
  exact h ▸ hr

/-- Agreement after specialization detects equality of algebra maps on an
integral chart, even before one has constructed a morphism of covers. -/
private theorem chart_map_eq [IsDomain U.test.carrier] [Nontrivial W.test.carrier]
    (f : Arrow Q U W) (p q : (Z'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj)
    (h : ∀ x, Y.pull f (p x) = Y.pull f (q x)) : p = q := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  let j : (Y.alg U).obj →ₐ[U.test.carrier] W.test.carrier ⊗[U.test.carrier] (Y.alg U).obj :=
    Algebra.TensorProduct.includeRight
  have hcomp : j.comp p = j.comp q := AlgHom.ext fun x ↦
    e.injective ((he _).trans ((h x).trans (he _).symm))
  let d := Algebra.FormallyUnramified.equalizerIdempotent p q
  have hd : IsIdempotentElem (1 - d) :=
    (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent p q).one_sub
  have hz : j (1 - d) = 0 := by
    dsimp only [d]
    rw [map_sub, map_one, Algebra.FormallyUnramified.map_equalizerIdempotent, hcomp,
      Algebra.FormallyUnramified.equalizerIdempotent_self, sub_self]
  exact Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff.mp
    (sub_eq_zero.mp (band_idempotent (R := U.test.carrier) (S := W.test.carrier) hd hz)).symm

end

section

variable {Y Z' : Cover M Q} {U : X M Q.base} {S : X M P.base}

/-- A lift of a closed map automatically commutes with every chart
endomorphism having a compatible action on the closed puncture. -/
private theorem lift_equivariant [IsDomain U.test.carrier] [Nontrivial S.test.carrier]
    (m : (i.restrict M).obj Y ⟶ (i.restrict M).obj Z')
    (p : (Z'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj)
    (s : Arrow Q U (i.onTest S))
    (hp : CommutesAlong (Y := Y) (Z' := Z') s p (m.app S))
    (a : Arrow Q U U) (b : Arrow P S S)
    (ha : a.a * s.a = s.a * (i.onArrow b).a) (he : a.φ ≫ s.φ = s.φ ≫ (i.onArrow b).φ) :
    CommutesAlong (Y := Y) (Z' := Z') a p p := by
  have : Nontrivial (i.onTest S).test.carrier := (inferInstance : Nontrivial S.test.carrier)
  obtain ⟨q, hq⟩ := (transport_map (Y := Y) (Z' := Z') a p).exists
  obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := Q) _).2 a s
  have hb : CommutesAlong (Y := Y) (Z' := Z') (i.onArrow b) (m.app S) (m.app S) := m.natural b
  have hc := commute_comp (j := j) hp hb (hj.trans ha) (hj'.trans he)
  obtain ⟨r, hr⟩ := (transport_map (Y := Y) (Z' := Z') s q).exists
  have heq : r = m.app S := (transport_map (Y := Y) (Z' := Z') j p).unique
    (commute_comp hq hr hj hj') hc
  have hqp : q = p := chart_map_eq (Y := Y) (Z' := Z') s q p fun x ↦
    (hr x).symm.trans ((AlgHom.congr_fun heq _).trans (hp x))
  exact hqp ▸ hq

/-- For a band whose nested translates exhaust the tests, extending a
morphism reduces to lifting just one algebra map on the closed puncture. -/
private theorem extends_iff_on_chart [IsDomain U.test.carrier] [Nontrivial S.test.carrier]
    (s : Arrow Q U (i.onTest S))
    (reach : ∀ W, Nonempty (Arrow Q U W))
    (nested : ∀ W (f h : Arrow Q U W),
      (∃ e : Arrow Q U U, h.a = e.a * f.a ∧ h.φ = e.φ ≫ f.φ) ∨
      (∃ e : Arrow Q U U, f.a = e.a * h.a ∧ f.φ = e.φ ≫ h.φ))
    (closed : ∀ W, Nonempty (Arrow P S W))
    (act : ∀ a : Arrow Q U U, ∃ b : Arrow P S S,
      a.a * s.a = s.a * (i.onArrow b).a ∧ a.φ ≫ s.φ = s.φ ≫ (i.onArrow b).φ)
    (m : (i.restrict M).obj Y ⟶ (i.restrict M).obj Z') :
    (∃! l : Y ⟶ Z', (i.restrict M).map l = m) ↔
      ∃ p, CommutesAlong (Y := Y) (Z' := Z') s p (m.app S) := by
  constructor
  · rintro ⟨l, rfl, _⟩
    exact ⟨l.app U, l.natural s⟩
  rintro ⟨p, hp⟩
  have heq (a : Arrow Q U U) : CommutesAlong (Y := Y) (Z' := Z') a p p := by
    obtain ⟨b, ha, he⟩ := act a
    exact lift_equivariant i m p s hp a b ha he
  obtain ⟨l, hl⟩ := glue_chart_map p heq reach nested
  have hs : ((i.restrict M).map l).app S = m.app S :=
    (transport_map (Y := Y) (Z' := Z') s p).unique (hl _ s) hp
  have : (i.restrict M).Faithful := faithful_of_chart i U reach S s
  have hm : (i.restrict M).map l = m := by
    let n := (i.restrict M).map l
    apply Cover.Hom.ext
    funext W
    obtain ⟨f⟩ := closed W
    apply AlgHom.ext
    intro x
    refine pull_induction ((i.restrict M).obj Z') f (p := fun y ↦ n.app W y = m.app W y) ?_ ?_ x
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]
    · intro r z
      rw [map_smul, map_smul, n.natural, m.natural]
      exact congrArg (fun y ↦ r • ((i.restrict M).obj Y).pull f y) (AlgHom.congr_fun hs z)
  exact ⟨l, hm, fun k' hk ↦ (i.restrict M).map_injective (hk.trans hm.symm)⟩

end

section

variable {B : Base D} {U : X M B}

private theorem nested_of_labels
    (unique : ∀ W (f h : Arrow ⟨B, ⊤⟩ U W), f.a = h.a → f.φ = h.φ)
    (labels : ∀ a : Eˣ, (∃ e : Arrow ⟨B, ⊤⟩ U U, e.a = a) ∨
      (∃ e : Arrow ⟨B, ⊤⟩ U U, e.a = a⁻¹)) (W) (f h : Arrow ⟨B, ⊤⟩ U W) :
    (∃ e : Arrow ⟨B, ⊤⟩ U U, h.a = e.a * f.a ∧ h.φ = e.φ ≫ f.φ) ∨
    (∃ e : Arrow ⟨B, ⊤⟩ U U, f.a = e.a * h.a ∧ f.φ = e.φ ≫ h.φ) := by
  rcases labels (h.a / f.a) with ⟨e, he⟩ | ⟨e, he⟩
  · have ha : h.a = e.a * f.a := by rw [he, div_mul_cancel]
    obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) _).2 e f
    exact .inl ⟨e, ha, (unique W h j (ha.trans hj.symm)).trans hj'⟩
  · have ha : f.a = e.a * h.a := by rw [he, inv_div, div_mul_cancel]
    obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) _).2 e h
    exact .inr ⟨e, ha, (unique W f j (ha.trans hj.symm)).trans hj'⟩

end

section

private theorem closed_square {U : X M Q.base} {S : X M P.base}
    (s : Arrow Q U (i.onTest S))
    (unique : ∀ W (f h : Arrow Q U W), f.a = h.a → f.φ = h.φ)
    (closed : ∀ a : Eˣ, ∃ b : Arrow P S S, b.a = a) (a : Arrow Q U U) :
    ∃ b : Arrow P S S, a.a * s.a = s.a * (i.onArrow b).a ∧
      a.φ ≫ s.φ = s.φ ≫ (i.onArrow b).φ := by
  obtain ⟨b, hb⟩ := closed a.a
  have ha : a.a * s.a = s.a * (i.onArrow b).a :=
    (mul_comm _ _).trans (congrArg (s.a * ·) hb.symm)
  obtain ⟨f, hf, hf'⟩ := (arrow_laws (Q := Q) _).2 a s
  obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := Q) _).2 s (i.onArrow b)
  exact ⟨b, ha, hf'.symm.trans ((unique _ f j (hf.trans (ha.trans hj.symm))).trans hj')⟩

end

section

/-- Apply the quadratic bound to t^N after grouping powers of (π,t).
Only cofinality is needed, so the resulting exponent 2N suffices. -/
private theorem band_of_gain {R : Type u} [CommRing R] (S : UniformTateTest R)
    (a t : S.plus) (ha : IsTopologicallyNilpotent a) (ht : IsUnit (t : S.carrier))
    (N d : ℕ) (hk : 0 < d) (h : a ^ d ∈
      (Ideal.span {a} ⊔ Ideal.span {t}) ^ ((1 + N) * (d+1+2*d))) :
    ∃ b ∈ S.plus, (a : S.carrier) = (t : S.carrier) ^ N * b := by
  have he : (Ideal.span {a} ⊔ Ideal.span {t}) ^ (1 + N) ≤
      Ideal.span {a} ⊔ Ideal.span {t ^ N} := by
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans ?_
    rw [pow_one, Ideal.span_singleton_pow]
  rw [pow_mul] at h
  have hu : IsUnit ((t ^ N : S.plus) : S.carrier) := by rw [Subring.coe_pow]; exact ht.pow N
  obtain ⟨b, hb, eq⟩ := bound_of_power S a (t ^ N) ha hu d hk
    (Ideal.pow_right_mono he _ h)
  rw [Subring.coe_pow, sq, mul_assoc] at eq
  exact ⟨_, S.plus.mul_mem (S.plus.pow_mem t.property N) hb, eq⟩

end

section

open Filter

/-- The first-band estimate extends to every smaller neighbourhood by increasing
the number of division steps before applying the estimate. -/
private theorem enter_arbitrary_band (T : TowerParameter D.w M) (N : ℕ) (hN : 1 < N)
    (W : IntegralLocalTest M D.w.w) :
    ∃ a : Eˣ, Band T N (translate D a W) := by
  let j := W.toV.codRestrict W.test.plus W.map_plus
  let π := j D.w.π
  have hπ : IsTopologicallyNilpotent π := by
    have hv : IsTopologicallyNilpotent D.w.π := tendsto_subtype_rng.mpr
      (Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le)
    exact W.test.isTopologicallyNilpotent_plus (hv.map W.continuous_toV)
  obtain ⟨m, hm⟩ := W.pt.exists_isUnit
  obtain ⟨d, hk, b, hb⟩ := unit_dvd_power W.test π (hcoord W m) hπ hm
  let n := (1 + N) * (d+1+2*d)
  let l := m * pp D.w (n+1)
  let a := (Units.mk0 (l : F) (by exact_mod_cast l.ne_zero))⁻¹
  have ha : (a : F) = (l : F)⁻¹ := Units.val_inv_eq_inv_val _
  refine ⟨Units.map (algebraMap F E).toMonoidHom a, hN, ?_⟩
  rw [translate_global]
  let U := W.scalarAct a
  let t : W.test.plus := ⟨T.root U 0, U.test.mem_plus_of_isTopologicallyNilpotent
    (T.punctured U).isTopologicallyNilpotent⟩
  let I : Ideal W.test.plus := Ideal.span {π} ⊔ Ideal.span {t}
  have hI : π ∈ I := (show Ideal.span {π} ≤ I from le_sup_left) (Ideal.mem_span_singleton_self _)
  have ht : t ∈ I := (show Ideal.span {t} ≤ I from le_sup_right) (Ideal.mem_span_singleton_self _)
  have hp : (D.w.p : W.test.plus) ∈ I := by
    have hh : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
      (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
    have h : (D.w.p : V) ∈ Ideal.span {D.w.π} := by
      rw [← hh]
      exact (IsLocalRing.mem_maximalIdeal _).mpr fun h ↦
        (D.w.w.isUnit_natCast_adicCompletionIntegers_iff D.w.p).mp h D.w.above
    rw [← map_natCast j]
    obtain ⟨q,hq⟩ := map_dvd j (Ideal.mem_span_singleton.mp h)
    rw [hq]
    exact I.mul_mem_right _ hI
  have hsq : hcoord W l ^ 2 ∈ I := by
    obtain ⟨z,hz,he⟩ := root_sq T U
    have he' : (t - hcoord W l)^2 = π * (⟨z,hz⟩ : W.test.plus) := by
      apply Subtype.ext
      have hf : U.pt.coord 1 = W.pt.coord l := by
        simpa only [mul_one] using! scalarAct_inv_nat M W.test W.pt l a ha 1
      rw [hf] at he
      exact he
    rw [show hcoord W l ^ 2 = π * (⟨z,hz⟩ : W.test.plus) +
      t * (2*hcoord W l - t) by rw [← he']; ring]
    exact I.add_mem (I.mul_mem_right _ hI) (I.mul_mem_right _ ht)
  exact band_of_gain W.test π t hπ (T.punctured U).isUnit N d hk
    (by
      rw [hb]
      exact (I ^ n).mul_mem_right _
        (Ideal.pow_le_pow_right (Nat.le_succ n) (gain W I hp n m hsq)))

end

section

-- Coordinate comparison for arbitrary integral scalars, following LocalCompletionGeometry.
private theorem band_iff (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w)
    {N : ℕ} (hN : 1 < N) :
    Band T N W ↔ ∃ b ∈ W.test.plus, W.toV D.w.π = T.root W 0 ^ N * b :=
  ⟨fun ⟨_, hb⟩ ↦ hb, fun hb ↦ ⟨hN, hb⟩⟩

open Filter Topology

private theorem unit_one_add {B : Type u} [CommRing B] (S : UniformTateTest B)
    {x : S.carrier} (hx : IsTopologicallyNilpotent x) :
    ∃ u : S.plusˣ, (u.val : S.carrier) = 1 + x := by
  obtain ⟨f, hf, _, _⟩ := chart_eval_series_plus S (RingHom.id _) hx
  have h : IsUnit (1 + PowerSeries.X : PowerSeries S.plus) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, PowerSeries.constantCoeff_X, add_zero]
    exact isUnit_one
  obtain ⟨v, hv⟩ := h.map f
  exact ⟨v, by rw [hv, map_add, map_one, Subring.coe_add, Subring.coe_one, hf]⟩

private theorem witness_of_unit_multiple {B : Type u} [CommRing B] (S : UniformTateTest B)
    {r x y : S.carrier} {N : ℕ} (u : S.plusˣ) (hy : y = x * u.val) :
    (∃ b ∈ S.plus, r = x ^ N * b) → ∃ b ∈ S.plus, r = y ^ N * b := by
  rintro ⟨b, hb, he⟩
  have hu : (u.val : S.carrier) * (u⁻¹.val : S.carrier) = 1 :=
    Units.mul_inv (u.map S.plus.subtype.toMonoidHom)
  refine ⟨(u⁻¹.val : S.carrier) ^ N * b, S.plus.mul_mem (S.plus.pow_mem u⁻¹.val.property _) hb, ?_⟩
  calc
    r = x ^ N * b := he
    _ = x ^ N * (((u.val : S.carrier) * (u⁻¹.val : S.carrier)) ^ N * b) := by rw [hu, one_pow, one_mul]
    _ = y ^ N * ((u⁻¹.val : S.carrier) ^ N * b) := by simp only [hy, mul_pow]; ring

private theorem witness_of_congruence {B : Type u} [CommRing B] (S : UniformTateTest B)
    {r x y d : S.carrier} {N : ℕ} (hN : 1 < N) (hy : y = x + r * d)
    (hx : x ∈ S.plus) (hd : IsTopologicallyNilpotent (x * d)) :
    (∃ b ∈ S.plus, r = x ^ N * b) → ∃ b ∈ S.plus, r = y ^ N * b := by
  rintro ⟨b, hb, hr⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  let s := (x * d) * (x ^ n * b)
  have hbdd : Huber.IsBounded (S.plus : Set S.carrier) :=
    (Huber.IsUniform.isBounded_powerBoundedSubring (A := S.carrier)).subset S.le_powerBounded
  have hs : IsTopologicallyNilpotent s := by
    intro U hU
    have h := hbdd.tendsto_mul hd (Filter.Eventually.of_forall fun m : ℕ ↦
      S.plus.pow_mem (S.plus.mul_mem (S.plus.pow_mem hx n) hb) m)
    simpa only [s, mul_pow] using h hU
  obtain ⟨u, hu⟩ := unit_one_add S hs
  have hmul : y = x * u.val := by
    rw [hu, hy, hr]
    dsimp only [s]
    ring
  exact witness_of_unit_multiple S u hmul ⟨b, hb, hr⟩

private theorem root_small_difference (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w) :
    ∃ d : W.test.carrier, T.root W 0 = W.pt.coord 1 + W.toV D.w.π * d ∧
      IsTopologicallyNilpotent (T.root W 0 * d) ∧ IsTopologicallyNilpotent (W.pt.coord 1 * d) := by
  let I := towerIdeal D.w.π (divisionStep D.w M)
  let φ := (existsUnique_towerEvaluation D.w W).exists.choose
  have hφ : IsTowerEvaluation D.w W φ := (existsUnique_towerEvaluation D.w W).exists.choose_spec
  let X := towerStage D.w.π (divisionStep D.w M) 0 PowerSeries.X
  let t := T.equiv (towerStage D.w.π (PowerSeries.X ^ D.w.p) 0 PowerSeries.X)
  have hX : X ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hπ : towerStage D.w.π (divisionStep D.w M) 0 (PowerSeries.C D.w.π) ∈ I :=
    Ideal.subset_span (Set.mem_insert _ _)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp T.mod_pi
  have ht : t ∈ I := by
    have ha' : t - X ∈ I := ha ▸ I.mul_mem_right a hπ
    exact sub_add_cancel t X ▸ I.add_mem ha' hX
  have hnil (z : CompletedTower D.w.π (divisionStep D.w M)) (hz : z ∈ I) :
      IsTopologicallyNilpotent (φ z * φ a) := by
    rw [← map_mul]
    intro U hU
    obtain ⟨n, hn⟩ := hφ.continuous U hU
    refine eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩
    simpa only [map_pow] using hn ((z * a) ^ m)
      (Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow (I.mul_mem_right a hz) m))
  have he := congrArg φ ha
  rw [map_sub, map_mul, hφ.constants, hφ.coord] at he
  have hcoord : φ X = W.pt.coord 1 := hφ.coord 0
  have hx := hnil X hX
  rw [hcoord] at hx
  exact ⟨φ a, sub_eq_iff_eq_add'.mp he, hnil t ht, hx⟩

private theorem band_iff_coord (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w)
    {N : ℕ} (hN : 1 < N) :
    Band T N W ↔ ∃ b ∈ W.test.plus, W.toV D.w.π = W.pt.coord 1 ^ N * b := by
  obtain ⟨d, he, ht, hx⟩ := root_small_difference T W
  have hrev : W.pt.coord 1 = T.root W 0 + W.toV D.w.π * (-d) := by rw [he]; ring
  rw [band_iff T W hN]
  exact ⟨witness_of_congruence W.test hN hrev
      (W.test.mem_plus_of_isTopologicallyNilpotent (T.punctured W).isTopologicallyNilpotent)
      (by simpa only [mul_neg] using ht.neg),
    witness_of_congruence W.test hN he (W.test.mem_plus_of_isTopologicallyNilpotent
      (W.pt.isTopologicallyNilpotent 1)) hx⟩

end

section

private theorem integral_multiple (W : IntegralLocalTest M D.w.w) (a : Eˣ)
    (ha : Valued.v (a : E) ≤ 1) :
    ∃ u : W.test.plus, (translate D a W).pt.coord 1 = W.pt.coord 1 * (u : W.test.carrier) := by
  let : Algebra O V := D.loc.intMap.toAlgebra
  let b : O := ⟨a.val, ha⟩
  let f := series D M b
  have h0 : f.constantCoeff = 0 := ((completedAction D M).act b).zero_constantCoeff
  obtain ⟨P, hP⟩ := PowerSeries.X_dvd_iff.mpr h0
  let ι : V →+* W.test.plus := W.toV.codRestrict W.test.plus W.map_plus
  obtain ⟨ψ, hψ, _, hs⟩ := chart_eval_series_plus W.test ι (W.pt.isTopologicallyNilpotent 1)
  have hb : (b : E) = (a : E) * (D.w.p : E) ^ 0 := by rw [pow_zero, mul_one]
  have htrans := translate_spec D a W 0 b hb 1
  have hseries : HasSum (fun n : ℕ ↦ W.toV (PowerSeries.coeff n f) * W.pt.coord 1 ^ n)
      ((translate D a W).pt.coord 1 : W.test.carrier) := by
    simpa only [pow_zero, PNat.mk_one, mul_one] using htrans
  refine ⟨ψ P, ?_⟩
  have he : (ψ f : W.test.carrier) = (translate D a W).pt.coord 1 := (hs f).unique hseries
  rw [← he, hP, map_mul, Subring.coe_mul, hψ]

private theorem inverse_stable (T : TowerParameter D.w M) (N : ℕ) (hN : 1 < N)
    {B : Base D} (U : X M B) (a : Eˣ) (ha : Valued.v (a : E) ≤ 1)
    (h : Band T N U.toIntegralLocalTest) :
    Band T N (translate D a⁻¹ U.toIntegralLocalTest) := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  let W := translate D a⁻¹ U.toIntegralLocalTest
  obtain ⟨u, hu⟩ := integral_multiple W a ha
  have he : translate D 1 U.toIntegralLocalTest = translate D a W := by
    dsimp only [W]
    rw [← translate_mul, mul_inv_cancel]
  have hx : U.pt.coord 1 = W.pt.coord 1 * (u : W.test.carrier) :=
    (congrArg (fun p ↦ p.coord 1) (point_one (Q := ⟨B, ⊤⟩) U)).symm.trans
      ((eq_of_heq (orbit_coord_congr he 1)).trans hu)
  obtain ⟨b, hb, hh⟩ := (band_iff_coord T U.toIntegralLocalTest hN).mp h
  let c : W.test.carrier := b
  have hmul : (W.pt.coord 1 * (u : W.test.carrier)) ^ N * c =
      W.pt.coord 1 ^ N * ((u : W.test.carrier) ^ N * c) := by rw [mul_pow, mul_assoc]
  exact (band_iff_coord T W hN).mpr ⟨(u : W.test.carrier) ^ N * c,
    W.test.plus.mul_mem (W.test.plus.pow_mem u.property N) hb,
    hh.trans ((congrArg (fun x : U.test.carrier ↦ x ^ N * b) hx).trans hmul)⟩

end

section LaurentMonomials

open LocalChart

-- Laurent polynomial density as in LocalCompletionGerms, for uniqueness at a fixed label.
variable {v : ChartPlace H} {D : CoeffField v} {B : LocalChart.Band}
  {A : LaurentChart D B}

private theorem exists_monomial (Z : LaurentChart D B) (j : exponents v.p) (b : D.L)
    (hb : ∀ N hN, B = .integral N hN → Valued.v b ≤ 1) :
    ∃ f, ∀ i, Z.coeff f i = if i = j then b else 0 := by
  classical
  let a (i : exponents v.p) : D.L := if i = j then b else 0
  have hc (r : ℚ) : Converges D r a := fun c ↦ (Set.finite_singleton j).subset
    (fun i hi ↦ by
      by_contra hij
      exact hi.1 (ite_eq_right hij))
  have ha : Expands D a B := by
    cases B with
    | integral N hN =>
      refine ⟨fun i ↦ ?_, hc N⟩
      dsimp only [a]
      split
      · exact hb N hN rfl
      · simp only [map_zero, zero_le_one]
    | mixed l r hl hlr => exact ⟨hc l, hc r⟩
  obtain ⟨f, hf, _⟩ := Z.existsUnique_of_expands a ha
  exact ⟨f, congrFun hf⟩

private theorem monomial_mul_coeff {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (g : A.test.carrier) (i : exponents v.p) :
    A.coeff (f * g) i = b * A.coeff g (i - j) := by
  classical
  have hsum := A.convolution f g i
  have hs (m : exponents v.p) (hk : m ≠ j) : A.coeff f m * A.coeff g (i - m) = 0 := by
    rw [hf, ite_eq_right hk, zero_mul]
  rw [hsum.unique (hasSum_single j hs), hf j, ite_eq_left rfl]

private theorem monomial_mul {f g : A.test.carrier} {j m : exponents v.p} {b c : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0)
    (hg : ∀ i, A.coeff g i = if i = m then c else 0) (i : exponents v.p) :
    A.coeff (f * g) i = if i = j + m then b * c else 0 := by
  rw [monomial_mul_coeff hf, hg]
  simp only [sub_eq_iff_eq_add, add_comm m j, mul_ite, mul_zero]

private theorem monomial_pow {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (n : ℕ) :
    ∀ i : exponents v.p, A.coeff (f ^ n) i = if i = n • j then b ^ n else 0 := by
  induction n with
  | zero =>
    intro i
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [pow_zero, zero_nsmul, hi] using A.one i
  | succ n ih =>
    intro i
    simp only [pow_succ, monomial_mul ih hf, succ_nsmul]

private theorem clearIndex (j : exponents v.p) :
    ∃ d m l : ℕ, j + m • rootIndex v.p d = l • rootIndex v.p d := by
  obtain ⟨d,m,hm⟩ := (mem_exponents v.prime _).mp j.property
  have he : m + (↑(-m).toNat : ℤ) = (m.toNat : ℤ) := by omega
  have hp : (v.p : ℚ) ≠ 0 := by exact_mod_cast v.prime.ne_zero
  refine ⟨d,(-m).toNat,m.toNat,Subtype.ext ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex]
  rw [(eq_div_iff (pow_ne_zero d hp)).mpr hm, div_eq_mul_inv, ← add_mul]
  exact congrArg (· * ((v.p : ℚ)^d)⁻¹) (by exact_mod_cast he)

end LaurentMonomials

section LaurentUniqueness

open LocalChart

variable {T : TowerParameter D.w M} {N : ℕ} {hN : 1 < N}
  {Z : LaurentChart (baseField D.w) (.integral N hN)}
  (x : ChartPoint T Z) {W : IntegralLocalTest M D.w.w}

private theorem agree_mono (f g : IntegralLocalTest.Hom x.testOverV W)
    (j : exponents D.w.p) (b : D.w.w.adicCompletionIntegers H) (y : Z.test.carrier)
    (hy : ∀ i, Z.coeff y i = if i = j then b.val else 0) :
    f.hom.toRingHom y = g.hom.toRingHom y := by
  obtain ⟨d,m,l,he⟩ := clearIndex j
  let t : Z.test.carrier := T.root x.testOverV d
  have ht (i) : Z.coeff t i = if i = rootIndex D.w.p d then 1 else 0 := by
    simpa only [Subtype.val_inj] using! x.roots d i
  have hb (i) : Z.coeff (x.toV b) i = if i = 0 then b.val else 0 := by
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [hi] using! x.constants b i
  have h : y * t ^ m = x.toV b * t ^ l := Z.ext fun i ↦ by
    rw [monomial_mul hy (monomial_pow ht m), monomial_mul hb (monomial_pow ht l),
      he, zero_add, one_pow, one_pow]
  have hu : IsUnit (T.root W d) := by
    clear h ht t he
    induction d with
    | zero => exact (T.punctured W).isUnit
    | succ d ih => rw [← T.root_pow W d] at ih; exact (isUnit_pow_iff D.w.prime.ne_zero).mp ih
  have hf (u : IntegralLocalTest.Hom x.testOverV W) :
      u.hom.toRingHom y * T.root W d ^ m = W.toV b * T.root W d ^ l := by
    let φ : Z.test.carrier →+* W.test.carrier := u.hom.toRingHom
    have hh := congrArg φ h
    rw [map_mul, map_mul, map_pow, map_pow, show φ t = _ from root_natural (D := D) T u d,
      show φ (x.toV b) = W.toV b from RingHom.congr_fun u.comm_toV b] at hh
    exact hh
  exact (hu.pow m).mul_left_inj.mp ((hf f).trans (hf g).symm)

private theorem chart_unique (f g : IntegralLocalTest.Hom x.testOverV W) :
    f.hom.toRingHom = g.hom.toRingHom := by
  classical
  apply RingHom.ext
  intro a
  refine Set.EqOn.closure ?_ f.hom.continuous_toRingHom g.hom.continuous_toRingHom (Z.dense a)
  intro y hy
  have hfin : (Function.support (Z.coeff y)).Finite := hy
  choose z hz using fun i ↦ exists_monomial Z i (Z.coeff y i) (fun _ _ _ ↦ (Z.expands y).1 i)
  let s := hfin.toFinset
  have he : y = ∑ i ∈ s, z i := Z.ext fun i ↦ by
    simp only [map_sum, Finset.sum_apply, hz, Finset.sum_ite_eq, s, Set.Finite.mem_toFinset,
      Function.mem_support]
    split
    · rfl
    · rename_i h
      exact not_not.mp h
  let φ : Z.test.carrier →+* W.test.carrier := f.hom.toRingHom
  let ψ : Z.test.carrier →+* W.test.carrier := g.hom.toRingHom
  rw [he]
  refine (map_sum φ z s).trans (Eq.trans ?_ (map_sum ψ z s).symm)
  exact Finset.sum_congr rfl fun i _ ↦ agree_mono x f g i ⟨_,(Z.expands y).1 i⟩ _ (hz i)

end LaurentUniqueness

section

private def closedPuncture (W : IntegralLocalTest M D.w.w) (hz : W.toV D.w.π = 0) :
    X M (special D) := by
  have hker : IsLocalRing.maximalIdeal V ≤ RingHom.ker W.toV := by
    have hmax : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
      (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
    rw [hmax, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hz
  let f : k →+* W.test.carrier := Ideal.Quotient.lift _ W.toV (fun _ hb ↦ hker hb)
  refine ⟨W, f, continuous_bot, ?_, rfl⟩
  intro b _
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective b
  exact W.map_plus a

private theorem closed_reach {T : TowerParameter D.w M} (Bds : Bands (D := D) T)
    (W : X M (Zs D).base) (a : Eˣ) :
    ∃ f : Arrow (Zs D) (closedPuncture Bds.S Bds.zero) W, f.a = a := by
  have hz := (special_iff (D := D) W.toIntegralLocalTest).mp ⟨W, rfl⟩
  obtain ⟨p, _, _⟩ := Bds.universal (translate D a W.toIntegralLocalTest) hz
  refine ⟨⟨a, Subgroup.mem_top _, p.hom, ?_, p.map_pt⟩, rfl⟩
  apply RingHom.ext
  intro b
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective b
  exact (RingHom.congr_fun p.comm_toV r).trans (RingHom.congr_fun W.comm r).symm

private def bandTest {T : TowerParameter D.w M} (Bds : Bands (D := D) T) (j : ℕ) :
    X M (Z D).base := integralTest (Bds.U j).point.testOverV

private def bandClosed {T : TowerParameter D.w M} (Bds : Bands (D := D) T) (j : ℕ) :
    Arrow (Z D) (bandTest Bds j) (integralTest Bds.S) :=
  ⟨1, Subgroup.mem_top _, (Bds.toClosed j).hom, (Bds.toClosed j).comm_toV,
    (Bds.toClosed j).map_pt.trans (point_one (Q := Z D) (integralTest Bds.S)).symm⟩

private theorem band_unique {T : TowerParameter D.w M} (Bds : Bands (D := D) T)
    (j : ℕ) (W) (f h : Arrow (Z D) (bandTest Bds j) W) (he : f.a = h.a) : f.φ = h.φ := by
  have hw : W.coeff = W.toV := W.comm
  have hf := f.point
  rw [he] at hf
  let p : IntegralLocalTest.Hom (Bds.U j).point.testOverV (translate D h.a W.toIntegralLocalTest) :=
    ⟨⟨f.φ, hf⟩, f.coeff.trans hw⟩
  let q : IntegralLocalTest.Hom (Bds.U j).point.testOverV (translate D h.a W.toIntegralLocalTest) :=
    ⟨⟨h.φ, h.point⟩, h.coeff.trans hw⟩
  exact UniformTateTest.Hom.ext (chart_unique (Bds.U j).point p q)

private theorem band_arrow {T : TowerParameter D.w M} (Bds : Bands (D := D) T) (j : ℕ)
    (W : X M (Z D).base) (a : Eˣ) (h : Band T (j+2) (translate D a W.toIntegralLocalTest)) :
    ∃ f : Arrow (Z D) (bandTest Bds j) W, f.a = a := by
  obtain ⟨p⟩ := ((Bds.U j).point.factor_iff _).mp h.choose_spec
  have hw : W.coeff = W.toV := W.comm
  exact ⟨⟨a, Subgroup.mem_top _, p.hom, p.comm_toV.trans hw.symm, p.map_pt⟩, rfl⟩

private theorem band_self {T : TowerParameter D.w M} (Bds : Bands (D := D) T) (j : ℕ) :
    Band T (j+2) (bandTest Bds j).toIntegralLocalTest := by
  refine ⟨by omega, ((Bds.U j).point.factor_iff _).mpr ?_⟩
  exact ⟨⟨⟨𝟙 _, PuncturedTowerPoint.map_id _⟩, rfl⟩⟩

end

section

private theorem chart_reach (T : TowerParameter D.w M) (N : ℕ) (hN : 1 < N)
    {B : Base D} (U : X M B)
    (chart : ∀ (W : X M B) (a : Eˣ), Band T N (translate D a W.toIntegralLocalTest) →
      ∃ f : Arrow ⟨B, ⊤⟩ U W, f.a = a) (W : X M B) : Nonempty (Arrow ⟨B, ⊤⟩ U W) := by
  obtain ⟨a, ha⟩ := enter_arbitrary_band T N hN W.toIntegralLocalTest
  exact ⟨(chart W a ha).choose⟩

private theorem chart_labels (T : TowerParameter D.w M) (N : ℕ) (hN : 1 < N)
    {B : Base D} (U : X M B) (hU : Band T N U.toIntegralLocalTest)
    (chart : ∀ a : Eˣ, Band T N (translate D a U.toIntegralLocalTest) →
      ∃ f : Arrow ⟨B, ⊤⟩ U U, f.a = a) (a : Eˣ) :
    (∃ f : Arrow ⟨B, ⊤⟩ U U, f.a = a) ∨ (∃ f : Arrow ⟨B, ⊤⟩ U U, f.a = a⁻¹) := by
  rcases le_total (Valued.v (a : E)) 1 with ha | ha
  · exact Or.inr (chart _ (inverse_stable T N hN U a ha hU))
  · have hb : Valued.v ((a⁻¹ : Eˣ) : E) ≤ 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_le_one_of_one_le₀ ha
    have hi := inverse_stable T N hN U a⁻¹ hb hU
    rw [inv_inv] at hi
    exact Or.inl (chart a hi)

end

-- Glue objects with continuous descent on a single band. Both changes of
-- coefficients use the same construction on labelled arrows.
section

open Algebra.TensorProduct

variable {R S L : Type u} [CommRing R] [CommRing S] [CommRing L]
  {A : CommAlgCat.FiniteEtale.{u} R} {B : CommAlgCat.FiniteEtale.{u} S}
  {C : CommAlgCat.FiniteEtale.{u} L} {r : R →+* S} {s : S →+* L}
  {p : A.obj →+* B.obj} {q : B.obj →+* C.obj}

private theorem model_base (hp : Bands.Pull r A B p) (b : R) :
    p (algebraMap R A.obj b) = algebraMap S B.obj (r b) := by
  let := r.toAlgebra
  obtain ⟨e, he⟩ := hp
  rw [← he, ← algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
  exact e.commutes (r b)

private theorem model_induction (hp : Bands.Pull r A B p) (P : B.obj → Prop)
    (ha : ∀ x y, P x → P y → P (x + y))
    (ht : ∀ (b : S) x, P (b • p x)) (z : B.obj) : P z := by
  let := r.toAlgebra
  obtain ⟨e, he⟩ := hp
  obtain ⟨w, rfl⟩ := e.surjective z
  induction w using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul b x =>
    have h := ht b x
    rwa [← he, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h

private theorem model_ext (hp : Bands.Pull r A B p) {Z : Type u} [CommRing Z]
    {u v : B.obj →+* Z} (hb : ∀ b : S, u (algebraMap S B.obj b) = v (algebraMap S B.obj b))
    (he : u.comp p = v.comp p) : u = v := by
  apply RingHom.ext
  exact model_induction hp (fun x ↦ u x = v x)
    (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun b x ↦ by
      rw [Algebra.smul_def, map_mul, map_mul, hb, show u (p x) = v (p x) from RingHom.congr_fun he x])

private theorem model_comp (hp : Bands.Pull r A B p) (hq : Bands.Pull s B C q) :
    Bands.Pull (s.comp r) A C (q.comp p) := by
  let := r.toAlgebra
  let := s.toAlgebra
  let := (s.comp r).toAlgebra
  have : IsScalarTower R S L := .of_algebraMap_eq' rfl
  obtain ⟨e, he⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨(cancelBaseChange R S L L A.obj).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans d), fun x ↦ ?_⟩
  exact (hd (e (1 ⊗ₜ[R] x))).trans (congrArg q (he x))

/-- Cancel the first base change of a composite, keeping its specified section map. -/
private theorem model_cancel (hp : Bands.Pull r A B p) (s : S →+* L)
    {w : A.obj →+* C.obj} (hw : Bands.Pull (s.comp r) A C w) :
    ∃ q : B.obj →+* C.obj, Bands.Pull s B C q ∧ q.comp p = w := by
  let := r.toAlgebra
  let := s.toAlgebra
  let := (s.comp r).toAlgebra
  have : IsScalarTower R S L := .of_algebraMap_eq' rfl
  obtain ⟨e, he⟩ := hp
  obtain ⟨d, hd⟩ := hw
  let l : L ⊗[S] B.obj ≃ₐ[L] C.obj := (Algebra.TensorProduct.congr AlgEquiv.refl e.symm).trans
    ((cancelBaseChange R S L L A.obj).trans d)
  refine ⟨l.toRingHom.comp includeRight.toRingHom, ⟨l, fun _ ↦ rfl⟩, RingHom.ext fun x ↦ ?_⟩
  refine Eq.trans (show l (1 ⊗ₜ[S] p x) = d (1 ⊗ₜ[R] x) from ?_) (hd x)
  rw [← he]
  suffices d (cancelBaseChange R S L L A.obj
      (1 ⊗ₜ[S] e.symm (e (1 ⊗ₜ[R] x)))) = d (1 ⊗ₜ[R] x) from this
  rw [AlgEquiv.symm_apply_apply, cancelBaseChange_tmul, one_smul]

end

section

/-- A model on one band with cartesian descent along the self-maps of the band.
Only the compact unit part of this descent needs a continuity hypothesis. -/
private structure BandModel {Q : Presentation D} (U : X M Q.base) where
  alg : CommAlgCat.FiniteEtale.{u} U.test.carrier
  op : Arrow Q U U → alg.obj →+* alg.obj
  cart : ∀ e : Arrow Q U U, Bands.Pull e.φ.toRingHom alg alg (op e)
  one : ∀ e : Arrow Q U U, e.a = 1 → op e = RingHom.id _
  mul : ∀ e d j : Arrow Q U U, j.a = e.a * d.a → op j = (op d).comp (op e)
  unique : ∀ W (f h : Arrow Q U W), f.a = h.a → f.φ = h.φ
  reach : ∀ W, Nonempty (Arrow Q U W)
  labels : ∀ a : Eˣ, (∃ e : Arrow Q U U, e.a = a) ∨ (∃ e : Arrow Q U U, e.a = a⁻¹)
  units : ∀ a : D.units, ∃ e : Arrow Q U U, e.a = a.val
  cont : ∀ (e : D.units → Arrow Q U U), (∀ a, (e a).a = a.val) → ∀ x,
    letI := moduleTopology U.test.carrier alg.obj
    Continuous (fun a ↦ op (e a) x)

variable {U W V' : X M Q.base}

private def follow (f : Arrow Q U W) (h : Arrow Q W V') : Arrow Q U V' :=
  ((arrow_laws (Q := Q) U).2 f h).choose

private theorem follow_label (f : Arrow Q U W) (h : Arrow Q W V') :
    (follow f h).a = f.a * h.a := ((arrow_laws (Q := Q) U).2 f h).choose_spec.1

private theorem follow_map (f : Arrow Q U W) (h : Arrow Q W V') :
    (follow f h).φ = f.φ ≫ h.φ := ((arrow_laws (Q := Q) U).2 f h).choose_spec.2

namespace BandModel

private theorem comparable (b : BandModel (Q := Q) U) (f h : Arrow Q U W) :
    (∃ e : Arrow Q U U, h.a = e.a * f.a) ∨ (∃ e : Arrow Q U U, f.a = e.a * h.a) := by
  rcases b.labels (h.a / f.a) with ⟨e, he⟩ | ⟨e, he⟩
  · exact .inl ⟨e, by rw [he, div_mul_cancel]⟩
  · exact .inr ⟨e, by rw [he, inv_div, div_mul_cancel]⟩

private theorem base_comp (b : BandModel (Q := Q) U) (f : Arrow Q U W)
    (h : Arrow Q W V') (j : Arrow Q U V')
    (ha : j.a = f.a * h.a) :
    j.φ.toRingHom = h.φ.toRingHom.comp f.φ.toRingHom := by
  rw [b.unique _ j (follow f h) (ha.trans (follow_label f h).symm), follow_map]
  rfl

private theorem model_at (b : BandModel (Q := Q) U) (W : X M Q.base) :
    ∃ (A : CommAlgCat.FiniteEtale.{u} W.test.carrier) (f : Arrow Q U W)
      (p : b.alg.obj →+* A.obj), Bands.Pull f.φ.toRingHom b.alg A p := by
  obtain ⟨f⟩ := b.reach W
  let := f.φ.toRingHom.toAlgebra
  let A := CommAlgCat.FiniteEtale.of W.test.carrier (W.test.carrier ⊗[U.test.carrier] b.alg.obj)
  exact ⟨A, f, Algebra.TensorProduct.includeRight.toRingHom, AlgEquiv.refl, fun _ ↦ rfl⟩

/-- Compare pullbacks along all arrows to W with the one chosen at W.
Cancellation handles a translate lying on either side of the chosen one. -/
private theorem compare_at (b : BandModel (Q := Q) U) (a f : Arrow Q U W)
    {A : CommAlgCat.FiniteEtale.{u} W.test.carrier}
    (p : b.alg.obj →+* A.obj) (hp : Bands.Pull a.φ.toRingHom b.alg A p) :
    ∃ q : b.alg.obj →+* A.obj, Bands.Pull f.φ.toRingHom b.alg A q ∧
      ((∃ e : Arrow Q U U, f.a = e.a * a.a ∧ q = p.comp (b.op e)) ∨
       (∃ e : Arrow Q U U, a.a = e.a * f.a ∧ p = q.comp (b.op e))) := by
  rcases b.comparable a f with ⟨e, he⟩ | ⟨e, he⟩
  · refine ⟨p.comp (b.op e), ?_, .inl ⟨e, he, rfl⟩⟩
    rw [b.base_comp e a f he]
    exact model_comp (b.cart e) hp
  · rw [b.base_comp e f a he] at hp
    obtain ⟨q, hq, heq⟩ := model_cancel (b.cart e) f.φ.toRingHom hp
    exact ⟨q, hq, .inr ⟨e, he, heq.symm⟩⟩

/-- Compare all the arrows to one test. Two composites with the same label
give equal section maps by the multiplication law and cartesian cancellation. -/
private theorem models (b : BandModel (Q := Q) U) (W : X M Q.base) :
    ∃ (A : CommAlgCat.FiniteEtale.{u} W.test.carrier)
      (q : Arrow Q U W → b.alg.obj →+* A.obj),
      (∀ f, Bands.Pull f.φ.toRingHom b.alg A (q f)) ∧
      ∀ (e : Arrow Q U U) (f j : Arrow Q U W), j.a = e.a * f.a → q j = (q f).comp (b.op e) := by
  obtain ⟨A, a, p, hp⟩ := b.model_at W
  choose q hq hcmp using fun f ↦ b.compare_at a f p hp
  have cross (f : Arrow Q U W) (e d : Arrow Q U U) (h : e.a * f.a = d.a * a.a) :
      (q f).comp (b.op e) = p.comp (b.op d) := by
    rcases hcmp f with ⟨v, hv, hv'⟩ | ⟨v, hv, hv'⟩
    · have hd : d.a = e.a * v.a := mul_right_cancel
        (h.symm.trans (by rw [hv, mul_assoc]))
      rw [hv', b.mul e v d hd, RingHom.comp_assoc]
    · have he : e.a = d.a * v.a := mul_right_cancel
        (h.trans (by rw [hv, mul_assoc]))
      rw [hv', b.mul d v e he, RingHom.comp_assoc]
  refine ⟨A, q, hq, fun e f j hj ↦ ?_⟩
  rcases hcmp j with ⟨d, hd, hd'⟩ | ⟨d, hd, hd'⟩
  · exact hd'.trans (cross f e d (hj.symm.trans hd)).symm
  · apply model_ext (b.cart d)
    · intro r
      have h := model_comp (b.cart e) (hq f)
      rw [← b.base_comp e f j hj] at h
      exact (model_base (hq j) r).trans (model_base h r).symm
    · obtain ⟨i, hi, _⟩ := (arrow_laws (Q := Q) U).1
      have hc := cross f (follow d e) i (by rw [follow_label, hi, one_mul, mul_assoc, ← hj, ← hd])
      rw [b.mul d e _ (follow_label d e), b.one i hi, RingHom.comp_id] at hc
      rw [← hd', RingHom.comp_assoc, hc]

/-- Each target test carries a comparison for every arrow from the chart. -/
private structure Models (b : BandModel (Q := Q) U) where
  alg : ∀ W : X M Q.base, CommAlgCat.FiniteEtale.{u} W.test.carrier
  put : ∀ {W : X M Q.base}, Arrow Q U W → b.alg.obj →+* (alg W).obj
  cart : ∀ {W} (f : Arrow Q U W), Bands.Pull f.φ.toRingHom b.alg (alg W) (put f)
  comp : ∀ {W} (e : Arrow Q U U) (f j : Arrow Q U W), j.a = e.a * f.a →
    put j = (put f).comp (b.op e)

private theorem exists_models (b : BandModel (Q := Q) U) : Nonempty (Models b) := by
  choose A q hq hc using b.models
  exact ⟨⟨A, fun {W} ↦ q W, fun {W} ↦ hq W, fun {W} ↦ hc W⟩⟩

namespace Models

/-- Factoring through the chosen base change also gives the right map along
every other translate. This makes the definition independent of that choice. -/
private theorem extend {b : BandModel (Q := Q) U} (m : Models b) (h : Arrow Q W V') :
    ∃ l : (m.alg W).obj →+* (m.alg V').obj, Bands.Pull h.φ.toRingHom (m.alg W) (m.alg V') l ∧
      ∀ (f : Arrow Q U W) (j : Arrow Q U V'), j.a = f.a * h.a → l.comp (m.put f) = m.put j := by
  obtain ⟨a⟩ := b.reach W
  let t := follow a h
  have ht : t.a = a.a * h.a := follow_label a h
  have hc := m.cart t
  rw [b.base_comp a h t ht] at hc
  obtain ⟨l, hl, he⟩ := model_cancel (m.cart a) h.φ.toRingHom hc
  refine ⟨l, hl, fun f j hj ↦ ?_⟩
  rcases b.comparable a f with ⟨e, ha⟩ | ⟨e, ha⟩
  · have h' : j.a = e.a * t.a := by rw [hj, ha, ht, mul_assoc]
    rw [m.comp e a f ha, m.comp e t j h', ← RingHom.comp_assoc, he]
  · have h' : t.a = e.a * j.a := by rw [ht, ha, hj, mul_assoc]
    apply model_ext (b.cart e)
    · intro r
      have hp := model_comp (m.cart f) hl
      rw [← b.base_comp f h j hj] at hp
      exact (model_base hp r).trans (model_base (m.cart j) r).symm
    · rw [RingHom.comp_assoc, ← m.comp e f a ha, he, ← m.comp e j t h']

private def pull {b : BandModel (Q := Q) U} (m : Models b) (h : Arrow Q W V') :
    (m.alg W).obj →+* (m.alg V').obj := (m.extend h).choose

private theorem cartesian {b : BandModel (Q := Q) U} (m : Models b) (h : Arrow Q W V') :
    Bands.Pull h.φ.toRingHom (m.alg W) (m.alg V') (m.pull h) :=
  (m.extend h).choose_spec.1

private theorem natural {b : BandModel (Q := Q) U} (m : Models b)
    (f : Arrow Q U W) (h : Arrow Q W V') (j : Arrow Q U V') (hj : j.a = f.a * h.a) :
    (m.pull h).comp (m.put f) = m.put j :=
  (m.extend h).choose_spec.2 f j hj

private theorem identity {b : BandModel (Q := Q) U} (m : Models b)
    (h : Arrow Q W W) (ha : h.a = 1) (he : h.φ = 𝟙 W.test) :
    m.pull h = RingHom.id _ := by
  obtain ⟨f⟩ := b.reach W
  apply model_ext (m.cart f)
  · intro r
    exact (model_base (m.cartesian h) r).trans (by rw [he]; rfl)
  · exact m.natural f h f (by rw [ha, mul_one])

private theorem composition {b : BandModel (Q := Q) U} (m : Models b) {T : X M Q.base}
    (h : Arrow Q W V') (g : Arrow Q V' T) (j : Arrow Q W T)
    (ha : j.a = h.a * g.a) (he : j.φ = h.φ ≫ g.φ) :
    m.pull j = (m.pull g).comp (m.pull h) := by
  obtain ⟨f⟩ := b.reach W
  apply model_ext (m.cart f)
  · intro r
    have hj := model_base (m.cartesian j) r
    rw [he] at hj
    exact hj.trans (model_base (model_comp (m.cartesian h) (m.cartesian g)) r).symm
  · have hh := m.natural f h _ (follow_label f h)
    have hg := m.natural (follow f h) g (follow f j)
      (by rw [follow_label, follow_label, ha, mul_assoc])
    exact (m.natural f j _ (follow_label f j)).trans
      ((congrArg (m.pull g).comp hh).trans hg).symm

private theorem model_smul {R S : Type u} [CommRing R] [CommRing S]
    {A : CommAlgCat.FiniteEtale.{u} R} {B : CommAlgCat.FiniteEtale.{u} S}
    {r : R →+* S} {p : A.obj →+* B.obj} (hp : Bands.Pull r A B p) (a : R) (x : A.obj) :
    p (a • x) = r a • p x := by
  rw [Algebra.smul_def, map_mul, model_base hp, Algebra.smul_def]

private theorem put_continuous {b : BandModel (Q := Q) U} (m : Models b) (f : Arrow Q U W) :
    letI := moduleTopology U.test.carrier b.alg.obj
    letI := moduleTopology W.test.carrier (m.alg W).obj
    Continuous (m.put f) := by
  let := moduleTopology U.test.carrier b.alg.obj
  let := moduleTopology W.test.carrier (m.alg W).obj
  have := IsModuleTopology.toContinuousAdd W.test.carrier (m.alg W).obj
  let l : b.alg.obj →ₛₗ[f.φ.toRingHom] (m.alg W).obj :=
    ⟨(m.put f).toAddMonoidHom, model_smul (m.cart f)⟩
  exact IsModuleTopology.continuous_of_linearMapₛₗ f.φ.continuous_toRingHom l

/-- The unit action on a stable test is continuous on sections coming from the band.
Those sections generate the whole algebra as a module over the test. -/
private theorem units_continuous {b : BandModel (Q := Q) U} (m : Models b)
    {L : Type u} [TopologicalSpace L] (h : L → Arrow Q W W)
    (u : L → D.units) (hu : Continuous u) (ha : ∀ t, (h t).a = (u t).val)
    (hc : ∀ r, Continuous (fun t ↦ (h t).φ.toRingHom r)) (x : (m.alg W).obj) :
    letI := moduleTopology W.test.carrier (m.alg W).obj
    Continuous (fun t ↦ m.pull (h t) x) := by
  let := moduleTopology U.test.carrier b.alg.obj
  let := moduleTopology W.test.carrier (m.alg W).obj
  have := IsModuleTopology.toContinuousAdd W.test.carrier (m.alg W).obj
  obtain ⟨f⟩ := b.reach W
  choose e he using b.units
  refine model_induction (m.cart f) (fun y ↦ Continuous (fun t ↦ m.pull (h t) y)) ?_ ?_ x
  · intro y z hy hz
    simp only [map_add]
    exact hy.add hz
  · intro r y
    have ht := (m.put_continuous f).comp ((b.cont e he y).comp hu)
    refine ((hc r).smul ht).congr fun t ↦ ?_
    have hs : (follow f (h t)).a = (e (u t)).a * f.a := by
      rw [follow_label, he, ha, mul_comm]
    have hv := (m.natural f (h t) _ (follow_label f (h t))).trans (m.comp (e (u t)) f _ hs)
    rw [model_smul (m.cartesian (h t))]
    exact congrArg ((h t).φ.toRingHom r • ·) (RingHom.congr_fun hv y).symm

private theorem continuous {b : BandModel (Q := Q) U} (m : Models b)
    (W : X M Q.base) (S : Stable Q W) (x : (m.alg W).obj) :
    letI := moduleTopology W.test.carrier (m.alg W).obj
    Continuous (fun a ↦ m.pull (S.act a) x) := by
  let := moduleTopology W.test.carrier (m.alg W).obj
  have ht : Continuous (fun a : S.group ↦ (S.act a).a) := by
    simp only [S.scalar]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  let L := (fun a : S.group ↦ (S.act a).a) ⁻¹' (D.units : Set Eˣ)
  have hopen : IsOpen L := D.density.2.2.1.preimage ht
  have h1 : (1 : S.group) ∈ L := by
    rw [Set.mem_preimage, S.scalar]
    exact D.units.one_mem
  have near (y : (m.alg W).obj) :
      ContinuousAt (fun a ↦ m.pull (S.act a) y) 1 := by
    refine ContinuousOn.continuousAt (s := L) ?_ (hopen.mem_nhds h1)
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact m.units_continuous (fun a : L ↦ S.act a.val)
      (fun a ↦ ⟨(S.act a.val).a, a.property⟩)
      ((ht.comp continuous_subtypeVal).subtype_mk _) (fun _ ↦ rfl)
      (fun r ↦ (S.continuous r).comp continuous_subtypeVal) y
  apply continuous_iff_continuousAt.mpr
  intro a
  have hc : Continuous (fun t : S.group ↦ a⁻¹ * t) :=
    ((continuous_const (y := a.val.val⁻¹)).mul
      (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _ |>.subtype_mk _
  have h := near (m.pull (S.act a) x)
  rw [← inv_mul_cancel a] at h
  refine (h.comp (hc.continuousAt (x := a))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have he := m.composition (S.act a) (S.act (a⁻¹ * t)) (S.act t)
    (by
      simp only [S.scalar]
      exact congrArg (fun z : S.group ↦ z.val.val) (mul_inv_cancel_left a t).symm)
    (by
      have he := S.mul a (a⁻¹ * t)
      rw [mul_inv_cancel_left] at he
      exact he)
  exact RingHom.congr_fun he x

/-- Glue the cartesian model over the nested translates, retaining all its
specified transition maps and continuity on every stable test. -/
private def cover {b : BandModel (Q := Q) U} (m : Models b) : Cover M Q where
  alg := m.alg
  pull f := m.pull f
  descent :=
    { cartesian := fun f ↦ m.cartesian f
      identity := fun f ↦ m.identity f
      composition := fun f h j ↦ m.composition f h j
      continuous := m.continuous }

end Models

private theorem glue (b : BandModel (Q := Q) U) (s : Arrow Q U W) :
    ∃ (Y : Cover M Q) (p : b.alg.obj →+* (Y.alg W).obj),
      Bands.Pull s.φ.toRingHom b.alg (Y.alg W) p ∧
      ∀ (e : Arrow Q U U) (f : Arrow Q W W), e.a = f.a →
        (Y.pull f).comp p = p.comp (b.op e) := by
  obtain ⟨m⟩ := b.exists_models
  refine ⟨m.cover, m.put s, m.cart s, fun e f he ↦ ?_⟩
  exact (m.natural s f _ (follow_label s f)).trans
    (m.comp e s _ (by rw [follow_label, he, mul_comm]))

end BandModel
end

section

variable {Y Y' : Cover M Q} {S : X M Q.base}

/-- On a chart reaching every test, an equivariant algebra isomorphism
determines an isomorphism of covers, including the inverse on all tests. -/
private theorem iso_of_chart
    (reach : ∀ W, Nonempty (Arrow Q S W))
    (nested : ∀ W (f h : Arrow Q S W),
      (∃ e : Arrow Q S S, h.a = e.a * f.a ∧ h.φ = e.φ ≫ f.φ) ∨
      (∃ e : Arrow Q S S, f.a = e.a * h.a ∧ f.φ = e.φ ≫ h.φ))
    (e : (Y'.alg S).obj ≃ₐ[S.test.carrier] (Y.alg S).obj)
    (he : ∀ f : Arrow Q S S, CommutesAlong (Y := Y) (Z' := Y') f e.toAlgHom e.toAlgHom) :
    Nonempty (Y ≅ Y') := by
  have hi (f : Arrow Q S S) :
      CommutesAlong (Y := Y') (Z' := Y) f e.symm.toAlgHom e.symm.toAlgHom := by
    intro x
    apply e.injective
    exact (e.apply_symm_apply _).trans ((congrArg (Y.pull f) (e.apply_symm_apply x)).symm.trans
      (he f (e.symm x)).symm)
  obtain ⟨l, hl⟩ := glue_chart_map e.toAlgHom he reach nested
  obtain ⟨r, hr⟩ := glue_chart_map e.symm.toAlgHom hi reach nested
  refine ⟨⟨l, r, Cover.Hom.ext (funext fun W ↦ ?_), Cover.Hom.ext (funext fun W ↦ ?_)⟩⟩
  · obtain ⟨f⟩ := reach W
    refine (transport_map (Y := Y) (Z' := Y) f (AlgHom.id _ _)).unique ?_ (fun _ ↦ rfl)
    intro x
    exact (congrArg (l.app W) (hr W f x)).trans
      ((hl W f _).trans (congrArg (Y.pull f) (e.apply_symm_apply x)))
  · obtain ⟨f⟩ := reach W
    refine (transport_map (Y := Y') (Z' := Y') f (AlgHom.id _ _)).unique ?_ (fun _ ↦ rfl)
    intro x
    exact (congrArg (r.app W) (hl W f x)).trans
      ((hr W f _).trans (congrArg (Y'.pull f) (e.symm_apply_apply x)))

end

section

private theorem model_equiv {R L : Type u} [CommRing R] [CommRing L]
    {A : CommAlgCat.FiniteEtale.{u} R} {B C : CommAlgCat.FiniteEtale.{u} L}
    {r : R →+* L} {p : A.obj →+* B.obj} {q : A.obj →+* C.obj}
    (hp : Bands.Pull r A B p) (hq : Bands.Pull r A C q) :
    ∃ e : B.obj ≃ₐ[L] C.obj, ∀ x, e (p x) = q x := by
  let := r.toAlgebra
  obtain ⟨l, hl⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨l.symm.trans d, fun x ↦ ?_⟩
  rw [← hl, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, hd]

private theorem model_equivariant {R : Type u} [CommRing R]
    {S : X M P.base} {Y Z' : Cover M P} {A : CommAlgCat.FiniteEtale.{u} R}
    {r : R →+* S.test.carrier} {p : A.obj →+* (Z'.alg S).obj} {q : A.obj →+* (Y.alg S).obj}
    (hp : Bands.Pull r A (Z'.alg S) p)
    (e : (Z'.alg S).obj ≃ₐ[S.test.carrier] (Y.alg S).obj) (he : ∀ x, e (p x) = q x)
    (f : Arrow P S S) (d : A.obj →+* A.obj)
    (hf : (Z'.pull f).comp p = p.comp d) (hg : (Y.pull f).comp q = q.comp d) :
    CommutesAlong (Y := Y) (Z' := Z') f e.toAlgHom e.toAlgHom := by
  exact model_induction hp (fun x ↦ e (Z'.pull f x) = Y.pull f (e x))
    (fun x y hx hy ↦ by rw [map_add, map_add, map_add, map_add, hx, hy])
    (fun b x ↦ by
      have h : Z'.pull f (p x) = p (d x) := RingHom.congr_fun hf x
      have k' : Y.pull f (q x) = q (d x) := RingHom.congr_fun hg x
      rw [pull_smul, map_smul, map_smul, pull_smul, h, he, he, k'])

private theorem commute_inverse {S : X M P.base} {Y Z' : Cover M P}
    (unique : ∀ f h : Arrow P S S, f.a = h.a → f.φ = h.φ)
    {p : (Z'.alg S).obj →ₐ[S.test.carrier] (Y.alg S).obj}
    (f h : Arrow P S S) (ha : h.a = f.a⁻¹)
    (hh : CommutesAlong (Y := Y) (Z' := Z') h p p) :
    CommutesAlong (Y := Y) (Z' := Z') f p p := by
  obtain ⟨r, hr⟩ := (transport_map (Y := Y) (Z' := Z') f p).exists
  obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := P) _).2 h f
  obtain ⟨l, hl, hl'⟩ := (arrow_laws (Q := P) S).1
  have h1 : j.a = 1 := by rw [hj, ha, inv_mul_cancel]
  have hi : j.φ = 𝟙 S.test := (unique j l (h1.trans hl.symm)).trans hl'
  have hid : CommutesAlong (Y := Y) (Z' := Z') j p p := by
    intro x
    rw [Y.descent.identity j h1 hi, Z'.descent.identity j h1 hi]
    rfl
  have he : r = p := (transport_map (Y := Y) (Z' := Z') j p).unique
    (commute_comp hh hr hj hj') hid
  exact he ▸ hr

/-- An equivariant specialization of the band algebra determines the restriction
of the glued cover. The missing scalar directions on the closed chart follow by inversion. -/
private theorem BandModel.realize {B : Base D} (j : Map ⟨B, ⊤⟩ Q)
    {U : X M Q.base} {S : X M B}
    (b : BandModel (Q := Q) U) (s : Arrow Q U (j.onTest S))
    (closed : ∀ W (a : Eˣ), ∃ f : Arrow ⟨B, ⊤⟩ S W, f.a = a)
    (unique : ∀ W (f h : Arrow ⟨B, ⊤⟩ S W), f.a = h.a → f.φ = h.φ)
    (Y : Cover M ⟨B, ⊤⟩) (p : b.alg.obj →+* (Y.alg S).obj)
    (hp : Bands.Pull s.φ.toRingHom b.alg (Y.alg S) p)
    (hs : ∀ (d : Arrow Q U U) (f : Arrow ⟨B, ⊤⟩ S S), d.a = f.a →
      (Y.pull f).comp p = p.comp (b.op d)) :
    ∃ Z' : Cover M Q, Nonempty ((j.restrict M).obj Z' ≅ Y) := by
  obtain ⟨Z', q, hq, ht⟩ := b.glue s
  let Z₀ := (j.restrict M).obj Z'
  have hq' : Bands.Pull s.φ.toRingHom b.alg (Z₀.alg S) q := hq
  obtain ⟨e, he⟩ := model_equiv hp hq'
  refine ⟨Z', iso_of_chart (Y := Z₀) (Y' := Y) (S := S) (fun W ↦ ⟨(closed W 1).choose⟩)
    (nested_of_labels (B := B) unique (fun a ↦ .inl (closed S a))) e ?_⟩
  have act (d : Arrow Q U U) (f : Arrow ⟨B, ⊤⟩ S S) (hd : d.a = f.a) :
      CommutesAlong (Y := Z₀) (Z' := Y) f e.toAlgHom e.toAlgHom :=
    model_equivariant (Y := Z₀) (Z' := Y) hp e he f (b.op d) (hs d f hd)
      (ht d (j.onArrow f) hd)
  intro f
  rcases b.labels f.a with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact act d f hd
  · obtain ⟨h, hh⟩ := closed S f.a⁻¹
    exact commute_inverse (unique S) f h hh (act d h (hd.trans hh.symm))

end

section GraphDescent

open Algebra.FormallyUnramified
open Algebra.TensorProduct

variable {A A' L : Type u} [CommRing A] [CommRing A'] [Algebra A A']
  [CommRing L] [Algebra A L]

/-- The rank-one locus is clopen, so detection of idempotents suffices
to recognize a rank-one algebra after scalar extension. -/
private theorem rank_one_descent [Module.FinitePresentation A L] [Module.Flat A L]
    (hr : ∀ x : A, IsIdempotentElem x → algebraMap A A' x = 0 → x = 0)
    (hb : Function.Bijective (algebraMap A' (A' ⊗[A] L))) :
    Function.Bijective (algebraMap A L) := by
  have hc := (Module.isLocallyConstant_rankAtStalk (R := A) (M := L)).isClopen_fiber 1
  obtain ⟨e, he, hU⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hc.compl
  have hzero : algebraMap A A' e = 0 := by
    apply (he.map (algebraMap A A')).eq_zero_of_isNilpotent
    rw [← mem_nilradical, PrimeSpectrum.nilradical_eq_iInf, Ideal.mem_iInf]
    intro q
    have hq := congrFun (Module.algebraMap_bijective_iff_rankAtStalk.mpr hb) q
    rw [Module.rankAtStalk_baseChange, Pi.one_apply] at hq
    have hn : q.comap (algebraMap A A') ∉ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) := by
      rw [← hU]
      exact fun h ↦ h hq
    exact Classical.not_not.mp hn
  have he' := hr e he hzero
  apply Module.algebraMap_bijective_iff_rankAtStalk.mp
  funext q
  have hn : q ∉ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) :=
    fun h ↦ h (he'.symm ▸ q.asIdeal.zero_mem)
  rw [← hU] at hn
  exact Classical.not_not.mp hn

end GraphDescent

section

open Algebra.TensorProduct

variable {R S L : Type u} [CommRing R] [CommRing S] [CommRing L]
  {A : CommAlgCat.FiniteEtale.{u} R} {B : CommAlgCat.FiniteEtale.{u} S}
  {C : CommAlgCat.FiniteEtale.{u} L} {r : R →+* S} {s : S →+* L}
  {p : A.obj →+* B.obj} {q : B.obj →+* C.obj}

private theorem pull_id (A : CommAlgCat.FiniteEtale.{u} R) :
    Bands.Pull (RingHom.id _) A A (RingHom.id _) :=
  ⟨Algebra.TensorProduct.lid _ _, fun _ ↦
    (Algebra.TensorProduct.lid_tmul _ _).trans (one_smul _ _)⟩

private theorem pull_exists (A : CommAlgCat.FiniteEtale.{u} R) (r : R →+* S) :
    ∃ (B : CommAlgCat.FiniteEtale.{u} S) (p : A.obj →+* B.obj), Bands.Pull r A B p := by
  let := r.toAlgebra
  exact ⟨CommAlgCat.FiniteEtale.of S (S ⊗[R] A.obj), includeRight.toRingHom,
    AlgEquiv.refl, fun _ ↦ rfl⟩

private theorem pull_factor (hp : Bands.Pull r A B p) (s : S →+* L)
    {w : A.obj →+* C.obj} (hw : ∀ x, w (algebraMap R A.obj x) = algebraMap L C.obj (s (r x))) :
    ∃ q : B.obj →+* C.obj, q.comp p = w ∧
      ∀ x, q (algebraMap S B.obj x) = algebraMap L C.obj (s x) := by
  obtain ⟨q, he, hq⟩ := factor_evaluation r ((algebraMap L C.obj).comp s) p w hp hw
  exact ⟨q, RingHom.ext he, hq⟩

private theorem pull_zero [IsDomain S] [Nontrivial L] (hq : Bands.Pull s B C q)
    (x : B.obj) (hx : IsIdempotentElem x) (h : q x = 0) : x = 0 := by
  let := s.toAlgebra
  obtain ⟨e, he⟩ := hq
  exact band_idempotent (R := S) (S := L) hx (e.injective
    ((he x).trans (h.trans (map_zero e).symm)))

/-- Two finite étale models on an integral chart see isomorphisms on any
nonempty specialization. The relative rank of the map is then one. -/
private theorem pull_bijective [IsDomain S] [Nontrivial L] (hq : Bands.Pull s B C q)
    {B' : CommAlgCat.FiniteEtale.{u} S} (f : B'.obj →ₐ[S] B.obj)
    (hf : Bands.Pull s B' C (q.comp f.toRingHom)) : Function.Bijective f := by
  let t := q.comp f.toRingHom
  let := f.toRingHom.toAlgebra
  let := t.toAlgebra
  have : IsScalarTower S B'.obj B.obj := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : Algebra.Etale B'.obj B.obj := .of_restrictScalars S _ _
  have : Module.Finite B'.obj B.obj := .of_restrictScalars_finite S _ _
  have : Module.FinitePresentation B'.obj B.obj := .of_finite_of_finitePresentation _ _
  apply rank_one_descent (A := B'.obj) (A' := C.obj) (L := B.obj) (pull_zero hf)
  let Z := C.obj ⊗[B'.obj] B.obj
  let i : C.obj →+* Z := algebraMap C.obj Z
  let j : B.obj →+* Z := includeRight.toRingHom
  have h (x : B'.obj) : j (f x) = i (t x) := by
    exact (algebraMap_apply' (R := B'.obj) (A := C.obj) (B := B.obj) x).symm.trans
      (IsScalarTower.algebraMap_apply B'.obj C.obj Z x)
  obtain ⟨a, ha, ha'⟩ := factor_evaluation s (i.comp (algebraMap L C.obj)) q j hq
    (fun x ↦ (congrArg j (f.commutes x).symm).trans
      ((h _).trans (congrArg i (model_base hf x))))
  have hai : a = i := model_ext hf ha' (RingHom.ext fun x ↦ (ha (f x)).trans (h x))
  let u : B.obj →ₐ[B'.obj] C.obj := { toRingHom := q, commutes' := fun _ ↦ rfl }
  let v := AlgHom.liftEquiv B'.obj C.obj B.obj C.obj u
  refine ⟨Function.LeftInverse.injective (g := v) (fun x ↦ v.commutes x), ?_⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x+y, map_add _ _ _⟩
  | tmul x y =>
    have hj : i (q y) = 1 ⊗ₜ[B'.obj] y := hai ▸ ha y
    exact ⟨x * q y, (map_mul i x (q y)).trans (by
      rw [hj]; exact (tmul_mul_tmul (R := B'.obj) x (1 : C.obj) (1 : B.obj) y).trans (by rw [mul_one, one_mul]))⟩

/-- A semilinear map between models is cartesian if its specialization is.
Apply rank detection to the induced linear map out of the base change. -/
private theorem pull_detect [IsDomain S] [Nontrivial L] (hq : Bands.Pull s B C q)
    (hb : ∀ x, p (algebraMap R A.obj x) = algebraMap S B.obj (r x))
    (h : Bands.Pull (s.comp r) A C (q.comp p)) : Bands.Pull r A B p := by
  obtain ⟨B', u, hu⟩ := pull_exists A r
  obtain ⟨f, he, hf⟩ := pull_factor (C := B) hu (RingHom.id _) (w := p) hb
  obtain ⟨a, ha, ha'⟩ := model_cancel hu s h
  have eq : a = q.comp f := by
    apply model_ext hu
    · intro x
      rw [model_base ha, RingHom.comp_apply, hf, model_base hq, RingHom.id_apply]
    · rw [ha', RingHom.comp_assoc, he]
  let l : B'.obj →ₐ[S] B.obj := { toRingHom := f, commutes' := hf }
  let e := AlgEquiv.ofBijective l (pull_bijective hq l (eq ▸ ha))
  let := r.toAlgebra
  obtain ⟨d, hd⟩ := hu
  exact ⟨d.trans e, fun x ↦ (congrArg f (hd x)).trans (RingHom.congr_fun he x)⟩

/-- Two cartesian lifts of the same semilinear map agree. -/
private theorem pull_unique [IsDomain S] [Nontrivial L] (hq : Bands.Pull s B C q)
    {v : A.obj →+* B.obj} (hp : Bands.Pull r A B p) (hv : Bands.Pull r A B v)
    (he : q.comp p = q.comp v) : p = v := by
  obtain ⟨e, h⟩ := model_equiv hp hv
  have hc : q.comp e.toRingHom = q := by
    apply model_ext hp
    · intro x
      exact congrArg q (e.commutes x)
    · rw [RingHom.comp_assoc, RingHom.ext (show ∀ x, (e.toRingHom.comp p) x = v x from h), he]
  let f := e.toAlgHom
  let g := AlgHom.id S B.obj
  let d := Algebra.FormallyUnramified.equalizerIdempotent f g
  have hz : q (1 - d) = 0 := by
    let := s.toAlgebra
    let := Algebra.compHom C.obj s
    let l : B.obj →ₐ[S] C.obj := { toRingHom := q, commutes' := model_base hq }
    have hl : l.comp f = l.comp g := AlgHom.ext fun x ↦ RingHom.congr_fun hc x
    suffices l (1 - d) = 0 from this
    dsimp only [d]
    rw [map_sub, map_one, Algebra.FormallyUnramified.map_equalizerIdempotent, hl,
      Algebra.FormallyUnramified.equalizerIdempotent_self, sub_self]
  have heq : f = g := Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff.mp
    (sub_eq_zero.mp (pull_zero hq _ (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent
      f g).one_sub hz)).symm
  exact RingHom.ext fun x ↦ (AlgHom.congr_fun heq (p x)).symm.trans (h x)

end

section

variable {R L : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [TopologicalSpace L] {A : CommAlgCat.FiniteEtale.{u} R}
  {B : CommAlgCat.FiniteEtale.{u} C(L, R)} {p : A.obj →+* B.obj}

/-- Sections over a constant family are exactly continuous families of sections.
Use a finite projective splitting to give the inverse to evaluation. -/
private theorem family_sections (hp : Bands.Pull ContinuousMap.C A B p)
    (v : L → B.obj →+* A.obj)
    (hv : ∀ t b, v t (algebraMap C(L, R) B.obj b) = algebraMap R A.obj (b t))
    (he : ∀ t x, v t (p x) = x) :
    letI := moduleTopology R A.obj
    (∀ x y, (∀ t, v t x = v t y) → x = y) ∧
    ∀ f : L → A.obj, Continuous f → ∃ x, ∀ t, v t x = f t := by
  let := moduleTopology R A.obj
  have : Module.FinitePresentation R A.obj := .of_finite_of_finitePresentation _ _
  have : Module.Projective R A.obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, d, j, _, _, hj⟩ := Module.Finite.exists_comp_eq_id_of_projective R A.obj
  let w (i : Fin n) := d (Pi.single i 1)
  have decomp (x : A.obj) : ∑ i, j x i • w i = x := by
    have h : ∑ i, j x i • Pi.single i (1 : R) = j x := by
      ext t
      simp [Finset.sum_apply, Pi.single_apply]
    apply Eq.trans _ (LinearMap.congr_fun hj x)
    conv_rhs => rw [LinearMap.comp_apply, ← h, map_sum]
    simp only [map_smul, w]
  have hs (t : L) (b : C(L, R)) (x) : v t (b • p x) = b t • x := by
    rw [Algebra.smul_def, map_mul, hv, he, Algebra.smul_def]
  have rep (x : B.obj) : ∃ b : Fin n → C(L, R),
      (∀ i t, b i t = j (v t x) i) ∧ ∑ i, b i • p (w i) = x := by
    refine model_induction hp (fun x ↦ ∃ b : Fin n → C(L, R),
      (∀ i t, b i t = j (v t x) i) ∧ ∑ i, b i • p (w i) = x) ?_ ?_ x
    · rintro x y ⟨b, hb, bx⟩ ⟨c, hc, cy⟩
      exact ⟨fun i ↦ b i + c i, fun i t ↦ by
        rw [add_apply, hb, hc, map_add, map_add, Pi.add_apply],
        by simp only [add_smul, Finset.sum_add_distrib, bx, cy]⟩
    · intro b x
      refine ⟨fun i ↦ b * ContinuousMap.C (j x i), fun i t ↦ ?_, ?_⟩
      · rw [hs, map_smul]; rfl
      · conv_rhs => rw [← decomp x]
        simp only [map_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_smul, Algebra.smul_def (j x i), map_mul, model_base hp, Algebra.smul_def (ContinuousMap.C _)]
  constructor
  · intro x y h
    obtain ⟨b, hb, bx⟩ := rep x
    obtain ⟨c, hc, cy⟩ := rep y
    have e : b = c := funext fun i ↦ ContinuousMap.ext fun t ↦ by rw [hb, hc, h]
    exact bx.symm.trans (e ▸ cy)
  · intro f hf
    let b (i : Fin n) : C(L, R) := ⟨fun t ↦ j (f t) i,
      (continuous_apply i).comp ((IsModuleTopology.continuous_of_linearMap j).comp hf)⟩
    refine ⟨∑ i, b i • p (w i), fun t ↦ ?_⟩
    simp only [map_sum, hs]
    exact decomp _

end

section

variable {R S L : Type u} [CommRing R] [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [TopologicalSpace L] {A : CommAlgCat.FiniteEtale.{u} R}
  {B : CommAlgCat.FiniteEtale.{u} S} {C : CommAlgCat.FiniteEtale.{u} C(L, S)}
  {p : A.obj →+* B.obj} {q : A.obj →+* C.obj} {r : R →+* S}

private theorem family_eval (hp : Bands.Pull r A B p) (hq : Bands.Pull (ContinuousMap.C.comp r) A C q)
    (ev : L → C(L, S) →+* S) (he : ∀ t b, ev t b = b t) :
    ∃ v : L → C.obj →+* B.obj, (∀ t, Bands.Pull (ev t) C B (v t)) ∧
      (∀ t, (v t).comp q = p) ∧
      ∀ x, letI := moduleTopology S B.obj
           Continuous (fun t ↦ v t x) := by
  have hh (t) : Bands.Pull ((ev t).comp (ContinuousMap.C.comp r)) A B p := by
    rwa [show (ev t).comp (ContinuousMap.C.comp r) = r from RingHom.ext fun x ↦ he t _]
  choose v hv hv' using fun t ↦ model_cancel hq (ev t) (hh t)
  refine ⟨v, hv, hv', fun x ↦ ?_⟩
  let := moduleTopology S B.obj
  have := IsModuleTopology.toContinuousAdd S B.obj
  refine model_induction hq (fun x ↦ Continuous (fun t ↦ v t x)) ?_ ?_ x
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy
  · intro b y
    refine (b.continuous.smul (continuous_const (y := p y))).congr fun t ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, model_base (hv t), he,
      show v t (q y) = p y from RingHom.congr_fun (hv' t) y]
    rfl

private theorem family_map {w : B.obj →+* C.obj} (hw : Bands.Pull ContinuousMap.C B C w)
    (v : L → C.obj →+* B.obj)
    (hv : ∀ t b, v t (algebraMap C(L, S) C.obj b) = algebraMap S B.obj (b t))
    (he : ∀ t x, v t (w x) = x)
    (a : R →+* C(L, S)) (f : L → A.obj →+* B.obj)
    (hf : ∀ t x, f t (algebraMap R A.obj x) = algebraMap S B.obj (a x t))
    (hc : ∀ x, letI := moduleTopology S B.obj
               Continuous (fun t ↦ f t x)) :
    ∃ m : A.obj →+* C.obj, (∀ t, (v t).comp m = f t) ∧
      ∀ x, m (algebraMap R A.obj x) = algebraMap C(L, S) C.obj (a x) := by
  obtain ⟨ext, sur⟩ := family_sections hw v hv he
  choose m hm using fun x ↦ sur _ (hc x)
  let l : A.obj →+* C.obj :=
    { toFun := m
      map_one' := ext _ _ fun t ↦ by rw [hm, map_one, map_one]
      map_zero' := ext _ _ fun t ↦ by rw [hm, map_zero, map_zero]
      map_add' := fun x y ↦ ext _ _ fun t ↦ by rw [hm, map_add, map_add, hm, hm]
      map_mul' := fun x y ↦ ext _ _ fun t ↦ by rw [hm, map_mul, map_mul, hm, hm] }
  exact ⟨l, fun t ↦ RingHom.ext fun x ↦ hm x t, fun x ↦
    ext _ _ fun t ↦ (hm _ t).trans ((hf t x).trans (hv t _).symm)⟩

end

section

variable {T : TowerParameter D.w M}

private def closedTest (Bds : Bands (D := D) T) : X M (Zs D).base :=
  closedPuncture Bds.S Bds.zero

/-- Uniqueness of labelled arrows from the closed puncture follows from
its universal property applied to the translated target. -/
private theorem closed_unique (Bds : Bands (D := D) T)
    (W) (f h : Arrow (Zs D) (closedTest Bds) W)
    (he : f.a = h.a) : f.φ = h.φ := by
  have hz := (special_iff (D := D) W.toIntegralLocalTest).mp ⟨W, rfl⟩
  have hf := f.point
  rw [he] at hf
  have comm (a : Arrow (Zs D) (closedTest Bds) W) :
      a.φ.toRingHom.comp Bds.S.toV = W.toV :=
    (congrArg (fun t ↦ t.comp (special D).ι) a.coeff).trans W.comm
  let p : IntegralLocalTest.Hom Bds.S (translate D h.a W.toIntegralLocalTest) :=
    ⟨⟨f.φ, hf⟩, comm f⟩
  let q : IntegralLocalTest.Hom Bds.S (translate D h.a W.toIntegralLocalTest) :=
    ⟨⟨h.φ, h.point⟩, comm h⟩
  have hpq : p = q := (Bds.universal (translate D h.a W.toIntegralLocalTest) hz).unique (by trivial) (by trivial)
  exact congrArg (fun u ↦ u.hom) hpq

private def shrinkArrow (Bds : Bands (D := D) T) {i j : ℕ} (h : i ≤ j) :
    Arrow (Z D) (bandTest Bds i) (bandTest Bds j) :=
  ⟨1, Subgroup.mem_top _, (Bds.transition h).hom, (Bds.transition h).comm_toV,
    (Bds.transition h).map_pt.trans (point_one (Q := Z D) (bandTest Bds j)).symm⟩

end

section

variable {B₀ B₁ : Base D} {ρ : Map ⟨B₀, ⊤⟩ ⟨B₁, ⊤⟩}
  {T : TowerParameter D.w M}

local notation "J" => (Fin 1 → D.units)

/-- The geometric input for contraction. Each band and the closed puncture
represent the indicated tests, also allowing a prescribed scalar label.
Only ordinary finite étale algebras and maps need to descend. -/
private structure Charts (ρ : Map ⟨B₀, ⊤⟩ ⟨B₁, ⊤⟩) (T : TowerParameter D.w M) where
  S : X M B₀
  U : ℕ → X M B₁
  nontrivial : Nontrivial S.test.carrier
  domain : ∀ i, IsDomain (U i).test.carrier
  closedReach : ∀ W (a : Eˣ), ∃ f : Arrow ⟨B₀, ⊤⟩ S W, f.a = a
  closedUnique : ∀ W (f h : Arrow ⟨B₀, ⊤⟩ S W), f.a = h.a → f.φ = h.φ
  self : ∀ i, Band T (i+2) (U i).toIntegralLocalTest
  chart : ∀ i (W : X M B₁) (a : Eˣ), Band T (i+2) (translate D a W.toIntegralLocalTest) →
    ∃ f : Arrow ⟨B₁, ⊤⟩ (U i) W, f.a = a
  unique : ∀ i W (f h : Arrow ⟨B₁, ⊤⟩ (U i) W), f.a = h.a → f.φ = h.φ
  toClosed : ∀ i, Arrow ⟨B₁, ⊤⟩ (U i) (ρ.onTest S)
  transition : ∀ {i j}, i ≤ j → Arrow ⟨B₁, ⊤⟩ (U i) (U j)
  compatible : ∀ {i j} (h : i ≤ j), (toClosed i).a = (transition h).a * (toClosed j).a

private def familyBase {B : Base D} {U W : X M B} (f : Arrow ⟨B, ⊤⟩ U W) :
    C(J, U.test.carrier) →+* C(J, W.test.carrier) :=
  RingHom.compLeftContinuous _ f.φ.toRingHom f.φ.continuous_toRingHom

private def Charts.reduction (U : Charts ρ T) (i : ℕ) :
    (U.U i).test.carrier →+* U.S.test.carrier := (U.toClosed i).φ.toRingHom

private def Charts.familyReduction (U : Charts ρ T) (i : ℕ) :
    C(J, (U.U i).test.carrier) →+* C(J, U.S.test.carrier) := familyBase (U.toClosed i)

/-- The two limit statements used in the proof. The second descends a
map between the specializations of two given models, on the product with Γ. -/
private structure DiagramDescent (ρ : Map ⟨B₀, ⊤⟩ ⟨B₁, ⊤⟩) (T : TowerParameter D.w M)
    extends Charts ρ T where
  objects : ∀ C : CommAlgCat.FiniteEtale.{u} S.test.carrier,
    ∃ (i : ℕ) (A : CommAlgCat.FiniteEtale.{u} (U i).test.carrier) (p : A.obj →+* C.obj),
      Bands.Pull (toClosed i).φ.toRingHom A C p
  maps : ∀ (i : ℕ)
    (Y Z : CommAlgCat.FiniteEtale.{u} C(J, (U i).test.carrier))
    (Y₀ Z₀ : CommAlgCat.FiniteEtale.{u} C(J, S.test.carrier))
    (a : Y.obj →+* Y₀.obj) (b : Z.obj →+* Z₀.obj),
    Bands.Pull (familyBase (toClosed i)) Y Y₀ a →
    Bands.Pull (familyBase (toClosed i)) Z Z₀ b →
    ∀ f : Y₀.obj →ₐ[C(J, S.test.carrier)] Z₀.obj,
    ∃ (j : ℕ) (h : i ≤ j) (Y' Z' : CommAlgCat.FiniteEtale.{u} C(J, (U j).test.carrier))
      (a' : Y.obj →+* Y'.obj) (b' : Z.obj →+* Z'.obj)
      (α : Y'.obj →+* Y₀.obj) (β : Z'.obj →+* Z₀.obj)
      (f' : Y'.obj →ₐ[C(J, (U j).test.carrier)] Z'.obj),
      Bands.Pull (familyBase (transition h)) Y Y' a' ∧
      Bands.Pull (familyBase (transition h)) Z Z' b' ∧
      Bands.Pull (familyBase (toClosed j)) Y' Y₀ α ∧
      Bands.Pull (familyBase (toClosed j)) Z' Z₀ β ∧
      α.comp a' = a ∧ β.comp b' = b ∧ β.comp f'.toRingHom = f.toRingHom.comp α

private theorem band_triangle (Bds : DiagramDescent ρ T) {i j : ℕ} (h : i ≤ j) :
    (Bds.reduction j).comp (Bds.transition h).φ.toRingHom =
      (Bds.reduction i) := by
  have he := Bds.unique i _ (Bds.toClosed i) (follow (Bds.transition h) (Bds.toClosed j))
    ((Bds.compatible h).trans (follow_label _ _).symm)
  rw [follow_map] at he
  exact congrArg (fun f ↦ f.toRingHom) he.symm

/-- Descend the semilinear map on a product. Keep the projection model
cartesian and record the map on the original algebra. -/
private theorem descend_family (Bds : DiagramDescent ρ T) {i : ℕ} (A A' : CommAlgCat.FiniteEtale.{u} (Bds.U i).test.carrier)
    (C : CommAlgCat.FiniteEtale.{u} C(J, Bds.S.test.carrier)) (p : A.obj →+* C.obj) (m : A'.obj →+* C.obj)
    (a : (Bds.U i).test.carrier →+* C(J, (Bds.U i).test.carrier))
    (hp : Bands.Pull ((Bds.familyReduction i).comp ContinuousMap.C) A C p)
    (hm : ∀ x, m (algebraMap (Bds.U i).test.carrier A'.obj x) =
      algebraMap C(J, Bds.S.test.carrier) C.obj (Bds.familyReduction i (a x))) :
    ∃ (j : ℕ) (h : i ≤ j) (B : CommAlgCat.FiniteEtale.{u} C(J, (Bds.U j).test.carrier))
      (q : A.obj →+* B.obj) (l : A'.obj →+* B.obj) (b : B.obj →+* C.obj),
      Bands.Pull (ContinuousMap.C.comp (Bds.transition h).φ.toRingHom) A B q ∧
      Bands.Pull (Bds.familyReduction j) B C b ∧
      b.comp q = p ∧ b.comp l = m ∧
      ∀ x, l (algebraMap (Bds.U i).test.carrier A'.obj x) =
        algebraMap C(J, (Bds.U j).test.carrier) B.obj (familyBase (Bds.transition h) (a x)) := by
  obtain ⟨X, u, hu⟩ := pull_exists A' a
  obtain ⟨Y, v, hv⟩ := pull_exists A (ContinuousMap.C : (Bds.U i).test.carrier →+* C(J, (Bds.U i).test.carrier))
  obtain ⟨Z', w, hw⟩ := pull_exists X (Bds.familyReduction i)
  obtain ⟨d, hd, he⟩ := pull_factor (C := C) (model_comp hu hw) (RingHom.id _) (w := m) hm
  let f : Z'.obj →ₐ[C(J, Bds.S.test.carrier)] C.obj := { toRingHom := d, commutes' := he }
  obtain ⟨g', hg, hg'⟩ := model_cancel hv _ hp
  obtain ⟨j, h, _, B, x, y, α, b, F', hx, hy, _, hb, hα, hβ, hf⟩ :=
    Bds.maps i X Y Z' C w g' hw hg f
  refine ⟨j, h, B, y.comp v, F'.toRingHom.comp (x.comp u), b, model_comp hv hy, hb,
    by rw [← RingHom.comp_assoc, hβ, hg'], ?_, fun z ↦ ?_⟩
  · rw [← RingHom.comp_assoc, hf, RingHom.comp_assoc, ← RingHom.comp_assoc u x α, hα]
    exact hd
  · exact (congrArg F' (model_base (model_comp hu hx) z)).trans (F'.commutes _)

/-- Lift a continuous family on the original sections to a common smaller band. -/
private theorem lift_family (Bds : DiagramDescent ρ T) {i : ℕ}
    {A A' : CommAlgCat.FiniteEtale.{u} (Bds.U i).test.carrier} {C : CommAlgCat.FiniteEtale.{u} Bds.S.test.carrier}
    {p : A.obj →+* C.obj} (hp : Bands.Pull (Bds.reduction i) A C p)
    (a : J → ((Bds.U i).test.carrier →+* (Bds.U i).test.carrier)) (ha : ∀ x, Continuous (fun t ↦ a t x))
    (f : J → A'.obj →+* C.obj)
    (hf : ∀ t x, f t (algebraMap (Bds.U i).test.carrier A'.obj x) =
      algebraMap Bds.S.test.carrier C.obj (Bds.reduction i (a t x)))
    (hc : ∀ x, letI := moduleTopology Bds.S.test.carrier C.obj
               Continuous (fun t ↦ f t x)) :
    ∃ (j : ℕ) (h : i ≤ j) (B : CommAlgCat.FiniteEtale.{u} (Bds.U j).test.carrier) (u : A.obj →+* B.obj)
      (b : B.obj →+* C.obj) (l : J → A'.obj →+* B.obj),
      Bands.Pull (Bds.transition h).φ.toRingHom A B u ∧ Bands.Pull (Bds.reduction j) B C b ∧ b.comp u = p ∧
      (∀ t, b.comp (l t) = f t) ∧
      (∀ t x, l t (algebraMap (Bds.U i).test.carrier A'.obj x) =
        algebraMap (Bds.U j).test.carrier B.obj ((Bds.transition h).φ.toRingHom (a t x))) ∧
      ∀ x, letI := moduleTopology (Bds.U j).test.carrier B.obj
           Continuous (fun t ↦ l t x) := by
  let d : (Bds.U i).test.carrier →+* C(J, (Bds.U i).test.carrier) :=
    { toFun := fun x ↦ ⟨_, ha x⟩
      map_zero' := ContinuousMap.ext fun t ↦ map_zero (a t)
      map_one' := ContinuousMap.ext fun t ↦ map_one (a t)
      map_add' := fun x y ↦ ContinuousMap.ext fun t ↦ map_add (a t) x y
      map_mul' := fun x y ↦ ContinuousMap.ext fun t ↦ map_mul (a t) x y }
  obtain ⟨Z', w, hw⟩ := pull_exists C (ContinuousMap.C : Bds.S.test.carrier →+* C(J, Bds.S.test.carrier))
  obtain ⟨v, hv, he, _⟩ := family_eval (pull_id C) hw (sectionEval Bds.S.test) (fun _ _ ↦ rfl)
  obtain ⟨m, hm, hm'⟩ := family_map (A := A') hw v (fun t ↦ model_base (hv t))
    (fun t x ↦ RingHom.congr_fun (he t) x) ((Bds.familyReduction i).comp d) (fun t ↦ f t)
    hf hc
  obtain ⟨j, h, Y, q, l, y, hq, hy, ey, el, hl⟩ :=
    descend_family Bds A A' Z' (w.comp p) m d (model_comp hp hw) hm'
  obtain ⟨B, u, hu⟩ := pull_exists A (Bds.transition h).φ.toRingHom
  have hp' : Bands.Pull ((Bds.reduction j).comp (Bds.transition h).φ.toRingHom) A C p := by rwa [band_triangle]
  obtain ⟨b, hb, eb⟩ := model_cancel hu _ hp'
  obtain ⟨z, hz, ez, cz⟩ := family_eval hu hq (sectionEval (Bds.U j).test)
    (fun _ _ ↦ rfl)
  refine ⟨j, h, B, u, b, fun t ↦ (z t).comp l, hu, hb, eb, fun t ↦ ?_, fun t x ↦ ?_,
    fun x ↦ cz (l x)⟩
  · have eq : b.comp (z t) = (v t).comp y := by
      apply model_ext hq
      · intro x
        rw [RingHom.comp_apply, RingHom.comp_apply, model_base (hz t), model_base hb,
          model_base hy, model_base (hv t)]
        rfl
      · rw [RingHom.comp_assoc, ez, eb, RingHom.comp_assoc, ey, ← RingHom.comp_assoc, he,
          RingHom.id_comp]
    rw [← RingHom.comp_assoc, eq, RingHom.comp_assoc, el, hm]
  · exact (congrArg (z t) (hl x)).trans (model_base (hz t) _)

private def closedAction (Bds : DiagramDescent ρ T) (a : Eˣ) :
    Arrow ⟨B₀, ⊤⟩ Bds.S Bds.S := (Bds.closedReach _ a).choose

private theorem closedLabel (Bds : DiagramDescent ρ T) (a : Eˣ) : (closedAction Bds a).a = a :=
  (Bds.closedReach _ a).choose_spec

private theorem closed_op (Bds : DiagramDescent ρ T) (Y : Cover M ⟨B₀, ⊤⟩) (a b : Eˣ) :
    Y.pull (closedAction Bds (a * b)) = (Y.pull (closedAction Bds b)).comp (Y.pull (closedAction Bds a)) := by
  apply Y.descent.composition
  · rw [closedLabel, closedLabel, closedLabel]
  · exact (Bds.closedUnique _ _ (follow (closedAction Bds a) (closedAction Bds b))
      (by rw [follow_label, closedLabel, closedLabel, closedLabel])).trans
      (follow_map _ _)

private theorem closed_one (Bds : DiagramDescent ρ T) (Y : Cover M ⟨B₀, ⊤⟩) :
    Y.pull (closedAction Bds 1) = RingHom.id _ := by
  obtain ⟨f, hf, he⟩ := (arrow_laws (Q := ⟨B₀, ⊤⟩) Bds.S).1
  exact Y.descent.identity _ (closedLabel Bds 1)
    ((Bds.closedUnique _ _ f ((closedLabel Bds 1).trans hf.symm)).trans he)

private theorem band_square (Bds : DiagramDescent ρ T) {i j : ℕ} (h : i ≤ j)
    (e : Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i)) (d : Arrow ⟨B₁, ⊤⟩ (Bds.U j) (Bds.U j)) (hd : d.a = e.a) :
    (Bds.transition h).φ.toRingHom.comp e.φ.toRingHom = d.φ.toRingHom.comp (Bds.transition h).φ.toRingHom := by
  let f := Bds.transition h
  have hφ := Bds.unique i _ (follow e f) (follow f d) (by rw [follow_label, follow_label,
    hd, mul_comm])
  rw [follow_map, follow_map] at hφ
  exact congrArg (fun x ↦ x.toRingHom) hφ

private theorem sp_square (Bds : DiagramDescent ρ T) {i : ℕ} (e : Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i)) :
    (Bds.reduction i).comp e.φ.toRingHom = (closedAction Bds e.a).φ.toRingHom.comp (Bds.reduction i) := by
  let f : Arrow ⟨B₁, ⊤⟩ (Bds.U i) (ρ.onTest Bds.S) := Bds.toClosed i
  let d := ρ.onArrow (closedAction Bds e.a)
  have hd : d.a = e.a := closedLabel Bds _
  have hφ := Bds.unique i _ (follow e f) (follow f d) (by rw [follow_label, follow_label,
    hd, mul_comm])
  rw [follow_map, follow_map] at hφ
  exact congrArg (fun x ↦ x.toRingHom) hφ

private theorem unit_band (Bds : DiagramDescent ρ T) (i : ℕ) (a : D.units) :
    ∃ e : Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i), e.a = a.val :=
  Bds.chart i _ _ ((units_stable T _ (by omega : 1 < i+2) a a.property _).mpr
    (Bds.self i))

/-- The universal band represents the unit orbit of its own point. Evaluate
the resulting homomorphism on the unit group to get continuity on sections. -/
private theorem band_cont (Bds : DiagramDescent ρ T) (i : ℕ)
    (e : D.units → Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i)) (he : ∀ a, (e a).a = a.val)
    (x : (Bds.U i).test.carrier) : Continuous (fun a ↦ (e a).φ.toRingHom x) := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  let U := Bds.U i
  let W := (orbitTest U).toIntegralLocalTest
  let t := T.root W 0
  obtain ⟨c, hc⟩ := ((T.punctured W).isUnit.pow (i+2)).exists_right_inv
  let b := c * W.toV D.w.π
  have hb : W.toV D.w.π = t ^ (i+2) * b := by
    dsimp only [b, t]
    rw [← mul_assoc, hc, one_mul]
  have hplus : b ∈ W.test.plus := by
    intro a
    let f := orbitAt U a
    obtain ⟨_, d, hd, h⟩ := (units_stable T (i+2) (by omega) a a.property _).mpr
      (Bds.self i)
    have h' := congrArg f.hom.toRingHom hb
    rw [map_mul, map_pow, show f.hom.toRingHom t = _ from root_natural (D := D) T f 0,
      show f.hom.toRingHom (W.toV D.w.π) = _ from RingHom.congr_fun f.comm_toV D.w.π] at h'
    have hu := (T.punctured (translate D a.val U.toIntegralLocalTest)).isUnit
    have hd' := (hu.pow (i+2)).mul_right_inj.mp (h.symm.trans h')
    exact (congrArg (· ∈ U.test.plus) hd').mp hd
  have hW : Band T (i+2) W := ⟨by omega, b, hplus, hb⟩
  have h1 : Band T (i+2) (translate D 1 W) := by
    rw [band_iff_coord T _ (by omega)]
    have he : (translate D 1 W).pt.coord 1 = W.pt.coord 1 :=
      congrArg (fun p ↦ p.coord 1) (point_one (Q := ⟨B₁, ⊤⟩) (orbitTest U))
    rw [he]
    exact (band_iff_coord T W (by omega)).mp hW
  obtain ⟨p, hp⟩ := Bds.chart i (orbitTest U) 1 h1
  let v (a : D.units) : Arrow ⟨B₁, ⊤⟩ (orbitTest U) U :=
    ⟨a.val, Subgroup.mem_top _, orbitEval U.test a, rfl, rfl⟩
  refine (p.φ.toRingHom x : C(D.units, U.test.carrier)).continuous.congr fun a ↦ ?_
  rw [Bds.unique i _ (e a) (follow p (v a)) (by rw [he, follow_label, hp, one_mul]),
    follow_map]
  rfl

private theorem closed_cont (Bds : DiagramDescent ρ T) (Y : Cover M ⟨B₀, ⊤⟩) (x : (Y.alg Bds.S).obj) :
    letI := moduleTopology Bds.S.test.carrier (Y.alg Bds.S).obj
    Continuous (fun a : D.units ↦ Y.pull (closedAction Bds a.val) x) := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  let U := Bds.S
  have hh : ∃ p : Arrow ⟨B₀, ⊤⟩ U (orbitTest U), p.a = 1 := Bds.closedReach _ 1
  obtain ⟨p, hp⟩ := hh
  refine continuous_unit_arrows Y (fun a : D.units ↦ closedAction Bds a.val)
    (fun a ↦ (closedLabel Bds a.val).symm ▸ a.property)
    (continuous_subtypeVal.congr fun a ↦ (closedLabel Bds a.val).symm) ?_ x
  intro b
  let v (a : D.units) : Arrow ⟨B₀, ⊤⟩ (orbitTest U) U :=
    ⟨a.val, Subgroup.mem_top _, orbitEval U.test a, rfl, rfl⟩
  refine (p.φ.toRingHom b : C(D.units, U.test.carrier)).continuous.congr fun a ↦ ?_
  rw [Bds.closedUnique _ (closedAction Bds a.val) (follow p (v a)) (by rw [closedLabel, follow_label, hp, one_mul]),
    follow_map]
  rfl

section

variable {Y : Cover M ⟨B₀, ⊤⟩}

/-- A model of the closed algebra on one band, before lifting the operators. -/
private structure Seed (Bds : DiagramDescent ρ T) (Y : Cover M ⟨B₀, ⊤⟩) (i : ℕ) where
  alg : CommAlgCat.FiniteEtale.{u} (Bds.U i).test.carrier
  red : alg.obj →+* (Y.alg Bds.S).obj
  cart : Bands.Pull (Bds.reduction i) alg (Y.alg Bds.S) red

namespace Seed

variable {i j : ℕ}

private def Acts {Bds : DiagramDescent ρ T} (X : Seed Bds Y i)
    (e : Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i)) (u : X.alg.obj →+* X.alg.obj) : Prop :=
  Bands.Pull e.φ.toRingHom X.alg X.alg u ∧
    X.red.comp u = (Y.pull (closedAction Bds e.a)).comp X.red

/-- Factor a lifted operator through the restriction to a smaller band. -/
private theorem through {Bds : DiagramDescent ρ T} (X : Seed Bds Y i)
    (Z' : Seed Bds Y j) (h : i ≤ j) (u l : X.alg.obj →+* Z'.alg.obj)
    (hu : Bands.Pull (Bds.transition h).φ.toRingHom X.alg Z'.alg u) (eu : Z'.red.comp u = X.red)
    (e : Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i)) (d : Arrow ⟨B₁, ⊤⟩ (Bds.U j) (Bds.U j)) (hd : d.a = e.a)
    (hl : Bands.Pull ((Bds.transition h).φ.toRingHom.comp e.φ.toRingHom) X.alg Z'.alg l)
    (el : Z'.red.comp l = (Y.pull (closedAction Bds e.a)).comp X.red) :
    ∃ v : Z'.alg.obj →+* Z'.alg.obj, Z'.Acts d v ∧ v.comp u = l := by
  rw [band_square Bds h e d hd] at hl
  obtain ⟨v, hv, ev⟩ := model_cancel hu _ hl
  refine ⟨v, ⟨hv, model_ext hu ?_ ?_⟩, ev⟩
  · intro b
    simp only [RingHom.comp_apply]
    rw [model_base hv, model_base Z'.cart,
      model_base Z'.cart, pull_base]
    exact congrArg (algebraMap Bds.S.test.carrier (Y.alg Bds.S).obj) (RingHom.congr_fun (sp_square Bds d) b)
  · rw [RingHom.comp_assoc, ev, el, RingHom.comp_assoc, eu, hd]

/-- Lift a continuous family of scalar operators and shrink the model once.
The output records the base change so that earlier lifts can be transported. -/
private theorem operators {Bds : DiagramDescent ρ T} (X : Seed Bds Y i) [Nontrivial Bds.S.test.carrier]
    (e : ∀ i, J → Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i))
    (he : ∀ i j t, (e j t).a = (e i t).a)
    (ha : ∀ i (x : (Bds.U i).test.carrier), Continuous (fun t ↦ (e i t).φ.toRingHom x))
    (hc : ∀ x, letI := moduleTopology Bds.S.test.carrier (Y.alg Bds.S).obj
               Continuous (fun t ↦ Y.pull (closedAction Bds (e i t).a) x)) :
    ∃ (j : ℕ) (h : i ≤ j) (Z' : Seed Bds Y j) (u : X.alg.obj →+* Z'.alg.obj)
        (v : J → Z'.alg.obj →+* Z'.alg.obj),
      Bands.Pull (Bds.transition h).φ.toRingHom X.alg Z'.alg u ∧ Z'.red.comp u = X.red ∧
      (∀ t, Z'.Acts (e j t) (v t)) ∧
      ∀ x, letI := moduleTopology (Bds.U j).test.carrier Z'.alg.obj
           Continuous (fun t ↦ v t x) := by
  have hf (t : J) (x : (Bds.U i).test.carrier) :
      Y.pull (closedAction Bds (e i t).a) (X.red (algebraMap (Bds.U i).test.carrier X.alg.obj x)) =
        algebraMap Bds.S.test.carrier (Y.alg Bds.S).obj ((Bds.reduction i) ((e i t).φ.toRingHom x)) := by
    rw [model_base X.cart, pull_base]
    exact congrArg (algebraMap Bds.S.test.carrier (Y.alg Bds.S).obj) (RingHom.congr_fun (sp_square Bds (e i t)) x).symm
  obtain ⟨j, h, B, u, b, l, hu, hb, eb, el, hl, cl⟩ := lift_family (A' := X.alg) Bds X.cart
    (fun t ↦ (e i t).φ.toRingHom) (ha i) (fun t ↦ (Y.pull (closedAction Bds (e i t).a)).comp X.red) hf (fun x ↦ hc (X.red x))
  let W : Seed Bds Y j := ⟨B, b, hb⟩
  have : IsDomain (Bds.U j).test.carrier := Bds.domain j
  have cart (t) : Bands.Pull ((Bds.transition h).φ.toRingHom.comp (e i t).φ.toRingHom) X.alg B (l t) := by
    refine pull_detect hb (hl t) ?_
    rw [← RingHom.comp_assoc, band_triangle, sp_square, el]
    exact model_comp X.cart (Y.descent.cartesian (closedAction Bds (e i t).a))
  choose v hv ev using fun t ↦ X.through W h u (l t) hu eb (e i t) (e j t) (he i j t) (cart t) (el t)
  refine ⟨j, h, W, u, v, hu, eb, hv, fun x ↦ ?_⟩
  let := moduleTopology (Bds.U j).test.carrier W.alg.obj
  have := IsModuleTopology.toContinuousAdd (Bds.U j).test.carrier W.alg.obj
  refine model_induction (B := W.alg) hu (fun x ↦ Continuous (fun t ↦ v t x)) ?_ ?_ x
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy
  · intro r y
    have hcont := (ha j r).smul (cl y)
    refine hcont.congr fun t ↦ ?_
    rw [Algebra.smul_def r, map_mul, model_base (hv t).1,
      show v t (u y) = l t y from RingHom.congr_fun (ev t) y]
    exact Algebra.smul_def (R := (Bds.U j).test.carrier) ((e j t).φ.toRingHom r) (l t y)

end Seed
end

section

variable {Y : Cover M ⟨B₀, ⊤⟩}
  {i : ℕ}

namespace Seed

private def Supports {Bds : DiagramDescent ρ T} (X : Seed Bds Y i)
    (a : Eˣ) : Prop :=
  ∃ (e : Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i)) (u : X.alg.obj →+* X.alg.obj), e.a = a ∧ X.Acts e u

private theorem same {Bds : DiagramDescent ρ T} (X : Seed Bds Y i)
    {e d : Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i)} (hd : d.a = e.a)
    {u : X.alg.obj →+* X.alg.obj} (hu : X.Acts e u) : X.Acts d u := by
  exact ⟨by rw [Bds.unique i _ d e hd]; exact hu.1, by rw [hd]; exact hu.2⟩

private theorem idActs {Bds : DiagramDescent ρ T} (X : Seed Bds Y i)
    (e : Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i)) (he : e.a = 1) : X.Acts e (RingHom.id _) := by
  obtain ⟨l, hl, hl'⟩ := (arrow_laws (Q := ⟨B₁, ⊤⟩) (Bds.U i)).1
  constructor
  · rw [Bds.unique i _ e l (he.trans hl.symm), hl']
    exact pull_id _
  · rw [he, closed_one, RingHom.id_comp, RingHom.comp_id]

private theorem compActs {Bds : DiagramDescent ρ T} (X : Seed Bds Y i)
    {e d : Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i)} {u v : X.alg.obj →+* X.alg.obj}
    (hu : X.Acts e u) (hv : X.Acts d v) : X.Acts (follow e d) (v.comp u) := by
  constructor
  · rw [follow_map]
    exact model_comp hu.1 hv.1
  · rw [← RingHom.comp_assoc, hv.2, RingHom.comp_assoc, hu.2, follow_label, closed_op,
      RingHom.comp_assoc]

private theorem support_mul {Bds : DiagramDescent ρ T} (X : Seed Bds Y i)
    {a b : Eˣ} (ha : X.Supports a) (hb : X.Supports b) :
    X.Supports (a * b) := by
  obtain ⟨e, u, rfl, hu⟩ := ha
  obtain ⟨d, v, rfl, hv⟩ := hb
  exact ⟨follow e d, v.comp u, follow_label e d, X.compActs hu hv⟩

private theorem support_pow {Bds : DiagramDescent ρ T} (X : Seed Bds Y i)
    {a : Eˣ} (ha : X.Supports a) (n : ℕ) : X.Supports (a^n) := by
  induction n with
  | zero =>
    obtain ⟨e, he, _⟩ := (arrow_laws (Q := ⟨B₁, ⊤⟩) (Bds.U i)).1
    exact ⟨e, _, he.trans (pow_zero _).symm, X.idActs e he⟩
  | succ n ih => rw [pow_succ]; exact X.support_mul ih ha

/-- When the inverse label already acts, cancel its cartesian pullback.
This avoids assuming a converse to stability of the band under contractions. -/
private theorem invert {Bds : DiagramDescent ρ T} (X : Seed Bds Y i)
    (d : Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i)) (h : X.Supports d.a⁻¹) : ∃ v, X.Acts d v := by
  obtain ⟨e, u, he, hu⟩ := h
  have ha : (follow e d).a = 1 := by rw [follow_label, he, inv_mul_cancel]
  have cart := (X.idActs _ ha).1
  rw [follow_map] at cart
  obtain ⟨v, hv, heq⟩ := model_cancel hu.1 d.φ.toRingHom cart
  refine ⟨v, hv, model_ext hu.1 ?_ ?_⟩
  · intro x
    simp only [RingHom.comp_apply]
    rw [model_base hv, model_base X.cart,
      model_base X.cart, pull_base]
    exact congrArg (algebraMap Bds.S.test.carrier (Y.alg Bds.S).obj) (RingHom.congr_fun (sp_square Bds d) x)
  · rw [RingHom.comp_assoc, heq, RingHom.comp_id, RingHom.comp_assoc, hu.2, ← RingHom.comp_assoc,
      ← closed_op, he, inv_mul_cancel, closed_one, RingHom.id_comp]

private theorem all_acts {Bds : DiagramDescent ρ T} (X : Seed Bds Y i)
    {a : Eˣ} (gen : Function.Surjective
    (fun z : ℤ × D.units ↦ a ^ z.1 * z.2.val)) (ha : X.Supports a⁻¹)
    (units : ∀ b : D.units, X.Supports b.val) (e : Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i)) : ∃ u, X.Acts e u := by
  obtain ⟨⟨n,b⟩, hn⟩ := gen e.a
  have hh : a ^ n * b.val = e.a := hn
  by_cases h : n ≤ 0
  · have hpow : a⁻¹ ^ (-n).toNat = a ^ n := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr h), zpow_neg, inv_zpow, inv_inv]
    obtain ⟨d, u, hd, hu⟩ := X.support_mul (X.support_pow ha (-n).toNat) (units b)
    rw [hpow, hh] at hd
    exact ⟨u, X.same hd.symm hu⟩
  · apply X.invert
    rw [← hh, mul_inv, ← inv_zpow, ← Int.toNat_of_nonneg (le_of_not_ge h), zpow_natCast]
    exact X.support_mul (X.support_pow ha _) (units b⁻¹)

end Seed
end

section

variable {Y : Cover M ⟨B₀, ⊤⟩}
  {i : ℕ}

namespace Seed

private theorem realize {Bds : DiagramDescent ρ T} (X : Seed Bds Y i) [Nontrivial Bds.S.test.carrier]
    {a : Eˣ} (gen : Function.Surjective (fun z : ℤ × D.units ↦ a ^ z.1 * z.2.val))
    (ha : X.Supports a⁻¹) (d : D.units → Arrow ⟨B₁, ⊤⟩ (Bds.U i) (Bds.U i)) (hd : ∀ t, (d t).a = t.val)
    (v : D.units → X.alg.obj →+* X.alg.obj) (hv : ∀ t, X.Acts (d t) (v t))
    (hc : ∀ x, letI := moduleTopology (Bds.U i).test.carrier X.alg.obj
               Continuous (fun t ↦ v t x)) :
    ∃ Z' : Cover M ⟨B₁, ⊤⟩, Nonempty ((ρ.restrict M).obj Z' ≅ Y) := by
  have : IsDomain (Bds.U i).test.carrier := Bds.domain i
  let := moduleTopology (Bds.U i).test.carrier X.alg.obj
  choose op hop using X.all_acts gen ha (fun b ↦ ⟨d b, v b, hd b, hv b⟩)
  have un (e) (u) (hu : X.Acts e u) : op e = u :=
    pull_unique X.cart (hop e).1 hu.1 ((hop e).2.trans hu.2.symm)
  let b : BandModel (Q := ⟨B₁, ⊤⟩) (Bds.U i) :=
    { alg := X.alg
      op := op
      cart := fun e ↦ (hop e).1
      one := fun e h ↦ un e _ (X.idActs e h)
      mul := fun e f j h ↦ un j _ (X.same (h.trans (follow_label e f).symm)
        (X.compActs (hop e) (hop f)))
      unique := Bds.unique i
      reach := chart_reach T (i+2) (by omega) (B := B₁) _ (Bds.chart i)
      labels := chart_labels T (i+2) (by omega) (B := B₁) _ (Bds.self i)
        (Bds.chart i (Bds.U i))
      units := unit_band Bds i
      cont := fun e he x ↦ (hc x).congr fun t ↦ RingHom.congr_fun
        (un (e t) _ (X.same ((he t).trans (hd t).symm) (hv t))).symm x }
  refine BandModel.realize (B := B₀) ρ (S := Bds.S) b (Bds.toClosed i)
    (Bds.closedReach) (Bds.closedUnique) Y X.red X.cart ?_
  intro e f hf
  have h : closedAction Bds e.a = f := by
    have h₁ := (closedLabel Bds e.a).trans hf
    have h₂ := Bds.closedUnique _ _ f h₁
    generalize closedAction Bds e.a = z at h₁ h₂ ⊢
    cases z
    cases f
    cases h₁
    cases h₂
    rfl
  exact (congrArg (fun z ↦ (Y.pull z).comp X.red) h.symm).trans (hop e).2.symm

end Seed

/-- First lift the inverse uniformizer as a constant family, then lift the
unit group. Transport the first lift through the second restriction. -/
private theorem realize_cover (Bds : DiagramDescent ρ T) [Nontrivial Bds.S.test.carrier]
    (Y : Cover M ⟨B₀, ⊤⟩) :
    ∃ Z' : Cover M ⟨B₁, ⊤⟩, Nonempty ((ρ.restrict M).obj Z' ≅ Y) := by
  let := moduleTopology Bds.S.test.carrier (Y.alg Bds.S).obj
  obtain ⟨a, _, ha, gen⟩ := D.generator
  have hav : Valued.v (a : E) ≤ 1 := by rw [ha]; exact WithZero.exp_le_one_iff.mpr (by decide)
  choose e he using fun i ↦ Bds.chart i (Bds.U i) a⁻¹
    (inverse_stable T (i+2) (by omega) (Bds.U i) a hav (Bds.self i))
  obtain ⟨i, A, p, hp⟩ := Bds.objects (Y.alg Bds.S)
  let X : Seed Bds Y i := ⟨A, p, hp⟩
  obtain ⟨j, _, W, _, v, _, _, hv, _⟩ := X.operators (fun i _ ↦ e i)
    (fun i j _ ↦ (he j).trans (he i).symm) (fun _ _ ↦ continuous_const) (fun _ ↦ continuous_const)
  choose d hd using unit_band Bds
  have hc := closed_cont Bds Y
  obtain ⟨k', h, Z', u, w, hu, eu, hw, cw⟩ := W.operators (fun i t ↦ d i (t 0))
    (fun i j t ↦ (hd j _).trans (hd i _).symm)
    (fun i x ↦ (band_cont Bds i (d i) (hd i) x).comp (continuous_apply 0))
    (fun x ↦ by simp only [hd]; exact (hc x).comp (continuous_apply 0))
  let t : Fin 1 → D.units := fun _ ↦ 1
  have hl : Z'.red.comp (u.comp (v t)) = (Y.pull (closedAction Bds (e j).a)).comp W.red := by
    rw [← RingHom.comp_assoc, eu]
    exact (hv t).2
  obtain ⟨r, hr, _⟩ := W.through Z' h u _ hu eu (e j) (e k') ((he k').trans (he j).symm)
    (model_comp (hv t).1 hu) hl
  let := moduleTopology (Bds.U k').test.carrier Z'.alg.obj
  exact Z'.realize gen.surjective ⟨e k', r, he k', hr⟩ (d k') (hd k')
    (fun a ↦ w (fun _ ↦ a)) (fun a ↦ hw (fun _ ↦ a))
    (fun x ↦ (cw x).comp (continuous_pi fun _ ↦ continuous_id))

end

/-- A closed component lifts by descending a constant family and evaluating it.
Cartesian cancellation identifies the resulting target with the prescribed one. -/
private theorem lift_component (Bds : DiagramDescent ρ T) (Y Z' : Cover M ⟨B₁, ⊤⟩)
    (m : (Z'.alg (ρ.onTest Bds.S)).obj →ₐ[(ρ.onTest Bds.S).test.carrier] (Y.alg (ρ.onTest Bds.S)).obj) :
    ∃ j p, CommutesAlong (Y := Y) (Z' := Z') (Bds.toClosed j) p m := by
  let f := Bds.toClosed 0
  let l := m.toRingHom.comp (Z'.pull f)
  have hl (x) : l (algebraMap (Bds.U 0).test.carrier (Z'.alg (Bds.U 0)).obj x) =
      algebraMap (ρ.onTest Bds.S).test.carrier (Y.alg (ρ.onTest Bds.S)).obj (f.φ.toRingHom x) :=
    (congrArg m (pull_base Z' f x)).trans (m.commutes _)
  let := moduleTopology (ρ.onTest Bds.S).test.carrier (Y.alg (ρ.onTest Bds.S)).obj
  have hp : Bands.Pull (Bds.reduction 0) (Y.alg (Bds.U 0)) (Y.alg (ρ.onTest Bds.S)) (Y.pull f) :=
    Y.descent.cartesian f
  obtain ⟨j, h, B, u, b, q, hu, hb, eb, eq, hq, _⟩ :=
    lift_family (A' := Z'.alg (Bds.U 0)) Bds hp (fun _ ↦ RingHom.id _) (fun _ ↦ continuous_const)
      (fun _ ↦ l) (fun _ ↦ hl) (fun _ ↦ continuous_const)
  let t : J := fun _ ↦ 1
  let r := Bds.transition h
  let s := Bds.toClosed j
  have comp (W : Cover M ⟨B₁, ⊤⟩) : (W.pull s).comp (W.pull r) = W.pull f :=
    (W.descent.composition r s f (Bds.compatible h) (UniformTateTest.Hom.ext
      (band_triangle Bds h).symm)).symm
  have cart (W : Cover M ⟨B₁, ⊤⟩) : Bands.Pull r.φ.toRingHom (W.alg (Bds.U 0))
      (W.alg (Bds.U j)) (W.pull r) := W.descent.cartesian r
  obtain ⟨e, he⟩ := compare_specialization _ _ hu (cart Y) hb
    (show Bands.Pull (Bds.reduction j) (Y.alg (Bds.U j)) (Y.alg (ρ.onTest Bds.S)) (Y.pull s) from Y.descent.cartesian s)
    (eb.trans (comp Y).symm)
  obtain ⟨a, ea, ha⟩ := pull_factor (C := B) (cart Z') (RingHom.id _) (w := q t) (hq t)
  let p : (Z'.alg (Bds.U j)).obj →ₐ[(Bds.U j).test.carrier] B.obj := { toRingHom := a, commutes' := ha }
  have hh : b.comp a = m.toRingHom.comp (Z'.pull s) := by
    apply model_ext (cart Z')
    · intro x
      exact ((congrArg b (ha x)).trans (model_base hb x)).trans
        (((congrArg m (pull_base Z' s x)).trans (m.commutes _)).symm)
    · rw [RingHom.comp_assoc, ea, eq, RingHom.comp_assoc, comp]
  exact ⟨j, e.toAlgHom.comp p, fun x ↦ (RingHom.congr_fun hh x).symm.trans (he (a x)).symm⟩

/-- Contraction for either coefficient change. The finite étale equalizer
detects the action laws after specialization, so one profinite factor suffices. -/
private theorem germs_of_diagrams (Bds : DiagramDescent ρ T) : (ρ.restrict M).IsEquivalence := by
  have := Bds.nontrivial
  have bij (Y Z' : Cover M ⟨B₁, ⊤⟩) : Function.Bijective ((ρ.restrict M).map (X := Y) (Y := Z')) := by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro m
    obtain ⟨i, p, hp⟩ := lift_component Bds Y Z' (m.app Bds.S)
    have := Bds.domain i
    have reach := chart_reach T (i+2) (by omega) (Bds.U i) (Bds.chart i)
    have labels := chart_labels T (i+2) (by omega) (Bds.U i) (Bds.self i) (Bds.chart i (Bds.U i))
    exact ((extends_iff_on_chart ρ (Bds.toClosed i) reach
      (nested_of_labels (Bds.unique i) labels) (fun W ↦ ⟨(Bds.closedReach W 1).choose⟩)
      (closed_square ρ (Bds.toClosed i) (Bds.unique i) (Bds.closedReach Bds.S)) m).mpr ⟨p, hp⟩)
  exact { faithful := ⟨fun {Y Z'} ↦ (bij Y Z').injective⟩
          full := ⟨fun {Y Z'} ↦ (bij Y Z').surjective⟩
          essSurj := ⟨realize_cover Bds⟩ }

end

section

variable {T : TowerParameter D.w M}

private theorem descend_single (Bds : Bands (D := D) T)
    (C : CommAlgCat.FiniteEtale.{u} Bds.S.test.carrier) :
    ∃ (i : ℕ) (A : CommAlgCat.FiniteEtale.{u} (Bds.U i).point.testOverV.test.carrier)
      (p : A.obj →+* C.obj), Bands.Pull (Bds.toClosed i).hom.toRingHom A C p := by
  let J₀ := Fin 0 → D.units
  let t : J₀ := fun _ ↦ 1
  obtain ⟨C', w, hw⟩ := pull_exists C (ContinuousMap.C : Bds.S.test.carrier →+* C(J₀, Bds.S.test.carrier))
  obtain ⟨i, A, p, hp⟩ := Bds.descend_object 0 (by decide) C'
  obtain ⟨B, q, hq⟩ := pull_exists A (sectionEval (Bds.U i).point.testOverV.test t)
  have hid : Bands.Pull ((sectionEval Bds.S.test t).comp ContinuousMap.C) C C (RingHom.id _) :=
    pull_id C
  obtain ⟨v, hv, _⟩ := model_cancel hw _ hid
  have ht := model_comp hp hv
  obtain ⟨b, hb, _⟩ := model_cancel hq (Bds.toClosed i).hom.toRingHom ht
  exact ⟨i, B, b, hb⟩

private def arithmeticDiagrams (Bds : Bands (D := D) T) [Nontrivial Bds.S.test.carrier] :
    DiagramDescent (sToV D) T where
  S := closedTest Bds
  U := bandTest Bds
  nontrivial := inferInstanceAs (Nontrivial Bds.S.test.carrier)
  domain i := (Bds.U i).charts.integral.domain
  closedReach := closed_reach Bds
  closedUnique := closed_unique Bds
  self := band_self Bds
  chart := band_arrow Bds
  unique := band_unique Bds
  toClosed := bandClosed Bds
  transition := shrinkArrow Bds
  compatible _ := (one_mul _).symm
  objects := descend_single Bds
  maps := Bds.descend_map 1 (by decide)

end

/-- Paper: Complete (IV.1.6.3.5) (iv:germs), pp. 392–393. Restriction
to the characteristic p puncture is an equivalence with continuous descent.
For the descent of finite diagrams use [Dia, Proposition 11.23(i) and Lemma 15.6]
on the bands and their products with Γ and Γ². -/
theorem germs (D : Place g) (M : IntegralModel c) :
    ((sToV D).restrict M).IsEquivalence := by
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  obtain ⟨Bds, hS, _⟩ := Bands.joint (D := D) T
  exact germs_of_diagrams (arithmeticDiagrams Bds)

section

variable (A : ClosureData D)

/-- In the valuation ring of C each element of the kernel of reduction
has a power divisible by the original uniformizer. -/
private theorem geometric_power (x : normedFieldPlus A.C) (hx : A.red x = 0) :
    ∃ n : ℕ, A.integers D.w.π ∣ x ^ n := by
  let b := A.integers D.w.π
  have hb : (b : A.C) ≠ 0 := by
    have hπ : (D.w.π : K) ≠ 0 :=
      Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)
    exact (RingHom.congr_fun A.over D.w.π).trans_ne ((map_ne_zero A.inc).mpr hπ)
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    ((A.kernel x).mp hx)).eventually (gt_mem_nhds (norm_pos_iff.mpr hb))).exists
  have h : ‖(x : A.C) ^ n / b‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one (norm_pos_iff.mpr hb)]
    exact hn.le
  refine ⟨n, ⟨(x : A.C) ^ n / b, h⟩, Subtype.ext ?_⟩
  exact (mul_div_cancel₀ _ hb).symm

/-- The geometric closed puncture is precisely the limit of the
base-changed bands, already on uniform Tate tests. -/
private theorem geometric_closed_iff (T : TowerParameter D.w M) (U : X M (geometricIntegral A)) :
    (∃ W : X M (geometricSpecial D), (barToOC A).onTest W = U) ↔
      ∀ N : ℕ, 1 < N → Band T N U.toIntegralLocalTest := by
  rw [band_limit]
  constructor
  · rintro ⟨W, rfl⟩
    have hπ : IsLocalRing.residue V D.w.π = 0 := by
      have hh : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
        (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
      rw [IsLocalRing.residue_eq_zero_iff, hh]
      exact Ideal.mem_span_singleton_self _
    have hzero : (geometricSpecial D).ι D.w.π = 0 :=
      (congrArg (algebraMap k (AlgebraicClosure k)) hπ).trans (map_zero _)
    exact (RingHom.congr_fun W.comm _).symm.trans
      ((congrArg W.coeff hzero).trans (map_zero _))
  · intro hπ
    let f : normedFieldPlus A.C →+* U.test.carrier := U.coeff
    have hf : f (A.integers D.w.π) = 0 := (RingHom.congr_fun U.comm _).trans hπ
    have hk : RingHom.ker A.red ≤ RingHom.ker f := by
      intro x hx
      obtain ⟨n, y, hy⟩ := geometric_power A x hx
      have : IsReduced U.test.carrier := Huber.IsUniform.isReduced
      exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨n, by
        rw [← map_pow, hy, map_mul, hf, zero_mul]⟩)
    let r := A.red.liftOfSurjective A.surj ⟨f, hk⟩
    have hr : r.comp A.red = f := RingHom.liftOfSurjective_comp ..
    have hc : r.comp (geometricSpecial D).ι = U.toV := by
      rw [show (geometricSpecial D).ι = A.red.comp A.integers from A.residue.symm,
        ← RingHom.comp_assoc, hr]
      exact U.comm
    have hb (b) : r b ∈ U.test.plus := by
      obtain ⟨x, rfl⟩ := A.surj b
      exact (RingHom.congr_fun hr x).symm ▸ U.bounded x trivial
    exact ⟨⟨U.toIntegralLocalTest, r, continuous_bot, fun b _ ↦ hb b, hc⟩,
      test_eq _ _ rfl (heq_of_eq hr)⟩

end

section

variable {T : TowerParameter D.w M} {A : ClosureData D}

private theorem geometric_unique {B : Base D} {N : ℕ} {U : X M B}
    (hU : GeometricBand.Represents T N U) (W : X M B)
    (f h : Arrow ⟨B, ⊤⟩ U W) (he : f.a = h.a) : f.φ = h.φ := by
  have comm (a : Arrow ⟨B, ⊤⟩ U W) : a.φ.toRingHom.comp U.toV = W.toV := by
    rw [← U.comm, ← RingHom.comp_assoc, a.coeff, W.comm]
  have hf := f.point
  rw [he] at hf
  let p : IntegralLocalTest.Hom U.toIntegralLocalTest (translate D h.a W.toIntegralLocalTest) :=
    ⟨⟨f.φ, hf⟩, comm f⟩
  let q : IntegralLocalTest.Hom U.toIntegralLocalTest (translate D h.a W.toIntegralLocalTest) :=
    ⟨⟨h.φ, h.point⟩, comm h⟩
  exact hU.unique _ p q (f.coeff.trans h.coeff.symm)

private theorem geometric_reach {B : Base D} {N : ℕ} {U : X M B}
    (hU : GeometricBand.Represents T N U) (hb : ∀ b, b ∈ B.plus) (W : X M B) (a : Eˣ)
    (h : Band T N (translate D a W.toIntegralLocalTest)) :
    ∃ f : Arrow ⟨B, ⊤⟩ U W, f.a = a := by
  obtain ⟨φ, hφ⟩ := hU.reach (translate D a W.toIntegralLocalTest) W.coeff
    (fun b ↦ W.bounded b (hb b)) W.comm h
  exact ⟨⟨a, Subgroup.mem_top _, φ.hom, hφ, φ.map_pt⟩, rfl⟩

private theorem geometric_objects (b : GeometricBand.Atlas A T)
    (C : CommAlgCat.FiniteEtale.{u} b.S.test.carrier) :
    ∃ (i : ℕ) (Y : CommAlgCat.FiniteEtale.{u} (b.U i).test.carrier)
      (p : Y.obj →+* C.obj), Bands.Pull (b.sp i).hom.toRingHom Y C p := by
  let J₀ := Fin 0 → D.units
  let t : J₀ := fun _ ↦ 1
  obtain ⟨C', w, hw⟩ := pull_exists C (ContinuousMap.C : b.S.test.carrier →+* C(J₀, b.S.test.carrier))
  obtain ⟨i, Y, p, hp⟩ := b.neighbourhoods.descend_object 0 C'
  obtain ⟨B, q, hq⟩ := pull_exists Y (sectionEval (b.U i).test t)
  have hid : Bands.Pull ((sectionEval b.S.test t).comp ContinuousMap.C) C C (RingHom.id _) :=
    pull_id C
  obtain ⟨v, hv, _⟩ := model_cancel hw _ hid
  have ht := model_comp hp hv
  obtain ⟨u, hu, _⟩ := model_cancel hq (b.sp i).hom.toRingHom ht
  exact ⟨i, B, u, hu⟩

private def geometricDiagrams (b : GeometricBand.Atlas A T) :
    DiagramDescent (barToOC A) T where
  S := b.S
  U := b.U
  nontrivial := b.special.domain.toNontrivial
  domain i := (b.band i).domain
  closedReach W a := geometric_reach b.special (fun _ ↦ trivial) W a
    ((geometric_closed_iff A T ((barToOC A).onTest (translatedTest W a))).mp
      ⟨translatedTest W a, rfl⟩ 2 (by decide))
  closedUnique := geometric_unique b.special
  self i := (b.band i).self
  chart i := geometric_reach (b.band i) (fun _ ↦ trivial)
  unique i := geometric_unique (b.band i)
  toClosed i := ⟨1, Subgroup.mem_top _, (b.sp i).hom, b.sp_coeff i,
    (b.sp i).map_pt.trans (point_one (Q := ZOC A) ((barToOC A).onTest b.S)).symm⟩
  transition {i j} h := ⟨1, Subgroup.mem_top _, (b.res h).hom, b.res_coeff h,
    (b.res h).map_pt.trans (point_one (Q := ZOC A) (b.U j)).symm⟩
  compatible _ := (one_mul _).symm
  objects := geometric_objects b
  maps := b.neighbourhoods.descend_map 1

end

/-- Paper: Complete IV.1.6.4, pp. 393–394. The same contraction over 𝓞_C. -/
theorem geometric_germs (A : ClosureData D) (M : IntegralModel c) :
    ((barToOC A).restrict M).IsEquivalence := by
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  obtain ⟨b⟩ := GeometricBand.atlas_exists A T
  exact germs_of_diagrams (geometricDiagrams b)

end Masullo.PartIV.Chapter1.LocalCompletion
