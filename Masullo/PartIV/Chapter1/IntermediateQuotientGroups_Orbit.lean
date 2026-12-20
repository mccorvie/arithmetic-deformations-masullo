module

public import Masullo.PartIV.Chapter1.LocalCompletionQuotients
import Masullo.PartIV.Chapter1.IntermediateQuotientGroups_Orbit_Imports

/-! Complete IV.1.8 (2026-12-13), p. 400. Equivariance on a coset passes to its closure.

We use the orbit construction of LocalCompletionRestriction over arbitrary
coefficients. Here the maps on the two ends of an arrow can be different.
-/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion.Coset

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "V" => D.w.w.adicCompletionIntegers H

variable {Q : Presentation D}

-- Take the orbit under the compact open unit group, with constant coefficients.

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
  obtain ⟨V', hv, hmul⟩ := isBounded_iff.mp
    (IsUniform.isBounded_powerBoundedSubring (A := T.carrier)) W hw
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
  comm := congrArg
    (RingHom.comp (ContinuousMap.C : U.test.carrier →+* C(D.units, U.test.carrier))) U.comm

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
          ((continuous_const (y := a.val)).mul continuous_subtypeVal).subtype_mk _⟩ :
          C(D.units, D.units))).toRingHom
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
    exact (eq_of_heq (orbit_coord_congr
      (translate_mul D a.val b.val U.toIntegralLocalTest) n)).trans h.symm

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
      ∀ Y : Cover M Q, (Y.pull f).comp (Y.pull (orbitOrigin U)) =
        (Y.pull v).comp (Y.pull ((orbitStable U Q.scalars).act a)) := by
  let S := orbitStable U Q.scalars
  let e := orbitOrigin (Q := Q) U
  obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := Q) _).2 e f
  obtain ⟨v, hv, hv'⟩ := (arrow_laws (Q := Q) _).2 (S.act a⁻¹) j
  have hv1 : v.a = a.val.val⁻¹ * f.a := by
    rw [hv, S.scalar, hj]
    exact congrArg ((a.val.val)⁻¹ * ·) (one_mul f.a)
  refine ⟨v, hv1, fun Y ↦ ?_⟩
  rw [← Y.descent.composition e f j hj hj']
  apply Y.descent.composition
  · rw [hj, S.scalar, hv1, mul_inv_cancel_left]
    exact one_mul _
  · rw [hv', ← Category.assoc, ← S.mul, mul_inv_cancel, S.one, Category.id_comp]

end

section

variable {B : Base D} {Y Y' : Cover M ⟨B, ⊤⟩}

private theorem finiteEtale_t2 {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] (T : CommAlgCat.FiniteEtale.{u} A) :
    letI := moduleTopology A T.obj
    T2Space T.obj := by
  let := moduleTopology A T.obj
  have : Module.FinitePresentation A T.obj := .of_finite_of_finitePresentation _ _
  have : Module.Projective A T.obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨_, _, j, _, hj, _⟩ := Module.Finite.exists_comp_eq_id_of_projective A T.obj
  exact .of_injective_continuous hj (IsModuleTopology.continuous_of_linearMap j)

variable (l : (U : X M B) → (Y'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj)

private theorem stable_square (N : Subgroup (D.v.adicCompletion F)ˣ)
    (hl : ∀ {U W : X M B} (f : Arrow ⟨B, ⊤⟩ U W), f.a ∈ N →
      ∀ x, l W (Y'.pull f x) = Y.pull f (l U x))
    {U : X M B} (S : Stable ⟨B, ⊤⟩ U) (a : S.group)
    (ha : a.val.val ∈ closure (N : Set Eˣ)) (x : (Y'.alg U).obj) :
    l U (Y'.pull (S.act a) x) = Y.pull (S.act a) (l U x) := by
  let := moduleTopology U.test.carrier (Y.alg U).obj
  let := moduleTopology U.test.carrier (Y'.alg U).obj
  have := finiteEtale_t2 (Y.alg U)
  have := IsModuleTopology.toContinuousAdd U.test.carrier (Y.alg U).obj
  have hc : Continuous (l U) := IsModuleTopology.continuous_of_linearMap (l U).toLinearMap
  have ho : IsOpenMap (fun b : S.group ↦ (b.val.val : Eˣ)) :=
    isOpen_univ.isOpenMap_subtypeVal.comp S.isOpen.isOpenMap_subtypeVal
  have he : Set.EqOn (fun b ↦ l U (Y'.pull (S.act b) x))
      (fun b ↦ Y.pull (S.act b) (l U x)) {b : S.group | b.val.val ∈ N} :=
    fun b hb ↦ hl (S.act b) (by rw [S.scalar]; exact hb) x
  exact he.closure (hc.comp (Y'.descent.continuous U S x))
    (Y.descent.continuous U S (l U x))
    (ho.preimage_closure_subset_closure_preimage (s := (N : Set Eˣ)) ha)

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 400. Suppose that l commutes
with N and the square from l to m commutes on a coset N b. The latter square
then commutes on the closure of N b, on every test, including the special bases. -/
theorem square_of_closure (N : Subgroup (D.v.adicCompletion F)ˣ) (m : ∀ U : X M B,
    (Y'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj) (b : Eˣ)
    (hl : ∀ {U W : X M B} (f : Arrow ⟨B, ⊤⟩ U W), f.a ∈ N →
      ∀ x, l W (Y'.pull f x) = Y.pull f (l U x))
    (hm : ∀ {U W : X M B} (f : Arrow ⟨B, ⊤⟩ U W), f.a / b ∈ N →
      ∀ x, m W (Y'.pull f x) = Y.pull f (l U x))
    {U W : X M B} (f : Arrow ⟨B, ⊤⟩ U W) (hf : f.a / b ∈ closure (N : Set Eˣ))
    (x : (Y'.alg U).obj) : m W (Y'.pull f x) = Y.pull f (l U x) := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  -- Choose t in N so that the correction a lies in the compact unit group.
  -- On the orbit test, the arrow factors into a and an arrow over N b.
  have ho : IsOpen {t : Eˣ | f.a / b / t ∈ D.units} :=
    D.density.2.2.1.preimage (f := fun t : Eˣ ↦ f.a / b / t) (continuous_const.div' continuous_id)
  obtain ⟨t, ht, hn⟩ := mem_closure_iff.mp hf _ ho
    (show f.a / b / (f.a / b) ∈ D.units by rw [div_self']; exact D.units.one_mem)
  let S := orbitStable U ⊤
  let a : S.group := ⟨⟨f.a / b / t, Subgroup.mem_top _⟩, ht⟩
  let e := orbitOrigin (Q := ⟨B, ⊤⟩) U
  obtain ⟨v, hv, hc⟩ := orbit_factor (Q := ⟨B, ⊤⟩) f a
  have hvb : v.a / b ∈ N := by
    rw [hv]
    show (f.a / b / t)⁻¹ * f.a / b ∈ N
    rwa [mul_div_assoc, inv_div, div_mul_cancel]
  have ha : a.val.val ∈ closure (N : Set Eˣ) :=
    map_mem_closure (f := fun y : Eˣ ↦ y / t) (x := f.a / b)
      (continuous_id.div' (continuous_const (y := t))) hf (fun _ hx ↦ N.div_mem hx hn)
  have he (z : (Y'.alg (orbitTest U)).obj) :
      m W (Y'.pull f (Y'.pull e z)) = Y.pull f (l U (Y'.pull e z)) := by
    calc
      _ = m W (Y'.pull v (Y'.pull (S.act a) z)) := congrArg (m W) (RingHom.congr_fun (hc Y') z)
      _ = Y.pull v (l _ (Y'.pull (S.act a) z)) := hm v hvb _
      _ = Y.pull v (Y.pull (S.act a) (l _ z)) := congrArg (Y.pull v)
        (stable_square (Y := Y) (Y' := Y') l N hl S a ha z)
      _ = Y.pull f (Y.pull e (l _ z)) := (RingHom.congr_fun (hc Y) _).symm
      _ = _ := congrArg (Y.pull f) (hl e N.one_mem z).symm
  refine pull_induction Y' e (p := fun y ↦ m W (Y'.pull f y) = Y.pull f (l U y)) ?_ ?_ x
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]
  · intro r z
    rw [pull_smul, map_smul, map_smul, pull_smul, he]

end

section

/-- The compact unit orbit is itself a test. Its evaluations are continuous
on every section and jointly detect membership in the plus ring. -/
theorem exists_unit_orbit {B : Base D} (U : X M B) :
    ∃ (V' : X M B) (e : ∀ a : D.units, IntegralLocalTest.Hom
        V'.toIntegralLocalTest (translate D a.val U.toIntegralLocalTest)),
      (∀ a, (e a).hom.toRingHom.comp V'.coeff = U.coeff) ∧
      (∀ x, @Continuous D.units U.test.carrier _ _ (fun a ↦ (e a).hom.toRingHom x)) ∧
      ∀ x, (∀ a, (e a).hom.toRingHom x ∈ U.test.plus) → x ∈ V'.test.plus := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  exact ⟨orbitTest U, orbitAt U, fun _ ↦ rfl,
    fun x ↦ (show C(D.units, U.test.carrier) from x).continuous, fun _ h ↦ h⟩

end

end Masullo.PartIV.Chapter1.LocalCompletion.Coset
