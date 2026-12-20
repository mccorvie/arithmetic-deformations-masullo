module

public import Masullo.PartIV.Chapter1.LocalCompletionRestriction_Descent
import Masullo.PartIV.Chapter1.LocalCompletionRestriction_Charts
import TauCeti.RingTheory.Huber.Normed
import TauCeti.Topology.MetricSpace.Ultra.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.Topology.Algebra.UniformConvergence
import StacksFrontier.RingTheory.Etale.Lifting
import StacksFrontier.RingTheory.Henselian.Pair.FiniteEtale
import StacksFrontier.RingTheory.Henselian.Pair.Operations
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.Topology.Algebra.IsUniformGroup.Quotient
import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
import TauCeti.Topology.Algebra.Ring.MaximalIdeals

/-! Complete IV.1.6.4, pp. 393–394. Construction of the geometric chart system.
For the shrinking condition it suffices to approximate a function by a polynomial
modulo the unit ball. Of its finitely many terms only those with coefficients in
the maximal ideal can be too large, and these decay under restriction. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion.GeometricBand

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Filter
open LocalChart (exponents)
open AddMonoidAlgebra

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "I" => exponents D.w.p

section

private def trivialWeight (K : Type u) [Field K] : Weight K := by
  classical
  refine { v := fun a ↦ if a = 0 then 0 else 1
           zero := ite_eq_left rfl
           pos := fun x hx ↦ by rw [ite_eq_right hx]; exact zero_lt_one
           one := ite_eq_right one_ne_zero
           mul := ?_
           add := ?_
           neg := ?_
           bound := ?_ }
  · intro x y
    by_cases hx : x = 0
    · rw [hx, zero_mul, ite_eq_left rfl, zero_mul]
    by_cases hy : y = 0
    · rw [hy, mul_zero, ite_eq_left rfl, mul_zero]
    rw [ite_eq_right (mul_ne_zero hx hy), ite_eq_right hx, ite_eq_right hy, one_mul]
  · intro x y
    by_cases hx : x = 0
    · subst x
      rw [zero_add]
      exact le_max_right _ _
    apply le_trans _ (le_max_left _ _)
    rw [ite_eq_right hx]
    split
    · exact zero_le_one
    · exact le_rfl
  · intro x
    simp only [neg_eq_zero]
  · intro x
    split
    · exact zero_le_one
    · exact le_rfl

private theorem trivialWeight_unit {K : Type u} [Field K] (x : K) (hx : x ≠ 0) :
    (trivialWeight K).v x = 1 := ite_eq_right hx

private def integralWeight (C : Type u) [NormedField C] [IsUltrametricDist C] (i : ℕ) :
    Weight (normedFieldPlus C) where
  v a := ‖(a : C)‖ ^ (i + 2)
  zero := by rw [Subring.coe_zero, norm_zero, zero_pow (by omega)]
  pos a ha := pow_pos (norm_pos_iff.mpr (fun h ↦ ha (Subtype.ext h))) _
  one := by rw [Subring.coe_one, norm_one, one_pow]
  mul a b := by rw [Subring.coe_mul, norm_mul, mul_pow]
  add a b := by
    rw [Subring.coe_add]
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (IsUltrametricDist.norm_add_le_max _ _) _)
    rcases le_total ‖(a : C)‖ ‖(b : C)‖ with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  neg a := by rw [Subring.coe_neg, norm_neg]
  bound a := pow_le_one₀ (norm_nonneg _) a.property

private theorem integralWeight_cont {C : Type u} [NormedField C] [IsUltrametricDist C]
    (i p : ℕ) (r : Radius) (L : Model (integralWeight C i) r p) :
    Continuous (L.poly.comp singleZeroRingHom) := by
  let f : normedFieldPlus C →+* L.A := L.poly.comp singleZeroRingHom
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : Continuous (fun y : normedFieldPlus C ↦ ‖(y : C) - x‖ ^ (i+2)) :=
    (continuous_subtypeVal.sub continuous_const).norm.pow _
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he : (fun y ↦ dist (f y) (f x)) =
      (fun y : normedFieldPlus C ↦ ‖(y : C) - x‖ ^ (i+2)) := by
    funext y
    rw [dist_eq_norm, ← map_sub]
    exact L.coeff_size (y - x)
  rw [he]
  simpa only [sub_self, norm_zero, zero_pow (by omega : i+2 ≠ 0)] using hc.tendsto x

private theorem integralWeight_dvd {C : Type u} [NormedField C] [IsUltrametricDist C]
    (π : normedFieldPlus C) (hπ : (π : C) ≠ 0) (i : ℕ) (x : normedFieldPlus C) (m : ℕ)
    (h : (integralWeight C i).v x ≤ (‖(π : C)‖ ^ (i+2)) ^ m) : π ^ m ∣ x := by
  have hn : ‖(x : C)‖ ≤ ‖(π : C) ^ m‖ := by
    rw [norm_pow]
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) (by omega : i+2 ≠ 0)).mp
    rw [← pow_mul, mul_comm, pow_mul]
    exact h
  have hx : ‖(x : C) / (π : C) ^ m‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr (pow_ne_zero m hπ))]
    exact hn
  exact ⟨⟨_, hx⟩, Subtype.ext (mul_div_cancel₀ _ (pow_ne_zero m hπ)).symm⟩

end

variable (D)

private theorem closed_zero : (geometricSpecial D).ι D.w.π = 0 := by
  have hπ : IsLocalRing.residue V D.w.π = 0 := by
    have hh : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
      (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
    rw [IsLocalRing.residue_eq_zero_iff, hh]
    exact Ideal.mem_span_singleton_self _
  exact (congrArg (algebraMap k (AlgebraicClosure k)) hπ).trans (map_zero _)

private def closedSpec (r : Radius) : Spec (geometricSpecial D) r 2 where
  w := trivialWeight (AlgebraicClosure k)
  large := by decide
  cont := (extendSpecial D).cont.comp (reduce D).cont
  coeff _ := continuous_bot
  bound := by
    rw [closed_zero]
    exact (trivialWeight (AlgebraicClosure k)).zero.trans_le (sq_nonneg _)
  dvd x m hx := by
    by_cases hm : m = 0
    · rw [hm, pow_zero]
      exact one_dvd _
    by_cases h : x = 0
    · rw [h]
      exact dvd_zero _
    have he := (trivialWeight_unit (K := AlgebraicClosure k) x h).symm.trans_le hx
    exact False.elim ((pow_lt_one₀ (sq_nonneg r.val)
      (pow_lt_one₀ r.pos.le r.lt (by decide : 2 ≠ 0)) hm).not_ge he)

variable {D} (A : ClosureData D)

private theorem pi_pos : 0 < ‖(A.integers D.w.π : A.C)‖ := by
  have hπ : (D.w.π : D.w.w.adicCompletion H) ≠ 0 :=
    Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)
  exact norm_pos_iff.mpr ((RingHom.congr_fun A.over D.w.π).trans_ne ((map_ne_zero A.inc).mpr hπ))

private def radius : Radius where
  val := ‖(A.integers D.w.π : A.C)‖
  pos := pi_pos A
  lt := (A.kernel _).mp ((RingHom.congr_fun A.residue _).trans (closed_zero D))

private def bandSpec (i : ℕ) : Spec (geometricIntegral A) (radius A) (i+2) where
  w := integralWeight A.C i
  large := by omega
  cont := continuous_integers A
  coeff := integralWeight_cont i D.w.p (radius A)
  bound := le_rfl
  dvd := integralWeight_dvd _ (norm_pos_iff.mp (pi_pos A)) i

section Shrink

private theorem term_eventually (i : I) (a : normedFieldPlus A.C)
    (h : term (trivialWeight (AlgebraicClosure k)) (radius A) i (A.red a) ≤ 1) :
    ∀ᶠ j in atTop, term (integralWeight A.C j) (radius A) i a ≤ 1 := by
  by_cases ha : A.red a = 0
  · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ((A.kernel a).mp ha)).comp
      (tendsto_add_atTop_nat 2)
    have ht' := ht.mul_const ((radius A).val ^ (i.val : ℝ))
    rw [zero_mul] at ht'
    exact (ht'.eventually (gt_mem_nhds zero_lt_one)).mono fun j hj ↦ le_of_lt hj
  · have h1 : (trivialWeight (AlgebraicClosure k)).v (A.red a) = 1 := trivialWeight_unit _ ha
    rw [term, h1, one_mul] at h
    exact Eventually.of_forall fun j ↦ (mul_le_of_le_one_left (Real.rpow_nonneg (radius A).pos.le _)
      ((integralWeight A.C j).bound a)).trans h

private theorem poly_eventually (x : AddMonoidAlgebra (normedFieldPlus A.C) I)
    (h : gauss (trivialWeight (AlgebraicClosure k)) (radius A) (mapRingHom I A.red x) ≤ 1) :
    ∀ᶠ j in atTop, gauss (integralWeight A.C j) (radius A) x ≤ 1 := by
  have ht (i : I) := (term_le _ _ (mapRingHom I A.red x) i).trans h
  simp only [coeff_mapRingHom] at ht
  have hu : ∀ᶠ j in atTop, ∀ i ∈ x.coeff.support, term (integralWeight A.C j) (radius A) i (x.coeff i) ≤ 1 :=
    (eventually_all_finset x.coeff.support).mpr fun i _ ↦ term_eventually A i _ (ht i)
  filter_upwards [hu] with j hj
  apply gauss_le
  intro i
  by_cases hi : x.coeff i = 0
  · rw [hi, term_zero]
    exact zero_le_one
  exact hj i (Finsupp.mem_support_iff.mpr hi)

end Shrink

private theorem special_band (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w)
    (f : (geometricSpecial D).R →+* W.test.carrier) (hc : f.comp (geometricSpecial D).ι = W.toV)
    {N : ℕ} (hn : 1 < N) : Band T N W := by
  refine ⟨hn, 0, W.test.plus.zero_mem, ?_⟩
  rw [← hc, RingHom.comp_apply, closed_zero, map_zero, mul_zero]

private theorem wider {T : TowerParameter D.w M} {W : IntegralLocalTest M D.w.w}
    {i j : ℕ} (h : i ≤ j) (hw : Band T (j+2) W) : Band T (i+2) W := by
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ W.test.plus, W.toV D.w.π = T.root W 0 ^ (j+2) * y := hw.choose_spec
  have ht := W.test.mem_plus_of_isTopologicallyNilpotent (T.punctured W).isTopologicallyNilpotent
  refine ⟨by omega, _, W.test.plus.mul_mem (W.test.plus.pow_mem ht (j-i)) hy, ?_⟩
  rw [hy', ← mul_assoc, ← pow_add, show i + 2 + (j - i) = j + 2 by omega]

/-- Universal property at a fixed radius, before adding scalar labels. -/
structure Represents (T : TowerParameter D.w M) {B : Base D} (N : ℕ) (U : X M B) : Prop where
  domain : IsDomain U.test.carrier
  self : Band T N U.toIntegralLocalTest
  reach : ∀ (W : IntegralLocalTest M D.w.w) (f : B.R →+* W.test.carrier),
    (∀ a, f a ∈ W.test.plus) → f.comp B.ι = W.toV → Band T N W →
      ∃ φ : IntegralLocalTest.Hom U.toIntegralLocalTest W, φ.hom.toRingHom.comp U.coeff = f
  unique : ∀ W (f g : IntegralLocalTest.Hom U.toIntegralLocalTest W),
    f.hom.toRingHom.comp U.coeff = g.hom.toRingHom.comp U.coeff → f.hom = g.hom

/-- The universal geometric charts with the restriction maps and analytic
bounds for the henselian argument. -/
structure Atlas (T : TowerParameter D.w M) where
  S : X M (geometricSpecial D)
  U : ℕ → X M (geometricIntegral A)
  special : Represents T 2 S
  band : ∀ i, Represents T (i+2) (U i)
  sp : ∀ i, IntegralLocalTest.Hom (U i).toIntegralLocalTest S.toIntegralLocalTest
  res : ∀ {i j}, i ≤ j → IntegralLocalTest.Hom (U i).toIntegralLocalTest (U j).toIntegralLocalTest
  sp_coeff : ∀ i, (sp i).hom.toRingHom.comp (U i).coeff = S.coeff.comp A.red
  res_coeff : ∀ {i j} (h : i ≤ j), (res h).hom.toRingHom.comp (U i).coeff = (U j).coeff
  section_sp : ∀ i, ∃ s : S.test.carrier → (U i).test.carrier, Continuous s ∧
    Function.RightInverse s (sp i).hom.toRingHom
  shrink : ∀ i (x : (U i).test.carrier), (sp i).hom.toRingHom x = 0 →
    ∃ j : ℕ, ∃ h : i ≤ j, (res h).hom.toRingHom x ∈ (U j).test.plus

section

variable {A} {T : TowerParameter D.w M}

private def compose {U W Z : IntegralLocalTest M D.w.w}
    (f : IntegralLocalTest.Hom U W) (g : IntegralLocalTest.Hom W Z) :
    IntegralLocalTest.Hom U Z :=
  ⟨⟨f.hom ≫ g.hom, by rw [PuncturedTowerPoint.map_comp, f.map_pt, g.map_pt]⟩,
    (RingHom.comp_assoc _ _ _).trans (by rw [f.comm_toV, g.comm_toV])⟩

/-- Specialization commutes with shrinking. -/
theorem Atlas.triangle (b : Atlas A T) {i j : ℕ} (h : i ≤ j) :
    (b.res h).hom ≫ (b.sp j).hom = (b.sp i).hom := by
  apply (b.band i).unique _ (compose (b.res h) (b.sp j)) (b.sp i)
  exact (RingHom.comp_assoc _ _ _).trans (by rw [b.res_coeff, b.sp_coeff, b.sp_coeff])

/-- Restriction maps compose on the nose. -/
theorem Atlas.trans (b : Atlas A T) {i j l : ℕ} (h : i ≤ j) (e : j ≤ l) :
    (b.res h).hom ≫ (b.res e).hom = (b.res (h.trans e)).hom := by
  apply (b.band i).unique _ (compose (b.res h) (b.res e)) (b.res (h.trans e))
  exact (RingHom.comp_assoc _ _ _).trans (by rw [b.res_coeff, b.res_coeff, b.res_coeff])

/-- Forget coefficients to apply finite diagram descent. -/
@[expose] def Atlas.neighbourhoods (b : Atlas A T) : Neighbourhoods T where
  U i := (b.U i).toIntegralLocalTest
  S := b.S.toIntegralLocalTest
  toClosed := b.sp
  transition := b.res
  compatible := b.triangle
  comp := b.trans
  closed_section := b.section_sp
  eventually_plus := b.shrink

end

private theorem represents {B : Base D} {N : ℕ} {r : Radius}
    (s : Spec B r N) (L : Model s.w r D.w.p) (T : TowerParameter D.w M) :
    Represents T N (s.U L T) :=
  ⟨L.domain, s.self L T, s.reach L T, s.unique L T⟩

section

variable (T : TowerParameter D.w M)

local notation "Closed" Ls:arg => Spec.U (closedSpec D (radius A)) Ls T
local notation "OpenBand" Lu:arg i:arg => Spec.U (bandSpec A i) (Lu i) T

private theorem residue_arrow
    (Ls : Model (closedSpec D (radius A)).w (radius A) D.w.p)
    (Lu : ∀ i, Model (bandSpec A i).w (radius A) D.w.p) (i : ℕ) :
    ∃ f : IntegralLocalTest.Hom (OpenBand Lu i).toIntegralLocalTest (Closed Ls).toIntegralLocalTest,
      f.hom.toRingHom.comp (OpenBand Lu i).coeff = (Closed Ls).coeff.comp A.red := by
  refine (bandSpec A i).reach (Lu i) T _ _ (fun a ↦ (Closed Ls).bounded (A.red a) trivial) ?_
    (special_band T _ (Closed Ls).coeff (Closed Ls).comm (by omega))
  exact (RingHom.comp_assoc _ _ _).trans ((congrArg (Closed Ls).coeff.comp A.residue).trans (Closed Ls).comm)

private theorem res_arrow
    (Lu : ∀ i, Model (bandSpec A i).w (radius A) D.w.p) {i j : ℕ} (h : i ≤ j) :
    ∃ f : IntegralLocalTest.Hom (OpenBand Lu i).toIntegralLocalTest (OpenBand Lu j).toIntegralLocalTest,
      f.hom.toRingHom.comp (OpenBand Lu i).coeff = (OpenBand Lu j).coeff :=
  (bandSpec A i).reach (Lu i) T _ _ (fun a ↦ (OpenBand Lu j).bounded a trivial) (OpenBand Lu j).comm
    (wider h ((bandSpec A j).self (Lu j) T))

private theorem sp_section
    (Ls : Model (closedSpec D (radius A)).w (radius A) D.w.p)
    (Lu : ∀ i, Model (bandSpec A i).w (radius A) D.w.p) (i : ℕ)
    (f : IntegralLocalTest.Hom (OpenBand Lu i).toIntegralLocalTest (Closed Ls).toIntegralLocalTest)
    (hf : f.hom.toRingHom.comp (OpenBand Lu i).coeff = (Closed Ls).coeff.comp A.red) :
    ∃ s : (Closed Ls).test.carrier → (OpenBand Lu i).test.carrier, Continuous s ∧
      Function.RightInverse s f.hom.toRingHom :=
  (Lu i).section_of_map Ls A.red A.surj (trivialWeight_unit (K := AlgebraicClosure k))
    f.hom.toRingHom f.hom.continuous_toRingHom
    ((bandSpec A i).map_poly (Lu i) T _ Ls f A.red hf)

private theorem restrict_poly
    (Lu : ∀ i, Model (bandSpec A i).w (radius A) D.w.p) (i j : ℕ)
    (f : IntegralLocalTest.Hom (OpenBand Lu i).toIntegralLocalTest (OpenBand Lu j).toIntegralLocalTest)
    (hf : f.hom.toRingHom.comp (OpenBand Lu i).coeff = (OpenBand Lu j).coeff)
    (x : AddMonoidAlgebra (normedFieldPlus A.C) I) :
    f.hom.toRingHom ((Lu i).poly x) = (Lu j).poly x := by
  have he := (bandSpec A i).map_poly (Lu i) T _ (Lu j) f (RingHom.id _) hf x
  exact he.trans (congrArg (Lu j).poly (AddMonoidAlgebra.ext (Finsupp.ext fun e ↦
    coeff_mapRingHom (RingHom.id _) x e)))

private theorem approximate {P : Type u} (W : UniformTateTest (𝓞 H))
    (p : P → W.carrier) (hp : DenseRange p) (x : W.carrier) :
    ∃ z, x - p z ∈ W.plus := by
  have ho : IsOpen {y | x - y ∈ W.plus} :=
    W.isOpen_plus.preimage (continuous_const.sub continuous_id)
  exact hp.exists_mem_open ho ⟨x, by rw [Set.mem_ofPred_eq, sub_self]; exact W.plus.zero_mem⟩

/-- Reduction of an approximation to a kernel element is in the unit ball.
The polynomial estimate applies to the approximation, and every restriction
already preserves the bound on the error. -/
private theorem shrink_kernel
    (Ls : Model (closedSpec D (radius A)).w (radius A) D.w.p)
    (Lu : ∀ i, Model (bandSpec A i).w (radius A) D.w.p) (i : ℕ)
    (f : IntegralLocalTest.Hom (OpenBand Lu i).toIntegralLocalTest (Closed Ls).toIntegralLocalTest)
    (hf : f.hom.toRingHom.comp (OpenBand Lu i).coeff = (Closed Ls).coeff.comp A.red)
    (g : ∀ {j}, i ≤ j → IntegralLocalTest.Hom (OpenBand Lu i).toIntegralLocalTest
      (OpenBand Lu j).toIntegralLocalTest)
    (hg : ∀ {j} (h : i ≤ j), (g h).hom.toRingHom.comp (OpenBand Lu i).coeff = (OpenBand Lu j).coeff)
    (x : (OpenBand Lu i).test.carrier) (hx : f.hom.toRingHom x = 0) :
    ∃ j : ℕ, ∃ h : i ≤ j, (g h).hom.toRingHom x ∈ (OpenBand Lu j).test.plus := by
  let p : AddMonoidAlgebra (geometricIntegral A).R I → (OpenBand Lu i).test.carrier := (Lu i).poly
  obtain ⟨z, hz⟩ := approximate (OpenBand Lu i).test p (Lu i).dense x
  have he : f.hom.toRingHom ((Lu i).poly z) ∈ (Closed Ls).test.plus := by
    have ht := f.hom.map_mem_plus _ hz
    rw [map_sub, hx, zero_sub] at ht
    exact (Closed Ls).test.plus.neg_mem_iff.mp ht
  have he' := (bandSpec A i).map_poly (Lu i) T _ Ls f A.red hf z
  have hb := (Ls.plus _ _).mp (show Ls.poly (mapRingHom I A.red z) ∈ (Closed Ls).test.plus
    from he' ▸ he)
  obtain ⟨j, h, hj⟩ := ((eventually_ge_atTop i).and (poly_eventually A z
    ((Ls.size _).symm.trans_le hb))).exists
  refine ⟨j, h, ?_⟩
  have hp : (g h).hom.toRingHom ((Lu i).poly z) ∈ (OpenBand Lu j).test.plus := by
    exact (restrict_poly A T Lu i j (g h) (hg h) z).symm ▸
      ((Lu j).plus _ _).mpr (((Lu j).size _).trans_le hj)
  have hs := (g h).hom.map_mem_plus _ hz
  rw [map_sub] at hs
  have ha := (OpenBand Lu j).test.plus.add_mem hs hp
  rwa [sub_add_cancel] at ha

/-- Paper: Complete IV.1.6.4, pp. 393–394. The geometric puncture and
its neighbourhoods with their analytic restriction properties. -/
theorem atlas_exists : Nonempty (Atlas A T) := by
  obtain ⟨Ls⟩ := model_exists (closedSpec D (radius A)).w (radius A) D.w.p
  let Lu (i : ℕ) := (model_exists (bandSpec A i).w (radius A) D.w.p).some
  choose f hf using residue_arrow A T Ls Lu
  let g {i j : ℕ} (h : i ≤ j) := (res_arrow A T Lu h).choose
  have hg {i j : ℕ} (h : i ≤ j) :
      (g h).hom.toRingHom.comp (OpenBand Lu i).coeff = (OpenBand Lu j).coeff :=
    (res_arrow A T Lu h).choose_spec
  exact ⟨{ S := Closed Ls
           U i := OpenBand Lu i
           special := represents _ Ls T
           band i := represents _ (Lu i) T
           sp := f
           res := g
           sp_coeff := hf
           res_coeff := hg
           section_sp i := sp_section A T Ls Lu i (f i) (hf i)
           shrink i := shrink_kernel A T Ls Lu i (f i) (hf i) g hg }⟩

end

end Masullo.PartIV.Chapter1.LocalCompletion.GeometricBand
