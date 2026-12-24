module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Site
import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChQuasiNilpotent_Imports

/-!
# Quasi-nilpotent evaluation on the Chatzistamatiou site

Paper: Complete Lemma I.3.5.6.2, pp. 110–111. Clause c3.

On the coproduct of a lift with itself, the right dilation fixes sections
from the left. Its Jackson derivative therefore acts on their coefficients.
The diagonal retracts the right leg, giving pointwise decay on the lift.
Linearity of the p-th iterate modulo (p,h) makes the bound uniform.
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze.PComplete.Ch

open CategoryTheory Opposite ModuleCat
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open MixedTest TaylorCrystal
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "Dp(" p ")" => AdicCompletion (phIdeal p S) S
local notation "Rp(" p "," R ")" => AdicCompletion (Ideal.span {((Subtype.val p : ℕ) : R)}) R
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "χ(" f ")" => ρ(InducedCategory.Hom.hom f)

section Operators

local instance instPrimeFactChQuasiNilpotent (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ} {F : ZFrame d R}

local notation "step(" a "," i ")" => Lift.chart a PowerSeries.X *
  Lift.chart a (PowerSeries.C (algebraMap R Rp(p,R) (F.x (MvPolynomial.X i))))
local notation "qT(" Y ")" => qElt p B(Y)
local notation "adic(" Y ")" => Ideal.span {(p.val : B(Y)), qT(Y) - 1}

/-- On the dense subring the dilation is the shift in the given frame. -/
private theorem dilation_base (a : Lift p F) (i : Fin d) :
    ρ(a.dilation i).comp a.includeBase = a.includeBase.comp (F.lift.shift i).toRingHom := by
  have c := shift_right (Lift.endpoint a) i
  refine Endpoints.eq_of_coordinates (T := Lift.pd a) (F := F)
    ⟨(congrArg ρ(a.dilation i) (Lift.inc_q a)).trans (pqc_q _), c.second, ?_, ?_, c.y⟩ ?_
  · intro z
    obtain ⟨r, hr⟩ := a.point_bijective.2 (Ideal.Quotient.mk _ (a.includeBase z))
    have he := Ideal.add_mem a.T.pair.ideal
      (Ideal.Quotient.eq.mp (((a.dilation i).point r _ hr).symm.trans hr)) (c.agree z)
    erw [sub_add_sub_cancel] at he
    exact he
  · intro j
    change a.T.pair.delta.delta (ρ(a.dilation i) (a.includeBase (F.lift.t j))) = 0
    rw [Lift.inc_t a]
    exact ((a.dilation i).hom.map_delta _).symm.trans
      ((congrArg ρ(a.dilation i) (a.toric j)).trans (map_zero _))
  intro j
  change ρ(a.dilation i) (a.includeBase (F.lift.t j)) = a.includeBase (F.lift.shift i (F.lift.t j))
  rw [Lift.inc_t a, a.scale, F.lift.shift_t]
  split
  · rw [map_mul, Lift.inc_q a, Lift.inc_t a]
  · rw [one_mul, Lift.inc_t a]

private theorem dilations_commute (a : Lift p F) (i j : Fin d) :
    a.chDilation i ≫ a.chDilation j = a.chDilation j ≫ a.chDilation i := by
  apply ch_ext
  change ρ(a.dilation j).comp ρ(a.dilation i) = ρ(a.dilation i).comp ρ(a.dilation j)
  apply Lift.ext_map a (Lift.pd a)
  · change ρ(a.dilation j) (ρ(a.dilation i) (qT(a.T))) - 1 ∈ _
    rw [pqc_q, pqc_q]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hh (u v : Fin d) :
      (ρ(a.dilation u).comp ρ(a.dilation v)).comp a.includeBase =
      a.includeBase.comp ((F.lift.shift u).toRingHom.comp (F.lift.shift v).toRingHom) := by
    erw [RingHom.comp_assoc, dilation_base, ← RingHom.comp_assoc, dilation_base, RingHom.comp_assoc]
  refine (hh j i).trans (Eq.trans ?_ (hh i j).symm)
  exact congrArg a.includeBase.comp (RingHom.ext fun x => F.lift.shift_commute j i x)

/-- The right shift of the double restricts to the given dilation on the right leg. -/
private theorem shift_right_leg (a : Lift p F) (A : MixedTest F F p.val)
    (g : B(a.T) →+* A.test.B) (hg : g.comp a.includeBase = A.right) (i : Fin d) :
    (sigma A i).comp g = g.comp ρ(a.dilation i) := by
  apply Lift.ext_map a A.test
  · erw [← Lift.inc_q a, ← RingHom.comp_apply, RingHom.comp_assoc, hg, sigma_right]
    rw [(shift_right A.endpoints i).second]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  erw [RingHom.comp_assoc, hg, sigma_right, RingHom.comp_assoc, dilation_base,
    ← RingHom.comp_assoc, hg]

/-- Use the coproduct with its enlarged ideal, so the diagonal and the right
shift are both arrows of the site with identified residue. -/
private theorem double_shift (a : Lift p F) (i : Fin d) :
    ∃ (Y : ChTest p R) (l r : a.chTest ⟶ Y) (π : Y ⟶ a.chTest)
      (s : Y ⟶ Y) (δ : B(Y.obj) →+ B(Y.obj)),
      r ≫ π = 𝟙 _ ∧ l ≫ s = l ∧ r ≫ s = a.chDilation i ≫ r ∧
      IsRegular (χ(r) step(a,i)) ∧
      (∀ z, χ(r) step(a,i) * δ z = χ(s) z - z) ∧
      (∀ z, ∃ n : ℕ, ∀ k ≥ n, δ^[k] z ∈ adic(Y.obj)) := by
  let A := mixedTest F F p.val
  obtain ⟨f, hf⟩ := Lift.leg a A.test A.left A.endpoints.first
  obtain ⟨g, hg⟩ := Lift.leg a A.test A.right A.endpoints.second
  have hq := (pqc_delta_leg a A.test A.left A.endpoints.first A.endpoints.x f hf).2.2
  let Y := pairSite a A f hf
  obtain ⟨l, r, hl, hr⟩ := pair_legs a a A f hf g hg
  have hl' : χ(l).comp a.includeBase = A.left := by erw [hl]; exact hf
  have hr' : χ(r).comp a.includeBase = A.right := by erw [hr]; exact hg
  obtain ⟨hc⟩ := pair_coproduct A f hf l r hl' hr'
  let π := hc.desc (Limits.BinaryCofan.mk (𝟙 a.chTest) (𝟙 a.chTest))
  have hπ : r ≫ π = 𝟙 a.chTest := hc.fac _ ⟨Limits.WalkingPair.right⟩
  have hs : (sigma A i).comp f = f := by
    apply Lift.ext_map a A.test
    · rw [RingHom.comp_apply, hq, sigma_q]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [RingHom.comp_assoc, hf, sigma_left]
  obtain ⟨w, hw⟩ := pqc_arrow_over (Y := Y.obj) (Z := Y.obj) a l.hom l.hom
    (sigma A i) (sigma_delta A i).map_delta (mixedTestChPD_sigma A i) (by erw [hl]; exact hs)
  let s : Y ⟶ Y := ⟨w⟩
  have hs' : χ(s) = sigma A i := hw
  refine ⟨Y, l, r, π, s, pairD A i, hπ, ch_ext ?_, ch_ext ?_, ?_⟩
  · change χ(s).comp χ(l) = χ(l)
    erw [hs', hl]
    exact hs
  · change χ(s).comp χ(r) = χ(r).comp χ(a.chDilation i)
    erw [hs', hr]
    exact shift_right_leg a A g hg i
  have hu : g step(a,i) = (A.test.q - 1) * A.right (F.lift.t i) := by
    erw [map_mul, ← Lift.inc_t a, ← RingHom.comp_apply, hg, Lift.h_eq a, map_sub, map_one,
      ← Lift.inc_q a, ← RingHom.comp_apply, hg, A.endpoints.second]
  erw [hr, hu]
  refine ⟨(right_coordinate A i).1, fun z => ?_, fun z => ?_⟩
  · erw [hs']
    exact pairD_spec A i z
  · obtain ⟨n, hn⟩ := pairD_eventually A i 1 z
    rw [pow_one] at hn
    rw [show qT(Y.obj) = A.test.q from hq]
    exact ⟨n, hn⟩

section Restrictions

variable {Y Z W : ChTest p R}

private def res (C : ChCrystal p R) (f : Y ⟶ Z) : chValue C Y →+ chValue C Z :=
  (C.obj.map f.op.op).hom.toAddMonoidHom

private theorem res_smul (C : ChCrystal p R) (f : Y ⟶ Z) (r : B(Y.obj)) (v : chValue C Y) :
    res C f (r • v) = χ(f) r • res C f v := C.obj.map_smul f.op.op r v

private theorem res_comp (C : ChCrystal p R) (f : Y ⟶ Z) (g : Z ⟶ W) (v : chValue C Y) :
    res C g (res C f v) = res C (f ≫ g) v :=
  (C.obj.map_comp_apply f.op.op g.op.op v).symm

private theorem res_id (C : ChCrystal p R) (v : chValue C Y) :
    res C (𝟙 Y) v = v := by
  change C.obj.map (𝟙 (op (op Y))) v = _
  exact congrArg (fun g => g v) (C.obj.map_id (op (op Y)))

private theorem ring_comp (f : Y ⟶ Z) (g : Z ⟶ W) (z : B(Y.obj)) :
    χ(g) (χ(f) z) = χ(f ≫ g) z := rfl

/-- The right leg is split injective, so regularity of the Jackson denominator
on the double implies regularity on the lift. -/
private theorem step_regular (a : Lift p F) (i : Fin d) : IsRegular step(a,i) := by
  obtain ⟨_, _, r, π, _, _, hπ, _, _, hr, _⟩ := double_shift a i
  have hpr : Function.LeftInverse χ(π) χ(r) := fun x => by rw [ring_comp, hπ]; rfl
  apply isLeftRegular_iff_isRegular.mp
  intro x y h
  apply hpr.injective
  apply hr.left
  dsimp only
  rw [← map_mul χ(r), ← map_mul χ(r)]
  exact congrArg χ(r) h

private theorem res_mem (C : ChCrystal p R) (f : Y ⟶ Z)
    (x : chValue C Y) (hx : x ∈ adic(Y.obj) • (⊤ : Submodule B(Y.obj) (chValue C Y))) :
    res C f x ∈ adic(Z.obj) • (⊤ : Submodule B(Z.obj) (chValue C Z)) := by
  refine Submodule.smul_induction_on hx (fun r hr v _ => ?_) (fun _ _ hx hy => ?_)
  · have hm := Ideal.mem_map_of_mem χ(f) hr
    rw [Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_one, pqc_q] at hm
    rw [res_smul]
    exact Submodule.smul_mem_smul hm Submodule.mem_top
  · rw [map_add]
    exact add_mem hx hy

private theorem regular_on_value (C : ChCrystal p R) (Y : ChTest p R) {z : B(Y.obj)}
    (hz : IsRegular z) : IsSMulRegular (chValue C Y) z := by
  have : Module.Projective B(Y.obj) (chValue C Y) := (C.property.2 (op (op Y))).2
  exact Module.Flat.isSMulRegular_of_isRegular hz

/-- By cartesianness, scalar multiples of restricted sections generate the value. -/
private theorem res_induct (C : ChCrystal p R) (f : Y ⟶ Z)
    (P : chValue C Z → Prop) (ha : ∀ v w, P v → P w → P (v + w))
    (hs : ∀ (x : B(Z.obj)) (v : chValue C Y), P (x • res C f v)) (v : chValue C Z) : P v := by
  let e : (extendScalars χ(f)).obj (chValue C Y) ≅ chValue C Z :=
    (CrystalEvaluation.baseChange (chRings p R) f.op.op).app C
  obtain ⟨w, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).2 v
  refine gen_induct χ(f) (chValue C Y) (fun x => P (e.hom x)) ?_ ?_ w
  · intro x y hx hy
    rw [map_add]
    exact ha _ _ hx hy
  · intro x v
    have he : e.hom (gen χ(f) (chValue C Y) v) = res C f v :=
      extension_gen χ(f) (M := chValue C Y) (N := chValue C Z) (C.obj.map f.op.op) v
    rw [map_smul, he]
    exact hs x v

/-- Divide the shift difference on the double. On each section from the fixed
leg, iteration of the quotient reduces to iteration on the scalar coefficient. -/
private theorem double_operator (C : ChCrystal p R) (l : Z ⟶ Y) (s : Y ⟶ Y)
    (δ : B(Y.obj) →+ B(Y.obj)) (z : B(Y.obj)) (hl : l ≫ s = l)
    (hr : IsRegular z) (hd : ∀ x, z * δ x = χ(s) x - x)
    (hn : ∀ x, ∃ n : ℕ, ∀ k ≥ n, δ^[k] x ∈ adic(Y.obj)) :
    ∃ D : chValue C Y →+ chValue C Y, (∀ v, z • D v = res C s v - v) ∧
      (∀ v, ∃ n : ℕ, ∀ k ≥ n, D^[k] v ∈ adic(Y.obj) • (⊤ : Submodule B(Y.obj) (chValue C Y))) := by
  have reg := regular_on_value C Y hr
  have hgen (x : B(Y.obj)) (v : chValue C Z) :
      res C s (x • res C l v) - x • res C l v = z • (δ x • res C l v) := by
    rw [res_smul, res_comp, hl, ← mul_smul, hd, sub_smul]
  have hb (v : chValue C Y) : ∃ w, res C s v - v = z • w := by
    refine res_induct C l (fun v => ∃ w, res C s v - v = z • w) ?_
      (fun x v => ⟨_, hgen x v⟩) v
    rintro v w ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, add_sub_add_comm, ha, hb, smul_add]⟩
  choose u hu using hb
  let D : chValue C Y →+ chValue C Y :=
    { toFun := u
      map_zero' := reg (show z • u 0 = z • (0 : chValue C Y) by
        rw [← hu, map_zero, sub_self, smul_zero])
      map_add' v w := reg (show z • u (v + w) = z • (u v + u w) by
        rw [smul_add, ← hu, ← hu, ← hu, map_add, add_sub_add_comm]) }
  let P := adic(Y.obj) • (⊤ : Submodule B(Y.obj) (chValue C Y))
  refine ⟨D, fun v => (hu v).symm, res_induct C l
    (fun v => ∃ n : ℕ, ∀ k ≥ n, D^[k] v ∈ P) ?_ ?_⟩
  · rintro v w ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨max a b, fun k hk => ?_⟩
    rw [iterate_map_add]
    exact P.add_mem (ha k (le_of_max_le_left hk)) (hb k (le_of_max_le_right hk))
  intro x v
  have hg : Function.Semiconj (fun t : B(Y.obj) => t • res C l v) δ D :=
    fun t => reg ((hgen t v).symm.trans (hu _))
  obtain ⟨n, h⟩ := hn x
  refine ⟨n, fun k hk => ?_⟩
  rw [← hg.iterate_right k x]
  exact Submodule.smul_mem_smul (h k hk) Submodule.mem_top

end Restrictions

/-- Descend the scalar and module quotients along the diagonal. Regularity
on the double ensures that the right leg intertwines the two derivatives. -/
private theorem lift_operator (C : ChCrystal p R) (a : Lift p F) (i : Fin d) :
    ∃ (δ : B(a.T) →+ B(a.T)) (D : chValue C a.chTest →+ chValue C a.chTest),
      (∀ x, step(a,i) * δ x = ρ(a.dilation i) x - x) ∧
      (∀ v, step(a,i) • D v = res C (a.chDilation i) v - v) ∧
      (∀ v, ∃ n : ℕ, ∀ k ≥ n, D^[k] v ∈
        adic(a.T) • (⊤ : Submodule B(a.T) (chValue C a.chTest))) := by
  obtain ⟨Y, l, r, π, s, δ, hπ, hl, hs, hr, hd, hn⟩ := double_shift a i
  obtain ⟨E, he, hm⟩ := double_operator C l s δ _ hl hr hd hn
  have hpr (x : B(a.T)) : χ(π) (χ(r) x) = x := by rw [ring_comp, hπ]; rfl
  have hvr (v : chValue C a.chTest) : res C π (res C r v) = v := by rw [res_comp, hπ, res_id]
  let D := (res C π).comp (E.comp (res C r))
  have hdv (v) : step(a,i) • D v = res C (a.chDilation i) v - v := by
    have h := congrArg (res C π) (he (res C r v))
    rw [res_smul, hpr, map_sub, res_comp C r, hs, ← res_comp, hvr, hvr] at h
    exact h
  have hi : Function.Semiconj (res C r) D E := by
    intro v
    apply regular_on_value C Y hr
    dsimp only
    rw [he, ← res_smul, hdv, map_sub, res_comp, res_comp, hs]
  refine ⟨χ(π).toAddMonoidHom.comp (δ.comp χ(r).toAddMonoidHom), D, ?_, hdv, ?_⟩
  · intro x
    have h := congrArg χ(π) (hd (χ(r) x))
    rw [map_mul, hpr, map_sub, ring_comp r, hs, ← ring_comp, hpr, hpr] at h
    exact h
  intro v
  obtain ⟨n, h⟩ := hm (res C r v)
  refine ⟨n, fun k hk => ?_⟩
  have hx := res_mem C π _ (h k hk)
  rwa [← hi.iterate_right k v, hvr] at hx

private theorem dilation_fixes_step (a : Lift p F) {i j : Fin d} (hij : i ≠ j) :
    χ(a.chDilation i) step(a,j) = step(a,j) := by
  change ρ(a.dilation i) step(a,j) = _
  erw [map_mul, Lift.h_eq a, map_sub, map_one, pqc_q, a.scale, ite_eq_right hij.symm, one_mul]

/-- Cancel the regular denominators in the dilation identities to obtain
the twisted Leibniz rule and commutation in distinct directions. -/
private theorem pointwise_operators (C : ChCrystal p R) (a : Lift p F) :
    ∃ D : ChOperators C a, ∀ i v, ∃ n : ℕ, ∀ k ≥ n, (D.D i)^[k] v ∈
      adic(a.T) • (⊤ : Submodule B(a.T) (chValue C a.chTest)) := by
  choose δ D hδ hd hn using lift_operator C a
  have hreg (i) : IsSMulRegular (chValue C a.chTest) step(a,i) :=
    regular_on_value C a.chTest (step_regular a i)
  have hcomm (i j : Fin d) (hij : i ≠ j) (v : chValue C a.chTest) :
      step(a,j) • step(a,i) • D i (D j v) =
      (res C (a.chDilation j ≫ a.chDilation i) v - res C (a.chDilation i) v) -
      (res C (a.chDilation j) v - v) := by
    rw [hd, smul_sub, ← dilation_fixes_step a hij, ← res_smul, dilation_fixes_step a hij,
      hd, map_sub, res_comp]
  refine ⟨⟨δ, D, ?_, ?_, ?_, ?_⟩, hn⟩
  · intro i r
    exact eq_add_of_sub_eq' (hδ i r).symm
  · intro i v
    exact eq_add_of_sub_eq' (hd i v).symm
  · intro i r v
    apply hreg i
    dsimp only
    rw [hd, res_smul, smul_add, ← mul_smul, hδ, sub_smul, smul_comm step(a,i), hd,
      smul_sub, add_comm, sub_add_sub_cancel]
    rfl
  intro i j v
  by_cases hij : i = j
  · rw [hij]
  apply hreg j
  apply hreg i
  dsimp only
  rw [smul_comm step(a,i) _ (D i _), hcomm i j hij, hcomm j i (Ne.symm hij),
    dilations_commute a i j, sub_sub_sub_comm]

/-- Every residue modulo (p,h) comes from the uncompleted coefficients. -/
private theorem dense_base (a : Lift p F) (x : B(a.T)) :
    ∃ z : Ah(R), x - a.includeBase z ∈ adic(a.T) := by
  obtain ⟨y, hy⟩ := a.point_bijective.2 (Ideal.Quotient.mk _ x)
  obtain ⟨v, hv⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p.val : R)) 1 y
  have he := Ideal.mem_map_of_mem (a.chart.toRingHom.comp PowerSeries.C) hv
  erw [Ideal.map_map, Ideal.map_pow, pow_one, Ideal.map_span, Set.image_singleton,
    map_natCast, map_sub] at he
  refine ⟨constIncl R v, ?_⟩
  rw [Lift.inc_const a, ← sub_add_sub_cancel x (a.chart (PowerSeries.C y))]
  apply Ideal.add_mem
  · have h := Ideal.Quotient.eq.mp (hy.symm.trans (a.residue y))
    rw [a.ideal, Lift.h_eq a] at h
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)) h
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert ..)) he

private theorem scalar_on_base {C : ChCrystal p R} {a : Lift p F} (D : ChOperators C a)
    (j : Fin d) (x : Ah(R)) :
    D.scalar j (a.includeBase x) = a.includeBase (F.lift.partialOp j x) := by
  apply (step_regular a j).left
  dsimp only
  have h := congrArg a.includeBase (F.lift.partial_difference j x)
  rw [map_mul, map_mul, Lift.inc_h a, Lift.inc_t a, map_sub] at h
  have he : ρ(a.dilation j) (a.includeBase x) = a.includeBase (F.lift.shift j x) :=
    RingHom.congr_fun (dilation_base a j) x
  rw [D.quotient] at he
  rw [h, ← he, add_sub_cancel_left]

/-- Restriction of scalars gives a q-connection over R[[h]], where the
p-th iterate is linear modulo (p,h) by the étale coordinate calculation. -/
private theorem prime_linear {C : ChCrystal p R} {a : Lift p F} (D : ChOperators C a)
    (i : Fin d) (z : Ah(R)) (v : chValue C a.chTest) :
    (D.D i)^[p.val] (a.includeBase z • v) - a.includeBase z • (D.D i)^[p.val] v ∈
      adic(a.T) • (⊤ : Submodule B(a.T) (chValue C a.chTest)) := by
  let : Module Ah(R) (chValue C a.chTest) := Module.compHom _ a.includeBase
  let E : QConnection F (chValue C a.chTest) :=
    ⟨D.D, D.commute, fun j x w => by
      change D.D j (a.includeBase x • w) = a.includeBase (F.lift.partialOp j x) • w +
        a.includeBase (F.lift.shift j x) • D.D j w
      rw [D.leibniz, scalar_on_base D]
      exact congrArg (fun r : B(a.T) => _ + r • D.D j w)
        (RingHom.congr_fun (dilation_base a j) x)⟩
  have hh := frobenius_linear F E p.val p.property i z v
  generalize hx : (D.D i)^[p.val] (a.includeBase z • v) - a.includeBase z • (D.D i)^[p.val] v = w
  have hw : w ∈ Ideal.span {(p.val : Ah(R)), algebraMap S Ah(R) h} •
      (⊤ : Submodule Ah(R) (chValue C a.chTest)) := hx ▸ hh
  refine Submodule.smul_induction_on hw (fun r hr v _ => ?_) (fun _ _ hx hy => add_mem hx hy)
  have hm := Ideal.mem_map_of_mem a.includeBase hr
  rw [Ideal.map_span, Set.image_pair, map_natCast, Lift.inc_h a, Lift.h_eq a] at hm
  exact Submodule.smul_mem_smul hm Submodule.mem_top

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The dilation maps of a crystal
uniquely determine both its scalar quotients and its Jackson operators. -/
theorem chOperators_unique {C : ChCrystal p R} {L : Lift p F} (D E : ChOperators C L) :
    D = E := by
  have hs : D.scalar = E.scalar := by
    funext i
    exact AddMonoidHom.ext fun x =>
      (step_regular L i).left (add_left_cancel ((D.quotient i x).symm.trans (E.quotient i x)))
  have hd : D.D = E.D := by
    funext i
    exact AddMonoidHom.ext fun v => regular_on_value C L.chTest (step_regular L i)
      (add_left_cancel ((D.action i v).symm.trans (E.action i v)))
  cases D
  cases E
  rw [ChOperators.mk.injEq]
  exact ⟨hs, hd⟩

end Operators

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Every Chatzistamatiou crystal
has Jackson operators on each toric lift. In each direction their iterates
tend to zero (p,h)-adically, uniformly over the entire module. -/
theorem ch_eval {p : Nat.Primes} {R : Type} [CommRing R] {e : ℕ} {G : ZFrame e R}
    (C : ChCrystal p R) (L : Lift p G) :
    ∃ D : ChOperators C L, ∀ (i : Fin e) (n : ℕ), ∃ N : ℕ, ∀ j ≥ N,
      ∀ v : chValue C (Lift.chTest L), (⇑(D.D i))^[j] v ∈
        Ideal.span {(p.val : B(L.T)), L.chart PowerSeries.X} ^ n •
          (⊤ : Submodule B(L.T) (chValue C (Lift.chTest L))) := by
  obtain ⟨D, hn⟩ := pointwise_operators C L
  have hm : (Ideal.span {(p.val : Dp(p)), algebraMap S Dp(p) Polynomial.X - 1}).map
      (algebraMap Dp(p) B(L.T)) = Ideal.span {(p.val : B(L.T)), qElt p B(L.T) - 1} := by
    erw [Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_one]
    rfl
  refine ⟨D, fun i n => ?_⟩
  rw [Lift.h_eq L]
  refine pqc_uniform (M := chValue C L.chTest) _ _ hm L.includeBase (dense_base L)
    (C.property.2 (op (op L.chTest))).1 p.val p.property.pos (D.D i) ?_ (prime_linear D i) (hn i) n
  intro b v
  have he := D.quotient i (algebraMap Dp(p) B(L.T) b)
  have hb : ρ(L.dilation i) (algebraMap Dp(p) B(L.T) b) = algebraMap Dp(p) B(L.T) b :=
    (L.dilation i).hom.map.hom.commutes _
  rw [hb, eq_comm, add_eq_left] at he
  have hz := (step_regular L i).left (he.trans (mul_zero _).symm)
  erw [D.leibniz, hz, hb, zero_smul, zero_add]
  rfl

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Clause c3. Evaluation of the
associated crystal in any second frame gives a quasi-nilpotent q-connection
with a uniform bound at every (p,h)-adic precision. -/
theorem chEvaluation_quasi_nilpotent {p : Nat.Primes} {R : Type} [CommRing R]
    {d e : ℕ} {F : ZFrame d R} {G : ZFrame e R} {X : QObj F}
    (A : ChAssociated p X) (L : Lift p G) :
    ∃ D : ChOperators A.crystal L, ∀ (i : Fin e) (n : ℕ), ∃ N : ℕ, ∀ j ≥ N,
      ∀ v : chValue A.crystal (Lift.chTest L), (⇑(D.D i))^[j] v ∈
        Ideal.span {(p.val : B(L.T)), L.chart PowerSeries.X} ^ n •
          (⊤ : Submodule B(L.T) (chValue A.crystal (Lift.chTest L))) :=
  ch_eval A.crystal L

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Evaluation on the source lift
recovers the operators supplied by the association. -/
theorem ch_eval_source {p : Nat.Primes} {R : Type} [CommRing R]
    {d : ℕ} {F : ZFrame d R} {X : QObj F} (A : ChAssociated p X) :
    (ch_eval A.crystal A.source).choose = A.op :=
  chOperators_unique _ _

end Masullo.ADII.Scholze.PComplete.Ch
