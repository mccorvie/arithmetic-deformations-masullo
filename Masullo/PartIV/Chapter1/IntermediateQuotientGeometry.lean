module

public import Masullo.PartIV.Chapter1.IntermediateQuotientUnits
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
import Masullo.PartIV.Chapter1.IntermediateQuotientGeometry_Imports

/-! Complete §IV.1.8 (2026-12-13), division by the cyclic group, p. 398. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F

open TauCeti TauCeti.ValuationSpectrum

variable (a : Generator D) (T : TowerParameter D.w M)
local notation "R" => CompletedTower D.w.π (divisionStep D.w M)
local notation "t" => T.equiv (towerStage D.w.π (PowerSeries.X ^ D.w.p) 0 PowerSeries.X)

/-- Paper: Complete IV.1.8.2, p. 398. Pullback on the formal division
ring by a nonzero integral scalar. Each division coordinate is acted on
by the completed formal module and the map is adically continuous. -/
structure FormalPull (M : IntegralModel c) (D : Place g) (x : (D.v.adicCompletion F)ˣ) where
  b : D.v.adicCompletionIntegers F
  value : (b : D.v.adicCompletion F) = x.val
  φ : CompletedTower D.w.π (divisionStep D.w M) →+* CompletedTower D.w.π (divisionStep D.w M)
  stage : ∀ n (f : PowerSeries (D.w.w.adicCompletionIntegers H)), φ (towerStage D.w.π (divisionStep D.w M) n f) =
    towerStage D.w.π (divisionStep D.w M) n (f.subst (series D M b))
  continuous : ∀ n : ℕ, ∃ m : ℕ, ∀ y ∈ towerIdeal D.w.π (divisionStep D.w M) ^ m,
    φ y ∈ towerIdeal D.w.π (divisionStep D.w M) ^ n

section RootLifting

variable {A S : Type} [CommRing A] [CommRing S] {p : ℕ}

-- A map on the union with nilpotent ideal of definition extends by a finite projection.
private theorem extend_root (I : Ideal A) (fg : I.FG)
    (φ : AdicCompletion I A →+* S)
    (hc : ∃ n : ℕ, (I ^ n).map (algebraMap A (AdicCompletion I A)) ≤ RingHom.ker φ)
    (g : A →+* S) (hg : ∀ x, g x ^ p = φ (AdicCompletion.of I A x)) :
    ∃ ψ : AdicCompletion I A →+* S, (∀ x, ψ x ^ p = φ x) ∧
      (∀ x, ψ (AdicCompletion.of I A x) = g x) ∧
      ∃ n : ℕ, (I ^ n).map (algebraMap A (AdicCompletion I A)) ≤ RingHom.ker ψ := by
  obtain ⟨m, hm⟩ := hc
  have hrad : I ≤ (RingHom.ker g).radical := by
    intro x hx
    refine ⟨m * p, RingHom.mem_ker.mpr ?_⟩
    rw [pow_mul, map_pow, hg]
    exact hm (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hx m))
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad fg
  let n := max k m
  let l := Ideal.Quotient.lift (I ^ n) g
    (fun _ h ↦ RingHom.mem_ker.mp (hk (Ideal.pow_le_pow_right (le_max_left k m) h)))
  let ψ := l.comp (AdicCompletion.evalₐ I n).toRingHom
  have he (x : A) : ψ (AdicCompletion.of I A x) = g x :=
    (congrArg l (AdicCompletion.evalₐ_of I n x)).trans (Ideal.Quotient.lift_mk _ _ _)
  have hn : (I ^ n).map (algebraMap A (AdicCompletion I A)) ≤ RingHom.ker ψ := by
    rw [← AdicCompletion.ker_evalₐ_eq_map_powTC fg n]
    intro x hx
    exact RingHom.mem_ker.mpr ((congrArg l (RingHom.mem_ker.mp hx)).trans (map_zero l))
  refine ⟨ψ, fun x ↦ ?_, he, n, hn⟩
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg n x
  have hψ := RingHom.mem_ker.mp (hn hy)
  have hφ := RingHom.mem_ker.mp (hm (Ideal.map_mono
    (Ideal.pow_le_pow_right (le_max_right k m)) hy))
  rw [map_sub, sub_eq_zero] at hψ hφ
  rw [hψ, hφ]
  exact (congrArg (fun z : S ↦ z ^ p) (he y)).trans (hg y)

-- A stage evaluation that kills the uniformizer descends coefficientwise.
private theorem residue_stage {V : Type} [CommRing V] [IsLocalRing V]
    (π : V) (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π})
    (d : PowerSeries V) (φ : DiscUnion d →+* S)
    (hz : φ (discStage d 0 (PowerSeries.C π)) = 0) (i : ℕ) :
    ∃ e : PowerSeries (IsLocalRing.ResidueField V) →+* S,
      ∀ P, e (PowerSeries.map (IsLocalRing.residue V) P) = φ (discStage d i P) := by
  let r := IsLocalRing.residue V
  have hC (i : ℕ) : φ (discStage d i (PowerSeries.C π)) = 0 := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      have h := discStage_succ d i (PowerSeries.C π)
      rw [PowerSeries.subst_C] at h
      exact (congrArg φ h).trans ih
  have hker : RingHom.ker (PowerSeries.map r) ≤ RingHom.ker (φ.comp (discStage d i)) := by
    intro P hP
    have hd : PowerSeries.C π ∣ P := by
      rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, ← hπ]
      exact hP
    obtain ⟨Q, rfl⟩ := hd
    rw [RingHom.mem_ker, RingHom.comp_apply, map_mul, map_mul, hC, zero_mul]
  have hs := PowerSeries.map_surjective r Ideal.Quotient.mk_surjective
  exact ⟨_, RingHom.liftOfSurjective_comp_apply _ hs ⟨_, hker⟩⟩

-- On the root tower, shift one stage and take inverse Frobenius on coefficients.
private theorem union_root [Fact p.Prime] [CharP S p] {V : Type} [CommRing V] [IsLocalRing V]
    (π : V) (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π})
    [CharP (IsLocalRing.ResidueField V) p] [PerfectRing (IsLocalRing.ResidueField V) p]
    (φ : DiscUnion (PowerSeries.X ^ p : PowerSeries V) →+* S)
    (hz : φ (discStage (PowerSeries.X ^ p) 0 (PowerSeries.C π)) = 0) :
    ∃ ψ : DiscUnion (PowerSeries.X ^ p : PowerSeries V) →+* S,
      (∀ x, ψ x ^ p = φ x) ∧ ψ (discStage (PowerSeries.X ^ p) 0 (PowerSeries.C π)) = 0 := by
  let k := IsLocalRing.ResidueField V
  let r := IsLocalRing.residue V
  let d : PowerSeries V := PowerSeries.X ^ p
  have hp := (Fact.out : p.Prime).ne_zero
  choose e he using residue_stage π hπ d φ hz
  have hnext (i : ℕ) (P : PowerSeries k) : e (i + 1) (PowerSeries.expand p hp P) = e i P := by
    obtain ⟨Q, rfl⟩ := PowerSeries.map_surjective r Ideal.Quotient.mk_surjective P
    rw [← PowerSeries.map_expand, he, he, PowerSeries.expand_apply]
    exact congrArg φ (discStage_succ d i Q)
  let b : k →+* k := (frobeniusEquiv k p).symm.toRingHom
  let a := b.comp r
  let G (i : ℕ) := (e (i + 1)).comp (PowerSeries.map a)
  obtain ⟨ψ, hψ⟩ := DiscUnion.exists_lift d G (fun i P ↦ by
    dsimp only [G, RingHom.comp_apply, d]
    rw [← PowerSeries.expand_apply p hp, PowerSeries.map_expand, hnext])
  have hG (i : ℕ) (P : PowerSeries V) :
      ψ (discStage d i P) = e (i + 1) (PowerSeries.map a P) := hψ i P
  refine ⟨ψ, ?_, ?_⟩
  · have hmap (P : PowerSeries V) :
        PowerSeries.map (frobenius k p) (PowerSeries.map a P) = PowerSeries.map r P := by
      apply PowerSeries.ext
      intro n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
      exact (frobeniusEquiv k p).apply_symm_apply _
    have hfg : (frobenius S p).comp ψ = φ := by
      apply DiscUnion.hom_ext
      intro i P
      rw [RingHom.comp_apply, frobenius_def, hG,
        ← map_pow, ← PowerSeries.map_frobenius_expand p hp,
        PowerSeries.map_expand, hmap, hnext, he]
    exact fun x ↦ RingHom.congr_fun hfg x
  · have hr : r π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hπ ▸ Ideal.mem_span_singleton_self _)
    have ha : a π = 0 := (congrArg b hr).trans (map_zero b)
    rw [hG, PowerSeries.map_C, ha, map_zero, map_zero]

end RootLifting

section MultiplicativeLift

variable {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

-- Teichmüller lifting fixes every element that already has compatible roots.
private theorem lift_from_roots (J : Ideal A) [IsAdicComplete J A] [CharP (A ⧸ J) p]
    (π : A) (f : ℕ → A →+* A ⧸ J) (hf : f 0 = Ideal.Quotient.mk J)
    (hs : ∀ n x, f (n + 1) x ^ p = f n x) (hz : ∀ n, f n π = 0) :
    ∃ L : A →* A, (∀ x y, π ∣ x - y → L x = L y) ∧
      ∀ x : Perfection A p, L (x.val 0) = x.val 0 := by
  let r : A →* Perfection (A ⧸ J) p :=
    { toFun := fun x ↦ ⟨fun n ↦ f n x, fun n ↦ hs n x⟩
      map_one' := Perfection.extMonoid fun n ↦ map_one (f n)
      map_mul' := fun x y ↦ Perfection.extMonoid fun n ↦ map_mul (f n) x y }
  refine ⟨(Perfection.teichmuller p J).comp r, fun x y h ↦ ?_, fun x ↦ ?_⟩
  · apply congrArg (Perfection.teichmuller p J)
    apply Perfection.extMonoid
    intro n
    have hdiv := map_dvd (f n) h
    rw [hz, map_sub, zero_dvd_iff, sub_eq_zero] at hdiv
    exact hdiv
  · have hpow (n : ℕ) (b : A) : f n (b ^ (p ^ n)) = Ideal.Quotient.mk J b := by
      induction n with
      | zero => rw [pow_zero, pow_one, hf]
      | succ n ih =>
        rw [pow_succ, pow_mul, map_pow, hs, ih]
    have hr : r (x.val 0) = Perfection.mapMonoidHom p (Ideal.Quotient.mk J).toMonoidHom x := by
      apply Perfection.extMonoid
      intro n
      have he : x.val n ^ (p ^ n) = x.val 0 := Perfection.coeffMonoidHom_pow_p_pow_self x n
      exact (congrArg (f n) he.symm).trans (hpow n (x.val n))
    rw [MonoidHom.comp_apply, hr]
    exact Perfection.teichmuller₀_mapMonoidHom_idealQuotientMk

-- Use the full ideal (π, X) for completeness. Each successive root still kills π,
-- so the resulting multiplicative map depends only on reduction modulo π.
private theorem root_retraction {V : Type} [CommRing V] [IsLocalRing V]
    (π : V) (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π})
    [CharP (IsLocalRing.ResidueField V) p] [PerfectRing (IsLocalRing.ResidueField V) p]
    (hp : π ∣ (p : V)) :
    let d : PowerSeries V := PowerSeries.X ^ p
    let B := CompletedTower π d
    ∃ L : B →* B,
      (∀ x y, towerStage π d 0 (PowerSeries.C π) ∣ x - y → L x = L y) ∧
      ∀ x : Perfection B p, L (x.val 0) = x.val 0 := by
  let d : PowerSeries V := PowerSeries.X ^ p
  let A₀ := DiscUnion d
  let I := discIdeal π d
  let B := AdicCompletion I A₀
  let j := algebraMap A₀ B
  let J := I.map j
  let a := discStage d 0 (PowerSeries.C π)
  have fg : I.FG := Submodule.fg_span (Set.toFinite _)
  have : IsAdicComplete J B := (IsAdicComplete.map_algebraMap_iff (S := B) I B).mpr
    (AdicCompletion.isAdicComplete fg)
  rcases subsingleton_or_nontrivial B with h | h
  · exact ⟨MonoidHom.id B, fun _ _ _ ↦ h.elim _ _, fun _ ↦ rfl⟩
  have hne : J ≠ ⊤ := (lt_of_le_of_lt (IsAdicComplete.le_jacobson J) (Ring.jacobson_lt_top B)).ne
  have : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hne
  have ha : j a ∈ J := Ideal.mem_map_of_mem j (Ideal.subset_span (Set.mem_insert _ _))
  have : CharP (B ⧸ J) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast (Ideal.Quotient.mk J)]
    have hd : j a ∣ (p : B) := by
      simpa only [map_natCast] using map_dvd j (map_dvd (discStage d 0) (map_dvd PowerSeries.C hp))
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_of_dvd _ hd ha)
  let C := {φ : B →+* B ⧸ J // φ (j a) = 0 ∧ ∃ n : ℕ, (I ^ n).map j ≤ RingHom.ker φ}
  let z : C := ⟨Ideal.Quotient.mk J, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
    1, by rw [pow_one]; exact fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx⟩
  have step (φ : C) : ∃ ψ : C, ∀ x, ψ.val x ^ p = φ.val x := by
    obtain ⟨g, hg, hz⟩ := union_root (p := p) π hπ (φ.val.comp j) φ.property.1
    obtain ⟨ψ, hs, he, hc⟩ := extend_root I fg φ.val φ.property.2 g hg
    exact ⟨⟨ψ, (he a).trans hz, hc⟩, hs⟩
  choose advance hn using step
  let f (n : ℕ) := advance^[n] z
  have hs (n : ℕ) (x : B) : (f (n + 1)).val x ^ p = (f n).val x := by
    dsimp only [f]
    rw [Function.iterate_succ_apply']
    exact hn _ x
  obtain ⟨L, hL, hfix⟩ := lift_from_roots (p := p) J (j a) (fun n ↦ (f n).val) rfl hs
    (fun n ↦ (f n).property.1)
  refine ⟨L, fun x y h ↦ hL x y ?_, hfix⟩
  rw [towerStage_apply] at h
  exact h

end MultiplicativeLift

section ScalarPullback

-- Present all stages, with the tautological first-power approximation.
private theorem extend_substitution {V : Type} [CommRing V] (π : V) (f g : PowerSeries V)
    (hf : f.constantCoeff = 0) (hg : g.constantCoeff = 0)
    (comm : ∀ P : PowerSeries V, PowerSeries.subst g (P.subst f : PowerSeries V) =
      PowerSeries.subst f (P.subst g : PowerSeries V)) :
    ∃ e : CompletedTower π f →+* CompletedTower π f,
      (∀ i P, e (towerStage π f i P) = towerStage π f i (P.subst g)) ∧
      (towerIdeal π f).map e ≤ towerIdeal π f := by
  have makeHom (b : PowerSeries V) (hb : b.constantCoeff = 0) :
      ∃ σ : PowerSeries V →+* PowerSeries V, ∀ P, σ P = P.subst b :=
    ⟨(PowerSeries.substAlgHom («R» := V) (.of_constantCoeff_zero' hb)).toRingHom,
      fun P ↦ congrFun (PowerSeries.coe_substAlgHom («R» := V) (.of_constantCoeff_zero' hb)) P⟩
  obtain ⟨L, hL⟩ := makeHom f hf
  obtain ⟨G, hG⟩ := makeHom g hg
  have C := chart_chain π 1 0 f L L hL (fun _ ↦ rfl)
    (fun x ↦ by rw [hL, PowerSeries.subst_C]; rfl)
    (fun P ↦ by rw [hL, PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hf,
      Algebra.algebraMap_self_apply])
    (fun P ↦ ⟨L P, by rw [pow_one, sub_self]; exact dvd_zero _⟩)
  let J := towerIdeal π f
  have : IsAdicComplete J (CompletedTower π f) := C.complete
  let s (i : ℕ) := (towerStage π f i).comp G
  have hs (i : ℕ) (P : PowerSeries V) :
      s i P = towerStage π f i (P.subst g) := congrArg (towerStage π f i) (hG P)
  have hc (i : ℕ) (P : PowerSeries V) : s (i + 1) (L P) = s i P := by
    rw [hs, hs, hL, comm, towerStage_succ]
  have hπ : s 0 (PowerSeries.C π) ∈ J := by
    rw [hs, PowerSeries.subst_C]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hx : s 0 PowerSeries.X ∈ J := by
    rw [hs, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hg)]
    exact Ideal.mem_of_dvd J (map_dvd (towerStage π f 0) (PowerSeries.X_dvd_iff.mpr hg))
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  obtain ⟨e, he, he'⟩ := C.extend J s hc hπ hx
  refine ⟨e, fun i P ↦ ?_, Ideal.map_le_iff_le_comap.mpr he⟩
  simpa only [Nat.zero_add, mul_one] using (he' i P).trans (hs i P)

private theorem formalPull_exists {x : Eˣ} (b : D.v.adicCompletionIntegers F)
    (hb : (b : E) = x.val) : ∃ f : FormalPull M D x, f.b = b := by
  let : Algebra (D.v.adicCompletionIntegers F) (D.w.w.adicCompletionIntegers H) :=
    D.loc.intMap.toAlgebra
  have hd : divisionStep D.w M = series D M (D.w.p : D.v.adicCompletionIntegers F) := by
    simpa only [series, divisionStep, map_natCast] using
      ((completedAction_spec D M).1 (D.w.p : 𝓞 F)).symm
  have h0 : (series D M b).constantCoeff = 0 := ((completedAction D M).act b).zero_constantCoeff
  have hf : (divisionStep D.w M).constantCoeff = 0 := by
    rw [hd]
    exact ((completedAction D M).act _).zero_constantCoeff
  obtain ⟨e, he, hI⟩ := extend_substitution D.w.π (divisionStep D.w M) (series D M b) hf h0
    (fun P ↦ by
      rw [hd, series, series, PowerSeries.subst_comp_subst_apply
        ((completedAction D M).act _).hasSubst ((completedAction D M).act _).hasSubst,
        PowerSeries.subst_comp_subst_apply ((completedAction D M).act _).hasSubst
          ((completedAction D M).act _).hasSubst, ← (completedAction D M).act_mul_toPowerSeries,
          ← (completedAction D M).act_mul_toPowerSeries, mul_comm])
  refine ⟨⟨b, hb, e, he, fun n ↦ ⟨n, fun y hy ↦ ?_⟩⟩, rfl⟩
  have h := Ideal.mem_map_of_mem e hy
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono hI n h

private theorem scalar_stage_X {x : Eˣ} (f : FormalPull M D x)
    {b : D.v.adicCompletionIntegers F} (hb : f.b = b) (i : ℕ) :
    f.φ (towerStage D.w.π (divisionStep D.w M) i PowerSeries.X) =
      towerStage D.w.π (divisionStep D.w M) i (series D M b) := by
  let : Algebra (D.v.adicCompletionIntegers F) (D.w.w.adicCompletionIntegers H) :=
    D.loc.intMap.toAlgebra
  have hX : (PowerSeries.X : PowerSeries (D.w.w.adicCompletionIntegers H)).subst
      (series D M b) = series D M b := PowerSeries.subst_X ((completedAction D M).act b).hasSubst
  rw [f.stage, hb, hX]

end ScalarPullback

section ParameterAction

-- Transport the multiplicative lift to the given division tower.
private theorem parameter_lift :
    ∃ L : R →* R, (∀ x y, towerStage D.w.π (divisionStep D.w M) 0 (PowerSeries.C D.w.π) ∣
      x - y → L x = L y) ∧ ∀ ψ : R →+* R, L (ψ t) = ψ t := by
  let V := D.w.w.adicCompletionIntegers H
  let d : PowerSeries V := PowerSeries.X ^ D.w.p
  have hπ : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
    (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
  have hp : (D.w.p : V) ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalRing.mem_maximalIdeal _).mpr fun h ↦
      (D.w.w.isUnit_natCast_adicCompletionIntegers_iff D.w.p).mp h D.w.above
  have : Fact D.w.p.Prime := ⟨D.w.prime⟩
  have : CharP (IsLocalRing.ResidueField V) D.w.p :=
    D.w.w.charP_residueField_adicCompletionIntegers _ D.w.above
  obtain ⟨L, hL, hfix⟩ := root_retraction (p := D.w.p) D.w.π hπ
    (Ideal.mem_span_singleton.mp (hπ ▸ hp))
  let e := T.equiv
  refine ⟨e.toMonoidHom.comp (L.comp e.symm.toMonoidHom), fun x y h ↦ ?_, fun ψ ↦ ?_⟩
  · have he : e.symm (towerStage D.w.π (divisionStep D.w M) 0 (PowerSeries.C D.w.π)) =
        towerStage D.w.π d 0 (PowerSeries.C D.w.π) :=
      e.symm_apply_eq.mpr (T.constants D.w.π).symm
    have hdiv := map_dvd e.symm h
    rw [he, map_sub] at hdiv
    exact congrArg e (hL _ _ hdiv)
  · let z (i : ℕ) := e.symm (ψ (e (towerStage D.w.π d i PowerSeries.X)))
    have hz (i : ℕ) : z (i + 1) ^ D.w.p = z i := by
      have h := towerStage_succ D.w.π (PowerSeries.X ^ D.w.p : PowerSeries V) i PowerSeries.X
      rw [PowerSeries.subst_X (PowerSeries.HasSubst.X_pow D.w.prime.ne_zero), map_pow] at h
      dsimp only [z]
      rw [← map_pow, ← map_pow, ← map_pow, h]
    have h0 : L (z 0) = z 0 := hfix ⟨z, hz⟩
    exact (congrArg e h0).trans (e.apply_symm_apply (ψ t))

-- The lifted parameter and its pullback both have compatible roots.
-- Applying the multiplicative lift to the stage-zero congruence gives equality.
private theorem lift_parameter_factor {x : Eˣ} (f : FormalPull M D x) (n : ℕ)
    (u : Rˣ) (h : towerStage D.w.π (divisionStep D.w M) 0 (PowerSeries.C D.w.π) ∣
      f.φ (towerStage D.w.π (divisionStep D.w M) 0 PowerSeries.X) -
        towerStage D.w.π (divisionStep D.w M) 0 PowerSeries.X ^ n * u.val) :
    ∃ ε : Rˣ, f.φ t = t ^ n * ε.val := by
  let σ := towerStage D.w.π (divisionStep D.w M) 0
  let π := σ (PowerSeries.C D.w.π)
  have hd : π ∣ t - σ PowerSeries.X := Ideal.mem_span_singleton.mp T.mod_pi
  have hf : f.φ π = π := by
    have he := f.stage 0 (PowerSeries.C D.w.π)
    rw [PowerSeries.subst_C] at he
    exact he
  have hm := map_dvd f.φ hd
  rw [hf, map_sub] at hm
  obtain ⟨L, hL, hfix⟩ := parameter_lift T
  have ht : L (σ PowerSeries.X) = t := (hL _ _ hd).symm.trans (hfix (RingHom.id _))
  refine ⟨u.map L, ?_⟩
  calc
    f.φ t = L (f.φ t) := (hfix f.φ).symm
    _ = L (f.φ (σ PowerSeries.X)) := hL _ _ hm
    _ = L (σ PowerSeries.X ^ n * u.val) := hL _ _ h
    _ = t ^ n * L u.val := by rw [map_mul, map_pow, ht]

end ParameterAction

section UniformizerAction

private theorem generator_integral :
    ∃ b : D.v.adicCompletionIntegers F, (b : E) = a.localScalar.val ∧ Associated D.π b := by
  let v : Valuation E (WithZero (Multiplicative ℤ)) := Valued.v
  have hne : v (a.localScalar : E) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.localScalar.ne_zero
  have hlog : -WithZero.log (v (a.localScalar : E)) = 1 := a.order
  have hv : v (a.localScalar : E) = WithZero.exp (-1 : ℤ) :=
    (WithZero.exp_log hne).symm.trans (congrArg WithZero.exp (neg_eq_iff_eq_neg.mp hlog))
  let b : D.v.adicCompletionIntegers F :=
    ⟨a.localScalar.val, hv.le.trans (WithZero.exp_le_one_iff.mpr (by decide))⟩
  have hb : Irreducible b := (IsDiscreteValuationRing.irreducible_iff_uniformizer b).mpr
    (TauCeti.isUniformizer_adicCompletion_iff.mpr hv).is_generator
  exact ⟨b, rfl, IsDiscreteValuationRing.associated_of_irreducible _ D.prime hb⟩

private theorem height_factor {V : Type} [CommRing V] [IsLocalRing V] (π : V)
    (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π}) {q : ℕ} (hq : q ≠ 0)
    (P : PowerSeries V) (u : PowerSeries (IsLocalRing.ResidueField V))
    (hu : u.constantCoeff = 0) (hu' : IsUnit (PowerSeries.coeff 1 u))
    (h : P.map (IsLocalRing.residue V) = u.subst (PowerSeries.X ^ q)) :
    ∃ Q : PowerSeries V, IsUnit Q ∧ PowerSeries.C π ∣ P - PowerSeries.X ^ q * Q := by
  obtain ⟨w, hw⟩ := PowerSeries.X_dvd_iff.mpr hu
  have hw' : IsUnit w.constantCoeff := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_succ_X_mul 0, ← hw]
    exact hu'
  let r := IsLocalRing.residue V
  obtain ⟨Q, hQ⟩ := PowerSeries.map_surjective r Ideal.Quotient.mk_surjective
    (PowerSeries.expand q hq w)
  refine ⟨Q, PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_of_map_unit r _ ?_), ?_⟩
  · rw [← PowerSeries.constantCoeff_map, hQ, PowerSeries.constantCoeff_expand]
    exact hw'
  · rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, ← hπ]
    suffices PowerSeries.map r (P - PowerSeries.X ^ q * Q) = 0 from this
    have he : PowerSeries.map r P = PowerSeries.expand q hq u :=
      h.trans (PowerSeries.expand_apply q hq u).symm
    rw [map_sub, he, hw, map_mul, PowerSeries.expand_X, map_mul, map_pow,
      PowerSeries.map_X, hQ, sub_self]

private theorem generator_factor (b : D.v.adicCompletionIntegers F) (hb : Associated D.π b) :
    ∃ Q : PowerSeries (D.w.w.adicCompletionIntegers H), IsUnit Q ∧
      PowerSeries.C D.w.π ∣ series D M b - PowerSeries.X ^ D.q * Q := by
  let : Algebra (D.v.adicCompletionIntegers F) (D.w.w.adicCompletionIntegers H) :=
    D.loc.intMap.toAlgebra
  have hass : Associated (series D M D.π) (series D M b) :=
    associated_of_dvd_dvd ((completedAction D M).act_dvd_act_of_dvd hb.dvd)
      ((completedAction D M).act_dvd_act_of_dvd hb.dvd')
  obtain ⟨v, hv⟩ := hass
  obtain ⟨u, hu, hu', h⟩ := height_one D M
  obtain ⟨Q, hQ, hdiv⟩ := height_factor D.w.π
    (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
    (Nat.ne_of_gt (Nat.zero_lt_of_lt D.q_spec.1)) (series D M D.π) u hu hu' h
  refine ⟨Q * v.val, hQ.mul v.isUnit, ?_⟩
  rw [← hv, ← mul_assoc, ← sub_mul]
  exact hdiv.mul_right _

end UniformizerAction

/-- Paper: Complete IV.1.8.2, p. 398. The uniformizer identity in the
formal ring itself, for the given module over the integers of K. -/
theorem uniformizer_parameter :
    ∃ (f : FormalPull M D a.localScalar) (ε : Rˣ), f.φ t = t ^ D.q * ε.val := by
  obtain ⟨b, hb, ha⟩ := generator_integral a
  obtain ⟨f, hf⟩ := formalPull_exists (M := M) (D := D) (x := a.localScalar) b hb
  obtain ⟨Q, hQ, hd⟩ := generator_factor (M := M) (D := D) b ha
  let σ := towerStage D.w.π (divisionStep D.w M) 0
  obtain ⟨u, hu⟩ := hQ.map σ
  have hx : f.φ (σ PowerSeries.X) = σ (series D M b) := scalar_stage_X f hf 0
  have hm := map_dvd σ hd
  rw [map_sub, map_mul, map_pow, ← hu, ← hx] at hm
  obtain ⟨ε, hε⟩ := lift_parameter_factor T f D.q u hm
  exact ⟨f, ε, hε⟩

/-- Paper: Complete IV.1.8.2, p. 398. Units act on the same formal parameter by unit multiples. -/
theorem unit_parameter (u : D.units) :
    ∃ (f : FormalPull M D u.val) (ε : Rˣ), f.φ t = t * ε.val := by
  let : Algebra (D.v.adicCompletionIntegers F) (D.w.w.adicCompletionIntegers H) :=
    D.loc.intMap.toAlgebra
  obtain ⟨b, hb⟩ := u.property
  let y := series D M b.val
  have h0 : y.constantCoeff = 0 := ((completedAction D M).act b.val).zero_constantCoeff
  obtain ⟨P, hP⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hP₁ : P.constantCoeff = D.loc.intMap b.val := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_succ_X_mul 0, ← hP]
    exact (completedAction D M).coeff_one_act b.val
  have hp : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (hP₁ ▸ b.isUnit.map D.loc.intMap)
  obtain ⟨f, hf⟩ := formalPull_exists (M := M) (D := D) (x := u.val) b.val (congrArg Units.val hb)
  let σ := towerStage D.w.π (divisionStep D.w M) 0
  obtain ⟨v, hv⟩ := hp.map σ
  have hx : f.φ (σ PowerSeries.X) = σ PowerSeries.X * v.val :=
    (scalar_stage_X f hf 0).trans ((congrArg σ hP).trans (by rw [map_mul, hv]))
  have hd : towerStage D.w.π (divisionStep D.w M) 0 (PowerSeries.C D.w.π) ∣
      f.φ (σ PowerSeries.X) - σ PowerSeries.X ^ 1 * v.val := by
    rw [pow_one, hx, sub_self]
    exact dvd_zero _
  obtain ⟨ε, hε⟩ := lift_parameter_factor T f 1 v hd
  rw [pow_one] at hε
  exact ⟨f, ε, hε⟩

section FormalEvaluation

open Filter Topology

private theorem stage_constant (v : ChartPlace H) (f : PowerSeries (v.w.adicCompletionIntegers H))
    (i : ℕ) (b : v.w.adicCompletionIntegers H) :
    towerStage v.π f i (PowerSeries.C b) = towerStage v.π f 0 (PowerSeries.C b) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := towerStage_succ v.π f i (PowerSeries.C b)
    rw [PowerSeries.subst_C] at h
    exact h.trans ih

-- Evaluation at a division coordinate is the limit of the polynomial truncations.
private theorem towerEvaluation_hasSum (U : IntegralLocalTest M D.w.w)
    {φ : R →+* U.test.carrier} (hφ : IsTowerEvaluation D.w U φ)
    (i : ℕ) (P : PowerSeries (D.w.w.adicCompletionIntegers H)) :
    HasSum (fun n : ℕ ↦ U.toV (PowerSeries.coeff n P) *
      U.pt.coord ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩ ^ n)
      (φ (towerStage D.w.π (divisionStep D.w M) i P)) := by
  let j := U.toV.codRestrict U.test.plus U.map_plus
  let σ := towerStage D.w.π (divisionStep D.w M) i
  let ψ := φ.comp σ
  let k : ℕ+ := ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩
  obtain ⟨e, _, _, hsum⟩ := chart_eval_series_plus U.test j (U.pt.isTopologicallyNilpotent k)
  have hs : HasSum (fun n : ℕ ↦ U.toV (PowerSeries.coeff n P) * U.pt.coord k ^ n)
      (e P : U.test.carrier) := hsum P
  have hC : ψ.comp PowerSeries.C = U.toV := by
    apply RingHom.ext
    intro b
    exact (congrArg φ (stage_constant D.w _ i b)).trans (hφ.constants b)
  have htr (n : ℕ) : ψ (PowerSeries.trunc n P : PowerSeries _) =
      ∑ m ∈ Finset.range n, U.toV (PowerSeries.coeff m P) * U.pt.coord k ^ m := by
    rw [PowerSeries.ringHom_coe_eq_eval₂, hC, show ψ PowerSeries.X = U.pt.coord k from hφ.coord i,
      PowerSeries.eval₂_trunc_eq_sum_range]
  have hlim : Tendsto (fun n : ℕ ↦ ψ P - ψ (PowerSeries.trunc n P : PowerSeries _))
      atTop (nhds 0) := by
    refine tendsto_def.mpr fun S hS ↦ ?_
    obtain ⟨r, hr⟩ := hφ.continuous S hS
    obtain ⟨m, hm⟩ := chart_stage_radical D.w M i
    filter_upwards [eventually_ge_atTop (m * r)] with n hn
    obtain ⟨Q, hQ⟩ := Nat.exists_eq_add_of_le hn
    have hn' : σ (PowerSeries.X : PowerSeries _) ^ n ∈
        towerIdeal D.w.π (divisionStep D.w M) ^ r := by
      rw [hQ, pow_add, pow_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm r)
    have htail := congrArg ψ (P.eq_X_pow_mul_shift_add_trunc n)
    rw [map_add] at htail
    have htail := sub_eq_iff_eq_add.mpr htail
    have hmem : σ (PowerSeries.X ^ n * PowerSeries.mk (fun j ↦ PowerSeries.coeff (j + n) P)) ∈
        towerIdeal D.w.π (divisionStep D.w M) ^ r := by
      rw [map_mul, map_pow]
      exact Ideal.mul_mem_right _ _ hn'
    exact Set.mem_preimage.mpr (htail.symm ▸ hr _ hmem)
  have hpart := hs.tendsto_sum_nat.congr (fun n ↦ (htr n).symm)
  have h := (tendsto_const_nhds (x := ψ P)).sub hpart
  have he := tendsto_nhds_unique h hlim
  exact (sub_eq_zero.mp he).symm ▸ hs

end FormalEvaluation

/-- Paper: Complete IV.1.8.2, p. 398. Evaluation of the formal pullback agrees with translation. -/
theorem formalPull_eval {x : Eˣ} (f : FormalPull M D x) (U : IntegralLocalTest M D.w.w) :
    T.root (translate D x U) 0 = (existsUnique_towerEvaluation D.w U).exists.choose (f.φ t) := by
  let φ := (existsUnique_towerEvaluation D.w U).exists.choose
  have hφ : IsTowerEvaluation D.w U φ := (existsUnique_towerEvaluation D.w U).exists.choose_spec
  have hb : (f.b : E) = (x : E) * (D.w.p : E) ^ 0 := by
    rw [pow_zero, mul_one, f.value]
  have hcomp : IsTowerEvaluation D.w (translate D x U) (φ.comp f.φ) := by
    constructor
    · intro b
      have h := f.stage 0 (PowerSeries.C b)
      rw [PowerSeries.subst_C] at h
      exact (congrArg φ h).trans (hφ.constants b)
    · intro i
      have hx := scalar_stage_X f rfl i
      have hseries := towerEvaluation_hasSum U hφ i (series D M f.b)
      let k : ℕ+ := ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩
      have htranslate := translate_spec D x U 0 f.b hb k
      let d : ℕ+ := ⟨D.w.p ^ 0, pow_pos D.w.prime.pos 0⟩
      have hd : d = 1 := Subtype.ext (pow_zero _)
      have hidx : k * d = k := (congrArg (fun m : ℕ+ ↦ k * m) hd).trans (mul_one k)
      change HasSum (fun n : ℕ ↦ U.toV (PowerSeries.coeff n (series D M f.b)) *
        U.pt.coord (k * d) ^ n) ((translate D x U).pt.coord k) at htranslate
      rw [hidx] at htranslate
      exact (congrArg φ hx).trans (hseries.unique htranslate)
    · intro S hS
      obtain ⟨n, hn⟩ := hφ.continuous S hS
      obtain ⟨m, hm⟩ := f.continuous n
      exact ⟨m, fun y hy ↦ hn _ (hm y hy)⟩
  have he := (existsUnique_towerEvaluation D.w (translate D x U)).unique
    (existsUnique_towerEvaluation D.w (translate D x U)).exists.choose_spec hcomp
  exact RingHom.congr_fun he t

/-- Paper: Complete IV.1.8.2, p. 398. The cyclic presentation of M on
generic fibres. On S it retains the specified generator isomorphism.
The subgroup of powers has discrete induced topology. -/
@[expose] def cyclic (a : Generator D) (B : Base D) : Presentation D :=
  ⟨B, Subgroup.zpowers a.localScalar⟩

/-- Paper: Complete IV.1.8.2, p. 398. The powers of a form a discrete subgroup. -/
theorem cyclic_discrete : DiscreteTopology (Subgroup.zpowers a.localScalar) := by
  let v : Valuation E (WithZero (Multiplicative ℤ)) := Valued.v
  have hne : v (a.localScalar : E) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.localScalar.ne_zero
  have hlog : -WithZero.log (v (a.localScalar : E)) = 1 := a.order
  have hv : v (a.localScalar : E) = WithZero.exp (-1 : ℤ) :=
    (WithZero.exp_log hne).symm.trans (congrArg WithZero.exp (neg_eq_iff_eq_neg.mp hlog))
  have hpre : Subtype.val ⁻¹' (D.units : Set Eˣ) = ({1} : Set (Subgroup.zpowers a.localScalar)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.property
      obtain ⟨u, hu⟩ := (show (x : Eˣ) ∈ D.units from hx)
      have hunit : v ((u : D.v.adicCompletionIntegers F) : E) = 1 :=
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit
      have he : (a.localScalar ^ n : Eˣ) = Units.map (D.v.adicCompletionIntegers F).subtype u :=
        hn.trans hu.symm
      have hp : v ((a.localScalar ^ n : Eˣ) : E) = 1 :=
        (congrArg (fun b : Eˣ ↦ v (b : E)) he).trans hunit
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hv, ← WithZero.exp_zsmul,
        zsmul_eq_mul, Int.cast_id, mul_neg_one, ← WithZero.exp_zero, WithZero.exp_inj,
        neg_eq_zero] at hp
      rw [hp, zpow_zero] at hn
      exact Set.mem_singleton_iff.mpr (Subtype.ext hn.symm)
    · rintro (rfl : x = 1)
      exact D.units.one_mem
  exact discreteTopology_of_isOpen_singleton_one
    (hpre ▸ D.density.2.2.1.preimage continuous_subtypeVal)

section BandProofs

open Topology

private theorem towerEvaluation_mem_plus (U : IntegralLocalTest M D.w.w)
    {φ : R →+* U.test.carrier} (hφ : IsTowerEvaluation D.w U φ) (x : R) :
    φ x ∈ U.test.plus := by
  obtain ⟨n, hn⟩ :=
    hφ.continuous U.test.plus (U.test.isOpen_plus.mem_nhds U.test.plus.zero_mem)
  obtain ⟨i, P, hP⟩ := chart_stage_approx D.w.π (divisionStep D.w M) x n
  let σ := towerStage D.w.π (divisionStep D.w M) i
  let ψ := φ.comp σ
  let z := U.pt.coord ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩
  have hz : z ∈ U.test.plus :=
    U.test.mem_plus_of_isTopologicallyNilpotent (U.pt.isTopologicallyNilpotent _)
  have hC : ψ.comp PowerSeries.C = U.toV :=
    RingHom.ext fun b ↦ (congrArg φ (stage_constant D.w _ i b)).trans (hφ.constants b)
  obtain ⟨m, hm⟩ := chart_stage_radical D.w M i
  have hp : ψ ((PowerSeries.trunc (m * n) P : PowerSeries _)) ∈ U.test.plus := by
    rw [PowerSeries.ringHom_coe_eq_eval₂, hC, show ψ PowerSeries.X = z from hφ.coord i,
      PowerSeries.eval₂_trunc_eq_sum_range]
    exact U.test.plus.sum_mem fun j _ ↦ U.test.plus.mul_mem (U.map_plus _) (U.test.plus.pow_mem hz j)
  have ht : σ (PowerSeries.X ^ (m * n) * PowerSeries.mk
      (fun j ↦ PowerSeries.coeff (j + m * n) P)) ∈ towerIdeal D.w.π (divisionStep D.w M) ^ n := by
    rw [map_mul, map_pow, pow_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm n)
  have hsum := congrArg ψ (P.eq_X_pow_mul_shift_add_trunc (m * n))
  have hstage : ψ P ∈ U.test.plus := by
    rw [hsum, map_add]
    exact U.test.plus.add_mem (hn _ ht) hp
  have hdiff := hn _ hP
  rw [map_sub] at hdiff
  have hstage' : φ (towerStage D.w.π (divisionStep D.w M) i P) ∈ U.test.plus := hstage
  exact sub_add_cancel (φ x) _ ▸ U.test.plus.add_mem hdiff hstage'

private theorem root_uniformizer_multiple (U : IntegralLocalTest M D.w.w) :
    ∃ ε : U.test.plusˣ,
      T.root (translate D a.localScalar U) 0 =
        T.root U 0 ^ D.q * (ε.val : U.test.carrier) := by
  obtain ⟨f, ε, hε⟩ := uniformizer_parameter a T
  let φ := (existsUnique_towerEvaluation D.w U).exists.choose
  have hφ : IsTowerEvaluation D.w U φ := (existsUnique_towerEvaluation D.w U).exists.choose_spec
  let φplus := φ.codRestrict U.test.plus (towerEvaluation_mem_plus U hφ)
  refine ⟨ε.map φplus.toMonoidHom, (formalPull_eval T f U).trans ?_⟩
  exact (congrArg φ hε).trans (by rw [map_mul, map_pow]; rfl)

private theorem translate_identity (U : IntegralLocalTest M D.w.w) : translate D 1 U = U :=
  AtlasTools.translate_identity U

private theorem root_congr (T : TowerParameter D.w M) {U W : IntegralLocalTest M D.w.w}
    (h : U = W) : HEq (T.root U 0) (T.root W 0) := by
  cases h
  rfl

private theorem band_iff_witness (U : IntegralLocalTest M D.w.w) {N : ℕ} (hN : 1 < N) :
    Band T N U ↔ ∃ b ∈ U.test.plus, U.toV D.w.π = T.root U 0 ^ N * b :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hN, h⟩⟩

private theorem band_mul_unit {S : Type*} [CommRing S] (P : Subring S)
    (u : Pˣ) {x r : S} {n : ℕ} :
    (∃ b ∈ P, r = (x * (u.val : S)) ^ n * b) ↔ ∃ b ∈ P, r = x ^ n * b := by
  have hu : (u.val : S) * (u⁻¹.val : S) = 1 := Units.mul_inv (u.map P.subtype.toMonoidHom)
  constructor
  · rintro ⟨b, hb, he⟩
    refine ⟨(u.val : S) ^ n * b, P.mul_mem (P.pow_mem u.val.property _) hb, ?_⟩
    simpa only [mul_pow, mul_assoc] using he
  · rintro ⟨b, hb, he⟩
    refine ⟨(u⁻¹.val : S) ^ n * b, P.mul_mem (P.pow_mem u⁻¹.val.property _) hb, ?_⟩
    rw [he, mul_pow, mul_assoc, ← mul_assoc ((u.val : S) ^ n), ← mul_pow, hu, one_pow, one_mul]

end BandProofs

/-- Paper: Complete IV.1.8.2, p. 398. The rational bands of §IV.1.6
contract by the denominator q under b = [a]⁻¹. -/
theorem band_image (N : ℕ) (hN : 1 < N) (U : IntegralLocalTest M D.w.w) :
    Band T N U ↔ Band T (D.q * N) (translate D a.localScalar⁻¹ U) := by
  let W := translate D a.localScalar⁻¹ U
  have hqN : 1 < D.q * N := hN.trans_le
    (Nat.le_mul_of_pos_left N (Nat.zero_lt_of_lt D.q_spec.1))
  have hcancel : translate D a.localScalar W = U := by
    dsimp only [W]
    rw [← translate_mul, mul_inv_cancel, translate_identity]
  obtain ⟨ε, hε⟩ := root_uniformizer_multiple a T W
  let x : W.test.carrier := T.root U 0
  have hroot : x = T.root (translate D a.localScalar W) 0 :=
    eq_of_heq (root_congr T hcancel.symm)
  have he : x = T.root W 0 ^ D.q * (ε.val : W.test.carrier) := hroot.trans hε
  have hU : Band T N U ↔ ∃ b ∈ W.test.plus, W.toV D.w.π = x ^ N * b :=
    band_iff_witness T U hN
  refine hU.trans (Iff.trans ?_ (band_iff_witness T W hqN).symm)
  rw [he, pow_mul]
  exact band_mul_unit W.test.plus ε

section ExhaustionProof

open Filter Topology

-- Keep the unit factor inside the plus ring at each iteration.
private theorem iterated_root_multiple (U : IntegralLocalTest M D.w.w) (j : ℕ) :
    ∃ ε : U.test.plusˣ, T.root (translate D (a.localScalar ^ j) U) 0 =
      T.root U 0 ^ (D.q ^ j) * (ε.val : U.test.carrier) := by
  induction j with
  | zero =>
    have h : translate D (a.localScalar ^ 0) U = U := by rw [pow_zero, translate_identity]
    have he : @Eq U.test.carrier (T.root (translate D (a.localScalar ^ 0) U) 0) (T.root U 0) :=
      eq_of_heq (root_congr T h)
    refine ⟨1, he.trans ?_⟩
    simp only [pow_zero, pow_one, Units.val_one, Subring.coe_one, mul_one]
  | succ j ih =>
    let W := translate D (a.localScalar ^ j) U
    obtain ⟨ε, hε⟩ := ih
    obtain ⟨δ, hδ⟩ := root_uniformizer_multiple a T W
    have h : translate D (a.localScalar ^ (j + 1)) U = translate D a.localScalar W := by
      rw [pow_succ', translate_mul]
    let x : U.test.carrier := T.root W 0
    let y : U.test.carrier := T.root (translate D a.localScalar W) 0
    have hw : x = T.root U 0 ^ (D.q ^ j) * (ε.val : U.test.carrier) := hε
    have hy : @Eq U.test.carrier (T.root (translate D (a.localScalar ^ (j + 1)) U) 0) y :=
      eq_of_heq (root_congr T h)
    let δ' : U.test.plusˣ := δ
    refine ⟨ε ^ D.q * δ', hy.trans ?_⟩
    calc
      y = x ^ D.q * (δ'.val : U.test.carrier) := hδ
      _ = T.root U 0 ^ (D.q ^ (j + 1)) * (((ε ^ D.q * δ').val : U.test.plus) : U.test.carrier) := by
        rw [pow_succ, pow_mul, hw, mul_pow, Units.val_mul, Subring.coe_mul,
          Units.val_pow_eq_pow_val, Subring.coe_pow, mul_assoc]

private theorem uniformizer_nilpotent (U : IntegralLocalTest M D.w.w) :
    IsTopologicallyNilpotent (U.toV D.w.π) := by
  have hπ : IsTopologicallyNilpotent D.w.π := tendsto_subtype_rng.mpr
    (Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le)
  exact hπ.map U.continuous_toV

-- The candidate quotient is integral since its e-th power belongs to the plus ring.
private theorem witness_of_power_multiple (S : UniformTateTest (𝓞 H)) (s : S.carrier)
    (u v : S.carrierˣ) (ε : S.plusˣ) (N e : ℕ) (he : 0 < e)
    (hu : v ^ e * ε.map S.plus.subtype.toMonoidHom = u)
    (hb : s ^ e * (↑u⁻¹ : S.carrier) ^ N ∈ S.plus) :
    ∃ b ∈ S.plus, s = (v : S.carrier) ^ N * b := by
  let w := ε.map S.plus.subtype.toMonoidHom
  have hi : v⁻¹ ^ e = u⁻¹ * w := by
    have hw : v ^ e * w = u := hu
    rw [inv_pow, ← hw, mul_inv_rev, mul_comm w⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have hi' : (↑v⁻¹ : S.carrier) ^ e = (↑u⁻¹ : S.carrier) * (ε.val : S.carrier) := by
    have hw : (w : S.carrier) = (ε.val : S.carrier) := rfl
    have h : ((v⁻¹ ^ e : S.carrierˣ) : S.carrier) = ((u⁻¹ * w : S.carrierˣ) : S.carrier) :=
      congrArg Units.val hi
    rw [Units.val_pow_eq_pow_val, Units.val_mul, hw] at h
    exact h
  let b := s * (↑v⁻¹ : S.carrier) ^ N
  have hbe : b ^ e ∈ S.plus := by
    dsimp only [b]
    rw [mul_pow, ← pow_mul, Nat.mul_comm N e, pow_mul, hi', mul_pow, ← mul_assoc]
    exact S.plus.mul_mem hb (S.plus.pow_mem ε.val.property _)
  refine ⟨b, S.isIntegrallyClosed_plus b (IsIntegral.of_pow he ?_), ?_⟩
  · let e' : S.plus := ⟨b ^ e, hbe⟩
    exact (isIntegral_algebraMap (x := e') : IsIntegral S.plus (algebraMap S.plus S.carrier e'))
  · dsimp only [b]
    rw [mul_left_comm, ← mul_pow, Units.mul_inv, one_pow, mul_one]

end ExhaustionProof

/-- Paper: Complete IV.1.8.2, p. 398. The inverse translates of the band exhaust the puncture. -/
theorem band_exhaust (N : ℕ) (hN : 1 < N) (U : IntegralLocalTest M D.w.w) :
    ∃ j : ℕ, Band T N (translate D (a.localScalar⁻¹ ^ j) U) := by
  obtain ⟨u, hu⟩ := (T.punctured U).isUnit
  have hlim := (uniformizer_nilpotent U).comp (tendsto_pow_atTop_atTop_of_one_lt D.q_spec.1)
  have hlim' := hlim.mul_const ((↑u⁻¹ : U.test.carrier) ^ N)
  rw [zero_mul] at hlim'
  obtain ⟨j, hj⟩ :=
    (hlim'.eventually_mem (U.test.isOpen_plus.mem_nhds U.test.plus.zero_mem)).exists
  let W := translate D (a.localScalar⁻¹ ^ j) U
  obtain ⟨v, hv⟩ := (T.punctured W).isUnit
  have hcancel : translate D (a.localScalar ^ j) W = U := by
    dsimp only [W]
    rw [← translate_mul, inv_pow, mul_inv_cancel, translate_identity]
  obtain ⟨ε, hε⟩ := iterated_root_multiple a T W j
  let u' : W.test.carrierˣ := u
  have hroot : (T.root U 0 : W.test.carrier) = T.root (translate D (a.localScalar ^ j) W) 0 :=
    eq_of_heq (root_congr T hcancel.symm)
  have hprod : v ^ (D.q ^ j) * ε.map W.test.plus.subtype.toMonoidHom = u' := by
    apply Units.ext
    exact (congrArg (fun y : W.test.carrier ↦ y ^ (D.q ^ j) * (ε.val : W.test.carrier)) hv).trans
      (hε.symm.trans (hroot.symm.trans hu.symm))
  refine ⟨j, (band_iff_witness T W hN).mpr ?_⟩
  rw [← hv]
  exact witness_of_power_multiple W.test _ u' v ε N _ (pow_pos (Nat.zero_lt_of_lt D.q_spec.1) _)
    hprod hj

variable {B : Base D}

section RadiusProof

open Filter Topology

private theorem generic_uniformizer_unit (U : X M B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) : IsUnit (U.toV D.w.π) := by
  have hn : (D.w.π : D.w.w.adicCompletion H) ≠ 0 :=
    Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)
  rcases hB with rfl | ⟨A, rfl⟩
  · rw [← RingHom.congr_fun U.comm D.w.π]
    exact hn.isUnit.map U.coeff
  · rw [← RingHom.congr_fun U.comm D.w.π]
    exact (hn.isUnit.map A.inc).map U.coeff

private theorem seminorm_in_open_unit_interval {S : UniformTateTest (𝓞 H)}
    {p : S.carrier} {r : ℝ} (x : RankOneSpectrum S p r) {b : S.carrier}
    (hu : IsUnit b) (hn : IsTopologicallyNilpotent b) :
    0 < x.seminorm b ∧ x.seminorm b < 1 := by
  refine ⟨lt_of_le_of_ne (apply_nonneg x.seminorm b) (hu.map x.seminorm).ne_zero.symm, ?_⟩
  have hlim := (x.continuous_seminorm.tendsto 0).comp hn
  rw [map_zero] at hlim
  simpa only [abs_of_nonneg (apply_nonneg x.seminorm b)] using
    tendsto_pow_atTop_nhds_zero_iff.mp (hlim.congr fun k ↦ map_pow x.seminorm b k)

private theorem seminorm_of_plus_unit {S : UniformTateTest (𝓞 H)}
    {p : S.carrier} {r : ℝ} (x : RankOneSpectrum S p r) (u : S.plusˣ) :
    x.seminorm (u.val : S.carrier) = 1 := by
  have hm : (u.val : S.carrier) * (u⁻¹.val : S.carrier) = 1 :=
    Units.mul_inv (u.map S.plus.subtype.toMonoidHom)
  have h := congrArg x.seminorm hm
  rw [map_mul, map_one] at h
  refine le_antisymm (x.le_one_on_plus _ u.val.property) ?_
  calc
    1 = x.seminorm (u.val : S.carrier) * x.seminorm (u⁻¹.val : S.carrier) := h.symm
    _ ≤ x.seminorm (u.val : S.carrier) * 1 :=
      mul_le_mul_of_nonneg_left (x.le_one_on_plus _ u⁻¹.val.property) (apply_nonneg _ _)
    _ = x.seminorm (u.val : S.carrier) := mul_one _

end RadiusProof

/-- Paper: Complete IV.1.8.2, p. 398. Radius on rank-one points with
both logarithms strictly negative. The point is evaluated on the same
test before and after translation. -/
theorem radius (U : X M B) {π : U.test.carrier} {r : ℝ} (x : RankOneSpectrum U.test π r)
    (hr : 0 < r) (hr' : r < 1) (hπ : Huber.IsPseudoUniformizer π)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    let s := x.seminorm (U.toV D.w.π)
    let y := x.seminorm (T.root U.toIntegralLocalTest 0)
    let z := x.seminorm (T.root (translate D a.localScalar U.toIntegralLocalTest) 0)
    0 < s ∧ s < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < z ∧ z < 1 ∧
      Real.log z / Real.log s = D.q * (Real.log y / Real.log s) := by
  let W := U.toIntegralLocalTest
  let W' := translate D a.localScalar W
  let y : U.test.carrier := T.root W 0
  let z : U.test.carrier := T.root W' 0
  have hwy := T.punctured W
  have hwz := T.punctured W'
  have hs := seminorm_in_open_unit_interval x (generic_uniformizer_unit U hB) (uniformizer_nilpotent W)
  have hy := seminorm_in_open_unit_interval x (b := y) hwy.isUnit hwy.isTopologicallyNilpotent
  have hz := seminorm_in_open_unit_interval x (b := z) hwz.isUnit hwz.isTopologicallyNilpotent
  obtain ⟨u, hu⟩ := root_uniformizer_multiple a T W
  have hm : z = y ^ D.q * (u.val : U.test.carrier) := hu
  have hpow : x.seminorm z = x.seminorm y ^ D.q := by
    rw [hm, map_mul, map_pow, seminorm_of_plus_unit x u, mul_one]
  refine ⟨hs.1, hs.2, hy.1, hy.2, hz.1, hz.2, ?_⟩
  calc
    Real.log (x.seminorm z) / Real.log (x.seminorm (U.toV D.w.π)) =
        (D.q * Real.log (x.seminorm y)) / Real.log (x.seminorm (U.toV D.w.π)) := by
      rw [hpow, Real.log_pow]
    _ = _ := mul_div_assoc _ _ _

/-- Paper: Complete IV.1.8.2, p. 398. A representable rational annulus
small enough to miss every nonidentity translate. The two exponents in
LocalChart.Factors are for the reciprocal radius log|π|/log|t|. -/
structure Annulus (T : TowerParameter D.w M) (B : Base D) where
  l : ℚ
  r : ℚ
  pos : 0 < l
  lt : l < r
  small : r < D.q * l
  chart : X M B
  represents : ∀ U : X M B, LocalChart.Factors T U.toIntegralLocalTest (.mixed l r pos lt) ↔
    Nonempty (LocalCompletion.Arrow ⟨B, ⊥⟩ chart U)
  unique : ∀ U : X M B, Subsingleton (LocalCompletion.Arrow ⟨B, ⊥⟩ chart U)

/-- Paper: Complete IV.1.8.2, p. 398. Presentation of the analytic
quotient by open affinoid annuli. The gluing relation on all adic points
is exactly common refinement by arrows with a power of a as scalar.
The tests and their arrows supply the analytic functions on these charts. -/
structure OrbitAtlas (a : Generator D) (T : TowerParameter D.w M) (B : Base D) where
  space : Type
  [topology : TopologicalSpace space]
  proj : ∀ U : X M B, C(↥(spa U.test.plus), space)
  orbit : ∀ (U W' : X M B) (x : spa U.test.plus) (y : spa W'.test.plus),
    proj U x = proj W' y ↔ ∃ (Z' : X M B)
      (f : LocalCompletion.Arrow (cyclic a B) U Z')
      (h : LocalCompletion.Arrow (cyclic a B) W' Z') (z : spa Z'.test.plus),
      comap f.φ.toRingHom z.val = x.val ∧ comap h.φ.toRingHom z.val = y.val
  charts : ∀ A : Annulus T B, Topology.IsOpenEmbedding (proj A.chart)
  cover : ∀ y : space, ∃ A : Annulus T B, y ∈ Set.range (proj A.chart)

attribute [instance] OrbitAtlas.topology

section AtlasConstruction

open AtlasTools Filter Topology

/-- Paper: Complete IV.1.8.2, p. 398. Mixed bands on the generic fibres
are represented by uniform tests, with unique maps. -/
private theorem mixed_chart_represents (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (l r : ℚ) (hl : 0 < l) (hr : l < r) :
    ∃ C : X M B,
      (∀ U : X M B, LocalChart.Factors T U.toIntegralLocalTest (.mixed l r hl hr) ↔
        Nonempty (Arrow ⟨B, ⊥⟩ C U)) ∧
      ∀ U : X M B, Subsingleton (Arrow ⟨B, ⊥⟩ C U) := by
  rcases hB with rfl | ⟨A, rfl⟩
  · obtain ⟨C, _, _, hC, hu⟩ := arithmetic_chart_represents T l r hl hr
    exact ⟨C, hC, hu⟩
  · obtain ⟨C, _, hC, hu⟩ := geometric_chart_represents A T l r hl hr
    exact ⟨C, hC, hu⟩

/-- Paper: Complete IV.1.8.2, p. 398, using IV.1.4.2. On either generic
fibre the mixed rational band has a connected representing test. The
maps from it are the unique maps of tests preserving coefficients and the
division point. This assertion concerns a single band, of any positive width. -/
private theorem mixed_chart_exists (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (l r : ℚ) (hl : 0 < l) (hr : l < r) :
    ∃ C : X M B, ConnectedSpace (spa C.test.plus) ∧
      (∀ U : X M B, LocalChart.Factors T U.toIntegralLocalTest (.mixed l r hl hr) ↔
        Nonempty (Arrow ⟨B, ⊥⟩ C U)) ∧
      ∀ U : X M B, Subsingleton (Arrow ⟨B, ⊥⟩ C U) := by
  rcases hB with rfl | ⟨A, rfl⟩
  · obtain ⟨C, hD, _, hC, hu⟩ := arithmetic_chart_represents T l r hl hr
    have := hD
    exact ⟨C, spa_domain_connected, hC, hu⟩
  · obtain ⟨C, hd, hC, hu⟩ := geometric_chart_represents A T l r hl hr
    exact ⟨C, geometric_chart_connected A T C hC hd, hC, hu⟩

private theorem annulus_exists (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (l r : ℚ) (hl : 0 < l) (hr : l < r) (hs : r < D.q * l) :
    ∃ A : Annulus T B, A.l = l ∧ A.r = r := by
  obtain ⟨C, hC, hu⟩ := mixed_chart_represents T hB l r hl hr
  exact ⟨⟨l, r, hl, hr, hs, C, hC, hu⟩, rfl, rfl⟩

private theorem arrow_uniformizer {Q : Presentation D} {U W : X M Q.base}
    (f : Arrow Q U W) : f.φ.toRingHom.comp U.toV = W.toV := by
  rw [← U.comm, ← RingHom.comp_assoc, f.coeff]
  exact W.comm

private theorem arrow_root {Q : Presentation D} {U W : X M Q.base} (f : Arrow Q U W) :
    f.φ.toRingHom (T.root U.toIntegralLocalTest 0) =
      T.root (translatedTest f.a W).toIntegralLocalTest 0 :=
  map_parameter_root T (⟨⟨f.φ, f.point⟩, arrow_uniformizer f⟩ :
    IntegralLocalTest.Hom U.toIntegralLocalTest (translatedTest f.a W).toIntegralLocalTest) 0

-- The pointwise reciprocal-radius inequalities, in the actual value group.
private def pointBand (U : X M B) (l r : ℚ) (x : spa U.test.plus) : Prop :=
    x.val.valuation (U.toV D.w.π ^ l.den) ≤
      x.val.valuation (T.root U.toIntegralLocalTest 0 ^ l.num.toNat) ∧
    x.val.valuation (T.root U.toIntegralLocalTest 0 ^ r.num.toNat) ≤
      x.val.valuation (U.toV D.w.π ^ r.den)

private theorem factors_pointBand (U : X M B) {l r : ℚ} {hl : 0 < l} {hr : l < r}
    (h : LocalChart.Factors T U.toIntegralLocalTest (.mixed l r hl hr)) (x : spa U.test.plus) :
    pointBand T U l r x := by
  obtain ⟨_, ⟨b, hb, he⟩, ⟨c, hc, he'⟩⟩ := h
  refine ⟨?_, ?_⟩
  · rw [he, map_mul]
    exact mul_le_of_le_one_right zero_le (valuation_le_one_of_mem_spa x.property hb)
  · rw [he', map_mul]
    exact mul_le_of_le_one_right zero_le (valuation_le_one_of_mem_spa x.property hc)

private theorem valuation_testComap_le {S Z : UniformTateTest (𝓞 H)} (f : S ⟶ Z)
    (x : spa Z.plus) (s τ : S.carrier) :
    (testComap f x).val.valuation s ≤ (testComap f x).val.valuation τ ↔
      x.val.valuation (f.toRingHom s) ≤ x.val.valuation (f.toRingHom τ) := by
  rw [valuation_le_iff, valuation_le_iff]
  exact Iff.of_eq (comap_vle f.toRingHom x.val)

private theorem pointBand_arrow {Q : Presentation D} {U W : X M Q.base}
    (f : Arrow Q U W) (l r : ℚ) (x : spa W.test.plus) :
    pointBand T U l r (testComap f.φ x) ↔ pointBand T (translatedTest f.a W) l r x := by
  have hπ : f.φ.toRingHom (U.toV D.w.π) = W.toV D.w.π :=
    RingHom.congr_fun (arrow_uniformizer f) D.w.π
  let τ : W.test.carrier := T.root (translatedTest f.a W).toIntegralLocalTest 0
  have ht : f.φ.toRingHom (T.root U.toIntegralLocalTest 0) = τ := arrow_root T f
  simp only [pointBand, valuation_testComap_le]
  change _ ↔ (x.val.valuation (W.toV D.w.π ^ l.den) ≤ x.val.valuation (τ ^ l.num.toNat) ∧
    x.val.valuation (τ ^ r.num.toNat) ≤ x.val.valuation (W.toV D.w.π ^ r.den))
  simp only [map_pow f.φ.toRingHom, hπ, ht]

-- Restrict a uniform test to the two rational bounds and retain its division point.
private theorem refine_mixed (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (U : X M B) {l r : ℚ} (hl : 0 < l) (hr : l < r) :
    ∃ (W : X M B) (f : Arrow ⟨B, ⊥⟩ U W),
      LocalChart.Factors T W.toIntegralLocalTest (.mixed l r hl hr) ∧
      IsOpenEmbedding (testComap f.φ) ∧
      Set.range (testComap f.φ) = {x | pointBand T U l r x} := by
  let π := U.toV D.w.π
  let τ := T.root U.toIntegralLocalTest 0
  have hπ := generic_uniformizer_unit U hB
  have ht := (T.punctured U.toIntegralLocalTest).isUnit
  obtain ⟨S, f, h₁, h₂, hf, hR⟩ := uniform_rational_refinement U.test
    (π ^ l.den) (τ ^ l.num.toNat) (τ ^ r.num.toNat) (π ^ r.den)
    (ht.pow _) (hπ.pow _)
  let W := pullTest U S f
  let τ₀ : S.carrier := T.root W.toIntegralLocalTest 0
  let π₀ : S.carrier := W.toV D.w.π
  have hroot : f.toRingHom τ = τ₀ :=
    map_parameter_root T (⟨⟨f, rfl⟩, rfl⟩ : IntegralLocalTest.Hom
      U.toIntegralLocalTest W.toIntegralLocalTest) 0
  have hcoeff : f.toRingHom π = π₀ := rfl
  refine ⟨W, pullArrow ⟨B, ⊥⟩ U S f, ⟨generic_uniformizer_unit W hB, ?_, ?_⟩, hf, hR⟩
  · obtain ⟨b, hb, he⟩ := h₁
    have he' : π₀ ^ l.den = τ₀ ^ l.num.toNat * b := by
      simpa only [map_pow, hroot, hcoeff] using he
    exact ⟨b, hb, he'⟩
  · obtain ⟨b, hb, he⟩ := h₂
    have he' : τ₀ ^ r.num.toNat = π₀ ^ r.den * b := by
      simpa only [map_pow, hroot, hcoeff] using he
    exact ⟨b, hb, he'⟩

private theorem small_band_at (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (U : X M B) (x : spa U.test.plus) :
    ∃ l r : ℚ, 0 < l ∧ l < r ∧ r < D.q * l ∧ pointBand T U l r x := by
  let v := x.val.valuation
  let π := U.toV D.w.π
  let τ := T.root U.toIntegralLocalTest 0
  have hv := (TauCeti.ValuationSpectrum.isContinuous_def x.val).mp
    ((mem_spa_iff U.test.plus x.val).mp x.property).1
  have ht := T.punctured U.toIntegralLocalTest
  have ht₀ : 0 < v τ := pos_iff_ne_zero.mpr (ht.isUnit.map v).ne_zero
  have hπ₀ : 0 < v π := pos_iff_ne_zero.mpr ((generic_uniformizer_unit U hB).map v).ne_zero
  have hπ := uniformizer_nilpotent U.toIntegralLocalTest
  have small_powers {b c : U.test.carrier} (hb : IsTopologicallyNilpotent b) (hc : 0 < v c) :
      ∃ m : ℕ, v b ^ m < v c := by
    have hopen : IsOpen {d | v d < v c} := Valuation.isContinuous_def.mp hv c
    refine Valuation.exists_pow_lt_of_isTopologicallyNilpotent (hopen.mem_nhds ?_) hb
    show v 0 < v c
    rwa [map_zero]
  have h₁ := small_powers hπ (show 0 < v (τ ^ 2) by rw [map_pow]; exact pow_pos ht₀ _)
  have h₂ (n : ℕ) := small_powers ht.isTopologicallyNilpotent
    (show 0 < v (π ^ n) by rw [map_pow]; exact pow_pos hπ₀ _)
  simp only [map_pow] at h₁ h₂
  obtain ⟨l, r, hl, hr, hs, hL, hR⟩ := exists_small_bounds D.q D.q_spec.1 (v τ) (v π)
    ht₀ (hv.lt_one_of_isTopologicallyNilpotent ht.isTopologicallyNilpotent) h₁ h₂
  exact ⟨l, r, hl, hr, hs, by simpa only [pointBand, map_pow] using And.intro hL hR⟩

private theorem pointBand_no_translate (A : Annulus T B) (U : X M B)
    (x : spa U.test.plus) {j : ℕ} (hj : 0 < j)
    (h₁ : pointBand T U A.l A.r x)
    (h₂ : pointBand T (translatedTest (a.localScalar ^ j) U) A.l A.r x) : False := by
  let v := x.val.valuation
  let π := U.toV D.w.π
  let τ := T.root U.toIntegralLocalTest 0
  have hv := (TauCeti.ValuationSpectrum.isContinuous_def x.val).mp
    ((mem_spa_iff U.test.plus x.val).mp x.property).1
  have ht := T.punctured U.toIntegralLocalTest
  obtain ⟨ε, hε⟩ := iterated_root_multiple a T U.toIntegralLocalTest j
  have hε₁ : v (ε.val : U.test.carrier) = 1 := by
    have hm : (ε.val : U.test.carrier) * (ε⁻¹.val : U.test.carrier) = 1 :=
      Units.mul_inv (ε.map U.test.plus.subtype.toMonoidHom)
    have hm' := congrArg v hm
    rw [map_mul, map_one] at hm'
    refine le_antisymm (valuation_le_one_of_mem_spa x.property ε.val.property) ?_
    calc 1 = v (ε.val : U.test.carrier) * v (ε⁻¹.val : U.test.carrier) := hm'.symm
      _ ≤ v (ε.val : U.test.carrier) := mul_le_of_le_one_right zero_le
        (valuation_le_one_of_mem_spa x.property ε⁻¹.val.property)
  let τ' : U.test.carrier := T.root (translatedTest (a.localScalar ^ j) U).toIntegralLocalTest 0
  have he : τ' = T.root (translate D (a.localScalar ^ j) U.toIntegralLocalTest) 0 :=
    eq_of_heq (root_congr T (translatedTest_integral (a.localScalar ^ j) U))
  have hroot : v τ' = v τ ^ (D.q ^ j) := by
    rw [he, hε, map_mul, map_pow, hε₁, mul_one]
  have hL : v π ^ A.l.den ≤ (v τ ^ (D.q ^ j)) ^ A.l.num.toNat := by
    have hh : v (π ^ A.l.den) ≤ v (τ' ^ A.l.num.toNat) := h₂.1
    simpa only [map_pow, hroot] using hh
  have hR : v τ ^ A.r.num.toNat ≤ v π ^ A.r.den := by
    simpa only [map_pow] using h₁.2
  exact small_bounds_disjoint D.q D.q_spec.1 A.pos A.lt A.small
    (pos_iff_ne_zero.mpr (ht.isUnit.map v).ne_zero)
    (hv.lt_one_of_isTopologicallyNilpotent ht.isTopologicallyNilpotent) hj hL hR


private theorem pointBand_translate_congr (U : X M B) (l r : ℚ) (x : spa U.test.plus)
    {b d : Eˣ} (h : b = d) :
    pointBand T (translatedTest b U) l r x ↔ pointBand T (translatedTest d U) l r x := by
  cases h
  rfl

private theorem pointBand_translate_one (U : X M B) (l r : ℚ) (x : spa U.test.plus) :
    pointBand T (translatedTest 1 U) l r x ↔ pointBand T U l r x := by
  let u : U.test.carrier := T.root (translatedTest 1 U).toIntegralLocalTest 0
  let w : U.test.carrier := T.root U.toIntegralLocalTest 0
  have h : u = w := eq_of_heq (root_congr T (congrArg X.toIntegralLocalTest (translatedTest_one U)))
  change (x.val.valuation (U.toV D.w.π ^ l.den) ≤ x.val.valuation (u ^ l.num.toNat) ∧
      x.val.valuation (u ^ r.num.toNat) ≤ x.val.valuation (U.toV D.w.π ^ r.den)) ↔
    (x.val.valuation (U.toV D.w.π ^ l.den) ≤ x.val.valuation (w ^ l.num.toNat) ∧
      x.val.valuation (w ^ r.num.toNat) ≤ x.val.valuation (U.toV D.w.π ^ r.den))
  rw [h]

private theorem pointBand_translates_equal (A : Annulus T B) (U : X M B)
    (x : spa U.test.plus) (m n : ℤ)
    (hm : pointBand T (translatedTest (a.localScalar ^ m) U) A.l A.r x)
    (hn : pointBand T (translatedTest (a.localScalar ^ n) U) A.l A.r x) : m = n := by
  have step (i k : ℤ) (hik : i < k)
      (hi : pointBand T (translatedTest (a.localScalar ^ i) U) A.l A.r x)
      (hk : pointBand T (translatedTest (a.localScalar ^ k) U) A.l A.r x) : False := by
    let j : ℕ := (k - i).toNat
    have hj : 0 < j := by omega
    have hj' : (j : ℤ) + i = k := by omega
    let V := translatedTest (a.localScalar ^ i) U
    have he : a.localScalar ^ k = a.localScalar ^ j * a.localScalar ^ i := by
      rw [← zpow_natCast, ← zpow_add, hj']
    have htrans : translatedTest (a.localScalar ^ k) U = translatedTest (a.localScalar ^ j) V :=
      (congrArg (fun e ↦ translatedTest e U) he).trans (translatedTest_mul _ _ _)
    have hroot : @Eq U.test.carrier
        (T.root (translatedTest (a.localScalar ^ k) U).toIntegralLocalTest 0)
        (T.root (translatedTest (a.localScalar ^ j) V).toIntegralLocalTest 0) :=
      eq_of_heq (root_congr T (congrArg X.toIntegralLocalTest htrans))
    let u : U.test.carrier := T.root (translatedTest (a.localScalar ^ j) V).toIntegralLocalTest 0
    let w : U.test.carrier := T.root (translatedTest (a.localScalar ^ k) U).toIntegralLocalTest 0
    have hwu : w = u := hroot
    have h : pointBand T (translatedTest (a.localScalar ^ j) V) A.l A.r x := by
      have h' : x.val.valuation (U.toV D.w.π ^ A.l.den) ≤ x.val.valuation (w ^ A.l.num.toNat) ∧
          x.val.valuation (w ^ A.r.num.toNat) ≤ x.val.valuation (U.toV D.w.π ^ A.r.den) := hk
      rw [hwu] at h'
      exact h'
    exact pointBand_no_translate a T A V x hj hi h
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim (step _ _ h hm hn)
  · exact h
  · exact False.elim (step _ _ h hn hm)

-- Within a small annulus two cyclically equivalent points coincide.
private theorem annulus_injective (A : Annulus T B) (x y : spa A.chart.test.plus)
    (h : CommonRefinement (cyclic a B) (U := A.chart) (W := A.chart) x y) : x = y := by
  obtain ⟨Z, f, g, z, hx, hy⟩ := h
  have hf := factors_pointBand T _ ((A.represents _).mpr ⟨arrowAsIdentity f⟩) z
  have hg := factors_pointBand T _ ((A.represents _).mpr ⟨arrowAsIdentity g⟩) z
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp f.allowed
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.allowed
  have hmf : pointBand T (translatedTest (a.localScalar ^ m) Z) A.l A.r z := by
    exact (pointBand_translate_congr T Z A.l A.r z hm).mpr hf
  have hng : pointBand T (translatedTest (a.localScalar ^ n) Z) A.l A.r z := by
    exact (pointBand_translate_congr T Z A.l A.r z hn).mpr hg
  have hmn := pointBand_translates_equal a T A Z z m n hmf hng
  have hfg : f.a = g.a := hm.symm.trans ((congrArg (fun k : ℤ ↦ a.localScalar ^ k) hmn).trans hn)
  -- Use the representing uniqueness with two identity arrows to the same translate.
  let g₁ : Arrow ⟨B, ⊥⟩ A.chart (translatedTest f.a Z) :=
    ⟨1, Subgroup.one_mem _, g.φ, g.coeff, by
      have hp : (translatedTest g.a Z).pt = (translatedTest f.a Z).pt :=
        eq_of_heq (integral_point_heq (congrArg (fun d ↦ (translatedTest d Z).toIntegralLocalTest) hfg.symm))
      exact g.point.trans (hp.trans (eq_of_heq (integral_point_heq
        (AtlasTools.translate_identity (translatedTest f.a Z).toIntegralLocalTest).symm)))⟩
  let f₁ : Arrow ⟨B, ⊥⟩ A.chart (translatedTest f.a Z) := arrowAsIdentity f
  have he : f₁ = g₁ := @Subsingleton.elim _ (A.unique _) _ _
  have hφ : f.φ = g.φ := congrArg (fun h : Arrow ⟨B, ⊥⟩ A.chart (translatedTest f.a Z) ↦ h.φ) he
  exact hx.symm.trans ((congrArg (fun h : A.chart.test ⟶ Z.test ↦ testComap h z) hφ).trans hy)

private theorem annulus_cover_point (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (U : X M B) (x : spa U.test.plus) :
    ∃ (l r : ℚ) (_hl : 0 < l) (_hr : l < r) (_hs : r < D.q * l),
      ∀ A : Annulus T B, A.l = l → A.r = r →
        ∃ y : spa A.chart.test.plus, CommonRefinement (cyclic a B) (U := A.chart) (W := U) y x := by
  obtain ⟨l, r, hl, hr, hs, hx⟩ := small_band_at T hB U x
  refine ⟨l, r, hl, hr, hs, fun A hL hR ↦ ?_⟩
  obtain ⟨Z, f, hZ, _, hrange⟩ := refine_mixed T hB U hl hr
  have hx' : x ∈ Set.range (testComap f.φ) := hrange.symm ▸ hx
  obtain ⟨z, hz⟩ := hx'
  have hF : LocalChart.Factors T Z.toIntegralLocalTest (.mixed A.l A.r A.pos A.lt) := by
    cases A with
    | mk l' r' hl' hr' hs' C hC hu =>
      dsimp only at hL hR
      subst l'
      subst r'
      exact hZ
  obtain ⟨g⟩ := (A.represents Z).mp hF
  exact ⟨testComap g.φ z, Z, includeIdentity (cyclic a B) g,
    includeIdentity (cyclic a B) f, z, rfl, hz⟩


private theorem annulus_preimage_open (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (A : Annulus T B) (U : X M B) (O : Set (spa A.chart.test.plus)) (hO : IsOpen O) :
    IsOpen {x : spa U.test.plus | ∃ y ∈ O,
      CommonRefinement (cyclic a B) (U := A.chart) (W := U) y x} := by
  classical
  let Q := cyclic a B
  let I := Q.scalars
  let U' (d : I) := translatedTest d.val U
  choose Z f hZ hopen hR using fun d : I ↦ refine_mixed T hB (U' d) A.pos A.lt
  let g (d : I) : Arrow ⟨B, ⊥⟩ A.chart (Z d) := ((A.represents (Z d)).mp (hZ d)).some
  let V (d : I) : Set (spa U.test.plus) :=
    testComap (f d).φ '' (testComap (g d).φ ⁻¹' O)
  have hv (d : I) : IsOpen (V d) :=
    (hopen d).isOpenMap _ (hO.preimage (continuous_testComap (g d).φ))
  have hset : {x : spa U.test.plus | ∃ y ∈ O,
      CommonRefinement Q (U := A.chart) (W := U) y x} = ⋃ d : I, V d := by
    ext x
    constructor
    · rintro ⟨y, hy, W, h, k, w, hwy, hwx⟩
      let d : I := ⟨h.a * k.a⁻¹, Q.scalars.mul_mem h.allowed (Q.scalars.inv_mem k.allowed)⟩
      let W' := translatedTest h.a W
      let h' : Arrow ⟨B, ⊥⟩ A.chart W' := arrowAsIdentity h
      have hd : d.val * k.a = h.a := by
        change (h.a * k.a⁻¹) * k.a = h.a
        rw [mul_assoc, inv_mul_cancel, mul_one]
      let k' : Arrow ⟨B, ⊥⟩ (U' d) W' := translateArrowToIdentity k d.val h.a hd
      have hband := factors_pointBand T W' ((A.represents W').mpr ⟨h'⟩) w
      have hpt := (pointBand_arrow T k' A.l A.r w).mpr
        ((pointBand_translate_congr T W' A.l A.r w (show k'.a = 1 from rfl)).mpr
          ((pointBand_translate_one T W' A.l A.r w).mpr hband))
      have hx : testComap k'.φ w = x := hwx
      have hx' : x ∈ Set.range (testComap (f d).φ) := by
        rw [hR d]
        exact hx ▸ hpt
      obtain ⟨z, hz⟩ := hx'
      -- Compare the two maps to the annulus after amalgamating over the shifted test.
      obtain ⟨S, j, j', s, hj, hj'⟩ := arrow_point_refinement (f d) k' z w (hz.trans hwx.symm)
      obtain ⟨m, _, hm⟩ := (arrow_laws (Q := ⟨B, ⊥⟩) A.chart).2 (g d) j
      obtain ⟨n, _, hn⟩ := (arrow_laws (Q := ⟨B, ⊥⟩) A.chart).2 h' j'
      have he' : m = n := @Subsingleton.elim _ (A.unique S) _ _
      have he : (g d).φ ≫ j.φ = h'.φ ≫ j'.φ :=
        hm.symm.trans ((congrArg Arrow.φ he').trans hn)
      have hval : testComap (g d).φ z = y := calc
        _ = testComap ((g d).φ ≫ j.φ) s := by rw [testComap_comp, hj]
        _ = testComap (h'.φ ≫ j'.φ) s := by rw [he]
        _ = y := by rw [testComap_comp, hj']; exact hwy
      have hmem : testComap (g d).φ z ∈ O := hval.symm ▸ hy
      exact Set.mem_iUnion.mpr ⟨d, z, hmem, hz⟩
    · intro hx
      obtain ⟨d, z, hz, hzx⟩ := Set.mem_iUnion.mp hx
      let y := testComap (g d).φ z
      have h₁ : CommonRefinement Q (U := A.chart) (W := Z d) y z :=
        commonRefinement_arrow (includeIdentity Q (g d)) z
      have h₂ : CommonRefinement Q (U := U' d) (W := Z d) x z :=
        hzx ▸ commonRefinement_arrow (includeIdentity Q (f d)) z
      have h₃ : CommonRefinement Q (U := U' d) (W := U) x x := by
        obtain ⟨j, _, hj⟩ := (arrow_laws (Q := Q) U).1
        refine ⟨U, scalarArrow Q d.val d.property U, j, x, scalarArrow_comap Q d.val d.property U x, ?_⟩
        rw [hj, testComap_id]
      exact ⟨y, hz, commonRefinement_trans (commonRefinement_trans h₁ (commonRefinement_symm h₂)) h₃⟩
  rw [hset]
  exact isOpen_iUnion hv

private theorem make_orbit_atlas (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    Nonempty (OrbitAtlas a T B) := by
  classical
  let Q := cyclic a B
  let P := Σ U : X M B, spa U.test.plus
  let rel (x y : P) := CommonRefinement Q (U := x.1) (W := y.1) x.2 y.2
  have hR : Equivalence rel := ⟨fun x ↦ commonRefinement_refl Q x.1 x.2,
    fun h ↦ commonRefinement_symm h, fun h g ↦ commonRefinement_trans h g⟩
  let I := {p : ℚ × ℚ // 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < D.q * p.1}
  have hA (i : I) : ∃ A : Annulus T B, A.l = i.val.1 ∧ A.r = i.val.2 :=
    annulus_exists T hB _ _ i.property.1 i.property.2.1 i.property.2.2
  choose C hC₁ hC₂ using hA
  let S := Σ i : I, spa (C i).chart.test.plus
  let incl (s : S) : P := ⟨(C s.1).chart, s.2⟩
  have hc : ∀ p : P, ∃ s : S, rel (incl s) p := by
    intro p
    obtain ⟨l, r, hl, hr, hs, h⟩ := annulus_cover_point a T hB p.1 p.2
    let i : I := ⟨(l, r), hl, hr, hs⟩
    obtain ⟨y, hy⟩ := h (C i) (hC₁ i) (hC₂ i)
    exact ⟨⟨i, y⟩, hy⟩
  obtain ⟨X', π, hsurj, hπ, hcover⟩ := quotient_from_cover rel hR incl hc
  let p (U : X M B) (x : spa U.test.plus) := π ⟨U, x⟩
  let top : TopologicalSpace X' := {
    IsOpen V := ∀ U : X M B, IsOpen (p U ⁻¹' V)
    isOpen_univ U := by rw [Set.preimage_univ]; exact isOpen_univ
    isOpen_inter V W hV hW U := by rw [Set.preimage_inter]; exact (hV U).inter (hW U)
    isOpen_sUnion K hK U := by
      rw [Set.preimage_sUnion]
      exact isOpen_biUnion fun V hV ↦ hK V hV U }
  let _ : TopologicalSpace X' := top
  have hp (U : X M B) : Continuous (p U) := by
    refine continuous_def.mpr fun V hV ↦ ?_
    exact hV U
  have hrel (U W : X M B) (x : spa U.test.plus) (y : spa W.test.plus) :
      p U x = p W y ↔ CommonRefinement Q (U := U) (W := W) x y := hπ ⟨U, x⟩ ⟨W, y⟩
  refine ⟨{
    space := X'
    topology := top
    proj := fun U ↦ ⟨p U, hp U⟩
    orbit := ?_
    charts := ?_
    cover := ?_ }⟩
  · intro U W x y
    refine (hrel U W x y).trans ?_
    constructor
    · rintro ⟨Z, f, g, z, hf, hg⟩
      exact ⟨Z, f, g, z, congrArg Subtype.val hf, congrArg Subtype.val hg⟩
    · rintro ⟨Z, f, g, z, hf, hg⟩
      exact ⟨Z, f, g, z, Subtype.ext hf, Subtype.ext hg⟩
  · intro A
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    refine ⟨hp _, fun x y hxy ↦ annulus_injective a T A x y ((hrel _ _ _ _).mp hxy), ?_⟩
    intro O hO U
    have he : p U ⁻¹' (p A.chart '' O) = {x | ∃ y ∈ O,
        CommonRefinement Q (U := A.chart) (W := U) y x} := by
      ext x
      exact ⟨fun ⟨y, hy, he⟩ ↦ ⟨y, hy, (hrel _ _ _ _).mp he⟩,
        fun ⟨y, hy, he⟩ ↦ ⟨y, hy, (hrel _ _ _ _).mpr he⟩⟩
    change IsOpen (p U ⁻¹' (p A.chart '' O))
    rw [he]
    exact annulus_preimage_open a T hB A U O hO
  · intro y
    obtain ⟨q, rfl⟩ := hsurj y
    obtain ⟨s, hs⟩ := hcover q
    exact ⟨C s.1, s.2, hs⟩

end AtlasConstruction

/-- Paper: Complete IV.1.8.2, p. 398. On either generic fibre the quotient admits the annular atlas. -/
theorem orbitAtlas_nonempty (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    Nonempty (OrbitAtlas a T B) := make_orbit_atlas a T hB

section ConnectedQuotient

open AtlasTools Filter Topology

private theorem ratio_eventually_plus (S : UniformTateTest (𝓞 H)) (b c : S.carrier)
    (hb : IsTopologicallyNilpotent b) (hc : IsUnit c) :
    ∀ᶠ n : ℕ in atTop, ∃ x ∈ S.plus, b ^ n = c * x := by
  obtain ⟨u, hu⟩ := hc.exists_right_inv
  have h : Tendsto (fun n : ℕ ↦ u * b ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := u)).mul hb
  filter_upwards [h.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)] with n hn
  exact ⟨_, hn, by rw [← mul_assoc, hu, one_mul]⟩

private def enclosingBand (n : ℕ) (hn : 1 < n) : LocalChart.Band :=
  let h : (1 : ℚ) < n := by exact_mod_cast hn
  .mixed (n : ℚ)⁻¹ n (inv_pos.mpr (zero_lt_one.trans h)) ((inv_lt_one_of_one_lt₀ h).trans h)

private theorem eventually_enclosingBand
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) (U : X M B) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 1 < n, LocalChart.Factors T U.toIntegralLocalTest (enclosingBand n hn) := by
  have hπ := generic_uniformizer_unit U hB
  have hπ' := uniformizer_nilpotent U.toIntegralLocalTest
  have hτ := T.punctured U.toIntegralLocalTest
  filter_upwards [ratio_eventually_plus U.test _ _ hπ' hτ.isUnit,
    ratio_eventually_plus U.test _ _ hτ.isTopologicallyNilpotent hπ] with n h₁ h₂ hn
  have hn' := Nat.zero_lt_of_lt hn
  simp only [enclosingBand, LocalChart.Factors, Rat.inv_natCast_num_of_pos hn',
    Rat.inv_natCast_den_of_pos hn', Int.toNat_one, Rat.den_natCast, Rat.num_natCast,
    Int.toNat_natCast, pow_one]
  exact ⟨hπ, h₁, h₂⟩

private theorem common_connected_chart (T : TowerParameter D.w M)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) (U W : X M B) :
    ∃ C : X M B, ConnectedSpace (spa C.test.plus) ∧
      Nonempty (Arrow ⟨B, ⊥⟩ C U) ∧ Nonempty (Arrow ⟨B, ⊥⟩ C W) := by
  obtain ⟨n, hn, hU, hW⟩ := ((eventually_gt_atTop 1).and
    ((eventually_enclosingBand T hB U).and (eventually_enclosingBand T hB W))).exists
  have h : (1 : ℚ) < n := by exact_mod_cast hn
  obtain ⟨C, hC, he, _⟩ := mixed_chart_exists T hB (n : ℚ)⁻¹ n
    (inv_pos.mpr (zero_lt_one.trans h)) ((inv_lt_one_of_one_lt₀ h).trans h)
  exact ⟨C, hC, (he U).mp (hU hn), (he W).mp (hW hn)⟩

private theorem orbit_proj_arrow (Q : OrbitAtlas a T B) {U W : X M B}
    (f : Arrow (cyclic a B) U W) (x : spa W.test.plus) : Q.proj U (testComap f.φ x) = Q.proj W x := by
  obtain ⟨Z, j, k, z, hj, hk⟩ := commonRefinement_arrow f x
  exact (Q.orbit U W _ _).mpr ⟨Z, j, k, z, congrArg Subtype.val hj, congrArg Subtype.val hk⟩

end ConnectedQuotient

section

open AtlasTools

/-- Paper: Complete IV.1.8.2, p. 398. Connectedness of the annular quotient. -/
theorem orbit_connected (Q : OrbitAtlas a T B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) : ConnectedSpace Q.space := by
  classical
  refine connectedSpace_iff_clopen.mpr ⟨?_, fun V hV ↦ ?_⟩
  · obtain ⟨C, hC, _, _⟩ := mixed_chart_exists T hB 1 2 (by decide) (by decide)
    obtain ⟨x⟩ := hC.toNonempty
    exact ⟨Q.proj C x⟩
  · by_cases hV₀ : V = ∅
    · exact Or.inl hV₀
    right
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hV₀
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨A, x', hx'⟩ := Q.cover x
    obtain ⟨A', y', hy'⟩ := Q.cover y
    obtain ⟨C, hC, ⟨f⟩, ⟨g⟩⟩ := common_connected_chart T hB A.chart A'.chart
    have hX : Q.proj C (testComap f.φ x') = x :=
      (orbit_proj_arrow a T Q (includeIdentity (cyclic a B) f) x').trans hx'
    have hY : Q.proj C (testComap g.φ y') = y :=
      (orbit_proj_arrow a T Q (includeIdentity (cyclic a B) g) y').trans hy'
    have hcl := hV.preimage (Q.proj C).continuous
    have hmem : testComap f.φ x' ∈ Q.proj C ⁻¹' V := by rw [Set.mem_preimage, hX]; exact hx
    rcases (connectedSpace_iff_clopen.mp hC).2 _ hcl with he | he
    · exact False.elim (by rw [he] at hmem; exact hmem)
    · have hy : testComap g.φ y' ∈ Q.proj C ⁻¹' V := he.symm ▸ Set.mem_univ _
      rwa [Set.mem_preimage, hY] at hy

end

section CompactQuotient

open AtlasTools

private theorem root_value_pow (U : X M B) (x : spa U.test.plus) (j : ℕ) :
    x.val.valuation (T.root (translate D (a.localScalar ^ j) U.toIntegralLocalTest) 0) =
      x.val.valuation (T.root U.toIntegralLocalTest 0) ^ (D.q ^ j) := by
  obtain ⟨ε, he⟩ := iterated_root_multiple a T U.toIntegralLocalTest j
  have hε : x.val.valuation (ε.val : U.test.carrier) = 1 :=
    valuation_units_eq_one_of_mem_spa x.property (ε.map U.test.plus.subtype.toMonoidHom)
      ε.val.property ε⁻¹.val.property
  rw [he, map_mul, map_pow, hε, mul_one]

-- Work with the reciprocal radius, so the fundamental band is |π| ≤ |t| and |t|^q ≤ |π|.
private theorem fundamental_band (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (U : X M B) (x : spa U.test.plus) :
    ∃ n : ℤ, pointBand T (translatedTest (a.localScalar ^ n) U) 1 D.q x := by
  let v := x.val.valuation
  let π := U.toV D.w.π
  let W (n : ℤ) := translatedTest (a.localScalar ^ n) U
  let y (n : ℤ) : U.test.carrier := T.root (W n).toIntegralLocalTest 0
  have hv := (ValuationSpectrum.isContinuous_def x.val).mp
    ((mem_spa_iff U.test.plus x.val).mp x.property).1
  have hπ := uniformizer_nilpotent U.toIntegralLocalTest
  have hπ₀ : 0 < v π := pos_iff_ne_zero.mpr ((generic_uniformizer_unit U hB).map v).ne_zero
  have hy (n : ℤ) : 0 < v (y n) ∧ v (y n) < 1 := by
    have ht := T.punctured (W n).toIntegralLocalTest
    exact ⟨pos_iff_ne_zero.mpr (ht.isUnit.map v).ne_zero,
      hv.lt_one_of_isTopologicallyNilpotent ht.isTopologicallyNilpotent⟩
  have step (n : ℤ) : v (y (n + 1)) = v (y n) ^ D.q := by
    have he : W (n + 1) = translatedTest (a.localScalar ^ (1 : ℕ)) (W n) := by
      simp only [W, zpow_add_one, pow_one, ← translatedTest_mul, mul_comm]
    have hy' : y (n + 1) =
        T.root (translate D (a.localScalar ^ (1 : ℕ)) (W n).toIntegralLocalTest) 0 :=
      eq_of_heq (root_congr T (congrArg X.toIntegralLocalTest he))
    rw [hy']
    have h := root_value_pow a T (W n) x 1
    rw [pow_one D.q] at h
    exact h
  have small {b c : U.test.carrier} (hb : IsTopologicallyNilpotent b) (hc : 0 < v c) :
      ∃ m : ℕ, v b ^ m < v c := by
    have ho : IsOpen {d | v d < v c} := Valuation.isContinuous_def.mp hv c
    exact Valuation.exists_pow_lt_of_isTopologicallyNilpotent
      (ho.mem_nhds (show v 0 < v c by rwa [map_zero])) hb
  obtain ⟨n, hn⟩ := power_orbit_band D.q_spec.1 hπ₀
    (hv.lt_one_of_isTopologicallyNilpotent hπ) (fun n ↦ v (y n)) hy step
    (small hπ (hy 0).1) (small (T.punctured (W 0).toIntegralLocalTest).isTopologicallyNilpotent hπ₀)
  refine ⟨n, ?_⟩
  simp only [pointBand, map_pow, Rat.den_one, Rat.num_one, Int.toNat_one, Rat.den_natCast,
    Rat.num_natCast, Int.toNat_natCast, pow_one]
  exact hn

-- Restrict the translated test to the two inequalities and use representability
-- to lift the point to the given chart, without changing its orbit.
private theorem proj_mem_of_translated_band (Q : OrbitAtlas a T B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    {l r : ℚ} {hl : 0 < l} {hr : l < r} {C : X M B}
    (hC : ∀ W : X M B, LocalChart.Factors T W.toIntegralLocalTest (.mixed l r hl hr) ↔
      Nonempty (Arrow ⟨B, ⊥⟩ C W))
    (U : X M B) (x : spa U.test.plus) {d : Eˣ} (hd : d ∈ (cyclic a B).scalars)
    (hx : pointBand T (translatedTest d U) l r x) :
    Q.proj U x ∈ Set.range (Q.proj C) := by
  obtain ⟨Z, f, hZ, _, hR⟩ := refine_mixed T hB (translatedTest d U) hl hr
  obtain ⟨z, hz⟩ := (show x ∈ Set.range (testComap f.φ) by rw [hR]; exact hx)
  obtain ⟨g⟩ := (hC Z).mp hZ
  refine ⟨testComap g.φ z, ?_⟩
  have he := orbit_proj_arrow a T Q (includeIdentity (cyclic a B) f) z
  have hs := orbit_proj_arrow a T Q (scalarArrow (cyclic a B) d hd U) x
  have hz' := hz.trans (scalarArrow_comap (cyclic a B) d hd U x).symm
  exact (orbit_proj_arrow a T Q (includeIdentity (cyclic a B) g) z).trans
    (he.symm.trans ((congrArg (Q.proj (translatedTest d U)) hz').trans hs))

/-- Paper: Complete IV.1.8.2, p. 398. Quasi-compactness of the annular quotient. -/
theorem orbit_compact (Q : OrbitAtlas a T B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) : CompactSpace Q.space := by
  have hq : (1 : ℚ) < D.q := by exact_mod_cast D.q_spec.1
  obtain ⟨C, hC, _⟩ := mixed_chart_represents T hB 1 D.q zero_lt_one hq
  have := test_spa_compact C.test
  apply Function.Surjective.compactSpace (Q.proj C).continuous
  intro y
  obtain ⟨A, x, rfl⟩ := Q.cover y
  obtain ⟨n, hn⟩ := fundamental_band a T hB A.chart x
  exact proj_mem_of_translated_band a T Q hB hC A.chart x (Subgroup.zpow_mem_zpowers _ n) hn

end CompactQuotient

section ChartIntersections

open AtlasTools

-- Only finitely many forward translates of A can meet C. The reverse direction
-- is covered by exchanging the two charts.
private def forwardOverlap (Q : OrbitAtlas a T B) (A C : Annulus T B) : Set Q.space :=
  ⋃ j ∈ Finset.range (A.r.num.toNat * C.l.den), Q.proj A.chart ''
    {x | pointBand T (translatedTest (a.localScalar ^ j) A.chart) C.l C.r x}

private theorem forwardOverlap_compact (Q : OrbitAtlas a T B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) (A C : Annulus T B) :
    IsCompact (forwardOverlap a T Q A C) := by
  apply Finset.isCompact_biUnion
  intro j _
  obtain ⟨Z, f, _, _, hR⟩ := refine_mixed T hB
    (translatedTest (a.localScalar ^ j) A.chart) C.pos C.lt
  have := test_spa_compact Z.test
  have h := isCompact_range (continuous_testComap f.φ)
  rw [hR] at h
  exact h.image (Q.proj A.chart).continuous

private theorem forwardOverlap_subset (Q : OrbitAtlas a T B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) (A C : Annulus T B) :
    forwardOverlap a T Q A C ⊆ Set.range (Q.proj A.chart) ∩ Set.range (Q.proj C.chart) := by
  intro y hy
  obtain ⟨j, _, x, hx, rfl⟩ := Set.mem_iUnion₂.mp hy
  exact ⟨Set.mem_range_self _, proj_mem_of_translated_band a T Q hB C.represents A.chart x
    (Subgroup.npow_mem_zpowers _ j) hx⟩

private theorem forwardOverlap_bound (A C : Annulus T B)
    (x : spa A.chart.test.plus) {j : ℕ}
    (hx : pointBand T (translatedTest (a.localScalar ^ j) A.chart) C.l C.r x) :
    j < A.r.num.toNat * C.l.den := by
  let v := x.val.valuation
  let π := A.chart.toV D.w.π
  let τ := T.root A.chart.toIntegralLocalTest 0
  let τ' : A.chart.test.carrier :=
    T.root (translate D (a.localScalar ^ j) A.chart.toIntegralLocalTest) 0
  have hv := (ValuationSpectrum.isContinuous_def x.val).mp
    ((mem_spa_iff A.chart.test.plus x.val).mp x.property).1
  have ht := T.punctured A.chart.toIntegralLocalTest
  obtain ⟨idA, _⟩ := (arrow_laws (Q := ⟨B, ⊥⟩) A.chart).1
  have hA := factors_pointBand T A.chart ((A.represents _).mpr ⟨idA⟩) x
  have he : v τ' = v τ ^ (D.q ^ j) := root_value_pow a T A.chart x j
  have hL : v (π ^ C.l.den) ≤ v (τ' ^ C.l.num.toNat) := hx.1
  have hR : v (τ ^ A.r.num.toNat) ≤ v (π ^ A.r.den) := hA.2
  rw [map_pow, map_pow, he] at hL
  rw [map_pow, map_pow] at hR
  exact overlap_exponent_lt D.q_spec.1 C.pos (r := A.r)
    (pos_iff_ne_zero.mpr (ht.isUnit.map v).ne_zero)
    (hv.lt_one_of_isTopologicallyNilpotent ht.isTopologicallyNilpotent) hL hR

-- Absorb the relative scalar into A and pull back the bounds of C along
-- the resulting scalar-one arrow to the common refinement.
private theorem mem_forwardOverlap (Q : OrbitAtlas a T B) (A C : Annulus T B)
    {Z : X M B} (f : Arrow (cyclic a B) A.chart Z) (g : Arrow (cyclic a B) C.chart Z)
    (z : spa Z.test.plus) {j : ℕ} (hj : a.localScalar ^ j * f.a = g.a) :
    Q.proj A.chart (testComap f.φ z) ∈ forwardOverlap a T Q A C := by
  let W := translatedTest g.a Z
  let k := translateArrowToIdentity f (a.localScalar ^ j) g.a hj
  have hC := factors_pointBand T W ((C.represents W).mpr ⟨arrowAsIdentity g⟩) z
  have hx : pointBand T (translatedTest (a.localScalar ^ j) A.chart) C.l C.r
      (testComap f.φ z) :=
    (pointBand_arrow T k C.l C.r z).mpr
      ((pointBand_translate_one T W C.l C.r z).mpr hC)
  exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (forwardOverlap_bound a T A C _ hx),
    testComap f.φ z, hx, rfl⟩

private theorem cyclic_comparable {G : Type*} [Group G] {b u v : G}
    (hu : u ∈ Subgroup.zpowers b) (hv : v ∈ Subgroup.zpowers b) :
    (∃ j : ℕ, b ^ j * u = v) ∨ ∃ j : ℕ, b ^ j * v = u := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  rcases le_total m n with h | h
  · exact Or.inl ⟨(n - m).toNat, by rw [← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg
      (sub_nonneg.mpr h), sub_add_cancel]⟩
  · exact Or.inr ⟨(m - n).toNat, by rw [← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg
      (sub_nonneg.mpr h), sub_add_cancel]⟩

private theorem chart_inter_compact (Q : OrbitAtlas a T B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) (A C : Annulus T B) :
    IsCompact (Set.range (Q.proj A.chart) ∩ Set.range (Q.proj C.chart)) := by
  have he : Set.range (Q.proj A.chart) ∩ Set.range (Q.proj C.chart) =
      forwardOverlap a T Q A C ∪ forwardOverlap a T Q C A := by
    refine Set.Subset.antisymm ?_ (Set.union_subset (forwardOverlap_subset a T Q hB A C)
      (by rw [Set.inter_comm]; exact forwardOverlap_subset a T Q hB C A))
    rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨Z, f, g, z, hfx, hgy⟩ := (Q.orbit _ _ _ _).mp hy.symm
    have hx : testComap f.φ z = x := Subtype.ext hfx
    have hy' : testComap g.φ z = y := Subtype.ext hgy
    rcases cyclic_comparable f.allowed g.allowed with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl (hx ▸ mem_forwardOverlap a T Q A C f g z hj)
    · rw [← hy, ← hy']
      exact Or.inr (mem_forwardOverlap a T Q C A g f z hj)
  rw [he]
  exact (forwardOverlap_compact a T Q hB A C).union (forwardOverlap_compact a T Q hB C A)

/-- Paper: Complete IV.1.8.2, p. 398. Quasi-separatedness includes the higher-rank points. -/
theorem orbit_separated (Q : OrbitAtlas a T B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    QuasiSeparatedSpace Q.space := by
  exact quasiSeparated_of_test_cover (fun A : Annulus T B ↦ A.chart.test)
    (fun A ↦ Q.proj A.chart) Q.charts Q.cover (chart_inter_compact a T Q hB)

end ChartIntersections

/-- Paper: Complete IV.1.8.2, p. 398. Translation by any local unit over the same coefficients. -/
@[expose] def shift (u : D.units) (U : X M B) : X M B :=
  { U with pt := (translate D u.val U.toIntegralLocalTest).pt }

section ShiftPoint

private theorem point_congr {U W : IntegralLocalTest M D.w.w} (h : U = W) : HEq U.pt W.pt :=
  h ▸ HEq.rfl

end ShiftPoint

/-- Paper: Complete IV.1.8.2, p. 398. Unit translation commutes with the generator. -/
theorem shift_point (u : D.units) {U Z' : X M B} (f : LocalCompletion.Arrow (cyclic a B) U Z') :
    (shift u U).pt.map f.φ = (translate D f.a (shift u Z').toIntegralLocalTest).pt := by
  let W := translate D f.a Z'.toIntegralLocalTest
  have hc : f.φ.toRingHom.comp U.toV = Z'.toV := calc
    _ = f.φ.toRingHom.comp (U.coeff.comp B.ι) := congrArg f.φ.toRingHom.comp U.comm.symm
    _ = Z'.coeff.comp B.ι := (RingHom.comp_assoc _ _ _).symm.trans
      (congrArg (fun φ ↦ φ.comp B.ι) f.coeff)
    _ = _ := Z'.comm
  let h : IntegralLocalTest.Hom U.toIntegralLocalTest W := ⟨⟨f.φ, f.point⟩, hc⟩
  have hn := translate_natural D u.val h
  have hcomm : translate D u.val W = translate D f.a (shift u Z').toIntegralLocalTest := calc
    _ = translate D (u.val * f.a) Z'.toIntegralLocalTest := (translate_mul D _ _ _).symm
    _ = translate D (f.a * u.val) Z'.toIntegralLocalTest := congrArg
      (fun b ↦ translate D b Z'.toIntegralLocalTest) (mul_comm _ _)
    _ = _ := translate_mul D _ _ _
  exact hn.trans (eq_of_heq (point_congr hcomm))

/-- Paper: Complete IV.1.8.2, p. 398. Pullback on cyclic descent arrows. -/
@[expose] def shiftArrow (u : D.units) {U Z' : X M B}
    (f : LocalCompletion.Arrow (cyclic a B) U Z') :
    LocalCompletion.Arrow (cyclic a B) (shift u U) (shift u Z') :=
  ⟨f.a, f.allowed, f.φ, f.coeff, shift_point a u f⟩

/-- Paper: Complete IV.1.8.2, p. 398. Pulled-back section algebras under a unit. -/
@[expose] def shiftFamily (u : D.units) (Y : Cover M (cyclic a B)) : Family M (cyclic a B) where
  alg U := Y.alg (shift u U)
  pull f := Y.pull (shiftArrow a u f)

/-- Paper: Complete IV.1.8.2, p. 398. Unit translation preserves cyclic descent. -/
theorem shift_descent (u : D.units) (Y : Cover M (cyclic a B)) :
    (shiftFamily a u Y).Descent := by
  constructor
  · intro U W f
    exact Y.descent.cartesian (shiftArrow a u f)
  · intro U f ha hφ
    exact Y.descent.identity (shiftArrow a u f) ha hφ
  · intro U W Z' f h j ha hφ
    exact Y.descent.composition (shiftArrow a u f) (shiftArrow a u h) (shiftArrow a u j) ha hφ
  · intro U S x
    let S' : Stable (cyclic a B) (shift u U) :=
      { group := S.group
        isOpen := S.isOpen
        act := fun b ↦ shiftArrow a u (S.act b)
        scalar := S.scalar
        one := S.one
        mul := S.mul
        continuous := S.continuous }
    exact Y.descent.continuous (shift u U) S' x

/-- Paper: Complete IV.1.8.2, p. 398. Unit pullback on covers equipped with the generator. -/
@[expose] def unitPull (M : IntegralModel c) (B : Base D) (u : D.units) :
    Cover M (cyclic a B) ⥤ Cover M (cyclic a B) where
  obj Y := ⟨shiftFamily a u Y, shift_descent a u Y⟩
  map f := ⟨fun U ↦ f.app (shift u U), fun h x ↦ f.natural (shiftArrow a u h) x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete (IV.1.8.2.2), p. 398. Restriction with a single generator. -/
@[expose] def cyclicMap (a : Generator D) : Map (cyclic a (special D)) (cyclic a (integral D)) :=
  ⟨reduce D, le_rfl⟩

/-- Paper: Complete (IV.1.8.2.2) (iv:ainter), p. 398. Equivalence on
finite étale covers with their specified lift of the generator. -/
theorem ainter (M : IntegralModel c) : ((cyclicMap a).restrict M).IsEquivalence := by sorry

/-- Paper: Complete (IV.1.8.2.2), p. 398. Restriction commutes with every unit pullback. -/
theorem ainter_unit (M : IntegralModel c) (u : D.units) :
    unitPull a M (integral D) u ⋙ (cyclicMap a).restrict M =
      (cyclicMap a).restrict M ⋙ unitPull a M (special D) u := rfl

/-- Paper: Complete IV.1.8.2, p. 398. Restriction after lifting the separate discrete unit isomorphisms. -/
theorem discrete_germs (M : IntegralModel c) (D : Place g) :
    (restrict M (reduce D)).IsEquivalence := by sorry

/-- Paper: Complete IV.1.8.2, p. 398. The continuous unit version of restriction. -/
theorem continuous_germs (M : IntegralModel c) (D : Place g) :
    ((sToV D).restrict M).IsEquivalence := LocalCompletion.germs D M

/-- Paper: Complete IV.1.8.2, p. 398. Both restrictions retain the same
scalar pullback, including its action on morphisms. -/
theorem germs_square (M : IntegralModel c) (D : Place g) :
    right M (integral D) ⋙ restrict M (reduce D) =
      (sToV D).restrict M ⋙ right M (special D) := rfl

end Masullo.PartIV.Chapter1.IntermediateQuotient
