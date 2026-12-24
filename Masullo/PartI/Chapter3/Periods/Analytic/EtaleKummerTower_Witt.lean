module

public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Functor
public import TauCeti.RingTheory.DeltaRing.WittVector
import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Witt_Imports

/-!
# A_inf and the positive coordinate generators

Complete I.3.5.3.1, p. 102, and BMS Theorem 9.4(iii), p. 70.
We use the root system in Cyclo. Mathlib's PreTilt uses the nonzero
special fibre convention, so we state the Witt results on nonzero charts.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EtaleKummerTower

open Ideal KummerTorus TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Witt

variable {p : ℕ} [Fact p.Prime] {A R T : Type} [CommRing A] [CommRing R] [CommRing T]
  [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : T)]

/-- Functoriality on integral period rings. -/
def periodMap (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : R)]
    (f : A →+* R) : WittVector p (PreTilt A p) →+* WittVector p (PreTilt R p) :=
  WittVector.map (PreTilt.map p f)

theorem periodMap_id (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Fact ¬IsUnit (p : A)] :
    periodMap p (RingHom.id A) = RingHom.id _ := by
  rw [periodMap, PreTilt.map_id, WittVector.map_id]

theorem periodMap_comp (f : R →+* T) (g : A →+* R) :
    periodMap p (f.comp g) = (periodMap p f).comp (periodMap p g) := by
  rw [periodMap, periodMap, periodMap, PreTilt.map_comp, WittVector.map_comp]

theorem periodMap_teich (f : A →+* R) (a : PreTilt A p) :
    periodMap p f (WittVector.teichmuller p a) =
      WittVector.teichmuller p (PreTilt.map p f a) := by
  rw [periodMap, WittVector.map_teichmuller]

end Witt

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "A" n:max => Torus(q, O, stage q d n)
local notation "B" => Torus(q, O, lattice q d)
local notation "S" n:max => Stage(q, c, d, g, n)
local notation "U" => Limit(q, c, d, g)

local notation "Γ" => gamma q d O
local notation "jB" => toric q (limitMap c d) g

/-- The j-th positive generator, specified at every finite level. -/
def direction (j : Fin d) : Γ :=
  ⟨fun n i => if i = j then root c.ε c.roots.1 n else 1, by
    intro n i
    by_cases h : i = j
    · simp only [h, ite_true]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, root_val, root_val]
      exact PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow c.ε n
    · simp [h]⟩

theorem direction_apply (j i : Fin d) (n : ℕ) :
    (direction c d j).val n i = if i = j then root c.ε c.roots.1 n else 1 := by rfl

/-- The n-th compatible root of a coordinate on the chart. -/
def coordinate (i : Fin d) (n : ℕ) : U := (jB) (u q d O i n)

theorem coordinate_pow (i : Fin d) (n : ℕ) :
    coordinate c d g i (n+1) ^ q = coordinate c d g i n := by
  rw [coordinate, ← map_pow, u_pow, coordinate]

theorem coordinate_zero (i : Fin d) :
    coordinate c d g i 0 = functions q (limitMap c d) g
      (g (algebraMap (MvPolynomial (Fin d) ℤ) _ (MvPolynomial.X i))) := by
  rw [← (chart q (limitMap c d) g).comm, coordinate, u_def]
  exact congrArg (jB) (congrArg (toLimit q d O 0) (fromLaurent_X q d O i).symm)

theorem onLimit_coordinate (t : Γ) (i : Fin d) (n : ℕ) :
    onLimit c d g t (coordinate c d g i n) =
      (jB) (algebraMap O B (t.val n i).val.val) * coordinate c d g i n := by
  rw [coordinate, onLimit_toric, action_u, map_mul]

theorem limitNonunit [Nontrivial U] : Fact ¬IsUnit (q : U) :=
  ⟨IsAdicComplete.not_isUnit_of_mem (I := span {(q : U)}) (mem_span_singleton_self _)⟩

attribute [local instance] KummerTorus.nonunit

variable [hn : Fact (¬ IsUnit (p.val : ChartRing p.val (limitMap c d) g))]

local notation "W" => WittVector q (PreTilt U q)
local notation "W₀" => WittVector q (PreTilt O q)

/-- The tilt coordinate on the framed chart, pulled back from the torus. -/
def tilted (i : Fin d) : PreTilt U q := PreTilt.map q (jB) (flat d q O i)

theorem coeff_tilted (i : Fin d) (n : ℕ) :
    PreTilt.coeff n (tilted c d g i) = Ideal.Quotient.mk _ (coordinate c d g i n) := by
  rw [tilted, PreTilt.coeff_map, coeff_flat, ModP.map_mk, coordinate]

def teich (i : Fin d) : W := WittVector.teichmuller q (tilted c d g i)

/-- Coefficient map from A_inf of the period base. -/
def scalars : W₀ →+* W := periodMap q ((jB).comp (algebraMap O B))

/-- Action on A_inf of the completed chart. -/
def wittAction (t : Γ) : W →+* W := periodMap q (onLimit c d g t).toAlgHom.toRingHom

theorem wittAction_one : wittAction c d g 1 = RingHom.id W := by
  rw [wittAction, map_one]
  exact periodMap_id q U

theorem wittAction_mul (t t' : Γ) :
    wittAction c d g (t*t') = (wittAction c d g t).comp (wittAction c d g t') := by
  rw [wittAction, map_mul, wittAction, wittAction, ← periodMap_comp]
  rfl

theorem wittAction_scalars (t : Γ) (a : W₀) :
    wittAction c d g t (scalars c d g a) = scalars c d g a := by
  have h : (onLimit c d g t).toAlgHom.toRingHom.comp ((jB).comp (algebraMap O B)) =
      (jB).comp (algebraMap O B) := by
    apply RingHom.ext
    intro x
    change onLimit c d g t ((jB) (algebraMap O B x)) = (jB) (algebraMap O B x)
    rw [onLimit_toric, AlgEquiv.commutes]
  rw [wittAction, scalars, ← RingHom.comp_apply, ← periodMap_comp, h]

/-- The action bundled over A_inf, for the q-Jackson complex. -/
def linearAction (t : Γ) :
    letI := (scalars c d g).toAlgebra
    W →ₐ[W₀] W :=
  letI := (scalars c d g).toAlgebra
  { wittAction c d g t with commutes' := wittAction_scalars c d g t }

private theorem tilted_action (i j : Fin d) :
    PreTilt.map q (onLimit c d g (direction c d j)).toAlgHom.toRingHom (tilted c d g i) =
      if i = j then PreTilt.map q ((jB).comp (algebraMap O B)) c.ε * tilted c d g i
      else tilted c d g i := by
  apply PreTilt.ext
  intro n
  rw [PreTilt.coeff_map, coeff_tilted, ModP.map_mk]
  change Ideal.Quotient.mk _ (onLimit c d g (direction c d j) (coordinate c d g i n)) = _
  rw [onLimit_coordinate, direction_apply]
  split
  · rw [map_mul, map_mul, PreTilt.coeff_map, coeff_tilted, PreTilt.coeff_eq_mk_untilt_iterate,
      ModP.map_mk, root_val, RingHom.comp_apply]
  · rw [coeff_tilted]
    simp only [Subgroup.coe_one, Units.val_one, map_one, one_mul]

/-- Paper: BMS Theorem 9.4(iii), p. 70. The j-th generator multiplies its
own coordinate by [ε] and fixes the others. -/
theorem coordinates (i j : Fin d) :
    wittAction c d g (direction c d j) (teich c d g i) =
      if i = j then scalars c d g (WittVector.teichmuller q c.ε) * teich c d g i
      else teich c d g i := by
  rw [wittAction, teich, periodMap_teich, tilted_action, scalars, periodMap_teich]
  split
  · rw [map_mul]
  · rfl

section Teichmuller

/-- The coordinate lifts reduce under θ to the chosen units. -/
theorem theta_teich (i : Fin d) :
    WittVector.fontaineTheta U q (teich c d g i) = coordinate c d g i 0 := by
  have e : tilted c d g i =
      PreTilt.ofRoots (coordinate c d g i) (coordinate_pow c d g i) := by
    apply PreTilt.ext
    intro n
    rw [coeff_tilted, PreTilt.coeff_ofRoots]
  rw [teich, WittVector.fontaineTheta_teichmuller, e, PreTilt.untilt_ofRoots]

theorem delta_teich (i : Fin d) :
    DeltaRing.delta q (teich c d g i) = 0 := by
  apply (WittVector.isRegular_natCast (p := q)).left
  change (q : W) * DeltaRing.delta q (teich c d g i) = (q : W) * 0
  rw [mul_zero, ← add_right_inj ((teich c d g i) ^ q), add_zero,
    ← DeltaRing.frobenius_apply, frobenius_wittVector, teich,
    WittVector.frobenius_teichmuller]

theorem wittAction_delta (t : Γ) : DeltaRing.IsDeltaMap q (wittAction c d g t) :=
  isDeltaMap_wittVector _

theorem linearAction_apply (t : Γ) (a : W) :
    letI := (scalars c d g).toAlgebra
    linearAction c d g t a = wittAction c d g t a := by rfl

end Teichmuller

section Natural

variable {R' : Type} [CommRing R'] {g' : Laurent(d) →+* R'}
  [hn' : Fact (¬ IsUnit (p.val : ChartRing p.val (limitMap c d) g'))] (v : R →+* R')

theorem wittAction_natural (h : v.comp g = g') (t : Γ) :
    (periodMap q (mapChart q (limitMap c d) v h)).comp (wittAction c d g t) =
      (wittAction c d g' t).comp (periodMap q (mapChart q (limitMap c d) v h)) := by
  rw [wittAction, wittAction, ← periodMap_comp, ← periodMap_comp, mapChart_action]

theorem teich_natural (h : v.comp g = g') (i : Fin d) :
    periodMap q (mapChart q (limitMap c d) v h) (teich c d g i) = teich c d g' i := by
  have e : (mapChart q (limitMap c d) v h).comp (jB) = toric q (limitMap c d) g' :=
    RingHom.ext (mapChart_toric q _ _ h)
  rw [teich, periodMap_teich, teich, tilted, tilted, ← RingHom.comp_apply,
    ← PreTilt.map_comp, e]

end Natural

end Masullo.Foundations.PrismaticSite.EtaleKummerTower
