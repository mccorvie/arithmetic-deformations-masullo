module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTower_Principal
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Descent

/-!
# The Kummer tower of a fixed frame on principal formal opens

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14, pp. 77–80; BS Theorem 17.2,
pp. 117–119. Fix a chart `g : ℤ[T₁^±, …, T_d^±] ⟶ R`, for example the torus coordinates of a very
small frame, and put `S = 𝒪_C ⊗ R`. For an arbitrary `f : S` we restrict the finite levels and the
completed limit of the Kummer tower of `g` to the principal formal open `D(f)`. This is done by
base change along `S ⟶ S[1/f]` followed by `p`-completion. The element `f` is not assumed to
descend to `R` and no new coordinates are chosen on `D(f)`.

* `LocalStage`, `LocalLimit` are the localized rings and `localStageSquare`, `localLimitSquare`
  describe them as completed base changes.
* `localStageReduction` and `localLimitReduction` compute the reductions modulo `pᵏ`.
* `localStep`, `localInto`, `localStageAction` and `localLimitAction` are the transition maps and
  the Kummer actions.
* `localApprox`, `local_into_dvd` and `localLift` describe `LocalLimit` as the completed colimit.
* `local_empty` treats the empty open.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "S₀" => 𝒪[Cyclo.C c] ⊗[ℤ] R
local notation "A" n:max => Torus(q, O, stage q d n)
local notation "X" n:max => Stage(q, c, d, g, n)
local notation "U" => Limit(q, c, d, g)
local notation "μ" n:max => (Fin d → rootsOfUnity (q ^ n) O)
local notation "Γ" => gamma q d O

section Base

/-- The structure map from the integral model to level zero of the tower. -/
def groundMap : S₀ →+* X 0 :=
  (groundEquiv c d g).symm.toRingHom.comp (algebraMap S₀ PComp(q, S₀))

/-- The structure map from the integral model to a finite level of the tower. -/
@[expose] def stageMapS (n : ℕ) : S₀ →+* X n :=
  (step c d g (Nat.zero_le n)).comp (groundMap c d g)

/-- The structure map from the integral model to the completed limit of the tower. -/
@[expose] def limitMapS : S₀ →+* U := (intoLimit c d g 0).comp (groundMap c d g)

theorem groundEquiv_groundMap (x : S₀) :
    groundEquiv c d g (groundMap c d g x) = algebraMap S₀ PComp(q, S₀) x :=
  (groundEquiv c d g).apply_symm_apply _

theorem groundMap_tmul (a : O) (r : R) : groundMap c d g (a ⊗ₜ[ℤ] r) =
    toric q _ _ (algebraMap O (A 0) a) * functions q _ _ r := by
  apply (groundEquiv c d g).injective
  rw [map_mul, groundEquiv_coeff, groundEquiv_function, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact (groundEquiv c d g).apply_symm_apply _

theorem stageMapS_tmul (n : ℕ) (a : O) (r : R) : stageMapS c d g n (a ⊗ₜ[ℤ] r) =
    toric q _ _ (algebraMap O (A n) a) * functions q _ _ r := by
  rw [stageMapS, RingHom.comp_apply, groundMap_tmul, map_mul, step_toric, step_functions,
    AlgHom.commutes]

theorem limitMapS_tmul (a : O) (r : R) : limitMapS c d g (a ⊗ₜ[ℤ] r) =
    toric q _ _ (algebraMap O Torus(q, O, lattice q d) a) * functions q _ _ r := by
  rw [limitMapS, RingHom.comp_apply, groundMap_tmul, map_mul, intoLimit_toric,
    intoLimit_functions, AlgHom.commutes]

theorem step_stageMapS {m n : ℕ} (h : m ≤ n) :
    (step c d g h).comp (stageMapS c d g m) = stageMapS c d g n := by
  rw [stageMapS, ← RingHom.comp_assoc, step_comp, stageMapS]

theorem intoLimit_stageMapS (n : ℕ) :
    (intoLimit c d g n).comp (stageMapS c d g n) = limitMapS c d g := by
  rw [stageMapS, ← RingHom.comp_assoc, intoLimit_step, limitMapS]

theorem atStage_stageMapS (n : ℕ) (t : μ n) (x : S₀) :
    atStage c d g n t (stageMapS c d g n x) = stageMapS c d g n x :=
  atStage_base c d g n t (groundMap c d g x)

theorem onLimit_limitMapS (t : Γ) (x : S₀) :
    onLimit c d g t (limitMapS c d g x) = limitMapS c d g x :=
  onLimit_base c d g t (groundMap c d g x)

/-- The Kummer actions on the finite levels are compatible with the transition maps. -/
theorem atStage_step (t : Γ) {m n : ℕ} (h : m ≤ n) (x : X m) :
    atStage c d g n (t.val n) (step c d g h x) = step c d g h (atStage c d g m (t.val m) x) := by
  suffices e : (atStage c d g n (t.val n)).toAlgHom.toRingHom.comp (step c d g h) =
      (step c d g h).comp (atStage c d g m (t.val m)).toAlgHom.toRingHom from DFunLike.congr_fun e x
  apply (stageSquare c d g m).ext
  · intro a
    change atStage c d g n (t.val n) ((step c d g h).comp (step c d g (Nat.zero_le m)) a) =
      step c d g h (atStage c d g m (t.val m) (step c d g (Nat.zero_le m) a))
    rw [step_comp, atStage_base, atStage_base, ← step_comp c d g (Nat.zero_le m) h,
      RingHom.comp_apply]
  · intro a
    change atStage c d g n (t.val n) (step c d g h (toric q _ _ a)) =
      step c d g h (atStage c d g m (t.val m) (toric q _ _ a))
    rw [step_toric, atStage_toric, atStage_toric, step_toric, finiteAction_transition]

end Base

section Rings

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] R)

/-- The restriction to `D(f)` of the finite level `n` of the Kummer tower. -/
@[expose] def LocalStage (n : ℕ) : Type := AwayRing q (stageMapS c d g n f)

instance localStageCommRing (n : ℕ) : CommRing (LocalStage c d g f n) :=
  inferInstanceAs (CommRing (AwayRing q (stageMapS c d g n f)))

instance localStageComplete (n : ℕ) :
    IsAdicComplete (span {(q : LocalStage c d g f n)}) (LocalStage c d g f n) :=
  awayRingComplete q (stageMapS c d g n f)

/-- The restriction to `D(f)` of the completed limit of the Kummer tower. -/
@[expose] def LocalLimit : Type := AwayRing q (limitMapS c d g f)

instance localLimitCommRing : CommRing (LocalLimit c d g f) :=
  inferInstanceAs (CommRing (AwayRing q (limitMapS c d g f)))

instance localLimitComplete :
    IsAdicComplete (span {(q : LocalLimit c d g f)}) (LocalLimit c d g f) :=
  awayRingComplete q (limitMapS c d g f)

/-- Restriction to `D(f)` on a finite level. -/
@[expose] def toLocalStage (n : ℕ) : X n →+* LocalStage c d g f n := toAway q (stageMapS c d g n f)

/-- Restriction to `D(f)` on the completed limit. -/
@[expose] def toLocalLimit : U →+* LocalLimit c d g f := toAway q (limitMapS c d g f)

/-- Paper: BMS Proposition 9.14, pp. 77–80. The localized finite level is the completed base change
of the level along `S ⟶ S[1/f]`. -/
theorem localStageSquare (n : ℕ) : Square q (stageMapS c d g n) (toAway q f)
    (toLocalStage c d g f n) (awayChange (stageMapS c d g n) (toAway_unit q _)) :=
  awaySquare (stageMapS c d g n) f

/-- Paper: BMS Proposition 9.14, pp. 77–80. The localized limit is the completed base change of the
limit along `S ⟶ S[1/f]`. -/
theorem localLimitSquare : Square q (limitMapS c d g) (toAway q f)
    (toLocalLimit c d g f) (awayChange (limitMapS c d g) (toAway_unit q _)) :=
  awaySquare (limitMapS c d g) f

/-- Paper: BMS Proposition 9.14, pp. 77–80. Modulo `pᵏ` the localized finite level is the
localization of the reduction of the level at the image of `f`. -/
def localStageReduction (n k : ℕ) : ModK(q, k, LocalStage c d g f n) ≃+*
    Localization.Away (Ideal.Quotient.mk (span {(q : X n) ^ k}) (stageMapS c d g n f)) :=
  awayReduction (stageMapS c d g n f) k

theorem localStageReduction_apply (n k : ℕ) (x : X n) :
    localStageReduction c d g f n k (Ideal.Quotient.mk _ (toLocalStage c d g f n x)) =
      algebraMap ModK(q, k, X n) _ (Ideal.Quotient.mk _ x) :=
  awayReduction_apply _ k x

/-- Paper: BMS Proposition 9.14, pp. 77–80. Modulo `pᵏ` the localized limit is the localization of
the reduction of the limit at the image of `f`. -/
def localLimitReduction (k : ℕ) : ModK(q, k, LocalLimit c d g f) ≃+*
    Localization.Away (Ideal.Quotient.mk (span {(q : U) ^ k}) (limitMapS c d g f)) :=
  awayReduction (limitMapS c d g f) k

theorem localLimitReduction_apply (k : ℕ) (x : U) :
    localLimitReduction c d g f k (Ideal.Quotient.mk _ (toLocalLimit c d g f x)) =
      algebraMap ModK(q, k, U) _ (Ideal.Quotient.mk _ x) :=
  awayReduction_apply _ k x

/-- The tower over the empty open is zero. This includes `f = 0` and every `f` which is nilpotent
modulo `p`. -/
theorem local_empty (N : ℕ) (h : (q : S₀) ∣ f ^ N) :
    (∀ n, Subsingleton (LocalStage c d g f n)) ∧ Subsingleton (LocalLimit c d g f) := by
  constructor
  · intro n
    refine away_subsingleton N ?_
    simpa only [map_natCast, map_pow] using map_dvd (stageMapS c d g n) h
  · refine away_subsingleton N ?_
    simpa only [map_natCast, map_pow] using map_dvd (limitMapS c d g) h

theorem local_zero : (∀ n, Subsingleton (LocalStage c d g (0 : S₀) n)) ∧
    Subsingleton (LocalLimit c d g (0 : S₀)) :=
  local_empty c d g 0 1 (by rw [pow_one]; exact dvd_zero _)

/-- If `f` is a unit, restriction to `D(f)` changes nothing. -/
theorem local_unit (h : IsUnit f) :
    (∀ n, Function.Bijective (toLocalStage c d g f n)) ∧
      Function.Bijective (toLocalLimit c d g f) :=
  ⟨fun n => toAway_bijective (h.map (stageMapS c d g n)), toAway_bijective (h.map (limitMapS c d g))⟩

end Rings

section Transitions

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] R) {m n k : ℕ}

theorem step_image (h : m ≤ n) :
    step c d g h (stageMapS c d g m f) = stageMapS c d g n f :=
  DFunLike.congr_fun (step_stageMapS c d g h) f

theorem intoLimit_image (n : ℕ) :
    intoLimit c d g n (stageMapS c d g n f) = limitMapS c d g f :=
  DFunLike.congr_fun (intoLimit_stageMapS c d g n) f

/-- The transition maps of the localized tower. -/
@[expose] def localStep (h : m ≤ n) : LocalStage c d g f m →+* LocalStage c d g f n :=
  awayChange (step c d g h) (toAway_map_unit (step_image c d g f h))

/-- The map of a localized level to the localized limit. -/
@[expose] def localInto (n : ℕ) : LocalStage c d g f n →+* LocalLimit c d g f :=
  awayChange (intoLimit c d g n) (toAway_map_unit (intoLimit_image c d g f n))

theorem localStep_apply (h : m ≤ n) (x : X m) :
    localStep c d g f h (toLocalStage c d g f m x) = toLocalStage c d g f n (step c d g h x) :=
  awayChange_apply _ _ x

theorem localInto_apply (n : ℕ) (x : X n) :
    localInto c d g f n (toLocalStage c d g f n x) = toLocalLimit c d g f (intoLimit c d g n x) :=
  awayChange_apply _ _ x

/-- A map from a localized level to a complete ring is determined on the level itself. -/
theorem localStage_ext {T : Type} [CommRing T] [IsAdicComplete (span {(q : T)}) T]
    {u v : LocalStage c d g f n →+* T}
    (h : ∀ x, u (toLocalStage c d g f n x) = v (toLocalStage c d g f n x)) : u = v := away_ext h

/-- A map from the localized limit to a complete ring is determined on the limit itself. -/
theorem localLimit_ext {T : Type} [CommRing T] [IsAdicComplete (span {(q : T)}) T]
    {u v : LocalLimit c d g f →+* T}
    (h : ∀ x, u (toLocalLimit c d g f x) = v (toLocalLimit c d g f x)) : u = v := away_ext h

theorem localStep_id (n : ℕ) : localStep c d g f (le_refl n) = RingHom.id _ :=
  localStage_ext c d g f fun x => by rw [localStep_apply, step_id]; rfl

theorem localStep_comp (h : m ≤ n) (i : n ≤ k) :
    (localStep c d g f i).comp (localStep c d g f h) = localStep c d g f (h.trans i) :=
  localStage_ext c d g f fun x => by
    rw [RingHom.comp_apply, localStep_apply, localStep_apply, localStep_apply]
    exact congrArg (toLocalStage c d g f k) (DFunLike.congr_fun (step_comp c d g h i) x)

theorem localInto_step (h : m ≤ n) :
    (localInto c d g f n).comp (localStep c d g f h) = localInto c d g f m :=
  localStage_ext c d g f fun x => by
    rw [RingHom.comp_apply, localStep_apply, localInto_apply, localInto_apply]
    exact congrArg (toLocalLimit c d g f) (DFunLike.congr_fun (intoLimit_step c d g h) x)

/-- Paper: BMS Proposition 9.14, pp. 77–80. The reductions modulo `pᵏ` of the localized levels are
compatible with the transition maps. -/
theorem localStageReduction_step (h : m ≤ n) (k : ℕ) (x : ModK(q, k, LocalStage c d g f m)) :
    localStageReduction c d g f n k (modMap q k (localStep c d g f h) x) =
      reducedMap (step c d g h) (step_image c d g f h) k (localStageReduction c d g f m k x) :=
  awayReduction_change _ _ k x

theorem localLimitReduction_into (n k : ℕ) (x : ModK(q, k, LocalStage c d g f n)) :
    localLimitReduction c d g f k (modMap q k (localInto c d g f n) x) =
      reducedMap (intoLimit c d g n) (intoLimit_image c d g f n) k
        (localStageReduction c d g f n k x) :=
  awayReduction_change _ _ k x

end Transitions

section Action

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] R)

/-- The Kummer action on a localized finite level. -/
def localStageAction (n : ℕ) : μ n →* (LocalStage c d g f n ≃ₐ[ℤ] LocalStage c d g f n) :=
  localizedAction (atStage c d g n) fun t => atStage_stageMapS c d g n t f

/-- The Kummer action on the localized limit. -/
def localLimitAction : Γ →* (LocalLimit c d g f ≃ₐ[ℤ] LocalLimit c d g f) :=
  localizedAction (onLimit c d g) fun t => onLimit_limitMapS c d g t f

theorem localStageAction_apply (n : ℕ) (t : μ n) (x : X n) :
    localStageAction c d g f n t (toLocalStage c d g f n x) =
      toLocalStage c d g f n (atStage c d g n t x) := localizedAction_apply _ _ t x

theorem localLimitAction_apply (t : Γ) (x : U) :
    localLimitAction c d g f t (toLocalLimit c d g f x) =
      toLocalLimit c d g f (onLimit c d g t x) := localizedAction_apply _ _ t x

theorem localStageAction_eq (n : ℕ) (t : μ n) :
    (localStageAction c d g f n t).toAlgHom.toRingHom =
      awayChange (atStage c d g n t).toAlgHom.toRingHom
        (toAway_map_unit (atStage_stageMapS c d g n t f)) := localizedAction_eq _ _ t

theorem localLimitAction_eq (t : Γ) : (localLimitAction c d g f t).toAlgHom.toRingHom =
    awayChange (onLimit c d g t).toAlgHom.toRingHom
      (toAway_map_unit (onLimit_limitMapS c d g t f)) := localizedAction_eq _ _ t

/-- The Kummer actions commute with the transition maps of the localized tower. -/
theorem localStageAction_step (t : Γ) {m n : ℕ} (h : m ≤ n) (x : LocalStage c d g f m) :
    localStageAction c d g f n (t.val n) (localStep c d g f h x) =
      localStep c d g f h (localStageAction c d g f m (t.val m) x) := by
  suffices e : (localStageAction c d g f n (t.val n)).toAlgHom.toRingHom.comp
      (localStep c d g f h) = (localStep c d g f h).comp
        (localStageAction c d g f m (t.val m)).toAlgHom.toRingHom from DFunLike.congr_fun e x
  refine localStage_ext c d g f fun y => ?_
  change localStageAction c d g f n (t.val n) (localStep c d g f h _) =
    localStep c d g f h (localStageAction c d g f m (t.val m) _)
  rw [localStep_apply, localStageAction_apply, localStageAction_apply, localStep_apply,
    atStage_step]

/-- The Kummer action on the localized limit restricts to the actions on the finite levels. -/
theorem localLimitAction_into (t : Γ) (n : ℕ) (x : LocalStage c d g f n) :
    localLimitAction c d g f t (localInto c d g f n x) =
      localInto c d g f n (localStageAction c d g f n (t.val n) x) := by
  suffices e : (localLimitAction c d g f t).toAlgHom.toRingHom.comp (localInto c d g f n) =
      (localInto c d g f n).comp (localStageAction c d g f n (t.val n)).toAlgHom.toRingHom from
    DFunLike.congr_fun e x
  refine localStage_ext c d g f fun y => ?_
  change localLimitAction c d g f t (localInto c d g f n _) =
    localInto c d g f n (localStageAction c d g f n (t.val n) _)
  rw [localInto_apply, localLimitAction_apply, localStageAction_apply, localInto_apply,
    onLimit_stage]

/-- Paper: BMS Proposition 9.14, pp. 77–80. The identification of the reduction modulo `pᵏ` of a
localized level is equivariant for the Kummer action. -/
theorem localStageReduction_action (n k : ℕ) (t : μ n) (x : ModK(q, k, LocalStage c d g f n)) :
    localStageReduction c d g f n k
        (modMap q k (localStageAction c d g f n t).toAlgHom.toRingHom x) =
      reducedMap (atStage c d g n t).toAlgHom.toRingHom (atStage_stageMapS c d g n t f) k
        (localStageReduction c d g f n k x) :=
  awayReduction_action (atStage c d g n) (fun t => atStage_stageMapS c d g n t f) k t x

theorem localLimitReduction_action (k : ℕ) (t : Γ) (x : ModK(q, k, LocalLimit c d g f)) :
    localLimitReduction c d g f k
        (modMap q k (localLimitAction c d g f t).toAlgHom.toRingHom x) =
      reducedMap (onLimit c d g t).toAlgHom.toRingHom (onLimit_limitMapS c d g t f) k
        (localLimitReduction c d g f k x) :=
  awayReduction_action (onLimit c d g) (fun t => onLimit_limitMapS c d g t f) k t x

/-- The scalars from `S` are fixed by the Kummer action. -/
theorem localLimitAction_base (t : Γ) (x : S₀) :
    localLimitAction c d g f t (toLocalLimit c d g f (limitMapS c d g x)) =
      toLocalLimit c d g f (limitMapS c d g x) := by
  rw [localLimitAction_apply, onLimit_limitMapS]

end Action

section Colimit

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] R)

theorem localStage_unit (n : ℕ) : IsUnit (toLocalStage c d g f n (stageMapS c d g n f)) :=
  toAway_unit q _

/-- Elements of a localized level are fractions modulo `pᵏ`. -/
theorem localStage_fraction (n k : ℕ) (x : LocalStage c d g f n) : ∃ (N : ℕ) (a : X n),
    (q : LocalStage c d g f n) ^ k ∣
      x * toLocalStage c d g f n (stageMapS c d g n f) ^ N - toLocalStage c d g f n a :=
  away_fraction (p := q) (stageMapS c d g n f) k x

/-- Elements of the localized limit are fractions modulo `pᵏ`. -/
theorem localLimit_fraction (k : ℕ) (x : LocalLimit c d g f) : ∃ (N : ℕ) (a : U),
    (q : LocalLimit c d g f) ^ k ∣
      x * toLocalLimit c d g f (limitMapS c d g f) ^ N - toLocalLimit c d g f a :=
  away_fraction (p := q) (limitMapS c d g f) k x

/-- Paper: BMS Proposition 9.14, pp. 77–80. Every element of the localized limit is approximated
modulo `pᵏ` by an element of a localized finite level. -/
theorem localApprox (k : ℕ) (x : LocalLimit c d g f) :
    ∃ n y, (q : LocalLimit c d g f) ^ k ∣ x - localInto c d g f n y := by
  obtain ⟨N, a, ha⟩ := localLimit_fraction c d g f k x
  obtain ⟨n, b, hb⟩ := EnlargedKummer.frameApprox c d g k a
  obtain ⟨v, hv⟩ := (localStage_unit c d g f n).exists_right_inv
  have hv' : toLocalLimit c d g f (limitMapS c d g f) * localInto c d g f n v = 1 := by
    have e := congrArg (localInto c d g f n) hv
    rw [map_mul, map_one] at e
    rwa [localInto_apply, intoLimit_image] at e
  refine ⟨n, toLocalStage c d g f n b * v ^ N, ?_⟩
  have hb' := map_dvd (toLocalLimit c d g f) hb
  rw [map_pow, map_natCast, map_sub] at hb'
  have h := dvd_mul_of_dvd_left (dvd_add ha hb') (localInto c d g f n v ^ N)
  refine h.trans (dvd_of_eq ?_)
  rw [map_mul, map_pow, localInto_apply]
  have hN : toLocalLimit c d g f (limitMapS c d g f) ^ N * localInto c d g f n v ^ N = 1 := by
    rw [← mul_pow, hv', one_pow]
  linear_combination x * hN

/-- The localized levels inject into the localized limit modulo every power of `p`. -/
theorem local_into_dvd (hg : g.Etale) (n k : ℕ) (x : LocalStage c d g f n)
    (h : (q : LocalLimit c d g f) ^ k ∣ localInto c d g f n x) :
    (q : LocalStage c d g f n) ^ k ∣ x := by
  obtain ⟨N, a, ha⟩ := localStage_fraction c d g f n k x
  have ha' := map_dvd (localInto c d g f n) ha
  rw [map_pow, map_natCast, map_sub, map_mul] at ha'
  have h₁ := dvd_sub (dvd_mul_of_dvd_left h
    (localInto c d g f n (toLocalStage c d g f n (stageMapS c d g n f) ^ N))) ha'
  rw [sub_sub_cancel] at h₁
  have h₂ : (q : AwayRing q (limitMapS c d g f)) ^ k ∣
      toAway q (limitMapS c d g f) (intoLimit c d g n a) :=
    h₁.trans (dvd_of_eq (localInto_apply c d g f n a))
  obtain ⟨M, hM⟩ := (toAway_dvd_iff _ k _).mp h₂
  rw [← intoLimit_image c d g f n, ← map_pow, ← map_mul] at hM
  have h₃ : (q : LocalStage c d g f n) ^ k ∣ toLocalStage c d g f n a :=
    (toAway_dvd_iff (p := q) (stageMapS c d g n f) k a).mpr ⟨M, EnlargedKummer.into_dvd c d g hg n k _ hM⟩
  have h₄ := dvd_add ha h₃
  rw [sub_add_cancel] at h₄
  exact ((localStage_unit c d g f n).pow N).dvd_mul_right.mp h₄

/-- Paper: BMS Proposition 9.14, pp. 77–80. Modulo `pᵏ` the localized limit is the increasing
union of the localized finite levels. -/
theorem local_reduction_union (hg : g.Etale) (k : ℕ) :
    (∀ n, Function.Injective (modMap q k (localInto c d g f n))) ∧
      ∀ x, ∃ n y, modMap q k (localInto c d g f n) y = x := by
  constructor
  · intro n
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [modMap_apply, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (mem_span_singleton.mpr (local_into_dvd c d g f hg n k x hx))
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨n, y, h⟩ := localApprox c d g f k x
    exact ⟨n, Ideal.Quotient.mk _ y, (modMap_apply _ _ _ _).trans
      (Ideal.Quotient.eq.mpr (mem_span_singleton.mpr h)).symm⟩

theorem localLimit_stage_ext {T : Type} [CommRing T] [IsAdicComplete (span {(q : T)}) T]
    {u v : LocalLimit c d g f →+* T}
    (h : ∀ n x, u (localInto c d g f n x) = v (localInto c d g f n x)) : u = v := by
  refine localLimit_ext c d g f fun x => DFunLike.congr_fun (EnlargedKummer.frame_ext c d g
    (u := u.comp (toLocalLimit c d g f)) (v := v.comp (toLocalLimit c d g f)) fun n y => ?_) x
  rw [RingHom.comp_apply, RingHom.comp_apply, ← localInto_apply, h]

/-- Paper: BMS Proposition 9.14, pp. 77–80. The localized limit is the `p`-completed colimit of the
localized finite levels. -/
theorem localLift (hg : g.Etale) {T : Type} [CommRing T] [IsAdicComplete (span {(q : T)}) T]
    (v : ∀ n, LocalStage c d g f n →+* T)
    (hv : ∀ m n (h : m ≤ n), (v n).comp (localStep c d g f h) = v m) :
    ∃! w : LocalLimit c d g f →+* T, ∀ n, w.comp (localInto c d g f n) = v n := by
  obtain ⟨w, hw⟩ := EnlargedKummer.lift_stages q (fun n => LocalStage c d g f n)
    (fun _ _ h => localStep c d g f h) (localInto c d g f)
    (fun _ _ h x => DFunLike.congr_fun (localInto_step c d g f h) x)
    (fun y => by simpa only [pow_one] using localApprox c d g f 1 y)
    (local_into_dvd c d g f hg) v (fun m n h x => DFunLike.congr_fun (hv m n h) x)
  refine ⟨w, fun n => RingHom.ext (hw n), fun w' h => ?_⟩
  exact localLimit_stage_ext c d g f fun n x => (DFunLike.congr_fun (h n) x).trans (hw n x).symm

end Colimit

section Regular

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] R)

theorem localStage_regular (hg : g.Etale) (n : ℕ) :
    (q : LocalStage c d g f n) ∈ (LocalStage c d g f n)⁰ :=
  away_regular _ (stageRegular c d g hg n)

theorem localLimit_regular (hg : g.Etale) : (q : LocalLimit c d g f) ∈ (LocalLimit c d g f)⁰ :=
  away_regular _ (limitRegular c d g hg)

/-- Paper: BS Theorem 17.2, p. 118; BMS Proposition 9.14, pp. 77–80. The localized limit is an
integral perfectoid ring, for every `f` in `𝒪_C ⊗ R`. -/
theorem localLimit_perfectoid (hg : g.Etale) : IsIntegralPerfectoid q (LocalLimit c d g f) := by
  have : IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨a, h⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (q : O) hp.out.pos
  have := integral c d g hg
  exact away_perfectoid _ (limitRegular c d g hg)
    (toric q (limitMap c d) g (algebraMap O Torus(q, O, lattice q d) a))
    (by rw [← map_pow, ← map_pow, h, map_natCast, map_natCast])

end Regular

section Torsor

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] R) (n : ℕ)

/-- Over `D(f)` level `n` is the completed base change of level zero along the transition map of
the torus. -/
theorem localBaseSquare :
    Square q ((toLocalStage c d g f 0).comp (toric q (stageMap c d 0) g))
      (transition q d O (Nat.zero_le n)).toRingHom (localStep c d g f (Nat.zero_le n))
      ((toLocalStage c d g f n).comp (toric q (stageMap c d n) g)) :=
  square_away (stageSquare c d g n) (stageMapS c d g 0 f)
    (step_image c d g f (Nat.zero_le n))

/-- Over `D(f)` level `n` is obtained from level zero by the transition map of the torus, before
any further completion. -/
theorem localFiniteSquare :
    Square 0 ((toLocalStage c d g f 0).comp (toric q (stageMap c d 0) g))
      (transition q d O (Nat.zero_le n)).toRingHom (localStep c d g f (Nat.zero_le n))
      ((toLocalStage c d g f n).comp (toric q (stageMap c d n) g)) := by
  let := ((toLocalStage c d g f 0).comp (toric q (stageMap c d 0) g)).toAlgebra
  let := baseAlgebra q d n O
  have hf := cycloFiniteFree c d n
  have := hf.1
  have := hf.2.1
  refine Square.finite q (A 0) (LocalStage c d g f 0) (A n) ?_
  exact localBaseSquare c d g f n

theorem localStageAction_localStep (t : μ n) (x : LocalStage c d g f 0) :
    localStageAction c d g f n t (localStep c d g f (Nat.zero_le n) x) =
      localStep c d g f (Nat.zero_le n) x := by
  suffices e : (localStageAction c d g f n t).toAlgHom.toRingHom.comp
      (localStep c d g f (Nat.zero_le n)) = localStep c d g f (Nat.zero_le n) from
    DFunLike.congr_fun e x
  refine localStage_ext c d g f fun y => ?_
  change localStageAction c d g f n t (localStep c d g f (Nat.zero_le n) _) = _
  rw [localStep_apply, localStageAction_apply, atStage_base]

/-- Paper: BS Theorem 17.2, p. 118. After inverting `p` the localized level `n` is a finite étale
torsor over the localized level zero, for the Kummer action. -/
theorem localTorsor :
    letI : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    letI := awayAlgebra q (GenericRing q (LocalStage c d g f 0))
      (GenericRing q (LocalStage c d g f n)) (localStep c d g f (Nat.zero_le n))
    letI := awayAction q (GenericRing q (LocalStage c d g f n)) (localStageAction c d g f n)
    letI := awayComm q (GenericRing q (LocalStage c d g f 0))
      (GenericRing q (LocalStage c d g f n)) (localStep c d g f (Nat.zero_le n))
      (localStageAction c d g f n) (localStageAction_localStep c d g f n)
    TauCeti.Algebra.IsFiniteEtaleTorsor (μ n) (GenericRing q (LocalStage c d g f 0))
      (GenericRing q (LocalStage c d g f n)) := by
  let : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  refine (localFiniteSquare c d g f n).torsor q (finiteAction q n) (localStageAction c d g f n)
    (fixes_base q d n) (localStageAction_localStep c d g f n) (fun t a => ?_) (cycloTorsor c d n)
  rw [RingHom.comp_apply, localStageAction_apply, atStage_toric, RingHom.comp_apply]

end Torsor

end Masullo.Foundations.PrismaticSite.LocalizedTower
