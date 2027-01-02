module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedWeights_Residue

/-!
# The integral summand over a principal formal open

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §9.2 and Lemma 9.6, pp. 70–72. Let
`f` be a function in `𝒪_C ⊗ R`, which does not need to come from `R`, and let `x` be a lift of `f`
to the framed period algebra `M`. The integral summand over `D(f)` is the `(p, ξ)`-completion
`LiftAway I x` of `M[1/x]`.

* `summandResidue` is its reduction modulo `(p, ξ)`, which is the localized level zero modulo `p`.
* `summandToWitt` is the map to the Witt vectors of the localized tilt. It extends the map given by
  the Teichmüller coordinates.
* `summandRestrict` is the restriction to a smaller principal open, for any choice of lifts.
  `summandChange` is the canonical isomorphism for two lifts, or for two functions with the same
  principal open.
* `summandGamma` is the action of a topological generator of the Kummer group. By
  `summandGamma_mod` it is trivial modulo `μ`. Before reduction modulo `μ` it scales a coordinate,
  see `summandGamma_coord`, so it need not be trivial.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open Ideal KummerTorus EtaleKummerTower TauCeti LocalizedTower AOmega
open AOmega.FormalLeg EnlargedKummer Masullo.ADI.Scholze
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic localWittAlgebra

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "Q" => WittVector.teichmuller q (Cyclo.ε c)
local notation "μ" => Q - 1
local notation "I" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "B" => W₀ ⊗[ℤ] R
local notation "M" => AdicCompletion (Ideal.map (algebraMap W₀ B) I) B
local notation "X" i:max => FrameLift.functionsIn I R (VerySmallFrame.x F (MvPolynomial.X i))
local notation "d" => VerySmallFrame.d F
local notation "g" => VerySmallFrame.torus F
local notation "T" => Completed c (coeff c F) (frameUnits c F)
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)
local notation "𝕎" f:max => WittVector q (SpecialTilt q (LocalLimit c d g f))
local notation "N" => LiftAway I
local notation "ι" => toLiftAway I

variable {f f' f'' : 𝒪[Cyclo.C c] ⊗[ℤ] R} [PeriodPair c]
  {x x' x'' : AdicCompletion (Ideal.map (algebraMap (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p))
    (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p) ⊗[ℤ] R))
      (Ideal.span {((p : ℕ) : WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p)), Cyclo.ξ c}))
    (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p) ⊗[ℤ] R)}

theorem summand_complete (x : M) : IsAdicComplete I (N x) := liftAway_complete x (frameIdeal_fg c)

section Residue

private theorem residueUnit (h : IsLift c F x f) :
    IsUnit ((modMap q 1 (toLocalStage c d g f 0)).comp (frameResidue c F) x) := by
  rw [RingHom.comp_apply, h, modMap_apply]
  exact (localStage_unit c d g f 0).map _

private theorem residueIdeal : Ideal.map (((modMap q 1 (toLocalStage c d g f 0)).comp
    (frameResidue c F)).comp (algebraMap W₀ M)) I ≤ ⊥ := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, Ideal.mem_bot, RingHom.comp_apply, RingHom.comp_apply,
    (frameResidue_kernel c F _).mpr, map_zero]
  rw [Ideal.smul_top_eq_map]
  exact Ideal.mem_map_of_mem _ ha

/-- Paper: BMS §9.2, pp. 70–72. The reduction of the integral summand modulo
`(p, ξ)`, with values in the localized level zero modulo `p`. -/
def summandResidue (h : IsLift c F x f) : N x →+* ModK(q, 1, LocalStage c d g f 0) :=
  liftAwayDesc (J := ⊥) _ (residueUnit c F h) (residueIdeal c F)

theorem summandResidue_apply (h : IsLift c F x f) (y : M) : summandResidue c F h (ι x y) =
    modMap q 1 (toLocalStage c d g f 0) (frameResidue c F y) :=
  liftAwayDesc_apply (J := ⊥) _ (residueUnit c F h) (residueIdeal c F) y

private theorem stageFraction (h : IsLift c F x f) (z : ModK(q, 1, LocalStage c d g f 0)) :
    ∃ (n : ℕ) (a : ModK(q, 1, Stage(q, c, d, g, 0))),
      z * modMap q 1 (toLocalStage c d g f 0) (frameResidue c F x) ^ n =
        modMap q 1 (toLocalStage c d g f 0) a := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨n, a, ha⟩ := localStage_fraction c d g f 0 1 z
  refine ⟨n, Ideal.Quotient.mk _ a, ?_⟩
  rw [h, modMap_apply, modMap_apply, ← map_pow, ← map_mul]
  exact Ideal.Quotient.eq.mpr (mem_span_singleton.mpr ha)

private theorem stageZero (h : IsLift c F x f) (a : ModK(q, 1, Stage(q, c, d, g, 0)))
    (ha : modMap q 1 (toLocalStage c d g f 0) a = 0) :
    ∃ n : ℕ, frameResidue c F x ^ n * a = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [modMap_apply, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at ha
  obtain ⟨n, hn⟩ := (toAway_dvd_iff (p := q) (stageMapS c d g 0 f) 1 a).mp ha
  refine ⟨n, ?_⟩
  rw [h, ← map_pow, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr hn)

theorem summandResidue_surjective (h : IsLift c F x f) :
    Function.Surjective (summandResidue c F h) :=
  residue_surjective (frameResidue_surjective c F) (stageFraction c F h)
    (summandResidue_apply c F h)

theorem summandResidue_zero (h : IsLift c F x f) (y : N x)
    (hy : y ∈ I • (⊤ : Submodule W₀ (N x))) : summandResidue c F h y = 0 := by
  rw [Ideal.smul_top_eq_map] at hy
  refine (Ideal.map_le_iff_le_comap (K := RingHom.ker (summandResidue c F h))).mpr ?_ hy
  intro a ha
  rw [Ideal.mem_comap, RingHom.mem_ker, ← AlgHom.commutes (ι x), summandResidue_apply,
    (frameResidue_kernel c F _).mpr, map_zero]
  rw [Ideal.smul_top_eq_map]
  exact Ideal.mem_map_of_mem _ ha

/-- Paper: BMS §9.2, pp. 70–72. The reduction of the integral summand modulo
`(p, ξ)` is exactly the localized level zero modulo `p`. -/
theorem summandResidue_kernel (h : IsLift c F x f) (y : N x) :
    summandResidue c F h y = 0 ↔ y ∈ I • (⊤ : Submodule W₀ (N x)) :=
  residue_kernel (frameIdeal_fg c) (fun y => (frameResidue_kernel c F y).mp) (stageZero c F h)
    (summandResidue_zero c F h) (summandResidue_apply c F h) y

/-- An element of the integral summand is a unit if its reduction is a unit. -/
theorem summand_unit (h : IsLift c F x f) {y : N x} (hy : IsUnit (summandResidue c F h y)) :
    IsUnit y := by
  have := summand_complete c x
  exact unit_of_residue («I» := I) (summandResidue c F h) (summandResidue_surjective c F h)
    (fun y => (summandResidue_kernel c F h y).mp) hy

end Residue

section Restriction

/-- A lift of `f` becomes invertible over every principal open contained in `D(f)`. -/
theorem summandRestrict_unit (h : IsLift c F x f) (h' : IsLift c F x' f')
    (i : principalOpen ψ f' ≤ principalOpen ψ f) : IsUnit (ι x' x) := by
  apply summand_unit c F h'
  rw [summandResidue_apply, h, modMap_apply]
  exact (away_unit_of_le c (stageMapS c d g 0) i).map _

/-- Paper: BMS §9.2, pp. 70–72. Restriction of the integral summand to a smaller
principal open. It is the only map over the framed period algebra, for given lifts. -/
def summandRestrict (h : IsLift c F x f) (h' : IsLift c F x' f')
    (i : principalOpen ψ f' ≤ principalOpen ψ f) : N x →ₐ[W₀] N x' :=
  letI := summand_complete c x'
  liftAwayDescAlg («I» := I) (ι x') (summandRestrict_unit c F h h' i)

theorem summandRestrict_apply (h : IsLift c F x f) (h' : IsLift c F x' f')
    (i : principalOpen ψ f' ≤ principalOpen ψ f) (y : M) :
    summandRestrict c F h h' i (ι x y) = ι x' y :=
  letI := summand_complete c x'
  liftAwayDescAlg_apply («I» := I) (ι x') (summandRestrict_unit c F h h' i) y

/-- Maps from the integral summand to complete algebras are determined on the framed period
algebra. -/
theorem summand_ext {C : Type} [CommRing C] [Algebra W₀ C] [IsAdicComplete I C]
    {u v : N x →ₐ[W₀] C} (h : ∀ y, u (ι x y) = v (ι x y)) : u = v :=
  liftAway_algHom_ext (frameIdeal_fg c) h

theorem summandRestrict_id (h h' : IsLift c F x f) (i : principalOpen ψ f ≤ principalOpen ψ f) :
    summandRestrict c F h h' i = AlgHom.id W₀ (N x) := by
  have := summand_complete c x
  exact summand_ext c fun y => summandRestrict_apply c F h h' i y

theorem summandRestrict_comp (h : IsLift c F x f) (h' : IsLift c F x' f')
    (h'' : IsLift c F x'' f'') (i : principalOpen ψ f' ≤ principalOpen ψ f)
    (i' : principalOpen ψ f'' ≤ principalOpen ψ f') :
    (summandRestrict c F h' h'' i').comp (summandRestrict c F h h' i) =
      summandRestrict c F h h'' (i'.trans i) := by
  have := summand_complete c x''
  exact summand_ext c fun y => by
    rw [AlgHom.comp_apply, summandRestrict_apply, summandRestrict_apply, summandRestrict_apply]

/-- Paper: BMS §9.2, pp. 70–72. The integral summand does not depend on the lift, and
only on the principal open. The isomorphism is the identity on the framed period algebra. -/
def summandChange (h : IsLift c F x f) (h' : IsLift c F x' f')
    (i : principalOpen ψ f = principalOpen ψ f') : N x ≃ₐ[W₀] N x' :=
  AlgEquiv.ofAlgHom (summandRestrict c F h h' i.ge) (summandRestrict c F h' h i.le)
    ((summandRestrict_comp c F h' h h' i.le i.ge).trans (summandRestrict_id c F h' h' _))
    ((summandRestrict_comp c F h h' h i.ge i.le).trans (summandRestrict_id c F h h _))

theorem summandChange_apply (h : IsLift c F x f) (h' : IsLift c F x' f')
    (i : principalOpen ψ f = principalOpen ψ f') (y : N x) :
    summandChange c F h h' i y = summandRestrict c F h h' i.ge y := by rfl

/-- The reduction of the integral summand commutes with restriction. -/
theorem summandRestrict_residue (h : IsLift c F x f) (h' : IsLift c F x' f')
    (i : principalOpen ψ f' ≤ principalOpen ψ f) (y : N x) :
    summandResidue c F h' (summandRestrict c F h h' i y) =
      modMap q 1 (stageRestrict c d g i 0) (summandResidue c F h y) := by
  suffices e : (summandResidue c F h').comp (summandRestrict c F h h' i).toRingHom =
      (modMap q 1 (stageRestrict c d g i 0)).comp (summandResidue c F h) from
    DFunLike.congr_fun e y
  refine liftAway_ext (J := ⊥) (frameIdeal_fg c) ?_ fun y => ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change summandResidue c F h' (summandRestrict c F h h' i (algebraMap W₀ (N x) a)) = 0
    rw [AlgHom.commutes, summandResidue_kernel, Ideal.smul_top_eq_map]
    exact Ideal.mem_map_of_mem _ ha
  · change summandResidue c F h' (summandRestrict c F h h' i (ι x y)) =
      modMap q 1 (stageRestrict c d g i 0) (summandResidue c F h (ι x y))
    rw [summandRestrict_apply, summandResidue_apply, summandResidue_apply]
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (frameResidue c F y)
    rw [← hz, modMap_apply, modMap_apply, modMap_apply, stageRestrict_apply]

end Restriction

section Action

private theorem gammaUnit (h : IsLift c F x f) (i : Fin F.d) :
    IsUnit ((ι x).comp (frameGamma c F i) x) := by
  apply summand_unit c F h
  rw [AlgHom.comp_apply, summandResidue_apply]
  obtain ⟨y, hy⟩ := frameGamma_mod c F i x
  have hz : frameResidue c F (frameGamma c F i x - x) = 0 := by
    rw [frameResidue_kernel, hy]
    exact Submodule.smul_mem_smul (frameMu c) Submodule.mem_top
  rw [map_sub, sub_eq_zero] at hz
  rw [hz]
  exact residueUnit c F h

/-- Paper: BMS §9.2, pp. 70–72. The action of the topological generator `γᵢ` of the
Kummer group on the integral summand. -/
def summandGamma (h : IsLift c F x f) (i : Fin F.d) : N x →ₐ[W₀] N x :=
  letI := summand_complete c x
  liftAwayDescAlg («I» := I) ((ι x).comp (frameGamma c F i)) (gammaUnit c F h i)

theorem summandGamma_apply (h : IsLift c F x f) (i : Fin F.d) (y : M) :
    summandGamma c F h i (ι x y) = ι x (frameGamma c F i y) :=
  letI := summand_complete c x
  liftAwayDescAlg_apply («I» := I) ((ι x).comp (frameGamma c F i)) (gammaUnit c F h i) y

/-- The action scales the coordinate with index `i` by `[ε]` and fixes the other coordinates. So it
need not be trivial before reduction modulo `μ`. -/
theorem summandGamma_coord (h : IsLift c F x f) (i k : Fin F.d) :
    summandGamma c F h i (ι x (X k)) =
      if k = i then algebraMap W₀ (N x) Q * ι x (X k) else ι x (X k) := by
  rw [summandGamma_apply, frameGamma_coord]
  split
  · rw [map_mul, AlgHom.commutes]
  · rfl

/-- Paper: BMS §9.2, pp. 70–72. The Kummer action on the integral summand over every
principal open is trivial modulo `μ`. -/
theorem summandGamma_mod (h : IsLift c F x f) (i : Fin F.d) (y : N x) :
    ∃ z, summandGamma c F h i y - y = (μ) • z := by
  have := summand_complete c x
  refine liftAway_congr (frameIdeal_fg c) (μ) (summandGamma c F h i) (AlgHom.id W₀ (N x)) ?_ y
  intro y
  obtain ⟨z, hz⟩ := frameGamma_mod c F i y
  exact ⟨ι x z, by rw [summandGamma_apply, AlgHom.id_apply, ← map_sub, hz, map_smul]⟩

theorem summandGamma_commute (h : IsLift c F x f) (i k : Fin F.d) :
    Function.Commute (summandGamma c F h i) (summandGamma c F h k) := by
  have := summand_complete c x
  refine DFunLike.congr_fun (show (summandGamma c F h i).comp (summandGamma c F h k) =
    (summandGamma c F h k).comp (summandGamma c F h i) from summand_ext c fun y => ?_)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, summandGamma_apply, summandGamma_apply,
    summandGamma_apply, summandGamma_apply, frameGamma_commute c F i k y]

/-- The action commutes with restriction, in particular with a change of the lift. -/
theorem summandRestrict_gamma (h : IsLift c F x f) (h' : IsLift c F x' f')
    (i : principalOpen ψ f' ≤ principalOpen ψ f) (k : Fin F.d) (y : N x) :
    summandRestrict c F h h' i (summandGamma c F h k y) =
      summandGamma c F h' k (summandRestrict c F h h' i y) := by
  have := summand_complete c x'
  refine DFunLike.congr_fun (show (summandRestrict c F h h' i).comp (summandGamma c F h k) =
    (summandGamma c F h' k).comp (summandRestrict c F h h' i) from summand_ext c fun y => ?_) y
  rw [AlgHom.comp_apply, AlgHom.comp_apply, summandGamma_apply, summandRestrict_apply,
    summandRestrict_apply, summandGamma_apply]

end Action

section Witt

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

/-- Paper: BMS §9.2, pp. 70–72. The map from the integral summand over `D(f)` to the
Witt vectors of the tilt of the localized Kummer limit. -/
def summandToWitt (h : IsLift c F x f) : N x →ₐ[W₀] 𝕎 f :=
  letI := localWitt_complete c F f
  liftAwayDescAlg («I» := I) (frameLocalWitt c F f) (frameLocalWitt_unit c F f h)

/-- Paper: BMS §9.2, pp. 70–72. The map extends the map given by the Teichmüller
coordinates on the framed period algebra. -/
theorem summandToWitt_apply (h : IsLift c F x f) (y : M) :
    summandToWitt c F h (ι x y) = frameLocalWitt c F f y :=
  letI := localWitt_complete c F f
  liftAwayDescAlg_apply («I» := I) (frameLocalWitt c F f) (frameLocalWitt_unit c F f h) y

/-- The coordinates go to the restrictions of their Teichmüller lifts. -/
theorem summandToWitt_coord (h : IsLift c F x f) (i : Fin F.d) :
    summandToWitt c F h (ι x (X i)) =
      frameLocalize c F f (towerTeich c (coeff c F) (frameUnits c F) i) := by
  rw [summandToWitt_apply, frameLocalWitt_coord]

/-- Paper: BMS §9.2, pp. 70–72. Modulo `(p, ξ)` the map from the integral summand to
the Witt vectors is the map from the localized level zero to the localized limit, modulo `p`. -/
theorem summandToWitt_residue (h : IsLift c F x f) (y : N x) :
    specialResidue q (LocalLimit c d g f) (summandToWitt c F h y) =
      firstPower (LocalLimit c d g f)
        (modMap q 1 (localInto c d g f 0) (summandResidue c F h y)) := by
  suffices e : (specialResidue q (LocalLimit c d g f)).comp (summandToWitt c F h).toRingHom =
      (firstPower (p := p) (LocalLimit c d g f)).toRingHom.comp
        ((modMap q 1 (localInto c d g f 0)).comp (summandResidue c F h)) from
    DFunLike.congr_fun e y
  refine liftAway_ext (J := ⊥) (frameIdeal_fg c) ?_ fun y => ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change specialResidue q (LocalLimit c d g f) (summandToWitt c F h (algebraMap W₀ (N x) a)) = 0
    rw [AlgHom.commutes, localWitt_kernel, Ideal.smul_top_eq_map]
    exact Ideal.mem_map_of_mem _ ha
  · change specialResidue q (LocalLimit c d g f) (summandToWitt c F h (ι x y)) =
      firstPower (LocalLimit c d g f)
        (modMap q 1 (localInto c d g f 0) (summandResidue c F h (ι x y)))
    rw [summandToWitt_apply, summandResidue_apply, frameLocalWitt_residue]

variable (f) in
/-- The Kummer action on the Witt vectors of the tilt of the localized limit. -/
@[expose] def localWittAction (t : gamma q F.d O) : 𝕎 f →+* 𝕎 f :=
  WittVector.map (tiltMap q (localLimitAction c d g f t).toAlgHom.toRingHom)

/-- Restriction of the Witt vectors of the localized tilt to a smaller principal open. -/
@[expose] def localWittRestrict (i : principalOpen ψ f' ≤ principalOpen ψ f) : 𝕎 f →+* 𝕎 f' :=
  WittVector.map (tiltMap q (limitRestrict c d g i))

omit [PeriodPair c] [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))] in
theorem localWittAction_scalar (t : gamma q F.d O) (a : W₀) :
    localWittAction c F f t (localScalars c F f a) = localScalars c F f a := by
  rw [localWittAction, localScalars, specialMap_comp]
  refine DFunLike.congr_fun (congrArg (specialMap q) (RingHom.ext fun y => ?_)) a
  exact localLimitAction_base c d g f t (ψ y)

omit [PeriodPair c] [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))] in
theorem localWittRestrict_scalar (i : principalOpen ψ f' ≤ principalOpen ψ f) (a : W₀) :
    localWittRestrict c F i (localScalars c F f a) = localScalars c F f' a := by
  rw [localWittRestrict, localScalars, specialMap_comp]
  refine DFunLike.congr_fun (congrArg (specialMap q) (RingHom.ext fun y => ?_)) a
  exact limitRestrict_apply c d g i _

omit [PeriodPair c] in
theorem frameLocalize_action (t : gamma q F.d O) (y : WittVector q (PreTilt T q)) :
    localWittAction c F f t (frameLocalize c F f y) =
      frameLocalize c F f (wittAction c (coeff c F) (frameUnits c F) t y) := by
  rw [localWittAction, frameLocalize, specialMap_comp, wittAction_period, specialMap_period]
  refine DFunLike.congr_fun (congrArg (specialMap q) (RingHom.ext fun z => ?_)) y
  obtain ⟨z, rfl⟩ := (frameNormalization c F).surjective z
  change localLimitAction c d g f t (frameRestrict c F f (frameNormalization c F z)) =
    frameRestrict c F f (completedAction c (coeff c F) (frameUnits c F) t
      (frameNormalization c F z))
  rw [frameRestrict_apply, localLimitAction_apply, frameNormalization_apply,
    frameComparison_action, ← frameNormalization_apply, frameRestrict_apply]

omit [PeriodPair c] in
theorem frameLocalize_restrict (i : principalOpen ψ f' ≤ principalOpen ψ f)
    (y : WittVector q (PreTilt T q)) :
    localWittRestrict c F i (frameLocalize c F f y) = frameLocalize c F f' y := by
  rw [localWittRestrict, frameLocalize, specialMap_comp]
  exact DFunLike.congr_fun (congrArg (specialMap q)
    (RingHom.ext fun z => limitRestrict_apply c d g i _)) y

/-- Paper: BMS §9.2, pp. 70–72. The map from the integral summand to the Witt vectors
of the localized tilt is equivariant for the Kummer action. -/
theorem summandToWitt_action (h : IsLift c F x f) (i : Fin F.d) (y : N x) :
    localWittAction c F f (direction c F.d i) (summandToWitt c F h y) =
      summandToWitt c F h (summandGamma c F h i y) := by
  let a : 𝕎 f →ₐ[W₀] 𝕎 f := { localWittAction c F f (direction c F.d i) with
    commutes' := localWittAction_scalar c F (direction c F.d i) }
  have := localWitt_complete c F f
  refine DFunLike.congr_fun (show a.comp (summandToWitt c F h) =
    (summandToWitt c F h).comp (summandGamma c F h i) from summand_ext c fun y => ?_) y
  change localWittAction c F f (direction c F.d i) (summandToWitt c F h (ι x y)) =
    summandToWitt c F h (summandGamma c F h i (ι x y))
  rw [summandToWitt_apply, summandGamma_apply, summandToWitt_apply, frameLocalWitt_apply,
    frameLocalize_action, frameLocalWitt_apply, frameToWitt_action]

/-- Paper: BMS §9.2, pp. 70–72. The map from the integral summand to the Witt vectors
of the localized tilt commutes with restriction, for any choice of lifts. -/
theorem summandToWitt_restrict (h : IsLift c F x f) (h' : IsLift c F x' f')
    (i : principalOpen ψ f' ≤ principalOpen ψ f) (y : N x) :
    localWittRestrict c F i (summandToWitt c F h y) =
      summandToWitt c F h' (summandRestrict c F h h' i y) := by
  let a : 𝕎 f →ₐ[W₀] 𝕎 f' := { localWittRestrict c F i with
    commutes' := localWittRestrict_scalar c F i }
  have := localWitt_complete c F f'
  refine DFunLike.congr_fun (show a.comp (summandToWitt c F h) =
    (summandToWitt c F h').comp (summandRestrict c F h h' i) from summand_ext c fun y => ?_) y
  change localWittRestrict c F i (summandToWitt c F h (ι x y)) =
    summandToWitt c F h' (summandRestrict c F h h' i (ι x y))
  rw [summandToWitt_apply, summandRestrict_apply, summandToWitt_apply, frameLocalWitt_apply,
    frameLocalize_restrict, frameLocalWitt_apply]

end Witt

end Masullo.Foundations.PrismaticSite.LocalizedWeights
