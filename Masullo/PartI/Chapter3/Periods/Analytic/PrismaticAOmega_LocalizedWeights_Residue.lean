module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedWeights_Ring
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedWeights_Witt
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedWeights_Fibre
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Expansion

import TauCeti.RingTheory.Huber.ValuedField
import TauCeti.RingTheory.Perfectoid.IsAlgClosed

/-!
# The framed period algebra and the Witt vectors of the localized tilt

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §9.2, pp. 70–72. Let `F` be a
very small frame on `R` and let `M` be the `(p, ξ)`-completion of `𝔸_inf ⊗ R`, the framed period
algebra. For `f` in `𝒪_C ⊗ R` we write `𝕎 f` for the Witt vectors of the tilt of the localized
Kummer limit over `D(f)`. The element `f` does not need to come from `R`.

* `frameResidue` is the reduction of `M` modulo `(p, ξ)`, with values in level zero modulo `p`.
* `IsLift x f` says that `x` in `M` lifts `f` modulo `(p, ξ)`. Lifts exist by `exists_lift`, and
  the exact lifts along `θ` are among them by `isLift_scalar`, `isLift_functions`, `isLift_add`
  and `isLift_mul`.
* `frameLocalWitt` is the map from `M` to `𝕎 f` given by the Teichmüller coordinates, and
  `frameLocalWitt_residue` computes its reduction.
* `localWitt_kernel`, `localWitt_complete` and `localWitt_relation` are the properties of the
  ideal `(p, ξ)` in `𝕎 f`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid LocalizedTower AOmega
open AOmega.FormalLeg EnlargedKummer Masullo.ADI.Scholze
open scoped TensorProduct NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "I" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "B" => W₀ ⊗[ℤ] R
local notation "M" => AdicCompletion (Ideal.map (algebraMap W₀ B) I) B
local notation "j" => FrameLift.functionsIn I R
local notation "X" i:max => FrameLift.functionsIn I R (VerySmallFrame.x F (MvPolynomial.X i))
local notation "d" => VerySmallFrame.d F
local notation "g" => VerySmallFrame.torus F
local notation "T" => Completed c (coeff c F) (frameUnits c F)
local notation "W" => WittVector q (PreTilt T q)
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)
local notation "θ₀" => WittVector.fontaineTheta O q
local notation "𝕎" f:max => WittVector q (SpecialTilt q (LocalLimit c d g f))

section Reduction

variable [PeriodPair c]

private theorem reduction_exists :
    ∃ r : M →+* ModK(q, 1, Stage(q, c, d, g, 0)), Function.Surjective r ∧
      (∀ x, r x = 0 ↔ x ∈ I • (⊤ : Submodule W₀ M)) ∧
      (∀ a, r (algebraMap W₀ M a) = Ideal.Quotient.mk _
        (toric q (stageMap c d 0) g (algebraMap O _ (θ₀ a)))) ∧
      ∀ x, r (j x) = Ideal.Quotient.mk _ (functions q (stageMap c d 0) g x) :=
  FrameLift.modelReduction q c.ξ θ₀ (PeriodPair.onto (c := c)) (PeriodPair.kernel (c := c))
    ((toric q (stageMap c d 0) g).comp (algebraMap O _)) (functions q (stageMap c d 0) g)
    (zeroSquare c d g) (frameIdeal_fg c)

/-- Paper: BMS §9. The reduction of the framed period algebra modulo `(p, ξ)`. -/
def frameResidue : M →+* ModK(q, 1, Stage(q, c, d, g, 0)) := (reduction_exists c F).choose

theorem frameResidue_surjective : Function.Surjective (frameResidue c F) :=
  (reduction_exists c F).choose_spec.1

theorem frameResidue_kernel (x : M) :
    frameResidue c F x = 0 ↔ x ∈ I • (⊤ : Submodule W₀ M) :=
  (reduction_exists c F).choose_spec.2.1 x

theorem frameResidue_scalar (a : W₀) : frameResidue c F (algebraMap W₀ M a) =
    Ideal.Quotient.mk _ (stageMapS c d g 0 (ψ (θ₀ a))) := by
  have h : ψ (θ₀ a) = θ₀ a ⊗ₜ[ℤ] (1 : R) := rfl
  rw [h, stageMapS_tmul, map_one, mul_one]
  exact (reduction_exists c F).choose_spec.2.2.1 a

theorem frameResidue_functions (x : R) : frameResidue c F (j x) =
    Ideal.Quotient.mk _ (stageMapS c d g 0 ((1 : O) ⊗ₜ[ℤ] x)) := by
  rw [stageMapS_tmul, map_one, map_one, one_mul]
  exact (reduction_exists c F).choose_spec.2.2.2 x

/-- Paper: BMS §9.2, pp. 70–72. The element `x` of the framed period algebra lifts
the function `f` in `𝒪_C ⊗ R`, modulo `(p, ξ)`. -/
@[expose] def IsLift (x : M) (f : 𝒪[Cyclo.C c] ⊗[ℤ] R) : Prop :=
  frameResidue c F x = Ideal.Quotient.mk _ (stageMapS c d g 0 f)

/-- Every function in `𝒪_C ⊗ R` has a lift to the framed period algebra. -/
theorem exists_lift (f : 𝒪[Cyclo.C c] ⊗[ℤ] R) : ∃ x, IsLift c F x f :=
  frameResidue_surjective c F _

/-- A constant of `𝔸_inf(𝒪_C)` lifts its image under `θ`. -/
theorem isLift_scalar (a : W₀) : IsLift c F (algebraMap W₀ M a) (ψ (θ₀ a)) :=
  frameResidue_scalar c F a

/-- The image of a function in `R` lifts this function. -/
theorem isLift_functions (x : R) : IsLift c F (j x) ((1 : O) ⊗ₜ[ℤ] x) :=
  frameResidue_functions c F x

theorem isLift_add {x x' : M} {f f' : 𝒪[Cyclo.C c] ⊗[ℤ] R} (h : IsLift c F x f)
    (h' : IsLift c F x' f') : IsLift c F (x + x') (f + f') := by
  rw [IsLift] at h h' ⊢
  rw [map_add, h, h', map_add, map_add]

theorem isLift_one : IsLift c F 1 1 := by
  rw [IsLift, map_one, map_one, map_one]

theorem isLift_mul {x x' : M} {f f' : 𝒪[Cyclo.C c] ⊗[ℤ] R} (h : IsLift c F x f)
    (h' : IsLift c F x' f') : IsLift c F (x * x') (f * f') := by
  rw [IsLift] at h h' ⊢
  rw [map_mul, h, h', map_mul, map_mul]

end Reduction

section Target

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] R)

/-- The constants in the localized limit over `D(f)`. -/
@[expose] def localConstant : O →+* LocalLimit c d g f :=
  (toLocalLimit c d g f).comp ((limitMapS c d g).comp ψ)

/-- The constants from `𝔸_inf(𝒪_C)` in the Witt vectors of the localized tilt. -/
@[expose] def localScalars : W₀ →+* 𝕎 f := specialMap q (localConstant c F f)

/-- The Witt vectors of the localized tilt as an algebra over `𝔸_inf(𝒪_C)`. -/
@[expose, instance_reducible] def localWittAlgebra : Algebra W₀ (𝕎 f) :=
  (localScalars c F f).toAlgebra

attribute [local instance] localWittAlgebra

theorem localWitt_algebraMap (a : W₀) : algebraMap W₀ (𝕎 f) a = localScalars c F f a := rfl

private theorem basePerfectoid : IsIntegralPerfectoid q O := by
  have : IsPerfectoidTateRing q c.C := by
    apply isPerfectoidTateRing_of_isAlgClosed
    rw [← map_natCast (algebraMap ℚ_[q] c.C), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
  exact (Huber.isRingOfIntegralElements_integer c.C).isIntegralPerfectoid

private theorem mapIdeal :
    Ideal.map (localScalars c F f) I = span {(q : 𝕎 f), localScalars c F f c.ξ} := by
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast]

theorem localResidue_scalar (a : W₀) :
    specialResidue q (LocalLimit c d g f) (localScalars c F f a) =
      Ideal.Quotient.mk _ (localConstant c F f (θ₀ a)) := specialResidue_specialMap _ a

section Ideals

variable [PeriodPair c]

/-- Paper: BMS §9. The kernel of the reduction of the Witt vectors of the localized tilt is
`(p, ξ)`. This holds on every principal open, including the empty one. -/
theorem localWitt_kernel (x : 𝕎 f) : specialResidue q (LocalLimit c d g f) x = 0 ↔
    x ∈ I • (⊤ : Submodule W₀ (𝕎 f)) := by
  have := basePerfectoid c
  have := localLimit_perfectoid c d g f F.torus_etale
  rw [← RingHom.mem_ker, special_kernel (localConstant c F f) (PeriodPair.kernel (c := c)),
    Ideal.smul_top_eq_map]
  exact (Submodule.ext_iff.mp (mapIdeal c F f) x).symm

/-- Paper: BMS §9. The Witt vectors of the localized tilt are `(p, ξ)`-adically complete. -/
theorem localWitt_complete : IsAdicComplete I (𝕎 f) := by
  have := basePerfectoid c
  have := localLimit_perfectoid c d g f F.torus_etale
  apply (IsAdicComplete.map_algebraMap_iff (S := 𝕎 f) I (𝕎 f)).mp
  exact (mapIdeal c F f).symm ▸
    special_complete (localConstant c F f) (PeriodPair.kernel (c := c))

/-- Paper: BMS §9. The Koszul relations of `p` and `ξ` in the Witt vectors of the localized tilt are
trivial. -/
theorem localWitt_relation (x y : 𝕎 f) (h : (q : W₀) • x + c.ξ • y = 0) :
    ∃ z, x = c.ξ • z ∧ y = -((q : W₀) • z) := by
  have := basePerfectoid c
  have := localLimit_perfectoid c d g f F.torus_etale
  have e (z : 𝕎 f) : (q : W₀) • z = (q : 𝕎 f) * z := by
    rw [Algebra.smul_def, map_natCast]
  rw [e] at h
  obtain ⟨z, hz, hz'⟩ := special_relation (localLimit_regular c d g f F.torus_etale)
    (localConstant c F f) (PeriodPair.kernel (c := c)) x y h
  exact ⟨z, hz, hz'.trans (congrArg Neg.neg (e z).symm)⟩

theorem localResidue_surjective :
    Function.Surjective (specialResidue q (LocalLimit c d g f)) := by
  have := localLimit_perfectoid c d g f F.torus_etale
  exact special_surjective

end Ideals

section Map

variable [hn : Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

/-- The structure of an algebra over the constants on the Witt vectors of the tower. -/
local instance residueScalars : Algebra W₀ W :=
  (towerScalars c (coeff c F) (frameUnits c F)).toAlgebra

/-- Restriction to `D(f)` from the normalized completion of the tower of the frame. -/
@[expose] def frameRestrict : T →+* LocalLimit c d g f :=
  (toLocalLimit c d g f).comp (frameNormalization c F).symm.toRingHom

theorem frameRestrict_apply (x : Limit(q, c, d, g)) :
    frameRestrict c F f (frameNormalization c F x) = toLocalLimit c d g f x :=
  congrArg (toLocalLimit c d g f) ((frameNormalization c F).symm_apply_apply x)

theorem frameRestrict_base : (frameRestrict c F f).comp (towerBase c (coeff c F) (frameUnits c F)) =
    localConstant c F f := RingHom.ext fun x => by
  have h : ψ x = x ⊗ₜ[ℤ] (1 : R) := rfl
  rw [RingHom.comp_apply, ← frameCoeff, frameRestrict_apply, localConstant, RingHom.comp_apply,
    RingHom.comp_apply, h, limitMapS, RingHom.comp_apply, groundMap_tmul, map_one, mul_one]

/-- Restriction to `D(f)` on the Witt vectors of the tilt. -/
@[expose] def frameLocalize : W →+* 𝕎 f := specialMap q (frameRestrict c F f)

theorem frameLocalize_scalar (a : W₀) :
    frameLocalize c F f (towerScalars c (coeff c F) (frameUnits c F) a) = localScalars c F f a := by
  rw [towerScalars_eq, frameLocalize, specialMap_period, frameRestrict_base, localScalars]

theorem frameLocalize_residue (x : W) :
    specialResidue q (LocalLimit c d g f) (frameLocalize c F f x) =
      Ideal.Quotient.mk _ (frameRestrict c F f (WittVector.fontaineTheta T q x)) :=
  specialResidue_specialMap _ x

variable [PeriodPair c]

/-- Paper: BMS §9.2, pp. 70–72. The map from the framed period algebra to the Witt
vectors of the localized tilt. It sends every coordinate to its Teichmüller lift. -/
def frameLocalWitt : M →ₐ[W₀] 𝕎 f :=
  { (frameLocalize c F f).comp (frameToWitt c F).toRingHom with
    commutes' := fun a => (congrArg (frameLocalize c F f) (frameToWitt_scalar c F a)).trans
      (frameLocalize_scalar c F f a) }

theorem frameLocalWitt_apply (x : M) :
    frameLocalWitt c F f x = frameLocalize c F f (frameToWitt c F x) := by rfl

/-- Paper: BMS §9.2, pp. 70–72. The map sends each coordinate to the restriction of
its Teichmüller lift. -/
theorem frameLocalWitt_coord (i : Fin F.d) : frameLocalWitt c F f (X i) =
    frameLocalize c F f (towerTeich c (coeff c F) (frameUnits c F) i) := by
  rw [frameLocalWitt_apply, frameToWitt_coord]

/-- The identification of the two forms of the reduction modulo `p`. -/
def firstPower (A : Type) [CommRing A] : ModK(q, 1, A) ≃+* ModP A q :=
  Ideal.quotEquivOfEq (by rw [pow_one])

omit hp hn in
theorem firstPower_mk (A : Type) [CommRing A] (x : A) :
    firstPower (p := p) A (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x :=
  Ideal.quotEquivOfEq_mk _ x

/-- Paper: BMS §9.2, pp. 70–72. Modulo `(p, ξ)` the map to the Witt vectors of the
localized tilt is the map from level zero to the localized limit, modulo `p`. -/
theorem frameLocalWitt_residue (x : M) :
    specialResidue q (LocalLimit c d g f) (frameLocalWitt c F f x) =
      firstPower (LocalLimit c d g f) (modMap q 1 (localInto c d g f 0)
        (modMap q 1 (toLocalStage c d g f 0) (frameResidue c F x))) := by
  let u := (specialResidue q (LocalLimit c d g f)).comp (frameLocalWitt c F f).toRingHom
  let v := (firstPower (p := p) (LocalLimit c d g f)).toRingHom.comp
    ((modMap q 1 (localInto c d g f 0)).comp
      ((modMap q 1 (toLocalStage c d g f 0)).comp (frameResidue c F)))
  have hv (y : 𝒪[Cyclo.C c] ⊗[ℤ] R) (z : M)
      (h : frameResidue c F z = Ideal.Quotient.mk _ (stageMapS c d g 0 y)) :
      v z = Ideal.Quotient.mk _ (toLocalLimit c d g f (limitMapS c d g y)) := by
    change firstPower (LocalLimit c d g f) (modMap q 1 (localInto c d g f 0)
      (modMap q 1 (toLocalStage c d g f 0) (frameResidue c F z))) = _
    rw [h, modMap_apply, modMap_apply, firstPower_mk, localInto_base]
  suffices e : u = v from DFunLike.congr_fun e x
  apply FrameLift.reduction_ext q c.ξ (frameIdeal_fg c)
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change specialResidue q (LocalLimit c d g f) (frameLocalWitt c F f (algebraMap W₀ M a)) = 0
    rw [AlgHom.commutes, localWitt_kernel, Ideal.smul_top_eq_map]
    exact Ideal.mem_map_of_mem _ ha
  · intro y hy
    have h := (frameResidue_kernel c F y).mpr (by rw [Ideal.smul_top_eq_map]; exact hy)
    change firstPower (LocalLimit c d g f) (modMap q 1 (localInto c d g f 0)
      (modMap q 1 (toLocalStage c d g f 0) (frameResidue c F y))) = 0
    rw [h, map_zero, map_zero, map_zero]
  · intro a
    refine Eq.trans ?_ (hv _ _ (frameResidue_scalar c F a)).symm
    change specialResidue q (LocalLimit c d g f) (frameLocalWitt c F f (algebraMap W₀ M a)) = _
    rw [AlgHom.commutes, localWitt_algebraMap, localResidue_scalar]
    rfl
  · intro y
    refine Eq.trans ?_ (hv _ _ (frameResidue_functions c F y)).symm
    change specialResidue q (LocalLimit c d g f) (frameLocalize c F f (frameToWitt c F (j y))) = _
    rw [frameLocalize_residue, frameToWitt_theta, frameRestrict_apply, limitMapS,
      RingHom.comp_apply, groundMap_tmul, map_one, map_one, one_mul]

/-- The value of a lift of `f` is invertible in the Witt vectors of the localized tilt. -/
theorem frameLocalWitt_unit {x : M} (h : IsLift c F x f) : IsUnit (frameLocalWitt c F f x) := by
  have := localWitt_complete c F f
  refine unit_of_residue (specialResidue q (LocalLimit c d g f)) (localResidue_surjective c F f)
    (fun y => (localWitt_kernel c F f y).mp) ?_
  rw [frameLocalWitt_residue, h, modMap_apply]
  exact (((localStage_unit c d g f 0).map _).map (modMap q 1 (localInto c d g f 0))).map
    (firstPower (p := p) (LocalLimit c d g f))

end Map

end Target

end Masullo.Foundations.PrismaticSite.LocalizedWeights
