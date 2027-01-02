module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedWeights_Summand

/-!
# The fractional-weight expansion over a principal formal open

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §9.2 and Lemma 9.6, pp. 70–72. Let
`f` be a function in `𝒪_C ⊗ R` and `x` a lift of `f` to the framed period algebra. The Witt vectors
`𝕎 f` of the tilt of the localized Kummer limit are the completed direct sum of copies of the
integral summand `LiftAway I x`, one for each exponent vector in the box `[0, 1)^d`.

* `localMonomial` are the Teichmüller monomials. They reduce to the basis `localBasis`.
* `localExpansion` is the expansion. The proof starts with the basis modulo `(p, ξ)` and lifts it
  with the regular sequence `(p, ξ)`.
* `localCoordinate` are the coordinates, and `localCoordinate_ext` says that they determine an
  element.
* `localCoordinate_restrict` is the compatibility with restriction to smaller principal opens and
  with the choice of lifts.
* `localCoordinate_action` computes the Kummer action. On the summand with exponent `z` it is the
  action on the integral summand multiplied by the character of `z`.
  `localTerm_action_mod` is the resulting statement modulo `μ`.

Nothing is said here on the cohomology of the Kummer action.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open Ideal KummerTorus EtaleKummerTower TauCeti LocalizedTower AOmega
open AOmega.FormalLeg EnlargedKummer Masullo.ADI.Scholze
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic localWittAlgebra fibreAlgebra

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
local notation "d" => VerySmallFrame.d F
local notation "g" => VerySmallFrame.torus F
local notation "T" => Completed c (coeff c F) (frameUnits c F)
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)
local notation "𝕎" f:max => WittVector q (SpecialTilt q (LocalLimit c d g f))
local notation "N" => LiftAway I
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q (VerySmallFrame.d F))
local notation "ι" => toLiftAway I

variable {f f' f'' : 𝒪[Cyclo.C c] ⊗[ℤ] R} [PeriodPair c]
  {x x' x'' : AdicCompletion (Ideal.map (algebraMap (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p))
    (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p) ⊗[ℤ] R))
      (Ideal.span {((p : ℕ) : WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p)), Cyclo.ξ c}))
    (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p) ⊗[ℤ] R)}
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

section Monomial

variable (f) in
/-- Paper: BMS §9. The Teichmüller monomial with a fractional exponent vector over `D(f)`. -/
def localMonomial (z : J) : 𝕎 f := frameLocalize c F f (frameMonomial c F z)

omit [PeriodPair c] in
theorem localMonomial_def (z : J) :
    localMonomial c F f z = frameLocalize c F f (frameMonomial c F z) := by rfl

omit [PeriodPair c] in
theorem localMonomial_origin : localMonomial c F f (origin q F.d) = 1 := by
  rw [localMonomial, frameMonomial_origin, map_one]

omit [PeriodPair c] in
/-- Paper: BMS §9. The Teichmüller monomials reduce
to the fractional monomial basis of the localized
limit modulo `p`. -/
theorem localMonomial_residue (z : J) :
    specialResidue q (LocalLimit c d g f) (localMonomial c F f z) =
      firstPower (LocalLimit c d g f) (localBasis c d g f z) := by
  rw [localMonomial, frameLocalize_residue, frameMonomial_theta, frameRestrict_apply,
    localBasis_apply, firstPower_mk, limitMonomial_def]

omit [PeriodPair c] in
theorem localMonomial_restrict (i : principalOpen ψ f' ≤ principalOpen ψ f) (z : J) :
    localWittRestrict c F i (localMonomial c F f z) = localMonomial c F f' z :=
  frameLocalize_restrict c F i _

omit [PeriodPair c] in
/-- The topological generators of the Kummer group multiply a monomial by its character. -/
theorem localMonomial_action (i : Fin F.d) (z : J) :
    localWittAction c F f (direction c F.d i) (localMonomial c F f z) =
      frameCharacter c F z i • localMonomial c F f z := by
  rw [localMonomial, frameLocalize_action, frameMonomial_action, map_mul, frameLocalize_scalar]
  rfl

/-- The summand with a given fractional exponent vector. -/
def localTerm (h : IsLift c F x f) (z : J) : N x →ₗ[W₀] 𝕎 f :=
  (LinearMap.mulRight W₀ (localMonomial c F f z)).comp (summandToWitt c F h).toLinearMap

theorem localTerm_apply (h : IsLift c F x f) (z : J) (y : N x) :
    localTerm c F h z y = summandToWitt c F h y * localMonomial c F f z := by rfl

theorem localTerm_origin (h : IsLift c F x f) (y : N x) :
    localTerm c F h (origin q F.d) y = summandToWitt c F h y := by
  rw [localTerm_apply, localMonomial_origin, mul_one]

theorem localTerm_restrict (h : IsLift c F x f) (h' : IsLift c F x' f')
    (i : principalOpen ψ f' ≤ principalOpen ψ f) (z : J) (y : N x) :
    localWittRestrict c F i (localTerm c F h z y) =
      localTerm c F h' z (summandRestrict c F h h' i y) := by
  rw [localTerm_apply, map_mul, summandToWitt_restrict c F h h', localMonomial_restrict,
    localTerm_apply]

/-- Paper: BMS §9.2, pp. 70–72. The Kummer action on the summand with exponent
vector `z`. -/
theorem localTerm_action (h : IsLift c F x f) (i : Fin F.d) (z : J) (y : N x) :
    localWittAction c F f (direction c F.d i) (localTerm c F h z y) =
      localTerm c F h z (frameCharacter c F z i • summandGamma c F h i y) := by
  rw [localTerm_apply, map_mul, summandToWitt_action, localMonomial_action, map_smul,
    localTerm_apply, mul_smul_comm]

/-- Paper: BMS §9.2, pp. 70–72. Modulo `μ` the Kummer action on the summand with
exponent vector `z` is multiplication by the character of `z`. -/
theorem localTerm_action_mod (h : IsLift c F x f) (i : Fin F.d) (z : J) (y : N x) :
    ∃ w, localWittAction c F f (direction c F.d i) (localTerm c F h z y) -
      frameCharacter c F z i • localTerm c F h z y = (μ) • localTerm c F h z w := by
  obtain ⟨w, hw⟩ := summandGamma_mod c F h i y
  refine ⟨frameCharacter c F z i • w, ?_⟩
  rw [localTerm_action, map_smul, ← smul_sub, ← map_sub, hw, map_smul, map_smul, smul_comm]

end Monomial

section Expansion

private theorem expansionBijective (h : IsLift c F x f) :
    letI := localWitt_complete c F f
    Function.Bijective (FrameLift.prolong I (Finsupp.lsum W₀ (localTerm c F h))) := by
  let := localWitt_complete c F f
  let r := (localBasis c d g f).repr
  let s := (firstPower (p := p) (LocalLimit c d g f)).symm
  let ρ := specialResidue q (LocalLimit c d g f)
  apply FrameLift.expansion_bijective (frameIdeal_fg c) (q : W₀) c.ξ rfl
    (localWitt_relation c F f) (localTerm c F h) (summandResidue c F h).toAddMonoidHom
    (summandResidue_surjective c F h) (summandResidue_kernel c F h)
    (r.toLinearMap.toAddMonoidHom.comp (s.toRingHom.comp ρ).toAddMonoidHom)
  · intro y
    change r (s (ρ y)) = 0 ↔ _
    rw [map_eq_zero_iff _ r.injective, map_eq_zero_iff _ s.injective]
    exact localWitt_kernel c F f y
  · intro z y
    change r (s (ρ (localTerm c F h z y))) = Finsupp.single z (summandResidue c F h y)
    have e : ρ (localTerm c F h z y) = firstPower (LocalLimit c d g f)
        (summandResidue c F h y • localBasis c d g f z) := by
      rw [localTerm_apply, map_mul]
      refine (congrArg₂ (· * ·) (summandToWitt_residue c F h y)
        (localMonomial_residue c F z)).trans ?_
      rw [fibre_smul, map_mul]
    rw [e, show s (firstPower (LocalLimit c d g f) _) = _ from RingEquiv.symm_apply_apply _ _,
      map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Paper: BMS §9.2 and Lemma 9.6, pp. 70–72. The fractional-weight expansion over the
principal open `D(f)`. The function `f` in `𝒪_C ⊗ R` is arbitrary, and the empty open is
allowed. -/
def localExpansion (h : IsLift c F x f) : AdicCompletion I (J →₀ N x) ≃ₗ[W₀] 𝕎 f :=
  letI := localWitt_complete c F f
  LinearEquiv.ofBijective _ (expansionBijective c F h)

theorem localExpansion_of (h : IsLift c F x f) (y : J →₀ N x) :
    localExpansion c F h (AdicCompletion.of I _ y) = Finsupp.lsum W₀ (localTerm c F h) y := by
  let := localWitt_complete c F f
  exact FrameLift.prolong_of (Finsupp.lsum W₀ (localTerm c F h)) y

theorem localExpansion_single (h : IsLift c F x f) (z : J) (y : N x) :
    localExpansion c F h (AdicCompletion.of I _ (Finsupp.single z y)) =
      summandToWitt c F h y * localMonomial c F f z := by
  rw [localExpansion_of, Finsupp.lsum_single, localTerm_apply]

/-- Linear maps to a complete module are determined on the summands. -/
theorem localWitt_hom_ext (h : IsLift c F x f) {P : Type} [AddCommGroup P] [Module W₀ P]
    [IsHausdorff I P] {u v : 𝕎 f →ₗ[W₀] P}
    (e : ∀ z y, u (localTerm c F h z y) = v (localTerm c F h z y)) : u = v := by
  have hc : u.comp (localExpansion c F h).toLinearMap =
      v.comp (localExpansion c F h).toLinearMap := by
    refine FrameLift.prolong_ext (frameIdeal_fg c) _ _ fun y => ?_
    change u (localExpansion c F h _) = v (localExpansion c F h _)
    rw [localExpansion_of]
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
    | single z y => rw [Finsupp.lsum_single, e]
  refine LinearMap.ext fun w => ?_
  obtain ⟨w, rfl⟩ := (localExpansion c F h).surjective w
  exact DFunLike.congr_fun hc w

end Expansion

section Coordinates

/-- Paper: BMS §9. The coordinate with a given fractional exponent vector. -/
def localCoordinate (h : IsLift c F x f) (z : J) : 𝕎 f →ₗ[W₀] N x :=
  letI := summand_complete c x
  (FrameLift.prolong I (Finsupp.lapply z)).comp (localExpansion c F h).symm.toLinearMap

theorem localCoordinate_term (h : IsLift c F x f) (z z' : J) (y : N x) :
    localCoordinate c F h z (localTerm c F h z' y) = Finsupp.single z' y z := by
  let := summand_complete c x
  have e : (localExpansion c F h).symm (localTerm c F h z' y) =
      AdicCompletion.of I _ (Finsupp.single z' y) := by
    rw [LinearEquiv.symm_apply_eq, localExpansion_single, localTerm_apply]
  change FrameLift.prolong I (Finsupp.lapply z) ((localExpansion c F h).symm _) = _
  rw [e, FrameLift.prolong_of, Finsupp.lapply_apply]

/-- An element of the Witt vectors of the localized tilt is determined by its coordinates. -/
theorem localCoordinate_ext (h : IsLift c F x f) {v w : 𝕎 f}
    (e : ∀ z, localCoordinate c F h z v = localCoordinate c F h z w) : v = w := by
  let := summand_complete c x
  apply (localExpansion c F h).symm.injective
  apply (FrameLift.series (frameIdeal_fg c)).injective
  refine Subtype.ext (funext fun z => ?_)
  rw [FrameLift.series_apply, FrameLift.series_apply]
  exact e z

/-- Paper: BMS §9.2, pp. 70–72. The coordinate with exponent zero is a projection to
the integral summand. -/
theorem localCoordinate_origin (h : IsLift c F x f) (y : N x) :
    localCoordinate c F h (origin q F.d) (summandToWitt c F h y) = y := by
  rw [← localTerm_origin, localCoordinate_term, Finsupp.single_eq_same]

/-- Paper: BMS §9.2, pp. 70–72. The integral summand embeds into the Witt vectors of
the localized tilt. -/
theorem summandToWitt_injective (h : IsLift c F x f) :
    Function.Injective (summandToWitt c F h) :=
  Function.LeftInverse.injective (localCoordinate_origin c F h)

/-- Paper: BMS §9.2, pp. 70–72. The expansion is compatible with restriction to a
smaller principal open, and with a change of the lifts. -/
theorem localCoordinate_restrict (h : IsLift c F x f) (h' : IsLift c F x' f')
    (i : principalOpen ψ f' ≤ principalOpen ψ f) (z : J) (w : 𝕎 f) :
    localCoordinate c F h' z (localWittRestrict c F i w) =
      summandRestrict c F h h' i (localCoordinate c F h z w) := by
  classical
  let a : 𝕎 f →ₐ[W₀] 𝕎 f' := { localWittRestrict c F i with
    commutes' := localWittRestrict_scalar c F i }
  have := summand_complete c x'
  refine DFunLike.congr_fun (show (localCoordinate c F h' z).comp a.toLinearMap =
    (summandRestrict c F h h' i).toLinearMap.comp (localCoordinate c F h z) from
      localWitt_hom_ext c F h fun z' y => ?_) w
  change localCoordinate c F h' z (localWittRestrict c F i (localTerm c F h z' y)) =
    summandRestrict c F h h' i (localCoordinate c F h z (localTerm c F h z' y))
  rw [localTerm_restrict c F h h', localCoordinate_term, localCoordinate_term,
    Finsupp.single_apply, Finsupp.single_apply]
  split
  · rfl
  · rw [map_zero]

/-- Paper: BMS §9.2, pp. 70–72. The Kummer action on the coordinates. -/
theorem localCoordinate_action (h : IsLift c F x f) (i : Fin F.d) (z : J) (w : 𝕎 f) :
    localCoordinate c F h z (localWittAction c F f (direction c F.d i) w) =
      frameCharacter c F z i • summandGamma c F h i (localCoordinate c F h z w) := by
  classical
  let a : 𝕎 f →ₐ[W₀] 𝕎 f := { localWittAction c F f (direction c F.d i) with
    commutes' := localWittAction_scalar c F (direction c F.d i) }
  have := summand_complete c x
  refine DFunLike.congr_fun (show (localCoordinate c F h z).comp a.toLinearMap =
    frameCharacter c F z i • (summandGamma c F h i).toLinearMap.comp (localCoordinate c F h z) from
      localWitt_hom_ext c F h fun z' y => ?_) w
  change localCoordinate c F h z (localWittAction c F f (direction c F.d i)
      (localTerm c F h z' y)) =
    frameCharacter c F z i • summandGamma c F h i (localCoordinate c F h z (localTerm c F h z' y))
  rw [localTerm_action, localCoordinate_term, localCoordinate_term, Finsupp.single_apply,
    Finsupp.single_apply]
  split
  · rename_i e; rw [e]
  · rw [map_zero, smul_zero]

end Coordinates

end Masullo.Foundations.PrismaticSite.LocalizedWeights
