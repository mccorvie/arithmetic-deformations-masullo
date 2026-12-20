module

public import Masullo.PartIV.Chapter2.FamilyBaseChange
public import Masullo.PartIV.Chapter2.Groupoids

/-! The fixed-bound effectivity clause of Complete Theorem IV.2.4.4.1. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII

universe u

section IntegralComparisons

variable {D E : Type u} [CommRing D] [CommRing E]
variable {φ : D →+* D} {ψ : E →+* E} {t : D} {t' : E} {r N : ℕ}

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. A rank-`r` local projective lattice
with its adic Frobenius comparison and both integral maps for the bound `N`. The
localization equations give the maps `t^N C` and `t^N C⁻¹` on tensor generators. -/
structure BoundedLocalComparison (φ : D →+* D) (t : D) (r N : ℕ) where
  lattice : Vect.{u, u} D r
  comparison :
    PullbackModule ((algebraMap D (Localization.Away t)).comp φ) lattice.carrier
      ≃ₗ[Localization.Away t] PullbackModule (algebraMap D (Localization.Away t)) lattice.carrier
  forward : PullbackModule φ lattice.carrier →ₗ[D] lattice.carrier
  backward : lattice.carrier →ₗ[D] PullbackModule φ lattice.carrier
  forward_localized (x : lattice.carrier) :
    let i := algebraMap D (Localization.Away t)
    PullbackModule.tmul i 1 (forward (PullbackModule.tmul φ 1 x)) =
      (i t)^N • comparison (PullbackModule.tmul (i.comp φ) 1 x)
  backward_localized (x : lattice.carrier) :
    let i := algebraMap D (Localization.Away t)
    PullbackModule.compEquiv φ i lattice.carrier (PullbackModule.tmul i 1 (backward x)) =
      (i t)^N • comparison.symm (PullbackModule.tmul i 1 x)
  forward_backward (x : lattice.carrier) : forward (backward x) = t^(2*N) • x
  backward_forward (x : PullbackModule φ lattice.carrier) :
    backward (forward x) = t^(2*N) • x

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. The scalar extensions of the two integral maps
are exactly the prescribed comparison and its inverse multiplied by the same power of the
division factor. -/
theorem BoundedLocalComparison.localized_maps (X : BoundedLocalComparison φ t r N) :
    let i := algebraMap D (Localization.Away t)
    let transport := PullbackModule.compEquiv φ i X.lattice.carrier
    (PullbackModule.map i X.forward).comp transport.symm.toLinearMap =
      (i t)^N • X.comparison.toLinearMap ∧
    transport.toLinearMap.comp (PullbackModule.map i X.backward) =
      (i t)^N • X.comparison.symm.toLinearMap := by
  dsimp only
  constructor
  · apply PullbackModule.semilinear_ext
    intro x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.compEquiv_symm_tmul,
      PullbackModule.map_tmul, LinearMap.smul_apply] using X.forward_localized x
  · apply PullbackModule.semilinear_ext
    intro x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.map_tmul,
      LinearMap.smul_apply] using X.backward_localized x

/-- Scalar extension of the Frobenius pullback along a commuting square, using the
specified isomorphism from the scalar extension of the original lattice. -/
def boundedFrobeniusBaseChangeEquiv {f : D →+* E} (comm : f.comp φ = ψ.comp f)
    {M P : Type u} [AddCommGroup M] [Module D M] [AddCommGroup P] [Module E P]
    (e : PullbackModule f M ≃ₗ[E] P) :
    PullbackModule f (PullbackModule φ M) ≃ₗ[E] PullbackModule ψ P :=
  (((PullbackModule.compEquiv φ f M).trans (PullbackModule.congr comm M)).trans
    (PullbackModule.compEquiv f ψ M).symm).trans (PullbackModule.mapEquiv ψ e)

/-- Characterizing equation for the Frobenius scalar extension isomorphism. -/
theorem boundedFrobeniusBaseChangeEquiv_def {f : D →+* E} (comm : f.comp φ = ψ.comp f)
    {M P : Type u} [AddCommGroup M] [Module D M] [AddCommGroup P] [Module E P]
    (e : PullbackModule f M ≃ₗ[E] P) :
    boundedFrobeniusBaseChangeEquiv comm e =
      (((PullbackModule.compEquiv φ f M).trans (PullbackModule.congr comm M)).trans
        (PullbackModule.compEquiv f ψ M).symm).trans (PullbackModule.mapEquiv ψ e) := by rfl

/-- An identification of the base change of one bounded comparison with another. The
integral maps commute with the identification on both Frobenius legs. -/
structure BoundedLocalReductionIso (f : D →+* E) (comm : f.comp φ = ψ.comp f)
    (X : BoundedLocalComparison φ t r N) (Y : BoundedLocalComparison ψ t' r N) where
  toLinearEquiv : PullbackModule f X.lattice.carrier ≃ₗ[E] Y.lattice.carrier
  divisionFactor_eq : f t = t'
  forward_comm : toLinearEquiv.toLinearMap.comp (PullbackModule.map f X.forward) =
    Y.forward.comp (boundedFrobeniusBaseChangeEquiv comm toLinearEquiv).toLinearMap
  backward_comm :
    (boundedFrobeniusBaseChangeEquiv comm toLinearEquiv).toLinearMap.comp
      (PullbackModule.map f X.backward) = Y.backward.comp toLinearEquiv.toLinearMap

end IntegralComparisons

section FixedPlace

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (R : Type u) [CommRing R] [Algebra (v.adicCompletionIntegers F) R]
variable [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]

/-- The ideal generated by the image of the uniformizer of the fixed finite place. -/
@[expose] def boundedCoefficientIdeal : Ideal R :=
  Ideal.span {algebraMap (v.adicCompletionIntegers F) R (canonicalLocalUniformizer v)}

/-- Reduction of coefficients from level `m+2` to level `m+1`. -/
def boundedCoefficientStep (m : ℕ) :
    R ⧸ (boundedCoefficientIdeal (v := v) R)^(m+2) →ₐ[𝓞 F]
      R ⧸ (boundedCoefficientIdeal (v := v) R)^(m+1) :=
  Ideal.Quotient.factorₐ _ (Ideal.pow_le_pow_right (Nat.le_succ (m + 1)))

/-- The transition sends a residue class to the residue class of the same coefficient. -/
theorem boundedCoefficientStep_apply (m : ℕ) (x : R) :
    boundedCoefficientStep (v := v) R m (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := by rfl

local notation "J" => boundedCoefficientIdeal (v := v) R
local notation "Rₘ" m:max => (R ⧸ J^(m+1))
local notation "q" m:max => (Ideal.Quotient.mkₐ (𝓞 F) (J^(m+1)))
local notation "δ" m:max => (boundedCoefficientStep (v := v) R m)
local notation "D" S:max => (LocalDisc F H w S)
local notation "φᵣ" h:max S:max => (familyLocalFrobenius G (canonicalLocalGround g h) S)
local notation "t" S:max => (familyDivisionFactor G v w S 1)
local notation "discMap" f:max => (LocalDisc.baseChange F H w f)
local notation "frob_natural" h:max f:max =>
  (LocalDisc.baseChange_comp_familyLocalFrobenius F H w G (canonicalLocalGround g h) f)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. A system of local comparisons over
`R/(ϖ^(m+1))`. Each transition identifies scalar extension with the preceding
comparison and uses the given bound on both levels. -/
structure BoundedLocalTower (hw : w.asIdeal.LiesOver v.asIdeal) (r N : ℕ) where
  level (m : ℕ) : BoundedLocalComparison (φᵣ hw (Rₘ m)) (t (Rₘ m)) r N
  transition (m : ℕ) : BoundedLocalReductionIso (discMap (δ m))
    (frob_natural hw (δ m)) (level (m+1)) (level m)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. A bounded object over `R` realizes the
tower when its reductions identify with all levels and commute with the transitions.
The compatibility equation is evaluated on the generators `1 ⊗ y`. -/
structure BoundedLocalLift {hw : w.asIdeal.LiesOver v.asIdeal} {r N : ℕ}
    (X : BoundedLocalTower G R hw r N) (Y : BoundedLocalComparison (φᵣ hw R) (t R) r N) where
  reduction (m : ℕ) : BoundedLocalReductionIso (discMap (q m))
    (frob_natural hw (q m)) Y (X.level m)
  compatible (m : ℕ) (y : Y.lattice.carrier) :
    (X.transition m).toLinearEquiv (PullbackModule.tmul (discMap (δ m)) 1
      ((reduction (m+1)).toLinearEquiv (PullbackModule.tmul (discMap (q (m+1))) 1 y))) =
    (reduction m).toLinearEquiv (PullbackModule.tmul (discMap (q m)) 1 y)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. Reduction of a bounded comparison gives a
compatible tower with the same bound at every level. -/
theorem boundedLocalComparison_reductions {hw : w.asIdeal.LiesOver v.asIdeal} {r N : ℕ}
    (Y : BoundedLocalComparison (φᵣ hw R) (t R) r N) :
    ∃ X : BoundedLocalTower G R hw r N, Nonempty (BoundedLocalLift G R X Y) := by
  sorry

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. Clause c5. For every factor at the fixed
finite place, a compatible system over the coefficient reductions of a complete
separated algebra lifts to a bounded local adic comparison with the same bound.
The lift is unique up to the unique isomorphism inducing the specified identifications. -/
theorem boundedLocalComparison_effective [IsAdicComplete J R] {r N : ℕ}
    {hw : w.asIdeal.LiesOver v.asIdeal} (X : BoundedLocalTower G R hw r N) :
    ∃ (Y : BoundedLocalComparison (φᵣ hw R) (t R) r N) (lift : BoundedLocalLift G R X Y),
      ∀ (Z : BoundedLocalComparison (φᵣ hw R) (t R) r N) (liftZ : BoundedLocalLift G R X Z),
        ∃! e : BoundedLocalReductionIso (φ := φᵣ hw R) (ψ := φᵣ hw R)
            (RingHom.id (D R)) rfl Y Z,
          ∀ (m : ℕ) (y : Y.lattice.carrier),
            (liftZ.reduction m).toLinearEquiv (PullbackModule.tmul (discMap (q m)) 1
              (e.toLinearEquiv (PullbackModule.tmul (RingHom.id (D R)) 1 y))) =
            (lift.reduction m).toLinearEquiv (PullbackModule.tmul (discMap (q m)) 1 y) := by
  sorry

end FixedPlace

/-- The rank-one comparison given by multiplication by the first division factor for the
multiplicative group at 2 has bound 1. In the residue family the factor is regular and
is a nonunit, and the Frobenius moves the formal parameter. The second coefficient
reduction still has nonzero uniformizer. -/
theorem boundedLocalComparison_effective_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (hw : v.asIdeal.LiesOver v.asIdeal),
      let O := v.adicCompletionIntegers ℚ
      let I := boundedCoefficientIdeal (v := v) O
      let s := canonicalLocalGround g hw
      let D₀ := LocalDisc ℚ ℚ v (O ⧸ I)
      let t₀ := familyDivisionFactor G v v (O ⧸ I) 1
      let φ := familyLocalFrobenius G s O
      let t := familyDivisionFactor G v v O 1
      residueChar v = 2 ∧ IsAdicComplete I O ∧
        Ideal.Quotient.mk (I^2) (canonicalLocalUniformizer v) ≠ 0 ∧
        IsRegular t₀ ∧ ¬ IsUnit t₀ ∧
        familyLocalFrobenius G s (O ⧸ I) (PowerSeries.X : D₀) ≠ PowerSeries.X ∧
        ∃ (Y : BoundedLocalComparison φ t 1 1) (X : BoundedLocalTower G O hw 1 1),
          Nonempty (BoundedLocalLift G O X Y) ∧
          ∃ e : Y.lattice.carrier ≃ₗ[LocalDisc ℚ ℚ v O] LocalDisc ℚ ℚ v O,
            e (Y.forward (PullbackModule.tmul φ 1 (e.symm 1))) = t^2 ∧
            PullbackModule.selfEquiv φ (PullbackModule.mapEquiv φ e (Y.backward (e.symm 1))) = 1 := by
  sorry

end Masullo.PartIV.Shtukas
