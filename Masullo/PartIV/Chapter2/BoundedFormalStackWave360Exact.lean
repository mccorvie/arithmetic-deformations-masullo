module

public import Masullo.PartIV.Chapter2.BoundedFormalStackExact
import Masullo.PartIV.Chapter2.BoundedFormalStackWave360Exact_Imports

/-! Fixed-bound reduction and effectivity at all factors over a finite place,
for Complete Theorem IV.2.4.4.1, pp. 420–421. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII

universe u

section FixedPlace

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} (R : Type u) [CommRing R]
variable [Algebra (v.adicCompletionIntegers F) R]
variable [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]

local notation "J" => boundedCoefficientIdeal (v := v) R
local notation "Rₘ" m:max => (R ⧸ J^(m+1))
local notation "q" m:max => (Ideal.Quotient.mkₐ (𝓞 F) (J^(m+1)))
local notation "δ" m:max => (boundedCoefficientStep (v := v) R m)

section Factor

variable {w : HeightOneSpectrum (𝓞 H)} {r N : ℕ}

local notation "D" S:max => (LocalDisc F H w S)
local notation "Frob" h:max S:max => (familyLocalFrobenius G (canonicalLocalGround g h) S)
local notation "t" S:max => (familyDivisionFactor G v w S 1)
local notation "discMap" f:max => (LocalDisc.baseChange F H w f)

/-- An isomorphism between compatible bounded towers. The level isomorphisms
intertwine both integral comparison maps and commute with every transition on
scalar-extension generators. -/
structure BoundedLocalTowerIso {hw : w.asIdeal.LiesOver v.asIdeal}
    (X Y : BoundedLocalTower G R hw r N) where
  level (m : ℕ) : BoundedLocalReductionIso (φ := Frob hw (Rₘ m)) (ψ := Frob hw (Rₘ m))
    (RingHom.id (D (Rₘ m))) rfl (X.level m) (Y.level m)
  compatible (m : ℕ) (x : (X.level (m+1)).lattice.carrier) :
    (level m).toLinearEquiv (PullbackModule.tmul (RingHom.id (D (Rₘ m))) 1
      ((X.transition m).toLinearEquiv (PullbackModule.tmul (discMap (δ m)) 1 x))) =
    (Y.transition m).toLinearEquiv (PullbackModule.tmul (discMap (δ m)) 1
      ((level (m+1)).toLinearEquiv (PullbackModule.tmul (RingHom.id (D (Rₘ (m+1)))) 1 x)))

/-- A choice of the reduction tower of a bounded object, together with the
specified identifications of its levels with the scalar extensions of that
object. Both integral comparison maps retain the bound `N`. -/
def BoundedLocalComparison.reductionTower {hw : w.asIdeal.LiesOver v.asIdeal}
    (Y : BoundedLocalComparison (Frob hw R) (t R) r N) :
    Σ X : BoundedLocalTower G R hw r N, BoundedLocalLift G R X Y :=
  ⟨Classical.choose (boundedLocalComparison_reductions G R Y),
    Classical.choice (Classical.choose_spec (boundedLocalComparison_reductions G R Y))⟩

/-- The chosen reductions and the associated identifications are those from
`boundedLocalComparison_reductions`. -/
theorem BoundedLocalComparison.reductionTower_def {hw : w.asIdeal.LiesOver v.asIdeal}
    (Y : BoundedLocalComparison (Frob hw R) (t R) r N) :
    BoundedLocalComparison.reductionTower G R Y =
      ⟨Classical.choose (boundedLocalComparison_reductions G R Y),
        Classical.choice (Classical.choose_spec (boundedLocalComparison_reductions G R Y))⟩ := by rfl

end Factor

local notation "W" => {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal}
local notation "D" w:max S:max => (LocalDisc F H (Subtype.val w) S)
local notation "Frob" w:max => (familyLocalFrobenius G (canonicalLocalGround g (Subtype.property w)) R)
local notation "Obj" w:max r:max N:max =>
  (BoundedLocalComparison (Frob w) (familyDivisionFactor G v (Subtype.val w) R 1) r N)
local notation "Tower" w:max r:max N:max => (BoundedLocalTower G R (Subtype.property w) r N)
local notation "red" Y:max => (BoundedLocalComparison.reductionTower G R Y)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. Clause c5. Over a complete
separated coefficient algebra, reduction at every place over `v` with one fixed
bound is essentially surjective and fully faithful. Every compatible system of
bounded objects is identified with the reductions of a bounded object with the
same `N`. For any pair of bounded objects the isomorphisms are in bijection with
compatible level isomorphisms. The equation on generators specifies the
bijection by the actual coefficient reduction maps. -/
theorem boundedPlace_reduction_equivalence [IsAdicComplete J R] (r N : ℕ) :
    (∀ X : ∀ w : W, Tower w r N,
      ∃ (Y : ∀ w : W, Obj w r N) (lift : ∀ w : W, BoundedLocalLift G R (X w) (Y w))
        (a : ∀ w : W, BoundedLocalTowerIso G R (red (Y w)).1 (X w)),
        ∀ (w : W) (m : ℕ) (y : (Y w).lattice.carrier),
          let p := LocalDisc.baseChange F H w.val (q m)
          ((a w).level m).toLinearEquiv
              (PullbackModule.tmul (RingHom.id (D w (Rₘ m))) 1
                (((red (Y w)).2.reduction m).toLinearEquiv (PullbackModule.tmul p 1 y))) =
            ((lift w).reduction m).toLinearEquiv (PullbackModule.tmul p 1 y)) ∧
    ∀ Y Z : ∀ w : W, Obj w r N,
      ∃ e : (∀ w : W, BoundedLocalReductionIso (φ := Frob w) (ψ := Frob w)
          (RingHom.id (D w R)) rfl (Y w) (Z w)) ≃
        (∀ w : W, BoundedLocalTowerIso G R (red (Y w)).1 (red (Z w)).1),
        ∀ (f : ∀ w : W, BoundedLocalReductionIso (φ := Frob w) (ψ := Frob w)
            (RingHom.id (D w R)) rfl (Y w) (Z w))
          (w : W) (m : ℕ) (y : (Y w).lattice.carrier),
          let p := LocalDisc.baseChange F H w.val (q m)
          ((e f w).level m).toLinearEquiv
              (PullbackModule.tmul (RingHom.id (D w (Rₘ m))) 1
                (((red (Y w)).2.reduction m).toLinearEquiv (PullbackModule.tmul p 1 y))) =
            ((red (Z w)).2.reduction m).toLinearEquiv
              (PullbackModule.tmul p 1 ((f w).toLinearEquiv
                (PullbackModule.tmul (RingHom.id (D w R)) 1 y))) := by
  sorry

end FixedPlace

/-- Joint witness for the fixed-place reduction statement, extending the
rank-one example in `boundedLocalComparison_effective_witness`. Over the
completed integers at 2 the first division factor gives a comparison of
bound 1. Its integral maps are multiplication by `t^2` and by 1 in the
specified basis. Negation gives compatible automorphisms of the chosen
reduction tower which are nonidentity already modulo the square of the
uniformizer. -/
theorem boundedPlace_reduction_equivalence_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (_ : v.asIdeal.LiesOver v.asIdeal),
      let O := v.adicCompletionIntegers ℚ
      let I := boundedCoefficientIdeal (v := v) O
      let W := {w : HeightOneSpectrum (𝓞 ℚ) // w.asIdeal.LiesOver v.asIdeal}
      residueChar v = 2 ∧ IsAdicComplete I O ∧
        Ideal.Quotient.mk (I^2) (canonicalLocalUniformizer v) ≠ 0 ∧
        ∃ Y : ∀ w : W, BoundedLocalComparison
            (familyLocalFrobenius G (canonicalLocalGround g w.property) O)
            (familyDivisionFactor G v w.val O 1) 1 1,
          ∃ a : ∀ w : W, BoundedLocalTowerIso G O
              (BoundedLocalComparison.reductionTower G O (Y w)).1
              (BoundedLocalComparison.reductionTower G O (Y w)).1,
            ∀ w : W,
              let D₀ := LocalDisc ℚ ℚ w.val (O ⧸ I)
              let t₀ := familyDivisionFactor G v w.val (O ⧸ I) 1
              let D := LocalDisc ℚ ℚ w.val O
              let φ := familyLocalFrobenius G (canonicalLocalGround g w.property) O
              let t := familyDivisionFactor G v w.val O 1
              let X := (BoundedLocalComparison.reductionTower G O (Y w)).1
              IsRegular t₀ ∧ ¬ IsUnit t₀ ∧
                familyLocalFrobenius G (canonicalLocalGround g w.property) (O ⧸ I)
                  (PowerSeries.X : D₀) ≠ PowerSeries.X ∧
                (∃ e : (Y w).lattice.carrier ≃ₗ[D] D,
                  e ((Y w).forward (PullbackModule.tmul φ 1 (e.symm 1))) = t^2 ∧
                  PullbackModule.selfEquiv φ
                    (PullbackModule.mapEquiv φ e ((Y w).backward (e.symm 1))) = 1) ∧
                (∀ (m : ℕ) (x : (X.level m).lattice.carrier),
                  ((a w).level m).toLinearEquiv (PullbackModule.tmul
                    (RingHom.id (LocalDisc ℚ ℚ w.val (O ⧸ I^(m+1)))) 1 x) = -x) ∧
                ∃ x : (X.level 1).lattice.carrier,
                  ((a w).level 1).toLinearEquiv (PullbackModule.tmul
                    (RingHom.id (LocalDisc ℚ ℚ w.val (O ⧸ I^2))) 1 x) ≠ x := by
  sorry

end Masullo.PartIV.Shtukas
