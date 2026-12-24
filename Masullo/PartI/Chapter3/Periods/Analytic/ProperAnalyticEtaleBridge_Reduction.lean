module

public import Masullo.PartI.Chapter3.Periods.ScalarComparison.PeriodCoefficientBridge
public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_IntegralEtale
public import Masullo.PartI.Chapter3.Periods.BettiPullbacksExact_Defs

/-!
# The two period consequences of a single natural comparison

Paper: Complete, Theorem I.3.5.3.2, pp. 103–104, equations (I.3.5.3.5–6).
The projections chosen by the existential specification can differ from evaluation
on the defining compatible families. The unique change of coordinates transports
the pullback and therefore also its cokernel.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory AlgebraicGeometry IntegralEtale
open scoped TensorProduct

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

section Coordinates

variable (p : Nat.Primes) [Fact p.val.Prime] {N : ℕ+} {Z : Scheme.{0}}
  (g : Z ⟶ Base(N)) (n : ℕ)

local notation "F" => etaleFunctor (padicFiber p g) n
local notation "E" => etaleCohomology p g n

/-- Coordinates used in the existential specification of the integral module. -/
@[expose] def chosenPi (k : ℕ) : E →+ (F).obj (coefficients p k) :=
  (etaleCohomology_spec p g n).choose k

theorem chosenPi_ext {x y : E} (h : ∀ k, chosenPi p g n k x = chosenPi p g n k y) :
    x = y :=
  ((etaleCohomology_spec p g n).choose_spec.2.2 (fun k => chosenPi p g n k y)
    (fun k => (etaleCohomology_spec p g n).choose_spec.1 k y)).unique h (fun _ => rfl)

private theorem transport_exists (x : E) :
    ∃! y : E, ∀ k, chosenPi p g n k y = actualPi p g n k x :=
  (etaleCohomology_spec p g n).choose_spec.2.2 (fun k => actualPi p g n k x) (fun k => actualPi_reduce p g n k x)

/-- The automorphism taking an actual compatible family to the element with
the same coordinates in the chosen presentation of the limit. -/
def alpha : E ≃ₗ[ℤ_[p.val]] E where
  toFun x := (transport_exists p g n x).choose
  invFun y := ofCompatible p g n (fun k => chosenPi p g n k y)
    (fun k => (etaleCohomology_spec p g n).choose_spec.1 k y)
  left_inv x := actualPi_ext p g n fun k =>
    (actualPi_ofCompatible p g n _ _ k).trans ((transport_exists p g n x).choose_spec.1 k)
  right_inv y := chosenPi_ext p g n fun k =>
    ((transport_exists p g n _).choose_spec.1 k).trans (actualPi_ofCompatible p g n _ _ k)
  map_add' x y := chosenPi_ext p g n fun k => by
    rw [(transport_exists p g n (x + y)).choose_spec.1 k, map_add, map_add,
      (transport_exists p g n x).choose_spec.1 k, (transport_exists p g n y).choose_spec.1 k]
  map_smul' a x := chosenPi_ext p g n fun k => by
    have hs : ∀ z, chosenPi p g n k (a • z) = (F).map (scale p k a) (chosenPi p g n k z) :=
      (etaleCohomology_spec p g n).choose_spec.2.1 k a
    rw [RingHom.id_apply, hs, (transport_exists p g n _).choose_spec.1,
      (transport_exists p g n _).choose_spec.1, actualPi_smul]

theorem chosenPi_alpha (k : ℕ) (x : E) :
    chosenPi p g n k (alpha p g n x) = actualPi p g n k x :=
  (transport_exists p g n x).choose_spec.1 k

theorem alpha_unique (a : E ≃ₗ[ℤ_[p.val]] E)
    (ha : ∀ k x, chosenPi p g n k (a x) = actualPi p g n k x) :
    a = alpha p g n :=
  LinearEquiv.ext fun x => chosenPi_ext p g n fun k =>
    (ha k x).trans (chosenPi_alpha p g n k x).symm

end Coordinates

section Pullback

variable (p : Nat.Primes) [Fact p.val.Prime] {N : ℕ+} {X Y : Over Base(N)} (n : ℕ) (f : X ⟶ Y)

local notation "MapE" => (etaleCohomology p Y.hom n →ₗ[ℤ_[p.val]] etaleCohomology p X.hom n)

/-- The coordinate equation for the pullback constructed from the specification. -/
@[expose] def IsChosenPullback (b : MapE) : Prop :=
  ∀ k x, chosenPi p X.hom n k (b x) =
    (finiteEtaleMap (padicFiberMap p f) n).app (coefficients p k) (chosenPi p Y.hom n k x)

theorem alpha_natural (b : MapE) (hb : IsChosenPullback p n f b) :
    (alpha p X.hom n).toLinearMap ∘ₗ etalePullback p n f =
      b ∘ₗ (alpha p Y.hom n).toLinearMap := by
  refine LinearMap.ext fun x => chosenPi_ext p X.hom n fun k => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    chosenPi_alpha, actualPi_etalePullback, hb, chosenPi_alpha]

/-- Pullback in the coordinates selected by choice. -/
def chosenPullback : MapE :=
  (alpha p X.hom n).toLinearMap ∘ₗ etalePullback p n f ∘ₗ (alpha p Y.hom n).symm.toLinearMap

theorem chosenPullback_spec : IsChosenPullback p n f (chosenPullback p n f) := by
  intro k x
  obtain ⟨y, rfl⟩ := (alpha p Y.hom n).surjective x
  simp only [chosenPullback, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, chosenPi_alpha, actualPi_etalePullback]

/-- Any lift defined by the universal property of the chosen projections
is the conjugate of the actual pullback. -/
theorem chosenPullback_unique (b : MapE) (hb : IsChosenPullback p n f b) :
    b = chosenPullback p n f :=
  LinearMap.ext fun x => chosenPi_ext p X.hom n fun k =>
    (hb k x).trans (chosenPullback_spec p n f k x).symm

end Pullback

section Algebra

open TensorProduct.AlgebraTensorModule

private def cokernelBaseChange {R : Type} (T : Type) [CommRing R] [CommRing T] [Algebra R T]
    {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] (a : M →ₗ[R] P) :
    ((T ⊗[R] P) ⧸ (a.baseChange T).range) ≃ₗ[T] (T ⊗[R] (P ⧸ a.range)) :=
  Submodule.quotEquivOfEq _ _ (LinearMap.range_baseChange a) ≪≫ₗ
    (tensorQuotientEquiv (R := R) T R T a.range).symm

private def quotSquare {R : Type} [CommRing R] {M P U V : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (a : M →ₗ[R] P) (b : U →ₗ[R] V) (e : M ≃ₗ[R] U) (g : P ≃ₗ[R] V)
    (h : g.toLinearMap ∘ₗ a = b ∘ₗ e.toLinearMap) :
    (P ⧸ a.range) ≃ₗ[R] (V ⧸ b.range) := by
  have he := congrArg LinearMap.range h
  rw [LinearMap.range_comp_of_range_eq_top _ e.range, LinearMap.range_comp] at he
  exact Submodule.Quotient.equiv _ _ g he

private def twoStep {D L T R : Type} [CommRing D] [CommRing L] [CommRing T] [CommRing R]
    [Algebra D L] [Algebra L T] [Algebra D T] [IsScalarTower D L T] [Algebra R T]
    {M P : Type} {U V : Type 2} [AddCommGroup M] [Module D M] [AddCommGroup P] [Module D P]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (a : M →ₗ[D] P) (b : U →ₗ[R] V)
    (e : (T ⊗[L] (L ⊗[D] M)) ≃ₗ[T] (T ⊗[R] U))
    (g : (T ⊗[L] (L ⊗[D] P)) ≃ₗ[T] (T ⊗[R] V))
    (h : g.toLinearMap ∘ₗ (a.baseChange L).baseChange T = b.baseChange T ∘ₗ e.toLinearMap) :
    (T ⊗[D] (P ⧸ a.range)) ≃ₗ[T] (T ⊗[R] (V ⧸ b.range)) :=
  (cancelBaseChange D L T T (P ⧸ a.range)).symm ≪≫ₗ
    ((cokernelBaseChange L a).baseChange L T _ _).symm ≪≫ₗ
    (cokernelBaseChange T (a.baseChange L)).symm ≪≫ₗ
    quotSquare _ _ e g h ≪≫ₗ cokernelBaseChange T b

end Algebra

section Periods

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "Tₚ" => Localization.Away d.μ

/-- The scalar map on the étale side, using the constant power series. -/
@[expose] def padicScalars : ℤ_[p.val] →+* Tₚ :=
  (algebraMap d.W Tₚ).comp
    ((Masullo.ADII.Scholze.periodBaseDp p.val ℂ_[p.val] d.ε d.hε).comp PowerSeries.C)

section Comparison

local instance laurentAlgebra : Algebra L(N) Tₚ := d.toTp.toAlgebra
local instance padicAlgebra : Algebra ℤ_[p.val] Tₚ := (padicScalars d).toAlgebra

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The natural family before
change of algebraically closed fields, with the actual integral étale pullback. -/
structure Comparison where
  beta : ∀ {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g), IsProper g → ∀ n : ℕ,
    (Tₚ ⊗[L(N)] QY g s n) ≃ₗ[Tₚ] (Tₚ ⊗[ℤ_[p.val]] etaleCohomology p g n)
  natural : ∀ {X Y : Over Base(N)} (s : Smooth X.hom) (t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (n : ℕ) (f : X ⟶ Y),
    (beta X.hom s hX n).toLinearMap ∘ₗ (fQStar s t n f).baseChange Tₚ =
      (etalePullback p n f).baseChange Tₚ ∘ₗ (beta Y.hom t hY n).toLinearMap

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Forgetting naturality gives the
objectwise input to the descent theorem at the specified prime. -/
theorem crystalline_etale_periods (c : Comparison d)
    {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (hZ : IsProper g) (n : ℕ) :
    HasEtalePeriods g n (QY g s n) p d.hpN :=
  ⟨d.nonunit, d.adic, d.ε, d.hε, ⟨c.beta g s hZ n⟩⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Right exactness and the square
(I.3.5.3.6) give the comparison on the two integral cokernels. The conclusion
applies to every pullback characterized by the chosen projections. -/
theorem crystalline_etale_cokernel_of_projections (c : Comparison d) {X Y : Over Base(N)}
    (s : Smooth X.hom) (t : Smooth Y.hom) (n : ℕ) (f : X ⟶ Y)
    (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (b : etaleCohomology p Y.hom n →ₗ[ℤ_[p.val]] etaleCohomology p X.hom n)
    (hb : IsChosenPullback p n f b) :
    letI : Algebra D(N) Tₚ := ((algebraMap d.W Tₚ).comp d.dw).toAlgebra
    Nonempty ((Tₚ ⊗[D(N)] (cohomologyD X.hom s n ⧸ (qPullback s t n f).range)) ≃ₗ[Tₚ]
      (Tₚ ⊗[ℤ_[p.val]] (etaleCohomology p X.hom n ⧸ b.range))) := by
  let : Algebra D(N) Tₚ := ((algebraMap d.W Tₚ).comp d.dw).toAlgebra
  have : IsScalarTower D(N) L(N) Tₚ := IsScalarTower.of_algebraMap_eq' d.toTp_comp
  let a := quotSquare _ _ _ _ (alpha_natural p n f b hb)
  exact ⟨twoStep (L := L(N)) (qPullback s t n f) (etalePullback p n f)
    (c.beta Y.hom t hY n) (c.beta X.hom s hX n) (c.natural s t hX hY n f) ≪≫ₗ
      a.baseChange ℤ_[p.val] Tₚ _ _⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The same natural comparison
gives the cokernel identification in the chosen coordinates. -/
theorem crystalline_etale_cokernel (c : Comparison d) {X Y : Over Base(N)}
    (s : Smooth X.hom) (t : Smooth Y.hom) (n : ℕ) (f : X ⟶ Y)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) :
    letI : Algebra D(N) Tₚ := ((algebraMap d.W Tₚ).comp d.dw).toAlgebra
    Nonempty ((Tₚ ⊗[D(N)] (cohomologyD X.hom s n ⧸ (qPullback s t n f).range)) ≃ₗ[Tₚ]
      (Tₚ ⊗[ℤ_[p.val]] (etaleCohomology p X.hom n ⧸ (chosenPullback p n f).range))) :=
  crystalline_etale_cokernel_of_projections d c s t n f hX hY _
    (chosenPullback_spec p n f)

end Comparison

end Periods

end Masullo.Complete.BettiLattices.ProperBeta
