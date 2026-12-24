module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Milnor
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Formal

/-!
# Comparing the two analytic cohomologies

The module-valued derived inverse limit on the rigid site and the
abelian-group Milnor construction on the generic cover are distinguished
throughout. Only compatibility on finite projections is required.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "Tₚ" => Localization.Away d.μ
local notation "Oₚ" => (Masullo.ADII.Scholze.valuationRing ℂ_[p.val])
local notation "Rₚ" => (ULift ℤ_[p.val] : Type 1)
local notation "H₁(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
local instance padicRealization : Algebra ℤ_[p.val] Tₚ := (ProperBeta.padicScalars d).toAlgebra
local instance laurentRealization : Algebra L(N) Tₚ := d.toTp.toAlgebra
local notation "TpE(" g "," n ")" => Tₚ ⊗[ℤ_[p.val]] etaleCohomology p g n
local notation "TpV(" g "," n ")" => Tₚ ⊗[L(N)] VY g n
local notation "TpQ(" g "," s "," n ")" => Tₚ ⊗[L(N)] QY g s n

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom)


open IntegralEtale
attribute [local instance] HasExt.standard

section Linearity

private theorem killed (n k : ℕ) (y : etaleCohomology p g n) :
    actualPi p g n k ((p.val ^ k : ℕ) • y) = 0 := by
  have he : IntegralEtale.scale p k ((p.val : ℤ_[p.val]) ^ k) = 0 := by
    apply AddCommGrpCat.ext
    intro a
    apply ULift.ext
    change PadicInt.toZModPow k ((p.val : ℤ_[p.val]) ^ k) * a.down = 0
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p.val], Nat.cast_pow, actualPi_smul, he, Functor.map_zero]
  rfl

/-- An additive map into the separated integral étale module is
automatically linear by approximation modulo every power of p. -/
theorem etale_linear {M : Type*} [AddCommGroup M] [Module ℤ_[p.val] M]
    (n : ℕ) (a : M ≃+ etaleCohomology p g n) (r : ℤ_[p.val]) (x : M) :
    a (r • x) = r • a x := by
  apply actualPi_ext p g n
  intro k
  let m := (PadicInt.toZModPow k r).val
  have h : r - (m : ℤ_[p.val]) ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  obtain ⟨b,hb⟩ := h
  rw [sub_eq_iff_eq_add.mp hb, add_smul, add_smul, mul_smul, mul_smul,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_add, map_nsmul, map_nsmul,
    map_add, map_add, killed, killed]

end Linearity

/-- Compatibility required of the change of sites and forgetful functors.
Here `integralH` is computed by the derived limit of towers of modules on
the rigid site, and `genericH` by the Milnor triangle in abelian groups. -/
structure Realization where
  identify : ∀ {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g), IsProper g → ∀ n : ℕ,
    integralH d g s n ≃+ genericH d g s n
  natural : ∀ {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (n k : ℕ)
    (x : integralH d Y.hom v n),
    genericPi d X.hom u n k (identify X.hom u hX n (integralPull d u v hY f n x)) =
      finitePullback d u v f k n (genericPi d Y.hom v n k (identify Y.hom v hY n x))

variable (R : Realization d)

/-- Integral comparison, with linearity deduced from the finite coordinates. -/
def etaleToIntegral (h : IsProper g) (n : ℕ) :
    etaleCohomology p g n ≃ₗ[ℤ_[p.val]] integralH d g s n :=
  let a := (R.identify g s h n).trans (genericEquiv d g s n h).symm
  (a.toLinearEquiv (etale_linear g n a)).symm

theorem etaleToIntegral_pi (h : IsProper g) (n k : ℕ) (x : etaleCohomology p g n) :
    genericPi d g s n k (R.identify g s h n (etaleToIntegral d g s R h n x)) =
      analyticPi d g s k n x := by
  change genericPi d g s n k (R.identify g s h n
    ((R.identify g s h n).symm (genericEquiv d g s n h x))) = _
  rw [AddEquiv.apply_symm_apply, genericEquiv_pi]

theorem etaleToIntegral_natural (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y)
    (n : ℕ) (x : etaleCohomology p Y.hom n) :
    etaleToIntegral d X.hom u R hX n (IntegralEtale.etalePullback p n f x) =
      integralPull d u v hY f n (etaleToIntegral d Y.hom v R hY n x) := by
  apply (R.identify X.hom u hX n).injective
  apply genericPi_ext d X.hom u n hX
  intro k
  rw [etaleToIntegral_pi, analyticPi_natural, R.natural, etaleToIntegral_pi]

/-- Paper: Complete I.3.5.3.2, p. 103. The right side of the comparison
through the localized canonical arrow and the formal generic fibre. -/
def etaleToFormalLocalized (h : IsProper g) (n : ℕ) :
    TpE(g,n) ≃ₗ[Tₚ] formalH d g s h n :=
  (etaleToIntegral d g s R h n).baseChange ℤ_[p.val] Tₚ _ _ ≪≫ₗ modelIso d g s h n

theorem etaleToFormalLocalized_natural (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (f : X ⟶ Y) (n : ℕ) (x : TpE(Y.hom,n)) :
    etaleToFormalLocalized d X.hom u R hX n ((IntegralEtale.etalePullback p n f).baseChange Tₚ x) =
      formalPull d u v hX hY f n (etaleToFormalLocalized d Y.hom v R hY n x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    change modelIso d X.hom u hX n (a ⊗ₜ[ℤ_[p.val]] etaleToIntegral d X.hom u R hX n
      (IntegralEtale.etalePullback p n f x)) = _
    rw [etaleToIntegral_natural d u v R hX hY]
    exact modelIso_natural d u v hX hY f n (a ⊗ₜ[ℤ_[p.val]] etaleToIntegral d Y.hom v R hY n x)

/-- The localized étale side is `modelIso` after scalar extension of `etaleToIntegral`. -/
theorem etaleToFormalLocalized_apply (h : IsProper g) (n : ℕ) (x : TpE(g,n)) :
    etaleToFormalLocalized d g s R h n x =
      modelIso d g s h n ((etaleToIntegral d g s R h n).baseChange ℤ_[p.val] Tₚ _ _ x) :=
  by rfl

end Masullo.Complete.BettiLattices.ProperBetaBMS57
