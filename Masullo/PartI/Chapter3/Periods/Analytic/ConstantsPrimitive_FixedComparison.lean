module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_UnitGenerators
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_LocalizedDimension

/-!
# Integral comparison from a localized Artin–Schreier sequence

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The finite approximation supplies a uniform annihilator in addition to
finite dimension on the generic fibre. Inverse Frobenius removes its exponent.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory ModuleCat

universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    {X : ModuleCat.{u} R} {Y : ModuleCat.{u} A}

local notation "E" => extendScalars f
local notation "adj" => extendRestrictScalarsAdj f

variable {K : Type v} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V : Type w} [AddCommGroup V] [Module K V]

/-- Evaluation of a scalar-extended map on integral constants. -/
@[expose] def onConstants (q : (E).obj X ⟶ Y) : X →+ Y :=
  q.hom.toAddMonoidHom.comp (unitAdd f X)

/-- Localize the integral comparison. If Artin–Schreier identifies the
constants with the fixed vectors, the original scalar extension has zero
kernel and cokernel annihilated by every x satisfying the indicated
power-divisibility and Frobenius equations. -/
theorem almost_of_fixed (q : (E).obj X ⟶ Y)
    (π : A →+* K) (hπ : ∀ a, π a = 0 → (p : A) ∣ a) (t : A) (h₀ : π t ≠ 0)
    (hd : ∀ z : K, ∃ (n : ℕ) (a : A), π a = π t ^ n * z)
    (ρ : Y →+ V) (hρ : ∀ a y, ρ (a • y) = π a • ρ y)
    (hV : ∀ v : V, ∃ (n : ℕ) (y : Y), ρ y = π t ^ n • v)
    (ht : ∀ y, ρ y = 0 → ∃ n : ℕ, t ^ n • y = 0) (hf : finiteApproximation t Y)
    (σ : A →+* A) (hσ : Function.Surjective σ)
    (F : Y →+ Y) (hF : Function.Injective F) (hs : ∀ a y, F (a • y) = σ a • F y)
    (hfix : ∀ x, F (onConstants f q x) = onConstants f q x)
    (T : V →ₛₗ[iterateFrobenius K p 1] V) (hT : Function.Injective T)
    (hcomp : ∀ y, T (ρ y) = ρ (F y))
    (hin : Function.Injective (ρ.comp (onConstants f q)))
    (hlift : ∀ v, T v = v → ∃ x, ρ (onConstants f q x) = v)
    (x : A) (hx : σ x = x ^ p) (hx' : ∃ k : ℕ, t ∣ x ^ k) :
    killsDefect x q := by
  have := finite_localized π ρ t h₀ hρ hV hf
  let j := ρ.comp (onConstants f q)
  have hj (y : X) : T (j y) = j y := by
    rw [show j y = ρ (onConstants f q y) from rfl, hcomp, hfix]
  obtain ⟨b,u,hu,he⟩ := fixed_generators p T hT j hin hj hlift
  let w := fun i => unitAdd f X (u i)
  have hc : ∀ i, ρ (q.hom (w i)) = b i := hu
  have hg := extended_coordinates f u he
  constructor
  · intro z hz
    rw [kernel_zero π ρ p hπ hρ (unitAdd f X) q.hom j hin b u hc hg z hz, smul_zero]
  have hs' := range_saturated σ F hσ hF hs q.hom w (fun i => hfix (u i)) hg
  have hn := uniform_power t (LinearMap.range q.hom) hf
    (multiple_in_range π ρ t hρ hd ht q.hom b w hc)
  exact annihilate_of_power t (LinearMap.range q.hom) σ F p hs hs' hn x hx hx'

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
