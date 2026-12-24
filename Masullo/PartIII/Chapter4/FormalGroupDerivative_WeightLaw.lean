module

public import Masullo.PartIII.Chapter4.FormalGroupDerivative_Spectral
public import Masullo.PartIII.Chapter1.Principalizers.FramedComplex
import Masullo.PartIII.Chapter4.FormalGroupDerivative_WeightLaw_Imports

/-! Formal group weights for Complete (III.4.1.2.4), p. 306.

The formal group addition law bounds the change of the scalar quotient
under translation by `p^n`. Substituting `[p^a](h)` preserves the joint ideal
`(p,h)` and gives the corresponding bound on normalized weights. -/

noncomputable section
namespace Masullo.ADIII.FormalGroupDerivativeAux
open CategoryTheory NumberField

universe u
variable {F : Type*} {H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "PS" => PowerSeries (𝓞 H)
local notation "z" => PowerSeries.X (R := 𝓞 H)

/-- The joint ideal governing the local interpolation in the prime
and the deformation parameter. -/
@[expose] public def primeParameterIdeal (B : Type*) [CommRing B] (p : ℕ) :
    Ideal (PowerSeries B) := Ideal.span {(p : PowerSeries B)} ⊔ Ideal.span {PowerSeries.X}

variable (p : ℕ)
local notation "J" => primeParameterIdeal (𝓞 H) p

private theorem scalar_add (n k : ℕ) :
    M.scalarQuotient (k : 𝓞 F) ∣
      M.scalarQuotient ((n+k : ℕ) : 𝓞 F) - M.scalarQuotient (n : 𝓞 F) := by
  obtain ⟨y,_,hy⟩ := M.law.exists_subst_sub_eq_mul (M.action.act (k : 𝓞 F)).zero_constantCoeff
    (M.action.act (n : 𝓞 F)).zero_constantCoeff
  refine ⟨y,PowerSeries.X_mul_cancel ?_⟩
  rw [mul_sub, ← mul_assoc, (M.scalarQuotient_spec _).1, (M.scalarQuotient_spec _).1,
    (M.scalarQuotient_spec _).1, Nat.cast_add, add_comm, M.action.act_add]
  exact hy

private def atMultiple (q n : ℕ) : PS :=
  (M.scalarQuotient (n : 𝓞 F)).subst (M.action.act (q : 𝓞 F)).toPowerSeries

private theorem scalar_mul (q n : ℕ) :
    M.scalarQuotient ((q*n : ℕ) : 𝓞 F) =
      M.scalarQuotient (q : 𝓞 F) * atMultiple M q n := by
  rw [atMultiple]
  apply PowerSeries.X_mul_cancel
  rw [(M.scalarQuotient_spec _).1,Nat.cast_mul,mul_comm (q : 𝓞 F) _,M.action.act_mul,
    TauCeti.FormalGroupHom.comp_toPowerSeries, ← (M.scalarQuotient_spec (n : 𝓞 F)).1,
    PowerSeries.subst_mul (M.action.act _).hasSubst, PowerSeries.subst_X (M.action.act _).hasSubst,
    ← (M.scalarQuotient_spec (q : 𝓞 F)).1,mul_assoc]

private theorem constant_multiple (q n : ℕ) :
    (atMultiple M q n).constantCoeff = n := by
  refine (PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (M.action.act (q : 𝓞 F)).zero_constantCoeff (M.scalarQuotient (n : 𝓞 F))).trans ?_
  rw [(M.scalarQuotient_spec _).2,map_natCast,map_natCast]

private theorem multiple_zero (q : ℕ) : atMultiple M q 0 = 0 := by
  have hz : M.scalarQuotient 0 = 0 := by
    apply PowerSeries.X_mul_cancel
    rw [(M.scalarQuotient_spec 0).1, M.action.act_zero,mul_zero]
  rw [atMultiple,Nat.cast_zero,hz,PowerSeries.subst_zero]

private theorem multiple_residue (q n : ℕ) :
    atMultiple M q n ≡ (n : PS) [SMOD J] := by
  rw [SModEq.sub_mem]
  apply Ideal.mem_sup_right
  rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,map_sub,constant_multiple,map_natCast,sub_self]

private theorem scalar_pow (n : ℕ) : M.scalarQuotient ((p^n : ℕ) : 𝓞 F) ∈ (J)^n := by
  induction n with
  | zero => rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    rw [pow_succ p,scalar_mul,pow_succ]
    apply Ideal.mul_mem_mul ih
    have he := SModEq.sub_mem.mp (multiple_residue M p (p^n) p)
    have hp : (p : PS) ∈ (J) := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    simpa only [sub_add_cancel] using (J).add_mem he hp

private theorem multiple_period (q n k : ℕ) : atMultiple M q (k+p^n) ≡
    atMultiple M q k [SMOD (J)^n] := by
  let ρ : PS →ₐ[𝓞 H] PS := PowerSeries.substAlgHom (M.action.act (q : 𝓞 F)).hasSubst
  have hρ : Ideal.map ρ (J) ≤ (J) := by
    rw [primeParameterIdeal,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,
      Set.image_singleton,map_natCast]
    refine sup_le le_sup_left (le_trans (Ideal.span_le.mpr ?_) le_sup_right)
    rw [Set.singleton_subset_iff,SetLike.mem_coe,Ideal.mem_span_singleton]
    dsimp only [ρ]
    rw [PowerSeries.coe_substAlgHom]
    rw [PowerSeries.subst_X (M.action.act _).hasSubst,PowerSeries.X_dvd_iff]
    exact (M.action.act _).zero_constantCoeff
  have he : Ideal.map ρ ((J)^n) ≤ (J)^n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hρ n
  rw [SModEq.sub_mem]
  have hu := he (Ideal.mem_map_of_mem ρ
    (Ideal.mem_of_dvd _ (scalar_add M k (p^n)) (scalar_pow M p n)))
  rw [map_sub] at hu
  dsimp only [ρ] at hu
  rw [PowerSeries.coe_substAlgHom] at hu
  exact hu

/-- Paper: Complete (III.4.1.2.4), p. 306. The normalized scalar at
weight `p^a n` is `s_n` evaluated at `[p^a](h)`. Its period modulo the
`k`th power of the joint ideal divides `p^k`. -/
public def scalarWeightLaw (hp : p.Prime) :
    WeightLaw (J) p (fun n ↦ M.scalarQuotient (n : 𝓞 F)) where
  prime := hp
  mem := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  norm a := atMultiple M (p^a)
  mul a := scalar_mul M (p^a)
  zero a := multiple_zero M (p^a)
  residue a := multiple_residue M p (p^a)
  period a := multiple_period M p (p^a)

end Masullo.ADIII.FormalGroupDerivativeAux
