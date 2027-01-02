module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TorsionExtension

/-!
# Changing a uniform bound on a torsion group

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A divisibility on the special fibre is sufficient. No power divisibility
between the two parameters in the full Witt ring is assumed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory ModuleCat

universe u v w
variable {A : Type u} [CommRing A] (t : A) {X Y Z : ModuleCat.{v} A}


/-- Transfer across an isomorphism of the cohomology groups. -/
theorem finiteApproximation_iso (e : X ≅ Y) (h : finiteApproximation t X) :
    finiteApproximation t Y := by
  obtain ⟨P,hP,n,hn⟩ := h
  refine ⟨P.map e.hom.hom,hP.map _,n,fun y => ⟨_,hn (e.inv.hom y),?_⟩⟩
  rw [map_smul]
  change t ^ n • (e.inv ≫ e.hom).hom y = _
  rw [e.inv_hom_id]
  rfl

/-- Change the annihilator parameter if a power is a multiple modulo a
scalar which already annihilates the entire module. -/
theorem finiteApproximation_change {Y : Type v} [AddCommGroup Y] [Module A Y]
    (s p : A) (hk : ∀ y : Y, p • y = 0)
    (hd : ∃ m : ℕ, ∃ r : A, p ∣ s ^ m - t * r) (h : finiteApproximation t Y) :
    finiteApproximation s Y := by
  obtain ⟨P,hP,n,hn⟩ := h
  obtain ⟨m,r,a,e⟩ := hd
  have hmul (y : Y) : s ^ m • y = (t*r) • y := by
    rw [← sub_eq_zero,← sub_smul,e,mul_smul,hk]
  have hpow (y : Y) (k : ℕ) : (s ^ m) ^ k • y = (t*r) ^ k • y := by
    induction k with
    | zero => rw [pow_zero,pow_zero]
    | succ k ih => rw [pow_succ',pow_succ' (t*r),mul_smul,mul_smul,ih,hmul]
  refine ⟨P,hP,m*n,fun y => ?_⟩
  rw [pow_mul,hpow,mul_pow,mul_smul]
  exact hn _

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
