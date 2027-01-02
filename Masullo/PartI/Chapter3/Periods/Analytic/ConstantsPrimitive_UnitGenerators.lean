module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Arrow

/-!
# Generators under scalar extension

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Keep track of the image of the original constants under the transpose.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory ModuleCat

universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (X : ModuleCat.{u} R)

local notation "E" => extendScalars f
local notation "adj" => extendRestrictScalarsAdj f

/-- The scalar adjunction unit as a homomorphism of underlying additive groups. -/
@[expose] def unitAdd : X →+ (E).obj X :=
  ((adj).unit.app X).hom.toAddMonoidHom

variable {X}

/-- Evaluation on the original additive group recovers the actual comparison map. -/
theorem transpose_unitAdd {Y : ModuleCat.{u} A} (g : X ⟶ (restrictScalars f).obj Y)
    (x : X) : ((adj).homEquiv X Y).symm g (unitAdd f X x) = (g x : Y) := by
  have h := ((adj).homEquiv X Y).apply_symm_apply g
  exact congrArg (fun u : X ⟶ (restrictScalars f).obj Y => (u x : Y)) h

/-- Additive generators of the source yield module generators after extension. -/
theorem extended_coordinates {ι : Type*} [Fintype ι] (b : ι → X)
    (hb : ∀ x : X, ∃ n : ι → ℕ, x = ∑ i, n i • b i) (z : (E).obj X) :
    ∃ c : ι → A, ∑ i, c i • unitAdd f X (b i) = z := by
  let N := Submodule.span A (Set.range (fun i => unitAdd f X (b i)))
  rw [← Submodule.mem_span_range_iff_exists_fun A]
  have hu (x : X) : unitAdd f X x ∈ N := by
    obtain ⟨m, hm⟩ := hb x
    rw [hm, map_sum]
    refine N.sum_mem (fun i _ => ?_)
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul A]
    exact N.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  let := f.toAlgebra
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    let s : A := r
    have h := N.smul_mem s (hu x)
    have he := ExtendScalars.smul_tmul f (M := X) s 1 x
    rw [mul_one s] at he
    exact he ▸ h
  | add x y h k => exact N.add_mem h k

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
