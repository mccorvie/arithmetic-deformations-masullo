module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsCompletion_Prime

/-!
# Derived completion of the Adams fraction algebra

Paper: Complete Theorem II.3.6.4.1, p. 197. The ordinary ring comes with its usual projection-compatible map from the prime-power fractions.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A] {G : Prism A}
variable {P : Type u} [CommRing P] [Algebra A P]
variable {R : Type*} [CommRing R] [Algebra A R]
variable (Q : DivisionsExact.Presentation G P R) (N : Normalized G)
local notation "F" => Q.fractions N

/-- Paper: Complete Theorem II.3.6.4.1, p. 197. The derived H-completion of F over A
is the ordinary H-adic completion of F in degree zero, compatibly with the canonical map
from F. The comparison respecting this map is unique. -/
theorem derivedCompletion_fractions (p : Nat.Primes) :
    letI := (ground Q N).toAlgebra
    let H := Ideal.span {(p.val : A)} ⊔ G.I
    let fg : H.FG := (Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg
    let K := H.map (ground Q N)
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let X := S.obj (ModuleCat.of A F)
    ∃! e : (completionFunctor H fg).obj X ≅ S.obj (ModuleCat.of A (AdicCompletion K F)),
      (completionUnit H fg).app X ≫ e.hom =
        S.map (ModuleCat.ofHom ((AdicCompletion.of K F).restrictScalars A)) := by
  let := (ground Q N).toAlgebra
  obtain ⟨h,hp⟩ := parameters Q N p
  exact discrete F G.I (p.val : A) _ h hp

end Masullo.ADIV.AllOrders.AdamsCompletion
