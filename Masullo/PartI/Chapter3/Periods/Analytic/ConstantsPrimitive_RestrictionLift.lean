module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TransferComparison

/-!
# Lifting a restricted module isomorphism

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Commuting with the action of each scalar recovers linearity over
the target ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow TiltedCech

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "Δ(" C ")" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)


variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
local notation "W" => (ModuleCat.restrictScalars f : (ModuleCat S : Type 2) ⥤ (ModuleCat R : Type 2))

/-- A change of target seen after restriction comes from an isomorphism
of the original modules if it commutes with all scalar actions. -/
theorem lift_restricted {M N : ModuleCat.{1} S} (z : (W).obj M ≅ (W).obj N)
    (h : ∀ r : S, (W).map (r • 𝟙 M) ≫ z.hom = z.hom ≫ (W).map (r • 𝟙 N)) :
    ∃ u : M ≅ N, (W).map u.hom = z.hom := by
  let g : M ⟶ N := ModuleCat.ofHom
    { toFun := fun x => z.hom x
      map_add' := fun x y => z.hom.hom.map_add x y
      map_smul' := fun r x => ConcreteCategory.congr_hom (h r) x }
  have w : (W).map g = z.hom := by
    ext
    rfl
  have : IsIso ((W).map g) := w.symm ▸ (inferInstance : IsIso z.hom)
  have := isIso_of_reflects_iso g (W)
  exact ⟨asIso g, w⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
