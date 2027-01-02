module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PowerAfterSections

/-!
# Integral décalage estimate on the actual global sections functor

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The scalar action on global sections is the one induced by the
underlying presheaf and its limit over the given site.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

open Stacks.Cohomology.SiteCohomologyPresheaf

variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)
    (A : Type 1) [CommRing A]

local instance globalSectionGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

local notation "M" => (ModuleCat A : Type 2)
local notation "S" => Sheaf J M

/-- For any bounded below input, a power of t on derived global
sections factors through derived global sections of décalage in the
same degree. The exponent may depend on the degree. -/
theorem global_factor (t : A) (X : DerivedCategory S) (hx : DerivedCategory.TStructure.t.plus X)
    (i : ℤ) :
    powerFactor t ((homologyFunctor M i).obj ((RΓ J A).obj X))
      ((homologyFunctor M i).obj ((RΓ J A).obj ((Lη J A t).obj X))) := by
  obtain ⟨b,hb⟩ := hx
  let : HasLimitsOfShape Bᵒᵖ M := hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let L := (lim : (Bᵒᵖ ⥤ M) ⥤ M)
  let : L.Additive := Functor.additive_of_preserves_binary_products _
  have : L.Linear A := limit_linear (B := Bᵒᵖ)
  have : (sheafToPresheaf J M).Linear A := by
    rw [Functor.linear_iff]
    intro Y r
    rfl
  rw [RΓ_def]
  exact sections_factor J A t (sheafToPresheaf J M ⋙ L) X b i

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power
