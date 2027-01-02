module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PowerOneSheaf
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinarySections

/-!
# Scalar and constant formulas on the length-one sheaf

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The constant morphism is the transpose of the section map on the
terminal object. That section map consists of elements fixed by the
p-power map, including when the ring of sections is zero.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow TiltedCech

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (p : ℕ) [Fact p.Prime] (F : Sheaf (ProEtaleSite S) CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf p F).obj)
    (f : ULift.{1} ℤ_[p] →+* A)

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "W" => periodTrunc p F a b 1
local notation "B" => sheafCompose (ProEtaleSite S) (ModuleCat.restrictScalars f :
  (ModuleCat A : Type 2) ⥤ (ModuleCat R : Type 2))



local notation "φ" => firstFrobenius S p F a b f
local notation "adj" => constantSheafAdj (EtaleSite S) (ModuleCat R : Type 2)
  (terminalIsTerminal (C := C))
local notation "U" => op (Functor.obj (ν S) (⊤_ C))

theorem firstFrobenius_fixed :
    restrictedFinite S p F a b f 1 ≫ (directImage S R).map φ =
      restrictedFinite S p F a b f 1 := by
  apply ((adj).homEquiv _ _).injective
  erw [(adj).homEquiv_naturality_right (restrictedFinite S p F a b f 1)
    ((directImage S R).map φ), restrictedFinite, Equiv.apply_symm_apply]
  apply ConcreteCategory.hom_ext
  intro x
  exact onePower_finiteScalar p (a U) x

theorem firstFrobenius_smul (σ : A →+* A)
    (hσ : ∀ V (r : A), periodAction p F b 1 V (σ r) = (periodAction p F b 1 V r) ^ p)
    (r : A) :
    (B).map (r • 𝟙 W) ≫ φ = φ ≫ (B).map (σ r • 𝟙 W) := by
  ext V x
  let y : TruncatedWittVector p 1 (F.obj.obj V) := x
  change (periodAction p F b 1 V r * y) ^ p = periodAction p F b 1 V (σ r) * y ^ p
  rw [hσ, mul_pow]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
