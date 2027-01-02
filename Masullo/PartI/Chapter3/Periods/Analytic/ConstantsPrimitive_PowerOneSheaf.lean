module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PowerOneScalar
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryPrime

/-!
# Frobenius on the restricted period sheaf

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The p-adic scalar identity makes Frobenius a genuine morphism over
the smaller ring. Its sections are the p-power maps.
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



/-- The semilinear Frobenius as a morphism over the p-adic integers. -/
@[expose] def firstFrobenius : (B).obj W ⟶ (B).obj W where
  hom :=
    { app := fun V => overMap ((periodAction p F b 1 V).comp f)
        ((periodAction p F b 1 V).comp f) (onePower p (a V))
        (RingHom.ext fun z => onePower_padic p (a V) ((b.app V).hom.comp f) z)
      naturality := fun U V g => by
        apply ConcreteCategory.hom_ext
        intro x
        let y : TruncatedWittVector p 1 (F.obj.obj U) := x
        have hy := map_pow (TruncatedWittVector.map 1 (F.obj.map g).hom) y p
        exact hy.symm }

theorem firstFrobenius_apply (V : (objects S).FullSubcategoryᵒᵖ)
    (x : TruncatedWittVector p 1 (F.obj.obj V)) :
    (firstFrobenius S p F a b f).hom.app V x = x ^ p := rfl

theorem firstFrobenius_iso (hF : ∀ V, PerfectRing (F.obj.obj V) p) :
    IsIso (firstFrobenius S p F a b f) := by
  let v := firstFrobenius S p F a b f
  have hi (V : (objects S).FullSubcategoryᵒᵖ) : IsIso (v.hom.app V) := by
    have := hF V
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (onePower_bijective p (a V))
  have : IsIso ((sheafToPresheaf (ProEtaleSite S) (ModuleCat.{1} R)).map v) :=
    NatIso.isIso_of_isIso_app v.hom
  exact isIso_of_reflects_iso v (sheafToPresheaf _ _)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
