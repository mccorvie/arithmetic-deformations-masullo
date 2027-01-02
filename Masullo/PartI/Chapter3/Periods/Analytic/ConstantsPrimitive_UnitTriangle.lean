module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TriangleFive
public import StacksFrontier.Homology.DerivedIndexing.UnitSingleDelta

/-!
# The comparison of coefficient triangles

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The unit to the right derived direct image respects the connecting
maps. No exactness of the underived direct image is required.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Pretriangulated ConstantsArrow DerivedCategory.Plus
open Stacks.DerivedIndexing
attribute [local instance] HasDerivedCategory.standard Functor.commShiftRightDerivedFunctorPlus
  Functor.isTriangulated_rightDerivedFunctorPlus
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
    [EnoughInjectives C] [EnoughInjectives D] (P : D ⥤ C) [P.Additive]
local notation "I(" C ")" => DerivedCategory.Plus.singleFunctor C 0

/-- Compose the comparison of sheaves with the unit into the derived
direct image. -/
@[expose] def directToDerived {X : C} {Y : D} (a : X ⟶ P.obj Y) :
    (I(C)).obj X ⟶ P.rightDerivedFunctorPlus.obj ((I(D)).obj Y) :=
  (I(C)).map a ≫ (rightDerivedPlusUnitSingle P).app Y

theorem directToDerived_square {X X' : C} {Y Y' : D} (a : X ⟶ P.obj Y)
    (b : X' ⟶ P.obj Y') (u : X ⟶ X') (v : Y ⟶ Y')
    (w : u ≫ b = a ≫ P.map v) :
    (I(C)).map u ≫ directToDerived P b =
      directToDerived P a ≫ P.rightDerivedFunctorPlus.map ((I(D)).map v) := by
  unfold directToDerived
  rw [← Functor.map_comp_assoc, w, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg ((I(C)).map a ≫ ·) ((rightDerivedPlusUnitSingle P).naturality v)

/-- A morphism into a direct image gives a morphism between the
distinguished triangles attached to the coefficient sequences. -/
@[expose] def coefficientTriangle {S : ShortComplex C} {T : ShortComplex D}
    (hS : S.ShortExact) (hT : T.ShortExact) (a : S ⟶ T.map P) :
    Triangle.mk ((I(C)).map S.f) ((I(C)).map S.g) (singleδPlus hS) ⟶
      P.rightDerivedFunctorPlus.mapTriangle.obj
        (Triangle.mk ((I(D)).map T.f) ((I(D)).map T.g) (singleδPlus hT)) where
  hom₁ := directToDerived P a.τ₁
  hom₂ := directToDerived P a.τ₂
  hom₃ := directToDerived P a.τ₃
  comm₁ := directToDerived_square P a.τ₁ a.τ₂ S.f T.f a.comm₁₂.symm
  comm₂ := directToDerived_square P a.τ₂ a.τ₃ S.g T.g a.comm₂₃.symm
  comm₃ := singleδPlus_comp_unitSingle P hS hT a

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
