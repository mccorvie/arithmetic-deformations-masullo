module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Derived

/-!
# Derived transport of augmented comparisons

Paper: Complete I.3.5.3.1, pp. 102–103. A commutative square of roofs becomes a square of comparisons after localization. Only the augmentations need be inverted.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

open ComplexShape HomologicalComplex₂.TotalMap

variable {X Y : Type*} [Category* X] [Category* Y] [Abelian X] [Abelian Y] (F : X ⥤ Y) [F.Additive]

local notation "Ch" B:max => CochainComplex B ℤ
local notation "ch" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

local notation "φ" G:max => Functor.mapDerivedCategoryFactors G
local notation "R" G:max => Functor.mapDerivedCategory G

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Evaluate an inverse augmentation using a specified map on ordinary sections. -/
theorem compareColumn {P T S : Ch X} {P₁ T₁ L : Ch Y}
    (b : P ⟶ T) (b₁ : P₁ ⟶ T₁) (a : S ⟶ T)
    (e : Q.obj S ≅ Q.obj T) (he : e.hom = Q.map a)
    (c : P₁ ⟶ (ch F).obj P) (t : T₁ ⟶ (ch F).obj T)
    (r : L ⟶ T₁) (π : L ⟶ (ch F).obj S) (z : Q.obj P₁ ⟶ Q.obj L)
    (h₁ : b₁ ≫ t = c ≫ (ch F).map b) (h₂ : r ≫ t = π ≫ (ch F).map a)
    (hz : z ≫ Q.map r = Q.map b₁) :
    Q.map c ≫ (φ F).inv.app P ≫ (R F).map (Q.map b ≫ e.inv) =
      z ≫ Q.map π ≫ (φ F).inv.app S := by
  rw [← cancel_mono ((R F).map e.hom), Category.assoc, Category.assoc, ← Functor.map_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, factor_natural,
    Category.assoc, Category.assoc, he, factor_natural, ← Q.map_comp_assoc, h₁.symm,
    ← Q.map_comp_assoc π, ← h₂, Q.map_comp r, Category.assoc, ← Category.assoc z, hz,
    Q.map_comp, Category.assoc]

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
