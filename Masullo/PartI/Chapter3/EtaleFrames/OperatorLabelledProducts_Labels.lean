module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDerivedLimits_Application

/-!
# Diagrams of individual labelled intersections

Paper: Complete I.3.5.3.1, pp. 102–103. Separate a diagram of finite
products into its factors, retaining all maps between those factors.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

namespace Labelled

variable {C : Type} [SmallCategory C] (P : Cᵒᵖ ⥤ Type)
  {D : Type*} [Category* D]

/-- The individual factor indexed by a label. -/
@[expose] def node (i : C) (x : P.obj (op i)) : P.Elementsᵒᵖ :=
  op (P.elementsMk (op i) x)

variable {i j k : C} {x : P.obj (op i)} {y : P.obj (op j)} {z : P.obj (op k)}

/-- An arrow of factors above a specified label selection. -/
@[expose] def edge (f : i ⟶ j) (h : P.map f.op y = x) : node P i x ⟶ node P j y :=
  Quiver.Hom.op (show P.elementsMk (op j) y ⟶ P.elementsMk (op i) x from ⟨f.op, h⟩)

theorem edge_id (h : P.map (𝟙 i).op x = x) : edge P (𝟙 i) h = 𝟙 _ := rfl

theorem edge_comp (f : i ⟶ j) (g : j ⟶ k) (h : P.map f.op y = x)
    (l : P.map g.op z = y) (m : P.map (f ≫ g).op z = x) :
    edge P (f ≫ g) m = edge P f h ≫ edge P g l := rfl

/-- The discrete subdiagram over an index. -/
@[expose] def fibre (i : C) : Discrete (P.obj (op i)) ⥤ P.Elementsᵒᵖ :=
  Discrete.functor (node P i)

end Labelled

end Masullo.Complete.EInfinity.CechLimit
