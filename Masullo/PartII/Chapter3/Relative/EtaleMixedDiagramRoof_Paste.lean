module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof

/-!
# Pasting comparisons of derived diagrams

A semilinear map is a morphism into the value of a functor. This lets
us reverse a comparison isomorphism without inverting the scalar map.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof

open CategoryTheory DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v

section Pasting

variable {C D : Type*} [Category* C] [Category* D] (F : D ⥤ C)
  {A B E : C} {P Q T : D} {a : A ⟶ F.obj P} {b : B ⟶ F.obj Q} {e : E ⟶ F.obj T}

/-- Naturality of a composite of comparison isomorphisms. -/
theorem paste (i : A ≅ B) (j : P ≅ Q) (k : B ≅ E) (l : Q ≅ T)
    (h : i.hom ≫ b = a ≫ F.map j.hom) (g : k.hom ≫ e = b ≫ F.map l.hom) :
    (i ≪≫ k).hom ≫ e = a ≫ F.map (j ≪≫ l).hom := by
  rw [Iso.trans_hom, Category.assoc, g, ← Category.assoc, h, Category.assoc,
    Iso.trans_hom, F.map_comp]

/-- Reverse the comparison isomorphisms, keeping the change of ring fixed. -/
theorem reverse (i : A ≅ B) (j : P ≅ Q) (h : i.hom ≫ b = a ≫ F.map j.hom) :
    i.inv ≫ a = b ≫ F.map j.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, ← F.map_comp,
    Iso.hom_inv_id, F.map_id, Category.comp_id]

end Pasting

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule

variable {K L : Type v} [Category.{u} K] [Category.{u} L]
  {R S : Type u} [CommRing R] [CommRing S] [EssentiallySmall.{u} K] [EssentiallySmall.{u} L]
  {X Y : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
  {U V : CochainComplex.Plus (L ⥤ ModuleCat.{u} S)}
  {w : L ⥤ K} {σ : R →+* S}

/-- Naturality of a comparison that is already expressed in integer degrees. -/
theorem compare_square (i : X ⟶ Y) (j : U ⟶ V) (hi : QuasiIso i.hom) (hj : QuasiIso j.hom)
    (s : (pullDiagram w R).mapCochainComplexPlus.obj X ⟶
      (restrictDiagram σ L).mapCochainComplexPlus.obj U)
    (t : (pullDiagram w R).mapCochainComplexPlus.obj Y ⟶
      (restrictDiagram σ L).mapCochainComplexPlus.obj V)
    (h : (pullDiagram w R).mapCochainComplexPlus.map i ≫ t =
      s ≫ (restrictDiagram σ L).mapCochainComplexPlus.map j) :
    (compare i hi).hom ≫ derivedChange t =
      derivedChange s ≫ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map (compare j hj).hom :=
  derivedChange_square s t i j h

end Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof
