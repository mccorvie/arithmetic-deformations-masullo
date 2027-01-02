module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAugmentValue

/-!
# Invariance of the Čech test under isomorphisms of nerves

Paper: Complete I.3.5.3.1, pp. 102–103. For a fixed complex of presheaves, evaluation along an isomorphism of simplicial objects commutes with every map of complexes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]
local notation "V" => (ModuleCat A : Type 2)
local notation "Ch" B:max => CochainComplex B ℤ
local notation "sing" B:max => HomologicalComplex.single B (ComplexShape.up ℤ) 0
local notation "emb" => ComplexShape.embeddingUpNat


open scoped Simplicial
open HomologicalComplex
variable {B : Type 1} [Category.{0} B]

variable (K : Ch (Cᵒᵖ ⥤ ModuleCat.{1} A))
    {P R : SimplicialObject C}

local notation "ev" => CategoryTheory.evaluation Cᵒᵖ V
local notation "leg" u:max => NatTrans.app
  (NatTrans.mapHomologicalComplex (CategoryTheory.Functor.map (ev) u) (ComplexShape.up ℤ)) K

private def nerveValueIso (e : P ≅ R) : nerveValues K P ≅ nerveValues K R :=
  NatIso.ofComponents (fun n =>
    { hom := leg ((e.inv.app (op n)).op)
      inv := leg ((e.hom.app (op n)).op)
      hom_inv_id := HomologicalComplex.hom_ext _ _ fun i => by
        change (K.X i).map _ ≫ (K.X i).map _ = 𝟙 _
        erw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id, CategoryTheory.Functor.map_id]
      inv_hom_id := HomologicalComplex.hom_ext _ _ fun i => by
        change (K.X i).map _ ≫ (K.X i).map _ = 𝟙 _
        erw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id, CategoryTheory.Functor.map_id] })
    (fun σ => HomologicalComplex.hom_ext _ _ fun i => by
      change (K.X i).map _ ≫ (K.X i).map _ = (K.X i).map _ ≫ (K.X i).map _
      erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp, ← op_comp, e.inv.naturality σ.op])

variable {K} {L : Ch (Cᵒᵖ ⥤ ModuleCat.{1} A)} (g : K ⟶ L)

theorem nerveValuesMap_iff (e : P ≅ R) {H : Type*} [Category* H] (W : DerivedCategory V ⥤ H) :
    IsIso (W.map (Q.map (cechTotal.map (nerveValuesMap P g)))) ↔
      IsIso (W.map (Q.map (cechTotal.map (nerveValuesMap R g)))) := by
  have h : nerveValuesMap P g ≫ (nerveValueIso L e).hom =
      (nerveValueIso K e).hom ≫ nerveValuesMap R g :=
    NatTrans.ext (funext fun n =>
      HomologicalComplex.hom_ext _ _ fun i => ((g.f i).naturality (e.inv.app (op n)).op).symm)
  let F := cechTotal ⋙ Q ⋙ W
  have d := congrArg F.map h
  rw [F.map_comp, F.map_comp] at d
  change IsIso (F.map (nerveValuesMap P g)) ↔ IsIso (F.map (nerveValuesMap R g))
  rw [← isIso_comp_right_iff _ (F.map (nerveValueIso L e).hom), d, isIso_comp_left_iff]

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
