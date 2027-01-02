module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenKummer_Coefficient

/-!
# Inverting an evaluated augmentation after applying a functor

Paper: Complete I.3.5.3.1, pp. 102–103. The test on the total of the map of complexes of values follows directly from invertibility on the Čech comparison followed by the induced map on derived sections.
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

open FixedCech ComplexShape
attribute [local instance 2000] frameSheafify frameGrothendieck
variable (N : SimplicialObject C) {J : GrothendieckTopology C}
local notation "P" => (Cᵒᵖ ⥤ V)
local notation "S" => Sheaf J V
local notation "ch" F:max => CategoryTheory.Functor.mapHomologicalComplex F (up ℤ)
local notation "tot" => HomologicalComplex₂.totalFunctor V (up ℤ) (up ℤ) (up ℤ)
local notation "rows" => FixedCech.cech J (Functor.rightOp N) A ⋙ embeddingUpNat.extendFunctor V
local notation "read" => Ordinary.evaluate N A
local notation "forgetSheaf" => sheafToPresheaf J V
variable {M : Cᵒᵖ ⥤ ModuleCat.{1} A} {L : Sheaf J (ModuleCat.{1} A)}
  {K : CochainComplex (Sheaf J (ModuleCat.{1} A)) ℤ}
  (v : M ⟶ L.obj) (g : (single _ (up ℤ) 0).obj L ⟶ K)

theorem values_fromSections
    (hv : ∀ n, IsIso (v.app (N.rightOp.obj n)))
    {U : C} (π : ∀ n : ℕ, Fin (n + 1) → ((N.rightOp.obj ⦋n⦌).unop ⟶ U))
    (h : ∀ n, IsPower (π n)) (hd : FixedCech.faces N.rightOp π)
    (hu : J.CoversTop (fun _ : Unit => U))
    (b : ℤ) [K.IsStrictlyGE b] [∀ n, Injective (K.X n)]
    {H : Type*} [Category* H] (W : DerivedCategory V ⥤ H) :
    IsIso (W.map (Q.map (cechTotal.map (nerveValuesMap N ((sing P).map v ≫ presheafLift g))))) ↔
      IsIso (W.map (fromCech N.rightOp π J A h hd hu L ≫
        (RΓ J A).map ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app L ≫ Q.map g))) :=
  (values_lift N v g hv W).trans
    (isIso_map_fromCech_comp_iff N.rightOp π J A h hd hu L b g W).symm

private theorem values_zero (he : ∀ n, (⊥ : Sieve (N.rightOp.obj n).unop) ∈ J _) :
    IsIso ((Ordinary.values J N A).map g) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => ?_
  have hz (U : Sheaf J (ModuleCat.{1} A)) : IsZero (U.obj.obj (N.rightOp.obj n)) :=
    (IsZero.iff_id_eq_zero _).mpr
      (U.property.hom_ext ⟨⊥, he n⟩ _ _ fun t => False.elim t.hf)
  let a := ((Ordinary.values J N A).map g).app n
  have hi (i : ℤ) : IsIso (a.f i) :=
    ⟨0, (hz (((sing S).obj L).X i)).eq_of_src _ _, (hz (K.X i)).eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components a

theorem values_empty
    (hv : ∀ n, IsIso (v.app (N.rightOp.obj n)))
    (he : ∀ n, (⊥ : Sieve (N.rightOp.obj n).unop) ∈ J _)
    {H : Type*} [Category* H] (W : DerivedCategory V ⥤ H) :
    IsIso (W.map (Q.map (cechTotal.map (nerveValuesMap N ((sing P).map v ≫ presheafLift g))))) := by
  have := values_zero N g he
  exact (values_lift N v g hv W).mpr
    ((NatIso.isIso_map_iff (Functor.isoWhiskerRight (Ordinary.comparison J N A) (Q ⋙ W)) g).mpr
      ((cechTotal ⋙ Q ⋙ W).map_isIso ((Ordinary.values J N A).map g)))

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
