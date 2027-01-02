module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenDetection_Point

/-!
# Changing a simplicial cover by the unit of an adjunction

Paper: Complete I.3.5.3.1, pp. 102–103. An objectwise isomorphism on the coefficient sheaf along the unit induces an isomorphism on the alternating cochains for the entire family.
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

variable (L : B ⥤ C) (F : C ⥤ B) (e : L ⊣ F)
    (N : SimplicialObject (D ⥤ B))

/-- Pull back a family after postcomposition with the left adjoint. -/
@[expose] def familyUnit : N ⟶ pushFamily F (pushFamily L N) where
  app n := Functor.whiskerLeft (N.obj n) e.unit
  naturality _ _ g := NatTrans.ext (funext fun d => e.unit.naturality ((N.map g).app d))

variable {M : Cᵒᵖ ⥤ ModuleCat.{1} A} {M' : Bᵒᵖ ⥤ ModuleCat.{1} A}
  (v : M ⟶ F.op ⋙ M')

private theorem nerveUnit_iso
    (h : ∀ X : B, IsIso (v.app (op (L.obj X)) ≫ M'.map (e.unit.app X).op)) :
    IsIso ((nerveModulesMap v (pushFamily L N) :
      nerveModules M (pushFamily L N) ⟶ nerveModules M' (pushFamily F (pushFamily L N))) ≫
      onModules M' (familyUnit L F e N)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => ?_
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d => ?_
  exact h ((N.obj (op n)).obj d.unop)

theorem siteCochains_unit_iso
    (h : ∀ X : B, IsIso (v.app (op (L.obj X)) ≫ M'.map (e.unit.app X).op)) :
    IsIso (Q.map (siteCochains F v (pushFamily L N)) ≫ Q.map (along M' (familyUnit L F e N))) := by
  let t : nerveModules M (pushFamily L N) ⟶ nerveModules M' (pushFamily F (pushFamily L N)) :=
    nerveModulesMap v (pushFamily L N)
  let w := onModules M' (familyUnit L F e N)
  have hi : IsIso (t ≫ w) := nerveUnit_iso L F e N v h
  let W := alternatingCofaceMapComplex (Dᵒᵖ ⥤ V) ⋙ (emb).extendFunctor _ ⋙ Q
  have hp := W.map_isIso (t ≫ w)
  rw [Functor.map_comp] at hp
  exact hp

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
