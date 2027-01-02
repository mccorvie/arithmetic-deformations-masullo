module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_CechComparison_Lift

/-!
# Simplicial families on one pro-étale site

Paper: Complete I.3.5.3.1, pp. 102–103. Keep all face maps and all labels together. A morphism of augmented diagrams acts on the resolutions and on the cosimplicial modules in degree zero.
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

variable {P P' : SimplicialObject (D ⥤ C)} {T T' : D ⥤ C}

/-- A family of augmented simplicial objects on a fixed site, indexed by D. -/
structure Augments (P : SimplicialObject (D ⥤ C)) (T : D ⥤ C) where
  app : ∀ n, P.obj n ⟶ T
  naturality : ∀ {n m : SimplexCategoryᵒᵖ} (σ : n ⟶ m), P.map σ ≫ app m = app n

/-- Pullback of complexes along a map of the simplicial objects. -/
@[expose] def onComplex (N : Ch (Cᵒᵖ ⥤ V)) (u : P' ⟶ P) :
    nerveSections N P ⟶ nerveSections N P' where
  app n := complexRestrict N (u.app (op n))
  naturality n m g := by
    change complexRestrict N (P.map g.op) ≫ complexRestrict N (u.app (op m)) =
      complexRestrict N (u.app (op n)) ≫ complexRestrict N (P'.map g.op)
    rw [← complexRestrict_comp, ← complexRestrict_comp, u.naturality]

theorem onComplex_natural {M N : Ch (Cᵒᵖ ⥤ V)} (f : M ⟶ N) (u : P' ⟶ P) :
    nerveSectionsMap P f ≫ onComplex N u = onComplex M u ≫ nerveSectionsMap P' f :=
  NatTrans.ext (funext fun n => complexRestrict_map f (u.app (op n)))

/-- Pullback on the cosimplicial modules. -/
@[expose] def onModules (M : Cᵒᵖ ⥤ V) (u : P' ⟶ P) :
    nerveModules M P ⟶ nerveModules M P' where
  app n := Functor.whiskerRight (NatTrans.op (u.app (op n))) M
  naturality n m g := by
    apply NatTrans.ext
    funext d
    change M.map _ ≫ M.map _ = M.map _ ≫ M.map _
    rw [← M.map_comp, ← M.map_comp]
    exact congrArg (fun t => M.map (Quiver.Hom.op (NatTrans.app t d.unop))) (u.naturality g.op).symm

theorem single_onModules (M : Cᵒᵖ ⥤ V) (u : P' ⟶ P) :
    degreeZero.map (onModules M u) ≫ (nerveSingle M P').hom =
      (nerveSingle M P).hom ≫ onComplex ((sing _).obj M) u := by
  apply NatTrans.ext
  funext n
  rw [NatTrans.comp_app, NatTrans.comp_app, nerveSingle_app, nerveSingle_app]
  exact singleSections_naturality M (u.app (op n))

variable (a : Augments P T) (b : Augments P' T') (u : P' ⟶ P) (r : T' ⟶ T)

/-- Pullback takes the augmentation to the augmentation of the refined family. -/
theorem augment_change (N : Ch (Cᵒᵖ ⥤ V)) (h : ∀ n, u.app n ≫ a.app n = b.app n ≫ r) :
    nerveToTotal N a.app a.naturality ≫ cechTotal.map (onComplex N u) =
      complexRestrict N r ≫ nerveToTotal N b.app b.naturality := by
  apply cechAugment_naturality
  apply NatTrans.ext
  funext n
  change complexRestrict N (a.app (op n)) ≫ complexRestrict N (u.app (op n)) =
    complexRestrict N r ≫ complexRestrict N (b.app (op n))
  rw [← complexRestrict_comp, ← complexRestrict_comp, h]

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
