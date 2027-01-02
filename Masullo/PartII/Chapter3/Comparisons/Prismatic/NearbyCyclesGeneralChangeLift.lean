module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeCovers

/-!
# Unique extensions to punctured arc sections
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

open DerivedCategory NearbyCriterion NearbyCoverage
attribute [local instance] HasDerivedCategory.standard

variable (X : PadicFormalTarget P)

section Adj

private theorem invert_unit {B D : Type*} [Category* B] [Category* D]
    {L : B ⥤ D} {U : D ⥤ B} (b : L ⊣ U) (K : B)
    (h : IsIso (b.counit.app (L.obj K))) : IsIso (L.map (b.unit.app K)) := by
  have : IsIso (L.map (b.unit.app K) ≫ b.counit.app (L.obj K)) := by
    rw [show L.map (b.unit.app K) ≫ b.counit.app (L.obj K) = 𝟙 _ from
      b.left_triangle_components K]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (b.counit.app (L.obj K))

end Adj

variable {K M E : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})}

theorem arc_localization (K : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})) :
    IsIso ((arcSections X).map ((arcUnit X).app K)) := by
  let a := sheafificationAdjunction (nearbyArc X) AddCommGrpCat.{u+1}
  exact (arcSections_isIso_iff X _).mpr
    (invert_unit (derivedReflection a) K (derivedReflection_counit a _))

/-- An arc equivalence has the unique extension property into arc sections. -/
theorem unique_extension (f : K ⟶ M) (h : IsIso ((arcSections X).map f))
    (k : K ⟶ (arcSections X).obj E) : ∃! l : M ⟶ (arcSections X).obj E, f ≫ l = k := by
  let a := sheafificationAdjunction (nearbyArc X) AddCommGrpCat.{u+1}
  let Z := (presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.obj E
  have b := local_bijective a f ((arcSections_isIso_iff X f).mp h) (local_of_derived_inclusion a Z)
  obtain ⟨l, hl⟩ := b.2 k
  exact ⟨l, hl, fun y hy => b.1 (hy.trans hl.symm)⟩

/-- The canonical extension through an arc equivalence. -/
@[expose] def lift (f : K ⟶ M) (h : IsIso ((arcSections X).map f))
    (k : K ⟶ (arcSections X).obj E) : M ⟶ (arcSections X).obj E :=
  (unique_extension X f h k).exists.choose

@[reassoc] theorem lift_spec (f : K ⟶ M) (h : IsIso ((arcSections X).map f))
    (k : K ⟶ (arcSections X).obj E) : f ≫ lift X f h k = k :=
  (unique_extension X f h k).exists.choose_spec

theorem lift_unique (f : K ⟶ M) (h : IsIso ((arcSections X).map f))
    (k : K ⟶ (arcSections X).obj E) (l : M ⟶ (arcSections X).obj E) (e : f ≫ l = k) :
    l = lift X f h k :=
  (unique_extension X f h k).unique e (lift_spec X f h k)

theorem arc_ext (f : K ⟶ M) (h : IsIso ((arcSections X).map f))
    {l k : M ⟶ (arcSections X).obj E} (e : f ≫ l = f ≫ k) : l = k :=
  (unique_extension X f h _).unique e rfl

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
