module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeRoof

/-!
# Evaluation of coherent fractions

Paper: Complete I.3.5.3.1, pp. 102–103. Track a specified natural
transformation through composition, inversion and change of small model.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {V : Type 2} [Category.{1} V] [Abelian V]
  {I J : Type} [SmallCategory I] [SmallCategory J]
  {F G H : I ⥤ CochainComplex V ℤ}
local notation "L" T:max => Q.obj (collectQ.obj T)
local notation "E" i:max => Functor.mapDerivedCategory (Functor.obj (CategoryTheory.evaluation I V) i)

/-- The vertex formula associated to a derived morphism of strict diagrams. -/
@[expose] def Evaluates (a : L F ⟶ L G) (u : F ⋙ Q ⟶ G ⋙ Q) : Prop :=
  ∀ i : I, (E i).map a ≫ (collectQEval G i).hom = (collectQEval F i).hom ≫ u.app i

namespace Evaluates

theorem strict (a : F ⟶ G) :
    Evaluates (Q.map (collectQ.map a)) (Functor.whiskerRight a Q) := fun i =>
  ((CategoryTheory.evaluation I V).obj i).mapDerivedCategoryFactors_hom_naturality
    (collectQ.map a)

theorem comp {a : L F ⟶ L G} {b : L G ⟶ L H} {u : F ⋙ Q ⟶ G ⋙ Q} {v : G ⋙ Q ⟶ H ⋙ Q}
    (h : Evaluates a u) (k : Evaluates b v) : Evaluates (a ≫ b) (u ≫ v) := by
  intro i
  rw [Functor.map_comp, Category.assoc, k, ← Category.assoc, h, Category.assoc]
  rfl

theorem inverse {a : L F ≅ L G} {u : F ⋙ Q ≅ G ⋙ Q} (h : Evaluates a.hom u.hom) :
    Evaluates a.inv u.inv := by
  intro i
  apply (cancel_mono (u.hom.app i)).mp
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    ← h i, ← Category.assoc, ← Functor.map_comp, a.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

theorem fraction (r : DiagramRoof F G) (u : F ⋙ Q ⟶ G ⋙ Q) :
    Evaluates r.iso.hom u ↔ ∀ i, Q.map (r.left.app i) ≫ u.app i = Q.map (r.right.app i) := by
  have e : Q.map (collectQ.map r.left) ≫ r.iso.hom = Q.map (collectQ.map r.right) := by
    have := (collectQ_isIso_iff r.left).mpr r.left_quasi
    exact IsIso.hom_inv_id_assoc _ _
  refine forall_congr' fun i => ?_
  have l := strict r.left i
  have t := strict r.right i
  have := (collectQ_isIso_iff r.left).mpr r.left_quasi
  change (E i).map _ ≫ _ = _ ≫ Q.map (r.left.app i) at l
  rw [← cancel_epi ((E i).map (Q.map (collectQ.map r.left)))]
  rw [ ← Category.assoc, ← Functor.map_comp,
    e, t, ← Category.assoc, l, Category.assoc, cancel_epi]
  exact eq_comm

theorem extend {C : Type*} [Category* C] {A B : C ⥤ CochainComplex V ℤ}
    (e : C ≌ I) (r : DiagramRoof (e.inverse ⋙ A) (e.inverse ⋙ B))
    (u : A ⋙ Q ⟶ B ⋙ Q) (h : Evaluates r.iso.hom (Functor.whiskerLeft e.inverse u))
    (s : J ⥤ C) : Evaluates (((r.extend e).restrict s).iso.hom) (Functor.whiskerLeft s u) := by
  apply (fraction _ _).mpr
  intro i
  let z := e.functor.obj (s.obj i)
  let f := e.unitIso.inv.app (s.obj i)
  have k : Q.map (r.left.app z) ≫ u.app (e.inverse.obj z) = Q.map (r.right.app z) :=
    (fraction _ _).mp h z
  have n : Q.map (A.map f) ≫ u.app (s.obj i) = u.app (e.inverse.obj z) ≫ Q.map (B.map f) :=
    u.naturality f
  change Q.map (r.left.app z ≫ A.map f) ≫ u.app (s.obj i) =
    Q.map (r.right.app z ≫ B.map f)
  rw [Q.map_comp, Category.assoc, n, ← Category.assoc, k, Q.map_comp]

end Evaluates
end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
