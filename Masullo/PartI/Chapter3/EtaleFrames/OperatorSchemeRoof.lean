module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalArrow
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# A single roof for diagrams of complexes

Paper: Complete I.3.5.3.1–2, pp. 102–103. Choose the fraction on one
small model before restricting to any diagram. The two legs then give
commuting squares in the derived category of the receiving diagram.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory DerivedCategory PointwiseEta HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

variable {V : Type 2} [Category.{1} V] [Abelian V]

/-- Two objectwise quasi-isomorphisms of strict diagrams. -/
structure DiagramRoof {C : Type*} [Category* C] (F G : C ⥤ CochainComplex V ℤ) where
  middle : C ⥤ CochainComplex V ℤ
  left : middle ⟶ F
  right : middle ⟶ G
  left_quasi (i : C) : QuasiIso (left.app i)
  right_quasi (i : C) : QuasiIso (right.app i)

namespace DiagramRoof

variable {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "D" k:max => Functor.mapDerivedCategory
  (Functor.obj (Functor.whiskeringLeft _ _ V) k)
local notation "L" T:max => Q.obj (collectQ.obj T)

section

variable {F G : I ⥤ CochainComplex V ℤ}

/-- Localize the fraction on its own index. -/
@[expose] def iso (r : DiagramRoof F G) : Q.obj (collectQ.obj F) ≅ Q.obj (collectQ.obj G) :=
  (@asIso _ _ _ _ _ ((collectQ_isIso_iff r.left).mpr r.left_quasi)).symm ≪≫
    @asIso _ _ _ _ _ ((collectQ_isIso_iff r.right).mpr r.right_quasi)

/-- Take a representative of a specified isomorphism, remembering its class. -/
theorem represents (e : Q.obj (collectQ.obj F) ≅ Q.obj (collectQ.obj G)) : ∃ r : DiagramRoof F G, r.iso = e := by
  obtain ⟨Z, a, ha, b, h⟩ := DerivedCategory.right_fac e.hom
  have hb : Q.map b = Q.map a ≫ e.hom := by rw [h, IsIso.hom_inv_id_assoc]
  have ib : IsIso (Q.map b) := hb.symm ▸ inferInstanceAs (IsIso (Q.map a ≫ e.hom))
  let u : Z.asFunctor ⟶ F := complexOfFunctorsToFunctorToComplex.map a
  let v : Z.asFunctor ⟶ G := complexOfFunctorsToFunctorToComplex.map b
  refine ⟨⟨Z.asFunctor, u, v, (collectQ_isIso_iff u).mp ha, (collectQ_isIso_iff v).mp ib⟩,
    Iso.ext h.symm⟩

end

section

variable {C : Type*} [Category* C] {F G : C ⥤ CochainComplex V ℤ}

/-- Restriction of both legs of the same strict roof. -/
@[expose] def restrict (r : DiagramRoof F G) (s : I ⥤ C) :
    DiagramRoof (s ⋙ F) (s ⋙ G) where
  middle := s ⋙ r.middle
  left := Functor.whiskerLeft s r.left
  right := Functor.whiskerLeft s r.right
  left_quasi i := r.left_quasi (s.obj i)
  right_quasi i := r.right_quasi (s.obj i)

/-- Extend a representative on a small model along the quasi-inverse. -/
@[expose] def extend (e : C ≌ I) (r : DiagramRoof (e.inverse ⋙ F) (e.inverse ⋙ G)) :
    DiagramRoof F G where
  middle := e.functor ⋙ r.middle
  left := Functor.whiskerLeft e.functor r.left ≫ Functor.whiskerRight e.unitIso.inv F
  right := Functor.whiskerLeft e.functor r.right ≫ Functor.whiskerRight e.unitIso.inv G
  left_quasi i := by
    have := r.left_quasi (e.functor.obj i)
    exact inferInstanceAs (QuasiIso (r.left.app (e.functor.obj i) ≫ F.map (e.unitIso.inv.app i)))
  right_quasi i := by
    have := r.right_quasi (e.functor.obj i)
    exact inferInstanceAs (QuasiIso (r.right.app (e.functor.obj i) ≫ G.map (e.unitIso.inv.app i)))

variable {s : I ⥤ C} {t : J ⥤ C} (k : J ⥤ I) (u : k ⋙ s ⟶ t)

/-- Apply a strict complex functor to a transformation over a change of index. -/
@[expose] def change (F : C ⥤ CochainComplex V ℤ) : (D k).obj (L (s ⋙ F)) ⟶ L (t ⋙ F) :=
  strictArrow k (T := s ⋙ F) (Functor.whiskerRight u F)

private theorem square {T : C ⥤ CochainComplex V ℤ} (a : T ⟶ F) :
    change k u T ≫ Q.map (collectQ.map (Functor.whiskerLeft t a)) =
      (D k).map (Q.map (collectQ.map (Functor.whiskerLeft s a))) ≫ change k u F :=
  strictArrow_square k (Functor.whiskerLeft s a) (Functor.whiskerLeft t a)
    (Functor.whiskerRight u T) (Functor.whiskerRight u F)
    (NatTrans.ext (funext fun j => a.naturality (u.app j)))

/-- Naturality of the fraction before any evaluation or derived limit. -/
theorem natural (r : DiagramRoof F G) :
    change k u F ≫ (r.restrict t).iso.hom =
      (D k).map (r.restrict s).iso.hom ≫ change k u G := by
  let a := @asIso _ _ _ _ _
    ((collectQ_isIso_iff (r.restrict s).left).mpr (r.restrict s).left_quasi)
  let b := @asIso _ _ _ _ _
    ((collectQ_isIso_iff (r.restrict t).left).mpr (r.restrict t).left_quasi)
  have hl : change k u r.middle ≫ b.hom = (D k).map a.hom ≫ change k u F := square k u r.left
  have hs : a.hom ≫ (r.restrict s).iso.hom = Q.map (collectQ.map (Functor.whiskerLeft s r.right)) :=
    a.hom_inv_id_assoc _
  have ht : b.hom ≫ (r.restrict t).iso.hom = Q.map (collectQ.map (Functor.whiskerLeft t r.right)) :=
    b.hom_inv_id_assoc _
  apply (cancel_epi ((D k).map a.hom)).mp
  erw [← Category.assoc, ← hl, Category.assoc, ht, ← Category.assoc ((D k).map a.hom),
    ← Functor.map_comp, hs]
  exact square k u r.right

end

end DiagramRoof

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
