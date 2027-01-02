module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedVerticalTotal_Precision
public import Masullo.PartII.Chapter3.Relative.EtaleMixedVerticalTotal_Towers

/-!
# Vertical comparison for the mixed Čech–Alexander total complex

At fixed base precision in Complete II.3.5.2.2, the collapse from each tensor
power gives a comparison to a constant cosimplicial complex. Its components
are quasi-isomorphisms by the retract argument for smooth presentations.
The resulting projection uses only the given presentation and the one-slot
identification. The return maps used in the proof do not enter the projection.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.VerticalTotal

open CategoryTheory CategoryTheory.Limits AlgebraicTopology AffineCris HomologicalComplex₂
open scoped Simplicial

universe u

local notation "upN" => ComplexShape.up ℕ
local notation "Idx" => SimplexCategory × ℕᵒᵖ
attribute [local instance] cochainSigns ModuleCat.hasLimitsOfShape

open AffineCris.HorizontalForms CrystalPresentation VerticalForms

variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  (P : CrystalPresentation S)

/-- Paper: Complete II.3.5.2.2, p. 189, and GB §5.2, pp. 28–30.
The complex of diagrams of forms before taking precision limits. -/
@[expose] def K : CochainComplex (Idx ⥤ ModuleCat.{u} A) ℕ :=
  degreewise.obj (levels P.π P.surjective ⋙ D S)

/-- Paper: GB (6.2.1), p. 32. The complex of completed forms on P,
computed as the limit of the factorial tower of complexes. -/
@[expose] def L : CochainComplex (ModuleCat.{u} A) ℕ :=
  limit (P.factorialTower ⋙ D S)

/-- Paper: GB §6.3, pp. 39–41. Project onto simplex zero and identify
the one-slot tower with the original presentation. -/
@[expose] def projection : (totalAlexander (ModuleCat.{u} A)).obj (K P) ⟶ L P :=
  edge (levels P.π P.surjective ⋙ D S) ≫
    lim.map (Functor.whiskerRight (oneSlotIso P).hom (D S))

section

private theorem compare {C : Type*} [Category* C] {R : Type*} [CommRing R]
    (N : Idx ⥤ C) (F : C ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    {T : ℕᵒᵖ ⥤ C} (e : Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ N ≅ T)
    (h : ∀ q (f : Prod.sectR q ℕᵒᵖ ⋙ N ⟶ Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ N),
      QuasiIso (lim.map (Functor.whiskerRight f F))) :
    QuasiIso (edge (N ⋙ F) ≫ lim.map (Functor.whiskerRight e.hom F)) := by
  have he : QuasiIso (edge (N ⋙ F)) := edge_quasiIso _ (fun q ↦
    h q ((Functor.curry.obj N).map (SimplexCategory.const q ⦋0⦌ 0)))
  let i := lim.mapIso (Functor.isoWhiskerRight e F)
  have hi : QuasiIso i.hom := inferInstance
  exact quasiIso_comp (edge (N ⋙ F)) i.hom (hφ' := hi)

end

/-- Paper: Complete II.3.5.2.2, p. 189. The vertical comparison at a fixed
base order is a quasi-isomorphism of complexes over the PD base. -/
theorem projection_quasiIso : QuasiIso (projection P) :=
  compare (levels P.π P.surjective) (D S) (oneSlotIso P) (fun q ↦ simplex_quasiIso P q ⦋0⦌)

/-- At precision k the projection first restricts the compatible family in
simplex degree zero, then applies the one-slot map on forms. -/
theorem projection_π_f (k : ℕᵒᵖ) (p : ℕ) :
    (projection P ≫ limit.π (P.factorialTower ⋙ D S) k).f p =
      (project (simplices (levels P.π P.surjective ⋙ D S))).f p ≫
        limit.π (Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ (K P).X p) k ≫
          ((D S).map ((oneSlotIso P).hom.app k)).f p := by
  unfold projection
  erw [Category.assoc, limit.map_π, ← Category.assoc, HomologicalComplex.comp_f,
    edge_π_f, Category.assoc]

/-- On the actual summand of bidegree (p,0) the projection is evaluation at
k followed by the induced map on p-forms. -/
theorem projection_zero (k : ℕᵒᵖ) (p : ℕ) :
    ιTotal (((cechAlexander _).mapHomologicalComplex upN).obj (K P)) upN p 0 p rfl ≫
        (projection P ≫ limit.π (P.factorialTower ⋙ D S) k).f p =
      limit.π (Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ (K P).X p) k ≫
        ((D S).map ((oneSlotIso P).hom.app k)).f p := by
  rw [projection_π_f]
  exact (Category.assoc _ _ _).symm.trans
    (((project_f_zero (simplices (levels P.π P.surjective ⋙ D S)) p) =≫ _).trans
      (Category.id_comp _))

/-- On every positive simplex degree the projection is zero at all precisions. -/
theorem projection_succ (k : ℕᵒᵖ) (p q n : ℕ) (h : p + (q+1) = n) :
    ιTotal (((cechAlexander _).mapHomologicalComplex upN).obj (K P)) upN p (q+1) n h ≫
        (projection P ≫ limit.π (P.factorialTower ⋙ D S) k).f n = 0 := by
  rw [projection_π_f]
  exact (Category.assoc _ _ _).symm.trans
    (((project_f_succ (simplices (levels P.π P.surjective ⋙ D S)) p q n h) =≫ _).trans
      zero_comp)

section Naturality

variable {P} {Q : CrystalPresentation S}

private theorem compare_naturality {C : Type*} [Category* C] {V : Type*} [Category* V]
    [Abelian V] [HasLimitsOfShape ℕᵒᵖ V] [HasCountableCoproducts V]
    {N M : Idx ⥤ C} {T U : ℕᵒᵖ ⥤ C} (F : C ⥤ CochainComplex V ℕ)
    (a : Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ N ⟶ T) (b : Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ M ⟶ U)
    (f : N ⟶ M) (g : T ⟶ U)
    (h : Functor.whiskerLeft (Prod.sectR ⦋0⦌ ℕᵒᵖ) f ≫ b = a ≫ g) :
    (totalAlexander V).map (degreewise.map (Functor.whiskerRight f F)) ≫
        edge (M ⋙ F) ≫ lim.map (Functor.whiskerRight b F) =
      (edge (N ⋙ F) ≫ lim.map (Functor.whiskerRight a F)) ≫
        lim.map (Functor.whiskerRight g F) := by
  have hh := congrArg (fun t ↦ Functor.whiskerRight t F) h
  simp only [Functor.whiskerRight_comp] at hh
  rw [← Category.assoc, edge_naturality, Category.assoc, Category.assoc]
  exact _ ≫= ((lim.map_comp _ _).symm.trans
    ((congrArg lim.map hh).trans (lim.map_comp _ _)))

/-- Naturality for a map of the full level diagrams and a map of the
presentation towers agreeing under the one-slot identifications. -/
theorem projection_naturality (f : levels P.π P.surjective ⟶ levels Q.π Q.surjective)
    (g : P.factorialTower ⟶ Q.factorialTower)
    (h : Functor.whiskerLeft (Prod.sectR ⦋0⦌ ℕᵒᵖ) f ≫ (oneSlotIso Q).hom =
      (oneSlotIso P).hom ≫ g) :
    (totalAlexander (ModuleCat.{u} A)).map
        (degreewise.map (Functor.whiskerRight f (D S))) ≫ projection Q =
      projection P ≫ lim.map (Functor.whiskerRight g (D S)) :=
  compare_naturality (D S) (oneSlotIso P).hom (oneSlotIso Q).hom f g h

/-- A substitution respecting the zeroth factor induces the expected map
of the one-slot towers. No conditions on the higher factors are needed. -/
theorem oneSlot_naturality (u : P.P →ₐ[A] Q.P) (hu : Q.π.comp u = P.π)
    (f : levels P.π P.surjective ⟶ levels Q.π Q.surjective)
    (hf : ∀ k : ℕᵒᵖ, ∀ x, (f.app (⦋0⦌, k)).hom (factor S P.π P.surjective 0 k.unop 0 x) =
      factor S Q.π Q.surjective 0 k.unop 0 (u x)) :
    Functor.whiskerLeft (Prod.sectR ⦋0⦌ ℕᵒᵖ) f ≫ (oneSlotIso Q).hom =
      (oneSlotIso P).hom ≫ factorialTowerMap (T := P) (U := Q) u hu := by
  apply (cancel_epi (oneSlotIso P).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply NatTrans.ext
  funext k
  apply P.fiber_ext (Q.fiber_bound k.unop)
  intro x
  have h := (congrArg (f.app (⦋0⦌, k)).hom (oneSlotIso_inv_apply P k x)).trans (hf k x)
  exact ((congrArg ((oneSlotIso Q).hom.app k).hom h).trans
    (oneSlotIso_apply Q k (u x))).trans
      (factorialTowerMap_apply (T := P) (U := Q) u hu k x).symm

/-- Paper: Complete II.3.5.2.2, p. 189. For a substitution of presentations,
the vertical edge commutes with its canonical map of completed forms. -/
theorem projection_substitution (u : P.P →ₐ[A] Q.P) (hu : Q.π.comp u = P.π)
    (f : levels P.π P.surjective ⟶ levels Q.π Q.surjective)
    (hf : ∀ k : ℕᵒᵖ, ∀ x, (f.app (⦋0⦌, k)).hom (factor S P.π P.surjective 0 k.unop 0 x) =
      factor S Q.π Q.surjective 0 k.unop 0 (u x)) :
    (totalAlexander (ModuleCat.{u} A)).map
        (degreewise.map (Functor.whiskerRight f (D S))) ≫ projection Q =
      projection P ≫ lim.map (Functor.whiskerRight
        (factorialTowerMap (T := P) (U := Q) u hu) (D S)) :=
  projection_naturality f _ (oneSlot_naturality u hu f hf)

end Naturality

end Masullo.PartII.Chapter3.EtaleMixed.VerticalTotal
