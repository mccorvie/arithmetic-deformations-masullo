module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexStrictLegs
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexEquivalence

/-!
# Changing the diagram while keeping the projections

Paper: Complete I.2.1.2.1, pp. 55–56. The same comparison of vertices works in
every evaluation square with the strict resolution.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.SectionLimit.Reindex

open CategoryTheory SSet Simplicial MonoidalClosed Opposite
open scoped Simplicial

universe u
variable {K L X Y : SSet.{u}}


open Limits HomotopyCategory Holim CAlgEndpoint
attribute [local instance] uliftCategory

private theorem remove_cast {C : Type*} [Category* C]
    {A B X Y Y' Z Z' : C} (f : A ⟶ B) (g : B ⟶ X) (p : X ⟶ Y) (i : Y = Y')
    (u : Y' ⟶ Z') (j : Z = Z') (t : Y ⟶ Z) (r : B ⟶ Z)
    (h : g ≫ p ≫ t = r) (ht : t = eqToHom i ≫ u ≫ eqToHom j.symm) :
    (f ≫ g) ≫ (p ≫ eqToHom i) ≫ u = f ≫ r ≫ eqToHom j := by
  subst i j
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at ht
  rw [Category.assoc, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id, ← ht, h]

variable {A I : Type 1} [Category.{0} A] [Category.{0} I]
  {J : Type} [Category.{0} J] {D : SSet.{1}} [Quasicategory D]
  (G : J ⥤ A) (B : Cone G) (e : I ≌ ULift.{1} J) (q : nerve A ⟶ D)
local notation "P" => (e.functor ⋙ ULift.downFunctor ⋙ G)

/-- One limit cone on the actual diagram, and a single isomorphism to its vertex
which recovers all the projections of the resolution. -/
theorem via_strict (hc : IsLimitCone (RowLimit.strict G B ≫ q))
    (F : I ⥤ A) (a : F ⟶ P)
    (ha : ∀ i, ((nerve.edgeMk (a.app i)).map q).IsEquivalence) :
    ∃ (c : join Δ[0] (nerve I) ⟶ D) (h : join.inr _ _ ≫ c = nerveMap F ≫ q)
      (φ : (diagram q).obj B.pt ⟶ HomotopyCategory.mk (tip c)),
      IsLimitCone c ∧ IsIso φ ∧ ∀ i : I,
        φ ≫ leg q c h i ≫ (diagram q).map (a.app i) =
          (diagram q).map (B.π.app (e.functor.obj i).down) := by
  obtain ⟨t, ht, he⟩ := exists_comparison_of_transformation a q (fun i => by
    refine (Edge.isEquivalence_iff_of_edge_eq (e' := (nerve.edgeMk (a.app i)).map q) ?_).mpr (ha i)
    exact congrArg (q.app (op ⦋1⦌)) (nerve.edgeMk_edge (a.app i)).symm)
  obtain ⟨d, hd, g, hlim, hg, hleg⟩ :=
    move (lifted G B e q) (nerve_limit e _ hc) (lifted_base G B e q) t ht
  let f := eqToHom (congrArg HomotopyCategory.mk (lifted_tip G B e q).symm)
  have hf : IsIso f := by unfold f; infer_instance
  refine ⟨d, hd, f ≫ g, hlim, IsIso.comp_isIso' hf hg, fun i => ?_⟩
  exact (remove_cast f g _ _ _ _ _ _ (hleg (nerveEquiv.symm i)) (he i)).trans
    (lifted_leg G B e q i)

end Masullo.Complete.EInfinity.SectionLimit.Reindex
