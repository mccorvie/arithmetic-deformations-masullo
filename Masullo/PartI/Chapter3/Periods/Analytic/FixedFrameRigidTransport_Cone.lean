module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullback

/-!
# The Koszul tower map of an isomorphism

Invert the two actual comparison maps on the tower before passing
to derived limits.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech.Rigid

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex

section

variable {D : Type*} [Category* D] [Abelian D]
  {K L K' L' : CochainComplex D ℤ}

private theorem cone_iso (f : K ⟶ L) (g : K' ⟶ L') (u : K ⟶ K') (v : L ⟶ L')
    (h : f ≫ v = u ≫ g) (_ : IsIso u) (_ : IsIso v) :
    IsIso (mappingCone.map f g u v h) := by
  have h' : g ≫ inv v = inv u ≫ f := by
    rw [← cancel_epi u, ← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, IsIso.hom_inv_id_assoc]
  refine ⟨mappingCone.map g f (inv u) (inv v) h', ?_, ?_⟩
  · rw [← mappingCone.map_comp]
    simp only [IsIso.hom_inv_id, mappingCone.map_id]
  · rw [← mappingCone.map_comp]
    simp only [IsIso.inv_hom_id, mappingCone.map_id]

end

variable {M N : Type*} [Category* M] [Category* N] [Abelian M] [Abelian N]
  (F : M ⥤ N) [F.Additive] (p : ℕ) {X : M} {Y : N}

/-- Invertibility of the chain map used by the completion comparison. -/
theorem mapPKoszulTower_isIso (a : F.obj X ⟶ Y) [IsIso a] :
    IsIso (mapPKoszulTower F p a) := by
  rw [mapPKoszulTower_eq]
  apply (isIso_iff_of_reflects_iso _ (CochainComplex.Plus.ι _)).mp
  dsimp only [CochainComplex.Plus.ι, ObjectProperty.ι_map, ObjectProperty.homMk_hom]
  refine IsIso.comp_isIso' (Iso.isIso_hom _) (cone_iso _ _ _ _ _ ?_ ?_)
  · refine IsIso.comp_isIso' (by infer_instance) (@Functor.map_isIso _ _ _ _ _ _ _ _ ?_)
    exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun _ => inferInstanceAs (IsIso a))
  · refine IsIso.comp_isIso' (by infer_instance) (@Functor.map_isIso _ _ _ _ _ _ _ _ ?_)
    exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun _ => inferInstanceAs (IsIso a))
