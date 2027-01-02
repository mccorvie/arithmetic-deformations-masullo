module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDiscrete_Marking

/-!
# Detection of a diagram of tuples

Paper: Complete I.3.5.5.1, pp. 107–108. Recover equivalences of coherent diagrams from the singleton coordinates of the Segal map.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

theorem reflect_alike [X.Quasicategory] [Y.Quasicategory] (u : X ⟶ Y)
    (hu : QCat.IsCategoricalEquivalence
      (X := ⟨X, inferInstance⟩) (Y := ⟨Y, inferInstance⟩) (ObjectProperty.homMk u))
    {f g : K ⟶ X} (h : Alike (f ≫ u) (g ≫ u)) : Alike f g := by
  obtain ⟨e, he⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).mp hu
  have i := e.unit
  rw [he] at i
  have hi : Alike (𝟙 X) (u ≫ e.inv.hom) :=
    alike_iff_exists.mpr (QCat.exists_isEquivalence_of_iso i)
  exact (hi.pre f).trans ((h.post e.inv.hom).trans (hi.pre g).symm)

theorem alike_product [X.Quasicategory] {I : Type}
    {f g : K ⟶ ∏ᶜ fun _ : I ↦ X}
    (hp : ∀ i, Alike (f ≫ Limits.Pi.π (fun _ : I ↦ X) i)
      (g ≫ Limits.Pi.π (fun _ : I ↦ X) i)) : Alike f g := by
  have h := fun i ↦ alike_iff_exists.mp (hp i)
  apply alike_iff_exists.mpr
  choose a ha using h
  let H (i : I) := ihomEdgeEquiv _ _ (a i)
  let K : SSet.Homotopy f g := .mk' (Limits.Pi.lift fun i ↦ (H i).h)
    (Limits.Pi.hom_ext _ _ fun i ↦ by rw [Category.assoc, Limits.Pi.lift_comp_π, (H i).h₀])
    (Limits.Pi.hom_ext _ _ fun i ↦ by rw [Category.assoc, Limits.Pi.lift_comp_π, (H i).h₁])
  refine ⟨(ihomEdgeEquiv _ _).symm K,
    (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦
      (Edge.isEquivalence_iff_forall_isEquivalence_map_π _).2 fun i ↦
        (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((ha i).map (evalAt x _))⟩
  rw [← (ihomEdgeEquiv _ _).symm_apply_apply (a i), Edge.map_edge (Edge.map _ _),
    ihomEdgeEquiv_symm_map_evalAt_edge, ihomEdgeEquiv_symm_map_evalAt_edge, ← SSet.yonedaEquiv_comp,
    Category.assoc, SSet.Homotopy.mk'_h, Limits.Pi.lift_comp_π]

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
