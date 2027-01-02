module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_Boundary
import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Coordinates of the two direct sums in the injection bar

Paper: Complete I.3.5.3.1, pp. 102–103. Check the kernel and the boundary condition on one summand at a time.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]
variable {I : Type} {X Y Z : I → ModuleCat.{0} R}
  {A B D : ModuleCat.{0} R}

/-- The inclusion of a direct summand in specified coordinates. -/
@[expose] def put (a : A ≅ ∐ X) (i : I) : X i ⟶ A :=
  Sigma.ι X i ≫ a.inv

/-- The matching projection. -/
def get (a : A ≅ ∐ X) (i : I) : A ⟶ X i := by
  classical
  exact a.hom ≫ (ModuleCat.coprodIsoDirectSum X).hom ≫
    ModuleCat.ofHom (DirectSum.component R I (fun j => X j) i)

theorem put_get (a : A ≅ ∐ X) (i : I) : put a i ≫ get a i = 𝟙 _ := by
  classical
  unfold put get
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    ModuleCat.ι_coprodIsoDirectSum_hom]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact DirectSum.lof_apply R (M := fun j => (X j : Type)) i x

theorem put_get_ne (a : A ≅ ∐ X) {i j : I} (h : i ≠ j) : put a i ≫ get a j = 0 := by
  classical
  unfold put get
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    ModuleCat.ι_coprodIsoDirectSum_hom]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact DirectSum.of_eq_of_ne (β := fun j => (X j : Type)) i j x h.symm

theorem sum_put_get (a : A ≅ ∐ X) (x : A) :
    ∃ s : Finset I, ∑ i ∈ s, (put a i).hom ((get a i).hom x) = x := by
  classical
  let e := a ≪≫ ModuleCat.coprodIsoDirectSum X
  let z : DirectSum I (fun j => X j) := e.hom.hom x
  refine ⟨z.support, e.toLinearEquiv.injective ?_⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) (DirectSum.sum_support_of z)
  intro i _
  have h : put a i ≫ e.hom = ModuleCat.ofHom (DirectSum.lof R I (fun j => X j) i) := by
    unfold put e
    rw [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc,
      ModuleCat.ι_coprodIsoDirectSum_hom]
  exact ConcreteCategory.congr_hom h ((get a i).hom x)

theorem get_natural (a : A ≅ ∐ X) (b : B ≅ ∐ Y)
    {f : A ⟶ B} {g : ∀ i, X i ⟶ Y i}
    (hf : ∀ i, put a i ≫ f = g i ≫ put b i) (j : I) :
    get a j ≫ g j = f ≫ get b j := by
  apply (cancel_epi a.inv).mp
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, ← Category.assoc (Sigma.ι X i) a.inv]
  change put a i ≫ get a j ≫ g j = put a i ≫ f ≫ get b j
  rw [← Category.assoc, ← Category.assoc, hf, Category.assoc (g i)]
  by_cases h : i = j
  · subst j
    rw [put_get, put_get, Category.id_comp, Category.comp_id]
  · rw [put_get_ne a h, put_get_ne b h, zero_comp, comp_zero]

end Masullo.Complete.EInfinity.BEDecalage.Residue
