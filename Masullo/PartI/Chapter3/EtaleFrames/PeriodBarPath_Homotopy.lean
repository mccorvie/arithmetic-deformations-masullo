module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.WeightDiagrams
import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Homotopies of weights after localization

Paper: Complete I.3.5.3.1, pp. 102–103. Any functor inverting quasi-isomorphisms identifies homotopic precomposition maps.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open Masullo.ADII.Higher.Weighted
open Opposite

variable {C : Type*} [Category* C] (T : CochainComplex (ModuleCat.{0} R) ℤ ⥤ C)
  {K L : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}

theorem precomp_homotopy (ht : ∀ ⦃A B⦄ (f : A ⟶ B), QuasiIso f → IsIso (T.map f))
    (X : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ) {f g : K ⟶ L}
    (h : Homotopy f g) :
    T.map ((precomp f).app X) = T.map ((precomp g).app X) := by
  let J := totalBifunctor R ⋙ (CategoryTheory.evaluation _ _).obj X ⋙ T
  have hi : (homotopyEquivalences _ _).IsInvertedBy J.rightOp := by
    rintro _ _ _ ⟨e,rfl⟩
    have hv := ht _ (quasiIso_precomp_app X e)
    change IsIso (T.map ((precomp e.hom).app X)).op
    infer_instance
  have he := h.map_eq_of_inverts_homotopyEquivalences
    (fun i => ⟨i-1,show i - 1 + 1 = i by omega⟩) J.rightOp hi
  exact congrArg Quiver.Hom.unop he

theorem precomp_inverse (ht : ∀ ⦃A B⦄ (f : A ⟶ B), QuasiIso f → IsIso (T.map f))
    (X : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (e : HomotopyEquiv K L) :
    T.map ((precomp e.hom).app X) ≫ T.map ((precomp e.inv).app X) = 𝟙 _ := by
  have h := precomp_homotopy T ht X e.homotopyInvHomId
  rw [precomp_comp, NatTrans.comp_app, T.map_comp, precomp_id, NatTrans.id_app, T.map_id] at h
  exact h

end Masullo.Complete.EInfinity.BEDecalage.Residue
