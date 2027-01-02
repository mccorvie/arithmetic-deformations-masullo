module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInert_Class

/-!
# Transport across a pair of isomorphisms

Precompose and postcompose a coCartesian edge by equivalences representing the endpoint isomorphisms.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory SSet SSet.HomotopyCategory
open scoped Simplicial

variable {K X : SSet.{u}} {F H : K ⟶ X}

local notation "point(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)

open SectionLimit

variable [Quasicategory X] {S : SSet.{u}} [Quasicategory S] (p : X ⟶ S) [InnerFibration p]

theorem cocart_conjugate {x y z w : X _⦋0⦌} (f : Edge x y) (g : Edge z w)
    (i : mk x ≅ mk z) (j : mk y ≅ mk w) (hf : f.IsCoCartesian p)
    (h : homMk f ≫ j.hom = i.hom ≫ homMk g) : g.IsCoCartesian p := by
  obtain ⟨a,ha⟩ := homMk_surjective i.inv
  obtain ⟨b,hb⟩ := homMk_surjective j.hom
  have ea : a.IsEquivalence := by
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,ha]
    infer_instance
  have eb : b.IsEquivalence := by
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,hb]
    infer_instance
  have hc := isCoCartesian_of_compStruct (a.compStruct f)
    (isCoCartesian_of_isEquivalence p a ea) hf
  apply cocart_of_class p hc (isCoCartesian_of_isEquivalence p b eb)
  rw [← homMk_comp_homMk (a.compStruct f),ha,hb,Category.assoc,h,Iso.inv_hom_id_assoc]

end Masullo.Complete.EInfinity.OperatorDescent
