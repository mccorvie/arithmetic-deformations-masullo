module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TransferComparison

/-!
# A diagram lemma for the scalar arrow

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The two degree zero insertions identify the sources and targets.
The commutative square then follows from naturality of transfer.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow TiltedCech

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso



theorem transfer_diagram
    {A B A' B' M N : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    [Category* M] [Category* N]
    (P : A ⥤ B) (P' : A' ⥤ B') (L : B ⥤ B') (R : A ⥤ A')
    (G : B ⥤ M) (G' : B' ⥤ M) (H : A ⥤ N) (H' : A' ⥤ N) (W : N ⥤ M)
    (u : G ≅ L ⋙ G') (v : H ≅ R ⋙ H') (s : P ⋙ L ≅ R ⋙ P')
    (t : P' ⋙ G' ⟶ H' ⋙ W) {X : B} {Y : A} {X' : B'} {Y' : A'}
    (a : X ⟶ P.obj Y) (b : X' ⟶ P'.obj Y') (i : X' ≅ L.obj X) (j : Y' ≅ R.obj Y)
    (w : i.hom ≫ L.map a ≫ s.hom.app Y = b ≫ P'.map j.hom) :
    G.map a ≫ (u.hom.app _ ≫ G'.map (s.hom.app Y) ≫
       t.app _ ≫ W.map (v.inv.app Y)) ≫ W.map (v.hom.app Y ≫ H'.map j.inv) =
      (u.hom.app X ≫ G'.map i.inv) ≫ G'.map b ≫ t.app _ := by
  have hw : L.map a ≫ s.hom.app Y = i.inv ≫ b ≫ P'.map j.hom := by
    rw [← w, i.inv_hom_id_assoc]
  have ht : G'.map (P'.map j.hom) ≫ t.app (R.obj Y) = t.app Y' ≫ W.map (H'.map j.hom) :=
    t.naturality j.hom
  rw [Category.assoc, Category.assoc, Category.assoc, ← W.map_comp, v.inv_hom_id_app_assoc,
    u.hom.naturality_assoc, Functor.comp_map, ← G'.map_comp_assoc, hw,
    G'.map_comp, G'.map_comp, Category.assoc, Category.assoc, reassoc_of% ht,
    ← W.map_comp, ← H'.map_comp, j.hom_inv_id,
    H'.map_id, W.map_id, Category.comp_id, Category.assoc]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
