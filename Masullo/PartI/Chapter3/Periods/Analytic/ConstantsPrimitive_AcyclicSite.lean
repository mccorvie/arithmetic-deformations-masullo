module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TransferExact
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinarySite

/-!
# Site comparison on acyclic complexes

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
An injective resolution computes both derived maps. The acyclicity
of the terms in the original complex is only needed for the first
direct image.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits ConstantsArrow DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable
  {C D M : Type 2} [Category.{1} C] [Category.{1} D]
  [Category.{1} M]
  [Abelian C] [Abelian D] [Abelian M]
  [EnoughInjectives C] [EnoughInjectives D]
  (P : D ⥤ C) [P.Additive] (G : C ⥤ M) [G.Additive]


theorem derivedUnit_good (K : CochainComplex.Plus C) (h : ∀ n : ℤ, G.rightAcyclic (K.obj.X n)) :
    IsIso (G.mapCochainComplexPlusDerivedUnit.app K) := by
  have := Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic G
    ((HomotopyCategory.Plus.quotient C).obj K) h
  rw [G.mapCochainComplexPlusDerivedUnit_app]
  infer_instance

theorem siteTransfer_good (h : AcyclicImage P G)
    (K : CochainComplex.Plus D) (hp : ∀ n, G.rightAcyclic (P.obj (K.obj.X n)))
    (ht : ∀ n, (P ⋙ G).rightAcyclic (K.obj.X n)) :
    IsIso ((siteTransfer P G (P ⋙ G) (𝟙 _) h).app K) := by
  have := derivedUnit_good G (P.mapCochainComplexPlus.obj K) hp
  have := derivedUnit_good (P ⋙ G) K ht
  have hi : IsIso (G.mapCochainComplexPlusDerivedUnit.app (P.mapCochainComplexPlus.obj K) ≫
      (siteTransfer P G (P ⋙ G) (𝟙 _) h).app K) := by
    rw [siteTransfer_fac]
    have he : (NatTrans.mapCochainComplexPlus (𝟙 (P ⋙ G))).app K = 𝟙 _ := by
      apply ObjectProperty.hom_ext
      ext n
      rfl
    rw [he, CategoryTheory.Functor.map_id, Category.id_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (G.mapCochainComplexPlusDerivedUnit.app
    (P.mapCochainComplexPlus.obj K)) _

theorem directImage_good_map {K L : CochainComplex.Plus D} (j : K ⟶ L)
    [IsIso (Q.map j)] (hK : ∀ n, P.rightAcyclic (K.obj.X n))
    (hL : ∀ n, P.rightAcyclic (L.obj.X n)) :
    IsIso (Q.map (P.mapCochainComplexPlus.map j)) := by
  have := derivedUnit_good P K hK
  have := derivedUnit_good P L hL
  have e := P.mapCochainComplexPlusDerivedUnit.naturality j
  simp only [Functor.comp_map] at e
  apply (isIso_comp_right_iff _ (P.mapCochainComplexPlusDerivedUnit.app L)).mp
  rw [e]
  infer_instance

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
