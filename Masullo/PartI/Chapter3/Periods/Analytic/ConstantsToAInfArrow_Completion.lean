module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Sections
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Completion

/-!
# Maps of derived completions of sheaves

Paper: BMS Definition 5.4(vi) and Theorem 5.7. The two terms in the
Koszul tower have different transition maps. The construction takes
the derived limit in sheaves before applying derived global sections.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
open CategoryTheory CategoryTheory.Limits Opposite ProEtale
attribute [local instance] HasDerivedCategory.standard enoughTowers

section

variable {C : Type*} [Category* C] [Abelian C] (p : ℕ) {M N : C} (f : M ⟶ N)

/-- The map in degree −1 with the p-power transition maps. -/
@[expose] def powerMap : pPowerTower p M ⟶ pPowerTower p N where
  app _ := f
  naturality a b g := by
    change (_ • 𝟙 M) ≫ f = f ≫ (_ • 𝟙 N)
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

theorem differential_natural : pPowerDifferential p M ≫ (Functor.const ℕᵒᵖ).map f =
    powerMap p f ≫ pPowerDifferential p N := by
  apply NatTrans.ext
  funext i
  change (p ^ i.unop • 𝟙 M) ≫ f = f ≫ (p ^ i.unop • 𝟙 N)
  rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

/-- The simultaneous map of derived reductions including both Koszul terms. -/
@[expose] def koszulMap : pKoszulTower p M ⟶ pKoszulTower p N := by
  let H := CochainComplex.singleFunctor (ℕᵒᵖ ⥤ C) 0
  exact ObjectProperty.homMk (CochainComplex.mappingCone.map
    (H.map (pPowerDifferential p M)) (H.map (pPowerDifferential p N))
    (H.map (powerMap p f)) (H.map ((Functor.const ℕᵒᵖ).map f))
    (by rw [← H.map_comp, ← H.map_comp, differential_natural]))

end

section

variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)
    (A : Type 1) [CommRing A]

/-- The derived inverse limit of a bounded below complex of sheaf towers. -/
@[expose] def RlimSheaves :
    CochainComplex.Plus (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) ⥤
    DerivedCategory (Sheaf J (ModuleCat.{1} A)) := by
  let : (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact DerivedCategory.Plus.Q ⋙ lim.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι

variable {J A} (p : ℕ) {M N : Sheaf J (ModuleCat.{1} A)}

/-- The map on global sections induced by a map of sheaves before completion. -/
@[expose] def completedSectionsMap (f : M ⟶ N) :
    (RΓ J A).obj ((RlimSheaves J A).obj (pKoszulTower p M)) ⟶
      (RΓ J A).obj ((RlimSheaves J A).obj (pKoszulTower p N)) :=
  (RΓ J A).map ((RlimSheaves J A).map (koszulMap p f))

end

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
