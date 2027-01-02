module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaFrameChange_Formal

/-!
# The localized formal identification is natural

Paper: Complete I.3.5.3.1, p. 102. After removal of décalage the actual formal pullback agrees with the analytic one.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.FrameMap

open CategoryTheory Limits IntegralSource IntegralQPeriod InvertMu
open EnlargedKummer GlobalComparison Masullo.Foundations.ChartSite.NormalizedLimit
open PullbackClosure FormalLeg.PushComposition
open scoped NormedField Valued Simplicial
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')

local notation "μ" => periodMu c
local notation "D" => smoothModel c E
local notation "D'" => smoothModel c E'
local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))
local notation "basePull" => formalSections_pullback c (D') (D)
  (smoothModelMap c f) (smoothModelMap_over c f)

private theorem compare_removed {C B : Type*} [Category* C] [Category* B]
    (L : C ⥤ B) (T : C ⥤ C) (r : T ⋙ L ≅ L)
    {X X' Y Y' : C} (a : T.obj X ⟶ Y) (a' : T.obj X' ⟶ Y')
    (s : L.obj Y ≅ L.obj X) (s' : L.obj Y' ≅ L.obj X')
    (f : X ⟶ X') (g : Y ⟶ Y') (nat : T.map f ≫ a' = a ≫ g)
    (eq : L.map a ≫ s.hom = r.hom.app X) (eq' : L.map a' ≫ s'.hom = r.hom.app X') :
    L.map g ≫ s'.hom = s.hom ≫ L.map f := by
  have ha : (r.app X ≪≫ s.symm).hom = L.map a := by
    rw [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, ← eq, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  apply (cancel_epi (r.app X ≪≫ s.symm).hom).mp
  rw [ha, ← Category.assoc, ← L.map_comp, ← nat, L.map_comp, Category.assoc, eq',
    ← Category.assoc, eq]
  exact r.hom.naturality f

theorem localized_formal_change :
    (invertMu μ).map (basePull) ≫ (formalToProEtaleLocalized c E').hom =
      (formalToProEtaleLocalized c E).hom ≫ (invertMu μ).map (proEtaleChange c f) :=
  compare_removed (invertMu μ) (η) (removeEta μ)
    (proEtaleToFormalSections c (D)) (proEtaleToFormalSections c (D'))
    (formalToProEtaleLocalized c E) (formalToProEtaleLocalized c E') (proEtaleChange c f)
    (basePull) (formal_change c f) (formal_defect_removed c E) (formal_defect_removed c E')

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.FrameMap
