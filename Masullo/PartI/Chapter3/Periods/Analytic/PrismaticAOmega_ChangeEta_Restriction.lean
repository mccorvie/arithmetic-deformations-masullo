module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeEta_Presheaf
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeSections_Restriction

/-!
# Restriction of décalage to terminal sections

Paper: Complete I.3.5.3.1, p. 102. Resolve the compatibility of the presheaf comparison with the map on terminal sections by evaluation on strict complexes.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor Opposite
open ProperPullback Masullo.ADI.Scholze GlobalComparison
attribute [local instance] HasDerivedCategory.standard

variable {S : Type 1} [SmallCategory S] {A : Type 1} [CommRing A] (x : A)
local notation "ev" t:max => Functor.obj (evaluation _ (ModuleCat A : Type 2)) t
local notation "ρ" X:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) X
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
local notation "ηP" S:max => presheafFac A (leta x) (eta_inverts x) S
local notation "ηx" => Iso.symm (moduleLEtaResolve x)

variable (u : C ⥤ B) (s : C) {t : B} (ht : IsTerminal t)
local notation "N" => ρ u.op
local notation "W" => ev (op t)
local notation "V" => ev (op s)
local notation "Z" => exactTransfer (N) (V) (W) (terminalArrow A u s ht)

theorem reindex_eta_formula :
    presheafEtaReindex A x u = derivedPresheafReindex A u (leta x) (eta_inverts x) := by
  exact (presheafEtaReindex_eq A x u).trans
    (congrArg (derivedPresheafPaste A u (leta x) (eta_inverts x)) (derivedEtaReindex_eq A x _))

theorem restrict_eta :
    (presheafEtaEvaluation x (op t)).hom ≫ Functor.whiskerRight (Z) (moduleLEta x) =
      Functor.whiskerLeft (presheafEta B A x) (Z) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (presheafEtaReindex A x u).inv (D (V)) ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (D (N)) (presheafEtaEvaluation x (op s)).hom ≫
        (Functor.associator _ _ _).inv := by
  have hr := represents_exactTransfer (N) (V) (W) (terminalArrow A u s ht)
  have hs := represents_etaEvaluation x (op s)
  have ht' := represents_etaEvaluation x (op t)
  have hv := represents_derivedPresheafReindex A u (leta x) (eta_inverts x)
  have hl := ht'.comp (hr.whiskerRight ηx)
  have hk := (hr.whiskerLeft (ηP B)).comp ((represents_associator _ _ _).symm.comp
    ((hv.symm.whiskerRight (φ (V))).comp ((represents_associator _ _ _).comp
      ((hs.whiskerLeft (φ (N))).comp (represents_associator _ _ _).symm))))
  rw [reindex_eta_formula]
  refine hl.ext (hk.congr ?_)
  apply NatTrans.ext
  funext K
  apply HomologicalComplex.Hom.ext
  funext n
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
