module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Switch

/-!
# Computing décalage on one tuple

Paper: Complete I.3.5.3.1, pp. 102–103. Evaluation of the complex of pairs recovers the specific canonical identification with derived décalage, including the comparison from the functorial free resolution.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta

variable {A : Type 1} [CommRing A] (x : A) {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "V" => (ModuleCat A : Type 2)
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ (ModuleCat A : Type 2)) t
local notation "ρ" u:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) u

theorem atRow_factor (K : CochainComplex (I ⥤ V) ℤ) (i : I) :
    (atRow x i).hom.app (Q.obj K) ≫
        (moduleLEta x).map ((φ (ev i)).hom.app K) ≫
        (moduleLEtaResolve x).inv.app ((H (ev i)).obj K) =
      (D (ev i)).map ((factor x I).hom.app K) ≫
        (φ (ev i)).hom.app ((resolved x I).obj K) := by
  let b := compFac (φ (ev i)) (moduleLEtaResolve x).symm
  have h := switch_app (compFac (factor x I) (φ (ev i))) b K
  unfold b at h
  erw [compFac_hom_app (φ (ev i)) (moduleLEtaResolve x).symm,
    compFac_hom_app (factor x I) (φ (ev i))] at h
  exact h

theorem evaluation_pairs (T : I ⥤ CochainComplex V ℤ) (i : I) :
    (D (ev i)).map (Q.map (comparison x T)) ≫ (collectQEval (T ⋙ etaComplex x) i).hom =
      (φ (ev i)).hom.app ((resolved x I).obj (collectQ.obj T)) ≫
        Q.map ((toPairs x).app (T.obj i)) :=
  (φ (ev i)).hom.naturality (comparison x T)

private theorem cancelResolution {C : Type*} [Category* C] {a b d e f : C}
    (g : a ⟶ b) (h : b ⟶ d) (i : e ≅ d) (j : d ⟶ f) :
    (g ≫ h ≫ i.inv) ≫ (i.hom ≫ j) = g ≫ h ≫ j := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem onStrict_evaluation (T : I ⥤ CochainComplex V ℤ) (i : I) :
    (D (ev i)).map (onStrict x T).hom ≫ (collectQEval (T ⋙ etaComplex x) i).hom =
      (atRow x i).hom.app (Q.obj (collectQ.obj T)) ≫
        (moduleLEta x).map (collectQEval T i).hom ≫
        (moduleLEtaFactors x).hom.app (T.obj i) := by
  change (D (ev i)).map ((factor x I).hom.app (collectQ.obj T) ≫ Q.map (comparison x T)) ≫ _ = _
  rw [Functor.map_comp, Category.assoc, evaluation_pairs, ← Category.assoc,
    ← atRow_factor]
  erw [toPairs_eq x (T.obj i)]
  exact cancelResolution ((atRow x i).hom.app (Q.obj (collectQ.obj T)))
    ((moduleLEta x).map (collectQEval T i).hom) ((moduleLEtaResolve x).app (T.obj i))
    ((moduleLEtaFactors x).hom.app (T.obj i))

theorem comparison_natural {T U : I ⥤ CochainComplex V ℤ} (a : T ⟶ U) :
    (resolved x I).map (collectQ.map a) ≫ comparison x U =
      comparison x T ≫ collectQ.map (Functor.whiskerRight a (etaComplex x)) := by
  change collectQ.map (Functor.whiskerRight a (leta x)) ≫ collectQ.map _ =
    collectQ.map _ ≫ collectQ.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg collectQ.map (NatTrans.ext (funext fun i => (toPairs x).naturality (a.app i)))

theorem onStrict_natural {T U : I ⥤ CochainComplex V ℤ} (a : T ⟶ U) :
    (derived x I).map (Q.map (collectQ.map a)) ≫ (onStrict x U).hom =
      (onStrict x T).hom ≫ Q.map (collectQ.map (Functor.whiskerRight a (etaComplex x))) := by
  change (Q ⋙ derived x I).map (collectQ.map a) ≫
    (factor x I).hom.app (collectQ.obj U) ≫ Q.map (comparison x U) =
      ((factor x I).hom.app (collectQ.obj T) ≫ Q.map (comparison x T)) ≫ _
  rw [← Category.assoc, NatTrans.naturality, Category.assoc, Category.assoc,
    Functor.comp_map, ← Q.map_comp, comparison_natural, Q.map_comp]

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
