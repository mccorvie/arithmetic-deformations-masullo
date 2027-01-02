module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Derived

/-!
# Changing the index of a derived diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Evaluation, restriction between tuple diagrams and restriction from a diagram of opens all have a common formula. The formula specifies their actual components before localization.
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

section Switch

variable {X Y : Type 2} [Category.{1} X] [Category.{1} Y] [Abelian X] [Abelian Y]
  {F G : DerivedCategory X ⥤ DerivedCategory Y} {T : CochainComplex X ℤ ⥤ CochainComplex Y ℤ}
  (a : Q ⋙ F ≅ T ⋙ Q) (b : Q ⋙ G ≅ T ⋙ Q)

/-- Compare two functors with the same formula on complexes. -/
@[expose] def switch : F ≅ G :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso X (.up ℤ)) (Q ⋙ F) (Q ⋙ G)
    F G (a ≪≫ b.symm)

theorem switch_app (K : CochainComplex X ℤ) :
    (switch a b).hom.app (Q.obj K) ≫ b.hom.app K = a.hom.app K := by
  rw [switch, Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  change (𝟙 _ ≫ (a.hom.app K ≫ b.inv.app K) ≫ 𝟙 _) ≫ _ = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_app]

end Switch

/-- Evaluation of derived décalage on a single row. -/
@[expose] def atRow (i : I) :
    derived x I ⋙ D (ev i) ≅ D (ev i) ⋙ moduleLEta x :=
  switch (compFac (factor x I) (φ (ev i))) (compFac (φ (ev i)) (moduleLEtaResolve x).symm)

/-- Compatibility with every restriction between small diagrams. -/
@[expose] def reindex (u : I ⥤ J) :
    derived x J ⋙ D (ρ u) ≅ D (ρ u) ⋙ derived x I :=
  switch (compFac (factor x J) (φ (ρ u))) (compFac (φ (ρ u)) (factor x I))

/-- Restrict the décalage used in the formal site model to a small diagram. -/
@[expose] def select {S : Type 1} [SmallCategory S] (u : I ⥤ S) :
    derivedEtaDiagram S x ⋙ D (ρ u) ≅ D (ρ u) ⋙ derived x I :=
  switch (compFac (Localization.fac _ (etaDiagram_inverts S x) Q) (φ (ρ u)))
    (compFac (φ (ρ u)) (factor x I))

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
