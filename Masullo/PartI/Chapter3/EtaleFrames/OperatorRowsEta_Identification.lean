module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Lift

/-!
# Comparison with the integral pair marking

Paper: Complete I.3.5.3.1, pp. 102–103. Under the coefficient identifications the original map on a single chart is precisely the raised pair comparison. Track the resolution isomorphism in both directions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta

open BEDecalage OperatorEmpty.Boundary

variable {R : Type} [CommRing R] (μ : R) {I : Type} [SmallCategory I]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "L" => (ModuleCat (LargeRing R) : Type 2)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "ν" => largeUp R μ
local notation "Lower" => (ModuleCat.restrictScalars (largeUp R) : L ⥤ N)
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "downRows" C:max => Functor.obj (Functor.whiskeringRight C L N) (Lower)

open GlobalComparison

section Composition

variable {C B E : Type*} [Category* C] [Category* B] [Category* E]
  (F : C ⥤ B) (G : B ⥤ E) (U₀ : C ⥤ E) (a : F ⋙ G ≅ U₀)
  (P : B ⥤ B) (T : E ⥤ E) (b : G ⋙ T ≅ P ⋙ G)

private theorem cancellation {X Y Z : C} {X' Y' : B}
    (v : Z ≅ Y) (d : F.obj X ≅ X') (d' : F.obj Y ≅ Y')
    (e : Y' ⟶ P.obj X') (k : F.obj Z ⟶ P.obj (F.obj X))
    (hk : k = F.map v.hom ≫ d'.hom ≫ e ≫ P.map d.inv) :
    (U₀.map v.inv ≫ a.inv.app Z ≫ G.map k ≫ b.inv.app (F.obj X) ≫ T.map (a.hom.app X)) ≫
        T.map (a.inv.app X ≫ G.map d.hom) ≫ b.hom.app X' =
      (a.inv.app Y ≫ G.map d'.hom) ≫ G.map e := by
  have ha := a.inv.naturality v.inv
  have hb := b.hom.naturality d.hom
  dsimp only [Functor.comp_map] at ha hb
  simp only [Category.assoc, T.map_comp]
  erw [← T.map_comp_assoc, Iso.hom_inv_id_app, T.map_id, Category.id_comp, hb,
    Iso.inv_hom_id_app_assoc, ← Category.assoc, ha]
  simp only [Category.assoc]
  rw [← G.map_comp, ← G.map_comp, hk]
  simp only [Category.assoc, ← P.map_comp, Iso.inv_hom_id, P.map_id, Category.comp_id]
  rw [← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp, G.map_comp]

end Composition

/-- The module-universe change used in the geometric comparison. -/
@[expose] def raised (K : CochainComplex M ℤ) :
    (D (U)).obj (Q.obj K) ≅ (D (Lower)).obj (Q.obj ((enlarge R).obj K)) :=
  ((cancelLift R).app (Q.obj K)).symm ≪≫
    (D (Lower)).mapIso ((φ (largeMod R)).app K)

/-- The pair map at the larger coefficient ring. -/
@[expose] def pairAtLarge (K : CochainComplex M ℤ) :
    Q.obj ((enlarge R).obj ((etaComplex μ).obj K)) ≅
      (moduleLEta ν).obj (Q.obj ((enlarge R).obj K)) :=
  Q.mapIso ((enlargeEtaIso μ).app K) ≪≫
    ((moduleLEtaFactors ν).app ((enlarge R).obj K)).symm

theorem raisePair_eq (K : CochainComplex M ℤ) :
    (IntegralLift.raisePair μ K).hom ≫
        (largeModuleLEta R μ).map (raised K).hom ≫
        (largeModuleLEtaIso R ν).hom.app (Q.obj ((enlarge R).obj K)) =
      (raised ((etaComplex μ).obj K)).hom ≫ (D (Lower)).map (pairAtLarge μ K).hom := by
  let v := (moduleLEtaResolve μ ≪≫ moduleLEtaFactors μ).app K
  let d := (φ (largeMod R)).app K
  let d' := (φ (largeMod R)).app ((etaComplex μ).obj K)
  have hk : (pairsViaLarge μ K).hom = (largeModD R).map v.hom ≫ d'.hom ≫
      (pairAtLarge μ K).hom ≫ (moduleLEta ν).map d.inv := by
    rw [pairsViaLarge_hom]
    exact congrArg (fun z => _ ≫ _ ≫ z) (Category.assoc _ _ _).symm
  have h : (IntegralLift.raisePair μ K).hom =
      (D (U)).map v.inv ≫ (liftDecalage μ K).hom := rfl
  rw [h, liftDecalage_hom]
  exact cancellation (largeModD R) (D (Lower)) (D (U)) (cancelLift R)
    (moduleLEta ν) (largeModuleLEta R μ) (largeModuleLEtaIso R ν)
    v d d' (pairAtLarge μ K).hom _ hk

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
