module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalRows
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalArrow

/-!
# The raised Kummer diagram as ambient cochains

Paper: Complete I.3.5.3.1, pp. 102–103. The geometric identification
and the comparison between cochains and selected rows induce one isomorphism
in each derived category. The equation relates entire diagrams over the receiving atlas.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens

open CategoryTheory Limits Opposite DerivedCategory AlgebraicTopology
open Masullo.Complete.EInfinity
open Principal.Tuple hiding pull pull_comp pull_id
open AnalyticSite ProEtale PrincipalCech DerivedCech CoverRows
attribute [local instance] HasDerivedCategory.standard uliftCategory
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Idx" A:max => (Functor.Elements (TupleSupport.labels (Cover.ι (Atlas.cover A))))ᵒᵖ
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "ρ" k:max => Functor.obj (Functor.whiskeringLeft _ _ V) k
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "alt" => alternatingCofaceMapComplex V
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor V
local notation "K" => (alt ⋙ extZ)
local notation "M" A:max => siteAinfModules c (Atlas.base A)
local notation "P" A:max => chartFamily c A
local notation "Z" A:max => nerveModules (M A) (P A)

open PointwiseEta

/-- Strict representatives of the selected ambient cochains. -/
@[expose] def rawPresentation (A : Atlas) :
    Q.obj (collectQ.obj (ambientComplexes c A)) ≅ raw c A :=
  selectedRows (chooseRow A) (M A) (P A)

variable {A B : Atlas} (f : A ⟶ B)

theorem rawPresentation_change :
    strictArrow (pull f) (ambientArrow c f) ≫ (rawPresentation c B).hom =
      (D (ρ (pull f))).map (rawPresentation c A).hom ≫ rawChange c f := by
  have e := selectedSite_change (parentRow f) (chooseRow A) (pull f) (chooseRow B)
    (rowIndex f) (M A) (M B) (P A) (P B) _ (siteWittBase c f.ring)
    (chartFamilyChange c f) (ambientRowsChange c f) (fun _ => rfl)
  exact e

/-- The strict raised diagram before applying décalage. -/
@[expose] def raised (A : Atlas) : DerivedCategory (Idx A ⥤ V) :=
  Q.obj (collectQ.obj (factors A ⋙ raisedFactors c))

/-- The chosen map of factors with the Kummer coefficients. -/
@[expose] def raisedChange : (D (ρ (pull f))).obj (raised c A) ⟶ raised c B :=
  strictArrow (pull f) (T := factors A ⋙ raisedFactors c) (X := factors B ⋙ raisedFactors c)
    (Functor.whiskerRight (factorChange f) (raisedFactors c))

/-- The comparison with the ambient presheaf cochains on all tuples at once. -/
@[expose] def raisedToRaw (h : ∀ T, Marked.CoverCriterion c T) (A : Atlas) :
    raised c A ≅ raw c A :=
  (Q.mapIso (collectQ.mapIso (strictRows c h A))).symm ≪≫ rawPresentation c A

section

private theorem both {C B : Type*} [Category* C] [Category* B]
    (F : C ⥤ B) {a b c : C} {d e f : B}
    (i : a ≅ b) (j : a ≅ c) (k : d ≅ e) (l : d ≅ f)
    {u : F.obj a ⟶ d} {v : F.obj b ⟶ e} {w : F.obj c ⟶ f}
    (h : u ≫ k.hom = F.map i.hom ≫ v) (g : u ≫ l.hom = F.map j.hom ≫ w) :
    v ≫ (k.symm ≪≫ l).hom = F.map (i.symm ≪≫ j).hom ≫ w := by
  rw [← cancel_epi (F.map i.hom), ← Category.assoc, ← h, Category.assoc]
  change u ≫ k.hom ≫ k.inv ≫ l.hom = _ ≫ F.map (i.inv ≫ j.hom) ≫ w
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← F.map_comp, Iso.hom_inv_id_assoc, g]

end

theorem raisedToRaw_change (h : ∀ T, Marked.CoverCriterion c T) :
    raisedChange c f ≫ (raisedToRaw c h B).hom =
      (D (ρ (pull f))).map (raisedToRaw c h A).hom ≫ rawChange c f :=
  both (D (ρ (pull f))) (Q.mapIso (collectQ.mapIso (strictRows c h A))) (rawPresentation c A)
    (Q.mapIso (collectQ.mapIso (strictRows c h B))) (rawPresentation c B)
    (strictArrow_square (pull f) (strictRows c h A).hom (strictRows c h B).hom
      (ambientArrow c f) (Functor.whiskerRight (factorChange f) (raisedFactors c))
      (strictRows_change c f h))
    (rawPresentation_change c f)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
