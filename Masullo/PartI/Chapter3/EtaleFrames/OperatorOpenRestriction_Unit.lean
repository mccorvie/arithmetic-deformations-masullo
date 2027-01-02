module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenRestriction_Local

/-!
# Testing the global unit on a local chart

Paper: Complete I.3.5.3.1, pp. 102–103. The restriction of the adjunction unit has local target and becomes invertible after sheafification. It is therefore invertible at any evaluation where the unit of the local model is invertible.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace OpenRows


open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg PrincipalOpens
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck


variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    {L : B ⥤ C} {U : C ⥤ B}

    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    {A : Type 1} [CommRing A] [L.Full] [L.Faithful] [L.IsContinuous K J]
    [U.IsContinuous J K] [RepresentablyFlat U]

    {I : Type} [SmallCategory I]
local notation "V" => (ModuleCat A : Type 2)
local notation "ρ" u:max => Functor.obj (Functor.whiskeringLeft _ _ V) u
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "T" N:max => totalRightDerived (sheafToPresheaf N V)

local notation "S" N:max => D (presheafToSheaf N V)
local notation "d" N:max => derivedSheafificationAdj N A

private theorem component {M N : Type*} [Category* M] [Category* N] {F : M ⥤ N} {G : N ⥤ M}
    (j : F ⊣ G) {P Q : M} (e : P ≅ Q)
    (he : IsIso (j.unit.app Q)) : IsIso (j.unit.app P) := by
  have hh : IsIso (j.unit.app P ≫ G.map (F.map e.hom)) := by
    rw [← show e.hom ≫ j.unit.app Q = j.unit.app P ≫ G.map (F.map e.hom) from
      j.unit.naturality e.hom]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (G.map (F.map e.hom))

private theorem evaluate {M N H : Type*} [Category* M] [Category* N] [Category* H]
    {F : M ⥤ N} {G : N ⥤ M} (j : F ⊣ G) (E : M ⥤ H)
    {P Q Z : M} (f : P ⟶ Q) (hf : IsIso (F.map f)) (hq : IsIso (j.unit.app Q))
    (e : P ≅ Z) (he : IsIso (E.map (j.unit.app Z))) : IsIso (E.map f) := by
  have h₁ : IsIso (E.map (j.unit.app P)) := by
    have eq := show e.hom ≫ j.unit.app Z = j.unit.app P ≫ G.map (F.map e.hom) from
      j.unit.naturality e.hom
    have : IsIso (E.map (j.unit.app P) ≫ E.map (G.map (F.map e.hom))) := by
      rw [← E.map_comp, ← eq, E.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (E.map (G.map (F.map e.hom)))
  have eq := show f ≫ j.unit.app Q = j.unit.app P ≫ G.map (F.map f) from j.unit.naturality f
  have : IsIso (E.map f ≫ E.map (j.unit.app Q)) := by
    rw [← E.map_comp, eq, E.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (E.map (j.unit.app Q))

/-- Invert a restriction of the unit using the model on the open subsite. -/
theorem local_test (a : L ⊣ U) (h : Supported a) {H : Type*} [Category* H]
    (E : DerivedCategory (Bᵒᵖ ⥤ V) ⥤ H) (P : DerivedCategory (Cᵒᵖ ⥤ V))
    {Z : DerivedCategory (Bᵒᵖ ⥤ V)} (e : (D (ρ L.op)).obj P ≅ Z)
    (he : IsIso (E.map ((d K).unit.app Z))) :
    IsIso (E.map ((D (ρ L.op)).map ((d J).unit.app P))) := by
  refine evaluate (d K) E _ (restricted_unit_local J K a P) ?_ e he
  exact component (d K) ((sectionsOnOpen J K A a h).symm.app ((S J).obj P))
    (sections_unit K ((derivedPull J K A U).obj ((S J).obj P)))

/-- Evaluation at a single open in the image of the chart. -/
theorem point_test (a : L ⊣ U) (h : Supported a) (W : C) (Y : B) (i : W ≅ L.obj Y)
    (P : DerivedCategory (Cᵒᵖ ⥤ V)) {Z : DerivedCategory (Bᵒᵖ ⥤ V)}
    (e : (D (ρ L.op)).obj P ≅ Z)
    (he : IsIso (((CategoryTheory.evaluation Bᵒᵖ V).obj (op Y)).mapDerivedCategory.map ((d K).unit.app Z))) :
    IsIso (((CategoryTheory.evaluation Cᵒᵖ V).obj (op W)).mapDerivedCategory.map ((d J).unit.app P)) := by
  apply (NatIso.isIso_map_iff (derivedIso ((CategoryTheory.evaluation Cᵒᵖ V).mapIso i.symm.op))
    ((d J).unit.app P)).mpr
  apply (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso (ρ L.op)
    ((CategoryTheory.evaluation Bᵒᵖ V).obj (op Y))) ((d J).unit.app P)).mp
  exact local_test J K a h _ P e he

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
