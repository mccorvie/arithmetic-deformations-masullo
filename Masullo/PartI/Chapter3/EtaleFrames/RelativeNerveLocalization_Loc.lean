module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Existence
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.Basic

/-!
# Strict functorial localization

Paper: HinichDK, §2.2.4, p. 20. To localize whole diagrams, choose a single
functorial inner horn factorization for all walking-equivalence attachments.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeNerve

open CategoryTheory SSet TauCeti
open scoped Simplicial

universe u

private def attach : MarkedSSet.{u} ⥤ SSet.{u} where
  obj X := X.toSSet.equivalenceAttachment X.marked
  map {X Y} f := equivalenceAttachment.map X.marked f.hom
    (V := Y.marked) (fun w ↦ f.map_mem_marked w.property)
  map_id X := equivalenceAttachment.map_id X.marked
  map_comp {X Y Z} f g := equivalenceAttachment.map_comp X.marked f.hom g.hom
    (V := Y.marked) (U := Z.marked)
    (fun w ↦ f.map_mem_marked w.property) (fun w ↦ g.map_mem_marked w.property)

private def terminalArrow : SSet.{u} ⥤ Arrow SSet.{u} where
  obj X := Arrow.mk (stdSimplex.isTerminalObj₀.from X)
  map f := Arrow.homMk f (𝟙 _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  map_id X := by ext <;> rfl
  map_comp f g := by ext <;> simp

private def fact :=
  MorphismProperty.functorialFactorizationData innerAnodyneExtensions.{u} innerFibrations.{u}

/-- Attach one walking equivalence per marking and take a functorial inner fibrant replacement. -/
def functorialLoc : MarkedSSet.{u} ⥤ SSet.{u} := attach ⋙ terminalArrow ⋙ fact.Z

private def attachUnit : MarkedSSet.forget.{u} ⟶ attach where
  app X := equivalenceAttachment.ι X.marked
  naturality X Y f := (equivalenceAttachment.ι_map X.marked f.hom
    (V := Y.marked) (fun w ↦ f.map_mem_marked w.property)).symm

private def replaceUnit : attach.{u} ⟶ functorialLoc where
  app X := fact.i.app (terminalArrow.obj (attach.obj X))
  naturality _ _ f := fact.i.naturality (terminalArrow.map (attach.map f))

/-- The unit is natural for every marking-preserving simplicial map. -/
def localizationMap : MarkedSSet.forget.{u} ⟶ functorialLoc := attachUnit ≫ replaceUnit

instance functorialLocQuasicategory (X : MarkedSSet.{u}) :
    Quasicategory (functorialLoc.obj X) := by
  let F := fact.factorizationData (stdSimplex.isTerminalObj₀.from (attach.obj X))
  exact (quasicategory_iff_of_isTerminal F.p stdSimplex.isTerminalObj₀).2 ⟨F.hp⟩

/-- The unit has the full simplicial localization universal property. -/
theorem localizationMap_isLocalization (X : MarkedSSet.{u}) :
    IsLocalization (localizationMap.app X) X.marked :=
  (equivalenceAttachment.isLocalization_ι X.marked).comp_innerAnodyneExtensions
    (fact.factorizationData (stdSimplex.isTerminalObj₀.from (attach.obj X))).hi


open MonoidalClosed MorphismProperty

/-- A relative form of the universal property. The chosen extension can
agree strictly with a prescribed family on any simplicial subset. -/
theorem localizationMap_rlp (X : MarkedSSet.{u}) (E : SSet.{u}) [Quasicategory E] :
    (monomorphisms SSet.{u}).rlp (functorsInverting.precomp (localizationMap.app X)
      (localizationMap_isLocalization X).isIso_homotopyCategoryHomMk_map E) := by
  let A := fact.factorizationData (stdSimplex.isTerminalObj₀.from (attach.obj X))
  have h := A.hi.rlp_monomorphisms_pre_app E
  have e := equivalenceAttachment.rlp_monomorphisms_precomp X.marked E
  exact (functorsInverting.precomp_comp _ (equivalenceAttachment.isIso_homotopyCategoryHomMk_map_ι
    X.marked) A.i E).symm ▸ ((monomorphisms SSet.{u}).rlp.comp_mem _ _ h e)

end Masullo.Complete.EInfinity.RelativeNerve
