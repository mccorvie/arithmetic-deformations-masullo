module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Edge
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsNerve_Independence

/-!
# Reindex a family of covering simplicial objects

Paper: Complete I.3.5.3.1, pp. 102–103. Arbitrary changes of the indexing category preserve the covering condition. Both maps at complex level commute with change of index, with no loss of the diagram structure.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]
local notation "V" => (ModuleCat A : Type 2)
local notation "Ch" B:max => CochainComplex B ℤ
local notation "sing" B:max => HomologicalComplex.single B (ComplexShape.up ℤ) 0
local notation "emb" => ComplexShape.embeddingUpNat

variable {P P' : SimplicialObject (D ⥤ C)} {T T' : D ⥤ C}

open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly FormalLeg PrincipalOpens

attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

variable {D' : Type 1} [Category.{0} D'] (r : D' ⥤ D)
local notation "rr" => (Functor.obj (Functor.whiskeringLeft (Opposite D') (Opposite D) V) (Functor.op r))

/-- Reindex the entire simplicial diagram at once. -/
@[expose] def restrictFamily (P : SimplicialObject (D ⥤ C)) : SimplicialObject (D' ⥤ C) :=
  P ⋙ (Functor.whiskeringLeft D' D C).obj r

variable (a : Augments P T)

/-- The induced augmentation. -/
@[expose] def restrictAugment : Augments (restrictFamily r P) (r ⋙ T) where
  app n := Functor.whiskerLeft r (a.app n)
  naturality σ := NatTrans.ext (funext fun j => NatTrans.congr_app (a.naturality σ) (r.obj j))

/-- Restriction preserves all the covering data including the powers. -/
@[expose] def restrictCover {J : GrothendieckTopology C} (h : CechCovering J T P) :
    CechCovering J (r ⋙ T) (restrictFamily r P) where
  cover d := h.cover (r.obj d)
  toBase d := h.toBase (r.obj d)
  covers d := h.covers (r.obj d)
  proj d := h.proj (r.obj d)
  nerve d := h.nerve (r.obj d)
  unique d := h.unique (r.obj d)

variable {M : Cᵒᵖ ⥤ ModuleCat.{1} A} {N : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ}

theorem augmentation_restrict :
    nerveToTotal N (restrictAugment r a).app (restrictAugment r a).naturality ≫
        totalAcross rr (nerveSections N P) =
      ((rr).mapHomologicalComplex (.up ℤ)).map (nerveToTotal N a.app a.naturality) :=
  augmentation_across rr (nerveAugmentation N a.app a.naturality)
    (nerveAugmentation N (restrictAugment r a).app (restrictAugment r a).naturality) (fun _ => rfl)

variable (g : (sing _).obj M ⟶ N)

theorem onZero_nerve (n : ℕ) :
    onZero ((nerveSingle M P).hom ≫ nerveSectionsMap P g) n =
      ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj (P.obj (op ⦋n⦌)).op).map
        ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv ≫ g.f 0) := by
  unfold onZero
  erw [NatTrans.comp_app, nerveSingle_app, HomologicalComplex.comp_f, ← Category.assoc,
    singleSections_f, Functor.map_comp]
  rfl

theorem toNerve_restrict (P : SimplicialObject (D ⥤ C)) :
    toNerve (restrictFamily r P) g ≫ totalAcross rr (nerveSections N P) =
      (mapChains rr (nerveModules M P)).hom ≫ ((rr).mapHomologicalComplex (.up ℤ)).map
        (toNerve P g) := by
  refine edge_across rr ((nerveSingle M P).hom ≫ nerveSectionsMap P g)
    ((nerveSingle M (restrictFamily r P)).hom ≫ nerveSectionsMap (restrictFamily r P) g) ?_
  intro n
  exact (onZero_nerve (P := restrictFamily r P) g n).trans
    (congrArg (rr).map (onZero_nerve (P := P) g n)).symm

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
