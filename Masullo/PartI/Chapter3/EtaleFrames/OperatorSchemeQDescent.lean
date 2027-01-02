module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeCriterion
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeConstant

/-!
# Descent of the coherent q-site augmentation

Paper: Complete I.3.5.3.2, pp. 103–104. On a single fibre the cone
is the constant cone followed by the individual projections of the
ordered tuple augmentation. The derived right Kan extension criterion
then gives the universal property for the entire outer diagram.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.Complete.EInfinity CechLimit CechLimit.Labelled
open CechLimit.Restriction
open AtlasOpens hiding pull
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) {I : Type} [PartialOrder I]
  (s : I ⥤ Atlas) (i : I)
local notation "R" => Ainf c
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "P" => TupleSupport.labels (Cover.ι (Atlas.cover (Functor.obj s i)))
local notation "F" => (Functor.Elements P)ᵒᵖ
local notation "Δ" => SimplexCategory
local notation "K" => qLowerComplex (QBase.period c)
local notation "X" => Functor.obj collectQ (s ⋙ Atlas.underlying ⋙ K)
local notation "Y" => Functor.obj collectQ (qPieces c s)
local notation "B" => Functor.obj K (Atlas.base (Functor.obj s i))
local notation "M" => Functor.obj collectQ (sourceDiagram c s i)
local notation "pres" => fibrePresentation c s (qPieces c s) i
local notation "ind" => Presentation.individual pres (single c s i)
local notation "W" => Functor.obj (Functor.whiskeringLeft _ _ N) (outer s)

/-- The strict map underlying the localization augmentation. -/
@[expose] def qArrow : (along R (outer s)).obj X ⟶ Y :=
  collectQ.map (Functor.whiskerRight (tupleBase s) (K))

private theorem proj_single (n : Δ) (x : (P).obj (op n)) :
    (single c s i).app n ≫ proj (labels s) (qPieces c s) (i, n) x =
      entry c s (i, n) x := by
  erw [single_app, start_proj c s (i, n) x]

private theorem individual_node (d : ℤ) (n : Δ) (x : (P).obj (op n)) :
    ((ind).f d).app (node P n x) = (entry c s (i, n) x).f d :=
  ((pres).individual_app (single c s i) d n x).trans
    (congrArg (fun g => g.f d) (proj_single c s i n x))

theorem individual_value (n : ℤ) (x : F) :
    ((ind).f n).app x = ((qArrow c s).f n).app ((fibre s i).obj x) :=
  individual_node c s i n x.unop.obj.unop x.unop.val

theorem qCone_eq :
    fibreCone s R i (qArrow c s) =
      diagonal R Δ B ≫ Restriction.restrict R (projection P) M ≫ (ordinary R F).map ind := by
  apply HomologicalComplex.hom_ext
  intro n
  apply limit.hom_ext
  intro x
  change coneAt s R i ((qArrow c s).f n) ≫ _ =
    ((diagonal R Δ B).f n ≫ limit.pre ((M).X n) (projection P) ≫ lim.map ((ind).f n)) ≫ _
  erw [coneAt_π, Category.assoc, Category.assoc, limMap_π, ← Category.assoc (limit.pre _ _),
    limit.pre_π, ← Category.assoc, diagonal_π, Category.id_comp, individual_value]

theorem qLimit_eq :
    toFibreLimit s R i (qArrow c s) =
      ((localize R).map (diagonal R Δ B) ≫ unit R M) ≫
        Restriction.pull R (projection P) M ≫ (total R F).map ind := by
  unfold toFibreLimit
  erw [qCone_eq, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← unit_natural, ← Category.assoc ((localize R).map (Restriction.restrict R _ _)),
    ← unit_pull, Category.assoc (unit R M), Category.assoc ((localize R).map (diagonal R Δ B))]
  rfl

theorem qLimit_iso : IsIso (toFibreLimit s R i (qArrow c s)) := by
  rw [qLimit_eq]
  exact IsIso.comp_isIso' (diagonal_total R Δ B SimplexCategory.isTerminalZero)
    (((pres).individual_iff (fun n => labels_finite s (i, n)) (single c s i)).mp
      (single_inv c s i (coverTaylorQData c)))

/-- Descent along the outer projection before the divided comparison. -/
theorem qPieces_effective : Effective (W).mapDerivedCategory (qToPieces c s) :=
  effective_of_fibres s R (qArrow c s) (qLimit_iso c s)

/-- Paper: Complete I.3.5.3.2, p. 104. Derived maps into the q-diagram
are precisely maps on the incidence category into the divided cochains. -/
theorem qRows_effective : Effective (W).mapDerivedCategory (qToRows c s) := by
  refine Effective.transport (Iso.refl _) (qKummer c (incidence s)) ?_ (qPieces_effective c s)
  rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
