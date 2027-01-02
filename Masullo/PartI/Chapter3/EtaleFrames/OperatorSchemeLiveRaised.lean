module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalOrdinary
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeLive

/-!
# The raised comparison over a live factor

Paper: Complete I.3.5.3.1, pp. 102–103. For restrictions within the same
atlas, cancel the identity change after transporting to the ordinary Witt
functor. Empty and repeated intersections remain in that functor.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens

open CategoryTheory Limits Opposite AlgebraicTopology
open Masullo.Complete.EInfinity OperatorEmpty.Boundary Masullo.ADI.Scholze
open Principal.Tuple hiding pull pull_id pull_comp
open GlobalComparison PrincipalCech CoverRows
open scoped Simplicial
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor V

variable (X : Factor)
    [hX : Nontrivial ((qTarget (.period c)).obj (Factor.rings.obj X))]
local notation "Y₀" => liveMark c X hX
local notation "m" => Functor.obj (Factor.charts c) X
local notation "eqv" => Factor.eval_live c X hX
local notation "Geo" h:max => Marked.edgeGeometric c h
local notation "src" => (padded (Marked.edgePlain c) ⋙ BEDecalage.enlarge (Ainf c))
local notation "tgt" h:max => (padded (Geo h) ⋙ extZ)

theorem ordinary_inv_live (h : ∀ T, Marked.CoverCriterion c T) :
    (Factor.ordinaryWittIso c (Geo h) (fun _ => rfl)).inv.app X =
      (padded (Geo h)).map (eqToHom eqv) := by
  refine (cancel_epi ((Factor.ordinaryWittIso c (Geo h) (fun _ => rfl)).hom.app X)).mp ?_
  erw [Iso.hom_inv_id_app, Factor.ordinaryWittIso_live c (Geo h) (fun _ => rfl) X hX,
    Category.assoc, ← (padded (Geo h)).map_comp, eqToHom_trans, eqToHom_refl,
    (padded (Geo h)).map_id, Category.id_comp]
  rfl

/-- On the nonempty chart the comparison is the canonical evaluation,
including transport from the padded diagram. -/
theorem raised_live (h : ∀ T, Marked.CoverCriterion c T) :
    (raisedIso c h).hom.app X =
      (src).map (eqToHom eqv) ≫ (Marked.edgeEvaluationZ c h).hom.app Y₀ := by
  have hz : IsZero (((tgt h)).obj .star) := (extZ).map_isZero (padded_zero (Geo h))
  let e : WithTerminal.incl ⋙ src ≅ WithTerminal.incl ⋙ (tgt h) := Marked.edgeEvaluationZ c h
  let v : src ⟶ (tgt h) := fill hz e.hom
  change v.app m ≫ (extZ).map ((Factor.ordinaryWittIso c (Geo h) (fun _ => rfl)).inv.app X) = _
  erw [ordinary_inv_live c X h]
  exact (v.naturality (eqToHom eqv)).symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
