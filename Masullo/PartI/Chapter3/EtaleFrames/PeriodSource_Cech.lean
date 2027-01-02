module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_OpenDescent
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Connective
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Simultaneous
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Pointwise

/-!
# The actual outer Čech map presents completion

Paper: Complete I.3.5.3.1, pp. 102–103. Combine the augmented
finite-support calculation with the specified specialization on the
labelled terms. The arrow is the same fraction used in the enlarged
coherent triangle.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity Principal
open scoped NormedField Valued Classical Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))

open Principal.Tuple Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
open CechLimit Labelled DerivedCategory
open scoped CategoryTheory.Prod

variable (X : Atlas)
local notation "δ" => SimplexCategory
local notation "W" => Ainf c
local notation "Y" => Factor.rings ⋙ ordinary c
local notation "X₀" => CategoryTheory.Prod.sectR X SimplexCategory

open Masullo.ADII.Scholze ToricNerve.BlockEvaluation CoherentChange Holim Holim.Detection
attribute [local instance] blockEvalNonunit blockEvalComplete
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "b" => ![(p.val : Ainf c), xi p.val c.C c.ε c.roots]

local notation "S₀" => (Holim.totalFunctor W SimplexCategory ⋙ Q)
local notation "R₁" => Rows.derived RW Atlas SimplexCategory
local notation "l" => Functor.whiskerLeft (X₀) (Functor.whiskerRight (insertRows c) (Ev))
local notation "e" => Functor.whiskerLeft (X₀)
  (Functor.whiskerRight (specializeRows c ≫ toRows c) (Ev))

theorem finite_quasi (n : δ) : QuasiIso ((l).app n) :=
  insertRows_quasi c (X,n)

theorem cech_completion :
    letI := strings_iso (l) (finite_quasi c X)
    Presents b ((S₀).map (onOpens c X) ≫ inv ((S₀).map (l)) ≫ (S₀).map (e)) := by
  refine total_completion b SimplexCategory.isTerminalZero (onOpens c X) (l) (e)
    (finite_quasi c X) (fun n => rows_completion c (X,n)) ?_ ?_ ?_
    (fun n => envelopes_ge c (X,n)) (resolved_augmentation c X)
  · exact relative_ge c _
  · intro n
    exact terms_ge c (Y) (X,n) (fun i => relative_ge c _)
  · intro n
    exact terms_ge c (samples c Factor.allFrames) (X,n) (fun i => relative_ge c _)

private theorem drop_iso {R : Type} [CommRing R] {n : ℕ} (u : Fin n → R)
    {M₁ M₂ M₃ : DerivedCategory (ModuleCat.{0} R)}
    {f : M₁ ⟶ M₃} {g₀ : M₂ ⟶ M₃}
    (h : Presents u f) (i : M₁ ≅ M₂) (hi : f = i.hom ≫ g₀) :
    Presents u g₀ :=
  h.change i.symm (Iso.refl _) (by rw [hi, Iso.symm_hom, Iso.inv_hom_id_assoc,
    Iso.refl_hom, Category.comp_id])

private theorem raw_app :
    letI := strings_iso (l) (finite_quasi c X)
    (S₀).map (onOpens c X) ≫ inv ((S₀).map (l)) ≫ (S₀).map (e) =
        ((S₀).mapIso (repeated c X)).hom ≫ (rawMap c).app X := by
  have ha : Rows.Good (insertRows c) := insertRows_quasi c
  have hi := ha.isIso
  dsimp only
  erw [rawMap, Rows.ratio, NatTrans.comp_app, NatTrans.comp_app, NatIso.isIso_inv_app,
    onOpens, (S₀).map_comp, Category.assoc]
  rfl

theorem raw_completion : Presents b ((rawMap c).app X) :=
  drop_iso _ (cech_completion c X) ((S₀).mapIso (repeated c X)) (raw_app c X)

theorem raw_mark :
    ∃ m : (R₁).obj ((path c).obj .startNode) ⋙ DerivedCompletion.derivedCompletionFunctor W b ≅
        (R₁).obj (envelopes c),
      Functor.whiskerLeft ((R₁).obj ((path c).obj .startNode))
        (DerivedCompletion.derivedCompletionUnit W b) ≫ m.hom = rawMap c :=
  natural_completion b (rawMap c) (raw_completion c)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
