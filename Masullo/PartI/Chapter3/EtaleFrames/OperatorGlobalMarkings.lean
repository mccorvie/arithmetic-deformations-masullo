module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalPeriod

/-!
# The two marked arrows on the atlas

Paper: Complete I.3.5.3.1, pp. 102–103. Use the two strict legs of the span,
their fraction and the three identifications of total complexes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Limits Masullo.Complete.EInfinity
open Masullo.ADII.Higher SSet AlgebraRoof.Family CechLimit OperatorDescent
open scoped Simplicial
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)
local notation "mark" h:max => AtlasOpens.targetMarking c h

local notation "δ" => Rows.derived RW Atlas SimplexCategory
local notation "L" => CategoryTheory.Functor.mapDerivedCategory (ModuleCat.uliftFunctor (Ainf c) :
  (ModuleCat (Ainf c) : Type 1) ⥤ (ModuleCat (Ainf c) : Type 2))
local notation "P" => Atlas.underlying

/-- The common total complex of the inverse images of divided Witt cochains. -/
@[expose] def commonTotal : Atlas ⥤ DerivedCategory (ModuleCat.{1} (Ainf c)) :=
  (δ).obj (common c) ⋙ (L)

/-- The inclusion into envelopes is already invertible before Kummer descent. -/
@[expose] def envelopeInclusion : commonTotal c ≅ sourceTotal c :=
  Functor.isoWhiskerRight (@asIso _ _ _ _ _ (good_envelope c).isIso) (L)

/-- The evaluation on the same preimages, including the empty Čech terms. -/
@[expose] def wittEvaluation : commonTotal c ⟶ targetTotal c :=
  Functor.whiskerRight ((δ).map (toWitt c)) (L)

theorem wittEvaluation_isIso (h : ∀ X, Marked.CoverCriterion c X) :
    IsIso (wittEvaluation c) :=
  (Functor.isoWhiskerRight (@asIso _ _ _ _ _ (good_witt c h).isIso) (L)).isIso_hom

theorem inclusion_comparison :
    (envelopeInclusion c).hom ≫ strictComparison c = wittEvaluation c := by
  have := (good_envelope c).isIso
  change Functor.whiskerRight ((δ).map (toEnvelope c)) (L) ≫
    Functor.whiskerRight (inv ((δ).map (toEnvelope c)) ≫ (δ).map (toWitt c)) (L) = _
  rw [← Functor.whiskerRight_comp, IsIso.hom_inv_id_assoc]
  rfl

/-- The Taylor marking uses the comparison of the q-site and the envelope total. -/
@[expose] def taylorMarking : P ⋙ taylorOverPeriod c ≅ sourceTotal c :=
  Functor.isoWhiskerLeft P (taylorQ c) ≪≫ qMarking c

/-- The Habiro marking through completed h-factorial cochains followed by
the common preimage model of the envelope total. -/
@[expose] def habiroMarking : P ⋙ habiroOverPeriod c ≅ commonTotal c :=
  Functor.isoWhiskerLeft P (factorialComparison c) ≪≫ taylorMarking c ≪≫
    (envelopeInclusion c).symm

section

variable {E : Type*} [Category* E] {A B C D F : E}

private theorem first_mark (i : A ≅ B) (j : B ≅ C) (k : D ≅ C) :
    (i ≪≫ j ≪≫ k.symm).hom ≫ k.hom = i.hom ≫ j.hom := by
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    k.inv_hom_id, Category.comp_id]

private theorem third_mark {E₀ : E} {f : A ⟶ B} {g : B ⟶ C} {i : A ⟶ D}
    {j : B ⟶ F} {l : D ⟶ F} {s : F ⟶ E₀} {k : D ⟶ E₀} {u : E₀ ⟶ C}
    (a : i ≫ l = f ≫ j) (b : j ≫ s ≫ u = g) (e : l ≫ s = k) :
    i ≫ k ≫ u = f ≫ g := by
  rw [← e, Category.assoc, ← Category.assoc, a, Category.assoc, b]

end

/-- Paper: Complete I.3.5.3.1, p. 102. The marked inclusion represents
the specified completed base change on every atlas and refinement. -/
theorem firstPeriod_atlas :
    (habiroMarking c).hom ≫ (envelopeInclusion c).hom =
      Functor.whiskerLeft P (firstComparison c).hom ≫ (taylorMarking c).hom := by
  rw [← factorialComparison_eq]
  exact first_mark (Functor.isoWhiskerLeft P (factorialComparison c)) (taylorMarking c)
    (envelopeInclusion c)

theorem taylorMarking_comparison (h : ∀ X, Marked.CoverCriterion c X) :
    (taylorMarking c).hom ≫ strictComparison c ≫ (mark h).hom =
      Functor.whiskerLeft P (secondPeriod c h).hom := by
  rw [secondPeriod_atlas]
  exact Category.assoc (Functor.whiskerLeft P (taylorQ c).hom) (qMarking c).hom _

/-- The composite is the direct Witt evaluation equipped with the same
markings as the two individual arrows. -/
theorem habiroPeriod_atlas (h : ∀ X, Marked.CoverCriterion c X) :
    (habiroMarking c).hom ≫ wittEvaluation c ≫ (mark h).hom =
      Functor.whiskerLeft P (habiroPeriod c h).hom := by
  exact (third_mark (firstPeriod_atlas c) (taylorMarking_comparison c h)
    (inclusion_comparison c)).trans (Functor.whiskerLeft_comp _ _ _).symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
