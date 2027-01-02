module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Path
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Pull
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Atlas
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Constant
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Fraction
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Joint
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPeriodSections

/-!
# A marked comparison on the atlas

Paper: Complete I.3.5.3.1, pp. 102–103. The augmentation, inclusion of
finite stages, specialization, and both original period maps use one
simultaneous algebra limit and its module marking.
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

open Principal.Tuple SSet SSet.HomotopyCategory CechLimit OperatorDescent Strings SectionLimit
open AlgebraRoof.Family

local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Ex" => Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)
local notation "P" => Atlas.projection

open OperatorSingleton
local notation "δ" => Rows.derived RW Atlas SimplexCategory
local notation "V₀" => path c
local notation "T₀" => Total (Rows.together (V₀))
local notation "m(" T ")" => CategoryTheory.Functor.curry.obj (Total.values T) ≅ (V₀) ⋙ δ
local notation "G" => nerveMap (Atlas.underlying ⋙ ordinary c) ≫ OperatorRealization.algebras RW
local notation "a₀" => Step.augmentBase
local notation "l₀" => Step.includeStage
local notation "r₀" => Step.evaluate
local notation "l₁" => WalkingSpan.Hom.fst
local notation "r₁" => WalkingSpan.Hom.snd
local notation "H₀" => Marked.coverCriterion c

/-- The underlying fraction, with the actual Čech augmentation. -/
@[expose] def rawMap :
    (δ).obj ((V₀).obj .startNode) ⟶ (δ).obj (envelopes c) :=
  (δ).map (ordinaryAugmentation c) ≫
    Rows.ratio (insertRows c) (specializeRows c ≫ toRows c) (insertRows_quasi c)

/-- The triangle uses precisely the restriction of this larger cone.
The additional edge retains both its composition triangle and its
description on the underlying Čech complexes. -/
@[expose] def Augmented (t : Ex) : Prop :=
  ∃ (T : T₀) (m : m(T))
      (d : Rows.Descent P (pullTotal T lastSpan (path_last c)) l₁ r₁)
      (f : Edge pt(Rows.row T .openTerms) pt(Rows.row T .envelope))
      (g : Edge pt(Rows.row T .startNode) pt(Rows.row T .envelope)),
    t = ⟨pullTotal T lastSpan (path_last c), pullMarks T lastSpan (path_last c) m, d⟩ ∧
    Alike (G) (Rows.row T .startNode) ∧
    Alike (Rows.row T .envelope) (nerveMap P ≫ t.descent.source) ∧
    (Rows.move T l₀).IsEquivalence ∧
    homMk (Rows.move T l₀) ≫ homMk f = homMk (Rows.move T r₀) ∧
    Nonempty ((Rows.move T a₀).CompStruct f g) ∧
    (Rows.label T m .startNode).inv ≫ Rows.readOver g ≫
      (Rows.label T m .envelope).hom = rawMap c

theorem simultaneous (T : T₀) (m : m(T))
    (d : Rows.Descent P (pullTotal T lastSpan (path_last c)) l₁ r₁) :
    Augmented c ⟨pullTotal T lastSpan (path_last c), pullMarks T lastSpan (path_last c) m, d⟩ := by
  let t : Ex := ⟨pullTotal T lastSpan (path_last c), pullMarks T lastSpan (path_last c) m, d⟩
  obtain ⟨f, g, h, v, e⟩ := augmented_fraction T a₀ l₀ r₀ m (insertRows_quasi c)
  refine ⟨T, m, d, f, g, rfl, ?_, ?_, Rows.move_equiv T l₀ (insertRows_quasi c), h, v, e⟩
  · rw [← rowTotal_functor]
    exact base_equivalence (Atlas.underlying ⋙ ordinary c) (rowTotal T .startNode)
  · have z := along_source c t
    change Alike (Rows.row (pullTotal T lastSpan (path_last c)) .left) _ at z
    rw [pullTotal_row] at z
    exact z

theorem joint_augmented :
    ∃ (t : Ex) (U : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (i : Edge pt(U) pt(t.descent.source)) (j : Edge pt(U) pt(t.descent.target)),
      Augmented c t ∧ Rows.Joint t i j ∧ i.IsEquivalence ∧ j.IsEquivalence := by
  have := small_changes
  obtain ⟨T⟩ := exists_total (Rows.together (path c))
  obtain ⟨m⟩ := Rows.mark (path c) T
  obtain ⟨d, U, i, j, w, hi, hj⟩ :=
    jointWith P (toEnvelope c) (toWitt c) (pullTotal T lastSpan (path_last c))
      (pullMarks T lastSpan (path_last c) m) Atlas.contractions Atlas.hits
      (independent_of_cover c) (good_envelope c) (good_witt c H₀)
  exact ⟨_, U, i, j, simultaneous c T m d, w, hi, hj⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
