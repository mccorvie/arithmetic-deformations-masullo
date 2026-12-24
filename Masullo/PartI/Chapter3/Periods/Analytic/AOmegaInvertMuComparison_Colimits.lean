module

public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Fibre
public import StacksFrontier.CategoryTheory.Sites.Cohomology.FilteredColimits.SectionsOnALocallySmallSite

/-!
# Filtered colimits on the lifted Zariski site

Paper: Complete, Theorem I.3.5.3.2, p. 103. Finite refinements exist
also for the lifted category of opens. This lets us use Stacks 0739
directly in the coefficient universe of the formal projection.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.InvertMu

open CategoryTheory CategoryTheory.Limits Opposite Stacks.Cohomology
open TopologicalSpace

section

variable {X : Type} [TopologicalSpace X] [NoetherianSpace X]

private lemma finiteCover (U : FormalOpens X) (R : Sieve U) (hR : R ∈ liftedTopology X U) :
    ∃ E : PreZeroHypercover.{0} U, Finite E.I₀ ∧ E.sieve₀ ∈ liftedTopology X U ∧
      E.sieve₀ ≤ R := by
  classical
  have h (x : U.down) : ∃ (V : FormalOpens X) (g : V ⟶ U), R g ∧ x.val ∈ V.down :=
    hR x.val x.property
  choose V g hg hx using h
  obtain ⟨t, ht⟩ := (NoetherianSpace.isCompact (U.down : Set X)).elim_finite_subcover
    (fun x => ((V x).down : Set X)) (fun x => (V x).down.isOpen)
    (fun x h => Set.mem_iUnion.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩)
  let E : PreZeroHypercover.{0} U := ⟨↥t, fun i => V i.val, fun i => g i.val⟩
  refine ⟨E, inferInstanceAs (Finite ↥t), ?_, ?_⟩
  · intro x h
    obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp (ht h)
    exact ⟨V i, g i, E.sieve₀_f ⟨i, hi⟩, hix⟩
  · rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact hg i.val

private lemma intersections (U : FormalOpens X) (E : PreZeroHypercover.{0} U)
    (h : Finite E.I₀) : HasIntersectionsIn Set.univ E := by
  have : HasLimits (FormalOpens X) := Adjunction.has_limits_of_equivalence (formalEquiv X).inverse
  refine ⟨h, trivial, fun _ => trivial, fun n a => ?_⟩
  exact ⟨limit.cone _, ⟨limit.isLimit _⟩, trivial⟩

local instance opensGrothendieck {D : Type*} [Category* D] [EssentiallySmall.{1} D]
    (T : GrothendieckTopology D) [HasSheafify T AddCommGrpCat.{1}] :
    IsGrothendieckAbelian.{1} (Sheaf T AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} T AddCommGrpCat.{1}

/-- On every open of a Noetherian space the canonical map from the filtered
colimit of the cohomology groups to cohomology of the colimit is invertible. -/
theorem colimitSections (U : FormalOpens X) (n : ℕ)
    {I : Type 1} [SmallCategory I] [IsFiltered I]
    (F : I ⥤ Sheaf (liftedTopology X) AddCommGrpCat.{1}) :
    IsIso (colimit.post F
      (((sheafSections (liftedTopology X) AddCommGrpCat.{1}).obj (op U)).rightDerived n)) := by
  let Cov (V : FormalOpens X) : Set (PreZeroHypercover.{0} V) :=
    {E | Finite E.I₀ ∧ E.sieve₀ ∈ liftedTopology X V}
  apply isIso_colimit_post_rightDerived_sheafSections_largeCoefficients.{0,0,0,1}
    (liftedTopology X) Set.univ Cov (fun _ _ h => h.2)
    (fun V E h => intersections V E h.1) _ n U trivial F
  intro V _ R hR
  obtain ⟨E, hf, hc, hle⟩ := finiteCover V R hR
  exact ⟨E, ⟨hf, hc⟩, hle⟩

end

end Masullo.Foundations.PrismaticSite.AOmega.InvertMu
