module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Integral
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Plus

/-!
# The perfectoid Kummer cover of the affine generic fibre

Paper: Complete, I.3.5.3.1, p. 102. We keep track of the map all the
way to the generic fibre, including the projection from level zero.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

section

universe u

variable {C : Type u} [Category.{0} C] [HasFiniteLimits C]

/-- Attach a surjective étale map at the bottom of a countable covering tower. -/
theorem sequence_cover_base (S : Data C) (U : ℕᵒᵖ ⥤ C)
    (h : ∀ n, S.transition (U.map (homOfLE (Nat.le_succ n)).op))
    {A : C} (f : U.obj (op 0) ⟶ A) (hf : S.etale f) (hs : S.covering f) :
    Sieve.generate (Presieve.singleton (sequenceProjection S U h ≫ (ν S).map f)) ∈
      ProEtaleSite S ((ν S).obj A) := by
  apply covers
  rw [mem_families]
  constructor
  · rintro _ _ ⟨⟩
    obtain ⟨W, t, e, hW, ht, he, eq⟩ := projection_arrow U S (sequence_transitions S U h)
    have ef : Relative S.etale ((constPro C).map f) :=
      (relative_iff _ _).mpr ⟨_, _, f, 𝟙 _, 𝟙 _, hf, IsPullback.of_id_fst⟩
    refine ⟨W, t, e ≫ (constPro C).map f, hW, ht, (Relative S.etale).comp_mem _ _ he ef, ?_⟩
    erw [← Category.assoc, eq]
    rfl
  · intro x
    let e := νPoints S
    obtain ⟨y, hy⟩ := (S.covering_iff f).mp hs (e.hom.app A x)
    obtain ⟨z, hz⟩ := sequence_surjective S U h (e.inv.app _ y)
    refine ⟨_, _, Presieve.singleton.mk, z, ?_⟩
    rw [Functor.map_comp, ConcreteCategory.comp_apply, hz]
    exact (ConcreteCategory.congr_hom (e.inv.naturality f) y).symm.trans
      ((congrArg (e.inv.app A) hy).trans (ConcreteCategory.congr_hom (e.hom_inv_id_app A) x))

end

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s

/-- Map from the zeroth normalized finite cover to the terminal étale object. -/
@[expose] def periodBaseMap : (periodTower c F s).obj (op 0) ⟶ AnalyticEtale.base hn :=
  AnalyticEtale.homMk (periodModel c F s 0).π (Category.comp_id _)

/-- The map from the Kummer pro-object to the actual generic fibre. -/
@[expose] def periodCover : periodObject c F s ⟶ (ν_X X hn).obj (AnalyticEtale.base hn) :=
  sequenceProjection S (periodTower c F s) (periodStep c F s) ≫ (ν S).map (periodBaseMap c F s)

/-- Paper: Complete, I.3.5.3.1, p. 102. The enlarged tower covers the affine
generic fibre in its analytic pro-étale topology. -/
theorem periodCover_mem :
    Sieve.generate (Presieve.singleton (periodCover c F s)) ∈
      analyticTopology X hn ((ν_X X hn).obj (AnalyticEtale.base hn)) :=
  letI := AnalyticEtale.finiteLimits hn
  sequence_cover_base S (periodTower c F s) (periodStep c F s) (periodBaseMap c F s)
    (AnalyticEtale.etale_map hn _) ((periodModel c F s 0).π_surj (periodMap_faithfullyFlat c F s 0))

/-- The maps from actual analytic global functions to the generic limit. -/
@[expose] def periodCocone :
    Cocone ((periodTower c F s).rightOp ⋙ analyticFunctions X) :=
  (Cocone.precompose (periodCharts c F s).sections.hom).obj (kummerCocone c b U)

/-- The ring whose integral closure is completed is the colimit of analytic functions. -/
def periodColimit : IsColimit (periodCocone c F s) :=
  (IsColimit.precomposeHomEquiv (periodCharts c F s).sections _).symm (kummerColimit c b U)

/-- The actual plus subring of the perfectoid Tate pair of the cover. -/
def periodPlusEquiv : Completed c b U ≃+*
    (GenericRing.pair p.val (Completed c b U)).plus :=
  kummerPlusEquiv c b U

local notation "D" n:max => FiniteModel.chart (periodModel c F s n)
local notation "L" => GenericLimit c b U
local notation "B" => Completed c b U

/-- The coordinate inclusions of the finite Huber pairs coincide with the
structure maps of the colimit of the analytic structure rings. -/
theorem periodCocone_apply (n : ℕ) (x : (D n).R) :
    (periodCocone c F s).ι.app n ((chartFunctions (D n)).inv x) =
      periodInclusion c F s n x := by
  change periodInclusion c F s n
    ((chartFunctions (D n)).hom ((chartFunctions (D n)).inv x)) = _
  exact congrArg (periodInclusion c F s n)
    (ConcreteCategory.congr_hom (chartFunctions (D n)).inv_hom_id x)

/-- Paper: Complete, I.3.5.3.1, p. 102. The affinoid tower covers the base.
The analytic colimit has as integral elements the union of the chart plus
rings, with perfectoid completed generic fibre and the specified plus ring. -/
theorem period_affinoidPerfectoid :
    Sieve.generate (Presieve.singleton (periodCover c F s)) ∈
      analyticTopology X hn ((ν_X X hn).obj (AnalyticEtale.base hn)) ∧
    Nonempty (IsColimit (periodCocone c F s)) ∧
    (∀ z : L, z ∈ plus c b U ↔ ∃ (n : ℕ) (x : (D n).R), x ∈ (D n).pair.plus ∧
      (periodCocone c F s).ι.app n ((chartFunctions (D n)).inv x) = z) ∧
    (GenericRing.pair p.val B).plus = (algebraMap B (GenericRing p.val B)).range ∧
    Nonempty (B ≃+* (GenericRing.pair p.val B).plus) ∧
    (letI := completeSpace_of_hasBasis (GenericRing.basis p.val B) (kummer_regular c b U)
     letI := t2Space_of_hasBasis (GenericRing.basis p.val B) (kummer_regular c b U)
     IsPerfectoidTateRing p.val (GenericRing p.val B)) := by
  refine ⟨periodCover_mem c F s, ⟨periodColimit c F s⟩, ?_, kummer_plus c b U,
    ⟨periodPlusEquiv c F s⟩, period_perfectoid c F s⟩
  intro z
  refine (periodPlus_union c F s z).trans (exists_congr fun n =>
    exists_congr fun x => and_congr_right fun _ => ?_)
  exact iff_of_eq (congrArg (· = z) (periodCocone_apply c F s n x).symm)

end Masullo.Foundations.PrismaticSite.ProEtale
