module
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.OverSliceContinuity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ComparingBigSmall.HTorsionInverseImageComparison
import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.BigSiteSheafCohomology

/-! Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction of étale sheaves on all schemes to the
slice of a big étale site. -/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
universe u

variable (E : BigEtaleSite.{u})

private theorem small_refinement {X : E.Scheme} {R : Sieve X.obj}
    (hR : R ∈ Scheme.etaleTopology.{u} X.obj) :
    ∃ V : PreZeroHypercover.{u+1} X, V.presieve₀ ∈ E.precoverage X ∧
      ∀ i, R.arrows (E.inclusion.map (V.f i)) := by
  obtain ⟨U, hU⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hR
  have hU₁ := (Scheme.ofArrows_mem_precoverage_iff _).1 U.mem₀
  have key (x : X.obj) : ∃ (W : Scheme.{u}) (f : W ⟶ X.obj), IsAffine W ∧ Etale f ∧
      x ∈ Set.range f ∧ R.arrows f := by
    obtain ⟨i, y, hy⟩ := hU₁.1 x
    obtain ⟨_, ⟨O, hO, rfl⟩, hyO, -⟩ :=
      (U.X i).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    have : Etale (U.f i) := hU₁.2 i
    refine ⟨O, Scheme.Opens.ι O ≫ U.f i, hO, inferInstance, ⟨⟨y, hyO⟩, hy⟩, ?_⟩
    exact R.downward_closed (hU _ _ ⟨i⟩) (Scheme.Opens.ι O)
  choose W f ha he hx hR' using key
  have hs (x : X.obj) : (W x).size < E.cutoff := by
    have := ha x
    have := he x
    exact (Scheme.size_le_of_locallyOfFiniteType (f x)).trans_lt X.property
  let V : PreZeroHypercover.{u+1} X :=
    { I₀ := ULift.{u+1} X.obj
      X := fun x ↦ ⟨W x.down, hs x.down⟩
      f := fun x ↦ ⟨f x.down⟩ }
  have hV : IsEtaleCovering ⟨X, V⟩ :=
    (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun x ↦ ⟨⟨x⟩, hx x⟩, fun x ↦ he x.down⟩
  obtain ⟨⟨Y, V'⟩, hV', hT, hc⟩ := E.exists_covering_rep ⟨X, V⟩ hV
  change X = Y at hT
  subst hT
  exact ⟨V, ⟨V', PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hc, hV'⟩,
    fun i ↦ hR' i.down⟩

private theorem below_cocontinuous :
    E.inclusion.IsCocontinuous E.topology Scheme.etaleTopology.{u} := by
  constructor
  intro X R hR
  obtain ⟨V, hV, h⟩ := small_refinement E hR
  refine E.topology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck hV)
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact h

private theorem below_continuous :
    E.inclusion.IsContinuous E.topology Scheme.etaleTopology.{u} :=
  isContinuous_schemeBelowInclusion .etale E

variable (X : E.Scheme)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Schemes over `X` in a big étale site,
viewed as schemes. -/
@[expose] public def slice : Over X ⥤ Scheme.{u} := Over.forget X ⋙ E.inclusion

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The inclusion of schemes over `X` is continuous
for the étale topologies. -/
public theorem slice_continuous :
    (slice E X).IsContinuous (E.topology.over X) Scheme.etaleTopology.{u} :=
  have := below_continuous E
  Functor.isContinuous_comp _ _ _ E.topology _

private theorem slice_cocontinuous :
    (slice E X).IsCocontinuous (E.topology.over X) Scheme.etaleTopology.{u} :=
  have := below_cocontinuous E
  isCocontinuous_comp _ _ _ E.topology

attribute [local instance] slice_continuous slice_cocontinuous

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction of big étale sheaves to schemes
over `X`. -/
@[expose] public def slicedRestriction : Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1} ⥤
    Sheaf (E.topology.over X) AddCommGrpCat.{u+1} :=
  (slice E X).sheafPushforwardContinuous _ (E.topology.over X) Scheme.etaleTopology.{u}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction to schemes over `X` is additive. -/
public instance slicedRestriction_additive : (slicedRestriction E X).Additive := ⟨by intros; rfl⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction to schemes over `X` is exact. -/
public theorem slicedRestriction_homology : (slicedRestriction E X).PreservesHomology := by
  have : PreservesFiniteColimits (slicedRestriction E X) :=
    Stacks.Cohomology.BiggerSite.preservesFiniteColimits_sheafPushforwardContinuous
      (E.topology.over X) Scheme.etaleTopology.{u} (slice E X) _
  have : PreservesFiniteLimits (slicedRestriction E X) := by
    unfold slicedRestriction
    infer_instance
  infer_instance

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction to schemes over `X` preserves injective
sheaves. -/
public theorem slicedRestriction_injective : (slicedRestriction E X).PreservesInjectiveObjects := by
  have : HasFiniteLimits E.Scheme := schemeSizeBelow_hasFiniteLimits E.cutoff E.aleph0_lt_cutoff
  have : PreservesFiniteLimits E.inclusion := by
    have h₁ : PreservesLimitsOfShape (Discrete.{0} PEmpty) E.inclusion := by
      have : (schemeSizeBelow E.cutoff).IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) :=
        schemeSizeBelow_closedUnderTerminal E.cutoff E.aleph0_lt_cutoff
      infer_instance
    have h₂ : PreservesLimitsOfShape WalkingCospan E.inclusion := inferInstance
    exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _
  have h₁ : PreservesLimitsOfShape WalkingCospan (slice E X) := by unfold slice; infer_instance
  have h₂ : PreservesLimitsOfShape WalkingParallelPair (slice E X) := by
    unfold slice; infer_instance
  exact Stacks.Cohomology.BiggerSite.preservesInjectiveObjects_sheafPushforwardContinuous.{u+1}
    (E.topology.over X) Scheme.etaleTopology.{u} (slice E X)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Constant sheaves restrict to constant sheaves
over `X`. -/
public def slicedConstant (A : AddCommGrpCat.{u+1}) :
    (constantSheaf (E.topology.over X) _).obj A ≅
      (slicedRestriction E X).obj ((constantSheaf Scheme.etaleTopology.{u} _).obj A) :=
  ((slice E X).pushforwardContinuousSheafificationCompatibility _ (E.topology.over X)
    Scheme.etaleTopology.{u}).app ((Functor.const _).obj A)

end Masullo.Complete.BettiLattices.FormalGluing.Support
