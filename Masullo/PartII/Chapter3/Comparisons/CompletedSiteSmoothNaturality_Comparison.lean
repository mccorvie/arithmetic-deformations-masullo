module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Complete
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Direct
import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Witness
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Nakayama

/-!
# The second equivalence on all smooth tests

Paper: Complete Theorem II.3.7.1.4, pp. 205–206. For `X` smooth over `A₀` the map `smoothJoint` from the
cohomology of the diagram of factorial rings on all smooth tests to the cochains with values in the
completed envelopes is natural for an arbitrary map `g : Y ⟶ X`. We prove that it is the comparison
`siteComparison` of the uncompleted site, followed by the evaluation of prismatic cohomology on the
smooth tests. Both maps have the same restriction to the affine étale charts, and after
`(p, I)`-completion this restriction is an isomorphism on the two sides.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimeComparison PrimewiseComparisonUncompleted UncompletedSiteCompletion
open UncompletedProper StringCobar Masullo.PartII.Chapter3.EtaleRestriction
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Paste

variable {C : Type*} [Category* C]

private theorem paste_three {S S' O O' W W' E E' : C} {σ : S ⟶ O} {σ' : S' ⟶ O'} {j : O ⟶ W}
    {j' : O' ⟶ W'} {v : W ⟶ E} {v' : W' ⟶ E'} {r : S ⟶ S'} {r₁ : O ⟶ O'} {r₂ : W ⟶ W'} {r₃ : E ⟶ E'}
    (h₁ : σ ≫ r₁ = r ≫ σ') (h₂ : j ≫ r₂ = r₁ ≫ j') (h₃ : v ≫ r₃ = r₂ ≫ v') :
    (σ ≫ j ≫ v) ≫ r₃ = r ≫ σ' ≫ j' ≫ v' := by
  rw [Category.assoc, Category.assoc, h₃, reassoc_of% h₂, reassoc_of% h₁]

private theorem compare_ends {S S' K D E F : C} {s : S ⟶ S'} {n : S' ⟶ K} {κ : K ⟶ D} {a : D ⟶ E}
    {c : E ⟶ F} {α : D ⟶ F} {j : S ⟶ E} {l : S' ⟶ F} (h₁ : a ≫ c = α) (h₂ : n ≫ κ ≫ α = l)
    (h₃ : j ≫ c = s ≫ l) (hc : Mono c) : s ≫ n ≫ κ ≫ a = j := by
  rw [← cancel_mono c, h₃, ← h₂, ← h₁]
  simp only [Category.assoc]

end Paste

section Joint

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (E : AdamsPresentations N k p J)
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) {f' : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "TC" => total B
local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "b" => UncompletedSiteCompletion.generator N
local notation "ι" => DerivedCategory.Plus.ι
local notation "S(" F ")" => Functor.obj ι (testSite (SmoothChart.toPresentation F) N k)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The comparison map on all smooth tests: the cohomology
of the diagram of factorial rings, as cochains on strings of smooth tests, mapped by the joint map at
every last vertex to the cochains with values in the completed envelopes. -/
@[expose] def smoothJoint : (raise A).obj S(f) ⟶ (V).obj ((Rs).obj ((TC).obj (smoothAlgebra E f))) :=
  (ι).map (smoothStrings f N k) ≫
    (stringTotal A).map (stringMap (presentationJoint (SmoothChart.toPresentation f) N k p J E)) ≫
      (smoothValue N k p J E f).hom

variable {f} in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The comparison map on smooth tests is natural for an
arbitrary map `g : Y ⟶ X` of `A₀`-schemes. -/
theorem smoothJoint_push (g : Y ⟶ X) (w : g ≫ f = f') :
    smoothJoint N k p J E f ≫ (V).map ((Rs).map ((TC).map (smoothAlgebraPull E g w))) =
      (raise A).map ((ι).map (smoothRestriction N k g w)) ≫ smoothJoint N k p J E f' := by
  have h₁ := ((ι).map_comp _ _).symm.trans ((congrArg (ι).map (smoothStrings_natural N k g w)).trans
    ((ι).map_comp _ _))
  exact paste_three h₁ (stringMap_pull _ _ _ _ _ (presentationJoint_reindex
    (SmoothChart.toPresentation f) (SmoothChart.postcompose g w) N k p J E))
    (smoothValue_push N k p J E g w)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). The comparison map on smooth tests is universal
among the maps to complexes which are complete at `I` and `p`. -/
theorem smoothJoint_universal : PrimeUniversal b (p.val : A) (smoothJoint N k p J E f) := by
  have h₁ : IsIso ((ι).map (smoothStrings f N k)) :=
    have : IsIso (smoothStrings f N k) := testSiteStrings_isIso (SmoothChart.toPresentation f) N k
    Functor.map_isIso (ι) (smoothStrings f N k)
  have h₂ : ClosedFibreIso b (p.val : A) ((stringTotal A).map (stringMap
      (presentationJoint (SmoothChart.toPresentation f) N k p J E))) :=
    stringMap_fibre _ (presentationJoint_residue (SmoothChart.toPresentation f) N k p J E)
  exact (PrimeUniversal.of_isIso _ h₁).comp ((PrimeUniversal.of_closedFibre h₂).comp
    (.of_isIso _ (smoothValue N k p J E f).isIso_hom))

/-- The cochains on smooth tests are complete at the generator of `I` and at `p`. -/
theorem smoothAlgebra_complete :
    IsDerivedCompleteAt ((V).obj ((Rs).obj ((TC).obj (smoothAlgebra E f)))) b ∧
      IsDerivedCompleteAt ((V).obj ((Rs).obj ((TC).obj (smoothAlgebra E f)))) (p.val : A) :=
  total_complete N p J (smoothAlgebra E f) fun a => TauCeti.IsDerivedComplete.pi
    (fun s : Fin (a.len + 1) ⥤ SmoothChart f × SimplexCategory =>
      test_ring_complete ((smoothTests E f).obj (s.obj (Fin.last a.len))))

variable [Smooth f]

/-- The marked cochains are complete at the generator of `I` and at `p`. -/
theorem marked_complete :
    IsDerivedCompleteAt ((V).obj ((Rs).obj (KpB f N k p J))) b ∧
      IsDerivedCompleteAt ((V).obj ((Rs).obj (KpB f N k p J))) (p.val : A) :=
  total_complete N p J (KpAlgebra f N k p J) fun a => TauCeti.IsDerivedComplete.pi
    (fun s : Fin (a.len + 1) ⥤ Masullo.PartII.Chapter2.Chart f × SimplexCategory =>
      test_ring_complete ((markedCharts f N k p J).test.obj (s.obj (Fin.last a.len))))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On the affine étale charts the comparison map on smooth
tests is the joint map of the primewise comparison, on the cohomology of the uncompleted site. -/
theorem smoothJoint_charts :
    smoothJoint N k p J E f ≫ (V).map ((Rs).map ((TC).map
        (smoothAlgebraCharts E f (markedCharts f N k p J)))) =
      (raise A).map ((ι).map (smoothToSite f N k)) ≫ (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom := by
  have h₁ := ((ι).map_comp _ _).symm.trans ((congrArg (ι).map (smoothStrings_charts f N k)).trans
    ((ι).map_comp _ _))
  exact paste_three h₁ (stringMap_pull _ _ _ _ _
    (presentationJoint_charts f N k p J E (markedCharts f N k p J))) (smoothValue_charts N k p J E f)

end Joint

section Site

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)
  (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))

attribute [local instance] SmoothOver.smooth

local notation "b" => UncompletedSiteCompletion.generator N
local notation "ι" => DerivedCategory.Plus.ι

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map `directToSite` is an isomorphism after derived
`(p, I)`-completion. -/
theorem completeAtPrime_directToSite_isIso :
    IsIso ((completeAtPrime G p).map (directToSite N k X)) := by
  have h := completeAtPrime_testsToSite_isIso N k p X
  rw [← testsToSite_witnessDefect, Functor.map_comp]
  exact IsIso.comp_isIso' h ((completeAtPrime G p).mapIso (witnessDefect N k X.structureMap)).isIso_hom

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Restriction from the site of all smooth tests to the
uncompleted site of `X` is an isomorphism after derived `(p, I)`-completion. -/
theorem completeAtPrime_smoothToSite_isIso :
    IsIso ((completeAtPrime G p).map (smoothToSite X.structureMap N k)) := by
  have h := completeAtPrime_directToSite_isIso N k p X
  have := testDirect_isIso N k (SmoothChart.toPresentation X.structureMap)
  have e := (congrArg (completeAtPrime G p).map (testDirect_charts N k X)).symm.trans
    ((completeAtPrime G p).map_comp _ _)
  have h₁ : IsIso ((completeAtPrime G p).map
    (testDirect N k (SmoothChart.toPresentation X.structureMap))) := Functor.map_isIso _ _
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₁ ((congrArg IsIso e).mp h)

/-- The restriction from the site of all smooth tests is universal for complete targets. -/
theorem smoothToSite_universal : PrimeUniversal b (p.val : A)
    ((raise A).map ((ι).map (smoothToSite X.structureMap N k))) :=
  raised_universal_of_isIso N p _ (completeAtPrime_smoothToSite_isIso N k p X)

variable (J : JointCompletion N) (E : AdamsPresentations N k p J)

local notation "f" => SmoothOver.structureMap X
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "TC" => total B
local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "uS" => NatTrans.app (primeCompletionUnitO G p) (Functor.obj ι (siteCohomology f N k))

/-- The joint map of the primewise comparison, on the cohomology of the uncompleted site, is universal
for complete targets. -/
theorem chartJoint_universal : PrimeUniversal b (p.val : A) ((siteStrings f N k).hom ≫
    (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
      (markedValue f N k p J).hom) :=
  (PrimeUniversal.of_isIso _ (siteStrings f N k).isIso_hom).comp
    ((PrimeUniversal.of_closedFibre (stringMap_fibre _
      (jointMap_residue f N k p J (markedCharts f N k p J)))).comp
        (.of_isIso _ (markedValue f N k p J).isIso_hom))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). Cochains on all smooth tests with values in the
completed envelopes restrict isomorphically to the cochains on the marked charts. -/
theorem smoothAlgebraCharts_isIso : IsIso ((V).map ((Rs).map ((TC).map
    (smoothAlgebraCharts E f (markedCharts f N k p J))))) := by
  suffices h : PrimeUniversal b (p.val : A) _ from
    h.isIso (smoothAlgebra_complete N k p J E f) (marked_complete N k p J f)
  refine .of_comp (smoothJoint_universal N k p J E f) ?_
  rw [smoothJoint_charts]
  exact (smoothToSite_universal N k p X).comp (chartJoint_universal N k p X J)

variable [Fact p.val.Prime]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Evaluation of the cohomology of the flat prismatic site
of `X_p^(1)` on all smooth tests is an isomorphism. -/
theorem smoothAdams_isIso : IsIso ((V).map ((Rs).map (smoothAdams E f))) := by
  have h₁ := smoothAlgebraCharts_isIso N k p X J E
  have h₂ : (V).map ((Rs).map (smoothAdams E f)) ≫ (V).map ((Rs).map ((TC).map
      (smoothAlgebraCharts E f (markedCharts f N k p J)))) =
      (V).map ((Rs).map (adamsAlphaB f N k p J).hom) :=
    (((Rs) ⋙ (V)).map_comp _ _).symm.trans (congrArg ((Rs) ⋙ (V)).map (smoothAdams_charts E f))
  have h₃ : IsIso ((V).map ((Rs).map (smoothAdams E f)) ≫ (V).map ((Rs).map ((TC).map
      (smoothAlgebraCharts E f (markedCharts f N k p J))))) := by
    rw [h₂]
    exact ((V).mapIso ((Rs).mapIso (adamsAlphaB f N k p J))).isIso_hom
  exact IsIso.of_isIso_comp_right _ ((V).map ((Rs).map ((TC).map
    (smoothAlgebraCharts E f (markedCharts f N k p J)))))

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. On the cohomology of the site of all smooth tests,
the comparison `siteComparison` followed by evaluation on the smooth tests is the comparison map
`smoothJoint`, which does not refer to the uncompleted site of `X`. -/
theorem siteComparison_smoothJoint :
    (raise A).map ((ι).map (smoothToSite f N k)) ≫ (raise A).map uS ≫
        (siteComparison f N k p J).hom ≫ (V).map ((Rs).map (smoothAdams E f)) =
      smoothJoint N k p J E f := by
  have h₁ : (V).map ((Rs).map (smoothAdams E f)) ≫ (V).map ((Rs).map ((TC).map
      (smoothAlgebraCharts E f (markedCharts f N k p J)))) =
      (V).map ((Rs).map (adamsAlphaB f N k p J).hom) :=
    (((Rs) ⋙ (V)).map_comp _ _).symm.trans (congrArg ((Rs) ⋙ (V)).map (smoothAdams_charts E f))
  have := smoothAlgebraCharts_isIso N k p X J E
  exact compare_ends h₁ (siteComparison_charts f N k p J) (smoothJoint_charts N k p J E f) inferInstance

end Site

end Masullo.ADIV.CompletedEtaleComparison
