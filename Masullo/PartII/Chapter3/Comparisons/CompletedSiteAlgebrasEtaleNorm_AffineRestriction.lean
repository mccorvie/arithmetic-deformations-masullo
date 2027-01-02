module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_KanRestriction
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Naturality
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Restriction
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence

/-!
# Étale restriction of the affine complexes and their completion

Paper: Complete Equation (II.2.3.1.1), p. 164, and Theorem II.3.7.1.4, pp. 205–206. The derived
limit of the affine complexes `C_{H_A}(R)` restricts along an étale map `π : Y ⟶ X`, by the inverse
of `affineRestriction` (`affineLimitRestriction`). The map from the complexes `C_{H_A,V}(R)`, the
comparison with strings of étale rings, and the two maps to the completion of `C_A^et` and to the
étale algebra all commute with this restriction.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 StringCobar CompletedSupplements PrimeComparison
open UncompletedSiteCompletion UncompletedProper Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
open DerivedCategory.Plus (Q)

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] Foundations.ChartSite.instHasLimitsModule
  Foundations.ChartSite.instGrothendieckDiagram Foundations.ChartSite.instLimAdditive

section Pull
variable {A : Type u} [CommRing A] {C T : Type (u + 1)} [Category.{u} C] [Category.{u} T]
  (v : T ⥤ C) {F F₁ : C ⥤ CosimplicialObject (ModuleCat.{u} A)}
  {F' F₁' : T ⥤ CosimplicialObject (ModuleCat.{u} A)}

theorem normalizedPullPlus_whisker (t : F ⟶ F₁) (a : v ⋙ F₁ ⟶ F') :
    (reindex A v).mapCochainComplexPlus.map (natPlus.map (normalizedMap t)) ≫
        normalizedPullPlus v a = normalizedPullPlus v (Functor.whiskerLeft v t ≫ a) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (natPlusIso_natural (reindex A v) (normalizedMap t))).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (natPlus.map_comp _ _).symm.trans (congrArg natPlus.map (HomologicalComplex.hom_ext _ _
    fun _ => NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))))

theorem normalizedPullPlus_map (a : v ⋙ F ⟶ F') (t : F' ⟶ F₁') :
    normalizedPullPlus v a ≫ natPlus.map (normalizedMap t) = normalizedPullPlus v (a ≫ t) := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (natPlus.map_comp _ _).symm.trans (congrArg natPlus.map (HomologicalComplex.hom_ext _ _
    fun _ => NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))))

end Pull

section General
variable {D : Type*} [Category* D]

private theorem paste_levels {X₀ X₁ X₂ X₃ X₄ X₅ : D} {c : X₀ ⟶ X₁} {i : X₁ ⟶ X₂} {k' : X₂ ⟶ X₃}
    (hk : IsIso k') {k : X₁ ⟶ X₄} {n : X₄ ⟶ X₃} {l : X₀ ⟶ X₅} {c' : X₅ ⟶ X₂} {m : X₀ ⟶ X₄}
    {m' : X₅ ⟶ X₃} {q : X₀ ⟶ X₃} (h₁ : i ≫ k' = k ≫ n) (h₂ : c ≫ k = m)
    (h₃ : m ≫ n = q) (h₄ : c' ≫ k' = m') (h₅ : l ≫ m' = q) : c ≫ i = l ≫ c' := by
  rw [← cancel_mono k', Category.assoc, Category.assoc, h₁, reassoc_of% h₂, h₃, h₄, h₅]

private theorem paste_strings {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : D} {p : X₀ ⟶ Y₀} {k' : Y₀ ⟶ Y₁}
    {s' : Y₁ ⟶ Y₂} {e' : Y₂ ⟶ Y₃} {k : X₀ ⟶ X₁} {n : X₁ ⟶ Y₁} {s : X₁ ⟶ X₂} {m : X₂ ⟶ Y₂}
    {e : X₂ ⟶ X₃} {q : X₃ ⟶ Y₃} (h₁ : p ≫ k' = k ≫ n) (h₂ : n ≫ s' = s ≫ m)
    (h₃ : m ≫ e' = e ≫ q) : p ≫ k' ≫ s' ≫ e' = (k ≫ s ≫ e) ≫ q := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

end General

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}} (π : Y ⟶ X)
  [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) [Smooth f]

local notation "v" => restrictChart π f
local notation "v₁" => Functor.prod (restrictChart π f) (𝟭 SimplexCategory)
local notation "RL" => derivedLimit A (Masullo.PartII.Chapter2.Chart f)
local notation "RLY" => derivedLimit A (Masullo.PartII.Chapter2.Chart (π ≫ f))
local notation "Res" => restrictToPresentations f
local notation "ResY" => restrictToPresentations (π ≫ f)
local notation "ηc" => Iso.hom (completedLevelsIso π f N k)

/-- The restriction of the affine complexes on the presentations of `Y`: the inverse of the
identification `affineRestriction`. -/
@[expose] def presentationsRestriction :
    (reindex A v).mapCochainComplexPlus.obj ((Res).mapCochainComplexPlus.obj
      (affineComplex f N k)) ⟶ (ResY).mapCochainComplexPlus.obj (affineComplex (π ≫ f) N k) :=
  haveI := affineRestriction_isIso ηc
  (ResY).mapCochainComplexPlus.map (inv (affineRestriction ηc))

/-- Under the identification with normalized cochains of the étale rings, the restriction of the
affine complexes is the restriction of the étale rings. -/
theorem presentationsRestriction_kan :
    presentationsRestriction π f N k ≫ restrictKan (levelsUnit (π ≫ f) N k) =
      (reindex A v).mapCochainComplexPlus.map (restrictKan (levelsUnit f N k)) ≫
        normalizedPullPlus v (Functor.whiskerLeft (Chart.toAffineEtale (π ≫ f))
          (etaleCosimplicialRestriction π f N k)) := by
  have := affineRestriction_isIso ηc
  have h := restrictKan_restrict π (levelsUnit_restrict π f N k)
  have h₁ : presentationsRestriction π f N k ≫
      (ResY).mapCochainComplexPlus.map (affineRestriction ηc) = 𝟙 _ :=
    ((ResY).mapCochainComplexPlus.map_comp _ _).symm.trans ((congrArg
      (ResY).mapCochainComplexPlus.map (IsIso.inv_hom_id _)).trans
        ((ResY).mapCochainComplexPlus.map_id _))
  refine (congrArg (_ ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) h₁).trans (Category.id_comp _)

private theorem unit_square :
    Functor.whiskerLeft v (levelsUnit f N k) ≫ Functor.whiskerLeft (Chart.toAffineEtale (π ≫ f))
        (etaleCosimplicialRestriction π f N k) =
      (completedLevelsIso π f N k).inv ≫ levelsUnit (π ≫ f) N k := by
  refine ((Iso.inv_comp_eq _).mpr ?_).symm
  exact NatTrans.ext (funext fun c => NatTrans.ext (funext fun a => ModuleCat.hom_ext
    (LinearMap.ext fun x => (levelsUnit_restrict π f N k c a x).symm)))

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The maps `C_{H_A,V}(R) → C_{H_A}(R)` commute with
étale restriction. -/
theorem chartsToAffine_restrict :
    (reindex A v).mapCochainComplexPlus.map (chartsToAffine f (completedLevels f N k)) ≫
        presentationsRestriction π f N k =
      levelsRestriction π f N k ≫ chartsToAffine (π ≫ f) (completedLevels (π ≫ f) N k) := by
  refine paste_levels (restrictKan_isIso (π ≫ f) N k) (presentationsRestriction_kan π f N k)
    (((reindex A v).mapCochainComplexPlus.map_comp _ _).symm.trans
      (congrArg (reindex A v).mapCochainComplexPlus.map (chartsToAffine_restrictKan _)))
    (normalizedPullPlus_whisker v _ _) (chartsToAffine_restrictKan _) ?_
  exact (normalizedPullPlus_map v _ _).trans
    (congrArg (normalizedPullPlus v) (unit_square π f N k).symm)

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. Restriction of the derived limit of the affine
complexes along an étale map. -/
@[expose] def affineLimitRestriction : affineLimit f N k ⟶ affineLimit (π ≫ f) N k :=
  (limitPullback A v).app ((Res).mapCochainComplexPlus.obj (affineComplex f N k)) ≫
    (RLY).map (Q.map (presentationsRestriction π f N k))

/-- The map from the complexes `C_{H_A,V}(R)` to the affine complexes commutes with étale
restriction, in the derived limit. -/
theorem levelsToAffine_restrict :
    levelsToAffine f N k ≫ affineLimitRestriction π f N k =
      levelsLimitRestriction π f N k ≫ levelsToAffine (π ≫ f) N k := by
  have h₁ : (RL).map (Q.map (chartsToAffine f (completedLevels f N k))) ≫
      (limitPullback A v).app _ = (limitPullback A v).app _ ≫ (RLY).map (Q.map
        ((reindex A v).mapCochainComplexPlus.map (chartsToAffine f (completedLevels f N k)))) :=
    (limitPullback A v).naturality _
  have h₂ := ((Q ⋙ RLY).map_comp _ _).symm.trans ((congrArg (Q ⋙ RLY).map
    (chartsToAffine_restrict π f N k)).trans ((Q ⋙ RLY).map_comp _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

private theorem limit_kan :
    affineLimitRestriction π f N k ≫ (RLY).map (Q.map (restrictKan (levelsUnit (π ≫ f) N k))) =
      (RL).map (Q.map (restrictKan (levelsUnit f N k))) ≫ (limitPullback A v).app _ ≫
        (RLY).map (Q.map (normalizedPullPlus v (Functor.whiskerLeft
          (Chart.toAffineEtale (π ≫ f)) (etaleCosimplicialRestriction π f N k)))) := by
  have h₁ : (RL).map (Q.map (restrictKan (levelsUnit f N k))) ≫ (limitPullback A v).app _ =
      (limitPullback A v).app _ ≫ (RLY).map (Q.map
        ((reindex A v).mapCochainComplexPlus.map (restrictKan (levelsUnit f N k)))) :=
    (limitPullback A v).naturality _
  have h₂ := ((Q ⋙ RLY).map_comp _ _).symm.trans ((congrArg (Q ⋙ RLY).map
    (presentationsRestriction_kan π f N k)).trans ((Q ⋙ RLY).map_comp _ _))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _))

private theorem flat_square :
    flattenPull v (Functor.whiskerLeft (Chart.toAffineEtale (π ≫ f))
        (etaleCosimplicialRestriction π f N k)) ≫ etaleFlat (π ≫ f) N k =
      Functor.whiskerLeft v₁ (etaleFlat f N k) ≫ etaleModulesRestriction π f N k := by
  refine NatTrans.ext (funext fun i => ?_)
  exact (Category.comp_id _).trans (Eq.trans (by rfl) (Category.id_comp _).symm)

private theorem strings_square :
    Q.map (stringPullPlus v₁ (flattenPull v (Functor.whiskerLeft (Chart.toAffineEtale (π ≫ f))
        (etaleCosimplicialRestriction π f N k)))) ≫
      Q.map (natPlus.map (stringComplexMap (etaleFlat (π ≫ f) N k))) =
    Q.map (natPlus.map (stringComplexMap (etaleFlat f N k))) ≫
      Q.map (stringPullPlus v₁ (etaleModulesRestriction π f N k)) := by
  refine (Q.map_comp _ _).symm.trans (Eq.trans (congrArg Q.map ?_) (Q.map_comp _ _))
  refine (stringPullPlus_map v _ _).trans (Eq.trans ?_ (stringPullPlus_whisker v _ _).symm)
  exact congrArg (stringPullPlus v₁) (flat_square π f N k)

/-- Paper: Complete Equation (II.2.3.1.1), p. 164, and Theorem II.3.7.1.4, pp. 205–206. Before
completion, the comparison of the affine complexes with cochains on strings of étale rings commutes
with étale restriction. -/
theorem affineStrings_restrict :
    (raisePlus A).map (affineLimitRestriction π f N k) ≫ affineStrings (π ≫ f) N k =
      affineStrings f N k ≫ Q.map (stringPullPlus v₁ (etaleModulesRestriction π f N k)) := by
  have h₁ := ((raisePlus A).map_comp _ _).symm.trans ((congrArg (raisePlus A).map
    (limit_kan π f N k)).trans ((raisePlus A).map_comp _ _))
  have h₂ := stringComparison_reindex (F := Chart.toAffineEtale f ⋙ etaleCosimplicial f N k)
    (F' := Chart.toAffineEtale (π ≫ f) ⋙ etaleCosimplicial (π ≫ f) N k) v
    (Functor.whiskerLeft (Chart.toAffineEtale (π ≫ f)) (etaleCosimplicialRestriction π f N k))
  exact paste_strings h₁ h₂ (strings_square π f N k)

/-! ### Completion -/

section Completion
variable (p : Nat.Primes)

local notation "Ra" => raise A
local notation "ι" => DerivedCategory.Plus.ι

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The map from the affine complexes to the étale
algebra commutes with étale restriction. -/
theorem affineToAlgebra_restrict (J : JointCompletion N) :
    (Ra).map ((ι).map (affineLimitRestriction π f N k)) ≫ affineToAlgebra (π ≫ f) N k p J =
      affineToAlgebra f N k p J ≫ etaleTotalRestriction π f N k p J := by
  have h : (Ra).map ((ι).map (affineLimitRestriction π f N k)) ≫
      (ι).map (affineStrings (π ≫ f) N k) = (ι).map (affineStrings f N k) ≫
        (ι).map (Q.map (stringPullPlus v₁ (etaleModulesRestriction π f N k))) :=
    ((ι).map_comp _ _).symm.trans ((congrArg (ι).map (affineStrings_restrict π f N k)).trans
      ((ι).map_comp _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (stringsToAlgebra_restrict π f N k p J).symm

private theorem paste_completion {D : Type*} [Category* D] {S S' K K' E E' : D} {c : S ⟶ K}
    (hc : Function.Injective fun q : K ⟶ E' => c ≫ q) {c' : S' ⟶ K'} {a : K ⟶ E} {a' : K' ⟶ E'}
    {s : S ⟶ S'} {r : K ⟶ K'} {t : E ⟶ E'} {u : S ⟶ E} {u' : S' ⟶ E'} (h₁ : c ≫ a = u)
    (h₂ : c' ≫ a' = u') (h₃ : u ≫ t = s ≫ u') (h₄ : c ≫ r = s ≫ c') : r ≫ a' = a ≫ t := by
  refine hc ?_
  change c ≫ r ≫ a' = c ≫ a ≫ t
  rw [reassoc_of% h₄, h₂, reassoc_of% h₁, h₃]

private theorem site_affine_restrict :
    (((comparison_natural N k).choose f).hom ≫ levelsToAffine f N k) ≫
        affineLimitRestriction π f N k =
      siteRestriction π f N k ≫
        ((comparison_natural N k).choose (π ≫ f)).hom ≫ levelsToAffine (π ≫ f) N k := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (levelsToAffine_restrict π f N k)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (siteComparison_restrict π f N k)).trans (Category.assoc _ _ _))

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The map from the affine complexes to the
derived completion of `C_A^et` commutes with étale restriction. -/
theorem affineToCompletion_restrict :
    (Ra).map ((ι).map (affineLimitRestriction π f N k)) ≫ affineToCompletion (π ≫ f) N k p =
      affineToCompletion f N k p ≫ completionRestriction π f N k p := by
  obtain ⟨J⟩ := exists_jointCompletion N
  have hT : _root_.IsDerivedComplete (Ideal.span {(p.val : A)} ⊔ G.I)
      ((Ra).obj ((completeAtPrime G p).obj (etaleCohomology (π ≫ f) N k))) :=
    DerivedCompleteRecurrence.isDerivedComplete_of_iso (etaleAlgebraIso (π ≫ f) N k p J).symm
      (etaleSiteAlgebra_complete (π ≫ f) N k p J)
  refine paste_completion (siteToAffine_universal f N k p hT).injective
    (facToEt_completion f N k p) (facToEt_completion (π ≫ f) N k p)
    (facToEt_completion_restrict π f N k p) ?_
  exact ((ι ⋙ Ra).map_comp _ _).symm.trans ((congrArg (ι ⋙ Ra).map
    (site_affine_restrict π f N k)).trans ((ι ⋙ Ra).map_comp _ _))

end Completion

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
