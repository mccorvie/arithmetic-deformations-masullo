module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Strings
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Identification
import Masullo.PartII.Chapter3.Comparisons.CompletedSiteEtaleComparison_Universal
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence

/-!
# The étale algebra normalized on the affine complexes

Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The derived limit of the
affine complexes `C_{H_A}(R)` has two maps to completed objects. One goes to the derived completion
of `C_A^et(X)`, through the sections of the étale hypersheaf and the inverse of
`etaleToPresentations` (`affineToCompletion`). The other goes to the underlying complex of the
étale algebra, through strings and the completion of the étale rings (`affineToAlgebra`). Both are
universal among maps to complete objects, hence there is a single isomorphism compatible with them
(`etaleAffineIso`).

The isomorphism `etaleAlgebraIso` is normalized on `C_A^fac(X)` instead. It is equal to
`etaleAffineIso` if and only if the automorphism `siteDefect` of `C_A^fac(X)` is invisible in the
étale algebra (`etaleAffineIso_eq_iff`). This last equation is not proved here.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open Masullo.PartII.Chapter2 StringCobar CompletedSupplements PrimeComparison
open UncompletedSiteCompletion UncompletedProper Masullo.PartII.Chapter3.EtaleRestriction
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
open DerivedCategory.Plus (Q)

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] Foundations.ChartSite.instHasLimitsModule
  Foundations.ChartSite.instGrothendieckDiagram Foundations.ChartSite.instLimAdditive

section General
variable {D : Type*} [Category* D]

private theorem bijective_comp {S Y Z T : D} {s : S ⟶ Y} {t : Y ⟶ Z}
    (hs : Function.Bijective fun q : Y ⟶ T => s ≫ q)
    (ht : Function.Bijective fun q : Z ⟶ T => t ≫ q) :
    Function.Bijective fun q : Z ⟶ T => (s ≫ t) ≫ q := by
  have h : (fun q : Z ⟶ T => (s ≫ t) ≫ q) = (fun q => s ≫ q) ∘ fun q => t ≫ q :=
    funext fun q => Category.assoc s t q
  exact h ▸ hs.comp ht

private theorem bijective_cancel {S Y Z T : D} {s : S ⟶ Y} {t : Y ⟶ Z} {r : S ⟶ Z} (e : s ≫ t = r)
    (hs : Function.Bijective fun q : Y ⟶ T => s ≫ q)
    (hr : Function.Bijective fun q : Z ⟶ T => r ≫ q) :
    Function.Bijective fun q : Z ⟶ T => t ≫ q := by
  have h : (fun q : Z ⟶ T => r ≫ q) = (fun q => s ≫ q) ∘ fun q => t ≫ q :=
    funext fun q => (congrArg (· ≫ q) e.symm).trans (Category.assoc s t q)
  rw [h] at hr
  exact (hs.of_comp_iff' _).mp hr

private theorem bijective_iso {Y Z T : D} (s : Y ⟶ Z) (h : IsIso s) :
    Function.Bijective fun q : Z ⟶ T => s ≫ q :=
  (asIso s).homFromEquiv.symm.bijective

private theorem paste {S₀ L₀ K E F C' : D} {x : S₀ ⟶ L₀} {a : L₀ ⟶ K} {d : K ⟶ E} {u : S₀ ⟶ F}
    (e : F ⟶ E) [IsIso e] {l : L₀ ⟶ E} (h : a ≫ d = l) (h' : u ≫ e = x ≫ l) (η : F ⟶ C') :
    (x ≫ a) ≫ (d ≫ inv e) ≫ η = u ≫ η := by
  have h₁ : x ≫ a ≫ d ≫ inv e = u := by
    rw [reassoc_of% h, ← reassoc_of% h', IsIso.hom_inv_id, Category.comp_id]
  rw [← h₁]
  simp only [Category.assoc]

end General

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N) [Smooth f]

local notation "base" => (Ideal.span (singleton (p.val : A) : Set A) ⊔ G.I)
local notation "B" => CompletedBase J.prism p
local notation "TC" => total B
local notation "Rs" => restrictBase J.prism p
local notation "V" => restrictAdicRaised G
local notation "FE" => etaleSiteAlgebra f N k p J
local notation "Ra" => raise A
local notation "Λ" => completeAtPrime G p
local notation "Ce" => etaleCohomology f N k
local notation "ι" => DerivedCategory.Plus.ι
local notation "η(" M ")" => NatTrans.app (primeCompletionUnitO G p)
  (Functor.obj DerivedCategory.Plus.ι M)
local notation "Fc" => completedLevels f N k
local notation "RL" => derivedLimit A (Masullo.PartII.Chapter2.Chart f)
local notation "Res" => restrictToPresentations f
local notation "St" => stringTotal A

/-- The derived limit over the presentations of the affine complexes `C_{H_A}(R)`. -/
@[expose] def affineLimit : DerivedCategory.Plus (ModuleCat.{u} A) :=
  (RL).obj (Q.obj ((Res).mapCochainComplexPlus.obj (affineComplex f N k)))

local notation "KA" => affineLimit f N k

/-- The map from the complexes `C_{H_A,V}(R)` to the affine complexes, in the derived limit. -/
@[expose] def levelsToAffine : (RL).obj (Q.obj (cechDiagram f N k)) ⟶ KA :=
  (RL).map (Q.map (chartsToAffine f Fc))

/-- The map from the affine complexes to `C_A^et(X)`, through the sections of the étale
hypersheaf. -/
@[expose] def affineToEtale : KA ⟶ Ce :=
  haveI := etaleToPresentations_isIso f N k
  (RL).map (Q.map ((Res).mapCochainComplexPlus.map (affineToDerivedSections f Fc))) ≫
    inv (etaleToPresentations f N k)

omit [Smooth f] in
private theorem charts_split :
    levelsToAffine f N k ≫
      (RL).map (Q.map ((Res).mapCochainComplexPlus.map (affineToDerivedSections f Fc))) =
        (RL).map (Q.map (chartsToDerivedSections f N k)) :=
  ((RL).map_comp _ _).symm.trans (congrArg (RL).map (Q.map_comp _ _).symm)

/-- The map `C_A^fac(X) → C_A^et(X)` factors through the affine complexes, by the isomorphism
chosen in `comparison_natural`. -/
theorem facToEt_affine :
    (((comparison_natural N k).choose f).hom ≫ levelsToAffine f N k) ≫ affineToEtale f N k =
      facToEt f N k := by
  have := etaleToPresentations_isIso f N k
  have h := paste (etaleToPresentations f N k) (charts_split f N k)
    (facToEt_comp_etaleToPresentations f N k) (𝟙 _)
  exact (congrArg (_ ≫ ·) (Category.comp_id _).symm).trans (h.trans (Category.comp_id _))

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The map from the affine complexes to the
derived completion of `C_A^et(X)`. -/
@[expose] def affineToCompletion : (Ra).obj ((ι).obj KA) ⟶ (Ra).obj ((Λ).obj Ce) :=
  (Ra).map ((ι).map (affineToEtale f N k) ≫ η(Ce))

/-- The map from cochains on strings with values in the étale rings to the étale algebra. -/
@[expose] def stringsToAlgebra :
    (St).obj (chartStrings (etaleModules f N k)) ⟶ (V).obj ((Rs).obj ((TC).obj FE)) :=
  (St).map (stringMap (etaleCompletion f N k p J)) ≫ (etaleStrings f N k p J).hom

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The map from the affine complexes to the
underlying complex of the étale algebra: the comparison with strings, and the completion of the
étale ring at the last vertex. -/
@[expose] def affineToAlgebra :
    (Ra).obj ((ι).obj KA) ⟶ (V).obj ((Rs).obj ((TC).obj FE)) :=
  (ι).map (affineStrings f N k) ≫ stringsToAlgebra f N k p J

/-- The map from the complexes `C_{H_A,V}(R)` to the étale algebra: on every string, the map to the
étale ring at the last vertex followed by its completion. -/
@[expose] def levelsToAlgebra :
    (Ra).obj ((ι).obj ((RL).obj (Q.obj (cechDiagram f N k)))) ⟶
      (V).obj ((Rs).obj ((TC).obj FE)) :=
  (ι).map (levelsStrings f N k) ≫ (St).map (stringMap (etaleModuleUnit f N k)) ≫
    stringsToAlgebra f N k p J

omit [Smooth f] in
private theorem levels_square :
    (ι).map (levelsStrings f N k) ≫ (St).map (stringMap (etaleModuleUnit f N k)) =
      (Ra).map ((ι).map (levelsToAffine f N k)) ≫ (ι).map (affineStrings f N k) :=
  ((ι).map_comp _ _).symm.trans ((congrArg (ι).map (levels_affine f N k)).trans
    ((ι).map_comp _ _))

omit [Smooth f] in
/-- On the complexes `C_{H_A,V}(R)` the map from the affine complexes to the étale algebra is given
by the maps of rings `etaleUnit`. -/
theorem levelsToAffine_algebra :
    (Ra).map ((ι).map (levelsToAffine f N k)) ≫ affineToAlgebra f N k p J =
      levelsToAlgebra f N k p J :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (levels_square f N k).symm).trans
    (Category.assoc _ _ _))

omit [Smooth f] in
/-- Through the comparison by strings, the map to the étale algebra is the map `etaleFromSite` from
the cohomology of the factorial site. -/
theorem levelsComparison_algebra :
    (Ra).map ((ι).map (levelsComparison f N k).hom) ≫ levelsToAlgebra f N k p J =
      etaleFromSite f N k p J :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (levelsComparison_strings f N k))

/-- The map from the affine complexes to the completion of `C_A^et(X)` extends the map from the
factorial site. -/
theorem facToEt_completion :
    (Ra).map ((ι).map (((comparison_natural N k).choose f).hom ≫ levelsToAffine f N k)) ≫
      affineToCompletion f N k p = (Ra).map ((ι).map (facToEt f N k) ≫ η(Ce)) := by
  refine ((Ra).map_comp _ _).symm.trans (congrArg (Ra).map ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η(Ce)) ?_)
  exact ((ι).map_comp _ _).symm.trans (congrArg (ι).map (facToEt_affine f N k))

section Universal
variable {T : DerivedCategory (ModuleCat.{u + 1} A)}

/-- Maps from the affine complexes to a complete object are determined on the complexes
`C_{H_A,V}(R)`. -/
theorem levelsToAffine_universal (hT : _root_.IsDerivedComplete base T) :
    Function.Bijective fun q : (Ra).obj ((ι).obj KA) ⟶ T =>
      (Ra).map ((ι).map (levelsToAffine f N k)) ≫ q := by
  obtain ⟨J⟩ := exists_jointCompletion N
  have h₁ : IsIso ((ι).map (levelsStrings f N k)) :=
    @Functor.map_isIso _ _ _ _ _ _ (ι) _ (levelsStrings_isIso f N k)
  have h₂ : IsIso ((ι).map (affineStrings f N k)) :=
    @Functor.map_isIso _ _ _ _ _ _ (ι) _ (affineStrings_isIso f N k)
  have h₃ := closed_bijective (etaleModuleUnit_closed f N k p J) T
    (hT _ (Ideal.mem_sup_right (by
      rw [(UncompletedSiteCompletion.generator_spec N).1]
      exact Ideal.mem_span_singleton_self _)))
    (hT _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
  have h₄ := bijective_comp (bijective_iso _ h₁) h₃
  have h₅ : Function.Bijective fun q : (St).obj (chartStrings (etaleModules f N k)) ⟶ T =>
      ((Ra).map ((ι).map (levelsToAffine f N k)) ≫ (ι).map (affineStrings f N k)) ≫ q :=
    (levels_square f N k) ▸ h₄
  have h₆ : (fun q : (St).obj (chartStrings (etaleModules f N k)) ⟶ T =>
      ((Ra).map ((ι).map (levelsToAffine f N k)) ≫ (ι).map (affineStrings f N k)) ≫ q) =
        (fun q => (Ra).map ((ι).map (levelsToAffine f N k)) ≫ q) ∘
          fun q => (ι).map (affineStrings f N k) ≫ q := funext fun q => Category.assoc _ _ _
  exact (Function.Bijective.of_comp_iff _ (bijective_iso _ h₂)).mp (h₆ ▸ h₅)

private theorem site_affine (t : siteCohomology f N k ≅ (RL).obj (Q.obj (cechDiagram f N k)))
    (hT : _root_.IsDerivedComplete base T) :
    Function.Bijective fun q : (Ra).obj ((ι).obj KA) ⟶ T =>
      (Ra).map ((ι).map (t.hom ≫ levelsToAffine f N k)) ≫ q := by
  have h := bijective_comp (bijective_iso _ ((Ra).mapIso ((ι).mapIso t)).isIso_hom)
    (levelsToAffine_universal f N k p hT)
  have e : (Ra).map ((ι).map (t.hom ≫ levelsToAffine f N k)) =
      ((Ra).mapIso ((ι).mapIso t)).hom ≫ (Ra).map ((ι).map (levelsToAffine f N k)) :=
    (congrArg (Ra).map ((ι).map_comp _ _)).trans ((Ra).map_comp _ _)
  exact e ▸ h

/-- Maps from the affine complexes to a complete object are determined on the cohomology of the
factorial site, through the isomorphism chosen in `comparison_natural`. -/
theorem siteToAffine_universal (hT : _root_.IsDerivedComplete base T) :
    Function.Bijective fun q : (Ra).obj ((ι).obj KA) ⟶ T =>
      (Ra).map ((ι).map (((comparison_natural N k).choose f).hom ≫ levelsToAffine f N k)) ≫ q :=
  site_affine f N k p ((comparison_natural N k).choose f) hT

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The completion of `C_A^et(X)` is the
completion of the derived limit of the affine complexes. -/
theorem affineToCompletion_universal (hT : _root_.IsDerivedComplete base T) :
    Function.Bijective fun q : (Ra).obj ((Λ).obj Ce) ⟶ T => affineToCompletion f N k p ≫ q :=
  bijective_cancel (facToEt_completion f N k p)
    (siteToAffine_universal f N k p hT) (etale_universal f N k p hT)

private theorem comparison_affine :
    (Ra).map ((ι).map ((levelsComparison f N k).hom ≫ levelsToAffine f N k)) ≫
      affineToAlgebra f N k p J = etaleFromSite f N k p J := by
  have e : (Ra).map ((ι).map ((levelsComparison f N k).hom ≫ levelsToAffine f N k)) =
      (Ra).map ((ι).map (levelsComparison f N k).hom) ≫
        (Ra).map ((ι).map (levelsToAffine f N k)) :=
    (congrArg (Ra).map ((ι).map_comp _ _)).trans ((Ra).map_comp _ _)
  refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (levelsToAffine_algebra f N k p J)).trans
    (levelsComparison_algebra f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The underlying complex of the étale algebra is
the completion of the derived limit of the affine complexes. -/
theorem affineToAlgebra_universal (hT : _root_.IsDerivedComplete base T) :
    Function.Bijective fun q : (V).obj ((Rs).obj ((TC).obj FE)) ⟶ T =>
      affineToAlgebra f N k p J ≫ q :=
  bijective_cancel (comparison_affine f N k p J) (site_affine f N k p (levelsComparison f N k) hT)
    (etaleFromSite_universal f N k p J hT)

end Universal

/-! ### The normalized isomorphism -/

private theorem exists_affineIso :
    ∃! e : (Ra).obj ((Λ).obj Ce) ≅ (V).obj ((Rs).obj ((TC).obj FE)),
      affineToCompletion f N k p ≫ e.hom = affineToAlgebra f N k p J := by
  have hV := etaleSiteAlgebra_complete f N k p J
  have hΛ : _root_.IsDerivedComplete base ((Ra).obj ((Λ).obj Ce)) :=
    DerivedCompleteRecurrence.isDerivedComplete_of_iso (etaleAlgebraIso f N k p J).symm hV
  exact CompletedEtaleComparison.existsUnique_iso_of_universal (_root_.IsDerivedComplete base)
    hΛ hV (fun _ h => affineToCompletion_universal f N k p h)
    (fun _ h => affineToAlgebra_universal f N k p J h)

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The derived completion
of `C_A^et(X)` is the underlying complex of the étale algebra. The isomorphism is normalized on the
affine complexes `C_{H_A}(R)`. -/
def etaleAffineIso : (Ra).obj ((Λ).obj Ce) ≅ (V).obj ((Rs).obj ((TC).obj FE)) :=
  (exists_affineIso f N k p J).exists.choose

/-- On the affine complexes the isomorphism is the comparison with strings, followed by the
completion of the étale rings. -/
theorem etaleAffineIso_affine :
    affineToCompletion f N k p ≫ (etaleAffineIso f N k p J).hom = affineToAlgebra f N k p J :=
  (exists_affineIso f N k p J).exists.choose_spec

/-- The isomorphism is determined by its restriction to the affine complexes. -/
theorem etaleAffineIso_unique (t : (Ra).obj ((Λ).obj Ce) ⟶ (V).obj ((Rs).obj ((TC).obj FE)))
    (ht : affineToCompletion f N k p ≫ t = affineToAlgebra f N k p J) :
    t = (etaleAffineIso f N k p J).hom :=
  (affineToCompletion_universal f N k p (etaleSiteAlgebra_complete f N k p J)).injective
    (ht.trans (etaleAffineIso_affine f N k p J).symm)

/-- On the cohomology of the factorial site, the isomorphism is the map to the étale algebra
twisted by the automorphism `siteDefect`. -/
theorem etaleAffineIso_site :
    (Ra).map ((ι).map (facToEt f N k) ≫ η(Ce)) ≫ (etaleAffineIso f N k p J).hom =
      (Ra).map ((ι).map (siteDefect f N k).hom) ≫ etaleFromSite f N k p J := by
  refine (congrArg (· ≫ _) (facToEt_completion f N k p).symm).trans ?_
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (etaleAffineIso_affine f N k p J)).trans ?_)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (comparison_affine f N k p J))
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
  refine Eq.trans (congrArg (fun t => (Ra).map ((ι).map t)) ?_)
    ((congrArg (Ra).map ((ι).map_comp _ _)).trans ((Ra).map_comp _ _))
  exact (congrArg (· ≫ _) (siteDefect_comp f N k).symm).trans (Category.assoc _ _ _)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The exact equation which separates the two
normalizations. The isomorphism normalized on the affine complexes is the isomorphism
`etaleAlgebraIso` normalized on the factorial site if and only if `siteDefect` acts trivially on
the map from the factorial site to the étale algebra. -/
theorem etaleAffineIso_eq_iff : etaleAffineIso f N k p J = etaleAlgebraIso f N k p J ↔
    (Ra).map ((ι).map (siteDefect f N k).hom) ≫ etaleFromSite f N k p J =
      etaleFromSite f N k p J := by
  constructor
  · intro h
    refine (etaleAffineIso_site f N k p J).symm.trans ?_
    rw [h]
    exact etaleAlgebraIso_unit f N k p J
  · intro h
    exact Iso.ext (etaleAlgebraIso_unique f N k p J _ ((etaleAffineIso_site f N k p J).trans h))

/-- The isomorphism `etaleAlgebraIso` is compatible with the maps from the affine complexes if and
only if `siteDefect` acts trivially on the map to the étale algebra. -/
theorem etaleAlgebraIso_affine_iff :
    affineToCompletion f N k p ≫ (etaleAlgebraIso f N k p J).hom = affineToAlgebra f N k p J ↔
      (Ra).map ((ι).map (siteDefect f N k).hom) ≫ etaleFromSite f N k p J =
        etaleFromSite f N k p J := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (etaleAffineIso_eq_iff f N k p J)
  · exact Iso.ext (etaleAffineIso_unique f N k p J _ h).symm
  · exact h ▸ etaleAffineIso_affine f N k p J

/-- If the isomorphism chosen in `comparison_natural` is the comparison through strings, then the
two normalizations agree. The hypothesis is an equation before completion and is not proved
here. -/
theorem etaleAffineIso_eq
    (h : ((comparison_natural N k).choose f).hom = (levelsComparison f N k).hom) :
    etaleAffineIso f N k p J = etaleAlgebraIso f N k p J := by
  refine (etaleAffineIso_eq_iff f N k p J).mpr ?_
  have h₁ : (siteDefect f N k).hom = 𝟙 _ := (congrArg (· ≫ _) h).trans (Iso.hom_inv_id _)
  have h₂ : (Ra).map ((ι).map (siteDefect f N k).hom) = 𝟙 _ :=
    (congrArg (fun t => (Ra).map ((ι).map t)) h₁).trans
      ((congrArg (Ra).map ((ι).map_id _)).trans ((Ra).map_id _))
  exact (congrArg (· ≫ _) h₂).trans (Category.id_comp _)

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
