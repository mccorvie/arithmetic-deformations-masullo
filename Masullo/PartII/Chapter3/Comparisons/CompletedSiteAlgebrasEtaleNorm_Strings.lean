module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Affine
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Iso
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStrings
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Raise

/-!
# The comparison of the site with its presentations through strings

Paper: Complete Lemma II.2.1.2.1, p. 159, and Theorem II.3.7.1.4, pp. 205–206. The comparisons of
the derived limits over the presentations with the cochains on strings are isomorphisms, both for
the complexes `C_{H_A,V}(R)` (`levelsStrings_isIso`) and for the complexes `C_{H_A}(R)`
(`affineStrings_isIso`). With the isomorphism of the cohomology of the site with the same cochains
on strings this gives an explicit isomorphism of `C_A^fac(X)` with the derived limit of the
complexes `C_{H_A,V}(R)` (`levelsComparison`). The isomorphism chosen in `comparison_natural` is not
known to be equal to it. Their quotient is the automorphism `siteDefect`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open Masullo.PartII.Chapter2 StringCobar CompletedSupplements PrimeComparison
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
open DerivedCategory.Plus (Q)
open Masullo.ADIV.SmallModel (raiseFullyFaithful)

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] Foundations.ChartSite.instHasLimitsModule
  Foundations.ChartSite.instGrothendieckDiagram Foundations.ChartSite.instLimAdditive

section Iso
variable {A : Type u} [CommRing A] {C : Type (u + 1)} [Category.{u} C]
  {D D' : C × SimplexCategory ⥤ ModuleCat.{u + 1} A}

private theorem stringComplexMap_isIso (t : D ⟶ D') (h : ∀ i, IsIso (t.app i)) :
    IsIso (Q.map (natPlus.map (stringComplexMap t))) := by
  have : IsIso t := NatIso.isIso_of_isIso_app t
  have h' : IsIso (stringComplexMap t) := by
    refine ⟨stringComplexMap (inv t), ?_, ?_⟩
    · refine ((alternatingCofaceMapComplex _).map_comp _ _).symm.trans (Eq.trans
        (congrArg (fun t => (alternatingCofaceMapComplex _).map (stringMap t))
          (IsIso.hom_inv_id t)) ?_)
      exact (alternatingCofaceMapComplex _).map_id _
    · refine ((alternatingCofaceMapComplex _).map_comp _ _).symm.trans (Eq.trans
        (congrArg (fun t => (alternatingCofaceMapComplex _).map (stringMap t))
          (IsIso.inv_hom_id t)) ?_)
      exact (alternatingCofaceMapComplex _).map_id _
  exact Functor.map_isIso Q (natPlus.map (stringComplexMap t))

end Iso

private theorem map_preimage_twice {B D E : Type*} [Category* B] [Category* D] [Category* E]
    {P : B ⥤ D} {P' : D ⥤ E} (h : P.FullyFaithful) (h' : P'.FullyFaithful) {Y Z : B}
    (e : P'.obj (P.obj Y) ≅ P'.obj (P.obj Z)) :
    P'.map (P.map (h.preimageIso (h'.preimageIso e)).hom) = e.hom :=
  (congrArg P'.map (h.map_preimage _)).trans (h'.map_preimage _)

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

local notation "π" => Chart.toAffineEtale f
local notation "Fc" => completedLevels f N k
local notation "M" => etaleCosimplicial f N k
local notation "RL" => derivedLimit A (Masullo.PartII.Chapter2.Chart f)

theorem levelsStrings_isIso : IsIso (levelsStrings f N k) :=
  IsIso.comp_isIso' (stringComparison_isIso Fc)
    (stringComplexMap_isIso _ fun i => inferInstanceAs (IsIso (𝟙 ((origDiagram f N k).obj i))))

private theorem restrictNormalized_isIso : IsIso (restrictNormalized (f := f) M) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => ?_
  exact inferInstanceAs (IsIso (𝟙 (π ⋙ (Masullo.PartII.Chapter2.normalizedCochains M).X n)))

/-- On the presentations the identification with normalized cochains is an isomorphism. -/
theorem restrictKan_isIso [Smooth f] : IsIso (restrictKan (levelsUnit f N k)) := by
  have h₁ : IsIso (natPlus.map (kanMap (levelsUnit f N k))) := affineToNormalized_isIso f N k
  have h₂ := restrictNormalized_isIso f N k
  have h₃ : IsIso ((restrictToPresentations f).mapCochainComplexPlus.map
      (natPlus.map (kanMap (levelsUnit f N k)))) := @Functor.map_isIso _ _ _ _ _ _ _ _ h₁
  exact IsIso.comp_isIso' h₃ (IsIso.comp_isIso' (Iso.isIso_hom _) (Functor.map_isIso natPlus _))

/-- Paper: Complete Equation (II.2.3.1.1), p. 164, and Theorem II.3.7.1.4, pp. 205–206. The derived
limit of the affine complexes `C_{H_A}(R)` is the complex of cochains on strings with values in the
étale rings. -/
theorem affineStrings_isIso [Smooth f] : IsIso (affineStrings f N k) := by
  have h := restrictKan_isIso f N k
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' (stringComparison_isIso (π ⋙ M))
    (stringComplexMap_isIso _ fun i => inferInstanceAs (IsIso (𝟙 ((etaleModules f N k).obj i)))))
  have h₁ : IsIso (Q.map (restrictKan (levelsUnit f N k))) := Functor.map_isIso Q _
  have h₂ : IsIso ((RL).map (Q.map (restrictKan (levelsUnit f N k)))) := Functor.map_isIso (RL) _
  exact @Functor.map_isIso _ _ _ _ _ _ (raisePlus A) _ h₂

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The comparison of the cohomology of the site with the
derived limit over the presentations of the complexes `C_{H_A,V}(R)`, through cochains on
strings. -/
def levelsComparison : siteCohomology f N k ≅ (RL).obj (Q.obj (cechDiagram f N k)) :=
  haveI := levelsStrings_isIso f N k
  (Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).preimageIso
    ((raiseFullyFaithful A).preimageIso (siteStrings f N k ≪≫
      DerivedCategory.Plus.ι.mapIso (asIso (levelsStrings f N k)).symm))

/-- The comparison is characterized by the two comparisons with cochains on strings. -/
theorem levelsComparison_strings :
    (raise A).map (DerivedCategory.Plus.ι.map (levelsComparison f N k).hom) ≫
      DerivedCategory.Plus.ι.map (levelsStrings f N k) = (siteStrings f N k).hom := by
  have := levelsStrings_isIso f N k
  have h : (raise A).map (DerivedCategory.Plus.ι.map (levelsComparison f N k).hom) =
      (siteStrings f N k).hom ≫ DerivedCategory.Plus.ι.map (inv (levelsStrings f N k)) :=
    map_preimage_twice _ _ _
  refine (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) ((DerivedCategory.Plus.ι.map_comp _ _).symm.trans
    (congrArg DerivedCategory.Plus.ι.map (IsIso.inv_hom_id (levelsStrings f N k))))).trans ?_
  exact (congrArg ((siteStrings f N k).hom ≫ ·) (DerivedCategory.Plus.ι.map_id _)).trans
    (Category.comp_id _)

/-- A comparison compatible with the two comparisons with cochains on strings is equal to
`levelsComparison`. -/
theorem levelsComparison_unique
    (t : siteCohomology f N k ⟶ (RL).obj (Q.obj (cechDiagram f N k)))
    (ht : (raise A).map (DerivedCategory.Plus.ι.map t) ≫
      DerivedCategory.Plus.ι.map (levelsStrings f N k) = (siteStrings f N k).hom) :
    t = (levelsComparison f N k).hom := by
  have := levelsStrings_isIso f N k
  have h : IsIso (DerivedCategory.Plus.ι.map (levelsStrings f N k)) := Functor.map_isIso _ _
  refine DerivedCategory.Plus.ι.map_injective ((raiseFullyFaithful A).map_injective ?_)
  exact (@cancel_mono _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ h) _ _).mp
    (ht.trans (levelsComparison_strings f N k).symm)

variable [Smooth f]

/-- The automorphism of the cohomology of the site which compares the isomorphism chosen in
`comparison_natural` with the isomorphism through strings. -/
@[expose] def siteDefect : siteCohomology f N k ≅ siteCohomology f N k :=
  (comparison_natural N k).choose f ≪≫ (levelsComparison f N k).symm

theorem siteDefect_comp : (siteDefect f N k).hom ≫ (levelsComparison f N k).hom =
    ((comparison_natural N k).choose f).hom :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))

/-- The automorphism `siteDefect` is the identity exactly when the chosen isomorphism is compatible
with the two comparisons with cochains on strings. -/
theorem siteDefect_eq_id_iff : (siteDefect f N k).hom = 𝟙 _ ↔
    (raise A).map (DerivedCategory.Plus.ι.map ((comparison_natural N k).choose f).hom) ≫
      DerivedCategory.Plus.ι.map (levelsStrings f N k) = (siteStrings f N k).hom := by
  constructor
  · intro h
    have h' := (siteDefect_comp f N k).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))
    rw [h']
    exact levelsComparison_strings f N k
  · intro h
    have h' := levelsComparison_unique f N k _ h
    exact (congrArg (· ≫ _) h').trans (Iso.hom_inv_id _)

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
