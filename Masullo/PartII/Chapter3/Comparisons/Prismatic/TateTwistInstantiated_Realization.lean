module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistInstantiated_Reduction
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalarsEquivalence.DerivedAdjunction
import StacksFrontier.Homology.Injectives.KInjective.FunctorialResolution

/-!
# Uniqueness of the linear realization over the completed base

Complete, §II.3.7.1, p. 200, and Proposition II.3.8.3.2, p. 210. Let `B` be the completed base at `p`. A
complex of `Â`-modules which is derived complete at `p` has at most one structure of a complex of
`B`-modules: restriction of scalars along `Â → B` is fully faithful on maps into complexes which are
derived complete at `p`. So the complex `C ⊗ᴸ_B K_p(X, 𝒪̂{n})` depends only on the complex
`K_p(X, 𝒪̂{n})` of `Â`-modules, and not on the construction of its `B`-linear realization.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DerivedCompletionReflection Masullo.ADIV.CompletedEtaleComparison
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.StringCobar
open Masullo.ADIV.PrimeComparison.Prismatic
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open TauCeti

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Classes

variable {S : Type u} [CommRing S]

/-- A map of complexes which is bijective on classes in every degree is an isomorphism. -/
theorem isIso_of_classes {K K' : DerivedCategory (ModuleCat.{u + 1} S)} (g : K ⟶ K')
    (h : ∀ q : ℤ, Function.Bijective (classMap g q)) : IsIso g := by
  rw [DerivedCategory.isIso_iff]
  intro q
  rw [ConcreteCategory.isIso_iff_bijective]
  have h₁ : ⇑((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) q).map g).hom ∘ classEquiv K q =
      classEquiv K' q ∘ classMap g q := funext fun x => (classEquiv_natural g q x).symm
  exact (Function.Bijective.of_comp_iff _ (classEquiv K q).bijective).mp
    (h₁ ▸ (classEquiv K' q).bijective.comp (h q))

end Classes

section Restrict

variable {S T : Type u} [CommRing S] [CommRing T] (φ : S →+* T)

private theorem exists_rightAdjoint : ∃ R : DerivedCategory (ModuleCat.{u + 1} S) ⥤
    DerivedCategory (ModuleCat.{u + 1} T),
      Nonempty ((ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory ⊣ R) := by
  let ad := ModuleCat.restrictCoextendScalarsAdj.{u + 1, u, u} φ
  have := ad.right_adjoint_additive
  obtain ⟨R, a, -⟩ := CompleteRestrictScalarsEquivalence.exists_derivedAdjunction ad
    fun K => by
      obtain ⟨I, q, hI, hq⟩ :=
        Stacks.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _ K
      exact ⟨I, q, hq, hI⟩
  exact ⟨R, ⟨a⟩⟩

/-- Restriction of scalars is bijective on maps into an object if it is bijective on classes. -/
theorem restrict_bijective (E : DerivedCategory (ModuleCat.{u + 1} T))
    (h : ∀ q : ℤ, Function.Bijective fun y :
      (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor _ q).obj (freeOne T)) ⟶
        (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.obj E => classAlong φ q ≫ y)
    (K : DerivedCategory (ModuleCat.{u + 1} T)) :
    Function.Bijective fun g : K ⟶ E =>
      (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map g := by
  obtain ⟨R, ⟨a⟩⟩ := exists_rightAdjoint φ
  let V := (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory
  have hc (K : DerivedCategory (ModuleCat.{u + 1} T)) :
      (fun g : K ⟶ E => g ≫ a.unit.app E) = a.homEquiv K (V.obj E) ∘ fun g => V.map g := by
    refine funext fun g => ?_
    exact (a.unit.naturality g).trans (a.homEquiv_unit _ _ _).symm
  have hi : IsIso (a.unit.app E) := by
    refine isIso_of_classes _ fun q => ?_
    have h₁ : Function.Bijective fun g : (DerivedCategory.singleFunctor _ q).obj (freeOne T) ⟶ E =>
        V.map g :=
      (Function.Bijective.of_comp_iff' (h q) _).mp (classAlong_universal φ q E)
    have h₂ := (a.homEquiv ((DerivedCategory.singleFunctor _ q).obj (freeOne T)) (V.obj E)).bijective.comp h₁
    rw [← hc] at h₂
    exact h₂
  have h₃ : Function.Bijective fun g : K ⟶ E => g ≫ a.unit.app E :=
    ⟨fun _ _ e => (cancel_mono _).mp e, fun g => ⟨g ≫ inv (a.unit.app E), by simp⟩⟩
  rw [hc] at h₃
  exact (Function.Bijective.of_comp_iff' (a.homEquiv K (V.obj E)).bijective _).mp h₃

end Restrict

section Base

variable {A : Type u} [CommRing A] (G : GlobalPrism A) (p : Nat.Primes)

/-- Paper: Complete, §II.3.7.1, p. 200. Restriction of scalars along `Â → B` is fully faithful on maps into
complexes which are derived complete at `p`. -/
theorem restrictBase_bijective (hb : G.BoundedAtPrime p)
    (E : DerivedCategory (ModuleCat.{u + 1} (CompletedBase G p)))
    (hE : IsDerivedCompleteAt ((restrictBase G p).obj E) (p.val : A))
    (K : DerivedCategory (ModuleCat.{u + 1} (CompletedBase G p))) :
    Function.Bijective fun g : K ⟶ E => (restrictBase G p).map g :=
  restrict_bijective (toCompletedBase G p) E
    (fun q => (classAlong_completion G p hb q).1.bijective hE) K

/-- Paper: Complete, §II.3.7.1, p. 200. Two complexes of `B`-modules with isomorphic underlying complexes of
`Â`-modules, one of them derived complete at `p`, are isomorphic by exactly one isomorphism over the
given one. -/
theorem existsUnique_restrictBase (hb : G.BoundedAtPrime p)
    (K E : DerivedCategory (ModuleCat.{u + 1} (CompletedBase G p)))
    (hE : IsDerivedCompleteAt ((restrictBase G p).obj E) (p.val : A))
    (i : (restrictBase G p).obj K ≅ (restrictBase G p).obj E) :
    ∃! e : K ≅ E, (restrictBase G p).map e.hom = i.hom := by
  have hK := complete_iso i.symm hE
  obtain ⟨g, hg⟩ := (restrictBase_bijective G p hb E hE K).surjective i.hom
  obtain ⟨g', hg'⟩ := (restrictBase_bijective G p hb K hK E).surjective i.inv
  dsimp only at hg hg'
  refine ⟨⟨g, g', (restrictBase_bijective G p hb K hK K).injective ?_,
    (restrictBase_bijective G p hb E hE E).injective ?_⟩, hg, fun e he => Iso.ext
      ((restrictBase_bijective G p hb E hE K).injective (he.trans hg.symm))⟩
  · rw [Functor.map_comp, hg, hg', Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  · rw [Functor.map_comp, hg, hg', Iso.inv_hom_id, CategoryTheory.Functor.map_id]

end Base

section Site

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N) [Smooth f]

local notation "Â" => AdicCompletion G.I A

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. Any complex `K` of `B`-modules with
underlying complex `K_p(X, 𝒪̂{n})` is the realization `tateKpB`, by a unique isomorphism over
`K_p(X, 𝒪̂{n})`. -/
theorem existsUnique_tateKpB (hc : G.IsICrystalline) (n : ℤ)
    (K : DerivedCategory (ModuleCat.{u + 1} (CompletedBase J.prism p)))
    (i : (raise Â).obj (tateKp f N k p hc n) ≅ (restrictBase J.prism p).obj K) :
    ∃! e : K ≅ tateKpB f N k p J hc n,
      i.hom ≫ (restrictBase J.prism p).map e.hom = (tateKpUnderlying f N k p J hc n).hom := by
  obtain ⟨e, he, hu⟩ := existsUnique_restrictBase J.prism p (J.normalization.bounded p) K
    (tateKpB f N k p J hc n) (toTateKpB_completion f N k p J hc n).2
    (i.symm ≪≫ tateKpUnderlying f N k p J hc n)
  refine ⟨e, (congrArg (i.hom ≫ ·) he).trans (i.hom_inv_id_assoc _), fun e' he' => hu e' ?_⟩
  exact (Iso.eq_inv_comp i).mpr he'

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. The reduced projection formula for
any `B`-linear realization `K` of `K_p(X, 𝒪̂{n})`:
`C ⊗ᴸ_B K ≅ (C ⊗ᴸ_B K_p(X)) ⊗_C (C ⊗_Â A{n})`. -/
def realizationFibreIso (hc : G.IsICrystalline) (n : ℤ)
    (K : DerivedCategory (ModuleCat.{u + 1} (CompletedBase J.prism p)))
    (i : (raise Â).obj (tateKp f N k p hc n) ≅ (restrictBase J.prism p).obj K) :
    (totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).functor.obj K ≅
      (reducedTateTwist k (p := p) J hc n).obj (hodgeTateFibre f N k p J) :=
  (totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).functor.mapIso
      (existsUnique_tateKpB f N k p J hc n K i).choose ≪≫
    tateFibreIso f N k p J hc n

/-- For the realization given by the projection formula this is the reduced projection formula. -/
theorem realizationFibreIso_self (hc : G.IsICrystalline) (n : ℤ) :
    realizationFibreIso f N k p J hc n (tateKpB f N k p J hc n) (tateKpUnderlying f N k p J hc n) =
      tateFibreIso f N k p J hc n := by
  have h := existsUnique_tateKpB f N k p J hc n (tateKpB f N k p J hc n)
    (tateKpUnderlying f N k p J hc n)
  have h₁ : h.choose = Iso.refl _ := (h.unique h.choose_spec.1 ((congrArg (_ ≫ ·)
    ((restrictBase J.prism p).map_id _)).trans (Category.comp_id _)))
  refine Iso.ext ?_
  refine (congrArg (fun e : tateKpB f N k p J hc n ≅ tateKpB f N k p J hc n =>
    (totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).functor.map e.hom ≫
      (tateFibreIso f N k p J hc n).hom) h₁).trans ?_
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)

end Site

end Masullo.ADIV.TateTwist
