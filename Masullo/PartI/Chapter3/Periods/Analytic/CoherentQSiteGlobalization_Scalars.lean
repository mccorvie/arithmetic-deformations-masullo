module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_TaylorAffine
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Scalars_Imports

/-!
# Passage through the arithmetic power series ring

The image of the completion parameter in the Witt ring belongs to the
period ideal. The universal property of derived completion therefore
removes the intermediate completion, compatibly with all pullbacks.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADI.Scholze Masullo.ADII Masullo.ADII.Scholze Hab
open Masullo.Complete.BettiLattices AOmega.InvertMu
open CochainComplex.DerivedExtensionScalars DerivedCompletion
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "Der(" R ")" => (DerivedCategory (ModuleCat R) : Type 1)

section Completion

variable {R A : Type} [CommRing R] [CommRing A]
  (g : R →+* A) (x : R) {n : ℕ} (s : Fin n → A)

private theorem reflected {X Y : Der(A)} (v : X ⟶ Y)
    (hv : ∀ Z, IsDerivedComplete (Ideal.span (Set.range s)) Z →
      Function.Bijective (fun a : Y ⟶ Z => v ≫ a)) :
    IsIso ((derivedCompletionFunctor A s).map v) := by
  let F := derivedCompletionFunctor A s
  let η := derivedCompletionUnit A s
  obtain ⟨hc, he⟩ := derivedCompletion_isReflection A s
  have test (Z) (hz : IsDerivedComplete (Ideal.span (Set.range s)) Z) :
      Function.Bijective (fun a : F.obj Y ⟶ Z => F.map v ≫ a) := by
    apply (Function.Bijective.of_comp_iff' (he X Z hz) _).mp
    have h : (fun a : F.obj Y ⟶ Z => η.app X ≫ F.map v ≫ a) =
        fun a => v ≫ η.app Y ≫ a :=
      funext fun a => by rw [← Category.assoc, ← η.naturality, Category.assoc]; rfl
    change Function.Bijective (fun a : F.obj Y ⟶ Z => η.app X ≫ F.map v ≫ a)
    rw [h]
    exact (hv Z hz).comp (he Y Z hz)
  obtain ⟨w, hw : F.map v ≫ _ = 𝟙 _⟩ := (test _ (hc X)).surjective (𝟙 _)
  refine ⟨w, hw, (test _ (hc Y)).injective ?_⟩
  change F.map v ≫ w ≫ F.map v = F.map v ≫ 𝟙 _
  rw [← Category.assoc, hw, Category.id_comp, Category.comp_id]

private theorem becomes_iso (hx : g x ∈ Ideal.span (Set.range s)) (K : Der(R)) :
    IsIso ((derivedCompletionFunctor A s).map
      ((totalDerivedExtensionScalars.{0,0,0} g).functor.map ((derivedCompletionUnit R ![x]).app K))) := by
  apply reflected
  intro Z hZ
  have hr : IsDerivedComplete (Ideal.span (Set.range ![x]))
      ((ModuleCat.restrictScalars g).mapDerivedCategory.obj Z) := by
    have h : Ideal.span (Set.range ![x]) ≤ Ideal.comap g (Ideal.span (Set.range s)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      rw [Subsingleton.elim j 0]
      exact hx
    intro y hy
    exact (isIso_oneSubSmulShift_derived_restrictScalars_iff R A g Z y).mpr (hZ _ (h hy))
  let F := totalDerivedExtensionScalars.{0,0,0} g
  let e := F.adjunction.homEquiv
  let u : K ⟶ (derivedCompletionFunctor R ![x]).obj K := (derivedCompletionUnit R ![x]).app K
  apply (Function.Bijective.of_comp_iff' (e K Z).bijective _).mp
  have he : (e K Z ∘ fun v => F.functor.map u ≫ v) =
      ((fun v => u ≫ v) ∘ e _ Z) := funext fun v => F.adjunction.homEquiv_naturality_left u v
  rw [he]
  exact ((derivedCompletion_isReflection R ![x]).2 K _ hr).comp (e _ Z).bijective

private def insertCompletion (hx : g x ∈ Ideal.span (Set.range s)) :
    (totalDerivedExtensionScalars.{0,0,0} g).functor ⋙ derivedCompletionFunctor A s ≅
      derivedCompletionFunctor R ![x] ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor ⋙ derivedCompletionFunctor A s :=
  NatIso.ofComponents (fun K => @asIso _ _ _ _ _ (becomes_iso g x s hx K))
    (fun f => (Functor.whiskerRight (derivedCompletionUnit R ![x])
      ((totalDerivedExtensionScalars.{0,0,0} g).functor ⋙ derivedCompletionFunctor A s)).naturality f)

end Completion

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "W" => PeriodData.W d
/-- Extension of the coefficient universe after period completion. -/
@[expose] def liftW : Der(W) ⥤ DerivedCategory (ModuleCat.{1} W) :=
  (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory

local notation "L" => liftW d
local notation "J" => ![(p.val : W), PeriodData.ξ d]

private theorem parameter_mem : d.dw PowerSeries.X ∈ Ideal.span (Set.range J) := by
  let := d.nonunit
  let := d.adic
  rw [PeriodData.dw_X]
  have hh : ∃ u : W, d.μ = d.ξ * u := ⟨_, (xi_spec p.val ℂ_[p.val] d.ε d.hε).symm⟩
  obtain ⟨u, hu⟩ := hh
  rw [hu]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩)

private theorem scalar_eq :
    letI := d.nonunit
    letI := d.adic
    d.dw.comp (habiroToD N) =
      (periodBase p.val ℂ_[p.val] d.ε d.hε).comp taylor := by
  let := d.nonunit
  let := d.adic
  apply RingHom.ext
  intro z
  exact (congrArg (periodMapDp p ℂ_[p.val] d.ε d.hε)
    (RingHom.congr_fun (bettiDToDp_spec N p d.hpN).1 (taylor z))).trans
    (RingHom.congr_fun (periodMapDp_spec p ℂ_[p.val] d.ε d.hε).1 (taylor z))

/-- Paper: Complete I.3.5.3.2, p. 103. The direct period functor
agrees with passage through the completed arithmetic power series ring.
The comparison applies to arbitrary complexes of Habiro modules. -/
def periodChangeViaD :
    periodChange (cyclo d) ≅ extendCompleteD N ⋙ extendDWFunctor d ⋙ completeW d ⋙ L := by
  let := d.nonunit
  let := d.adic
  change (totalDerivedExtensionScalars.{0,0,0} ((periodBase p.val ℂ_[p.val] d.ε d.hε).comp taylor)).functor ⋙
    derivedCompletionFunctor W J ⋙ L ≅ _
  erw [← scalar_eq d]
  exact Functor.isoWhiskerRight
    (Functor.isoWhiskerRight (totalDerivedExtensionScalarsComp.{0,0} (habiroToD N) d.dw).symm
        (completeW d) ≪≫
      Functor.isoWhiskerLeft (totalDerivedExtensionScalars.{0,0,0} (habiroToD N)).functor (insertCompletion d.dw PowerSeries.X J
        (parameter_mem d))) L

/-- Comparison with the large realization of the proper q-endpoint,
before inverting μ. -/
def completedDWPeriod {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) :
    (L).obj (completedDW d (siteD g s)) ≅ periodGlobal (cyclo d) (smoothScheme g s) :=
  (periodChangeViaD d).symm.app _

/-- The coefficient comparison uses the given pullback on the completed
crystalline site on both sides. -/
theorem completedDWPeriod_natural {X Y : Over Base(N)}
    (u : Smooth X.hom) (v : Smooth Y.hom) (f : X ⟶ Y) :
    (L).map (completedDWPullback d u v f) ≫ (completedDWPeriod d X.hom u).hom =
      (completedDWPeriod d Y.hom v).hom ≫ periodGlobalMap (cyclo d)
        (ObjectProperty.homMk f.left : smoothScheme X.hom u ⟶ smoothScheme Y.hom v) :=
  (periodChangeViaD d).inv.naturality (DerivedCategory.Plus.ι.map
    (Masullo.Complete.CrystallineSite.PairedSite.completedPullback
      (ObjectProperty.homMk f.left : smoothScheme X.hom u ⟶ smoothScheme Y.hom v)))

/-- On the site complex the forward comparison is the inverse coefficient change through D. -/
theorem completedDWPeriod_hom {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) :
    (completedDWPeriod d g s).hom = (periodChangeViaD d).inv.app
      (DerivedCategory.Plus.ι.obj (Masullo.Complete.CrystallineSite.completedSiteCohomology
        (smoothScheme g s))) := by
  rfl

end Masullo.Foundations.PrismaticSite
