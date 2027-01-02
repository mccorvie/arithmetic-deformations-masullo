module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralDirect
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineBridge
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Smooth
import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Smooth

/-!
# Application to the completed Adams pullback

Complete II.3.8.4.1, pp. 210–211. We keep the composite formal
base change `bc a (adamsOver p N f)` as the target throughout.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal

open AlgebraicGeometry Masullo.ADIV Masullo.ADIV.PrimeComparison.Prismatic

attribute [local instance] HasDerivedCategory.standard

section Geometry

variable {Q : BP.{u} p.val} {Y Z : Scheme.{u}} (g : Y ⟶ Z) [Smooth g]
  (b : Q ⟶ P) (σ : Spec (CommRingCat.of (Q.obj.carrier ⧸ Q.obj.prism.ideal)) ⟶ Z)

/-- Smoothness after changing the base of a completed pullback, over
an arbitrary bounded target prism. -/
theorem smooth_completed_pullback :
    SmoothPadic P (bc b (PadicFormalTarget.ofScheme Q (pullback.snd g σ))) := by
  let τ := Spec.map (CommRingCat.ofHom (residueMap b)) ≫ σ
  let T := PadicFormalTarget.ofScheme P (pullback.snd g τ)
  let x (n : ℕ) : T.level n ⟶ Y :=
    pullback.fst (pullback.snd g τ) (baseMap P n) ≫ pullback.fst g τ
  have hx (n : ℕ) : IsPullback (x n) (T.proj n) g (baseMap P n ≫ τ) :=
    (IsPullback.of_hasPullback (pullback.snd g τ) (baseMap P n)).paste_horiz
      (IsPullback.of_hasPullback g τ)
  have sx (n : ℕ) : T.step n ≫ x (n + 1) = x n := pullback.lift_fst_assoc _ _ _ _
  let i := sameFibre g x (toScheme g b σ) hx (toScheme_cartesian g b σ) sx (toScheme_step g b σ)
  have hi (n : ℕ) : IsIso (i.app n) :=
    inferInstanceAs (IsIso (IsPullback.isoIsPullback _ _ (hx n) (toScheme_cartesian g b σ n)).hom)
  refine OpenDescent.smoothPadic_of_local _ (fun n =>
    MorphismProperty.of_isPullback (toScheme_cartesian g b σ n) (inferInstanceAs (Smooth g))) ?_
  exact fun z => ⟨T, i, HodgeTate.ofScheme_smooth P (pullback.snd g τ), fun n => inferInstance,
    (i.app 0).surjective z⟩

end Geometry

variable {S : Type u} [CommRing S] {G : GlobalPrism S} (N : Normalization G)
  {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of (S ⧸ G.I))) [Smooth f]
  (a : completedBP p N ⟶ P) (o : P.obj.prism.Orientation)

local notation "X" => bc a (adamsOver p N f)

/-- Paper: Complete II.3.8.4.1, p. 211. Smoothness of the printed formal
target after base change of the completed Adams pullback. -/
theorem adamsBaseChange_smooth : SmoothPadic P X :=
  smooth_completed_pullback f a (Spec.map (CommRingCat.ofHom (completedResidue G p)))

include o in
/-- On the generic fibre of the completed Adams pullback, the fixed
unit itself is an isomorphism. -/
theorem adamsAnalyticUnit (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    IsIso (analyticUnit P X r) :=
  analyticUnit_isIso X o hp r

/-- Paper: Complete II.3.8.4.1, p. 211. The comparison for the completed
Adams pullback reduces to the indicated chart test after perfect base change. -/
theorem adamsNearby_iff (hp : DeltaRing.IsPerfect p.val A)
    (hR : Perfectoid.IsIntegralPerfectoid p.val (A ⧸ J)) (r : ℕ+) :
    (∃ _ : IsIso (fixedDescent P X (adamsBaseChange_smooth N f a) r o),
      IsIso (bsNearbyMap P hp hR o X (adamsBaseChange_smooth N f a) r)) ↔
    ∀ n : ℤ, NearbyCriterion.LocallyBijectiveOn
      ((NearbyCoverage.etaleCharts X o).inducedTopology (JEt X)) (fun _ => True)
      (chartDescent X o hp r n) :=
  nearby_iff_chartDescent X o hp hR (adamsBaseChange_smooth N f a) r

end Masullo.Foundations.PrismaticSite.NearbyAssembly
