module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticImage_Slice
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCover_Space
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Classes on the limit of a tower which vanish on an explicit pro-étale cover

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. Let `B₀ → B₁ → ⋯` be a tower of finite
étale domains over the ring of a strongly noetherian affinoid, with limit `U∞` on the pro-étale
site. Let `B` be a finite étale faithfully flat algebra over a level `Bₘ`, and let `coverMap K m B`
be the projection to `U∞` of the limit of the étale spaces of the rings `B_{m+k} ⊗[Bₘ] B`.

* `stageToPro_eq_zero_iff`: in degree one, the pullback to the limit of a class at a stage vanishes
  exactly if the class is killed at a later stage, as an object of the slice over the given stage.
* `cover_vanishing_descends`: if the restriction to the explicit cover of a class coming from the
  level `m + k` vanishes, the restriction of the class to the étale space of `B_{m+l} ⊗[Bₘ] B`
  vanishes for some `l ≥ k`.
* `levelToPro_of_vanishing`, `towerAlpha_of_vanishing`: a class of degree one on `U∞` with finite
  coefficients which vanishes on the explicit cover comes from the étale cohomology of the spectrum
  of a level, hence is in the image of the comparison map of the tower.

These are statements about classes which vanish on the given cover. That every class vanishes on
such a cover is not proved here.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticImage
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity (affinoids)
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open Stacks.EtaleCohomology KummerCircle AnalyticCover
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Stages
variable {X : AdicSpace.{0}}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. Let `T` be a tower of
strongly noetherian affinoids with finite étale surjective transition maps, and `x` a class of
degree one on the slice over the stage `m`. The pullback of `x` to the limit vanishes exactly if `x`
is killed at the object `T m' ⟶ T m` of this slice, for some later stage `m'`. -/
theorem stageToPro_eq_zero_iff (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    (hA : ∀ m : ℕ, T.obj (op m) ∈ affinoids X) (m : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf ((AnalyticEtale.topology X).over (T.obj (op m))) Ab₁).obj A)
      1) :
    stageToPro hX T hT m 1 A x = 0 ↔
      ∃ (m' : ℕ) (h : m ≤ m'), KilledAt x (Over.mk (T.map (homOfLE h).op)) := by
  constructor
  · intro hx
    obtain ⟨m', h, e⟩ := stageToPro_eq_zero hX T hT hA m 1 A x hx
    exact ⟨m', h, (killedAt_iff_restrictOver _ _ x).mpr e⟩
  · rintro ⟨m', h, e⟩
    refine (stageToPro_restrict hX T hT h 1 A x).symm.trans ?_
    exact (congrArg (stageToPro hX T hT m' 1 A) ((killedAt_iff_restrictOver _ _ x).mp e)).trans
      (map_zero _)

end Stages

variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R] (K : RingTower D) {p : ℕ}

local notation "An" => AnalyticEtale.topology D.space
local notation "Pro" => ProEtale.analyticTopology D.space (test_noetherian D)
local notation "νD" => ν_X D.space (test_noetherian D)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. Every class on the limit of
the tower comes from a level after a given one. -/
theorem exists_later_stage (m n : ℕ) (A : Ab₁)
    (y : Sheaf.H.{2} ((constantSheaf ((Pro).over K.limitSpace) Ab₁).obj A) n) :
    ∃ (k : ℕ) (z : _),
      stageToPro (test_noetherian D) K.spaces K.spaces_transition (m + k) n A z = y := by
  obtain ⟨k, z, rfl⟩ := stageToPro_surjective (test_noetherian D) K.spaces K.spaces_transition
    K.spaces_affinoid n A y
  exact ⟨k, _, stageToPro_restrict (test_noetherian D) K.spaces K.spaces_transition
    (Nat.le_add_left k m) n A z⟩

variable (m : ℕ) (B : Type) [CommRing B] [Algebra (K.level m) B] [Module.Finite (K.level m) B]
  [Algebra.Etale (K.level m) B]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The restriction to the explicit
cover of a class coming from the level `m + k` is the pullback of its restriction to the étale space
of `B_{m+k} ⊗[Bₘ] B`. -/
theorem cover_stageToPro (k n : ℕ) (A : Ab₁)
    (z : Sheaf.H.{2} ((constantSheaf ((An).over (K.spaces.obj (op (m + k)))) Ab₁).obj A) n) :
    restrictOver.{2} Pro (coverMap K m B) n A
        (stageToPro (test_noetherian D) K.spaces K.spaces_transition (m + k) n A z) =
      stageToPro (test_noetherian D) (coverSpaces K m B) (coverSpaces_transition K m B) k n A
        (restrictOver.{2} An (levelProjection K m B k) n A z) := by
  let := AnalyticEtale.finiteLimits (test_noetherian D)
  have h₁ : restrictOver.{2} Pro (coverMap K m B) n A
      (stageToPro (test_noetherian D) K.spaces K.spaces_transition (m + k) n A z) =
        pullOver An Pro νD (coverMap K m B ≫ stageLeg K (m + k)) n A z :=
    restrictOver_comp Pro (coverMap K m B) (stageLeg K (m + k)) n A _
  refine h₁.trans (Eq.symm ?_)
  exact pullOver_restrictOver A n (levelProjection K m B k) (coverLeg K m B k)
    (coverMap K m B ≫ stageLeg K (m + k)) (coverMap_leg K m B k).symm z

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **Vanishing on the explicit cover
descends to a level.** Let `z` be a class on the level `m + k`. If the restriction to the explicit
cover of its pullback to `U∞` vanishes, then for some `l ≥ k` the restriction of `z` to the level
`m + l` vanishes on the étale space of `B_{m+l} ⊗[Bₘ] B`. This holds in every degree. -/
theorem cover_vanishing_descends (k n : ℕ) (A : Ab₁)
    (z : Sheaf.H.{2} ((constantSheaf ((An).over (K.spaces.obj (op (m + k)))) Ab₁).obj A) n)
    (hz : restrictOver.{2} Pro (coverMap K m B) n A
      (stageToPro (test_noetherian D) K.spaces K.spaces_transition (m + k) n A z) = 0) :
    ∃ (l : ℕ) (h : k ≤ l), restrictOver.{2} An (levelProjection K m B l) n A
      (restrictOver.{2} An (K.spaces.map ((shift m).map (homOfLE h).op)) n A z) = 0 := by
  obtain ⟨l, h, e⟩ := stageToPro_eq_zero (test_noetherian D) (coverSpaces K m B)
    (coverSpaces_transition K m B) (coverSpaces_affinoid K m B) k n A _
    ((cover_stageToPro K m B k n A z).symm.trans hz)
  refine ⟨l, h, ?_⟩
  refine (restrictOver_comp An _ _ n A z).trans ?_
  refine (congrArg (fun f ↦ restrictOver.{2} An f n A z)
    (levelProjection_step K m B (homOfLE h).op).symm).trans ?_
  exact (restrictOver_comp An _ _ n A z).symm.trans e

omit [IsTateRing D.R] [IsStronglyNoetherian D.R] [Module.Finite (K.level m) B]
  [Algebra.Etale (K.level m) B] in
/-- The spectrum of `B_{m+k} ⊗[Bₘ] B` covers that of `B_{m+k}`. -/
theorem cover_spec_surjective [Module.FaithfullyFlat (K.level m) B] (k : ℕ) :
    Function.Surjective (sp (algebraMap (StepRing K m k) (CoverRing K m B k))) := by
  have : Module.FaithfullyFlat (StepRing K m k) (CoverRing K m B k) :=
    inferInstanceAs (Module.FaithfullyFlat (StepRing K m k)
      (TensorProduct (K.level m) (StepRing K m k) B))
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. A class of degree one with finite
coefficients on the level `m + k` which vanishes on the étale space of `B_{m+k} ⊗[Bₘ] B` is in the
image of the comparison map of this level. -/
theorem levelMap_of_vanishing [Module.FaithfullyFlat (K.level m) B]
    (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A] (k : ℕ)
    (z : Sheaf.H.{2} ((constantSheaf ((An).over (K.spaces.obj (op (m + k)))) Ab₁).obj A) 1)
    (hz : restrictOver.{2} An (levelProjection K m B k) 1 A z = 0) :
    ∃ x, levelMap D (K.model (m + k)) hp 1 A x = z :=
  levelMap_one_of_restrict D (spaceModel D (StepRing K m k)) (spaceModel D (CoverRing K m B k)) hp A
    (cover_spec_surjective K m B k) (levelProjection K m B k)
    (algebraArrow_functions D (coverLeft K m B k)) z hz

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **Classes on the limit which vanish
on the explicit cover.** Let `B` be a finite étale faithfully flat algebra over the level `m`. A
class of degree one on `U∞` with finite coefficients whose restriction to the explicit cover given
by `B` vanishes is the image of a class on the spectrum of a level `m + k`. -/
theorem levelToPro_of_vanishing [Module.FaithfullyFlat (K.level m) B]
    (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A]
    (y : Sheaf.H.{2} ((constantSheaf ((Pro).over K.limitSpace) Ab₁).obj A) 1)
    (hy : restrictOver.{2} Pro (coverMap K m B) 1 A y = 0) :
    ∃ (k : ℕ) (x : _), K.levelToPro hp (m + k) 1 A x = y := by
  obtain ⟨k, z, rfl⟩ := exists_later_stage K m 1 A y
  obtain ⟨l, h, e⟩ := cover_vanishing_descends K m B k 1 A z hy
  obtain ⟨x, hx⟩ := levelMap_of_vanishing K m B hp A l _ e
  refine ⟨l, x, ?_⟩
  refine (congrArg (stageToPro (test_noetherian D) K.spaces K.spaces_transition (m + l) 1 A)
    hx).trans ?_
  exact stageToPro_restrict (test_noetherian D) K.spaces K.spaces_transition
    (Nat.add_le_add_left h m) 1 A z

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The same criterion for a class
which is killed at the explicit cover, as an object of the slice over `U∞`. -/
theorem levelToPro_of_killed [Module.FaithfullyFlat (K.level m) B]
    (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A]
    (y : Sheaf.H.{2} ((constantSheaf ((Pro).over K.limitSpace) Ab₁).obj A) 1)
    (hy : KilledAt y (Over.mk (coverMap K m B))) :
    ∃ (k : ℕ) (x : _), K.levelToPro hp (m + k) 1 A x = y :=
  levelToPro_of_vanishing K m B hp A y ((killedAt_iff_restrictOver Pro _ y).mp hy)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **The image of the comparison map
of the tower in degree one.** Let the ring of the cocone `c` be a ring whose étale cohomology is the
colimit of that of the levels. A class in `H¹(U∞, ℤ/r)` which vanishes on the explicit cover given
by a finite étale faithfully flat algebra `B` over a level is in the image of `towerAlpha`. -/
theorem towerAlpha_of_vanishing [Module.FaithfullyFlat (K.level m) B]
    (hp : IsPseudoUniformizer (p : D.R)) (r : ℕ) [NeZero r] (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r 1).mapCocone c)) (y : K.limitCohomology r 1)
    (hy : restrictOver.{2} Pro (coverMap K m B) 1 (AddCommGrpCat.of (ULift (ZMod r))) y = 0) :
    ∃ x, towerAlpha K hp r 1 c hc x = y := by
  have : Finite (AddCommGrpCat.of (ULift.{1} (ZMod r))) := inferInstanceAs (Finite (ULift (ZMod r)))
  obtain ⟨k, x, hx⟩ := levelToPro_of_vanishing K m B hp _ y hy
  exact ⟨_, (towerAlpha_level K hp r 1 c hc (m + k) x).trans hx⟩

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticImage
