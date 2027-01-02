module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Circle
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Pair
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Parameter
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticImage
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Period
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison
import TauCeti.RingTheory.Huber.Pair.Complete

/-!
# The analytic Artin–Schreier root on the descended cover of the perfectoid circle

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3; BMS §5. Let `B∞ = TorusRing c 1`
be the ring of the perfectoid circle, `U∞ = circleCover c`, and `a` any element of the tilt of `B∞`.
Let `B₀` be a finite étale `ℤ/p`-torsor algebra over a level `Bₘ` of the Kummer tower with a
`B∞`-linear isomorphism `e : B∞ ⊗[Bₘ] B₀ ≃ Untilt P a`.

* `circleBridge`, `torsorBridge`: the completed integral functions on `U∞` are the power-bounded
  elements of `B∞`, and those on the explicit cover `circleTorsorCover c B₀` are the elements of
  `Untilt P a` integral over them. `torsorBridge_map`: the pullback along `circleTorsorMap c B₀` is
  the structure map `B∞ → Untilt P a`.
* `circleSection`, `torsorSection`: the elements of the tilts of `B∞` and of `Untilt P a`, not
  necessarily integral, are sections of the rational tilted sheaf `𝒪̂^♭ = 𝒪̂^+♭[1/p♭]` over `U∞` and
  over the cover. `torsorSection_map`: these are compatible with restriction.
* `torsorSection_root`: the section `y` given by `Untilt.root P a` satisfies `F(y) - y = res(a)`.
  `torsorSection_root_integral` and `torsorSection_root_cleared` are the versions in the integral
  sheaf `𝒪̂^+♭`.
* `circle_analytic_root`: for every `a` there is one `B₀` with all these properties, which is the
  one of `circle_untilt_image`.

Scope: this is about one given `a` and one cover. Exactness of the Artin–Schreier sequence on the
pro-étale site and surjectivity of its connecting map are not stated here. The objects `U∞` and
`circleTorsorCover c B₀` are not described as adic spectra of completed rings.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.KummerTorus
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.LocalizedTower (StageMaps)
open Masullo.Complete.BettiLattices.ProperBeta
open Stacks.EtaleCohomology Stacks.Cohomology.Torsors
open KummerCircle TorsorDescent ArtinSchreier AnalyticCover AnalyticImage
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison (affineGenericScalars)
open scoped TensorProduct NormedField Valued
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] KummerTorus.nonunit cycloGeometry

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "O" => 𝒪[Cyclo.C c]
local notation "T" => TorusRing c 1
local notation "Dc" => fibreTest c circleRing
local notation "Pro" => ProEtale.analyticTopology (Test.space Dc) (test_noetherian Dc)
local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))
local notation "Sc" => analyticData (Test.space Dc) (test_noetherian Dc)
local notation "Γc" => analyticPlus (Test.space Dc)

/-- The étale site of the circle has finite limits. -/
instance circle_finiteLimits :
    HasFiniteLimits (AnalyticEtale (Test.space (fibreTest c circleRing))) :=
  AnalyticEtale.finiteLimits (test_noetherian (fibreTest c circleRing))

section Base

/-- The power-bounded pair of the perfectoid circle. -/
@[expose] def circlePair : Pair T := Pair.powerBounded T

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The integral functions on the levels
of the Kummer tower exhibit the power-bounded elements of `B∞` as their completed colimit. -/
@[expose] def circleStages : StageMaps (S := Sc) (Y := circleCover c)
    (towerStages (circleTower c).spaces) Γc p.val (circlePair c).plus :=
  (circleLimitRing c).groundStages

/-- The integers of `C` as integral functions on the terminal object of the étale site. -/
@[expose] def circleScalars : O →+* (Γc).obj (op (⊤_ (AnalyticEtale (Test.space Dc)))) :=
  analyticScalars c (affineGenericScalars c circleRing) (test_noetherian Dc)

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Definition 5.4(v). The integral tilted sheaf
`𝒪̂^+♭` on the pro-étale site of the circle. -/
@[expose] def circleTilted : Sheaf (ProEtaleSite Sc) CommRingCat.{1} := tiltedSheaf Sc Γc p.val

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5; Sch1 Theorem 9.3. The rational tilted
sheaf `𝒪̂^♭ = 𝒪̂^+♭[1/p♭]` on the pro-étale site of the circle. -/
@[expose] def circleRational : Sheaf (ProEtaleSite Sc) CommRingCat.{1} :=
  rationalTilt Sc Γc c (circleScalars c) (primeFlat c)

/-- The powers of `p` define a complete topology on the integral elements of the circle. -/
instance circlePair_complete :
    IsAdicComplete (Ideal.span {(p.val : (circlePair c).plus)}) (circlePair c).plus :=
  (circlePair c).isRingOfIntegralElements.isAdicComplete_span_natCast p.val Fact.out

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BMS §5. The completed integral functions on the
perfectoid circle `U∞` are the power-bounded elements of `B∞`. The values on the functions coming from
the levels are given by `StageMaps.completedSections_leg` and `circleStages_map`. -/
@[expose] def circleBridge :
    (completedColimit Sc Γc p.val).obj (op (circleCover c)) ≃+* (circlePair c).plus :=
  (circleStages c).completedSections

/-- The function on the level `Bₙ` with coordinate `x` goes to the image of `x` in `B∞`. -/
theorem circleStages_map (n : ℕ) (x : (Γc).obj (op ((circleTower c).spaces.obj (op n)))) :
    ((circleStages c).map n x).val =
      circleLevelMap c n (plusCoord Dc ((circleTower c).level n) x).val := rfl

/-- The element `p♭` of the integral tilt of `B∞`. -/
def circleParameter : ((circlePair c).tilt (p := p.val)).plus :=
  parameter c (structureScalars c (circleStages c) (circleScalars c))

/-- The element `p♭` is a pseudouniformizer of the tilt of `B∞`. -/
theorem circleParameter_uniformizer : IsPseudoUniformizer (circleParameter c).val :=
  parameter_uniformizer c _ (isPseudoUniformizer_iff.mpr
    ⟨(circleLimitRing c).isUnit_natCast, Fact.out⟩)

/-- The sharp of the element `p♭` of the tilt of `B∞` is `p`. -/
theorem coeff_circleParameter :
    uniformTilt.coeff p.val T 0 (circleParameter c).val = (p.val : T) := by
  rw [circleParameter, coeff_parameter, primeRoots_zero, map_natCast]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BMS §5. The elements of the integral tilt of `B∞` as
sections of `𝒪̂^+♭` over the perfectoid circle. -/
def circleSectionPlus : ((circlePair c).tilt (p := p.val)).plus →+*
    (circleTilted c).obj.obj (op (circleCover c)) := integralEval (circleStages c)

/-- The section given by the element `p♭` of the tilt of `B∞` is the section `p♭` of the sheaf. -/
theorem circleSectionPlus_parameter : circleSectionPlus c (circleParameter c) =
    (tiltParameter Sc Γc c (circleScalars c) (primeFlat c)).val (op (circleCover c)) :=
  integralEval_prime c (circleStages c) (circleScalars c)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BMS §5; Sch1 Theorem 9.3. The elements of the tilt of
`B∞`, not necessarily integral, as sections of `𝒪̂^♭` over the perfectoid circle. -/
def circleSection :
    uniformTilt p.val T →+* (circleRational c).obj.obj (op (circleCover c)) :=
  tiltSection (circleStages c) (circleParameter_uniformizer c) (circleSectionPlus_parameter c)

/-- The map from the integral to the rational tilted sheaf. -/
@[expose] def circleToRational : circleTilted c ⟶ circleRational c :=
  toRationalTilt Sc Γc c (circleScalars c) (primeFlat c)

/-- On the integral tilt of `B∞` the sections of `𝒪̂^♭` come from the sections of `𝒪̂^+♭`. -/
theorem circleSection_integral (x : ((circlePair c).tilt (p := p.val)).plus) :
    circleSection c x.val =
      ((circleToRational c).hom.app (op (circleCover c))).hom (circleSectionPlus c x) :=
  tiltSection_integral (circleStages c) (circleParameter_uniformizer c)
    (circleSectionPlus_parameter c) x

end Base

section Cover
variable (P : Pair (TorusRing c 1)) (a : uniformTilt p.val (TorusRing c 1)) {m : ℕ}
  (B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj m))

/-- The ring `B∞` as an algebra over a level of the tower. -/
@[expose, instance_reducible] def circleLevelAlgebra (m : ℕ) : Algebra ((circleTower c).level m) T :=
  (circleLevelMap c m).toAlgebra

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The type of the identifications
of the Artin–Schreier untilt with the base change of `B₀` to `B∞`. -/
@[expose] def UntiltModel : Type :=
  letI := circleLevelAlgebra c m
  T ⊗[(circleTower c).level m] (circleAlgebra c B₀).carrier ≃ₐ[T] Untilt P a

/-- The pair of the untilt over the power-bounded pair of the circle. -/
@[expose] def torsorPair : Pair (Untilt P a) := untiltPair P (circlePair c) a

/-- The structure map of the untilt, as a morphism of pairs. -/
@[expose] def torsorHom : Pair.Hom (circlePair c) (torsorPair c P a) := untiltHom P (circlePair c) a

variable {P a B₀} (e : UntiltModel c P a B₀)

/-- The element of the untilt given by `x ⊗ b`. -/
@[expose] def UntiltModel.tmul (x : T) (b : (circleAlgebra c B₀).carrier) : Untilt P a :=
  letI := circleLevelAlgebra c m
  let f : T ⊗[(circleTower c).level m] (circleAlgebra c B₀).carrier ≃ₐ[T] Untilt P a := e
  f (x ⊗ₜ b)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The integral functions on the
levels `B_{m+k} ⊗[Bₘ] B₀` of the explicit cover exhibit the plus ring of the Artin–Schreier untilt
as their completed colimit. -/
@[expose] def torsorStages : StageMaps (S := Sc) (Y := circleTorsorCover c B₀)
    (towerStages (coverSpaces (circleTower c) m (circleAlgebra c B₀).carrier)) Γc p.val
      (torsorPair c P a).plus :=
  letI := circleLevelAlgebra c m
  (circleLimitRing c).coverStages e rfl

/-- The function on the level `B_{m+n} ⊗[Bₘ] B₀` with coordinate `x` goes to the image of `x` in the
untilt under `e`. -/
theorem torsorStages_map (n : ℕ) (x : (Γc).obj (op
    ((coverSpaces (circleTower c) m (circleAlgebra c B₀).carrier).obj (op n)))) :
    letI := circleLevelAlgebra c m
    ((torsorStages c e).map n x).val = (circleLimitRing c).coverInto e rfl n
      (plusCoord Dc (CoverRing (circleTower c) m (circleAlgebra c B₀).carrier n) x).val := rfl

/-- On integral functions the projection of the cover is the structure map of the untilt. -/
theorem torsorStages_base (n : ℕ) (x : (Γc).obj (op ((circleTower c).spaces.obj (op n)))) :
    (torsorStages c e).map n ((Γc).map ((LimitRing.coverTransition (circleTower c) m
      (circleAlgebra c B₀).carrier).app (op n)).op x) =
        homPlus (torsorHom c P a) ((circleStages c).map n x) :=
  letI := circleLevelAlgebra c m
  (circleLimitRing c).coverStages_base e rfl n x

/-- The projection of the cover is described on the levels of the towers. -/
theorem torsorMap_represents :
    (towerStages (coverSpaces (circleTower c) m (circleAlgebra c B₀).carrier)).Represents
      (towerStages (circleTower c).spaces) (circleTorsorMap c B₀).hom
      (LimitRing.coverTransition (circleTower c) m (circleAlgebra c B₀).carrier) :=
  LimitRing.coverMap_represents

/-- The powers of `p` define a complete topology on the plus ring of the untilt. -/
instance torsorPair_complete :
    IsAdicComplete (Ideal.span {(p.val : (torsorPair c P a).plus)}) (torsorPair c P a).plus :=
  (torsorPair c P a).isRingOfIntegralElements.isAdicComplete_span_natCast p.val Fact.out

private theorem plus_isLocalization {U : Type} [CommRing U] [UniformSpace U] [IsUniformAddGroup U]
    [IsTopologicalRing U] [IsTateRing U] (hu : IsUnit (p.val : U))
    (hn : IsTopologicallyNilpotent (p.val : U)) (Q : Pair U) :
    IsLocalization.Away (p.val : Q.plus) U :=
  Q.plus.isLocalizationAway_of_isOpen Q.isRingOfIntegralElements.isOpen _
    (by rwa [SubringClass.coe_natCast]) (by rwa [SubringClass.coe_natCast])

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The ring `B∞` is obtained from its integral elements by
inverting `p`. -/
theorem circlePair_isLocalization : IsLocalization.Away (p.val : (circlePair c).plus) T :=
  plus_isLocalization (circleLimitRing c).isUnit_natCast Fact.out (circlePair c)

variable (P a) in
/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The untilt is obtained from
the integral elements in `torsorBridge` by inverting `p`. -/
theorem torsorPair_isLocalization :
    IsLocalization.Away (p.val : (torsorPair c P a).plus) (Untilt P a) :=
  plus_isLocalization (by
    have h := (circleLimitRing c).isUnit_natCast.map (algebraMap T (Untilt P a))
    rwa [map_natCast] at h) Fact.out (torsorPair c P a)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3; BMS §5. **The completed base
change of the tower is the Artin–Schreier untilt.** The completed integral functions on the explicit
cover given by `B₀` are the elements of `Untilt P a` which are integral over the power-bounded
elements of `B∞`. -/
@[expose] def torsorBridge :
    (completedColimit Sc Γc p.val).obj (op (circleTorsorCover c B₀)) ≃+* (torsorPair c P a).plus :=
  (torsorStages c e).completedSections

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3; BMS §5. **Compatibility with
the base.** The pullback of completed integral functions along the projection
`circleTorsorMap c B₀` of the explicit cover is the structure map `B∞ → Untilt P a`. -/
theorem torsorBridge_map
    (x : (completedColimit Sc Γc p.val).obj (op (circleCover c))) :
    (torsorBridge c e ((completedColimit Sc Γc p.val).map (circleTorsorMap c B₀).op x)).val =
      algebraMap T (Untilt P a) (circleBridge c x).val :=
  congrArg Subtype.val ((circleStages c).completedSections_natural (torsorStages c e)
    (circleTorsorMap c B₀) _ (torsorMap_represents c) (homPlus (torsorHom c P a))
    (torsorStages_base c e) x)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; BMS §5. The elements of the integral tilt of the
untilt as sections of `𝒪̂^+♭` over the explicit cover. -/
def torsorSectionPlus : ((torsorPair c P a).tilt (p := p.val)).plus →+*
    (circleTilted c).obj.obj (op (circleTorsorCover c B₀)) := integralEval (torsorStages c e)

/-- The sections of `𝒪̂^+♭` are compatible with restriction to the explicit cover. -/
theorem torsorSectionPlus_map (x : ((circlePair c).tilt (p := p.val)).plus) :
    ((circleTilted c).obj.map (circleTorsorMap c B₀).op).hom (circleSectionPlus c x) =
      torsorSectionPlus c e (homTiltPlus (torsorHom c P a) x) :=
  integralEval_natural (circleStages c) (torsorStages c e) (torsorHom c P a) (circleTorsorMap c B₀)
    _ (torsorMap_represents c) (torsorStages_base c e) x

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; BMS §5; Sch1 Theorem 9.3. The elements of the
tilt of the untilt, not necessarily integral, as sections of `𝒪̂^♭` over the explicit cover. -/
def torsorSection : uniformTilt p.val (Untilt P a) →+*
    (circleRational c).obj.obj (op (circleTorsorCover c B₀)) :=
  tiltSection (torsorStages c e)
    (homTiltPlus_uniformizer (torsorHom c P a) (circleParameter_uniformizer c))
    (integralEval_parameter (circleStages c) (torsorStages c e) (torsorHom c P a)
      (circleTorsorMap c B₀) _ (torsorMap_represents c) (torsorStages_base c e)
      (circleSectionPlus_parameter c))

/-- On the integral tilt of the untilt the sections of `𝒪̂^♭` come from the sections of `𝒪̂^+♭`. -/
theorem torsorSection_integral (x : ((torsorPair c P a).tilt (p := p.val)).plus) :
    torsorSection c e x.val =
      ((circleToRational c).hom.app (op (circleTorsorCover c B₀))).hom (torsorSectionPlus c e x) :=
  tiltSection_integral (torsorStages c e) _ _ x

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; BMS §5; Sch1 Theorem 9.3. The sections of `𝒪̂^♭`
are compatible with restriction to the explicit cover, through the map of tilts
`Untilt.tiltMap`. -/
theorem torsorSection_map (x : uniformTilt p.val T) :
    ((circleRational c).obj.map (circleTorsorMap c B₀).op).hom (circleSection c x) =
      torsorSection c e (Untilt.tiltMap P a x) :=
  (tiltSection_natural (circleStages c) (torsorStages c e) (torsorHom c P a) (circleTorsorMap c B₀)
    _ (torsorMap_represents c) (torsorStages_base c e) (circleParameter_uniformizer c)
    (circleSectionPlus_parameter c) x).trans
      (congrArg (torsorSection c e) (untiltHom_tilt P (circlePair c) a x))

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The analytic Artin–Schreier
root.** For an arbitrary `a` in the tilt of `B∞`, not necessarily integral, the section `y` of `𝒪̂^♭`
over the explicit cover given by `Untilt.root P a` satisfies `F(y) - y = res(a)`, where `res` is the
restriction along `circleTorsorMap c B₀`. -/
theorem torsorSection_root :
    torsorSection c e (Untilt.root P a) ^ p.val - torsorSection c e (Untilt.root P a) =
      ((circleRational c).obj.map (circleTorsorMap c B₀).op).hom (circleSection c a) := by
  rw [torsorSection_map, ← map_pow, ← map_sub, Untilt.root_equation]

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The integral case.** If `a`
is in the integral tilt of `B∞`, then the root is in the integral tilt of the untilt, and it gives a
solution of `F(y) - y = res(a)` in the sections of the integral sheaf `𝒪̂^+♭`. -/
theorem torsorSection_root_integral (ha : a ∈ ((circlePair c).tilt (p := p.val)).plus) :
    ∃ hm : Untilt.root P a ∈ ((torsorPair c P a).tilt (p := p.val)).plus,
      torsorSectionPlus c e ⟨Untilt.root P a, hm⟩ ^ p.val -
          torsorSectionPlus c e ⟨Untilt.root P a, hm⟩ =
        ((circleTilted c).obj.map (circleTorsorMap c B₀).op).hom (circleSectionPlus c ⟨a, ha⟩) :=
  artinSchreier_integral (circleStages c) (torsorStages c e) (torsorHom c P a)
    (circleTorsorMap c B₀) _ (torsorMap_represents c) (torsorStages_base c e) ⟨a, ha⟩ _
    (untilt_root_equation P (circlePair c) a)

/-- The section `p♭` of the integral tilted sheaf over the explicit cover. -/
@[expose] def torsorParameter : (circleTilted c).obj.obj (op (circleTorsorCover c B₀)) :=
  (tiltParameter Sc Γc c (circleScalars c) (primeFlat c)).val (op (circleTorsorCover c B₀))

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The equation without
denominators.** For an arbitrary `a` there is an `N` such that `a' = (p♭)^(pN) a` and
`z = (p♭)^N y` are in the integral tilts, and
`F(z) - (p♭)^(N(p-1)) z = res(a')` in the sections of the integral sheaf `𝒪̂^+♭`. -/
theorem torsorSection_root_cleared :
    ∃ (N : ℕ) (a' : ((circlePair c).tilt (p := p.val)).plus)
      (z : ((torsorPair c P a).tilt (p := p.val)).plus),
      a'.val = (circleParameter c).val ^ (p.val * N) * a ∧
      z.val = Untilt.tiltMap P a (circleParameter c).val ^ N * Untilt.root P a ∧
      torsorSectionPlus c e z ^ p.val -
          torsorParameter c (B₀ := B₀) ^ (N * (p.val - 1)) * torsorSectionPlus c e z =
        ((circleTilted c).obj.map (circleTorsorMap c B₀).op).hom (circleSectionPlus c a') := by
  obtain ⟨N, a', z, h, h', h''⟩ := artinSchreier_cleared (circleStages c) (torsorStages c e)
    (torsorHom c P a) (circleTorsorMap c B₀) _ (torsorMap_represents c) (torsorStages_base c e)
    (circleParameter_uniformizer c) (circleSectionPlus_parameter c) a (Untilt.root P a)
    (untilt_root_equation P (circlePair c) a)
  refine ⟨N, a', z, h, h'.trans ?_, h''⟩
  exact congrArg (fun w ↦ w ^ N * Untilt.root P a) (untiltHom_tilt P (circlePair c) a _)

end Cover

section Main

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3; BMS §5. **The analytic
Artin–Schreier root on the descended cover of the perfectoid circle.** Let `a` be any element of the
tilt of the perfectoid circle. There are a level `Bₘ`, a finite étale `ℤ/p`-torsor algebra `B₀` over
it and an isomorphism `e : B∞ ⊗[Bₘ] B₀ ≃ Untilt P a`, linear over `B∞`, with the following
properties.
* The action of `j` on `B₀` corresponds to `σ_j`.
* The explicit cover given by `B₀` is a covering of `U∞` in the pro-étale topology.
* `α∞` of the class of the torsor of `Untilt P a` vanishes on this cover, and every class in
  `H¹(U∞, ℤ/p)` which vanishes on this cover is in the image of `α∞`.
* On completed integral functions the pullback to the cover is the structure map
  `B∞ → Untilt P a`.
* The equation `F(y) - y = res(a)` has a solution `y` in the sections of `𝒪̂^♭` over this cover,
  namely the section given by `Untilt.root P a`. -/
theorem circle_analytic_root (P : Pair T) (a : uniformTilt p.val T) :
    ∃ (m : ℕ) (B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj m)) (e : UntiltModel c P a B₀),
      (∀ (j : ZMod p.val) (x : T) (b : (circleAlgebra c B₀).carrier),
        e.tmul c x (Multiplicative.ofAdd j • b) = Untilt.sigma P a j (e.tmul c x b)) ∧
      Sieve.generate (Presieve.singleton (circleTorsorMap c B₀)) ∈ Pro (circleCover c) ∧
      restrictOver.{2} Pro (circleTorsorMap c B₀) 1 (Zm p.val)
        (circleAlpha c p.val 1 (circleTorsorClass c (circleUntiltTorsor c P a))) = 0 ∧
      (∀ y : circleCohomology c p.val 1,
        restrictOver.{2} Pro (circleTorsorMap c B₀) 1 (Zm p.val) y = 0 →
          ∃ x, circleAlpha c p.val 1 x = y) ∧
      (∀ x : (completedColimit Sc Γc p.val).obj (op (circleCover c)),
        (torsorBridge c e ((completedColimit Sc Γc p.val).map (circleTorsorMap c B₀).op x)).val =
          algebraMap T (Untilt P a) (circleBridge c x).val) ∧
      torsorSection c e (Untilt.root P a) ^ p.val - torsorSection c e (Untilt.root P a) =
        ((circleRational c).obj.map (circleTorsorMap c B₀).op).hom (circleSection c a) := by
  obtain ⟨m, B₀, ⟨e, he⟩, hc, h, hi⟩ := circle_untilt_image c P a
  let e' : UntiltModel c P a B₀ := e
  exact ⟨m, B₀, e', he, hc, h, hi, torsorBridge_map c e', torsorSection_root c e'⟩

end Main

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
