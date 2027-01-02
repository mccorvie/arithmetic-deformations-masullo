module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Boundary
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Geometry
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Idempotent

/-!
# Surjectivity of the comparison map in degree one from the cokernel sequence

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3; BMS §5. Let `U∞ = circleCover c`
be the perfectoid circle, `G` the additive sheaf of the rational tilted sheaf `𝒪̂^♭`, and
`φ : G ⟶ G` the map `x ↦ x ^ p - x`.

* `circleUnit`: the map `j : ℤ/p ⟶ G`. `circleUnit_mono`, `circle_kernel`: it is a monomorphism and
  its image is the kernel of `φ`. These are proved on the whole pro-étale site of the circle.
* `circle_shortExact`, `circleMap_fac`, `circleMap_mono`: with `M = coker j` the sequence
  `0 ⟶ ℤ/p ⟶ G ⟶ M ⟶ 0` is exact, and `φ` factors as `G ⟶ M ⟶ G` with a monomorphism `i : M ⟶ G`.
* `circle_restrict_iff`: let `m` be a section of `M` over `U∞`. The restriction of its boundary to
  the slice over `f : U ⟶ U∞` vanishes exactly if `i(m)` is of the form `s ^ p - s` over `U`.
* `circle_boundary_killed`, `circleAlpha_of_boundary`: if `i(m) = a + (x ^ p - x)` with `a` in the
  tilt of `B∞` and `x` a section of `𝒪̂^♭` over `U∞`, the boundary of `m` vanishes on the explicit
  cover on which the analytic Artin–Schreier root of `a` exists, so it is in the image of `α∞`.
* `circleAlpha_one_surjective`: `α∞ : H¹(Spec B∞, ℤ/p) ⟶ H¹(U∞, ℤ/p)` is surjective if
  `H¹(j)` is zero on `H¹(U∞, ℤ/p)` and every section of `𝒪̂^♭` over `U∞` is of the form
  `a + (x ^ p - x)`.

Scope: the two hypotheses of `circleAlpha_one_surjective` are not proved here. The map `φ` is not
assumed to be an epimorphism.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.KummerTorus
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.LocalizedTower (StageMaps)
open Masullo.Complete.BettiLattices.ProperBeta
open Stacks.EtaleCohomology Stacks.Cohomology.Torsors
open KummerCircle TorsorDescent ArtinSchreier AnalyticCover AnalyticImage AnalyticASRoot
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison (affineGenericScalars)
open scoped TensorProduct NormedField Valued
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] KummerTorus.nonunit cycloGeometry

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "T" => TorusRing c 1
local notation "Dc" => fibreTest c circleRing
local notation "Pro" => ProEtale.analyticTopology (Test.space Dc) (test_noetherian Dc)
local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))
local notation "Sc" => analyticData (Test.space Dc) (test_noetherian Dc)
local notation "Γc" => analyticPlus (Test.space Dc)

section Site

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 Theorem 9.3. The integral functions on the
étale site of the circle have the properties used for the kernel of the Artin–Schreier map. -/
theorem circle_stageGeometry : StageGeometry Sc Γc c (circleScalars c) :=
  analytic_stageGeometry Dc c (fibreTest_uniformizer c circleRing) (circleScalars c)

/-- The prime `p` is zero in `𝒪̂^♭`. -/
theorem circleRational_prime : ∀ X, (p.val : (circleRational c).obj.obj X) = 0 :=
  rationalTilt_prime (circle_stageGeometry c)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. Idempotent sections of `𝒪̂^♭`
on the pro-étale site of the circle are locally `0` or `1`. -/
theorem circleRational_idempotents : LocallyTrivialIdempotents (circleRational c) :=
  rationalTilt_idempotents (circle_stageGeometry c)

theorem circleRational_nontrivial : LocallyNontrivial (circleRational c) :=
  rationalTilt_nontrivial (circle_stageGeometry c)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The sheaf `G` of abelian groups
underlying `𝒪̂^♭` on the pro-étale site of the circle. -/
@[expose] def circleAdditive : Sheaf Pro AddCommGrpCat.{1} := additiveSheaf (circleRational c)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The Artin–Schreier map
`φ(x) = x ^ p - x` on the additive sheaf of `𝒪̂^♭`. -/
@[expose] def circlePhi : circleAdditive c ⟶ circleAdditive c :=
  artinSchreier (circleRational c) p.val (circleRational_prime c)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The map `j : ℤ/p ⟶ G`. -/
@[expose] def circleUnit :
    (constantSheaf Pro AddCommGrpCat.{1}).obj (Zm p.val) ⟶ circleAdditive c :=
  residues (circleRational c) p.val (circleRational_prime c)

theorem circleUnit_phi : circleUnit c ≫ circlePhi c = 0 :=
  residues_artinSchreier (circleRational c) p.val (circleRational_prime c)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The map `j : ℤ/p ⟶ G` is a
monomorphism. -/
instance circleUnit_mono : Mono (circleUnit c) :=
  residues_mono p.val (circleRational_prime c) (circleRational_nontrivial c)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The kernel of the
Artin–Schreier map on `𝒪̂^♭` is the constant sheaf `ℤ/p`.** This is the exactness of
`0 ⟶ ℤ/p ⟶ 𝒪̂^♭ ⟶ 𝒪̂^♭` on the pro-étale site of the circle. -/
theorem circle_kernel :
    (ShortComplex.mk (circleUnit c) (circlePhi c) (circleUnit_phi c)).Exact :=
  residues_exact p.val (circleRational_prime c) (circleRational_idempotents c)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The sequence
`0 ⟶ ℤ/p ⟶ G ⟶ M ⟶ 0` with `M = coker j`. -/
theorem circle_shortExact : (ShortComplex.mk (circleUnit c) (cokernel.π (circleUnit c))
    (cokernel.condition _)).ShortExact := shortExact_cokernel (circleUnit c)

/-- The map `i : M ⟶ G` induced by `φ`. -/
@[expose] def circleMap : cokernel (circleUnit c) ⟶ circleAdditive c :=
  cokerMap (circleUnit c) (circlePhi c) (circleUnit_phi c)

theorem circleMap_fac : cokernel.π (circleUnit c) ≫ circleMap c = circlePhi c := cokerMap_fac _ _ _

instance circleMap_mono : Mono (circleMap c) := cokerMap_mono _ _ _ (circle_kernel c)

end Site

section Cover

local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

/-- The sheaf `G` on the slice over the perfectoid circle. -/
@[expose] def circleSlice : Sheaf ((Pro).over (circleCover c)) AddCommGrpCat.{1} :=
  (siteRestrict ((Pro).over (circleCover c)) Pro (Over.forget (circleCover c))).obj
    (circleAdditive c)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The map `j : ℤ/p ⟶ G` on the
slice over the perfectoid circle. -/
@[expose] def circleSliceUnit :
    (constantSheaf ((Pro).over (circleCover c)) AddCommGrpCat.{1}).obj (Zm p.val) ⟶ circleSlice c :=
  sliceUnit Pro (circleCover c) (circleUnit c)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The map
`H¹(j) : H¹(U∞, ℤ/p) ⟶ H¹(U∞, 𝒪̂^♭)`. -/
@[expose] def circleUnitH (y : circleCohomology c p.val 1) : Sheaf.H.{2} (circleSlice c) 1 :=
  Sheaf.H.map.{2} (circleSliceUnit c) 1 y

/-- The sections over `U∞` of the cokernel `M` of `j`, as maps from the constant sheaf `ℤ` on the
slice over `U∞`. -/
@[expose] def CircleQuotient : Type 1 :=
  (constantSheaf ((Pro).over (circleCover c)) AddCommGrpCat.{1}).obj ℤ₁ ⟶
    cokernel (circleSliceUnit c)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The connecting map
`δ : M(U∞) ⟶ H¹(U∞, ℤ/p)` of the sequence `0 ⟶ ℤ/p ⟶ G ⟶ M ⟶ 0`. -/
@[expose] def circleBoundary (m : CircleQuotient c) : circleCohomology c p.val 1 :=
  boundary (slice_shortExact Pro (circleCover c) (circleUnit c)) m

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The section `i(m)` of `𝒪̂^♭`
over `U∞`. -/
@[expose] def circleSymbol (m : CircleQuotient c) :
    (circleRational c).obj.obj (op (circleCover c)) :=
  symbol Pro (circleCover c) (circleUnit c) (circlePhi c) (circleUnit_phi c) m

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The lift of a class.** A
class in `H¹(U∞, ℤ/p)` which is killed by `H¹(j)` is the boundary of a section of `M`. -/
theorem circle_exists_lift (y : circleCohomology c p.val 1) (hy : circleUnitH c y = 0) :
    ∃ m : CircleQuotient c, circleBoundary c m = y :=
  exists_lift Pro (circleCover c) (circleUnit c) y hy

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. Let `m` be a section of `M`
over `U∞` and `f : U ⟶ U∞`. The restriction of the boundary of `m` to the slice over `U` vanishes
exactly if the restriction of `i(m)` to `U` is of the form `s ^ p - s`. -/
theorem circle_restrict_iff (m : CircleQuotient c)
    {U : ProEtale.AnalyticProEtale (Test.space Dc) (test_noetherian Dc)} (f : U ⟶ circleCover c) :
    restrictOver.{2} Pro f 1 (Zm p.val) (circleBoundary c m) = 0 ↔
      ∃ s : (circleRational c).obj.obj (op U),
        s ^ p.val - s = ((circleRational c).obj.map f.op).hom (circleSymbol c m) :=
  restrictOver_boundary_iff Pro (circleCover c) (circleUnit c) (circlePhi c) (circleUnit_phi c)
    (circle_kernel c) m f

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The boundary vanishes on the
explicit cover.** Let `i(m) = a + (x ^ p - x)` with `a` in the tilt of `B∞`, and let
`e : B∞ ⊗[Bₘ] B₀ ≃ Untilt P a`. The restriction of `i(m)` to the explicit cover given by `B₀` is
`s ^ p - s`, where `s` is the sum of the analytic root of `a` and the restriction of `x`. So the
restriction of the boundary of `m` to this cover vanishes. -/
theorem circle_boundary_killed {P : Pair T} {a : uniformTilt p.val T} {n : ℕ}
    {B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj n)} (e : UntiltModel c P a B₀)
    (m : CircleQuotient c) (x : (circleRational c).obj.obj (op (circleCover c)))
    (h : circleSymbol c m = circleSection c a + (x ^ p.val - x)) :
    restrictOver.{2} Pro (circleTorsorMap c B₀) 1 (Zm p.val) (circleBoundary c m) = 0 :=
  (circle_restrict_iff c m (circleTorsorMap c B₀)).mpr
    ⟨_, powSub_root p.val (circleRational_prime c (op (circleTorsorCover c B₀)))
      ((circleRational c).obj.map (circleTorsorMap c B₀).op).hom
      (torsorSection_root c e) h⟩

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **Boundaries in the image of
`α∞`.** If `i(m) = a + (x ^ p - x)` with `a` in the tilt of `B∞` and `x` a section of `𝒪̂^♭` over
`U∞`, the boundary of `m` is in the image of `α∞`. -/
theorem circleAlpha_of_boundary (m : CircleQuotient c) (a : uniformTilt p.val T)
    (x : (circleRational c).obj.obj (op (circleCover c)))
    (h : circleSymbol c m = circleSection c a + (x ^ p.val - x)) :
    circleBoundary c m ∈ Set.range (circleAlpha c p.val 1) := by
  obtain ⟨n, B₀, e, -, -, -, hi, -, -⟩ := circle_analytic_root c (circlePair c) a
  exact hi _ (circle_boundary_killed c e m x h)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. A class `y` in `H¹(U∞, ℤ/p)`
is in the image of `α∞` if it is killed by `H¹(j)` and the sections `i(m)`, for the lifts `m` of
`y`, are of the form `a + (x ^ p - x)`. -/
theorem circleAlpha_of_unit_killed (y : circleCohomology c p.val 1) (hy : circleUnitH c y = 0)
    (h : ∀ m : CircleQuotient c, circleBoundary c m = y →
      ∃ (a : uniformTilt p.val T) (x : (circleRational c).obj.obj (op (circleCover c))),
        circleSymbol c m = circleSection c a + (x ^ p.val - x)) :
    y ∈ Set.range (circleAlpha c p.val 1) := by
  obtain ⟨m, rfl⟩ := circle_exists_lift c y hy
  obtain ⟨a, x, hx⟩ := h m rfl
  exact circleAlpha_of_boundary c m a x hx

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **Surjectivity of `α∞` in
degree one from two geometric statements.** The first hypothesis is that `H¹(j)` is zero on
`H¹(U∞, ℤ/p)`. The second is that the tilt of `B∞` maps onto the sections of `𝒪̂^♭` over `U∞` modulo
the sections `x ^ p - x`. -/
theorem circleAlpha_one_surjective (h₁ : ∀ y : circleCohomology c p.val 1, circleUnitH c y = 0)
    (h₂ : ∀ z : (circleRational c).obj.obj (op (circleCover c)),
      ∃ (a : uniformTilt p.val T) (x : (circleRational c).obj.obj (op (circleCover c))),
        z = circleSection c a + (x ^ p.val - x)) :
    Function.Surjective (circleAlpha c p.val 1) := fun y ↦
  circleAlpha_of_unit_killed c y (h₁ y) fun m _ ↦ h₂ (circleSymbol c m)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The case in which
`H¹(U∞, 𝒪̂^♭)` is zero. -/
theorem circleAlpha_one_surjective_of_vanishing (h₁ : Subsingleton (Sheaf.H.{2} (circleSlice c) 1))
    (h₂ : ∀ z : (circleRational c).obj.obj (op (circleCover c)),
      ∃ (a : uniformTilt p.val T) (x : (circleRational c).obj.obj (op (circleCover c))),
        z = circleSection c a + (x ^ p.val - x)) :
    Function.Surjective (circleAlpha c p.val 1) :=
  circleAlpha_one_surjective c (fun _ ↦ h₁.elim _ _) h₂

end Cover
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
