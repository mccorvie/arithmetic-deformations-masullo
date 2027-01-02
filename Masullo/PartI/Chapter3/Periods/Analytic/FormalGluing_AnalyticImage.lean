module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticImage_Tower
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCover

/-!
# The image of the comparison map of the perfectoid circle in degree one

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. Let `Bₘ` be the levels of the
Kummer tower of the circle, `B∞ = circleLimit c` and `U∞ = circleCover c`. Let
`α∞ : H¹(Spec B∞, ℤ/r) → H¹(U∞, ℤ/r)` be the map `circleAlpha c r 1`.

* `circleAlpha_of_vanishing`: a class on `U∞` which vanishes on the explicit cover given by a finite
  étale faithfully flat algebra `B` over a level `Bₘ` is in the image of `α∞`.
* `circleAlpha_of_torsor_vanishing`: the case of the cover given by a finite étale `ℤ/p`-torsor
  algebra `B₀`, and `circleAlpha_of_torsor_killed`, the same with `KilledAt`.
* `circleAlpha_one_range`: with coefficients `ℤ/p` the image of `α∞` consists of the classes which
  vanish on the explicit cover given by some `B₀`.
* `circle_untilt_image`: for every `a` in the tilt there is one `B₀` which gives the Artin–Schreier
  untilt of `a`, and such that all classes which vanish on the cover given by this `B₀` are in the
  image of `α∞`.

The hypothesis is always that the given class on `U∞` vanishes on the cover. That every class of
`H¹(U∞, ℤ/p)` vanishes on such a cover is not proved here, so surjectivity of `α∞` is not claimed.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticImage
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid
open AlgebraicGeometry (Spec)
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.KummerTorus
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Complete.BettiLattices.ProperBeta
open Stacks.EtaleCohomology Stacks.Cohomology.Torsors
open KummerCircle TorsorDescent ArtinSchreier AnalyticCover
open scoped TensorProduct NormedField Valued
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] KummerTorus.nonunit cycloGeometry

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "Dc" => fibreTest c circleRing
local notation "Pro" => ProEtale.analyticTopology (Test.space Dc) (test_noetherian Dc)
local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **Classes which vanish on an
explicit cover are in the image of `α∞`.** Let `B` be a finite étale faithfully flat algebra over a
level `Bₘ`. A class in `H¹(U∞, ℤ/r)` whose restriction to the explicit cover given by `B` vanishes
is in the image of `α∞`. -/
theorem circleAlpha_of_vanishing (m : ℕ) (B : Type) [CommRing B]
    [Algebra ((circleTower c).level m) B] [Module.Finite ((circleTower c).level m) B]
    [Algebra.Etale ((circleTower c).level m) B] [Module.FaithfullyFlat ((circleTower c).level m) B]
    (r : ℕ) [NeZero r] (y : circleCohomology c r 1)
    (hy : restrictOver.{2} Pro (coverMap (circleTower c) m B) 1 (Zm r) y = 0) :
    ∃ x, circleAlpha c r 1 x = y := by
  have : Finite (Zm r) := inferInstanceAs (Finite (ULift (ZMod r)))
  obtain ⟨k, x, hx⟩ := levelToPro_of_vanishing (circleTower c) m B
    (fibreTest_uniformizer c circleRing) (Zm r) y hy
  exact ⟨_, (circleAlpha_level c r 1 (m + k) x).trans hx⟩

section Torsor
variable {m : ℕ} (B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj m))

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The criterion for the
cover given by a torsor algebra.** Let `B₀` be a finite étale `ℤ/p`-torsor algebra over a level
`Bₘ`. A class in `H¹(U∞, ℤ/p)` whose restriction to the explicit cover given by `B₀` vanishes is in
the image of `α∞`. -/
theorem circleAlpha_of_torsor_vanishing (y : circleCohomology c p.val 1)
    (hy : restrictOver.{2} Pro (circleTorsorMap c B₀) 1 (Zm p.val) y = 0) :
    ∃ x, circleAlpha c p.val 1 x = y :=
  circleAlpha_of_vanishing c m (circleAlgebra c B₀).carrier p.val y hy

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The same criterion for a
class which is killed at the explicit cover, as an object of the slice over `U∞`. -/
theorem circleAlpha_of_torsor_killed (y : circleCohomology c p.val 1)
    (hy : KilledAt (J := (Pro).over (circleCover c)) y (Over.mk (circleTorsorMap c B₀))) :
    ∃ x, circleAlpha c p.val 1 x = y :=
  circleAlpha_of_torsor_vanishing c B₀ y ((killedAt_iff_restrictOver Pro _ y).mp hy)

end Torsor

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The image of `α∞` in
degree one.** A class in `H¹(U∞, ℤ/p)` is in the image of `α∞` exactly if it vanishes on the
explicit cover given by some finite étale `ℤ/p`-torsor algebra over some level `Bₘ`. -/
theorem circleAlpha_one_range (y : circleCohomology c p.val 1) :
    (∃ x, circleAlpha c p.val 1 x = y) ↔
      ∃ (m : ℕ) (B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj m)),
        restrictOver.{2} Pro (circleTorsorMap c B₀) 1 (Zm p.val) y = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨T, rfl⟩ : ∃ T, circleTorsorClass c T = x := by
      obtain ⟨t, ht⟩ := (torsorIsoClassesEquivH1.{2} _).surjective x
      obtain ⟨T, rfl⟩ := Quotient.exists_rep t
      exact ⟨T, ht⟩
    obtain ⟨m, B₀, -, -, h⟩ := circle_torsor_cover c T
    exact ⟨m, B₀, h⟩
  · rintro ⟨m, B₀, h⟩
    exact circleAlpha_of_torsor_vanishing c B₀ y h

section Untilt
variable (P : Pair (TorusRing c 1)) (a : uniformTilt p.val (TorusRing c 1))

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The criterion for the
cover which splits the Artin–Schreier untilt.** Let `a` be any element of the tilt of the perfectoid
circle. There are a level `Bₘ` and a finite étale `ℤ/p`-torsor algebra `B₀` over it with the
following properties.
* `Untilt P a` is isomorphic to `B∞ ⊗[Bₘ] B₀`, linearly over `B∞`, and the action of `j` on `B₀`
  corresponds to `σ_j`.
* The explicit cover given by `B₀` is a covering of `U∞` in the pro-étale topology.
* `α∞` of the class of the torsor of `Untilt P a` vanishes on this cover.
* Every class in `H¹(U∞, ℤ/p)` which vanishes on this cover is in the image of `α∞`. -/
theorem circle_untilt_image :
    ∃ (m : ℕ) (B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj m)),
      (letI : Algebra ((circleRings c).obj m) (TorusRing c 1) := (circleLevelMap c m).toAlgebra
      ∃ e : TorusRing c 1 ⊗[(circleRings c).obj m] B₀.carrier ≃ₐ[TorusRing c 1] Untilt P a,
        ∀ (j : ZMod p.val) (x : TorusRing c 1) (b : B₀.carrier),
          e (x ⊗ₜ (Multiplicative.ofAdd j • b)) = Untilt.sigma P a j (e (x ⊗ₜ b))) ∧
      Sieve.generate (Presieve.singleton (circleTorsorMap c B₀)) ∈ Pro (circleCover c) ∧
      restrictOver.{2} Pro (circleTorsorMap c B₀) 1 (Zm p.val)
        (circleAlpha c p.val 1 (circleTorsorClass c (circleUntiltTorsor c P a))) = 0 ∧
      ∀ y : circleCohomology c p.val 1,
        restrictOver.{2} Pro (circleTorsorMap c B₀) 1 (Zm p.val) y = 0 →
          ∃ x, circleAlpha c p.val 1 x = y := by
  obtain ⟨m, B₀, he, -, hc, h⟩ := circle_untilt_cover c P a
  exact ⟨m, B₀, he, hc, h, circleAlpha_of_torsor_vanishing c B₀⟩

end Untilt
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticImage
