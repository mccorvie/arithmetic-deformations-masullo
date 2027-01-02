module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCover_Class
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCover_Torsor
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_TorsorDescent

/-!
# The explicit pro-étale cover of the perfectoid circle which splits an étale torsor

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3; BMS Theorem 5.7; BS §9. Let
`Bₘ` be the levels of the Kummer tower of the circle, `B∞ = circleLimit c`, and let
`U∞ = circleCover c` be the limit of the adic spaces of the `Bₘ` on the pro-étale site.

* `circle_cover_isPullback`, `circle_cover_mem`: for every finite étale faithfully flat algebra `B`
  over a level `Bₘ`, the limit of the étale spaces of the rings `B_{m+k} ⊗[Bₘ] B` is the base change
  to `U∞` of the étale space of `B`, and it is a covering of `U∞` in `ProEtale.analyticTopology`.
* `circleAlpha_cover`, `circleAlpha_cover_eq_zero`: the restriction of `circleAlpha` to this cover,
  on classes of `Spec Bₘ`. It vanishes for the classes which vanish on `Spec B`.
* `circleTorsorCover`: the cover given by a finite étale `ℤ/p`-torsor algebra `B₀` over `Bₘ`, with
  the action of `ℤ/p` (`circleTorsorAut`), its self-intersection (`circleTorsor_self_isPullback`,
  `circleTorsor_copies_isPullback`), and the vanishing of the class of `B₀`
  (`circleTorsor_vanishing`).
* `circle_descent_cover`: if a torsor `T` over `Spec B∞` is the pullback of the torsor of `B₀`, then
  `circleAlpha` of the class of `T` vanishes on the cover given by the same `B₀`.
* `circle_untilt_cover`: the case of the Artin–Schreier untilt `Untilt P a`, for every `a`.

The results are about one given cover. Surjectivity of `circleAlpha` in degree one is not proved
here, and `U∞` and its covers are not described as adic spectra of completed rings.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid
open AlgebraicGeometry (Spec)
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.KummerTorus
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Complete.BettiLattices.ProperBeta
open Stacks.EtaleCohomology Stacks.Cohomology.Torsors
open KummerCircle TorsorDescent ArtinSchreier
open scoped TensorProduct NormedField Valued
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] KummerTorus.nonunit cycloGeometry

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "Dc" => fibreTest c circleRing
local notation "An" => AnalyticEtale.topology (Test.space Dc)
local notation "Pro" => ProEtale.analyticTopology (Test.space Dc) (test_noetherian Dc)
local notation "νc" => ν_X (Test.space Dc) (test_noetherian Dc)
local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))

section Cover
variable (m : ℕ) (B : Type) [CommRing B] [Algebra ((circleTower c).level m) B]
  [Module.Finite ((circleTower c).level m) B] [Algebra.Etale ((circleTower c).level m) B]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **The explicit cover of the
perfectoid circle is a pullback.** The limit of the étale spaces of the rings `B_{m+k} ⊗[Bₘ] B` is
the fibre product of `U∞` and the étale space of `B` over the étale space of `Bₘ`, along the
projection of `U∞` to the stage `m`. -/
theorem circle_cover_isPullback :
    IsPullback (Z := (νc).obj ((circleTower c).model m).etaleSpace)
      (coverMap (circleTower c) m B : _ ⟶ circleCover c) (coverToBase (circleTower c) m B)
      (stageLeg (circleTower c) m) ((νc).map (baseCover (circleTower c) m B)) :=
  cover_isPullback (circleTower c) m B

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **The explicit cover of the
perfectoid circle is a covering** in the pro-étale topology, for every finite étale faithfully flat
algebra `B` over a level `Bₘ`. -/
theorem circle_cover_mem [Module.FaithfullyFlat ((circleTower c).level m) B] :
    Sieve.generate (Presieve.singleton (coverMap (circleTower c) m B)) ∈ Pro (circleCover c) :=
  cover_mem (circleTower c) m B

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **The restriction of `α∞` to the
explicit cover.** For a class `x` on `Spec Bₘ`, the restriction of `α∞(x)` to the cover is the image
of the restriction of `x` to `Spec B` under the comparison map of the étale space of `B`, followed
by the pullback along the projection of the cover to that space. -/
theorem circleAlpha_cover (r : ℕ) [NeZero r] (n : ℕ)
    (x : (affineEtale r n).obj ((circleRings c).obj m)) :
    letI := AnalyticEtale.finiteLimits (test_noetherian Dc)
    restrictOver.{2} Pro (coverMap (circleTower c) m B) n (Zm r)
        (circleAlpha c r n ((affineEtale r n).map ((circleCocone c).ι.app m) x)) =
      pullOver An Pro νc (coverToBase (circleTower c) m B) n (Zm r)
        (levelMap Dc (spaceModel Dc (BaseRing (circleTower c) m B))
          (fibreTest_uniformizer c circleRing) n (Zm r)
          ((IntegralEtale.finiteEtaleMap (sp (baseMap (circleTower c) m B).toRingHom) n).app
            (Zm r) x)) :=
  (congrArg (restrictOver.{2} Pro (coverMap (circleTower c) m B) n (Zm r))
    (circleAlpha_level c r n m x)).trans
    (cover_levelToPro (circleTower c) m B (fibreTest_uniformizer c circleRing) n (Zm r) x)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **Vanishing on the explicit
cover.** If a class `x` on `Spec Bₘ` vanishes on `Spec B`, the class `α∞(x)` vanishes on the
explicit cover given by `B`. -/
theorem circleAlpha_cover_eq_zero (r : ℕ) [NeZero r] (n : ℕ)
    (x : (affineEtale r n).obj ((circleRings c).obj m))
    (hx : (IntegralEtale.finiteEtaleMap (sp (algebraMap ((circleTower c).level m) B)) n).app
      (Zm r) x = 0) :
    restrictOver.{2} Pro (coverMap (circleTower c) m B) n (Zm r)
      (circleAlpha c r n ((affineEtale r n).map ((circleCocone c).ι.app m) x)) = 0 :=
  (congrArg (restrictOver.{2} Pro (coverMap (circleTower c) m B) n (Zm r))
    (circleAlpha_level c r n m x)).trans
    (cover_levelToPro_eq_zero (circleTower c) m B (fibreTest_uniformizer c circleRing) n (Zm r) x
      hx)

end Cover

/-- A finite étale torsor algebra is finite over its base. -/
instance torsorAlgebra_finite {G : Type} [AddCommGroup G] [Finite G] {A : Type} [CommRing A]
    (B : TorsorAlgebra G A) : Module.Finite A B.carrier := B.torsor.finite

/-- A finite étale torsor algebra is faithfully flat over its base. -/
instance torsorAlgebra_faithfullyFlat {G : Type} [AddCommGroup G] [Finite G] {A : Type} [CommRing A]
    (B : TorsorAlgebra G A) : Module.FaithfullyFlat A B.carrier := B.torsor.faithfullyFlat

section Torsor
variable {m : ℕ} (B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj m))

/-- A torsor algebra over `Bₘ`, as an algebra over the level `m` of the tower. -/
@[expose] def circleAlgebra : TorsorAlgebra (ZMod p.val) ((circleTower c).level m) := B₀

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The explicit cover of the
perfectoid circle given by a finite étale `ℤ/p`-torsor algebra `B₀` over `Bₘ`: the limit of the
étale spaces of the rings `B_{m+k} ⊗[Bₘ] B₀`. -/
@[expose] def circleTorsorCover :
    AnalyticProEtale (Test.space Dc) (test_noetherian Dc) :=
  coverObject (circleTower c) m (circleAlgebra c B₀).carrier

/-- The projection of the explicit cover to the perfectoid circle. -/
@[expose] def circleTorsorMap : circleTorsorCover c B₀ ⟶ circleCover c :=
  coverMap (circleTower c) m (circleAlgebra c B₀).carrier

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The explicit cover given by a
torsor algebra is a covering in the pro-étale topology. -/
theorem circleTorsor_mem :
    Sieve.generate (Presieve.singleton (circleTorsorMap c B₀)) ∈ Pro (circleCover c) :=
  circle_cover_mem c m (circleAlgebra c B₀).carrier

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The explicit cover given by a torsor algebra is
the base change to `U∞` of the étale space of `B₀` over that of `Bₘ`. -/
theorem circleTorsor_isPullback :
    IsPullback (Z := (νc).obj ((circleTower c).model m).etaleSpace)
      (circleTorsorMap c B₀) (coverToBase (circleTower c) m (circleAlgebra c B₀).carrier)
      (stageLeg (circleTower c) m)
      ((νc).map (baseCover (circleTower c) m (circleAlgebra c B₀).carrier)) :=
  circle_cover_isPullback c m (circleAlgebra c B₀).carrier

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The action of `ℤ/p` on the
explicit cover, by automorphisms over the perfectoid circle. -/
@[expose] def circleTorsorAut :
    Multiplicative (ZMod p.val) →* Aut (Over.mk (circleTorsorMap c B₀)) :=
  coverAut (circleTower c) m (circleAlgebra c B₀).carrier

/-- On the ring `B_{m+k} ⊗[Bₘ] B₀` of the level `k` the element `j` acts by `x ⊗ b ↦ x ⊗ j • b`. -/
theorem circleTorsorAut_leg (j : Multiplicative (ZMod p.val)) (k : ℕ) :
    (circleTorsorAut c B₀ j).asIso.hom.left ≫
        coverLeg (circleTower c) m (circleAlgebra c B₀).carrier k =
      coverLeg (circleTower c) m (circleAlgebra c B₀).carrier k ≫
        (νc).map (algebraArrow Dc (coverHom (circleTower c) m (MulSemiringAction.toAlgHom
          ((circleTower c).level m) (circleAlgebra c B₀).carrier j) k)) :=
  coverAction_leg (circleTower c) m _ j k

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The self-intersection of the
explicit cover, given by the rings `B_{m+k} ⊗[Bₘ] (B₀ ⊗[Bₘ] B₀)`, with its two projections, is the
fibre product of the cover with itself over the perfectoid circle. -/
theorem circleTorsor_self_isPullback :
    IsPullback (selfFst (circleTower c) m (circleAlgebra c B₀).carrier)
      (selfSnd (circleTower c) m (circleAlgebra c B₀).carrier) (circleTorsorMap c B₀)
      (circleTorsorMap c B₀) :=
  selfIntersection_isPullback (circleTower c) m _

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The self-intersection of the
explicit cover in terms of the `ℤ/p`-indexed copies of `B₀`. The first projection is given by
`b ↦ (j ↦ b)` and the second by `b ↦ (j ↦ j • b)`. The isomorphism with the previous description is
`selfCopies`. -/
theorem circleTorsor_copies_isPullback :
    IsPullback
      (coverChange (circleTower c) m (constantHom (circleTower c) m (circleAlgebra c B₀).carrier
        (Multiplicative (ZMod p.val))))
      (coverChange (circleTower c) m (orbitHom (circleTower c) m (circleAlgebra c B₀).carrier
        (Multiplicative (ZMod p.val)))) (circleTorsorMap c B₀) (circleTorsorMap c B₀) :=
  copies_isPullback (circleTower c) m _ _

/-- The class in `H¹(Spec Bₘ, ℤ/p)` of the étale torsor of a torsor algebra over `Bₘ`. -/
@[expose] def circleLevelClass : (affineEtale p.val 1).obj ((circleRings c).obj m) :=
  torsorIsoClassesEquivH1.{2} _ (isoClass B₀.etaleTorsor)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **The class of a torsor
vanishes on its own cover.** The image under `α∞` of the class of the torsor of `B₀` vanishes on the
explicit cover given by `B₀`. -/
theorem circleTorsor_vanishing :
    restrictOver.{2} Pro (circleTorsorMap c B₀) 1 (Zm p.val)
      (circleAlpha c p.val 1 ((affineEtale p.val 1).map ((circleCocone c).ι.app m)
        (circleLevelClass c B₀))) = 0 :=
  circleAlpha_cover_eq_zero c m (circleAlgebra c B₀).carrier p.val 1 _
    (torsor_class_trivial (A := (circleRings c).obj m) B₀)

/-- The class in `H¹(Spec B∞, ℤ/p)` of a torsor over `Spec B∞`. -/
@[expose] def circleTorsorClass
    (T : EtaleTorsor (Spec (circleLimit c)) (coefficients (ZMod p.val))) :
    (affineEtale p.val 1).obj (circleLimit c) :=
  torsorIsoClassesEquivH1.{2} _ (isoClass T)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **The cover given by a descent
of a torsor.** Let `T` be a `ℤ/p`-torsor over `Spec B∞` which is the pullback of the torsor of the
algebra `B₀` over `Bₘ`. Then `α∞` of the class of `T` vanishes on the explicit cover given by the
same `B₀`. -/
theorem circle_descent_cover {T : EtaleTorsor (Spec (circleLimit c)) (coefficients (ZMod p.val))}
    (α : Pullback (Spec.map ((circleCocone c).ι.app m)) B₀.etaleTorsor T) :
    restrictOver.{2} Pro (circleTorsorMap c B₀) 1 (Zm p.val)
      (circleAlpha c p.val 1 (circleTorsorClass c T)) = 0 :=
  (congrArg (fun y ↦ restrictOver.{2} Pro (circleTorsorMap c B₀) 1 (Zm p.val)
    (circleAlpha c p.val 1 y)) (affineEtale_class _ _ _ α)).symm.trans (circleTorsor_vanishing c B₀)

end Torsor

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Every `ℤ/p`-torsor over `Spec
B∞` is the pullback of the torsor of an algebra `B₀` over some level `Bₘ`, and `α∞` of its class
vanishes on the explicit covering given by the same `B₀`. -/
theorem circle_torsor_cover
    (T : EtaleTorsor (Spec (circleLimit c)) (coefficients (ZMod p.val))) :
    ∃ (m : ℕ) (B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj m)),
      Nonempty (Pullback (Spec.map ((circleCocone c).ι.app m)) B₀.etaleTorsor T) ∧
      Sieve.generate (Presieve.singleton (circleTorsorMap c B₀)) ∈ Pro (circleCover c) ∧
      restrictOver.{2} Pro (circleTorsorMap c B₀) 1 (Zm p.val)
        (circleAlpha c p.val 1 (circleTorsorClass c T)) = 0 := by
  obtain ⟨m, B₀, ⟨α⟩, -⟩ := circle_torsor_descent c T
  exact ⟨m, B₀, ⟨α⟩, circleTorsor_mem c B₀, circle_descent_cover c B₀ α⟩

section Untilt
variable (P : Pair (TorusRing c 1)) (a : uniformTilt p.val (TorusRing c 1))

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The étale torsor of the
Artin–Schreier untilt of `a`, over the ring `B∞` of the perfectoid circle. The rings `TorusRing c 1`
and `circleLimit c` are the same (`circleRingEquiv`). -/
@[expose] def circleUntiltTorsor : EtaleTorsor (Spec (circleLimit c)) (coefficients (ZMod p.val)) :=
  let T : EtaleTorsor (Spec (CommRingCat.of (TorusRing c 1))) (coefficients (ZMod p.val)) :=
    untiltTorsor P a
  T

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The cover which splits the
Artin–Schreier untilt.** Let `a` be any element of the tilt of the perfectoid circle. There are a
level `Bₘ` and a finite étale `ℤ/p`-torsor algebra `B₀` over it with the following properties.
* `Untilt P a` is isomorphic to `B∞ ⊗[Bₘ] B₀`, linearly over `B∞`, and the action of `j` on `B₀`
  corresponds to `σ_j`.
* The étale torsor of `Untilt P a` is the pullback of that of `B₀`.
* The explicit object with levels the étale spaces of `B_{m+k} ⊗[Bₘ] B₀` is a covering of `U∞` in
  the pro-étale topology.
* The image under `α∞` of the class of the torsor of `Untilt P a` vanishes on this covering. -/
theorem circle_untilt_cover :
    ∃ (m : ℕ) (B₀ : TorsorAlgebra (ZMod p.val) ((circleRings c).obj m)),
      (letI : Algebra ((circleRings c).obj m) (TorusRing c 1) := (circleLevelMap c m).toAlgebra
      ∃ e : TorusRing c 1 ⊗[(circleRings c).obj m] B₀.carrier ≃ₐ[TorusRing c 1] Untilt P a,
        ∀ (j : ZMod p.val) (x : TorusRing c 1) (b : B₀.carrier),
          e (x ⊗ₜ (Multiplicative.ofAdd j • b)) = Untilt.sigma P a j (e (x ⊗ₜ b))) ∧
      Nonempty (Pullback (Spec.map ((circleCocone c).ι.app m)) B₀.etaleTorsor
        (circleUntiltTorsor c P a)) ∧
      Sieve.generate (Presieve.singleton (circleTorsorMap c B₀)) ∈ Pro (circleCover c) ∧
      restrictOver.{2} Pro (circleTorsorMap c B₀) 1 (Zm p.val)
        (circleAlpha c p.val 1 (circleTorsorClass c (circleUntiltTorsor c P a))) = 0 := by
  obtain ⟨m, B₀, ⟨α⟩, h⟩ := circle_torsor_descent c (circleUntiltTorsor c P a)
  let B : TorsorAlgebra (ZMod p.val) (TorusRing c 1) := untiltAlgebra P a
  obtain ⟨i⟩ := TorsorAlgebra.nonempty_iso (B := B₀.baseChange ((circleCocone c).ι.app m)) (C := B)
    (isIsomorphic_of_class_eq (class_eq_of_isIsomorphic h).symm)
  obtain ⟨e, he⟩ := TorsorAlgebra.exists_tensor_equiv i
  exact ⟨m, B₀, ⟨e, fun j x b ↦ he (Multiplicative.ofAdd j) x b⟩, ⟨α⟩, circleTorsor_mem c B₀,
    circle_descent_cover c B₀ α⟩

end Untilt
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
