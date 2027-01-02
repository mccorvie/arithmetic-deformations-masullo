module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCircleIso
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCircleIso_Galois

/-!
# The comparison isomorphism for the analytic circle

Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS §5; Sch1 §3 and Theorem 9.3. The comparison isomorphism
for the perfectoid Kummer cover `U∞` of the circle descends to all levels of the Kummer tower and to the circle.

* `circleLevel_bijective`: for every level `m` and every degree `n` the comparison map
  `H^n(Spec Bₘ, ℤ/r) ⟶ H^n(Vₘ, ℤ/r)` is bijective, if `α∞` is an isomorphism in all degrees.
* `affinoidMap_bijective_of_level`: a statement on the level zero gives the statement on the affinoid itself.
* `circleFibre_isIso`: the comparison map of the circle is an isomorphism in every degree, under the same hypothesis.
* `circleFibre_isIso_of_obligation`, `circleFibre_isIso_of_tiltedCech`, `circleFibre_isIso_of_fixedCech`: with
  coefficients `ℤ/p` the only hypothesis is `PerfectoidCechObligation`.

Scope: the circle is the affinoid circle `|T| = 1`, and the algebraic side is the spectrum of its ring `C⟨T^{±1}⟩`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.KummerTorus
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison (affineGenericScalars)
open KummerCircle AnalyticASRoot AnalyticCoker AnalyticHigherVanishing AnalyticSurjection
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport
open scoped NormedField Valued
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))

section Affinoid
variable (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] {S : Type} [CommRing S] [Algebra D.R S]
  [Algebra.Etale D.R S] (M : FiniteModel D S)

local notation "An" => AnalyticEtale.topology D.space
local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

/-- The étale space of the trivial algebra is the affinoid itself. -/
private theorem space_terminal (h : Function.Bijective (algebraMap D.R S)) : Nonempty (IsTerminal M.etaleSpace) := by
  let e := RingEquiv.ofBijective (algebraMap D.R S) h
  have he : e.symm.toRingHom.comp (algebraMap D.R S) = ρ(𝟙 D.space) := by
    rw [Test.pull_id]
    exact RingHom.ext fun x ↦ e.symm_apply_apply x
  obtain ⟨g, hg, _⟩ := M.lift (𝟙 D.space) e.symm.toRingHom he
  let f : CommRingCat.of D.R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap D.R S)
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr h
  have hu {X : Over (Spec (CommRingCat.of D.R))} (x y : X ⟶ Over.mk (Spec.map f)) : x = y :=
    Over.OverMorphism.ext ((cancel_mono (Spec.map f)).mp ((Over.w x).trans (Over.w y).symm))
  have hs {W : AnalyticEtale D.space} (a b : W ⟶ M.etaleSpace) : a = b := M.model.ext (hu _ _)
  let hB := AnalyticEtale.baseIsTerminal (test_noetherian D)
  let i : AnalyticEtale.base (test_noetherian D) ⟶ M.etaleSpace := AnalyticEtale.homMk g hg
  exact ⟨hB.ofIso ⟨i, hB.from _, hB.hom_ext _ _, hs _ _⟩⟩

/-- Restriction of cohomology to the slice over a terminal object is bijective. -/
private theorem restrict_terminal {V : AnalyticEtale D.space} (hV : IsTerminal V) (n : ℕ) (A : Ab₁) :
    Function.Bijective (restrictH.{2} ((An).over V) An (Over.forget V) n A) :=
  restrictH_bijective.{2} ((An).over V) An (Over.forget V) (Over.mkIdTerminal (X := V)) hV
    (toSlice_injective An V) n A

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. If `S` is the ring of `D`, the comparison map of `D`
is bijective as soon as the comparison map over the étale space of `S` is bijective. -/
theorem affinoidMap_bijective_of_level {p : ℕ} (hp : IsPseudoUniformizer (p : D.R))
    (h : Function.Bijective (algebraMap D.R S)) (r n : ℕ)
    (hM : Function.Bijective (levelMap D M hp n (Zm r))) : Function.Bijective (affinoidMap D hp n (Zm r)) := by
  obtain ⟨hV⟩ := space_terminal D M h
  let f : CommRingCat.of D.R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap D.R S)
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr h
  have hf : Function.Bijective ((affineEtale r n).map f) :=
    ConcreteCategory.bijective_of_isIso ((affineEtale r n).map f)
  have e : restrictH.{2} ((An).over M.etaleSpace) An (Over.forget M.etaleSpace) n (Zm r) ∘ affinoidMap D hp n (Zm r) =
      levelMap D M hp n (Zm r) ∘ (affineEtale r n).map f := funext fun x ↦ by
    refine (levelMap_base D M hp n (Zm r) x).symm.trans (congrArg (levelMap D M hp n (Zm r)) ?_)
    exact (finiteEtaleMap_eq_constantPullback (Spec.map f) n _ x).trans
      (EtaleComparison.finiteEtaleMap_apply (Spec.map f) n _ x).symm
  exact (Function.Bijective.of_comp_iff' (restrict_terminal D hV n (Zm r)) _).mp (e ▸ hM.comp hf)

end Affinoid

section Circle
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension Cyclo.nonunit
  Cyclo.adic
attribute [local instance] KummerTorus.nonunit cycloGeometry

local notation "Dc" => fibreTest c circleRing
local notation "hn" => test_noetherian (fibreTest c circleRing)

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 §3 and Theorem 9.3. **Descent to the levels.** If the
comparison map `α∞` of the perfectoid circle is an isomorphism in every degree, the comparison map
`H^n(Spec Bₘ, ℤ/r) ⟶ H^n(Vₘ, ℤ/r)` is bijective for every level `m` of the Kummer tower and every degree `n`. -/
theorem circleLevel_bijective (r : ℕ) [NeZero r] (h : ∀ n, IsIso (circleAlpha c r n)) (m n : ℕ) :
    Function.Bijective
      (levelMap Dc ((circleTower c).model m) (fibreTest_uniformizer c circleRing) n (Zm r)) := by
  refine levelMap_bijective_of_tower (circleTower c) (fibreTest_uniformizer c circleRing)
    (circle_isGaloisTower c _) r (circleCocone c) (circleLimit_colimit c r) (fun n ↦ ?_) m n
  have e := circleAlpha_unique c r n (towerAlpha (circleTower c) (fibreTest_uniformizer c circleRing) r n
    (circleCocone c) (circleLimit_colimit c r n)) fun m x ↦
      towerAlpha_level (circleTower c) (fibreTest_uniformizer c circleRing) r n (circleCocone c)
        (circleLimit_colimit c r n) m x
  rw [e]
  have := h n
  exact ConcreteCategory.bijective_of_isIso (circleAlpha c r n)

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 §3 and Theorem 9.3. **Descent to the circle.** If the
comparison map `α∞` of the perfectoid circle is an isomorphism in every degree, the comparison map of the circle
`H^n(Spec C⟨T^{±1}⟩, ℤ/r) ⟶ H^n(𝕋, ℤ/r)` is an isomorphism in every degree. -/
theorem circleFibre_isIso (r : ℕ) [NeZero r] (h : ∀ n, IsIso (circleAlpha c r n)) (n : ℕ) :
    IsIso ((fibreComparison c circleRing n).app (Zm r)) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  have h₀ : Function.Bijective (algebraMap (fibreTest c circleRing).R ((circleTower c).level 0)) := by
    have e : algebraMap (fibreTest c circleRing).R ((circleTower c).level 0) = (circleBase c).toRingHom :=
      RingHom.ext fun y ↦ ConcreteCategory.congr_hom ((circleRings c).map_id 0) (circleBase c y)
    rw [e]
    exact (circleBase c).bijective
  have hD := affinoidMap_bijective_of_level Dc ((circleTower c).model 0) (fibreTest_uniformizer c circleRing) h₀ r n
    (circleLevel_bijective c r h 0 n)
  have e : ⇑((fibreComparison c circleRing n).app (Zm r)) =
      affinoidMap Dc (fibreTest_uniformizer c circleRing) n (Zm r) := funext fun x ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibreComparison_def c circleRing n) (Zm r)) x).trans
      (affinoidComparison_apply Dc _ n (Zm r) x)
  exact e ▸ hD

variable {c}

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS Lemmas 5.5 and 5.6; Sch1 §3 and Theorem 9.3. **The comparison
map of the circle with coefficients `ℤ/p` is an isomorphism in every degree**, under `PerfectoidCechObligation` for a
structure map which induces the integral scalars. -/
theorem circleFibre_isIso_of_obligation {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    (hu : geometricScalars c u = affineGenericScalars c circleRing) (h : PerfectoidCechObligation c hn u) (n : ℕ) :
    IsIso ((fibreComparison c circleRing n).app (Zm p.val)) :=
  letI : NeZero p.val := ⟨hp.out.ne_zero⟩
  circleFibre_isIso c p.val (circleAlpha_isIso_all hu h) n

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 §3 and Theorem 9.3. The comparison map of every level of the
Kummer tower with coefficients `ℤ/p` is bijective in every degree, under `PerfectoidCechObligation`. -/
theorem circleLevel_bijective_of_obligation {u : Test.space Dc ⟶ (Analytification.ground c.C).space}
    (hu : geometricScalars c u = affineGenericScalars c circleRing) (h : PerfectoidCechObligation c hn u) (m n : ℕ) :
    Function.Bijective
      (levelMap Dc ((circleTower c).model m) (fibreTest_uniformizer c circleRing) n (Zm p.val)) :=
  letI : NeZero p.val := ⟨hp.out.ne_zero⟩
  circleLevel_bijective c p.val (circleAlpha_isIso_all hu h) m n

variable (c)

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS Lemmas 5.5 and 5.6; Sch1 §3 and Theorem 9.3.
`circleFibre_isIso_of_obligation` for the structure map of the tilted Čech comparison. -/
theorem circleFibre_isIso_of_tiltedCech
    (h : PerfectoidCechObligation c hn (TiltedCech.affineGenericBase c circleRing)) (n : ℕ) :
    IsIso ((fibreComparison c circleRing n).app (Zm p.val)) :=
  letI : NeZero p.val := ⟨hp.out.ne_zero⟩
  circleFibre_isIso c p.val (circleAlpha_isIso_all_of_tiltedCech c h) n

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS Lemmas 5.5 and 5.6; Sch1 §3 and Theorem 9.3.
`circleFibre_isIso_of_obligation` for the structure map of the fixed frame Čech comparison. -/
theorem circleFibre_isIso_of_fixedCech
    (h : PerfectoidCechObligation c hn (FixedCech.affineGenericBase c circleRing)) (n : ℕ) :
    IsIso ((fibreComparison c circleRing n).app (Zm p.val)) :=
  letI : NeZero p.val := ⟨hp.out.ne_zero⟩
  circleFibre_isIso c p.val (circleAlpha_isIso_all_of_fixedCech c h) n

end Circle
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
