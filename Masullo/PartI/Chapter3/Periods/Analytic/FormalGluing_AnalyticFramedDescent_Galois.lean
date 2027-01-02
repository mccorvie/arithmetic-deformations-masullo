module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedDescent_Tower
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Levels

/-!
# The Kummer tower of a very small frame is a tower of Galois coverings

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Theorem 17.2, p. 118; Sch1 §3. Let `E` be a smooth algebra over `ℤ`
with a very small frame `F`, and let `D` be the affine generic fibre of its completed scalar extension. The finite
étale Kummer levels `Kₙ` of the frame were constructed in `EnlargedKummerExtension`. Here they are a tower of finite
étale algebras over the ring of `D`.

* `frameAlgebras`: the tower of algebras, with the structure maps `frameMap` and the transition maps `transitionK`.
* `frameLevel_torsor`: the level `n` is a finite étale torsor under the product of the groups of roots of unity of
  order `pⁿ`.
* `frame_equivariant`: the transition maps are equivariant for the maps `ζ ↦ ζ^(p^(n-m))`.
* `frameAlgebras_isGalois`: all transition maps are Galois coverings of the joined site.

Nothing is assumed about the completed chart. It can be disconnected or empty.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedDescent
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.EtaleKummerTower
open Masullo.Foundations.PrismaticSite.EnlargedKummer
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison
open AnalyticCircleIso
open scoped KummerTorus NormedField Valued
open KummerTorus (stage transition localMap localMap_apply finiteAction awayAction awayAction_apply)
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension Cyclo.nonunit
  Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]

section Twists
variable {A : Type} [CommRing A] [IsAdicComplete (Ideal.span {(p.val : A)}) A] (b : 𝒪[c.C] →+* A) {d : ℕ}
  (U : Fin d → Aˣ)

local notation "S" n:max => Aux(q, c, b, U, n)
local notation "μ" n:max => (Fin d → rootsOfUnity (q ^ n) 𝒪[Cyclo.C c])

/-- Paper: BS Theorem 17.2, p. 118. The transition maps of the integral models are equivariant for the maps of roots
of unity `ζ ↦ ζ^(p^(n-m))`. -/
theorem finiteTwist_rootPower {m n : ℕ} (h : m ≤ n) (a : μ n) (x : S m) :
    finiteTwist c b U n a (advance c b U h x) = advance c b U h (finiteTwist c b U m (rootPower q d h a) x) := by
  suffices (finiteTwist c b U n a).toAlgHom.toRingHom.comp (advance c b U h) =
      (advance c b U h).comp (finiteTwist c b U m (rootPower q d h a)).toAlgHom.toRingHom from DFunLike.congr_fun this x
  apply (square c b U m).ext
  · intro y
    change finiteTwist c b U n _ (advance c b U h (base c b U m y)) =
      advance c b U h (finiteTwist c b U m _ (base c b U m y))
    rw [advance_base, finiteTwist_base, finiteTwist_base, advance_base]
  · intro y
    change finiteTwist c b U n _ (advance c b U h (factor c b U m y)) =
      advance c b U h (finiteTwist c b U m _ (factor c b U m y))
    rw [advance_factor, finiteTwist_factor, finiteAction_rootPower, finiteTwist_factor, advance_factor]

end Twists

variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "S" n:max => Aux(q, c, b, U, n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "μ" n:max => (Fin (VerySmallFrame.d F) → rootsOfUnity (q ^ n) 𝒪[Cyclo.C c])

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS Theorem 17.2, p. 118. The rings `Kₙ` of the Kummer tower of a very
small frame, with their transition maps. -/
@[expose] def frameRings : ℕ ⥤ CommRingCat.{0} where
  obj n := CommRingCat.of (K n)
  map f := CommRingCat.ofHom (transitionK c b U _ _ (leOfHom f))
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun x ↦ (directed c b U).map_self x)
  map_comp f g := CommRingCat.hom_ext (RingHom.ext fun x ↦
    ((directed c b U).map_map (leOfHom f) (leOfHom g) x).symm)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. The Kummer tower of a very small frame, as a tower of finite
étale algebras over the ring of the affine generic fibre. -/
@[expose] def frameAlgebras : AlgebraTower (fibreTest c E) where
  ring := frameRings c F
  base := frameMap c F 0
  finite n := (frameMap_transition c F n.zero_le).symm ▸ (frameMap_finiteEtale c F n).1
  etale n := (frameMap_transition c F n.zero_le).symm ▸ (frameMap_finiteEtale c F n).2

theorem frameAlgebras_structureHom (n : ℕ) : (frameAlgebras c F).structureHom n = frameMap c F n :=
  frameMap_transition c F n.zero_le

theorem frameAlgebras_levelHom {m n : ℕ} (h : m ≤ n) :
    ((frameAlgebras c F).levelHom h).toRingHom = transitionK c b U m n h := rfl

/-- Paper: BS Theorem 17.2, p. 118. The action of the product of the groups of roots of unity on the level `n`. -/
@[expose, instance_reducible] def frameAction (n : ℕ) : MulSemiringAction (μ n) ((frameAlgebras c F).level n) :=
  awayAction q (K n) (finiteTwist c b U n)

/-- The inclusion of the integral model in the level `n`. -/
private def intoLevel (n : ℕ) : S n →+* (frameAlgebras c F).level n := algebraMap (S n) (K n)

private theorem level_ext (n : ℕ) {T : Type} [CommRing T] {f g : (frameAlgebras c F).level n →+* T}
    (h : ∀ a, f (intoLevel c F n a) = g (intoLevel c F n a)) : f = g :=
  generic_ext q h

private theorem action_of (n : ℕ) (g : μ n) (a : S n) :
    letI := frameAction c F n
    g • intoLevel c F n a = intoLevel c F n (finiteTwist c b U n g a) :=
  awayAction_apply q (K n) (finiteTwist c b U n) g a

private theorem levelHom_of {m n : ℕ} (h : m ≤ n) (a : S m) :
    (frameAlgebras c F).levelHom h (intoLevel c F m a) = intoLevel c F n (advance c b U h a) :=
  transitionK_apply c b U h a

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS Theorem 17.2, p. 118. The transition maps of the Kummer tower are
equivariant for the maps `ζ ↦ ζ^(p^(n-m))` of roots of unity. -/
theorem frame_equivariant {m n : ℕ} (h : m ≤ n) (g : μ n) (x : (frameAlgebras c F).level m) :
    letI := frameAction c F n
    letI := frameAction c F m
    g • (frameAlgebras c F).levelHom h x = (frameAlgebras c F).levelHom h (rootPower q F.d h g • x) := by
  let := frameAction c F n
  let := frameAction c F m
  have e : (MulSemiringAction.toRingHom (μ n) ((frameAlgebras c F).level n) g).comp
      ((frameAlgebras c F).levelHom h).toRingHom = ((frameAlgebras c F).levelHom h).toRingHom.comp
        (MulSemiringAction.toRingHom (μ m) ((frameAlgebras c F).level m) (rootPower q F.d h g)) := by
    refine level_ext c F m fun a ↦ ?_
    refine (congrArg (g • ·) (levelHom_of c F h a)).trans ((action_of c F n g _).trans ?_)
    refine Eq.trans ?_ ((congrArg ((frameAlgebras c F).levelHom h) (action_of c F m (rootPower q F.d h g) a)).trans
      (levelHom_of c F h _)).symm
    exact congrArg (intoLevel c F n) (finiteTwist_rootPower c b U h g a)
  exact DFunLike.congr_fun e x

/-- On the integral model the structure map of a level is the structure map of the auxiliary model. -/
theorem frameMap_of (n : ℕ) (x : Model) : frameMap c F n (algebraMap Model (GenericRing q Model) x) =
    algebraMap (S n) (K n) (base c b U n ((formalEquiv c F).symm x)) := by
  refine (DFunLike.congr_fun (LocalizedTower.genericHom_levelMap c F n) _).symm.trans ?_
  exact (LocalizedTower.genericHom_apply q (LocalizedTower.levelMap c F n) x).trans
    (congrArg (algebraMap (S n) (K n)) (LocalizedTower.levelMap_apply c F n x))

/-- The structure map of a level, on the ring in which the frame is written. -/
private theorem frameMap_ground (n : ℕ) :
    (frameMap c F n).comp (localMap q (GenericRing q A) (GenericRing q Model) (formalEquiv c F).toRingHom) =
      localMap q (GenericRing q A) (K n) (base c b U n) := by
  refine generic_ext q fun x ↦ ?_
  refine (congrArg (frameMap c F n) (localMap_apply q (GenericRing q A) (GenericRing q Model)
    (formalEquiv c F).toRingHom x)).trans ?_
  refine ((frameMap_of c F n _).trans ?_).trans (localMap_apply q (GenericRing q A) (K n) (base c b U n) x).symm
  exact congrArg (fun y ↦ algebraMap (S n) (K n) (base c b U n y)) ((formalEquiv c F).symm_apply_apply x)

private theorem fixes_base (n : ℕ) (g : μ n) (x : (fibreTest c E).R) :
    letI := frameAction c F n
    g • algebraMap (fibreTest c E).R ((frameAlgebras c F).level n) x = algebraMap _ _ x := by
  let := frameAction c F n
  have e : (MulSemiringAction.toRingHom (μ n) ((frameAlgebras c F).level n) g).comp
      ((frameAlgebras c F).structureHom n) = (frameAlgebras c F).structureHom n := by
    rw [frameAlgebras_structureHom]
    refine generic_ext q (B := Model) fun x ↦ ?_
    refine (congrArg (fun y : (frameAlgebras c F).level n ↦ g • y) (frameMap_of c F n x)).trans
      ((action_of c F n g _).trans ?_)
    exact (congrArg (intoLevel c F n) (finiteTwist_base c b U n g _)).trans (frameMap_of c F n x).symm
  exact DFunLike.congr_fun e x

/-- The roots of unity act on the level `n` by automorphisms over the ring of the affine generic fibre. -/
theorem frameAction_comm (n : ℕ) :
    letI := frameAction c F n
    SMulCommClass (μ n) (fibreTest c E).R ((frameAlgebras c F).level n) := by
  let := frameAction c F n
  refine ⟨fun g r x ↦ ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  exact congrArg (· * g • x) (fixes_base c F n g r)

private theorem torsor_data (n : ℕ) :
    letI := frameAction c F n
    (∀ y : (frameAlgebras c F).level n, (∀ g : μ n, g • y = y) →
        ∃ a, localMap q (GenericRing q A) (K n) (base c b U n) a = y) ∧
      ∀ g : μ n, g ≠ 1 → Ideal.span (Set.range fun y : (frameAlgebras c F).level n ↦ g • y - y) = ⊤ := by
  let : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let := KummerTorus.awayAlgebra q (GenericRing q A) (K n) (base c b U n)
  let := awayAction q (K n) (finiteTwist c b U n)
  have := KummerTorus.awayComm q (GenericRing q A) (K n) (base c b U n) (finiteTwist c b U n) (finiteTwist_base c b U n)
  have h : Algebra.IsFiniteEtaleTorsor (μ n) (GenericRing q A) (K n) := torsor c b U n
  obtain ⟨_, h₂, h₃⟩ := Algebra.isFiniteEtaleTorsor_iff.mp h
  exact ⟨fun y hy ↦ h₂.isInvariant y hy, h₃⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS Theorem 17.2, p. 118. **The levels are torsors.** The level `n` of the
Kummer tower of a very small frame is a finite étale torsor over the ring of the affine generic fibre, under the
product of the groups of roots of unity of order `pⁿ`. -/
theorem frameLevel_torsor (n : ℕ) :
    letI : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    letI := frameAction c F n
    letI := frameAction_comm c F n
    Algebra.IsFiniteEtaleTorsor (μ n) (fibreTest c E).R ((frameAlgebras c F).level n) := by
  let : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let := frameAction c F n
  have := frameAction_comm c F n
  obtain ⟨h₂, h₃⟩ := torsor_data c F n
  refine Algebra.isFiniteEtaleTorsor_iff.mpr ⟨(faithfulSMul_iff_algebraMap_injective _ _).mpr ?_, ⟨fun y hy ↦ ?_⟩, h₃⟩
  · have e : ⇑(frameMap c F n) = ⇑((frameAlgebras c F).structureHom n) :=
      congrArg DFunLike.coe (frameAlgebras_structureHom c F n).symm
    exact e ▸ (frameMap_faithfullyFlat c F n).injective
  · obtain ⟨a, rfl⟩ := h₂ y hy
    refine ⟨localMap q (GenericRing q A) (GenericRing q Model) (formalEquiv c F).toRingHom a, ?_⟩
    exact (DFunLike.congr_fun (frameAlgebras_structureHom c F n) _).trans
      (DFunLike.congr_fun (frameMap_ground c F n) a)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. **The covering between two levels.** For all levels `m ≤ n` the
map from the spectrum of `Kₙ` to the spectrum of `Kₘ` is a Galois covering of the joined site of étale schemes and étale
spaces, under the roots of unity of order `pⁿ` whose `p^(n-m)`-th powers are trivial. -/
theorem frame_galoisCover {ℓ : ℕ} (hℓ : IsPseudoUniformizer (ℓ : (fibreTest c E).R)) {m n : ℕ} (h : m ≤ n) :
    letI := frameAction c F n
    letI := frameAction_comm c F n
    GaloisCover (affinoidSite (fibreTest c E) hℓ) ((frameAlgebras c F).transitionMap h)
      {g : μ n // rootPower q F.d h g = 1}
      fun g ↦ spectrumMap (fibreTest c E)
        (MulSemiringAction.toAlgHom (fibreTest c E).R ((frameAlgebras c F).level n) g.val) := by
  have (k : ℕ) : NeZero (q ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let := frameAction c F n
  let := frameAction c F m
  have := frameAction_comm c F n
  have := frameAction_comm c F m
  have hn := frameLevel_torsor c F n
  have hm := frameLevel_torsor c F m
  refine (spectrum_localTorsor _ ((frameAlgebras c F).level n) (μ n) hℓ).galoisCover
    (spectrum_localTorsor _ ((frameAlgebras c F).level m) (μ m) hℓ) ((frameAlgebras c F).transitionMap h)
      (rootPower q F.d h) (rootPower_surjective q F.d h (KummerTorus.primitive c n)) ?_ fun g ↦ ?_
  · exact (congrArg (spectrumMap _) (AlgHom.ext fun x ↦ one_smul (μ m) x)).trans (spectrumMap_id _)
  · refine (spectrumMap_comp _ _ _).symm.trans (Eq.trans ?_ (spectrumMap_comp _ _ _))
    exact congrArg (spectrumMap _) (AlgHom.ext fun x ↦ frame_equivariant c F h g x)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 §3 and Theorem 9.3. **The Kummer tower of a very small frame is
a tower of Galois coverings** of the joined site. -/
theorem frameAlgebras_isGalois {ℓ : ℕ} (hℓ : IsPseudoUniformizer (ℓ : (fibreTest c E).R)) :
    (frameAlgebras c F).IsGalois hℓ := fun _ n h ↦
  have : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  ⟨_, inferInstance, _, frame_galoisCover c F hℓ h⟩

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedDescent
