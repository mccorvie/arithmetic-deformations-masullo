module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Model
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCircleIso_Torsor
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCircleIso_Tower
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_TorsorDescent_Etale

/-!
# The Kummer tower of the circle is a tower of Galois coverings

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 §3 and Theorem 9.3; BS Theorem 17.2, p. 118.

* `spectrum_localTorsor`: the spectrum of a finite étale torsor is a local torsor on the joined site of étale schemes
  and étale spaces.
* `circle_torsor`: the ring `C⟨T^{±1/pⁿ}⟩` is a finite étale torsor over the ring of the circle under the group of
  the `pⁿ`-th roots of unity.
* `circle_equivariant`: the inclusion of the level `m` in the level `n` is equivariant for `ζ ↦ ζ^(p^(n-m))`.
* `circle_isGaloisTower`: all transition maps of the Kummer tower are Galois coverings of the joined site.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open scoped KummerTorus NormedField Valued nonZeroDivisors
open KummerCircle
open KummerTorus (stage lattice transition localMap localMap_apply)
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

section Spectrum
variable (D : Test) (S : Type) [CommRing S] [Algebra D.R S] [Algebra.Etale D.R S]
  (Γ : Type) [CommGroup Γ] [Finite Γ] [MulSemiringAction Γ S] [SMulCommClass Γ D.R S]
  [Algebra.IsFiniteEtaleTorsor Γ D.R S]

private theorem etale_localTorsor : LocalTorsor (Spec (CommRingCat.of D.R)).smallEtaleTopology (algebraEtale D S) Γ
    fun g ↦ algebraEtaleMap D (MulSemiringAction.toAlgHom D.R S g) := by
  let : MulSemiringAction (Multiplicative (Additive Γ)) S := inferInstanceAs (MulSemiringAction Γ S)
  have : SMulCommClass (Multiplicative (Additive Γ)) D.R S := inferInstanceAs (SMulCommClass Γ D.R S)
  have : Algebra.IsFiniteEtaleTorsor (Multiplicative (Additive Γ)) D.R S :=
    ‹Algebra.IsFiniteEtaleTorsor Γ D.R S›
  have h := TorsorDescent.sectionAction_isLocalTorsor (G := Additive Γ) (A := D.R) (B := S)
  refine ⟨fun X ↦ ?_, fun {X} x y ↦ ?_, fun {X} x g g' hg e ↦ ?_⟩
  · obtain ⟨R, hR, hs⟩ := h.nonempty X
    exact ⟨R, hR, fun Y k hk ↦ ⟨(hs hk).some.down⟩⟩
  · obtain ⟨R, hR, hs⟩ := h.surjective (U := X) (ULift.up x) (ULift.up y)
    refine ⟨R, hR, fun Y k hk ↦ ?_⟩
    obtain ⟨g, hg⟩ := hs k hk
    exact ⟨Additive.toMul g.down, (congrArg ULift.down hg).trans (Category.assoc k x _)⟩
  · obtain ⟨R, hR, hs⟩ := h.injective (U := X) (ULift.up x) (ULift.up (Additive.ofMul g)) (ULift.up (Additive.ofMul g'))
      (ULift.ext e)
    refine (Spec (CommRingCat.of D.R)).smallEtaleTopology.superset_covering (fun Y k hk ↦ ?_) hR
    exact (hg (congrArg (fun a ↦ Additive.toMul (ULift.down a)) (hs k hk))).elim

variable [IsTateRing D.R] [IsStronglyNoetherian D.R]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. The spectrum of a finite étale torsor is a local torsor on the
joined site. -/
theorem spectrum_localTorsor {p : ℕ} (hp : IsPseudoUniformizer (p : D.R)) :
    LocalTorsor (affinoidSite D hp) (algebraObject D S) Γ fun g ↦ spectrumMap D (MulSemiringAction.toAlgHom D.R S g) := by
  have : PreservesFiniteLimits (Bridge.inSecond (functionSpace D) (Scheme.Etale.forget (Spec (CommRingCat.of D.R)))) :=
    Bridge.inSecond_finite
  exact (etale_localTorsor D S Γ).map (L := affinoidSite D hp)
    (Bridge.inSecond (functionSpace D) (Scheme.Etale.forget (Spec (CommRingCat.of D.R))))

variable {S} {S' S'' : Type} [CommRing S'] [Algebra D.R S'] [Algebra.Etale D.R S'] [CommRing S''] [Algebra D.R S'']
  [Algebra.Etale D.R S'']

omit [IsTateRing D.R] [IsStronglyNoetherian D.R] in
theorem spectrumMap_id : spectrumMap D (AlgHom.id D.R S) = 𝟙 _ :=
  (congrArg (Bridge.inSecond (functionSpace D) (Scheme.Etale.forget _)).map
    (show algebraEtaleMap D (AlgHom.id D.R S) = 𝟙 _ from
      MorphismProperty.Over.Hom.ext (AlgebraicGeometry.Spec.map_id _))).trans (CategoryTheory.Functor.map_id _ _)

omit [IsTateRing D.R] [IsStronglyNoetherian D.R] in
theorem spectrumMap_comp (f : S →ₐ[D.R] S') (g : S' →ₐ[D.R] S'') :
    spectrumMap D (g.comp f) = spectrumMap D g ≫ spectrumMap D f :=
  (congrArg (Bridge.inSecond (functionSpace D) (Scheme.Etale.forget _)).map
    (MorphismProperty.Over.Hom.ext (sp_comp g.toRingHom f.toRingHom))).trans (CategoryTheory.Functor.map_comp _ _ _)

end Spectrum

section Roots
variable (p d : ℕ) [hp : Fact p.Prime] {R : Type} [CommRing R]

local notation "μ" n:max => (Fin d → rootsOfUnity (p ^ n) R)

/-- The map `ζ ↦ ζ^(p^(n-m))` from the roots of unity of order `pⁿ` to those of order `pᵐ`. -/
@[expose] def rootPower {m n : ℕ} (h : m ≤ n) (a : μ n) : μ m := fun i ↦
  ⟨(a i).val ^ p ^ (n - m), (mem_rootsOfUnity _ _).mpr (by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h]
    exact (mem_rootsOfUnity _ _).mp (a i).property)⟩

/-- If the base contains a primitive root of unity of order `pⁿ`, every root of unity of order `pᵐ` is a power with
exponent `p^(n-m)`. -/
theorem rootPower_surjective [IsDomain R] {m n : ℕ} (h : m ≤ n) {ζ : R} (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    Function.Surjective (rootPower p d (R := R) h) := fun b ↦ by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hm : IsPrimitiveRoot (ζ ^ p ^ (n - m)) (p ^ m) :=
    hζ.pow (pow_pos hp.out.pos _) (by rw [← pow_add, Nat.sub_add_cancel h])
  have hb (i : Fin d) : ∃ k, (ζ ^ p ^ (n - m)) ^ k = (b i).val.val := by
    obtain ⟨k, _, hk⟩ := hm.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).mp (b i).property)
    exact ⟨k, hk⟩
  choose k hk using hb
  refine ⟨fun i ↦ rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one ^ k i, funext fun i ↦ Subtype.ext (Units.ext ?_)⟩
  refine Eq.trans ?_ (hk i)
  change ((rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one).val.val ^ k i) ^ p ^ (n - m) = _
  rw [rootsOfUnity.coe_mkOfPowEq, ← pow_mul, ← pow_mul, mul_comm]

variable {d}

private theorem finiteChar_inc {m n : ℕ} (h : m ≤ n) (a : μ n) :
    (KummerTorus.finiteChar p n a).comp (KummerTorus.inc p d h).toMultiplicative =
      KummerTorus.finiteChar p m (rootPower p d h a) := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨z, hz⟩ := (KummerTorus.numerators p d m).surjective x.toAdd
  obtain rfl : Multiplicative.ofAdd (KummerTorus.numerators p d m z) = x := congrArg Multiplicative.ofAdd hz
  have e : KummerTorus.inc p d h (KummerTorus.numerators p d m z) =
      KummerTorus.numerators p d n (p ^ (n - m) • z) := Subtype.ext (by
    have h' := KummerTorus.scale_add p d m (n - m) z
    rw [Nat.add_sub_cancel' h] at h'
    exact (KummerTorus.numerators_val p d m z).trans (h'.symm.trans (KummerTorus.numerators_val p d n _).symm))
  rw [KummerTorus.finiteChar_apply]
  refine (congrArg (fun y ↦ KummerTorus.finiteChar p n a (Multiplicative.ofAdd y)) e).trans ?_
  rw [KummerTorus.finiteChar_apply, KummerTorus.pairing, KummerTorus.pairing]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, nsmul_eq_mul, zpow_mul, zpow_natCast]
  rfl

/-- Paper: BS Theorem 17.2, p. 118. The transition maps of the integral Kummer tower are equivariant. -/
theorem finiteAction_rootPower {m n : ℕ} (h : m ≤ n) (a : μ n) (x : Torus(p, R, stage p d m)) :
    KummerTorus.finiteAction p n a (transition p d R h x) =
      transition p d R h (KummerTorus.finiteAction p m (rootPower p d h a) x) := by
  rw [KummerTorus.finiteAction, KummerTorus.finiteAction, MonoidHom.comp_apply, MonoidHom.comp_apply,
    KummerTorus.twists_apply, KummerTorus.twists_apply, transition, KummerTorus.twist_push, finiteChar_inc]

end Roots

section Circle
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension Cyclo.nonunit
  Cyclo.adic

local notation "O" => 𝒪[Cyclo.C c]
local notation "q" => (p : ℕ)
local notation "A" n:max => Torus(q, O, stage q 1 n)
local notation "μ" n:max => (Fin 1 → rootsOfUnity (q ^ n) 𝒪[Cyclo.C c])

/-- Paper: BS Theorem 17.2, p. 118. The action of the roots of unity on the ring `C⟨T^{±1/pⁿ}⟩`. -/
@[expose, instance_reducible] def circleAction (n : ℕ) : MulSemiringAction (μ n) ((circleTower c).level n) :=
  KummerTorus.awayAction q (GenericRing q (A n)) (KummerTorus.finiteAction (d := 1) (R := O) q n)

/-- The inclusion of the integral level `n` in the ring `C⟨T^{±1/pⁿ}⟩`. -/
private def intoLevel (n : ℕ) : A n →+* (circleTower c).level n := algebraMap (A n) (GenericRing q (A n))

private theorem level_ext (n : ℕ) {U : Type} [CommRing U] {f g : (circleTower c).level n →+* U}
    (h : ∀ a, f (intoLevel c n a) = g (intoLevel c n a)) : f = g :=
  IsLocalization.ringHom_ext (S := GenericRing q (A n)) (Submonoid.powers (q : A n)) (RingHom.ext h)

private theorem action_of (n : ℕ) (g : μ n) (a : A n) :
    letI := circleAction c n
    g • intoLevel c n a = intoLevel c n (KummerTorus.finiteAction q n g a) :=
  KummerTorus.awayAction_apply q (GenericRing q (A n)) (KummerTorus.finiteAction (d := 1) (R := O) q n) g a

private theorem levelHom_of {m n : ℕ} (h : m ≤ n) (a : A m) :
    (circleTower c).levelHom h (intoLevel c m a) = intoLevel c n (transition q 1 O h a) :=
  loc_eq q (transition q 1 O h).toRingHom a

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS Theorem 17.2, p. 118. The inclusion of the level `m` in the level
`n` is equivariant for the map `ζ ↦ ζ^(p^(n-m))` of roots of unity. -/
theorem circle_equivariant {m n : ℕ} (h : m ≤ n) (g : μ n) (x : (circleTower c).level m) :
    letI := circleAction c n
    letI := circleAction c m
    g • (circleTower c).levelHom h x = (circleTower c).levelHom h (rootPower q 1 h g • x) := by
  let := circleAction c n
  let := circleAction c m
  have e : (MulSemiringAction.toRingHom (μ n) ((circleTower c).level n) g).comp ((circleTower c).levelHom h).toRingHom =
      ((circleTower c).levelHom h).toRingHom.comp
        (MulSemiringAction.toRingHom (μ m) ((circleTower c).level m) (rootPower q 1 h g)) := by
    refine level_ext c m fun a ↦ ?_
    refine (congrArg (g • ·) (levelHom_of c h a)).trans ((action_of c n g _).trans ?_)
    refine Eq.trans ?_ ((congrArg ((circleTower c).levelHom h) (action_of c m (rootPower q 1 h g) a)).trans
      (levelHom_of c h _)).symm
    exact congrArg (intoLevel c n) (finiteAction_rootPower q h g a)
  exact DFunLike.congr_fun e x

/-- The structure map of a level is the transition map from the level zero. -/
private theorem algebraMap_level (n : ℕ) (x : (fibreTest c circleRing).R) :
    algebraMap (fibreTest c circleRing).R ((circleTower c).level n) x =
      (circleTower c).levelHom n.zero_le (circleBase c x) := rfl

private theorem fixes_zero (n : ℕ) (g : μ n) (x : (circleTower c).level 0) :
    letI := circleAction c n
    g • (circleTower c).levelHom n.zero_le x = (circleTower c).levelHom n.zero_le x := by
  let := circleAction c n
  have e : (MulSemiringAction.toRingHom (μ n) ((circleTower c).level n) g).comp
      ((circleTower c).levelHom n.zero_le).toRingHom = ((circleTower c).levelHom n.zero_le).toRingHom := by
    refine level_ext c 0 fun a ↦ ?_
    refine (congrArg (g • ·) (levelHom_of c n.zero_le a)).trans ((action_of c n g _).trans ?_)
    exact (congrArg (intoLevel c n) (KummerTorus.fixes_base q 1 n g a)).trans (levelHom_of c n.zero_le a).symm
  exact DFunLike.congr_fun e x

/-- The roots of unity act on the level `n` by automorphisms over the ring of the circle. -/
theorem circleAction_comm (n : ℕ) :
    letI := circleAction c n
    SMulCommClass (μ n) (fibreTest c circleRing).R ((circleTower c).level n) := by
  let := circleAction c n
  refine ⟨fun g r x ↦ ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  exact congrArg (· * g • x) (fixes_zero c n g (circleBase c r))

private theorem torsor_data (n : ℕ) :
    letI := circleAction c n
    Function.Injective ((circleTower c).levelHom n.zero_le) ∧
      (∀ b : (circleTower c).level n, (∀ g : μ n, g • b = b) → ∃ a, (circleTower c).levelHom n.zero_le a = b) ∧
      ∀ g : μ n, g ≠ 1 → Ideal.span (Set.range fun b : (circleTower c).level n ↦ g • b - b) = ⊤ := by
  let : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let f : A 0 →+* A n := (transition q 1 O n.zero_le).toRingHom
  let := KummerTorus.awayAlgebra q (GenericRing q (A 0)) (GenericRing q (A n)) f
  let := KummerTorus.awayAction q (GenericRing q (A n)) (KummerTorus.finiteAction (d := 1) (R := O) q n)
  have := KummerTorus.awayComm q (GenericRing q (A 0)) (GenericRing q (A n)) f
    (KummerTorus.finiteAction q n) (KummerTorus.fixes_base q 1 n)
  have h : Algebra.IsFiniteEtaleTorsor (μ n) (GenericRing q (A 0)) (GenericRing q (A n)) :=
    KummerTorus.cycloTorsor c 1 n
  have e : ((circleTower c).levelHom n.zero_le).toRingHom = algebraMap (GenericRing q (A 0)) (GenericRing q (A n)) := by
    refine level_ext c 0 fun a ↦ (levelHom_of c n.zero_le a).trans ?_
    exact (localMap_apply q (GenericRing q (A 0)) (GenericRing q (A n)) f a).symm
  obtain ⟨h₁, h₂, h₃⟩ := Algebra.isFiniteEtaleTorsor_iff.mp h
  refine ⟨fun x y hxy ↦ ?_, fun b hb ↦ ?_, h₃⟩
  · exact (faithfulSMul_iff_algebraMap_injective _ _).mp h₁ ((DFunLike.congr_fun e x).symm.trans
      (hxy.trans (DFunLike.congr_fun e y)))
  · obtain ⟨a, ha⟩ := h₂.isInvariant b hb
    exact ⟨a, (DFunLike.congr_fun e a).trans ha⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS Theorem 17.2, p. 118. The ring `C⟨T^{±1/pⁿ}⟩` is a finite étale
torsor over the ring `C⟨T^{±1}⟩` of the circle, under the roots of unity of order `pⁿ`. -/
theorem circle_torsor (n : ℕ) :
    letI : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    letI := circleAction c n
    letI := circleAction_comm c n
    Algebra.IsFiniteEtaleTorsor (μ n) (fibreTest c circleRing).R ((circleTower c).level n) := by
  let : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let := circleAction c n
  have := circleAction_comm c n
  obtain ⟨h₁, h₂, h₃⟩ := torsor_data c n
  refine Algebra.isFiniteEtaleTorsor_iff.mpr ⟨(faithfulSMul_iff_algebraMap_injective _ _).mpr
    (h₁.comp (circleBase c).injective), ⟨fun b hb ↦ ?_⟩, h₃⟩
  obtain ⟨a, rfl⟩ := h₂ b hb
  exact ⟨(circleBase c).symm a, (algebraMap_level c n _).trans
    (congrArg ((circleTower c).levelHom n.zero_le) ((circleBase c).apply_symm_apply a))⟩

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 §3 and Theorem 9.3. **The Kummer tower of the circle is a tower
of Galois coverings** of the joined site of étale schemes and étale spaces over the circle. -/
theorem circle_isGaloisTower {ℓ : ℕ} (hℓ : IsPseudoUniformizer (ℓ : (fibreTest c circleRing).R)) :
    IsGaloisTower (circleTower c) hℓ := fun m n h ↦ by
  have (k : ℕ) : NeZero (q ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let := circleAction c n
  let := circleAction c m
  have := circleAction_comm c n
  have := circleAction_comm c m
  have hn := circle_torsor c n
  have hm := circle_torsor c m
  refine ⟨_, inferInstance, _, (spectrum_localTorsor _ ((circleTower c).level n) (μ n) hℓ).galoisCover
    (spectrum_localTorsor _ ((circleTower c).level m) (μ m) hℓ) (transitionMap (circleTower c) h) (rootPower q 1 h)
      (rootPower_surjective q 1 h (KummerTorus.primitive c n)) ?_ fun g ↦ ?_⟩
  · exact (congrArg (spectrumMap _) (AlgHom.ext fun x ↦ one_smul (μ m) x)).trans (spectrumMap_id _)
  · refine (spectrumMap_comp _ _ _).symm.trans (Eq.trans ?_ (spectrumMap_comp _ _ _))
    exact congrArg (spectrumMap _) (AlgHom.ext fun x ↦ circle_equivariant c h g x)

end Circle

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
