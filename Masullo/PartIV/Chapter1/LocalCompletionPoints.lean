module

public import Masullo.PartIV.Chapter1.LocalCompletionRestriction
import Masullo.PartIV.Chapter1.LocalCompletionPoints_Imports

/-! Complete IV.1.6 (2026-12-13), geometric points and restriction on fundamental groups (pp. 391–394). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V

variable {P Q : Presentation D}

/-- Paper: Complete Theorem IV.1.6.3.1, p. 391. A geometric point on the
atlas, given by a rank-one field test and a separably closed overfield. -/
structure Point (M : IntegralModel c) (Q : Presentation D) where
  x : X M Q.base
  rank : RankOneFieldTest x.toTestOverX
  Ω : Type u
  [field : Field Ω]
  [closed : IsSepClosed Ω]
  [alg : Algebra x.test.carrier Ω]

attribute [instance] Point.field Point.closed Point.alg

/-- Geometric points are carried to geometric points with the same valued
field and the same division coordinates. -/
@[expose] def Point.over (p : Point M P) (i : Map P Q) : Point M Q where
  x := i.onTest p.x
  rank := p.rank
  Ω := p.Ω
  alg := p.alg

/-- Evaluate finite algebras at the given atlas point, in geometric variance. -/
@[expose] def Point.evaluate (p : Point M Q) :
    Cover M Q ⥤ (CommAlgCat.FiniteEtale.{u} p.x.test.carrier)ᵒᵖ where
  obj Y := op (Y.alg p.x)
  map f := (CommAlgCat.FiniteEtale.ofHom (f.app p.x)).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Theorem IV.1.6.3.1, p. 391. The étale fundamental
group is Aut of this functor with the topology of pointwise convergence
on finite fibres. -/
@[expose] def Point.fiber (p : Point M Q) : Cover M Q ⥤ FintypeCat.{u} :=
  p.evaluate ⋙ CommAlgCat.FiniteEtale.fiber p.x.test.carrier p.Ω

section Functors

open scoped CategoryTheory.PreGaloisCategory

variable {J L : Type (u + 1)} [Category.{u+1} J] [Category.{u+1} L]
    (T : J ⥤ L) {Φ : J ⥤ FintypeCat.{u}} {Ψ : L ⥤ FintypeCat.{u}}
    (α : Φ ≅ T ⋙ Ψ)

/-- Conjugating the restriction of automorphisms by a fibre path gives a
unique continuous homomorphism. -/
theorem existsUnique_induced :
    ∃! f : Aut Ψ →ₜ* Aut Φ, ∀ σ, f σ =
      Aut.of (α ≪≫ Functor.isoWhiskerLeft T σ.asIso ≪≫ α.symm) := by
  let restrictAut := ((Functor.whiskeringLeft J L FintypeCat.{u}).obj T).mapAut Ψ
  let conjugate := Aut.autMulEquivOfIso α.symm
  let f : Aut Ψ →ₜ* Aut Φ :=
    { toMonoidHom := conjugate.toMonoidHom.comp restrictAut
      continuous_toFun := by
        refine continuous_induced_rng.mpr (continuous_pi fun X ↦ ?_)
        let conjugateAt (σ : Aut (Ψ.obj (T.obj X))) : Aut (Φ.obj X) :=
          Aut.of (α.app X ≪≫ σ.asIso ≪≫ (α.app X).symm)
        have hc : Continuous conjugateAt := continuous_of_discreteTopology
        have he : Continuous (PreGaloisCategory.autEmbedding Ψ) := continuous_induced_dom
        exact hc.comp ((continuous_apply (T.obj X)).comp he) }
  have hf (σ : Aut Ψ) : f σ =
      Aut.of (α ≪≫ Functor.isoWhiskerLeft T σ.asIso ≪≫ α.symm) := rfl
  refine ⟨f, hf, fun h hh ↦ ?_⟩
  apply ContinuousMonoidHom.ext
  intro σ
  exact (hh σ).trans (hf σ).symm

/-- The continuous homomorphism on fundamental groups induced by a
pullback functor and an identification of fibres. -/
def induced : Aut Ψ →ₜ* Aut Φ := (existsUnique_induced T α).exists.choose

/-- The induced homomorphism acts by restriction and conjugation by the chosen path. -/
theorem induced_apply (σ : Aut Ψ) :
    induced T α σ = Aut.of (α ≪≫ Functor.isoWhiskerLeft T σ.asIso ≪≫ α.symm) :=
  (existsUnique_induced T α).exists.choose_spec σ

end Functors

section RestrictionSquares

private def composeMap {P Q R : Presentation D} (i : Map P Q) (j : Map Q R) : Map P R where
  coeff :=
    { hom := i.coeff.hom.comp j.coeff.hom
      cont := i.coeff.cont.comp j.coeff.cont
      bounded := fun b hb ↦ i.coeff.bounded _ (j.coeff.bounded b hb)
      comm := by rw [RingHom.comp_assoc, j.coeff.comm, i.coeff.comm] }
  le := i.le.trans j.le

private theorem restrict_composeMap {P Q R : Presentation D} (i : Map P Q) (j : Map Q R) :
    (composeMap i j).restrict M = j.restrict M ⋙ i.restrict M := rfl

private theorem map_eq_of_coeff_hom_eq {i j : Map P Q}
    (h : i.coeff.hom = j.coeff.hom) : i = j := by
  rcases i with ⟨⟨f, _, _, _⟩, _⟩
  rcases j with ⟨⟨g, _, _, _⟩, _⟩
  cases h
  rfl

end RestrictionSquares

/-- Paper: Complete IV.1.6.3–4, pp. 392–393. On the generic geometric
fibre both ways of restricting the *same* integral cover agree. -/
theorem generic_square (A : ClosureData D) (M : IntegralModel c) :
    (ηToV D).restrict M ⋙ (cToη A).restrict M =
      (ocToV A).restrict M ⋙ (cToOC A).restrict M := by
  rw [← restrict_composeMap, ← restrict_composeMap]
  congr 1
  exact map_eq_of_coeff_hom_eq A.over.symm

/-- Paper: Complete IV.1.6.4, pp. 393–394. The coefficient square on
the geometric special fibre commutes by compatibility of residue maps. -/
theorem special_square (A : ClosureData D) (M : IntegralModel c) :
    (sToV D).restrict M ⋙ (barToS D).restrict M =
      (ocToV A).restrict M ⋙ (barToOC A).restrict M := by
  rw [← restrict_composeMap, ← restrict_composeMap]
  congr 1
  exact map_eq_of_coeff_hom_eq A.residue.symm

/-- Paper: Complete Theorem IV.1.6.3.1 and Corollary IV.1.6.4.1, pp. 391–394.
Choose points on the two geometric fibres and one path between their images
on the integral quotient over 𝓞_C. All arithmetic points and paths are
images of these choices. -/
structure Points (M : IntegralModel c) (A : ClosureData D) where
  pc : Point M (ZC A)
  pb : Point M (Zbar D)
  path : (barToOC A).restrict M ⋙ pb.fiber ≅ (cToOC A).restrict M ⋙ pc.fiber

section AffinePath

variable {R B L J : Type u} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
  [Field L] [Algebra R L] [IsAlgClosed L] [Field J] [Algebra R J] [IsAlgClosed J]

-- Lift the point through the integral extension by lying over its kernel.
private theorem liftIntegralPoint [Algebra.IsIntegral R B] [FaithfulSMul R B] :
    Nonempty (B →ₐ[R] L) := by
  let p := RingHom.ker (algebraMap R L)
  have : p.IsPrime := RingHom.ker_isPrime (algebraMap R L)
  obtain ⟨q, -, hq, h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal B)
    (by simp [← RingHom.ker_eq_comap_bot])
  have : q.LiesOver p := (Ideal.liesOver_iff q p).mpr h.symm
  let : Algebra (R ⧸ p) L := (algebraMap R L).kerLift.toAlgebra
  have : Module.IsTorsionFree (R ⧸ p) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.kerLift_injective _)
  have : Module.IsTorsionFree (R ⧸ p) (B ⧸ q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective ..)
  let f : (B ⧸ q) →ₐ[R ⧸ p] L := IsAlgClosed.lift
  exact ⟨{ f.toRingHom.comp (Ideal.Quotient.mk q) with
    commutes' := fun r ↦ f.commutes (Ideal.Quotient.mk p r) }⟩

private theorem split_coordinates (L : Type u) [Field L] (n : ℕ) :
    Function.Bijective (fun i : Fin n ↦ Pi.evalAlgHom L (fun _ : Fin n ↦ L) i) := by
  classical
  constructor
  · intro i j h
    by_contra hij
    have he := AlgHom.congr_fun h (Pi.single i (1 : L))
    have hzero : (1 : L) = 0 := by
      simpa only [Pi.evalAlgHom_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)] using he
    exact one_ne_zero hzero
  · intro f
    let p : PrimeSpectrum (Fin n → L) := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
    obtain ⟨i, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq p
    refine ⟨i, (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum L (Fin n → L)).injective ?_⟩
    refine (PrimeSpectrum.ext ?_).trans hq
    have hbot : q.asIdeal = ⊥ := Ideal.eq_bot_of_prime q.asIdeal
    rw [Algebra.IsFiniteSplit.coe_algHomEquivPrimeSpectrum, PrimeSpectrum.comap_asIdeal,
      hbot, RingHom.ker_eq_comap_bot]
    rfl

-- The finite étale fibre has cardinality equal to the rank at the generic point.
private theorem cardAtPoint (R B L : Type u) [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Algebra.Etale R B] [Field L] [Algebra R L] [IsAlgClosed L] :
    Nat.card (B →ₐ[R] L) = Module.rankAtStalk B (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) := by
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun L (L ⊗[R] B)
  let labels : Fin n ≃ (B →ₐ[R] L) :=
    (Equiv.ofBijective _ (split_coordinates L n)).trans
      ((e.arrowCongr (AlgEquiv.refl : L ≃ₐ[L] L)).symm.trans
        (AlgHom.liftEquiv R L B L).symm)
  let p := IsLocalRing.closedPoint L
  have h : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ≤ p.comap (algebraMap R L) :=
    show (⊥ : Ideal R) ≤ _ from bot_le
  rw [← Nat.card_congr labels, Nat.card_fin, Module.rankAtStalk_eq_of_le_of_finite_of_flat B h,
    ← Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_finrank_of_free,
    e.toLinearEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  rfl

-- The equalizer idempotent in a domain is zero or one, so specialization
-- cannot identify two distinct lifts of the geometric point.
open Algebra.FormallyUnramified in
private theorem postcomp_injective [Module.Finite R B] [Algebra.Etale R B]
    {S : Type u} [CommRing S] [IsDomain S] [Algebra R S] (φ : S →ₐ[R] L) :
    Function.Injective (fun f : B →ₐ[R] S ↦ φ.comp f) := by
  intro f g h
  apply equalizerIdempotent_eq_one_iff.mp
  apply (IsIdempotentElem.iff_eq_zero_or_one.mp (isIdempotentElem_equalizerIdempotent f g)).resolve_left
  intro hz
  have he : φ (equalizerIdempotent f g) = 1 :=
    (map_equalizerIdempotent f g φ).trans (equalizerIdempotent_eq_one_iff.mpr h)
  rw [hz, map_zero] at he
  exact zero_ne_one he

private def specializeAt [Module.Finite R B] (φ : integralClosure R J →ₐ[R] L)
    (f : B →ₐ[R] J) : B →ₐ[R] L :=
  φ.comp (f.codRestrict (integralClosure R J)
    (fun x ↦ (Algebra.IsIntegral.isIntegral (R := R) x).map f))

private theorem specialize_bijective [Module.Finite R B] [Algebra.Etale R B]
    (φ : integralClosure R J →ₐ[R] L) :
    Function.Bijective (specializeAt (B := B) φ) := by
  classical
  let := Fintype.ofFinite (B →ₐ[R] J)
  let := Fintype.ofFinite (B →ₐ[R] L)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro f g h
    have he := postcomp_injective (B := B) φ (a₁ := f.codRestrict (integralClosure R J)
      (fun x ↦ (Algebra.IsIntegral.isIntegral (R := R) x).map f))
      (a₂ := g.codRestrict (integralClosure R J)
      (fun x ↦ (Algebra.IsIntegral.isIntegral (R := R) x).map g)) h
    exact AlgHom.ext fun x ↦ congrArg Subtype.val (AlgHom.congr_fun he x)
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      cardAtPoint R B J, cardAtPoint R B L]

-- Specialization commutes with precomposition on every finite étale algebra.
private def specializeIso (φ : integralClosure R J →ₐ[R] L) :
    CommAlgCat.FiniteEtale.fiber.{u} R J ≅ CommAlgCat.FiniteEtale.fiber.{u} R L := by
  refine NatIso.ofComponents (fun Y ↦ FintypeCat.equivEquivIso
    (Equiv.ofBijective _ (specialize_bijective (B := Y.unop.obj) φ))) ?_
  intro Y Z f
  apply ConcreteCategory.hom_ext
  intro θ
  exact AlgHom.ext fun _ ↦ rfl

/-- Over a domain, lift both geometric points to the integral closure in an
algebraic closure of the fraction field. Specialization from the generic
sheets gives natural bijections at both points. -/
private theorem domainPath (R L J : Type u) [CommRing R] [IsDomain R]
    [Field L] [Algebra R L] [IsAlgClosed L] [Field J] [Algebra R J] [IsAlgClosed J] :
    Nonempty (CommAlgCat.FiniteEtale.fiber.{u} R L ≅ CommAlgCat.FiniteEtale.fiber.{u} R J) := by
  let T := AlgebraicClosure (FractionRing R)
  let S := integralClosure R T
  have : FaithfulSMul R S := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have ht : Function.Injective (algebraMap R T) := by
      rw [IsScalarTower.algebraMap_eq R (FractionRing R) T]
      exact (algebraMap (FractionRing R) T).injective.comp (IsFractionRing.injective R _)
    exact fun a b h ↦ ht (congrArg Subtype.val h)
  obtain ⟨f⟩ := liftIntegralPoint (R := R) (B := S) (L := L)
  obtain ⟨g⟩ := liftIntegralPoint (R := R) (B := S) (L := J)
  exact ⟨(specializeIso (J := T) f).symm ≪≫ specializeIso (J := T) g⟩

end AffinePath

section GeometricEndpoints

private theorem residue_pi : (geometricSpecial D).ι D.w.π = 0 := by
  have hπ : IsLocalRing.residue V D.w.π = 0 := by
    have hh : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
      (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
    rw [IsLocalRing.residue_eq_zero_iff, hh]
    exact Ideal.mem_span_singleton_self _
  exact (congrArg (algebraMap k (AlgebraicClosure k)) hπ).trans (map_zero _)

private theorem normed_plus_eq (L : Type u) [NormedField L] [IsUltrametricDist L] :
    normedFieldPlus L = Huber.powerBoundedSubring L := by
  apply SetLike.ext
  intro a
  exact (Huber.mem_powerBoundedSubring.trans
    (@Huber.isPowerBounded_iff_norm_le_one L _ a)).symm

private theorem normed_plus_cases (L : Type u) [NormedField L] [IsUltrametricDist L] (a : L) :
    a ∈ normedFieldPlus L ∨ Ring.inverse a ∈ normedFieldPlus L := by
  suffices ‖a‖ ≤ 1 ∨ ‖Ring.inverse a‖ ≤ 1 from this
  rcases le_or_gt ‖a‖ 1 with ha | ha
  · exact Or.inl ha
  · rw [Ring.inverse_eq_inv, norm_inv]
    exact Or.inr (inv_lt_one_of_one_lt₀ ha).le

private theorem normed_test_rank {L : Type u} [NormedField L] [CompleteSpace L]
    [IsUltrametricDist L] (t : L) (h : ‖t‖ < 1) (ht : t ≠ 0)
    (f : 𝓞 H →+* L) (hf : ∀ b, ‖f b‖ ≤ 1)
    (y : PuncturedTowerPoint M.action (normedFieldTest L t h ht f hf)) :
    RankOneFieldTest (M := M) ⟨normedFieldTest L t h ht f hf, y⟩ :=
  ⟨Field.toIsField L, normed_plus_eq L, normed_plus_cases L⟩

-- Algebraic closedness supplies a compatible sequence of parameter roots.
private theorem compatibleRoots {L : Type u} [NormedField L] [IsAlgClosed L]
    (p : ℕ) (hp : 0 < p) (z : L) (hz : ‖z‖ < 1) :
    ∃ t : ℕ → L, t 0 = z ∧
      (∀ n, t (n + 1) ^ p = t n) ∧ ∀ n, IsTopologicallyNilpotent (t n) := by
  choose root hroot using fun a : L ↦ IsAlgClosed.exists_pow_nat_eq a hp
  let t : ℕ → L := Nat.rec z (fun _ a ↦ root a)
  have ht (n : ℕ) : t (n + 1) ^ p = t n := hroot (t n)
  refine ⟨t, rfl, ht, fun n ↦ ?_⟩
  have he : t n ^ (p ^ n) = z := by
    induction n with
    | zero => rw [pow_zero, pow_one]; rfl
    | succ n ih => rw [pow_succ', pow_mul, ht, ih]
  apply (isTopologicallyNilpotent_pow_iff (pow_ne_zero n hp.ne')).mp
  rw [he]
  exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz

/-- Use a square root of π as the first parameter at a generic C-point.
The resulting rank-one test belongs to the integral band U₂. -/
private theorem generic_point_in_band (A : ClosureData D) (T : TowerParameter D.w M) :
    ∃ U : X M (ZC A).base, RankOneFieldTest U.toTestOverX ∧ Band T 2 U.toIntegralLocalTest := by
  let j : V →+* A.C := (normedFieldPlus A.C).subtype.comp A.integers
  have hj : Continuous j := continuous_subtypeVal.comp (continuous_integers A)
  have hjb (b : V) : ‖j b‖ ≤ 1 := (A.integers b).property
  have hπ : j D.w.π ≠ 0 := by
    have hn : (D.w.π : K) ≠ 0 :=
      Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)
    exact (RingHom.congr_fun A.over D.w.π).trans_ne ((map_ne_zero A.inc).mpr hn)
  have hπlt : ‖j D.w.π‖ < 1 :=
    (A.kernel _).mp ((RingHom.congr_fun A.residue D.w.π).trans (residue_pi (D := D)))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (j D.w.π) (by decide : 0 < 2)
  have hz0 : z ≠ 0 := fun h ↦ hπ (hz.symm.trans (by rw [h, zero_pow (by decide : 2 ≠ 0)]))
  have hzlt : ‖z‖ < 1 := by
    have h := congrArg norm hz
    rw [norm_pow] at h
    exact lt_of_not_ge fun hn ↦ hπlt.not_ge (h ▸ one_le_pow₀ hn)
  obtain ⟨t, ht0, ht, htn⟩ := compatibleRoots D.w.p D.w.prime.pos z hzlt
  let f := j.comp (algebraMap (𝓞 H) V)
  let S := normedFieldTest A.C z hzlt hz0 f (fun b ↦ hjb _)
  have hj' : Continuous (show V →+* S.carrier from j) := hj
  have hplus (b : V) : j b ∈ S.plus := hjb b
  have hu : IsUnit (t 0) := (ht0.trans_ne hz0).isUnit
  obtain ⟨pt, hroot⟩ := GeometricBand.division_of_roots T S j hj' hplus rfl t hu htn ht
  let W : IntegralLocalTest M D.w.w := ⟨⟨S, pt⟩, j, hj', hplus, rfl⟩
  let U : X M (ZC A).base :=
    ⟨W, RingHom.id A.C, continuous_id, fun b hb ↦ hb, A.over.symm⟩
  refine ⟨U, normed_test_rank z hzlt hz0 f _ pt, ?_⟩
  refine ⟨by decide, 1, S.plus.one_mem, ?_⟩
  rw [mul_one]
  exact hz.symm.trans (congrArg (· ^ 2) ((hroot 0).trans ht0)).symm

private def rankOneTest {B : Base D} (W : X M B) {t : W.test.carrier} {ρ : ℝ}
    (z : RankOneSpectrum W.test t ρ) (hρ : 0 < ρ) (hρ' : ρ < 1) : X M B := by
  let U := W.toTestOverX.atRankOne z hρ hρ'
  let q := W.toTestOverX.toRankOne z hρ hρ'
  exact ⟨⟨U, q.hom.toRingHom.comp W.toV, q.hom.continuous_toRingHom.comp W.continuous_toV,
      fun b ↦ q.hom.map_mem_plus _ (W.map_plus b),
      (RingHom.comp_assoc _ _ _).symm.trans ((congrArg q.hom.toRingHom.comp W.commutes).trans q.hom.commutes)⟩,
    q.hom.toRingHom.comp W.coeff, q.hom.continuous_toRingHom.comp W.cont,
    fun b hb ↦ q.hom.map_mem_plus _ (W.bounded b hb),
    (RingHom.comp_assoc _ _ _).symm.trans (congrArg q.hom.toRingHom.comp W.comm)⟩

private theorem rankOneTest_rank {B : Base D} (W : X M B) {t : W.test.carrier} {ρ : ℝ}
    (z : RankOneSpectrum W.test t ρ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    RankOneFieldTest (rankOneTest W z hρ hρ').toTestOverX :=
  W.toTestOverX.atRankOne_isFieldTest z hρ hρ'

/-- The completed residue field of a rank-one seminorm on the special
chart gives a point of U₂ since π is zero there. -/
private theorem special_point_in_band (T : TowerParameter D.w M)
    (S : X M (Zbar D).base) [IsDomain S.test.carrier] :
    ∃ U : X M (Zbar D).base, RankOneFieldTest U.toTestOverX ∧ Band T 2 U.toIntegralLocalTest := by
  let t := T.root S.toIntegralLocalTest 0
  have ht := S.puncture T
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ' : (1 : ℝ) / 2 < 1 := by norm_num
  have hex : Nonempty (RankOneSpectrum S.test t (1 / 2)) := by
    by_contra! h
    have hz := (normalizedSpectralNorm_spec S.test t ht.isUnit ht.isTopologicallyNilpotent
      _ hρ hρ').2.2.2.2.2.2.1 1
    exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))
  obtain ⟨z⟩ := hex
  let U := rankOneTest S z hρ hρ'
  refine ⟨U, rankOneTest_rank S z hρ hρ', ?_⟩
  refine ⟨by decide, 0, U.test.plus.zero_mem, ?_⟩
  rw [mul_zero, ← RingHom.congr_fun U.comm D.w.π]
  exact (congrArg U.coeff (residue_pi (D := D))).trans (map_zero _)

private theorem identity_scalar_point (W : X M Q.base) :
    (translate D 1 W.toIntegralLocalTest).pt = W.pt := by
  obtain ⟨f, ha, hφ⟩ := (arrow_laws (Q := Q) W).1
  have he := f.point.symm
  rw [ha, hφ, PuncturedTowerPoint.map_id] at he
  exact he

private def arrow_of_testHom {U W : X M Q.base}
    (f : IntegralLocalTest.Hom U.toIntegralLocalTest W.toIntegralLocalTest)
    (hf : f.hom.toRingHom.comp U.coeff = W.coeff) : Arrow Q U W :=
  ⟨1, Q.scalars.one_mem, f.hom, hf, f.map_pt.trans (identity_scalar_point (Q := Q) W).symm⟩

private def point_of_rank (U : X M Q.base) (h : RankOneFieldTest U.toTestOverX) : Point M Q := by
  letI : IsDomain U.test.carrier := h.1.isDomain
  exact { x := U
          rank := h
          Ω := AlgebraicClosure (FractionRing U.test.carrier) }

private theorem point_of_rank_closed (U : X M Q.base) (h : RankOneFieldTest U.toTestOverX) :
    IsAlgClosed (point_of_rank U h).Ω := by
  let : IsDomain U.test.carrier := h.1.isDomain
  exact inferInstanceAs (IsAlgClosed (AlgebraicClosure (FractionRing U.test.carrier)))

/-- The first geometric integral band is a domain and maps to both
rank-one tests by its universal property. -/
private theorem points_with_arrows (A : ClosureData D) :
    ∃ (U : X M (ZOC A).base) (pc : Point M (ZC A)) (pb : Point M (Zbar D)),
      IsDomain U.test.carrier ∧ IsAlgClosed pc.Ω ∧ IsAlgClosed pb.Ω ∧
      Nonempty (Arrow (ZOC A) U ((cToOC A).onTest pc.x)) ∧
      Nonempty (Arrow (ZOC A) U ((barToOC A).onTest pb.x)) := by
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  obtain ⟨b⟩ := GeometricBand.atlas_exists A T
  have : IsDomain b.S.test.carrier := b.special.domain
  obtain ⟨Wc, hc, hcband⟩ := generic_point_in_band A T
  obtain ⟨Wb, hb, hbband⟩ := special_point_in_band T b.S
  let pc := point_of_rank Wc hc
  let pb := point_of_rank Wb hb
  let Xc := (cToOC A).onTest Wc
  let Xb := (barToOC A).onTest Wb
  obtain ⟨fc, hfc⟩ := (b.band 0).reach Xc.toIntegralLocalTest Xc.coeff
    (fun a ↦ Xc.bounded a trivial) Xc.comm hcband
  obtain ⟨fb, hfb⟩ := (b.band 0).reach Xb.toIntegralLocalTest Xb.coeff
    (fun a ↦ Xb.bounded a trivial) Xb.comm hbband
  exact ⟨b.U 0, pc, pb, (b.band 0).domain, point_of_rank_closed Wc hc,
    point_of_rank_closed Wb hb, ⟨arrow_of_testHom fc hfc⟩, ⟨arrow_of_testHom fb hfb⟩⟩

end GeometricEndpoints

section FiberPath

private def evalAt (U : X M Q.base) : Cover M Q ⥤ (CommAlgCat.FiniteEtale.{u} U.test.carrier)ᵒᵖ where
  obj Y := op (Y.alg U)
  map f := (CommAlgCat.FiniteEtale.ofHom (f.app U)).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Cartesian descent identifies the fibre at an endpoint with the algebra
homomorphisms from the cover's algebra on the common integral test. -/
private def fiberAtArrow (U : X M Q.base) (p : Point M P) (i : Map P Q)
    (a : Arrow Q U (i.onTest p.x)) :
    letI : Algebra U.test.carrier p.Ω :=
      ((algebraMap p.x.test.carrier p.Ω).comp a.φ.toRingHom).toAlgebra
    i.restrict M ⋙ p.fiber ≅ evalAt U ⋙ CommAlgCat.FiniteEtale.fiber U.test.carrier p.Ω := by
  letI : Algebra (i.onTest p.x).test.carrier p.Ω := p.alg
  letI : Algebra U.test.carrier (i.onTest p.x).test.carrier := a.φ.toRingHom.toAlgebra
  letI : Algebra U.test.carrier p.Ω :=
    ((algebraMap (i.onTest p.x).test.carrier p.Ω).comp a.φ.toRingHom).toAlgebra
  letI : IsScalarTower U.test.carrier (i.onTest p.x).test.carrier p.Ω :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e (Y : Cover M Q) := (Y.descent.cartesian a).choose
  have he (Y : Cover M Q) (x : (Y.alg U).obj) :
      e Y (1 ⊗ₜ[U.test.carrier] x) = Y.pull a x := (Y.descent.cartesian a).choose_spec x
  let eqv (Y : Cover M Q) : ((Y.alg (i.onTest p.x)).obj →ₐ[(i.onTest p.x).test.carrier] p.Ω) ≃
      ((Y.alg U).obj →ₐ[U.test.carrier] p.Ω) :=
    ((e Y).symm.arrowCongr (AlgEquiv.refl : p.Ω ≃ₐ[(i.onTest p.x).test.carrier] p.Ω)).trans
      (Algebra.TensorProduct.liftEquivRight U.test.carrier (i.onTest p.x).test.carrier
        (Y.alg U).obj p.Ω).symm
  have heqv (Y : Cover M Q) (f : (Y.alg (i.onTest p.x)).obj →ₐ[(i.onTest p.x).test.carrier] p.Ω)
      (x : (Y.alg U).obj) :
      eqv Y f x = f (Y.pull a x) := congrArg f (he Y x)
  refine NatIso.ofComponents (fun Y ↦ FintypeCat.equivEquivIso (eqv Y)) ?_
  intro Y Z f
  apply ConcreteCategory.hom_ext
  intro θ
  let θ' : (Y.alg (i.onTest p.x)).obj →ₐ[(i.onTest p.x).test.carrier] p.Ω := θ
  apply AlgHom.ext
  intro x
  exact (heqv Z (θ'.comp (f.app (i.onTest p.x))) x).trans
    ((congrArg θ' (f.natural a x)).trans (heqv Y θ' (f.app U x)).symm)

end FiberPath

/-- The geometric points and a compatible path can be chosen together. -/
theorem points_nonempty (M : IntegralModel c) (A : ClosureData D) :
    Nonempty (Points M A) := by
  obtain ⟨U, pc, pb, hU, hc, hb, ⟨ac⟩, ⟨ab⟩⟩ := points_with_arrows (M := M) A
  let : Algebra U.test.carrier pc.Ω :=
    ((algebraMap pc.x.test.carrier pc.Ω).comp ac.φ.toRingHom).toAlgebra
  let : Algebra U.test.carrier pb.Ω :=
    ((algebraMap pb.x.test.carrier pb.Ω).comp ab.φ.toRingHom).toAlgebra
  obtain ⟨e⟩ := domainPath U.test.carrier pb.Ω pc.Ω
  exact ⟨⟨pc, pb, fiberAtArrow U pb (barToOC A) ab ≪≫
    Functor.isoWhiskerLeft (evalAt U) e ≪≫ (fiberAtArrow U pc (cToOC A) ac).symm⟩⟩

namespace Points
variable {A : ClosureData D} (p : Points M A)

/-- The arithmetic generic fibre functor. -/
@[expose] def η := (cToη A).restrict M ⋙ p.pc.fiber

/-- The arithmetic special fibre functor. -/
@[expose] def s := (barToS D).restrict M ⋙ p.pb.fiber

/-- The integral fibre functor based at the special point. -/
@[expose] def integralFiber := (sToV D).restrict M ⋙ p.s

/-- The integral fibre functor after base change to 𝓞_C. -/
@[expose] def oc := (barToOC A).restrict M ⋙ p.pb.fiber

/-- Paper: Complete IV.1.6.4, p. 394. The path over V comes from the
geometric path by restriction, using both coefficient squares. -/
@[expose] def integralPath : p.integralFiber ≅ (ηToV D).restrict M ⋙ p.η :=
  Functor.isoWhiskerRight (eqToIso (special_square A M)) p.pb.fiber ≪≫
    Functor.isoWhiskerLeft ((ocToV A).restrict M) p.path ≪≫
      Functor.isoWhiskerRight (eqToIso (generic_square A M).symm) p.pc.fiber

/-- Paper: Complete IV.1.6.3, p. 392. Generic coefficient extension on π₁. -/
@[expose] def fromC : Aut p.pc.fiber →ₜ* Aut p.η :=
  induced ((cToη A).restrict M) (Iso.refl p.η)

/-- Paper: Complete IV.1.6.3, p. 392. The generic-to-integral map on π₁. -/
@[expose] def fromη : Aut p.η →ₜ* Aut p.integralFiber :=
  induced ((ηToV D).restrict M) p.integralPath

/-- Paper: Complete IV.1.6.4, p. 393. Special coefficient extension on π₁. -/
@[expose] def fromBar : Aut p.pb.fiber →ₜ* Aut p.s :=
  induced ((barToS D).restrict M) (Iso.refl p.s)

/-- Paper: Complete IV.1.6.4, p. 393. The special-to-integral map on π₁. -/
@[expose] def fromS : Aut p.s →ₜ* Aut p.integralFiber :=
  induced ((sToV D).restrict M) (Iso.refl p.integralFiber)

/-- Generic open immersion over 𝓞_C, with the chosen path. -/
@[expose] def cToIntegral : Aut p.pc.fiber →ₜ* Aut p.oc :=
  induced ((cToOC A).restrict M) p.path

/-- Geometric special fibre immersion over 𝓞_C. -/
@[expose] def barToIntegral : Aut p.pb.fiber →ₜ* Aut p.oc :=
  induced ((barToOC A).restrict M) (Iso.refl p.oc)

end Points

end Masullo.PartIV.Chapter1.LocalCompletion
