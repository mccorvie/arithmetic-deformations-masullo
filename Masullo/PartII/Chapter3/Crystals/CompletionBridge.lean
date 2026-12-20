module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Base
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorUnique
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorTensor
public import Masullo.PartII.Chapter2.UncompletedSite.Tower
import Masullo.PartII.Chapter3.Crystals.CompletionBridge_Imports

/-! Complete, Part II, Chapter 3. Completion of a normalized base. -/

public section
noncomputable section

namespace Masullo.ADIV.CompletionBridge

open AlgebraicGeometry CategoryTheory TauCeti

universe u

/-! ### Torsion and λ-ideals modulo the powers of `I` -/

section Powers

private theorem p28cb_torsionFree_quot {A : Type u} [CommRing A] {G : AllOrders.Prism A}
    (N : AllOrders.Normalized G) : IsAddTorsionFree (A ⧸ G.I) := by
  have := N.flat
  have : HasUniqueDiv (A ⧸ G.I) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  exact inferInstanceAs (IsAddTorsionFree (A ⧸ G.I))

/-- Divide by a nonzero integer modulo `I ^ k`: cancel `h ^ k` and use the case of `A / I`. -/
private theorem p28cb_mem_pow {A : Type u} [CommRing A] {G : AllOrders.Prism A}
    (N : AllOrders.Normalized G) (k : ℕ) {n : ℕ} (hn : n ≠ 0)
    {a : A} (ha : (n : A) * a ∈ G.I ^ k) : a ∈ G.I ^ k := by
  have := N.torsionFree
  have := p28cb_torsionFree_quot N
  have h1 (b : A) (hb : (n : A) * b ∈ G.I) : b ∈ G.I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hb ⊢
    rw [map_mul, map_natCast, ← nsmul_eq_mul] at hb
    exact (nsmul_eq_zero_iff_right hn).mp hb
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · rcases k with _ | k
    · rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · rw [hI, Ideal.bot_pow k.succ_ne_zero, Ideal.mem_bot] at ha ⊢
      rw [← nsmul_eq_mul] at ha
      exact (nsmul_eq_zero_iff_right hn).mp ha
  · rw [hI] at h1 ha ⊢
    induction k with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp
        (Ideal.span_singleton_pow h k ▸ ih (Ideal.pow_le_pow_right k.le_succ ha))
      rw [Ideal.span_singleton_pow] at ha
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha
      have h2 : (n : A) * b = h * c := (hh.pow k) (by
        change h ^ k * ((n : A) * b) = h ^ k * (h * c)
        rw [← mul_assoc (h ^ k) h, ← pow_succ, ← hc]; ring)
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp
        (h1 b (Ideal.mem_span_singleton.mpr ⟨c, h2⟩))
      rw [Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton.mpr ⟨d, by ring⟩

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
include N

/-- Paper: Complete Definition II.1.2.1.2, p. 140 (helper). On a normalized prism every quotient
`A / I ^ n` is torsion free over ℤ. -/
theorem quotPow_torsionFree (n : ℕ) : IsAddTorsionFree (A ⧸ G.I ^ n) := by
  refine ⟨fun m hm x y => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  intro _ h
  refine Ideal.Quotient.eq.mpr (p28cb_mem_pow N n hm ?_)
  change m • Ideal.Quotient.mk (G.I ^ n) a = m • Ideal.Quotient.mk (G.I ^ n) b at h
  rw [← map_nsmul, ← map_nsmul, Ideal.Quotient.eq, nsmul_eq_mul, nsmul_eq_mul, ← mul_sub] at h
  exact h

/-- Paper: Complete Definition II.1.2.1.2, p. 140 (helper). On a normalized prism every power of
`I` is stable under the positive λ-operations, by Newton's identities and torsion-freeness. -/
theorem pow_isLambdaIdeal (k : ℕ) : G.lambda.IsLambdaIdeal (G.I ^ k) := by
  rw [PreLambdaStructure.isLambdaIdeal_iff]
  intro n hn x hx
  refine p28cb_mem_pow N k hn ?_
  have hs := G.lambda.sum_antidiagonal_lambda_mul_adams n x
  have hm (j : ℕ) : G.lambda.adams j x ∈ G.I ^ k := by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [PreLambdaStructure.adams_zero]; exact zero_mem _
    · rw [← G.psi_apply j hj]
      have := Ideal.mem_map_of_mem (G.psi j hj) hx
      rw [Ideal.map_pow] at this
      exact Ideal.pow_right_mono (N.psi_I j hj) k this
  have h3 : (-1) ^ (n + 1) * (n : A) * G.lambda.lambda n x ∈ G.I ^ k := by
    rw [← hs]
    exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_left _ _ (hm _)
  have h4 := Ideal.mul_mem_left _ ((-1) ^ (n + 1) : A) h3
  rwa [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul] at h4

end Powers

/-! ### The λ-structure on the completion -/

section Lambda

private def p28cb_eval {A : Type u} [CommRing A] (I : Ideal A) :
    AdicCompletion I A →+* ∀ k, A ⧸ I ^ k :=
  RingHom.pi fun k => (AdicCompletion.evalₐ I k).toRingHom

private theorem p28cb_eval_injective {A : Type u} [CommRing A] (I : Ideal A) :
    Function.Injective (p28cb_eval I) := fun _ _ h =>
  AdicCompletion.ext_evalₐ fun k => congrFun h k

private theorem p28cb_mem_range {A : Type u} [CommRing A] (I : Ideal A) (y : ∀ k, A ⧸ I ^ k) :
    y ∈ (p28cb_eval I).range ↔
      ∀ m n (h : m ≤ n), Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (y n) = y m := by
  constructor
  · rintro ⟨x, rfl⟩ m n h
    obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective I A x
    change Ideal.Quotient.factor _ (AdicCompletion.evalₐ I n _) = AdicCompletion.evalₐ I m _
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk]
    exact (AdicCompletion.Ideal.mk_eq_mk I h x)
  · intro h
    choose a ha using fun k => Ideal.Quotient.mk_surjective (y k)
    have hc : ∀ n, a n ≡ a (n + 1) [SMOD (I ^ n • ⊤ : Submodule A A)] := fun n => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, ha,
        ← h n (n + 1) n.le_succ, ← ha, Ideal.Quotient.factor_mk]
    refine ⟨AdicCompletion.mk I A (AdicCompletion.AdicCauchySequence.mk I A a hc), ?_⟩
    funext k
    exact (AdicCompletion.evalₐ_mk I k _).trans (ha k)

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
local notation "Â" => AdicCompletion G.I A
local notation "ι" => algebraMap A (AdicCompletion G.I A)

private def p28cb_pi : PreLambdaStructure (∀ k, A ⧸ G.I ^ k) :=
  PreLambdaStructure.pi fun k => G.lambda.quotient (G.I ^ k) (pow_isLambdaIdeal N k)

private theorem p28cb_isLambdaSubring :
    (p28cb_pi N).IsLambdaSubring (p28cb_eval G.I).range := by
  rw [PreLambdaStructure.isLambdaSubring_iff]
  intro n y hy
  rw [p28cb_mem_range] at hy ⊢
  intro i j h
  rw [p28cb_pi, PreLambdaStructure.pi_lambda_apply, PreLambdaStructure.pi_lambda_apply,
    ← hy i j h]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y j)
  rw [← ha, Ideal.Quotient.factor_mk, PreLambdaStructure.quotient_lambda_mk,
    PreLambdaStructure.quotient_lambda_mk, Ideal.Quotient.factor_mk]

private def p28cb_equiv {A : Type u} [CommRing A] (I : Ideal A) :
    AdicCompletion I A ≃+* (p28cb_eval I).range :=
  RingEquiv.ofBijective (p28cb_eval I).rangeRestrict
    ⟨fun _ _ h => p28cb_eval_injective I (congrArg Subtype.val h),
      (p28cb_eval I).rangeRestrict_surjective⟩

/-- Paper: Complete Definition II.3.6.1.1, p. 193 (base). The λ-structure on the `I`-adic
completion `Â` of a normalized prism of all orders: the limit of the quotient structures on the
rings `A / I ^ k`. See `completedLambda_eval` for its value. -/
def completedLambda : PreLambdaStructure Â :=
  let M := (p28cb_pi N).restrict _ (p28cb_isLambdaSubring N)
  let e := p28cb_equiv G.I
  { lambda := fun n x => e.symm (M.lambda n (e x))
    lambda_zero := fun x => by rw [M.lambda_zero, map_one]
    lambda_one := fun x => by rw [M.lambda_one, e.symm_apply_apply]
    lambda_add := fun n x y => by simp only [map_add, M.lambda_add, map_sum, map_mul] }

/-- Paper: Complete Definition II.3.6.1.1, p. 193 (base). Modulo `I ^ k` the completed
λ-operations are those of the quotient `A / I ^ k`. -/
theorem completedLambda_eval (k n : ℕ) (x : Â) :
    AdicCompletion.evalₐ G.I k ((completedLambda N).lambda n x) =
      (G.lambda.quotient (G.I ^ k) (pow_isLambdaIdeal N k)).lambda n
        (AdicCompletion.evalₐ G.I k x) := by
  let M := (p28cb_pi N).restrict _ (p28cb_isLambdaSubring N)
  let e := p28cb_equiv G.I
  have h : e ((completedLambda N).lambda n x) = M.lambda n (e x) := e.apply_symm_apply _
  have h' := congrArg (fun y : (p28cb_eval G.I).range => y.val k) h
  exact h'.trans ((congrFun (PreLambdaStructure.coe_restrict_lambda _ _ _ n _) k).trans
    (PreLambdaStructure.pi_lambda_apply _ n _ k))

/-- Reduction modulo `I ^ k` as a map of λ-rings. -/
private def p28cb_evalHom (k : ℕ) : PreLambdaHom (completedLambda N)
    (G.lambda.quotient (G.I ^ k) (pow_isLambdaIdeal N k)) where
  toRingHom := (AdicCompletion.evalₐ G.I k).toRingHom
  map_lambda' n x := completedLambda_eval N k n x

/-- Paper: Complete Definition II.3.6.1.1, p. 193 (base). The map `A → Â` commutes with the
λ-operations. -/
theorem completedLambda_of (n : ℕ) (a : A) :
    (completedLambda N).lambda n (ι a) = ι (G.lambda.lambda n a) := by
  refine AdicCompletion.ext_evalₐ fun k => ?_
  rw [completedLambda_eval, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
    AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  exact PreLambdaStructure.quotient_lambda_mk _ _ _ n a

/-- Paper: Complete Definition II.3.6.1.1, p. 193 (base). The completed λ-ring is special. -/
theorem completedSpecial : (completedLambda N).IsSpecial :=
  ((PreLambdaStructure.isSpecial_pi_iff _).mpr fun k =>
    G.special.quotient (pow_isLambdaIdeal N k)).of_injective
      (PreLambdaStructure.piLift (p28cb_evalHom N)) fun _ _ h =>
        AdicCompletion.ext_evalₐ fun k => by
          have h' := congrFun h k
          rwa [PreLambdaStructure.piLift_apply, PreLambdaStructure.piLift_apply] at h'

/-- Paper: Complete Definition II.3.6.1.1, p. 193 (base). The Adams operations of `Â` extend those
of `A`. -/
theorem completed_psi_of (n : ℕ) (hn : n ≠ 0) (a : A) :
    (completedSpecial N).adamsRingHom hn (ι a) = ι (G.psi n hn a) := by
  let f : PreLambdaHom G.lambda (completedLambda N) :=
    { toRingHom := ι, map_lambda' := fun n a => (completedLambda_of N n a).symm }
  rw [(completedSpecial N).coe_adamsRingHom, G.psi_apply]
  exact (f.map_adams n a).symm

/-- Paper: Complete Definition II.3.6.1.1, p. 193 (base). The Adams operations of `Â` are the
limits of those induced on the quotients `A / I ^ k`. -/
theorem completed_psi_eval (k n : ℕ) (hn : n ≠ 0) (x : Â) :
    AdicCompletion.evalₐ G.I k ((completedSpecial N).adamsRingHom hn x) =
      Ideal.quotientMap (G.I ^ k) (G.psi n hn)
        (Ideal.map_le_iff_le_comap.mp ((Ideal.map_pow (G.psi n hn) G.I k).le.trans
          (Ideal.pow_right_mono (N.psi_I n hn) k)))
        (AdicCompletion.evalₐ G.I k x) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ G.I k x)
  rw [← ha, Ideal.quotientMap_mk, (completedSpecial N).coe_adamsRingHom, G.psi_apply]
  refine ((p28cb_evalHom N k).map_adams n x).trans ?_
  refine (congrArg _ ha.symm).trans ?_
  have h := (G.lambda.quotientMk (G.I ^ k) (pow_isLambdaIdeal N k)).map_adams n a
  rw [PreLambdaStructure.coe_quotientMk] at h
  exact h.symm

end Lambda

/-! ### The completed prism -/

section Generic

/-- A regular element generates an invertible ideal. -/
private theorem p28cb_invertible {B : Type u} [CommRing B] {d : B} (hd : IsLeftRegular d) :
    Module.Invertible B (Ideal.span {d}) := by
  let f : B →ₗ[B] B := LinearMap.mulLeft B d
  have hr : LinearMap.range f = Ideal.span {d} := by
    ext x
    rw [LinearMap.mem_range, Ideal.mem_span_singleton]
    exact exists_congr fun a => eq_comm
  exact Module.Invertible.congr (LinearEquiv.ofInjective f hd ≪≫ₗ LinearEquiv.ofEq _ _ hr)

/-- Over a Noetherian ring every quotient has bounded `p`-power torsion. -/
private theorem p28cb_bounded {B : Type u} [CommRing B] [IsNoetherianRing B] (K : Ideal B)
    (p : Nat.Primes) : ∃ c, TorsionBound p c (B ⧸ K) := by
  let f : Module.End B (B ⧸ K) := algebraMap B _ (p.val : B)
  have hf (n : ℕ) (x : B ⧸ K) : (f ^ n) x = p.val ^ n • x := by
    rw [← map_pow, ← Nat.cast_pow, Module.algebraMap_end_apply, Nat.cast_smul_eq_nsmul]
  obtain ⟨c, hc⟩ := Filter.eventually_atTop.mp f.eventually_iSup_ker_pow_eq
  refine ⟨c, fun x ⟨n, _, hx⟩ => (hf c x).symm.trans (LinearMap.mem_ker.mp ?_)⟩
  exact (hc c le_rfl).le (Submodule.mem_iSup_of_mem n (LinearMap.mem_ker.mpr ((hf n x).trans hx)))

end Generic

section Prism

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
local notation "Â" => AdicCompletion G.I A
local notation "ι" => algebraMap A (AdicCompletion G.I A)
local notation "Î" => Ideal.map (algebraMap A (AdicCompletion G.I A)) G.I

include N

private theorem p28cb_fg : G.I.FG := G.locallyPrincipal.fg

/-- Paper: Complete Definition II.1.3.2.1, p. 143. The completion `Â` of a normalized base is
Noetherian. -/
theorem completed_isNoetherianRing : IsNoetherianRing Â := by
  have := N.noetherian
  infer_instance

private theorem p28cb_regular {d : A} (hd : IsLeftRegular d) : IsLeftRegular (ι d) := by
  have := N.noetherian
  have h : IsSMulRegular A d := hd
  have := h.of_flat (S := Â)
  exact this

/-- Paper: Complete Definition II.1.3.2.1, p. 143. A regular generator of `I` stays regular in
the completion. -/
theorem completed_h_regular {h : A} (hh : IsLeftRegular h) (_hI : G.I = Ideal.span {h}) :
    IsLeftRegular (ι h) := p28cb_regular N hh

/-- Paper: Complete Definition II.1.3.2.1, p. 143. The generators of the Cartier divisors stay
regular in the completion. -/
theorem completed_d_regular (n : ℕ) (hn : 1 < n) : IsLeftRegular (ι (N.d n)) :=
  p28cb_regular N (N.regular n hn)

/-- The extended divisor is generated by the image of the chosen generator. -/
theorem completed_J_eq (n : ℕ) (hn : 1 < n) : (G.J n).map ι = Ideal.span {ι (N.d n)} := by
  rw [← N.generates n hn, Ideal.map_span, Set.image_singleton]

/-- Paper: Complete Definition II.1.3.2.1, p. 143. The extended divisors are effective Cartier
divisors on `Â`. -/
theorem completed_J_invertible (n : ℕ) (hn : 1 < n) :
    Module.Invertible Â ((G.J n).map ι) := by
  rw [completed_J_eq N n hn]
  exact p28cb_invertible (completed_d_regular N n hn)

/-- Paper: Complete Definition II.3.6.1.1, p. 193. The completion is complete for `Î = IÂ`. -/
theorem completed_isAdicComplete : IsAdicComplete Î Â :=
  (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete (p28cb_fg N))

/-- Paper: Complete Definition II.3.6.1.1, p. 193. The completion is derived complete for `Î`. -/
theorem completed_isDerivedComplete : IsDerivedCompleteModule Î (ModuleCat.of Â Â) :=
  ((isAdicComplete_iff_isDerivedCompleteModule_and_iInf_pow_smul_top_eq_bot
    _ _ ((p28cb_fg N).map ι) _).mp (completed_isAdicComplete N)).1

/-- The extended ideal is zero or generated by a regular element. -/
theorem completed_principal :
    Î = ⊥ ∨ ∃ h : Â, IsLeftRegular h ∧ Î = Ideal.span {h} := by
  rcases N.principal with h | ⟨h, hh, hI⟩
  · exact Or.inl ((congrArg (Ideal.map ι) h).trans Ideal.map_bot)
  · exact Or.inr ⟨ι h, completed_h_regular N hh hI, (congrArg (Ideal.map ι) hI).trans
      (by rw [Ideal.map_span, Set.image_singleton])⟩

private theorem p28cb_map_psi (n : ℕ) (hn : n ≠ 0) (K : Ideal A) :
    (K.map ι).map ((completedSpecial N).adamsRingHom hn) = (K.map (G.psi n hn)).map ι := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun x => completed_psi_of N n hn x

private theorem p28cb_map_sup (p : ℕ) (K : Ideal A) : (Ideal.span {(p : A)} ⊔ K).map ι =
    Ideal.span {(p : Â)} ⊔ K.map ι := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]

/-- Paper: Complete Definition II.3.6.1.1, p. 193. The completion of a normalized prism of all
orders at `I`: the λ-ring `Â` with `Î = IÂ` and the divisors `J_p Â` at the primes. -/
@[expose] def completedGlobalPrism : GlobalPrism Â where
  lambda := completedLambda N
  special := completedSpecial N
  I := Î
  J p := (G.J p.val).map ι
  locallyPrincipal := by
    refine ⟨{1}, by rw [Finset.coe_singleton, Ideal.span_singleton_one], fun f _ => ?_⟩
    rcases completed_principal N with h | ⟨h, -, hI⟩
    · rw [h, Ideal.map_bot]; exact ⟨⟨0, by simp⟩⟩
    · rw [hI, Ideal.map_span, Set.image_singleton]; exact ⟨⟨_, rfl⟩⟩
  complete := completed_isDerivedComplete N
  cartier p := completed_J_invertible N p.val p.property.one_lt
  map_I_le p := by
    rw [p28cb_map_psi]
    exact Ideal.map_mono (G.map_I_le p.val p.property.one_lt)
  le_radical p := by
    refine (Ideal.map_mono (G.le_radical p)).trans ?_
    rw [← p28cb_map_sup N]
    exact Ideal.map_radical_le _
  prime_mem p := by
    rw [p28cb_map_psi, ← Ideal.map_sup, ← map_natCast ι]
    exact Ideal.mem_map_of_mem _ (G.prime_mem p)

/-- Paper: Complete Definition II.3.6.1.1, p. 193. The completed prism has ideal `Î`. -/
theorem completedGlobalPrism_I : (completedGlobalPrism N).I = Î := by rfl

/-- Paper: Complete Definition II.3.6.1.1, p. 193. The completed prism has divisors `J_p Â`. -/
theorem completedGlobalPrism_J (p : Nat.Primes) :
    (completedGlobalPrism N).J p = (G.J p.val).map ι := by rfl

/-- Paper: Complete Definition II.3.6.1.1, p. 193. The λ-operations of the completed prism are
the completed operations. -/
theorem completedGlobalPrism_lambda : (completedGlobalPrism N).lambda = completedLambda N := by rfl

private theorem p28cb_evalOne_ker : RingHom.ker (AdicCompletion.evalOneₐ G.I) = Î :=
  AdicCompletion.ker_evalOneₐ_eq_map G.I (p28cb_fg N)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182 (base). Completion does not change the special
fibre: `Â / Î ≅ A / I`. -/
def completedSpecialFibreEquiv : (Â ⧸ (completedGlobalPrism N).I) ≃+* (A ⧸ G.I) :=
  (Ideal.quotEquivOfEq (p28cb_evalOne_ker N).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (f := (AdicCompletion.evalOneₐ G.I).toRingHom) (AdicCompletion.evalOneₐ_surjective G.I))

/-- The special-fibre isomorphism is induced by the projection `Â → A / I`. -/
theorem completedSpecialFibreEquiv_mk (x : Â) :
    completedSpecialFibreEquiv N (Ideal.Quotient.mk _ x) = AdicCompletion.evalOneₐ G.I x := by
  rfl

/-- The special-fibre isomorphism is inverse to the map induced by `A → Â`. -/
theorem completedSpecialFibreEquiv_of (a : A) :
    completedSpecialFibreEquiv N (Ideal.Quotient.mk _ (ι a)) = Ideal.Quotient.mk G.I a := by
  rfl

/-- Paper: Complete Definition II.1.3.2.1, p. 143. The completion of a normalized prism of all
orders is a normalized bounded global prism, oriented by the images of the generators `d_p`. -/
@[expose] def completedNormalization : Normalization (completedGlobalPrism N) where
  bounded p := by
    have := completed_isNoetherianRing N
    exact p28cb_bounded _ p
  noetherian := completed_isNoetherianRing N
  complete := completed_isAdicComplete N
  principal := completed_principal N
  torsionFree := by
    have := p28cb_torsionFree_quot N
    exact (completedSpecialFibreEquiv N).injective.isAddTorsionFree
      (completedSpecialFibreEquiv N).toAddMonoidHom
  adams_I n hn := by
    change (G.I.map ι).map ((completedSpecial N).adamsRingHom hn) ≤ _
    rw [p28cb_map_psi]
    exact Ideal.map_mono (N.psi_I n hn)
  d p := ι (N.d p.val)
  generates p := (completed_J_eq N p.val p.property.one_lt).symm
  residue p := by
    have h := N.residue_primePow p 0
    rw [zero_add, pow_one] at h
    apply (completedSpecialFibreEquiv N).injective
    rw [completedSpecialFibreEquiv_of, h, map_natCast]

/-- Paper: Complete Definition II.1.3.2.1, p. 143. The orientation of the completed prism. -/
theorem completedNormalization_d (p : Nat.Primes) :
    (completedNormalization N).d p = ι (N.d p.val) := by rfl

/-- Paper: Complete Definition II.1.2.1.3, p. 140. The completion of an `I`-crystalline prism is
`Î`-crystalline. -/
theorem completed_isICrystalline (hc : G.IsICrystalline) :
    (completedGlobalPrism N).IsICrystalline := by
  intro r hr
  refine (hc r hr).subset fun p hp hle => hp ?_
  have h := Ideal.map_mono (f := ι) hle
  rw [p28cb_map_sup N, Ideal.map_pow] at h
  exact h

end Prism

end Masullo.ADIV.CompletionBridge
