module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTransversalLine_BaseChange
import TauCeti.Algebra.Ring.Frobenius.Lift

/-!
# Prismatic logarithms on transversal prisms

For the positive line in Complete II.3.8.1.2, p. 207, we implement BL §2.3 in
TauCeti's inverse limit of conormals. The zero stage is trivial. Positive stages
are indexed by `r + 1` so the first representative is `u - 1`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.TatePrismaticLog

open TauCeti TauCeti.Prismatic.BKTwist DeltaRing Ideal TateTransversalLine
open scoped TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B]

section Congruences

private theorem power_sub_one {I : Ideal A} {x : A} (hx : x - 1 ∈ I) (n : ℕ) :
    x ^ n - 1 ∈ I := by
  rw [← geom_sum_mul]
  exact I.mul_mem_left _ hx

private theorem linearize {I : Ideal A} {x : A} (hx : x - 1 ∈ I) (n : ℕ) :
    (n : A) * (x - 1) - (x ^ n - 1) ∈ I ^ 2 := by
  rw [← geom_sum_mul, ← sub_mul, sq]
  refine Ideal.mul_mem_mul ?_ hx
  apply Ideal.Quotient.eq.mp
  rw [map_natCast, map_sum]
  have h : Ideal.Quotient.mk I x = 1 := (Ideal.Quotient.eq.mpr hx).trans (map_one _)
  simp only [map_pow, h, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

end Congruences

variable {p : ℕ} [Fact p.Prime] [DeltaRing p A] [DeltaRing p B]
  {P : Prism p A} {Q : Prism p B} {u v : A}

/-- Paper: BL Proposition 2.3.1, p. 24. The two rank-one conditions agree. -/
theorem rank_one_iff (hP : P.IsTransversal) (u : A) :
    delta p u = 0 ↔ frobenius p A u = u ^ p := by
  refine ⟨frobenius_apply_of_delta_eq_zero, fun h ↦ hP.isLeftRegular_natCast ?_⟩
  change (p : A) * delta p u = p * 0
  rw [← frobenius_sub_pow, h, sub_self, mul_zero]

/-- Paper: BL Proposition 2.3.1 (1), p. 24. The representative lies in every
Frobenius translate through index `r`, hence in their product. -/
theorem pow_sub_one_mem (hP : P.IsTransversal) (hu : u - 1 ∈ P.ideal)
    (hφ : frobenius p A u = u ^ p) (r : ℕ) :
    u ^ (p ^ r) - 1 ∈ Ir (frobenius p A) P.ideal (r + 1) := by
  rw [hP.Ir_eq_iInf]
  simp only [Submodule.mem_iInf]
  intro s hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hs)
  rw [frobeniusIdeal_def, pow_add, pow_mul, ← pow_apply_of_apply_eq_pow hφ,
    ← map_pow, ← map_one (frobenius p A ^ s), ← map_sub]
  exact mem_map_of_mem _ (power_sub_one hu _)

/-- Paper: BL Proposition 2.3.1 (2), p. 24. Division by `p` carries each
positive-stage class to its predecessor when the predecessor is positive. -/
theorem transition_class (hP : P.IsTransversal) (hu : u - 1 ∈ P.ideal)
    (hφ : frobenius p A u = u ^ p) (r : ℕ) :
    hP.cotangentTransition (r + 1)
      (toCotangent _ ⟨u ^ (p ^ (r + 1)) - 1, pow_sub_one_mem hP hu hφ (r + 1)⟩) =
      toCotangent _ ⟨u ^ (p ^ r) - 1, pow_sub_one_mem hP hu hφ r⟩ := by
  refine ((hP.eq_cotangentTransition_iff _).mpr ?_).symm
  rw [← map_smul]
  refine ((toCotangent_eq _).mpr ?_).trans (mapCotangent_toCotangent _ _ _ _ _).symm
  change (p : A) * (u ^ (p ^ r) - 1) - (u ^ (p ^ (r + 1)) - 1) ∈ _
  rw [pow_succ p r, pow_mul]
  exact linearize (pow_sub_one_mem hP hu hφ r) p

section Tower

private def family (hP : P.IsTransversal) (hu : u - 1 ∈ P.ideal)
    (hφ : frobenius p A u = u ^ p) : ∀ r, (Ir (frobenius p A) P.ideal r).Cotangent
  | 0 => 0
  | r + 1 => toCotangent _ ⟨_, pow_sub_one_mem hP hu hφ r⟩

private theorem compatible (hP : P.IsTransversal) (hu : u - 1 ∈ P.ideal)
    (hφ : frobenius p A u = u ^ p) (r : ℕ) :
    hP.cotangentTransition r (family hP hu hφ (r + 1)) = family hP hu hφ r := by
  cases r with
  | zero =>
    change _ = 0
    rw [← one_smul A (hP.cotangentTransition 0 _)]
    exact Cotangent.smul_eq_zero_of_mem (by rw [Ir_zero]; exact Submodule.mem_top) _
  | succ r => exact transition_class hP hu hφ r

private theorem positive_ext (hP : P.IsTransversal) {x y : hP.twist}
    (h : ∀ r, hP.twistProj (r + 1) x = hP.twistProj (r + 1) y) : x = y := by
  apply hP.twist_ext
  rintro (_ | r)
  · rw [hP.twistProj_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  · exact h r

end Tower

/-- Paper: BL Construction 2.3.2, p. 24. The prismatic logarithm in the
Breuil–Kisin twist, with the rank-one condition in Frobenius form. -/
def log (hP : P.IsTransversal) (u : A) (hu : u - 1 ∈ P.ideal)
    (hφ : frobenius p A u = u ^ p) : hP.twist :=
  hP.twistMk (family hP hu hφ) (compatible hP hu hφ)

theorem log_apply (hP : P.IsTransversal) (hu : u - 1 ∈ P.ideal)
    (hφ : frobenius p A u = u ^ p) (r : ℕ) :
    hP.twistProj (r + 1) (log hP u hu hφ) =
      toCotangent _ ⟨u ^ (p ^ r) - 1, pow_sub_one_mem hP hu hφ r⟩ :=
  hP.twistProj_twistMk _ _ (r + 1)

/-- Paper: BL Construction 2.3.2, p. 24. The positive projections determine the log. -/
theorem log_unique (hP : P.IsTransversal) (hu : u - 1 ∈ P.ideal)
    (hφ : frobenius p A u = u ^ p) (x : hP.twist)
    (hx : ∀ r, hP.twistProj (r + 1) x =
      toCotangent _ ⟨u ^ (p ^ r) - 1, pow_sub_one_mem hP hu hφ r⟩) :
    x = log hP u hu hφ :=
  positive_ext hP fun r ↦ (hx r).trans (log_apply hP hu hφ r).symm

/-- Paper: BL Construction 2.3.2, p. 24. The reduction at one is the class of `u - 1`. -/
theorem projection_log (hP : P.IsTransversal) (hu : u - 1 ∈ P.ideal)
    (hφ : frobenius p A u = u ^ p) :
    projection hP (log hP u hu hφ) = P.ideal.toCotangent ⟨u - 1, hu⟩ := by
  rw [projection_apply, log_apply hP hu hφ 0, Cotangent.equivOfEq_toCotangent]
  apply congrArg P.ideal.toCotangent
  apply Subtype.ext
  simp only [LinearEquiv.coe_ofEq_apply, pow_zero, pow_one]

section Products

private theorem product_class {I : Ideal A} {x y : A} (hx : x - 1 ∈ I) (hy : y - 1 ∈ I)
    {z : A} (hz : z - 1 ∈ I) (h : z = x * y) :
    I.toCotangent ⟨z - 1, hz⟩ = I.toCotangent ⟨x - 1, hx⟩ + I.toCotangent ⟨y - 1, hy⟩ := by
  rw [← map_add, toCotangent_eq]
  change z - 1 - (x - 1 + (y - 1)) ∈ I ^ 2
  rw [h, show x * y - 1 - (x - 1 + (y - 1)) = (x - 1) * (y - 1) by ring, sq]
  exact Ideal.mul_mem_mul hx hy

end Products

/-- Multiplication preserves the congruence to one. -/
theorem mul_mem (hu : u - 1 ∈ P.ideal) (hv : v - 1 ∈ P.ideal) :
    u * v - 1 ∈ P.ideal := by
  rw [show u * v - 1 = u * (v - 1) + (u - 1) by ring]
  exact P.ideal.add_mem (P.ideal.mul_mem_left _ hv) hu

/-- Multiplication preserves rank one. -/
theorem mul_rank_one (hu : frobenius p A u = u ^ p) (hv : frobenius p A v = v ^ p) :
    frobenius p A (u * v) = (u * v) ^ p := by
  rw [map_mul, hu, hv, mul_pow]

/-- Paper: BL Proposition 2.3.3, p. 25. The logarithm carries products to sums. -/
theorem log_mul (hP : P.IsTransversal) (hu : u - 1 ∈ P.ideal) (hv : v - 1 ∈ P.ideal)
    (hφ : frobenius p A u = u ^ p) (hψ : frobenius p A v = v ^ p) :
    log hP (u * v) (mul_mem hu hv) (mul_rank_one hφ hψ) =
      log hP u hu hφ + log hP v hv hψ := by
  apply positive_ext hP
  intro r
  rw [map_add, log_apply, log_apply, log_apply]
  exact product_class _ _ _ (mul_pow _ _ _)

theorem log_one (hP : P.IsTransversal) :
    log hP 1 (by rw [sub_self]; exact P.ideal.zero_mem) (by rw [map_one, one_pow]) = 0 := by
  apply positive_ext hP
  intro r
  rw [log_apply, map_zero, toCotangent_eq_zero]
  simp only [one_pow, sub_self, Submodule.zero_mem]

/-- Paper: BL Proposition 2.3.3, p. 25. Rank-one units reducing to one. -/
def rankOneUnits (P : Prism p A) : Subgroup Aˣ :=
  ((Ideal.Quotient.mk P.ideal).toMonoidHom.comp (Units.coeHom A)).ker ⊓
    ((frobenius p A).toMonoidHom.comp (Units.coeHom A)).eqLocus
      ((powMonoidHom p).comp (Units.coeHom A))

theorem rankOneUnits_def (a : Aˣ) :
    a ∈ rankOneUnits P ↔ (a : A) - 1 ∈ P.ideal ∧ frobenius p A a = (a : A) ^ p := by
  change (Ideal.Quotient.mk P.ideal a = 1 ∧ _) ↔ _
  rw [← Ideal.Quotient.eq, map_one]
  rfl

/-- Paper: BL Proposition 2.3.3, p. 25. The group homomorphism with values
in the additive group of the twist. -/
def logHom (hP : P.IsTransversal) : rankOneUnits P →* Multiplicative hP.twist where
  toFun a := Multiplicative.ofAdd (log hP (a.val : A)
    ((rankOneUnits_def _).mp a.property).1 ((rankOneUnits_def _).mp a.property).2)
  map_one' := congrArg Multiplicative.ofAdd (log_one hP)
  map_mul' a b := congrArg Multiplicative.ofAdd (log_mul hP
    ((rankOneUnits_def _).mp a.property).1 ((rankOneUnits_def _).mp b.property).1
    ((rankOneUnits_def _).mp a.property).2 ((rankOneUnits_def _).mp b.property).2)

theorem logHom_apply (hP : P.IsTransversal) (a : rankOneUnits P) :
    (logHom hP a).toAdd = log hP (a.val : A)
      ((rankOneUnits_def _).mp a.property).1 ((rankOneUnits_def _).mp a.property).2 := by
  rfl

/-- A prism map preserves the congruence to one. -/
theorem map_mem (f : P.Hom Q) (hu : u - 1 ∈ P.ideal) : f u - 1 ∈ Q.ideal := by
  simpa only [map_sub, map_one] using f.map_mem hu

/-- A prism map preserves rank one. -/
theorem map_rank_one (f : P.Hom Q) (hφ : frobenius p A u = u ^ p) :
    frobenius p B (f u) = f u ^ p := by
  rw [← f.map_frobenius, hφ, map_pow]

/-- Paper: BL Remark 2.3.4, p. 25. Naturality for the semilinear map on twists. -/
theorem twistMap_log (f : P.Hom Q) (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (hu : u - 1 ∈ P.ideal) (hφ : frobenius p A u = u ^ p) :
    twistMap f hP hQ (log hP u hu hφ) = log hQ (f u) (map_mem f hu) (map_rank_one f hφ) := by
  apply positive_ext hQ
  intro r
  rw [twistProj_twistMap, log_apply, log_apply, conormalMap_class]
  apply congrArg (toCotangent _)
  apply Subtype.ext
  exact (map_sub f _ _).trans (by rw [map_pow, map_one])

/-- The homomorphism on rank-one principal units induced by a prism map. -/
def mapRankOneUnits (f : P.Hom Q) : rankOneUnits P →* rankOneUnits Q :=
  ((Units.map f.toRingHom.toMonoidHom).comp (rankOneUnits P).subtype).codRestrict
    (rankOneUnits Q) fun a ↦ by
      obtain ⟨ha, hφ⟩ := (rankOneUnits_def _).mp a.property
      exact (rankOneUnits_def _).mpr ⟨map_mem f ha, map_rank_one f hφ⟩

theorem mapRankOneUnits_apply (f : P.Hom Q) (a : rankOneUnits P) :
    ((mapRankOneUnits f a).val : B) = f a.val := by
  rfl

/-- Paper: BL Remark 2.3.4, p. 25. The square on the groups of rank-one
principal units commutes. -/
theorem twistMap_logHom (f : P.Hom Q) (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (a : rankOneUnits P) :
    twistMap f hP hQ (logHom hP a).toAdd = (logHom hQ (mapRankOneUnits f a)).toAdd := by
  rw [logHom_apply, logHom_apply, twistMap_log]
  congr 1

section Ratios

variable {a b c : Aˣ}

/-- The difference of two lifts, divided by the second lift. -/
theorem ratio_sub_one (a b : Aˣ) :
    ((a / b : Aˣ) : A) - 1 = ((a : A) - b) * ↑b⁻¹ := by
  rw [div_eq_mul_inv, Units.val_mul, sub_mul, Units.mul_inv]

theorem ratio_mem (hab : (a : A) - b ∈ P.ideal) : ((a / b : Aˣ) : A) - 1 ∈ P.ideal := by
  rw [ratio_sub_one]
  exact P.ideal.mul_mem_right _ hab

theorem ratio_rank_one (ha : frobenius p A a = (a : A) ^ p)
    (hb : frobenius p A b = (b : A) ^ p) :
    frobenius p A ↑(a / b) = ((a / b : Aˣ) : A) ^ p := by
  rw [div_eq_mul_inv, Units.val_mul]
  exact mul_rank_one ha (eq_on_inv
    ((frobenius p A).toMonoidHom.comp (Units.coeHom A))
    ((powMonoidHom p).comp (Units.coeHom A)) (x := b) hb)

/-- Logarithmic difference of two rank-one units with the same reduction.
Neither lift needs to reduce to one. -/
def logRatio (hP : P.IsTransversal) (a b : Aˣ) (hab : (a : A) - b ∈ P.ideal)
    (ha : frobenius p A a = (a : A) ^ p) (hb : frobenius p A b = (b : A) ^ p) :
    hP.twist :=
  log hP ↑(a / b) (ratio_mem hab) (ratio_rank_one ha hb)

theorem logRatio_def (hP : P.IsTransversal) (hab : (a : A) - b ∈ P.ideal)
    (ha : frobenius p A a = (a : A) ^ p) (hb : frobenius p A b = (b : A) ^ p) :
    logRatio hP a b hab ha hb = log hP ↑(a / b) (ratio_mem hab) (ratio_rank_one ha hb) := by
  rfl

/-- The conormal value of the logarithmic difference is `(a - b) / b`. -/
theorem projection_logRatio (hP : P.IsTransversal) (hab : (a : A) - b ∈ P.ideal)
    (ha : frobenius p A a = (a : A) ^ p) (hb : frobenius p A b = (b : A) ^ p) :
    projection hP (logRatio hP a b hab ha hb) =
      P.ideal.toCotangent ⟨((a : A) - b) * ↑b⁻¹, P.ideal.mul_mem_right _ hab⟩ := by
  rw [logRatio_def, projection_log]
  exact congrArg P.ideal.toCotangent (Subtype.ext (ratio_sub_one a b))

/-- Logarithmic differences satisfy the additive cocycle identity. -/
theorem logRatio_cocycle (hP : P.IsTransversal) (hab : (a : A) - b ∈ P.ideal)
    (hbc : (b : A) - c ∈ P.ideal) (ha : frobenius p A a = (a : A) ^ p)
    (hb : frobenius p A b = (b : A) ^ p) (hc : frobenius p A c = (c : A) ^ p) :
    logRatio hP a b hab ha hb + logRatio hP b c hbc hb hc =
      logRatio hP a c (by simpa only [sub_add_sub_cancel] using P.ideal.add_mem hab hbc) ha hc := by
  rw [logRatio_def, logRatio_def, logRatio_def, ← log_mul]
  congr 1
  exact congrArg Units.val (div_mul_div_cancel a b c)

/-- For principal units the ratio recovers the difference of logarithms. -/
theorem logRatio_eq_sub (hP : P.IsTransversal) (ha : (a : A) - 1 ∈ P.ideal)
    (hb : (b : A) - 1 ∈ P.ideal) (hφ : frobenius p A a = (a : A) ^ p)
    (hψ : frobenius p A b = (b : A) ^ p) :
    logRatio hP a b (by simpa only [sub_sub_sub_cancel_right] using P.ideal.sub_mem ha hb) hφ hψ =
      log hP a ha hφ - log hP b hb hψ := by
  rw [eq_sub_iff_add_eq, logRatio_def, ← log_mul]
  congr 1
  exact congrArg Units.val (div_mul_cancel a b)

/-- Logarithmic differences commute with maps of transversal prisms. -/
theorem twistMap_logRatio (f : P.Hom Q) (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (hab : (a : A) - b ∈ P.ideal) (ha : frobenius p A a = (a : A) ^ p)
    (hb : frobenius p A b = (b : A) ^ p) :
    twistMap f hP hQ (logRatio hP a b hab ha hb) =
      logRatio hQ (Units.map f.toRingHom.toMonoidHom a) (Units.map f.toRingHom.toMonoidHom b)
        (by change f a - f b ∈ _; simpa only [map_sub] using f.map_mem hab)
        (map_rank_one f ha) (map_rank_one f hb) := by
  unfold logRatio
  rw [twistMap_log]
  congr 1
  exact congrArg Units.val (map_div (Units.map f.toRingHom.toMonoidHom) a b)

end Ratios

section BaseChange

variable (f : P.Hom Q)

section Orientation

private theorem image_ideal (d : P.Orientation) : Q.ideal = span {f d.gen} := by
  rw [← f.map_ideal_eq, d.ideal_eq, Ideal.map_span, Set.image_singleton]
  rfl

private theorem cancel_generator (t : Q.Orientation) {b : B}
    (hb : b * t.gen ∈ Q.ideal ^ 2) : b ∈ Q.ideal := by
  rw [t.ideal_eq, span_singleton_pow, mem_span_singleton', pow_two] at hb
  obtain ⟨c, hc⟩ := hb
  rw [t.ideal_eq, mem_span_singleton']
  exact ⟨c, t.isRegular.right ((mul_assoc c t.gen t.gen).trans hc)⟩

end Orientation

variable [IsNoetherianRing B]

/-- For a unit from the base, the inverse scalar extension gives its logarithm
tensored with one. This description requires no choice of basis. -/
theorem baseChange_symm_log_map [IsNoetherianRing A] (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (d : P.Orientation) (hu : u - 1 ∈ P.ideal) (hφ : frobenius p A u = u ^ p) :
    letI _alg := f.toRingHom.toAlgebra
    (baseChange f hP hQ d).symm (log hQ (f u) (map_mem f hu) (map_rank_one f hφ)) =
      (1 : B) ⊗ₜ[A] log hP u hu hφ := by
  let alg := f.toRingHom.toAlgebra
  apply (baseChange f hP hQ d).injective
  rw [LinearEquiv.apply_symm_apply, baseChange_tmul, one_smul, twistMap_log]

/-- Coefficient in the transported basis. The chosen vector `e` in the base
twist must lift the class of the orientation, as supplied by `projection_surjective`. -/
def coordinate (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) :
    hQ.twist ≃ₗ[B] B :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton B _ (twistMap f hP hQ e))
    (lift_bijective hQ ⟨f d.gen, image_ideal f d⟩
      (by rw [projection_twistMap, he, conormalMap_class]; rfl))).symm

/-- Characterization of the transported coordinate by scalar multiplication. -/
theorem coordinate_apply (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    (x : hQ.twist) :
    coordinate f hP hQ d e he x • twistMap f hP hQ e = x :=
  (coordinate f hP hQ d e he).symm_apply_apply x

/-- The normalized tensor representing the logarithm over the base twist. -/
theorem baseChange_symm_log [IsNoetherianRing A] (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    {x : B} (hx : x - 1 ∈ Q.ideal) (hφ : frobenius p B x = x ^ p) :
    letI _alg := f.toRingHom.toAlgebra
    (baseChange f hP hQ d).symm (log hQ x hx hφ) =
      coordinate f hP hQ d e he (log hQ x hx hφ) ⊗ₜ[A] e := by
  let alg := f.toRingHom.toAlgebra
  apply (baseChange f hP hQ d).injective
  rw [LinearEquiv.apply_symm_apply, baseChange_tmul, coordinate_apply]

/-- Modulo the target ideal, the coordinate of the logarithm is `(x - 1) / f(d)`.
Here `c` denotes this exact quotient in the ring, before reduction. -/
theorem coordinate_log_mod (hP : P.IsTransversal) (hQ : Q.IsTransversal) (d : P.Orientation)
    (e : hP.twist) (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    {x : B} (hx : x - 1 ∈ Q.ideal) (hφ : frobenius p B x = x ^ p)
    {c : B} (hc : c * f d.gen = x - 1) :
    coordinate f hP hQ d e he (log hQ x hx hφ) - c ∈ Q.ideal := by
  have h := congrArg (projection hQ) (coordinate_apply f hP hQ d e he (log hQ x hx hφ))
  rw [map_smul, projection_twistMap, he, conormalMap_class, projection_log,
    ← map_smul, toCotangent_eq] at h
  apply cancel_generator (Q := Q) ⟨f d.gen, image_ideal f d⟩
  rw [sub_mul, hc]
  exact h

/-- The reduced coordinate is independent of the lift of the oriented class. -/
theorem coordinate_log_independent_mod (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (d : P.Orientation) (e t : hP.twist)
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    (ht : projection hP t = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    {x : B} (hx : x - 1 ∈ Q.ideal) (hφ : frobenius p B x = x ^ p) :
    Ideal.Quotient.mk Q.ideal (coordinate f hP hQ d e he (log hQ x hx hφ)) =
      Ideal.Quotient.mk Q.ideal (coordinate f hP hQ d t ht (log hQ x hx hφ)) := by
  obtain ⟨c, hc⟩ := mem_span_singleton'.mp ((image_ideal f d).le hx)
  exact (Ideal.Quotient.eq.mpr (coordinate_log_mod f hP hQ d e he hx hφ hc)).trans
    (Ideal.Quotient.eq.mpr (coordinate_log_mod f hP hQ d t ht hx hφ hc)).symm

/-- The normalized logarithmic difference reduces to `c / b` for `a - b = c f(d)`. -/
theorem coordinate_logRatio_mod (hP : P.IsTransversal) (hQ : Q.IsTransversal)
    (d : P.Orientation) (e : hP.twist)
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    {a b : Bˣ} (hab : (a : B) - b ∈ Q.ideal) (ha : frobenius p B a = (a : B) ^ p)
    (hb : frobenius p B b = (b : B) ^ p) {c : B} (hc : c * f d.gen = (a : B) - b) :
    coordinate f hP hQ d e he (logRatio hQ a b hab ha hb) - c * ↑b⁻¹ ∈ Q.ideal := by
  rw [logRatio_def]
  apply coordinate_log_mod
  rw [ratio_sub_one, mul_right_comm, hc]

end BaseChange

end Masullo.ADIV.PrimeComparison.TatePrismaticLog
