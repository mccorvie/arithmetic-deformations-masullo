module

public import Masullo.PartIII.Chapter4.DecalageComparison.Parameters
public import Masullo.PartIII.Chapter4.DivisionSeries

/-! Complete, Part III, Chapter 4, §§III.4.5.2-III.4.5.5, pp. 345-355. The parameters
`u_j, c, J, s, N, Delta_v` of `Masullo.PartIII.Chapter4.DecalageComparison.Parameters`, indexed by
a finite place `v` of a number field through `p = residueChar v`, `e = e_v` and `f = f_v`,
together with the computations of Examples III.4.5.2.2, III.4.5.5.3 and III.4.5.5.4. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain

section PlaceParameters

variable {F : Type} [Field F] [NumberField F]

/-- Paper: Complete §III.4.5.2.1, p. 345. The order `u_j = w_Q(p^j)` of `c_{p^j}` at a place
`w ∣ v`, for `p = residueChar v`, `Q = p^{f_v}`. -/
@[expose] def placeOrderU (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) : ℕ :=
  placeU (residueChar v) (v.asIdeal.inertiaDeg ℤ) j

/-- Characterizing equation for `placeOrderU`. -/
theorem placeOrderU_def (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    placeOrderU v j = placeU (residueChar v) (v.asIdeal.inertiaDeg ℤ) j := by rfl

/-- Paper: Complete §III.4.5.2.2, p. 345. The torsion exponent `c` at `v`. -/
@[expose] def placeExponentC (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  placeC (v.asIdeal.ramificationIdx ℤ) (v.asIdeal.inertiaDeg ℤ)

/-- Characterizing equation for `placeExponentC`. -/
theorem placeExponentC_def (v : HeightOneSpectrum (𝓞 F)) :
    placeExponentC v = placeC (v.asIdeal.ramificationIdx ℤ) (v.asIdeal.inertiaDeg ℤ) := by rfl

/-- Paper: Complete §III.4.5.2.2, p. 345. The index `J` at `v`. -/
@[expose] def placeIndexJ (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  placeJ (residueChar v) (v.asIdeal.ramificationIdx ℤ) (v.asIdeal.inertiaDeg ℤ)

/-- Characterizing equation for `placeIndexJ`. -/
theorem placeIndexJ_def (v : HeightOneSpectrum (𝓞 F)) :
    placeIndexJ v =
      placeJ (residueChar v) (v.asIdeal.ramificationIdx ℤ) (v.asIdeal.inertiaDeg ℤ) := by rfl

/-- Paper: Complete §III.4.5.2.2, p. 345. The exponent `s = u_J` at `v`. -/
@[expose] def placeExponentS (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  placeS (residueChar v) (v.asIdeal.ramificationIdx ℤ) (v.asIdeal.inertiaDeg ℤ)

/-- Characterizing equation for `placeExponentS`. -/
theorem placeExponentS_def (v : HeightOneSpectrum (𝓞 F)) :
    placeExponentS v =
      placeS (residueChar v) (v.asIdeal.ramificationIdx ℤ) (v.asIdeal.inertiaDeg ℤ) := by rfl

/-- Paper: Complete §III.4.5.3.1, p. 348. The exponent `N = max(c, s)` at `v`. -/
@[expose] def placeExponentN (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  placeN (residueChar v) (v.asIdeal.ramificationIdx ℤ) (v.asIdeal.inertiaDeg ℤ)

/-- Characterizing equation for `placeExponentN`. -/
theorem placeExponentN_def (v : HeightOneSpectrum (𝓞 F)) :
    placeExponentN v =
      placeN (residueChar v) (v.asIdeal.ramificationIdx ℤ) (v.asIdeal.inertiaDeg ℤ) := by rfl

/-- Paper: Complete §III.4.5.5.2, p. 354. The difference of exponents `Δ_v = e J - s` at `v`. -/
@[expose] def placeDeltaV (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  placeDelta (residueChar v) (v.asIdeal.ramificationIdx ℤ) (v.asIdeal.inertiaDeg ℤ)

/-- Characterizing equation for `placeDeltaV`. -/
theorem placeDeltaV_def (v : HeightOneSpectrum (𝓞 F)) :
    placeDeltaV v =
      placeDelta (residueChar v) (v.asIdeal.ramificationIdx ℤ) (v.asIdeal.inertiaDeg ℤ) := by rfl

/-- Paper: Complete §III.4.5.5.4 (last paragraph), p. 355. At a place of local degree one all
four parameters vanish. -/
theorem placeParameters_of_localDegree_one (v : HeightOneSpectrum (𝓞 F))
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 1) :
    (placeIndexJ v, placeExponentS v, placeExponentN v, placeDeltaV v) = (0, 0, 0, 0) := by
  rw [placeIndexJ_def, placeExponentS_def, placeExponentN_def, placeDeltaV_def, he, hf]
  exact placeParameters_one_one (residueChar_prime v)

/-- Paper: Complete Example III.4.5.5.3 ("An unramified place of higher residue degree"),
p. 355. For `e_v = 1` and `f_v > 1` one has `J = f`, `s = N = 1` and `Δ_v = f - 1`, so that the
comparison of Theorem III.4.5.5.1 reads `Lη_p gr^m 𝒢_w ≃ Lη_{p^f} gr^m_h 𝒞_{G,g,w}`. -/
theorem placeParameters_unramified_higher_degree (v : HeightOneSpectrum (𝓞 F))
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : 1 < v.asIdeal.inertiaDeg ℤ) :
    (placeIndexJ v, placeExponentS v, placeExponentN v, placeDeltaV v) =
      (v.asIdeal.inertiaDeg ℤ, 1, 1, v.asIdeal.inertiaDeg ℤ - 1) := by
  rw [placeIndexJ_def, placeExponentS_def, placeExponentN_def, placeDeltaV_def, he]
  exact placeParameters_unramified (residueChar_prime v) hf

/-- Paper: Complete Example III.4.5.5.4 ("A totally ramified quadratic place"), p. 355, and
Example III.4.5.2.2 ("A ramified quadratic place"), p. 347. For `e_v = 2` and `f_v = 1` one has
`J = s = N = Δ_v = 1`, also for `p = 2`; the comparison of Theorem III.4.5.5.1 reads
`Lη_ϖ gr^m 𝒢_w ≃ Lη_p gr^m_h 𝒞_{G,g,w}`, and the summand of forms in Theorem III.4.5.2.1 is
`(Ω•_{R_1/V}, ϖ d)`. -/
theorem placeParameters_totallyRamified_quadratic (v : HeightOneSpectrum (𝓞 F))
    (he : v.asIdeal.ramificationIdx ℤ = 2) (hf : v.asIdeal.inertiaDeg ℤ = 1) :
    (placeIndexJ v, placeExponentS v, placeExponentN v, placeDeltaV v) = (1, 1, 1, 1) := by
  rw [placeIndexJ_def, placeExponentS_def, placeExponentN_def, placeDeltaV_def, he, hf]
  exact placeParameters_quadratic (residueChar_prime v)

/-- Paper: Complete Proposition III.4.5.5.2, (III.4.5.5.8), p. 355. The minimal order `a_t` at the
place `v` of the coefficients of the boundary `Δ_{p^t}` in polynomial weight `p^t`. -/
@[expose] def placeMinOrderA (v : HeightOneSpectrum (𝓞 F)) (t : ℕ) : ℕ :=
  placeA (residueChar v) (v.asIdeal.ramificationIdx ℤ) (v.asIdeal.inertiaDeg ℤ) t

/-- Characterizing equation for `placeMinOrderA`. -/
theorem placeMinOrderA_def (v : HeightOneSpectrum (𝓞 F)) (t : ℕ) :
    placeMinOrderA v t =
      placeA (residueChar v) (v.asIdeal.ramificationIdx ℤ) (v.asIdeal.inertiaDeg ℤ) t := by rfl

/-- Paper: Complete Proposition III.4.5.5.2, (III.4.5.5.6) and (III.4.5.5.9), p. 355. For `t ≥ J`
the minimal order in polynomial weight `p^t` is `a_t = e t - Δ_v`: the first cohomology of the
completed ramified crystalline diagonal in that weight is `V/ϖ^{e t - Δ_v}`, against `V/ϖ^{e t}`
for the ordinary de Rham complex, and the comparison `ε` of (III.4.5.1.5) is multiplication by
`ϖ^{Δ_v}` up to a unit in these coordinates. -/
theorem placeMinOrderA_eq (v : HeightOneSpectrum (𝓞 F))
    (he : 0 < v.asIdeal.ramificationIdx ℤ) (hf : 0 < v.asIdeal.inertiaDeg ℤ) {t : ℕ}
    (ht : placeIndexJ v ≤ t) :
    placeMinOrderA v t = v.asIdeal.ramificationIdx ℤ * t - placeDeltaV v := by
  rw [placeMinOrderA_def, placeDeltaV_def]
  exact placeA_eq (residueChar_prime v) he hf (by rwa [placeIndexJ_def] at ht)

/-- Paper: Complete §III.4.5.5.3, last paragraph, p. 355. After the décalages of
Theorem III.4.5.5.1 the two lengths of (III.4.5.5.6) agree: `a_t - N = e t - (N + Δ_v)`. -/
theorem placeMinOrderA_sub_placeExponentN (v : HeightOneSpectrum (𝓞 F))
    (he : 0 < v.asIdeal.ramificationIdx ℤ) (hf : 0 < v.asIdeal.inertiaDeg ℤ) {t : ℕ}
    (ht : placeIndexJ v ≤ t) :
    placeMinOrderA v t - placeExponentN v =
      v.asIdeal.ramificationIdx ℤ * t - (placeExponentN v + placeDeltaV v) := by
  rw [placeMinOrderA_eq v he hf ht]
  omega

/-- Paper: Complete Proposition III.4.5.5.2, (III.4.5.5.6)–(III.4.5.5.9), p. 355. The exponent
bookkeeping for the induced map on `H¹` in weight `p^t`, `t ≥ J`: the source has length
`a_t = e t - Δ_v` and the target length is `a_t + Δ_v = e t` (that of the ordinary de Rham
complex), so that `weightComparison ϖ (placeMinOrderA v t) (placeDeltaV v) ε₁` is the statement
that the induced map is multiplication by `u ϖ^{Δ_v}`. This is the numerical side only: the map
`ε₁` itself is not formalized (see `weightComparison`). -/
theorem placeWeightComparison_exponent (v : HeightOneSpectrum (𝓞 F))
    (he : 0 < v.asIdeal.ramificationIdx ℤ) (hf : 0 < v.asIdeal.inertiaDeg ℤ) {t : ℕ}
    (ht : placeIndexJ v ≤ t) :
    placeMinOrderA v t + placeDeltaV v = v.asIdeal.ramificationIdx ℤ * t := by
  have h := placeMinOrderA_eq v he hf ht
  have hle : placeDeltaV v ≤ v.asIdeal.ramificationIdx ℤ * t := by
    rw [placeDeltaV_def, placeDelta_def]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ht)
  omega


end PlaceParameters

end Masullo.ADIII
