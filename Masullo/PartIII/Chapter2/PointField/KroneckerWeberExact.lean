module

public import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField
public import Masullo.PartIII.Chapter2.PointField.Interfaces
import Masullo.PartIII.Chapter2.PointField.KroneckerWeber
import Mathlib.RingTheory.Etale.Field
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

section LocalPoints

universe uF uH

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}

local notation "Support" => {v : HeightOneSpectrum (𝓞 F) // v.asIdeal ∣ I.val}

/-- Paper: Complete Theorem III.2.2.2.1, p. 258. The exponent of a prime in the support of
the finite modulus, as a positive natural number for the prime-power division scheme. -/
@[expose] def divisionLevelExponent (v : Support) : ℕ+ :=
  ⟨multiplicity v.val.asIdeal I.val, multiplicity_pos_of_dvd v.property
    (Ideal.finiteMultiplicity v.val.isPrime.ne_top (mem_nonZeroDivisors_iff_ne_zero.mp I.property))⟩

/-- Paper: Complete Theorem III.2.2.2.1, p. 258. Geometric points of the generic fibre of
the finite prime-power division scheme at the chosen completion. -/
@[expose] def LocalDivisionGeometricPoints (M : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) (m : ℕ+) : Type _ :=
  (w.adicCompletion H ⊗[w.adicCompletionIntegers H]
    (PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m)) →ₐ[w.adicCompletion H]
      AlgebraicClosure (w.adicCompletion H)

variable (M : IntegralModel c) {places : DivisionPlaces H I S}

local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Theorem III.2.2.2.1, p. 258. A division tuple chooses one geometric
point in each local generic fibre, including points of smaller order. -/
@[expose] def DivisionPointTuple
    (localGround : ∀ v : Support, LocalGround g v.val (places.above v)) : Type _ :=
  ∀ v : Support, LocalDivisionGeometricPoints M (localGround v) (divisionLevelExponent v)

/-- Paper: Complete Theorem III.2.2.2.1, p. 258. A choice of one generator in each local
division module, with generation measured by the scalar action of the formal module. -/
structure LocalDivisionGenerators
    (localGround : ∀ v : Support, LocalGround g v.val (places.above v)) where
  point : DivisionPointTuple M localGround
  generates (v : Support) (Q : LocalDivisionGeometricPoints M (localGround v) (divisionLevelExponent v)) :
    ∃ a : 𝓞 F, IsScalarDivisionPoint M (localGround v) (divisionLevelExponent v) _ a (point v) Q

/-- Paper: Complete Theorem III.2.2.2.1, p. 258. The independent choices of local generators
exist at every finite modulus, with an empty family at the unit ideal. -/
theorem localDivisionGenerators_nonempty
    (localGround : ∀ v : Support, LocalGround g v.val (places.above v)) :
    Nonempty (LocalDivisionGenerators M localGround) := by
  choose point generates _ using fun v : Support ↦
    divisionPoints_freeRankOne M (localGround v) (divisionLevelExponent v)
      (AlgebraicClosure ((places.above v).adicCompletion H))
  exact ⟨⟨point, generates⟩⟩

variable {X : Type*} [CommRing X] [Algebra (𝓞 H) X]
variable {Ω : Type*} [Field Ω] [Algebra H Ω] [IsAlgClosure H Ω]

local notation "Generic" => H ⊗[𝓞 H] X
local notation "GeometricPoint" => Generic →ₐ[H] Ω

/-- Paper: Complete Theorem III.2.2.2.1, p. 258. Clause c5 uses one quotient map from the
actual signed division tuples to the geometric points. Its fibres are the diagonal global
unit orbits. Every choice of local generators gives residue coordinates on the same quotient
map, and a choice of generators realizes the model's Frobenius labels. -/
structure SignedDivisionPointIdentification
    (localGround : ∀ v : Support, LocalGround g v.val (places.above v))
    (fiber : SignedGenericFiber c I S Generic Ω) where
  pointOf : DivisionPointTuple M localGround → Signs → GeometricPoint
  pointOf_surjective : ∀ P, ∃ (Q : DivisionPointTuple M localGround) (t : Signs), pointOf Q t = P
  pointOf_eq_iff (P Q : DivisionPointTuple M localGround) (t u : Signs) :
    pointOf P t = pointOf Q u ↔
      ∃ e : (𝓞 F)ˣ, (∀ v : Support,
        IsScalarDivisionPoint M (localGround v) (divisionLevelExponent v) _ (e : 𝓞 F) (P v) (Q v)) ∧
        (signedUnitHom I S e).2 * t = u
  coordinates : LocalDivisionGenerators M localGround → GeometricPoint ≃ SignedOrbits I S
  scalar_representative (b : LocalDivisionGenerators M localGround) (Q : DivisionPointTuple M localGround) :
    ∃ a : 𝓞 F, ∀ v : Support,
      IsScalarDivisionPoint M (localGround v) (divisionLevelExponent v) _ a (b.point v) (Q v)
  coordinates_apply (b : LocalDivisionGenerators M localGround) (a : 𝓞 F)
      (Q : DivisionPointTuple M localGround) (t : Signs)
      (hQ : ∀ v : Support,
        IsScalarDivisionPoint M (localGround v) (divisionLevelExponent v) _ a (b.point v) (Q v)) :
    coordinates b (pointOf Q t) = SignedOrbits.mk I S (Ideal.Quotient.mk I.val a, t)
  normalizedGenerators : LocalDivisionGenerators M localGround
  coordinates_normalized : coordinates normalizedGenerators = fiber.label

section ScalarCoordinates

open PowerSeries

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {s : LocalGround g v w} {m : ℕ+}
variable {L : Type*} [Field L] [Algebra (w.adicCompletion H) L]

local notation "Rw" => w.adicCompletionIntegers H
local notation "Lw" => w.adicCompletion H
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m
local notation "Point" => (Lw ⊗[Rw] D) →ₐ[Lw] L

private theorem kwe342_scalar_one (P : Point) : IsScalarDivisionPoint M s m L 1 P P := by
  rw [isScalarDivisionPoint_iff, M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries,
    PowerSeries.map_X]
  rfl

private theorem kwe342_scalar_mul {a b : 𝓞 F} {P Q T : Point}
    (hQ : IsScalarDivisionPoint M s m L a P Q) (hT : IsScalarDivisionPoint M s m L b Q T) :
    IsScalarDivisionPoint M s m L (b * a) P T := by
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s m
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  let α := algebraMap (𝓞 F) (v.adicCompletionIntegers F)
  -- Scalar substitution preserves the ideal of the torsion scheme.
  let sub : PowerSeries Rw →ₐ[Rw] PowerSeries Rw :=
    PowerSeries.substAlgHom (ρ.act (α a)).hasSubst
  have hle : M.divisionIdeal s m ≤ (M.divisionIdeal s m).comap sub := by
    rw [hspan π hπ, Ideal.span_le]
    rintro x (rfl : x = _)
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
    change (ρ.act (π ^ (m : ℕ))).toPowerSeries ∣
      sub (ρ.act (π ^ (m : ℕ))).toPowerSeries
    rw [show sub _ = _ from congrFun (PowerSeries.coe_substAlgHom (ρ.act (α a)).hasSubst) _,
      ← ρ.act_mul_toPowerSeries]
    exact ρ.act_dvd_act_of_dvd (Dvd.intro _ rfl)
  let Q' := P.comp (Algebra.TensorProduct.map (AlgHom.id Lw Lw)
    (Ideal.quotientMapₐ (M.divisionIdeal s m) sub hle))
  have heval (f : PowerSeries Rw) : Q' (1 ⊗ₜ Ideal.Quotient.mk _ f) =
      P (1 ⊗ₜ Ideal.Quotient.mk _ (f.subst (ρ.act (α a)).toPowerSeries)) := by
    simp only [Q', sub, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, PowerSeries.coe_substAlgHom]
  have hQ' : IsScalarDivisionPoint M s m L a P Q' := by
    rw [isScalarDivisionPoint_iff, divisionPointCoord, heval,
      PowerSeries.subst_X (ρ.act (α a)).hasSubst, hρ a]
  obtain ⟨U, -, hU⟩ := existsUnique_isScalarDivisionPoint M s m L a P
  have hQQ' := (hU Q hQ).trans (hU Q' hQ').symm
  rw [isScalarDivisionPoint_iff, hQQ', heval, ← hρ b, ← ρ.act_mul_toPowerSeries,
    ← map_mul, hρ (b * a)] at hT
  exact hT

private theorem kwe342_crt :
    ∃ e : (𝓞 F ⧸ I.val) ≃+* (∀ v : Support, 𝓞 F ⧸ v.val.asIdeal ^ (divisionLevelExponent v : ℕ)),
      ∀ a : 𝓞 F, e (Ideal.Quotient.mk _ a) = fun _ ↦ Ideal.Quotient.mk _ a := by
  let J (v : Support) := v.val.asIdeal ^ (divisionLevelExponent v : ℕ)
  have hI : I.val ≠ 0 := nonZeroDivisors.ne_zero I.property
  have hfin : Finite Support := (Ideal.finite_factors hI).to_subtype
  have hcop : Pairwise (fun i j ↦ IsCoprime (J i) (J j)) := fun i j hij ↦
    HeightOneSpectrum.isCoprime_pow_of_ne i.val j.val (Subtype.val_injective.ne hij) _ _
  have hInf : I.val = ⨅ v : Support, J v := by
    refine (Ideal.iInf_maxPowDividing_eq hI).symm.trans ?_
    apply le_antisymm
    · exact le_iInf fun v ↦ iInf_le (fun w ↦ w.maxPowDividing I.val) v.val
    · refine le_iInf fun v ↦ ?_
      by_cases hv : v.asIdeal ∣ I.val
      · exact iInf_le J ⟨v, hv⟩
      · rw [v.maxPowDividing_eq_pow_multiplicity,
          (multiplicity_eq_zero (FiniteMultiplicity.of_prime_left v.prime hI)).mpr hv,
          pow_zero, Ideal.one_eq_top]
        exact le_top
  refine ⟨(Ideal.quotEquivOfEq hInf).trans (Ideal.quotientInfRingEquivPiQuotient J hcop), ?_⟩
  intro a
  exact Ideal.quotientInfRingEquivPiQuotient_mk_eq hcop a

end ScalarCoordinates

section DivisionCharts

local notation "Res" => 𝓞 F ⧸ I.val
local notation "res" => Ideal.Quotient.mk I.val

private theorem kwe342_scalar_representative
    (localGround : ∀ v : Support, LocalGround g v.val (places.above v))
    (b : LocalDivisionGenerators M localGround)
    (Q : DivisionPointTuple M localGround) : ∃ a : 𝓞 F, ∀ v : Support,
      IsScalarDivisionPoint M (localGround v) (divisionLevelExponent v) _ a (b.point v) (Q v) := by
  obtain ⟨e, he⟩ := kwe342_crt (I := I)
  choose a ha using fun v : Support ↦ b.generates v (Q v)
  obtain ⟨x, hx⟩ := e.surjective (fun v ↦ Ideal.Quotient.mk _ (a v))
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨d, fun v ↦ ?_⟩
  obtain ⟨P, hg, hf⟩ := divisionPoints_freeRankOne M (localGround v) (divisionLevelExponent v)
    (AlgebraicClosure ((places.above v).adicCompletion H))
  obtain ⟨k, hk⟩ := hg (b.point v)
  have h₁ := kwe342_scalar_mul M hk (ha v)
  obtain ⟨T, hT, -⟩ := existsUnique_isScalarDivisionPoint M (localGround v) (divisionLevelExponent v)
    _ d (b.point v)
  have h₂ := kwe342_scalar_mul M hk hT
  have hm := congrFun (hx.symm.trans (he d)) v
  have heq : Ideal.Quotient.mk (v.val.asIdeal ^ (divisionLevelExponent v : ℕ)) (a v * k) =
      Ideal.Quotient.mk _ (d * k) := by
    rw [map_mul, map_mul, hm]
  have h' := (hf _ _ _ h₁).mpr (Ideal.Quotient.eq.mp heq)
  obtain ⟨U, -, hU⟩ := existsUnique_isScalarDivisionPoint M (localGround v) (divisionLevelExponent v)
    _ (d * k) P
  rwa [(hU T h₂).trans (hU (Q v) h').symm] at hT

private theorem kwe342_identification
    (localGround : ∀ v : Support, LocalGround g v.val (places.above v))
    (fiber : SignedGenericFiber c I S Generic Ω) :
    Nonempty (SignedDivisionPointIdentification (I := I) (places := places) (X := X) (Ω := Ω)
      M localGround fiber) := by
  obtain ⟨e, he⟩ := kwe342_crt (I := I)
  choose P hgen hfree using fun v : Support ↦
    divisionPoints_freeRankOne M (localGround v) (divisionLevelExponent v)
      (AlgebraicClosure ((places.above v).adicCompletion H))
  let b₀ : LocalDivisionGenerators M localGround := ⟨P, hgen⟩
  choose a ha using kwe342_scalar_representative M localGround b₀
  have hres (Q : DivisionPointTuple M localGround) (d : 𝓞 F) :
      (∀ v : Support, IsScalarDivisionPoint M (localGround v) (divisionLevelExponent v) _
        d (P v) (Q v)) ↔ res (a Q) = res d := by
    rw [← e.injective.eq_iff, he, he, funext_iff]
    exact forall_congr' fun v ↦ (hfree v _ _ _ (ha Q v)).trans Ideal.Quotient.eq.symm
  -- Use the reference generators to transport the model's Frobenius labels to tuples.
  let pointOf (Q : DivisionPointTuple M localGround) (t : Signs) :=
    fiber.label.symm (SignedOrbits.mk I S (res (a Q), t))
  have hl (Q : DivisionPointTuple M localGround) (t : Signs) :
      fiber.label (pointOf Q t) = SignedOrbits.mk I S (res (a Q), t) :=
    fiber.label.apply_symm_apply _
  -- A second family of generators differs from the reference family by a residue unit.
  have hunit (b : LocalDivisionGenerators M localGround) : IsUnit (res (a b.point)) := by
    obtain ⟨d, hd⟩ := kwe342_scalar_representative M localGround b P
    have h := (hres P (d * a b.point)).mp fun v ↦ kwe342_scalar_mul M (ha b.point v) (hd v)
    have ho := (hres P 1).mp fun v ↦ kwe342_scalar_one M (P v)
    rw [map_mul] at h
    rw [map_one] at ho
    exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.symm.trans ho)
  let u (b : LocalDivisionGenerators M localGround) := (hunit b).unit
  let twist (b : LocalDivisionGenerators M localGround) := orbitTranslatePerm I S (u b, 1)
  have htwist (b : LocalDivisionGenerators M localGround) (x : Res) (t : Signs) :
      twist b (SignedOrbits.mk I S (x, t)) = SignedOrbits.mk I S (res (a b.point) * x, t) := by
    exact (orbitTranslate_mk I S (u b, 1) (x, t)).trans
      (congrArg (SignedOrbits.mk I S)
        (Prod.ext (congrArg (· * x) (IsUnit.unit_spec _)) (one_mul t)))
  refine ⟨⟨pointOf, ?_, ?_, fun b ↦ fiber.label.trans (twist b).symm,
    kwe342_scalar_representative M localGround, ?_, b₀, ?_⟩⟩
  · intro Q
    obtain ⟨⟨x, t⟩, hx⟩ := SignedOrbits.mk_surjective I S (fiber.label Q)
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
    choose T hT _ using fun v : Support ↦ existsUnique_isScalarDivisionPoint M (localGround v)
      (divisionLevelExponent v) (AlgebraicClosure ((places.above v).adicCompletion H)) d (P v)
    exact ⟨T, t, fiber.label.injective ((hl T t).trans
      ((congrArg (fun r ↦ SignedOrbits.mk I S (r, t)) ((hres T d).mp hT)).trans hx))⟩
  · intro Q T t z
    rw [← fiber.label.injective.eq_iff, hl, hl]
    refine (SignedOrbits.mk_eq_mk_iff I S _ _).trans ?_
    refine exists_congr fun ε ↦ ?_
    have heq : (∀ v : Support, IsScalarDivisionPoint M (localGround v)
        (divisionLevelExponent v) _ (ε : 𝓞 F) (Q v) (T v)) ↔
        res (a T) = res ((ε : 𝓞 F) * a Q) := by
      constructor
      · intro h
        exact (hres _ _).mp fun v ↦ kwe342_scalar_mul M (ha Q v) (h v)
      · intro h v
        obtain ⟨U, hU, -⟩ := existsUnique_isScalarDivisionPoint M (localGround v)
          (divisionLevelExponent v) _ (ε : 𝓞 F) (Q v)
        have h₁ := kwe342_scalar_mul M (ha Q v) hU
        have h₂ := (hres _ _).mpr h v
        obtain ⟨V, -, hV⟩ := existsUnique_isScalarDivisionPoint M (localGround v)
          (divisionLevelExponent v) _ ((ε : 𝓞 F) * a Q) (P v)
        rwa [(hV U h₁).trans (hV (T v) h₂).symm] at hU
    rw [heq, map_mul, Prod.mk.injEq]
    exact and_congr_left fun _ ↦ eq_comm
  · intro b d Q t hQ
    apply (twist b).injective
    have hmul : res (a Q) = res (a b.point) * res d := by
      rw [(hres _ _).mp (fun v ↦ kwe342_scalar_mul M (ha b.point v) (hQ v)), mul_comm d, map_mul]
    exact ((twist b).apply_symm_apply (fiber.label (pointOf Q t))).trans
      ((hl Q t).trans ((congrArg (fun x ↦ SignedOrbits.mk I S (x, t)) hmul).trans
        (htwist b (res d) t).symm))
  · have h : u b₀ = 1 := Units.ext
      ((IsUnit.unit_spec _).trans (((hres P 1).mp
        (fun v ↦ kwe342_scalar_one M (P v))).trans (map_one res)))
    have ht : twist b₀ = 1 := by
      simp only [twist, h, ← Prod.one_eq_mk, map_one]
    rw [ht]
    rfl

end DivisionCharts

/-- Paper: Complete Theorem III.2.2.2.1, p. 258. Clause c5 identifies the geometric points
of the generic fibre of the finite flat signed orbit scheme using generators of the local
division modules, at any choice of the places above the finite level.
Forward proof: Masullo.PartIII.Chapter2.FiniteFlatScheme.InvariantOrders. -/
theorem signedOrbitModel_exists_with_divisionCoordinates
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ∃ (X : Type uH) (_ : CommRing X) (_ : Algebra (𝓞 H) X),
      Module.Finite (𝓞 H) X ∧ Module.Flat (𝓞 H) X ∧
      (∃ fiber : SignedGenericFiber c I S (H ⊗[𝓞 H] X) (AlgebraicClosure H),
        ∀ (places : DivisionPlaces H I S)
          (localGround : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v.asIdeal ∣ I.val},
            LocalGround g v.val (places.above v)),
          Nonempty (SignedDivisionPointIdentification M localGround fiber)) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)),
        w.asIdeal.LiesOver v.asIdeal → ¬ v.asIdeal ∣ I.val →
        let Bq := Localization.AtPrime w.asIdeal
        Algebra.Etale Bq (Bq ⊗[𝓞 H] X)) ∧
      ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
        (s : LocalGround g v w) (m : ℕ+) (J : (Ideal (𝓞 F))⁰),
        I = primeIdeal v ^ (m : ℕ) * J → ¬ v.asIdeal ∣ J.val →
        IsCompletedOrbitOrder I S M s m J X := by
  obtain ⟨X, _, _, hfin, hflat, ⟨fiber⟩, het, hlocal⟩ := signedOrbitModel_exists M I S
  exact ⟨X, inferInstance, inferInstance, hfin, hflat,
    ⟨fiber, fun _ loc ↦ kwe342_identification M loc fiber⟩, het, hlocal⟩

end LocalPoints

-- The Frobenius comparison from KroneckerWeber is private there.
section AnnihilatorFrobenius

open scoped Pointwise
open NumberField.Chebotarev

variable {H Ω : Type*} [Field H] [NumberField H] [Field Ω] [Algebra H Ω] [IsAlgClosure H Ω]

private theorem kw336_frobeniusAbove_class (E : IntermediateField H Ω) [NumberField E] [IsGalois H E]
    (σ : Gal(Ω/H)) (w : HeightOneSpectrum (𝓞 H)) (hσ : IsFrobeniusAbove σ w)
    (hw : w ∉ ramifiedPrimes H E) :
    w ∈ frobeniusPrimeSet H E (ConjClasses.mk (AlgEquiv.restrictNormalHom E σ)) := by
  rw [mem_ramifiedPrimes_iff, not_not] at hw
  obtain ⟨Q, hQ, hwQ, hσQ⟩ := hσ
  let j : 𝓞 E →ₐ[𝓞 H] integralClosure (𝓞 H) Ω :=
    ((E.val.restrictScalars (𝓞 H)).comp (IsScalarTower.toAlgHom (𝓞 H) (𝓞 E) E)).codRestrict
      _ fun y ↦ ((y.isIntegral_coe.map (E.val.restrictScalars ℤ)).tower_top : IsIntegral (𝓞 H) _)
  have hj (y : 𝓞 E) : j (AlgEquiv.restrictNormalHom E σ • y) = σ • j y :=
    Subtype.ext (AlgEquiv.restrictNormalHom_apply E σ y)
  have := Ideal.comap_liesOver Q w.asIdeal j
  apply mem_frobeniusPrimeSet_mk_of_isArithFrobAt hw (Q.comap j)
  intro y
  rw [← Ideal.over_def (Q.comap j) w.asIdeal, Ideal.mem_comap,
    MulSemiringAction.toAlgHom_apply, map_sub, map_pow, hj, Ideal.over_def Q w.asIdeal]
  exact hσQ _

-- On each finite Galois quotient Chebotarev gives the desired conjugacy class.
-- Conjugating the prime upstairs realizes the prescribed element of that class.
private theorem kw336_dense_frobeniusAbove (T : Set (HeightOneSpectrum (𝓞 H))) (hT : T.Finite) :
    Dense {σ : Gal(Ω/H) | ∃ w ∉ T, IsFrobeniusAbove σ w} := by
  refine dense_iff_inter_open.mpr fun U hU ⟨σ, hσ⟩ ↦ ?_
  have h1 : (1 : Gal(Ω/H)) ∈ (fun x ↦ σ * x) ⁻¹' U := by rwa [Set.mem_preimage, mul_one]
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal H Ω _).mp
    ((hU.preimage (continuous_const_mul σ)).mem_nhds h1)
  have : NumberField E := NumberField.of_module_finite H E
  have : IsGalois H E := .mk
  obtain ⟨w, hw, hwT⟩ := (infinite_frobeniusPrimeSet H E
    (ConjClasses.mk (AlgEquiv.restrictNormalHom E σ))).exists_notMem_finite hT
  obtain ⟨δ, hδ⟩ := exists_isFrobeniusAbove (Ω := Ω) w
  have he : ConjClasses.mk (AlgEquiv.restrictNormalHom E δ) =
      ConjClasses.mk (AlgEquiv.restrictNormalHom E σ) := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_frobeniusPrimeSet hne)
      (kw336_frobeniusAbove_class E δ w hδ fun h ↦
        frobeniusPrimeSet_subset_compl_ramifiedPrimes _ hw h) hw
  obtain ⟨γ, hγ⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω γ
  obtain ⟨Q, hQ, hwQ, hδQ⟩ := hδ
  refine ⟨τ * δ * τ⁻¹, ?_, w, hwT, τ • Q, ?_, ?_, hδQ.conj τ⟩
  · have hmem : σ⁻¹ * (τ * δ * τ⁻¹) ∈ E.fixingSubgroup := by
      rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv,
        inv_mul_eq_one, map_mul, map_mul, map_inv]
      exact hγ.symm
    have h := Set.mem_preimage.mp (hE hmem)
    rwa [mul_inv_cancel_left] at h
  · rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isPrime _ _
  · rw [Ideal.liesOver_iff, Ideal.under_smul]
    exact hwQ.over

end AnnihilatorFrobenius

section AnnihilatorLabels

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
variable {A : Type*} [CommRing A] [Algebra H A]
variable {Ω : Type*} [Field Ω] [Algebra H Ω] [IsAlgClosure H Ω]
variable {ρ : Gal(Ω/H) →* SignedResidueClass I S}

private theorem kw336_frobeniusAbove_integers (w : HeightOneSpectrum (𝓞 H)) (σ : Gal(Ω/H))
    (hσ : IsFrobeniusAbove σ w) :
    ∃ W : Ideal (𝓞 Ω), W.IsPrime ∧ W.LiesOver w.asIdeal ∧
      (RingOfIntegers.mapAlgEquiv σ).toAlgHom.IsArithFrobAt W := by
  obtain ⟨Q, hQ, hwQ, hσQ⟩ := hσ
  let j : 𝓞 Ω →ₐ[𝓞 H] integralClosure (𝓞 H) Ω :=
    (IsScalarTower.toAlgHom (𝓞 H) (𝓞 Ω) Ω).codRestrict _ fun x ↦ x.isIntegral_coe.tower_top
  have hj : (Q.comap j).LiesOver w.asIdeal := Ideal.comap_liesOver Q _ j
  refine ⟨Q.comap j, Ideal.comap_isPrime _ _, hj, fun y ↦ ?_⟩
  rw [← Ideal.over_def (Q.comap j) w.asIdeal, Ideal.mem_comap, map_sub, map_pow,
    Ideal.over_def Q w.asIdeal]
  exact hσQ (j y)

private theorem kw336_normParameter_unit (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val)
    {ξ : 𝓞 F} {n : ℕ} (hspan : Ideal.span {ξ} = v.asIdeal ^ n) :
    (ξ : F) ≠ 0 ∧ IsUnit (Ideal.Quotient.mk I.val ξ) := by
  constructor
  · intro h
    have hz := RingOfIntegers.coe_injective (K := F) (h.trans (map_zero _).symm)
    exact pow_ne_zero n (show v.asIdeal ≠ 0 from v.ne_bot)
      (hspan.symm.trans (Ideal.span_singleton_eq_bot.mpr hz))
  have hc : IsCoprime (Ideal.span {ξ}) I.val := by
    rw [hspan]
    exact (primeIdeal_isCoprime_of_not_dvd v hv).pow_left
  obtain ⟨y, hy, z, hz, hyz⟩ := Ideal.isCoprime_iff_exists.mp hc
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I.val t) ?_
  rw [← map_mul, mul_comm, ← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq,
      eq_neg_of_add_eq_zero_left (show t * ξ - 1 + z = 0 by linear_combination hyz)]
  exact I.val.neg_mem hz

private theorem kw336_label_at_frobenius (X : SignedGenericFiber c I S A Ω)
    (w : HeightOneSpectrum (𝓞 H)) (hw : ¬ w.asIdeal ∣ (extendedLevel H I).val)
    (σ : Gal(Ω/H)) (hσ : IsFrobeniusAbove σ w)
    (hwρ : ∀ h, ρ σ = normCharacter I S g ⟨FractionalIdeal.mk0 H (primeIdeal w), h⟩)
    (P : A →ₐ[H] Ω) :
    X.label (σ.toAlgHom.comp P) = orbitGaloisAction I S ρ σ (X.label P) := by
  let v := w.under (𝓞 F)
  have hv : ¬ v.asIdeal ∣ I.val := fun h ↦
    hw (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr (Ideal.dvd_iff_le.mp h)))
  obtain ⟨ξ, hξ, hspan⟩ := normParameter_descends c v
  obtain ⟨h0, hu⟩ := kw336_normParameter_unit v hv hspan
  obtain ⟨W, hW, hWw, hσW⟩ := kw336_frobeniusAbove_integers w σ hσ
  obtain ⟨⟨x, s⟩, hx⟩ := Quotient.mk_surjective (X.label P)
  have hQ : FractionalIdeal.mk0 H (primeIdeal w) ∈ idealsPrimeToLevel (extendedLevel H I) :=
    (primeToLevel _ w hw).property
  rw [X.frobenius v hv w ⟨rfl⟩ W hW hWw σ hσW ξ hξ (Units.mk0 _ h0) rfl P x s hx.symm,
    ← hx, orbitGaloisAction_apply, hwρ hQ, normCharacter_prime I S c v hv w ⟨rfl⟩ hQ ξ hξ
      (Units.mk0 _ h0) rfl hu.unit hu.unit_spec]
  rfl

-- With Ω discrete, the action on each algebraic value is continuous. Agreement
-- on Frobenius elements away from the two exceptional sets therefore suffices.
private theorem kw336_label_galois (X : SignedGenericFiber c I S A Ω)
    (hρ : IsSignedRealization I S g ρ) (σ : Gal(Ω/H)) (P : A →ₐ[H] Ω) :
    X.label (pointPermutation A σ P) = orbitGaloisAction I S ρ σ (X.label P) := by
  obtain ⟨T, hT⟩ := hρ.2
  let B := {w : HeightOneSpectrum (𝓞 H) | w.asIdeal ∣ (extendedLevel H I).val}
  have hB : B.Finite := Ideal.finite_factors
    (mem_nonZeroDivisors_iff_ne_zero.mp (extendedLevel H I).property)
  let _ : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/H) Ω :=
    continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ stabilizer_isOpen_of_isIntegral x
  let _ : TopologicalSpace (SignedResidueClass I S) := ⊥
  have : DiscreteTopology (SignedResidueClass I S) := ⟨rfl⟩
  refine X.label.eq_symm_apply.mp ?_
  ext a
  let f := fun r ↦ X.label.symm (signedOrbitAction I S r (X.label P)) a
  have hf : Continuous (f ∘ ρ) := continuous_of_discreteTopology.comp hρ.1
  have he : (fun τ : Gal(Ω/H) ↦ τ • P a) = f ∘ ρ := by
    apply Continuous.ext_on (kw336_dense_frobeniusAbove _ (T.finite_toSet.union hB))
      (continuous_id.smul continuous_const) hf
    rintro τ ⟨w, hw, hτ⟩
    exact DFunLike.congr_fun (X.label.eq_symm_apply.mpr (kw336_label_at_frobenius X w
      (fun h ↦ hw (Or.inr h)) τ hτ (ρ := ρ) (fun h ↦ hT w (fun m ↦ hw (Or.inl m)) h τ hτ) P)) a
  exact congrFun he σ

end AnnihilatorLabels

section Evaluation

variable {H Ω A : Type*} [Field H] [Field Ω] [Algebra H Ω] [IsAlgClosure H Ω]
variable [CommRing A] [Algebra H A]

private theorem kw336_etale_point_ext (hA : Algebra.Etale H A) {x y : A}
    (h : ∀ P : A →ₐ[H] Ω, P x = P y) : x = y := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed H
  obtain ⟨ι, _, L, _, _, e, hL⟩ := (Algebra.Etale.iff_exists_algEquiv_prod H A).mp hA
  apply e.injective
  funext i
  have := (hL i).1
  let j := IsAlgClosed.lift (R := H) (S := L i) (M := Ω)
  exact j.injective (h (j.comp ((Pi.evalAlgHom H L i).comp e.toAlgHom)))

private theorem kw336_evaluation_equiv {ι : Type*} (K : ι → IntermediateField H Ω)
    (P : ι → A →ₐ[H] Ω) (hP : ∀ i a, P i a ∈ K i)
    (hA : Algebra.Etale H A) (hfin : Module.Finite H A)
    (hconj : ∀ Q : A →ₐ[H] Ω, ∃ (i : ι) (σ : Gal(Ω/H)), Q = σ.toAlgHom.comp (P i))
    (hex : Nonempty (A ≃ₐ[H] ((i : ι) → K i))) :
    ∃ e : A ≃ₐ[H] ((i : ι) → K i),
      ∀ i, (K i).val.comp ((Pi.evalAlgHom H (fun j ↦ ↥(K j)) i).comp e.toAlgHom) = P i := by
  obtain ⟨e₀⟩ := hex
  have : Module.Finite H ((i : ι) → K i) :=
    Module.Finite.of_surjective e₀.toLinearMap e₀.surjective
  let eval : A →ₐ[H] ((i : ι) → K i) :=
    AlgHom.pi fun i ↦ (P i).codRestrict (K i).toSubalgebra (hP i)
  have hinj : Function.Injective eval.toLinearMap := by
    intro x y h
    apply kw336_etale_point_ext (Ω := Ω) hA
    intro Q
    obtain ⟨i, σ, rfl⟩ := hconj Q
    have hi : P i x = P i y := congrArg (fun f : (i : ι) → K i ↦ (f i : Ω)) h
    exact congrArg σ hi
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    e₀.toLinearEquiv.finrank_eq).mp hinj
  exact ⟨AlgEquiv.ofBijective eval ⟨hinj, hsurj⟩, fun _ ↦ rfl⟩

end Evaluation

section AnnihilatorFactors

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
variable {X : Type*} [CommRing X] [Algebra (𝓞 H) X]
variable {Ω : Type*} [Field Ω] [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω]
variable [IsAlgClosure F Ω] [IsAlgClosure H Ω]

local notation "Generic" => H ⊗[𝓞 H] X
local notation "GeometricPoint" => Generic →ₐ[H] Ω
local notation "Divisor" => {J : (Ideal (𝓞 F))⁰ // J.val ∣ I.val}

/-- Paper: Complete Theorem III.2.2.2.1, p. 258. Clause c8 identifies the factor at J
with the ray class field of modulus (J, S). Its coordinate map is evaluation at the
chosen point of annihilator J, and its geometric points form exactly that stratum. -/
structure SignedAnnihilatorDecomposition (fiber : SignedGenericFiber c I S Generic Ω) where
  fieldAt : Divisor → IntermediateField H Ω
  isRayField (J : Divisor) : IsSignedRayField J.val S ((fieldAt J).restrictScalars F)
  representative : Divisor → GeometricPoint
  representative_annihilator (J : Divisor) :
    orbitAnnihilator I S (fiber.label (representative J)) = J.val.val
  equiv : Generic ≃ₐ[H] ((J : Divisor) → fieldAt J)
  projection_eq_evaluation (J : Divisor) :
    (fieldAt J).val.comp ((Pi.evalAlgHom H (fun D ↦ ↥(fieldAt D)) J).comp equiv.toAlgHom) =
      representative J
  point_factors_iff (J : Divisor) (P : GeometricPoint) :
    orbitAnnihilator I S (fiber.label P) = J.val.val ↔
      ∃ σ : Gal(Ω/H), P = σ.toAlgHom.comp
        ((fieldAt J).val.comp ((Pi.evalAlgHom H (fun D ↦ ↥(fieldAt D)) J).comp equiv.toAlgHom))

/-- Paper: Complete Theorem III.2.2.2.1, p. 258. Clause c8 gives the product
isomorphism for the generic algebra of the signed orbit scheme, with each
factor projection evaluating at a point of the corresponding annihilator orbit.
Forward proof: Masullo.PartIII.Chapter2.GaloisRealization.OrbitFields. -/
theorem SignedGenericFiber.product_decomposition_by_annihilator
    (fiber : SignedGenericFiber c I S Generic Ω) :
    Nonempty (SignedAnnihilatorDecomposition fiber) := by
  obtain ⟨ρ, hρ⟩ := exists_isSignedRealization (Ω := Ω) I S g
  let r (J : Divisor) := (signedResidueReduction S I J.val (Ideal.le_of_dvd J.property)).comp ρ
  let K (J : Divisor) := realizationField (r J)
  have hray (J : Divisor) : IsSignedRayField J.val S ((K J).restrictScalars F) :=
    (hρ.reduction (Ideal.le_of_dvd J.property)).isSignedRayField
  choose φ hφ using fun J : Divisor ↦ orbitStratum_torsor I S J.val (Ideal.le_of_dvd J.property)
  let q (J : Divisor) := (φ J 1).val
  let P (J : Divisor) := fiber.label.symm (q J)
  have hlabel (J : Divisor) : fiber.label (P J) = q J := fiber.label.apply_symm_apply _
  have hP (J : Divisor) : orbitAnnihilator I S (fiber.label (P J)) = J.val.val :=
    (congrArg (orbitAnnihilator I S) (hlabel J)).trans (φ J 1).property
  have horbit (J : Divisor) (Q : GeometricPoint) :
      orbitAnnihilator I S (fiber.label Q) = J.val.val ↔
        ∃ σ : Gal(Ω/H), Q = σ.toAlgHom.comp (P J) := by
    have haction (σ : Gal(Ω/H)) :
        fiber.label (σ.toAlgHom.comp (P J)) = (φ J (r J σ * 1)).val := by
      calc
        _ = signedOrbitAction I S (ρ σ) (fiber.label (P J)) := kw336_label_galois fiber hρ σ (P J)
        _ = _ := (congrArg (signedOrbitAction I S (ρ σ)) (hlabel J)).trans (hφ J (ρ σ) 1).symm
    constructor
    · intro h
      obtain ⟨b, hb⟩ := (φ J).surjective ⟨fiber.label Q, h⟩
      obtain ⟨σ, hσ⟩ := (hρ.reduction (Ideal.le_of_dvd J.property)).surjective b
      refine ⟨σ, fiber.label.injective ?_⟩
      rw [haction, mul_one, show r J σ = b from hσ, hb]
    · rintro ⟨σ, rfl⟩
      rw [haction]
      exact (φ J _).property
  have hpoint (J : Divisor) : pointField (P J) = K J := by
    have := fiber.finite
    let _ := MulAction.compHom GeometricPoint (pointPermutation Generic (Ω := Ω) (H := H))
    let _ := MulAction.compHom (SignedOrbits I S) (orbitGaloisAction I S ρ)
    have hs : MulAction.stabilizer Gal(Ω/H) (P J) =
        MulAction.stabilizer Gal(Ω/H) (q J) := by
      ext σ
      rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
      have hσ : fiber.label (pointPermutation Generic σ (P J)) =
          orbitGaloisAction I S ρ σ (q J) :=
        (kw336_label_galois fiber hρ σ (P J)).trans (congrArg _ (hlabel J))
      exact ⟨fun h ↦ hσ.symm.trans ((congrArg fiber.label h).trans (hlabel J)),
        fun h ↦ fiber.label.injective (hσ.trans (h.trans (hlabel J).symm))⟩
    rw [← pointStabilizer_fixedField, hs]
    exact hρ.orbit_fixedField_stabilizer (hρ.reduction (Ideal.le_of_dvd J.property)) _
      ((congrArg (orbitAnnihilator I S) (hlabel J)).symm.trans (hP J))
  have hc (Q : GeometricPoint) : ∃ J : Divisor, ∃ σ : Gal(Ω/H), Q = σ.toAlgHom.comp (P J) := by
    let a := orbitAnnihilator I S (fiber.label Q)
    have ha : I.val ≤ a := le_orbitAnnihilator I S (fiber.label Q)
    have hn : a ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_of_ne_zero fun h ↦ by
      have hb := ha
      rw [h, Ideal.zero_eq_bot] at hb
      exact nonZeroDivisors.ne_zero I.property (le_bot_iff.mp hb)
    let J : Divisor := ⟨⟨a, hn⟩, Ideal.dvd_iff_le.mpr ha⟩
    exact ⟨J, (horbit J Q).mp rfl⟩
  obtain ⟨L, hL, ⟨e₀⟩⟩ := fiber.product_decomposition
  have hLK (J : Divisor) : L J = K J :=
    IntermediateField.restrictScalars_injective F
      ((hρ.reduction (Ideal.le_of_dvd J.property)).restrictScalars_eq ((L J).restrictScalars F)
        (hL J)).symm
  obtain ⟨e, he⟩ := kw336_evaluation_equiv K P (fun J a ↦ by
    rw [← hpoint J, pointField]
    exact IntermediateField.subset_adjoin H _ ⟨a, rfl⟩) fiber.etale fiber.finite hc
    ⟨e₀.trans (AlgEquiv.piCongrRight fun J ↦ IntermediateField.equivOfEq (hLK J))⟩
  exact ⟨⟨K, hray, P, hP, e, he, fun J Q ↦ by rw [he, horbit]⟩⟩

end AnnihilatorFactors

section Witness

section WitnessHelpers

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)

local notation "Closure" => AlgebraicClosure (w.adicCompletion H)

private theorem kwe342_generator_coord_ne_zero (T : LocalDivisionGeometricPoints M s m)
    (hT : ∀ Q : LocalDivisionGeometricPoints M s m,
      ∃ a : 𝓞 F, IsScalarDivisionPoint M s m Closure a T Q) :
    divisionPointCoord M s m Closure T ≠ 0 := by
  intro hz
  obtain ⟨P, -, hfree⟩ := divisionPoints_freeRankOne M s m Closure
  obtain ⟨a, ha⟩ := hT P
  have hzero := (isScalarDivisionPoint_zero M s m Closure P T).mpr hz
  have h := kwe342_scalar_mul M hzero ha
  rw [mul_zero] at h
  have hm := (hfree 1 0 P (kwe342_scalar_one M P)).mp h
  rw [sub_zero] at hm
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (Ideal.pow_le_self m.ne_zero hm))

end WitnessHelpers

local notation "AllReal" => (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal})
local notation "Minus" => (fun _ : AllReal ↦ (-1 : SignTypeˣ))

section RationalWitnessHelpers

private theorem kwe342_rat_unit_level_card (e : (𝓞 ℚ)ˣ)
    (he : unitSignHom AllReal e = Minus) :
    Nat.card (SignedResidueClass (unitLevel ℚ) AllReal) = 1 := by
  let τ : AllReal := ⟨⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩, Set.mem_univ _⟩
  have hsign : Function.Surjective (unitSignHom AllReal (F := ℚ)) := by
    intro t
    have hcases : ∀ z : SignTypeˣ, z = 1 ∨ z = -1 := by decide
    have ht (u : AllReal) : u = τ :=
      Subtype.ext (Subtype.ext (Subsingleton.elim _ _))
    rcases hcases (t τ) with h | h
    · exact ⟨1, (map_one _).trans (funext fun u ↦ (congrArg t (ht u)).trans h |>.symm)⟩
    · exact ⟨e, he.trans (funext fun u ↦ (congrArg t (ht u)).trans h |>.symm)⟩
  obtain ⟨d, -⟩ := signedResidueClass_unitLevel_equiv AllReal
  have htop := MonoidHom.range_eq_top.mpr hsign
  have : Subsingleton ((AllReal → SignTypeˣ) ⧸ (unitSignHom AllReal).range) :=
    QuotientGroup.subsingleton_iff.mpr htop
  exact (Nat.card_congr d.toEquiv).trans Nat.card_unique

private theorem kwe342_rat_ray_finrank (g : Ground ℚ ℚ) (J : (Ideal (𝓞 ℚ))⁰)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (hK : IsSignedRayField J AllReal (K.restrictScalars ℚ)) :
    Module.finrank ℚ K = Nat.card (SignedResidueClass J AllReal) := by
  obtain ⟨ρ, hρ⟩ := exists_isSignedRealization (Ω := AlgebraicClosure ℚ) J AllReal g
  have h := IntermediateField.restrictScalars_injective ℚ (hρ.restrictScalars_eq _ hK)
  rw [← h]
  exact hρ.finrank_eq

end RationalWitnessHelpers

/-- Paper: Complete Theorem III.2.2.2.1, p. 258. Joint witness for clauses c5 and c8
over the rationals at level three with the real sign. The zero and primitive
division tuples yield different points and different field factors. The two
signs at a fixed nonzero generator yield distinct geometric points. -/
theorem exactKroneckerWeber_threeWitness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (X : Type) (_ : CommRing X) (_ : Algebra (𝓞 ℚ) X),
      (∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) ∧
      v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} ∧ Module.Finite (𝓞 ℚ) X ∧ Module.Flat (𝓞 ℚ) X ∧
      let I := primeIdeal v
      let S : Set {τ : InfinitePlace ℚ // τ.IsReal} := Set.univ
      ∃ (places : DivisionPlaces ℚ I S)
        (localGround : ∀ u : {u : HeightOneSpectrum (𝓞 ℚ) // u.asIdeal ∣ I.val},
          LocalGround g u.val (places.above u))
        (fiber : SignedGenericFiber c I S (ℚ ⊗[𝓞 ℚ] X) (AlgebraicClosure ℚ))
        (d : SignedDivisionPointIdentification M localGround fiber)
        (factors : SignedAnnihilatorDecomposition fiber)
        (zeroTuple : DivisionPointTuple M localGround),
        (∀ u, divisionPointCoord M (localGround u) (divisionLevelExponent u)
            (AlgebraicClosure ((places.above u).adicCompletion ℚ)) (zeroTuple u) = 0 ∧
          divisionPointCoord M (localGround u) (divisionLevelExponent u)
            (AlgebraicClosure ((places.above u).adicCompletion ℚ))
            (d.normalizedGenerators.point u) ≠ 0) ∧
        let P₀ := d.pointOf zeroTuple 1
        let P₁ := d.pointOf d.normalizedGenerators.point 1
        let Pminus := d.pointOf d.normalizedGenerators.point (fun _ ↦ -1)
        fiber.label P₀ = SignedOrbits.mk I S (0, 1) ∧
        fiber.label P₁ = SignedOrbits.mk I S (1, 1) ∧
        P₀ ≠ P₁ ∧ P₁ ≠ Pminus ∧
        ∃ J₀ J₁, J₀.val.val = ⊤ ∧ J₁.val.val = I.val ∧
          orbitAnnihilator I S (fiber.label P₀) = J₀.val.val ∧
          orbitAnnihilator I S (fiber.label P₁) = J₁.val.val ∧
          Module.finrank ℚ (factors.fieldAt J₀) = 1 ∧ Module.finrank ℚ (factors.fieldAt J₁) = 2 := by
  obtain ⟨g, c, hpi, -⟩ := rationalExample
  obtain ⟨M⟩ := globalRelativeFormalModule c
  obtain ⟨J, hJ, hneg, _, _, hsign, hcard, -⟩ := signedThreeWitness
  have hnorm : J.val.absNorm = 3 := by
    rw [hJ, ← Nat.cast_ofNat, Ideal.absNorm_span_natCast, RingOfIntegers.rank,
      Module.finrank_self, pow_one]
  have hprime : J.val.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hnorm ▸ Nat.prime_three)
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨J.val, hprime, nonZeroDivisors.ne_zero J.property⟩
  let I := primeIdeal v
  have hIJ : I = J := Subtype.ext rfl
  obtain ⟨X, _, _, hfin, hflat, ⟨fiber, hcoords⟩, _, _⟩ :=
    signedOrbitModel_exists_with_divisionCoordinates M I AllReal
  obtain ⟨places⟩ := divisionPlaces_nonempty g I AllReal
  let loc (u : {u : HeightOneSpectrum (𝓞 ℚ) // u.asIdeal ∣ I.val}) :
      LocalGround g u.val (places.above u) :=
    Classical.choice (localGround_nonempty g (places.liesOver u))
  obtain ⟨d⟩ := hcoords places loc
  obtain ⟨factors⟩ := fiber.product_decomposition_by_annihilator
  let b := d.normalizedGenerators
  choose zeroTuple hz _ using fun u : {u : HeightOneSpectrum (𝓞 ℚ) // u.asIdeal ∣ I.val} ↦
    existsUnique_isScalarDivisionPoint M (loc u) (divisionLevelExponent u)
      (AlgebraicClosure ((places.above u).adicCompletion ℚ)) 0 (b.point u)
  have hcoords' (a : 𝓞 ℚ) (Q : DivisionPointTuple M loc) (t : AllReal → SignTypeˣ)
      (ha : ∀ u, IsScalarDivisionPoint M (loc u) (divisionLevelExponent u) _ a (b.point u) (Q u)) :
      fiber.label (d.pointOf Q t) = SignedOrbits.mk I AllReal (Ideal.Quotient.mk I.val a, t) :=
    (congrFun (congrArg Equiv.toFun d.coordinates_normalized) (d.pointOf Q t)).symm.trans
      (d.coordinates_apply b a Q t ha)
  let P₀ := d.pointOf zeroTuple 1
  let P₁ := d.pointOf b.point 1
  let Pminus := d.pointOf b.point Minus
  have h₀ : fiber.label P₀ = SignedOrbits.mk I AllReal (0, 1) := by
    rw [show fiber.label P₀ = _ from hcoords' 0 zeroTuple 1 hz, map_zero]
  have h₁ : fiber.label P₁ = SignedOrbits.mk I AllReal (1, 1) := by
    rw [show fiber.label P₁ = _ from hcoords' 1 b.point 1 (fun u ↦ kwe342_scalar_one M (b.point u)),
      map_one]
  have hm : fiber.label Pminus = SignedOrbits.mk I AllReal (1, Minus) := by
    rw [show fiber.label Pminus = _ from
      hcoords' 1 b.point Minus (fun u ↦ kwe342_scalar_one M (b.point u)), map_one]
  have ha₀ : orbitAnnihilator I AllReal (fiber.label P₀) = ⊤ := by
    rw [h₀, orbitAnnihilator_mk, Ideal.eq_top_iff_one, mem_residueAnnihilator_iff, mul_zero]
  have ha₁ : orbitAnnihilator I AllReal (fiber.label P₁) = I.val := by
    rw [h₁, orbitAnnihilator_mk]
    exact (isPrimitiveResidue_iff_residueAnnihilator_eq I 1).mp
      ((isPrimitiveResidue_iff I 1).mpr isUnit_one)
  let J₀ : {D : (Ideal (𝓞 ℚ))⁰ // D.val ∣ I.val} :=
    ⟨unitLevel ℚ, Ideal.dvd_iff_le.mpr (le_unitLevel I)⟩
  let J₁ : {D : (Ideal (𝓞 ℚ))⁰ // D.val ∣ I.val} := ⟨I, dvd_rfl⟩
  refine ⟨g, c, M, v, X, inferInstance, inferInstance, hpi, hJ, hfin, hflat, places, loc,
    fiber, d, factors, zeroTuple, ?_, h₀, h₁, ?_, ?_,
    J₀, J₁, unitLevel_val, rfl, ha₀.trans unitLevel_val.symm, ha₁, ?_, ?_⟩
  · intro u
    exact ⟨(isScalarDivisionPoint_zero M (loc u) (divisionLevelExponent u) _
      (b.point u) (zeroTuple u)).mp (hz u),
      kwe342_generator_coord_ne_zero M (loc u) (divisionLevelExponent u) (b.point u) (b.generates u)⟩
  · intro h
    have he := congrArg (fun P ↦ orbitAnnihilator I AllReal (fiber.label P)) h
    exact v.isPrime.ne_top (ha₁.symm.trans (he.symm.trans ha₀))
  · intro h
    have hh := h₁.symm.trans ((congrArg fiber.label h).trans hm)
    rw [hIJ] at hh
    exact hsign (Quotient.exact hh)
  · obtain ⟨e, he⟩ := hneg
    exact (kwe342_rat_ray_finrank g J₀.val _ (factors.isRayField J₀)).trans
      (kwe342_rat_unit_level_card e ((signedUnitHom_snd J AllReal e).symm.trans
        (congrArg Prod.snd he)))
  · have he := congrArg (fun D : (Ideal (𝓞 ℚ))⁰ ↦ Nat.card (SignedResidueClass D AllReal)) hIJ
    exact (kwe342_rat_ray_finrank g J₁.val _ (factors.isRayField J₁)).trans (he.trans hcard)

end Witness

end Masullo.ADIII
