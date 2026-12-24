module

public import Masullo.PartI.Chapter3.CompletedCrystals.NewtonDiagonal
import Masullo.PartI.Chapter3.CompletedCrystals.TaylorTransport_Imports

/-! Transport and its convergent Taylor expansion in the direction from endpoint one to zero. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Frame
open CategoryTheory Limits Opposite
open scoped Simplicial
local notation "Shape" => SimplexCategory × (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ
variable {F : Frame} (D : Diagonal F)

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The mixed iterate in increasing coordinate order. -/
def Connection.iterate (M : F.Connection) (ν : Fin F.dim → ℕ) (v : M.M) : M.M :=
  (List.finRange F.dim).foldr (fun i w => (M.D i)^[ν i] w) v

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Cartesian modules on this presheaf of rings
are stratifications on the framed nerve at compatible finite precisions. -/
@[expose] def nerveRings := (opOpEquivalence Shape).functor ⋙ D.B

/-- Paper: Complete Equation (I.3.4.2.4), p. 94. Multiplication of a module section at a
simplex by an element of that simplex's finite coefficient ring. -/
def mulSection (M : (finiteCartesian (nerveRings D)).FullSubcategory) (t : Shape)
    (c : D.B.obj t) (v : M.obj.obj (op (op t))) : M.obj.obj (op (op t)) :=
  let act {R : RingCat} (N : ModuleCat.{0} R) (a : R) (w : N) : N := a • w
  act (R := ((nerveRings D) ⋙ forget₂ _ RingCat).obj (op (op t))) (M.obj.obj (op (op t))) c v

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The comparison identifies each endpoint
pullback by extension of scalars. Naturality over the entire simplex category
includes the equal-endpoint normalization and the triangle cocycle. Naturality
in horizontal maps and the Taylor expansion specify the comparison on arrows
and on transported sections. -/
structure TaylorData (D : Diagonal F) where
  equiv : F.Connection ≌ (finiteCartesian (nerveRings D)).FullSubcategory
  atVertex (M : F.Connection) (t : Shape) (j : Fin (t.1.len+1)) :
    M.M ⟶ (ModuleCat.restrictScalars (D.endpoint t j)).obj ((equiv.functor.obj M).obj.obj (op (op t)))

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The endpoint maps are natural scalar extensions,
and transport from endpoint one has the specified Taylor coefficients at zero. -/
structure TaylorData.Laws (T : TaylorData D) : Prop where
  baseChange (M t j) : IsIso (((ModuleCat.extendRestrictScalarsAdj (D.endpoint t j)).homEquiv
    _ _).symm (T.atVertex M t j))
  on_indices (M) {t u : Shape} (f : t ⟶ u) (j) (v : M.M) :
    ((T.equiv.functor.obj M).obj.map f.op.op) (T.atVertex M t j v) =
      T.atVertex M u (f.1.toOrderHom j) v
  on_maps {M N : F.Connection} (f : M ⟶ N) (t j) (v : M.M) :
    ((T.equiv.functor.map f).hom.app (op (op t))) (T.atVertex M t j v) = T.atVertex N t j (f.linear v)
  taylor (M : F.Connection) (v : M.M) (s n : ℕ+) :
    let t : Shape := (⦋1⦌, op s, op n)
    let E := (T.equiv.functor.obj M).obj.obj (op (op t))
    ∃ L : Finset (Fin F.dim → ℕ), ∀ K, L ⊆ K →
      (T.atVertex M t 1 v : E) = ∑ ν ∈ K,
        mulSection D (T.equiv.functor.obj M) t (residueAt D ⦋1⦌ s n (gamma D ⦋1⦌ s (fun _ => ν)))
          (T.atVertex M t 0 (M.iterate ν v))

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. A framed equivalence with its natural
endpoint identifications and the convergent Taylor formula. -/
structure TaylorComparison (D : Diagonal F) extends TaylorData D where
  laws : toTaylorData.Laws D

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The framed stratifications and the commuting
quasi-nilpotent q-connections are equivalent by the integral Taylor transport. -/
theorem taylor_transport : Nonempty (TaylorComparison D) := by sorry

section s8h_helpers

/-- Uniqueness of the scalar Jackson operator forces `h xᵢ` to be a non-zero-divisor:
otherwise adding right multiplication by an annihilated element gives a second solution. -/
private theorem s8h_nzd (F : Frame) (i : Fin F.dim) (c : PowerSeries F.R.obj)
    (hc : (PowerSeries.X : PowerSeries F.R.obj) * F.x i * c = 0) : c = 0 := by
  have hD : F.partialOp i + AddMonoidHom.mulRight c = F.partialOp i :=
    (F.exists_partial i).unique (fun a => by
      rw [AddMonoidHom.add_apply, AddMonoidHom.coe_mulRight, mul_add, F.partial_spec,
        mul_left_comm, hc, mul_zero, add_zero]) (fun a => F.partial_spec i a)
  have h1 := congrArg (fun D : PowerSeries F.R.obj →+ PowerSeries F.R.obj => D 1) hD
  simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_mulRight, one_mul, add_eq_left] at h1
  exact h1

private theorem s8h_partial_one (F : Frame) (i : Fin F.dim) : F.partialOp i 1 = 0 := by
  apply s8h_nzd F i
  rw [F.partial_spec, RingHom.map_one, sub_self]

private theorem s8h_leibniz (F : Frame) (i : Fin F.dim) (a b : PowerSeries F.R.obj) :
    F.partialOp i (a * b) = F.partialOp i a * b + F.shift i a * F.partialOp i b := by
  rw [← sub_eq_zero]
  apply s8h_nzd F i
  rw [mul_sub, mul_add, F.partial_spec, ← mul_assoc, F.partial_spec, mul_left_comm, F.partial_spec,
    RingHom.map_mul]
  ring

/-- The integral line `ℤ[x]` framed by the identity coordinate. -/
private noncomputable def s8h_lineFrame : Frame :=
  ⟨⟨CommRingCat.of (MvPolynomial (Fin 1) ℤ), by
    show Algebra.Smooth ℤ (MvPolynomial (Fin 1) ℤ); infer_instance⟩, 1, RingHom.id _,
    RingHom.Etale.of_bijective Function.bijective_id⟩

private theorem s8h_one_not_div (w z : PowerSeries (MvPolynomial (Fin 1) ℤ)) :
    (1 : PowerSeries (MvPolynomial (Fin 1) ℤ)) ≠
      2 • w + (PowerSeries.X : PowerSeries (MvPolynomial (Fin 1) ℤ)) • z := by
  intro h
  have h' := congrArg (fun a : PowerSeries (MvPolynomial (Fin 1) ℤ) =>
    MvPolynomial.constantCoeff (PowerSeries.constantCoeff a)) h
  simp only [map_one, two_nsmul, smul_eq_mul, map_add, map_mul, PowerSeries.constantCoeff_X,
    zero_mul, add_zero] at h'
  omega

end s8h_helpers

section s8h_transport_helpers

/-- Ring maps of power series fixing `X` are determined by the constants. -/
private theorem s8h_hom_ext {R S : Type*} [CommRing R] [CommRing S]
    (g₁ g₂ : PowerSeries R →+* PowerSeries S) (h₁ : g₁ PowerSeries.X = PowerSeries.X)
    (h₂ : g₂ PowerSeries.X = PowerSeries.X)
    (hC : ∀ r, g₁ (PowerSeries.C r) = g₂ (PowerSeries.C r)) : g₁ = g₂ := by
  have hpoly : g₁.comp (Polynomial.coeToPowerSeries.ringHom) =
      g₂.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, hC]
    · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, h₁, h₂]
  ext f n
  have key : (PowerSeries.X : PowerSeries S) ^ (n + 1) ∣ g₁ f - g₂ f := by
    obtain ⟨b, hb⟩ : (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣
        f - (PowerSeries.trunc (n + 1) f : PowerSeries R) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      simp only [hm, ↓reduceIte, sub_self]
    have hf : f = (PowerSeries.trunc (n + 1) f : PowerSeries R) + PowerSeries.X ^ (n + 1) * b := by
      rw [← hb]; ring
    have ht := RingHom.congr_fun hpoly (PowerSeries.trunc (n + 1) f)
    simp only [RingHom.coe_comp, Function.comp_apply,
      Polynomial.coeToPowerSeries.ringHom_apply] at ht
    rw [hf, map_add, map_add, map_mul, map_mul, map_pow, map_pow, h₁, h₂, ht]
    exact ⟨g₁ b - g₂ b, by ring⟩
  rw [PowerSeries.X_pow_dvd_iff] at key
  have := key n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

private theorem s8h_shift_map (F : Frame) (i : Fin F.dim) (c : PowerSeries ℤ) :
    F.shift i (PowerSeries.map (Int.castRingHom F.R.obj) c) =
      PowerSeries.map (Int.castRingHom F.R.obj) c := by
  have hX : ((F.shift i).comp (PowerSeries.map (Int.castRingHom F.R.obj))) PowerSeries.X =
      PowerSeries.X := by
    rw [RingHom.comp_apply, PowerSeries.map_X]
    exact (F.shift_spec i).1
  have h := s8h_hom_ext ((F.shift i).comp (PowerSeries.map (Int.castRingHom F.R.obj)))
    (PowerSeries.map (Int.castRingHom F.R.obj)) hX (PowerSeries.map_X _) (fun n => by
      rw [RingHom.comp_apply, PowerSeries.map_C, eq_intCast, map_intCast, map_intCast])
  exact RingHom.congr_fun h c

private theorem s8h_partial_map (F : Frame) (i : Fin F.dim) (c : PowerSeries ℤ) :
    F.partialOp i (PowerSeries.map (Int.castRingHom F.R.obj) c) = 0 := by
  apply s8h_nzd F i
  rw [F.partial_spec, s8h_shift_map, sub_self]

private theorem s8h_partial_h (F : Frame) (i : Fin F.dim) :
    F.partialOp i (PowerSeries.X : PowerSeries F.R.obj) = 0 := by
  have h := s8h_partial_map F i PowerSeries.X
  rwa [PowerSeries.map_X] at h

private theorem s8h_partial_x (F : Frame) (i : Fin F.dim) : F.partialOp i (F.x i) = 1 := by
  rw [← sub_eq_zero]
  apply s8h_nzd F i
  rw [mul_sub, F.partial_spec, (F.shift_spec i).2.2 i]
  split_ifs with h
  · ring
  · exact absurd rfl h

/-- The two-step operator `(a, b) ↦ (∂a + σ b, ∂b)` on `A²`. -/
private def s8h_twoStep (F : Frame) (i : Fin F.dim) :
    (Fin 2 → PowerSeries F.R.obj) →+ (Fin 2 → PowerSeries F.R.obj) where
  toFun v := ![F.partialOp i (v 0) + F.shift i (v 1), F.partialOp i (v 1)]
  map_zero' := by
    funext j
    revert j
    rw [Fin.forall_fin_two]
    simp only [Pi.zero_apply, map_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, and_self]
  map_add' v w := by
    funext j
    revert j
    rw [Fin.forall_fin_two]
    simp only [Pi.add_apply, map_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨by ring, trivial⟩

private theorem s8h_twoStep_zero (F : Frame) (i : Fin F.dim) (v : Fin 2 → PowerSeries F.R.obj) :
    s8h_twoStep F i v 0 = F.partialOp i (v 0) + F.shift i (v 1) := rfl

private theorem s8h_twoStep_one (F : Frame) (i : Fin F.dim) (v : Fin 2 → PowerSeries F.R.obj) :
    s8h_twoStep F i v 1 = F.partialOp i (v 1) := rfl

private theorem s8h_twoStep_leibniz (F : Frame) (i : Fin F.dim) (a : PowerSeries F.R.obj)
    (v : Fin 2 → PowerSeries F.R.obj) :
    s8h_twoStep F i (a • v) = F.partialOp i a • v + F.shift i a • s8h_twoStep F i v := by
  funext j
  revert j
  rw [Fin.forall_fin_two]
  simp only [s8h_twoStep_zero, s8h_twoStep_one, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, s8h_leibniz, map_mul]
  exact ⟨by ring, trivial⟩

private theorem s8h_twoStep_scalar (F : Frame) (i : Fin F.dim) (c : PowerSeries ℤ)
    (v : Fin 2 → PowerSeries F.R.obj) :
    s8h_twoStep F i (PowerSeries.map (Int.castRingHom F.R.obj) c • v) =
      PowerSeries.map (Int.castRingHom F.R.obj) c • s8h_twoStep F i v := by
  rw [s8h_twoStep_leibniz, s8h_partial_map, s8h_shift_map, zero_smul, zero_add]

private theorem s8h_line_smooth : Masullo.ADII.Affine.smoothRings (CommRingCat.of (Polynomial ℤ)) := by
  change Algebra.Smooth ℤ (Polynomial ℤ)
  exact { formallySmooth := inferInstance, finitePresentation := inferInstance }

/-- The integral line `ℤ[x]` with its identity coordinate. -/
@[reducible] private noncomputable def s8h_line : Frame where
  R := ⟨CommRingCat.of (Polynomial ℤ), s8h_line_smooth⟩
  dim := 1
  coord := (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv.toRingHom
  etale := RingHom.Etale.of_bijective (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).bijective

private theorem s8h_line_coord (i : Fin s8h_line.dim) :
    s8h_line.coord (MvPolynomial.X i) = (Polynomial.X : Polynomial ℤ) := by
  change (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)) (MvPolynomial.X i) = _
  rw [MvPolynomial.uniqueAlgEquiv_apply]
  exact MvPolynomial.eval₂_X _ _ _

/-- The special fibre of the Jackson operator on constants, as a derivation of `ℤ[x]`. -/
private def s8h_delta (i : Fin s8h_line.dim) : Derivation ℤ (Polynomial ℤ) (Polynomial ℤ) where
  toFun p := PowerSeries.constantCoeff (s8h_line.partialOp i (PowerSeries.C p))
  map_add' p q := by
    simp only
    rw [map_add, map_add, map_add]
  map_smul' n p := by
    simp only [RingHom.id_apply]
    rw [map_zsmul, map_zsmul, map_zsmul]
  map_one_eq_zero' := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_one, s8h_partial_one, map_zero]
  leibniz' p q := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [map_mul, s8h_leibniz, map_add, map_mul, map_mul,
      (s8h_line.shift_spec i).2.1, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_C]
    ring

private theorem s8h_delta_apply (i : Fin s8h_line.dim) (p : Polynomial ℤ) :
    s8h_delta i p = PowerSeries.constantCoeff (s8h_line.partialOp i (PowerSeries.C p)) := rfl

/-- On the line, the special fibre of the Jackson operator is a derivation of `ℤ[x]`. -/
private theorem s8h_line_rho (i : Fin s8h_line.dim) (a : PowerSeries (Polynomial ℤ)) :
    PowerSeries.constantCoeff (s8h_line.partialOp i a) =
      s8h_delta i (PowerSeries.constantCoeff a) := by
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const a]
  rw [map_add, s8h_leibniz, s8h_partial_h, (s8h_line.shift_spec i).1, zero_mul,
    zero_add, map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, zero_add,
    s8h_delta_apply]

/-- Since `∂ xᵢ = 1`, the special-fibre derivation is a unit multiple of `d/dx`. -/
private theorem s8h_delta_eq (i : Fin s8h_line.dim) :
    ∃ r : ℤ, ∀ p, s8h_delta i p = Polynomial.C r * Polynomial.derivative p := by
  have hd : s8h_delta i = (s8h_delta i Polynomial.X) • Polynomial.derivative' :=
    Polynomial.derivation_ext (by
      rw [smul_apply, Polynomial.derivative'_apply, Polynomial.derivative_X,
        smul_eq_mul, mul_one])
  have h1 := s8h_line_rho i (s8h_line.x i)
  rw [s8h_partial_x, map_one, hd, smul_apply, Polynomial.derivative'_apply,
    smul_eq_mul] at h1
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h1.symm)
  refine ⟨r, fun p => ?_⟩
  rw [hd, smul_apply, Polynomial.derivative'_apply, smul_eq_mul, hr]

private theorem s8h_delta_iter_eq_zero (i : Fin s8h_line.dim) (p : Polynomial ℤ) (k : ℕ)
    (hk : p.natDegree < k) : (⇑(s8h_delta i))^[k] p = 0 := by
  obtain ⟨r, hr⟩ := s8h_delta_eq i
  have key : ∀ m q, (⇑(s8h_delta i))^[m] q =
      Polynomial.C (r ^ m) * (⇑Polynomial.derivative)^[m] q := by
    intro m
    induction m with
    | zero => intro q; rw [pow_zero, map_one, one_mul]; rfl
    | succ m ih =>
      intro q
      rw [Function.iterate_succ_apply', ih, hr, Polynomial.derivative_C_mul,
        Function.iterate_succ_apply' (f := ⇑Polynomial.derivative), ← mul_assoc, ← map_mul,
        pow_succ', mul_comm r]
  rw [key, Polynomial.iterate_derivative_eq_zero hk, mul_zero]

private theorem s8h_line_iter_one (i : Fin s8h_line.dim)
    (v : Fin 2 → PowerSeries (Polynomial ℤ)) (k : ℕ) :
    PowerSeries.constantCoeff (((⇑(s8h_twoStep s8h_line i))^[k] v) 1) =
      (⇑(s8h_delta i))^[k] (PowerSeries.constantCoeff (v 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', s8h_twoStep_one,
      s8h_line_rho, ih]

private theorem s8h_line_iter_zero (i : Fin s8h_line.dim)
    (v : Fin 2 → PowerSeries (Polynomial ℤ)) (k : ℕ) :
    PowerSeries.constantCoeff (((⇑(s8h_twoStep s8h_line i))^[k + 1] v) 0) =
      (⇑(s8h_delta i))^[k + 1] (PowerSeries.constantCoeff (v 0)) +
        (k + 1) • (⇑(s8h_delta i))^[k] (PowerSeries.constantCoeff (v 1)) := by
  induction k with
  | zero =>
    rw [Function.iterate_one, Function.iterate_one, Function.iterate_zero, id_eq, zero_add,
      one_smul, s8h_twoStep_zero, map_add, s8h_line_rho, (s8h_line.shift_spec i).2.1]
  | succ k ih =>
    rw [Function.iterate_succ_apply' (f := ⇑(s8h_twoStep s8h_line i)), s8h_twoStep_zero, map_add,
      s8h_line_rho, ih, (s8h_line.shift_spec i).2.1, s8h_line_iter_one, map_add,
      map_nsmul, ← Function.iterate_succ_apply' (f := ⇑(s8h_delta i)),
      ← Function.iterate_succ_apply' (f := ⇑(s8h_delta i)), succ_nsmul _ (k + 1),
      add_assoc]

/-- On the line, every vector is killed modulo `h` by high iterates of the two-step operator. -/
private theorem s8h_line_qn (i : Fin s8h_line.dim) (v : Fin 2 → PowerSeries (Polynomial ℤ)) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ j,
      PowerSeries.constantCoeff (((⇑(s8h_twoStep s8h_line i))^[k] v) j) = 0 := by
  refine ⟨max (PowerSeries.constantCoeff (v 0)).natDegree
    (PowerSeries.constantCoeff (v 1)).natDegree + 2, fun k hk => ?_⟩
  have hl := le_max_left (PowerSeries.constantCoeff (v 0)).natDegree
    (PowerSeries.constantCoeff (v 1)).natDegree
  have hr := le_max_right (PowerSeries.constantCoeff (v 0)).natDegree
    (PowerSeries.constantCoeff (v 1)).natDegree
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [s8h_line_iter_zero, s8h_delta_iter_eq_zero i _ _ (by omega),
      s8h_delta_iter_eq_zero i _ _ (by omega), smul_zero, add_zero]
  · rw [s8h_line_iter_one, s8h_delta_iter_eq_zero i _ _ (by omega)]

/-- The two-step module of Example 8.3.1 on the integral line. -/
private noncomputable def s8h_lineConnection : s8h_line.Connection where
  M := ModuleCat.of (PowerSeries s8h_line.R.obj) (Fin 2 → PowerSeries s8h_line.R.obj)
  finite := inferInstanceAs (Module.Finite (PowerSeries s8h_line.R.obj)
    (Fin 2 → PowerSeries s8h_line.R.obj))
  projective := inferInstanceAs (Module.Projective (PowerSeries s8h_line.R.obj)
    (Fin 2 → PowerSeries s8h_line.R.obj))
  D i := s8h_twoStep s8h_line i
  scalar i c v := s8h_twoStep_scalar s8h_line i c v
  leibniz i a v := s8h_twoStep_leibniz s8h_line i a v
  commute i j := by
    obtain rfl := Subsingleton.elim i j
    exact Function.Commute.refl _
  quasiNilpotent v i n := by
    obtain ⟨k₀, hk⟩ := s8h_line_qn i v
    refine ⟨k₀, fun k hk' => ?_⟩
    have hz : ∀ j, ∃ z, ((⇑(s8h_twoStep s8h_line i))^[k] v) j = PowerSeries.X * z :=
      fun j => PowerSeries.X_dvd_iff.mpr (hk k hk' j)
    choose z hz using hz
    exact ⟨0, z, funext fun j => by rw [smul_zero, zero_add]; exact hz j⟩

end s8h_transport_helpers

section s8h_taylor_helpers

private theorem s8h_act_zero {R : RingCat} (N : ModuleCat.{0} R) (a : R) : a • (0 : N) = 0 :=
  smul_zero a

private theorem s8h_act_one {R : RingCat} (N : ModuleCat.{0} R) (v : N) : (1 : R) • v = v :=
  one_smul R v

private theorem s8h_mulSection_zero (M : (finiteCartesian (nerveRings D)).FullSubcategory)
    (t : Shape) (c : D.B.obj t) : mulSection D M t c 0 = 0 := by
  simp only [mulSection]
  exact s8h_act_zero (R := ((nerveRings D) ⋙ forget₂ _ RingCat).obj (op (op t))) _ c

private theorem s8h_mulSection_one (M : (finiteCartesian (nerveRings D)).FullSubcategory)
    (t : Shape) (v : M.obj.obj (op (op t))) : mulSection D M t 1 v = v := by
  simp only [mulSection]
  exact s8h_act_one (R := ((nerveRings D) ⋙ forget₂ _ RingCat).obj (op (op t))) _ v

/-- When all but finitely many iterates vanish, the Taylor law is a finite sum. -/
private theorem s8h_taylor_of_vanish (T : TaylorComparison D) (M : F.Connection) (v : M.M)
    (s n : ℕ+) (K₀ : Finset (Fin F.dim → ℕ)) (hK : ∀ ν ∉ K₀, M.iterate ν v = 0) :
    (T.atVertex M (⦋1⦌, op s, op n) 1 v : (T.equiv.functor.obj M).obj.obj (op (op (⦋1⦌, op s, op n)))) =
      ∑ ν ∈ K₀, mulSection D (T.equiv.functor.obj M) (⦋1⦌, op s, op n)
        (residueAt D ⦋1⦌ s n (gamma D ⦋1⦌ s (fun _ => ν)))
        (T.atVertex M (⦋1⦌, op s, op n) 0 (M.iterate ν v)) := by
  obtain ⟨L, hL⟩ := T.laws.taylor M v s n
  rw [hL (L ∪ K₀) Finset.subset_union_left]
  symm
  refine Finset.sum_subset Finset.subset_union_right fun ν _ hν => ?_
  rw [hK ν hν, map_zero]
  exact s8h_mulSection_zero D _ _ _

/-- The Newton element of multi-index zero is one. -/
private theorem s8h_gamma_zero (s n : ℕ+) :
    residueAt D ⦋1⦌ s n (gamma D ⦋1⦌ s (fun _ _ => 0)) = 1 := by
  have h := gamma_spec D ⦋1⦌ s n (fun _ _ => 0)
  dsimp only at h
  rw [Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ => ?_, one_mul] at h
  · simpa only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one] using h
  · rw [d_zero, map_one, map_one]
    exact map_one (D.polynomial.app (⦋1⦌, op s, op n)).hom

end s8h_taylor_helpers

section s8h_line_taylor

private theorem s8h_d_one : d 1 = 1 := by
  rw [d_eq_prod, Finset.prod_range_one, zero_add, qInt_eq_sum, Finset.sum_range_one, pow_zero]

/-- On the line, the first Newton element is the difference of the endpoint coordinates. -/
private theorem s8h_gamma_one (D : Diagonal s8h_line) (s n : ℕ+) :
    residueAt D ⦋1⦌ s n (gamma D ⦋1⦌ s (fun _ _ => 1)) =
      D.endpoint (⦋1⦌, op s, op n) 1 (s8h_line.x 0) -
        D.endpoint (⦋1⦌, op s, op n) 0 (s8h_line.x 0) := by
  have h := gamma_spec D ⦋1⦌ s n (fun _ _ => 1)
  dsimp only at h
  rw [Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ => ?_, one_mul] at h
  · rw [h]
    simp only [Finset.prod_range_one, pow_zero, one_mul, Fin.prod_univ_one, Fin.succ_zero_eq_one]
  · rw [s8h_d_one, map_one, map_one]
    exact map_one (D.polynomial.app (⦋1⦌, op s, op n)).hom

private theorem s8h_iterate_line (M : s8h_line.Connection) (ν : Fin s8h_line.dim → ℕ) (v : M.M) :
    M.iterate ν v = (M.D 0)^[ν 0] v := rfl

end s8h_line_taylor

/-- Paper: Complete Example I.3.4.2.4, p. 95. The rank-two Taylor transport fixes e₀
and adds (y−x)e₀ to e₁, simultaneously at all finite precisions. -/
theorem two_step_transport : ∃ (F : Frame) (D : Diagonal F) (T : TaylorComparison D)
    (i : Fin F.dim) (e : F.R.obj ≃+* Polynomial ℤ) (M : F.Connection)
    (b : Module.Basis (Fin 2) (PowerSeries F.R.obj) M.M),
    F.dim = 1 ∧ e (F.coord (MvPolynomial.X i)) = Polynomial.X ∧
    M.D i (b 0) = 0 ∧ M.D i (b 1) = b 0 ∧ ∀ s n : ℕ+,
    let t : Shape := (⦋1⦌, op s, op n)
    let E := (T.equiv.functor.obj M).obj.obj (op (op t))
    (T.atVertex M t 1 (b 0) : E) = (T.atVertex M t 0 (b 0) : E) ∧
    (T.atVertex M t 1 (b 1) : E) = @Add.add E _ (T.atVertex M t 0 (b 1))
      (mulSection D (T.equiv.functor.obj M) t (D.endpoint t 1 (F.x i) - D.endpoint t 0 (F.x i))
        (T.atVertex M t 0 (b 0))) := by
  obtain ⟨D⟩ := exists_diagonal s8h_line
  obtain ⟨T⟩ := taylor_transport D
  let M := s8h_lineConnection
  let b : Module.Basis (Fin 2) (PowerSeries s8h_line.R.obj) M.M :=
    Pi.basisFun (PowerSeries s8h_line.R.obj) (Fin 2)
  have hb (k : Fin 2) : @Eq (Fin 2 → PowerSeries s8h_line.R.obj) (b k) (Pi.single k 1) :=
    Pi.basisFun_apply _ _ k
  have h1 : (Pi.single 0 1 : Fin 2 → PowerSeries s8h_line.R.obj) 1 = 0 :=
    Pi.single_eq_of_ne (by decide) _
  have h0 : (Pi.single 0 1 : Fin 2 → PowerSeries s8h_line.R.obj) 0 = 1 := Pi.single_eq_same _ _
  have hD0' : s8h_twoStep s8h_line 0 (Pi.single 0 1) = 0 := by
    funext j
    revert j
    rw [Fin.forall_fin_two]
    exact ⟨by rw [s8h_twoStep_zero, h0, h1, s8h_partial_one, map_zero, add_zero]; rfl,
      by rw [s8h_twoStep_one, h1, map_zero]; rfl⟩
  have hD1' : s8h_twoStep s8h_line 0 (Pi.single 1 1) = Pi.single 0 1 := by
    have h1' : (Pi.single 1 1 : Fin 2 → PowerSeries s8h_line.R.obj) 1 = 1 :=
      Pi.single_eq_same _ _
    have h0' : (Pi.single 1 1 : Fin 2 → PowerSeries s8h_line.R.obj) 0 = 0 :=
      Pi.single_eq_of_ne (by decide) _
    funext j
    revert j
    rw [Fin.forall_fin_two]
    exact ⟨by rw [s8h_twoStep_zero, h0', h1', map_zero, map_one, zero_add, h0],
      by rw [s8h_twoStep_one, h1', s8h_partial_one, h1]⟩
  have hD0 : M.D 0 (b 0) = 0 := (congrArg (s8h_twoStep s8h_line 0) (hb 0)).trans hD0'
  have hD1 : M.D 0 (b 1) = b 0 :=
    (congrArg (s8h_twoStep s8h_line 0) (hb 1)).trans (hD1'.trans (hb 0).symm)
  have hit0 (k : ℕ) : (M.D 0)^[k + 1] (b 0) = 0 := by
    rw [Function.iterate_succ_apply, hD0, iterate_map_zero]
  have hit1 (k : ℕ) : (M.D 0)^[k + 2] (b 1) = 0 := by
    rw [Function.iterate_succ_apply, hD1, hit0]
  have hν (ν : Fin s8h_line.dim → ℕ) : ν = fun _ => ν 0 := funext fun i => by
    rw [Subsingleton.elim i 0]
  refine ⟨s8h_line, D, T, 0, RingEquiv.refl _, M, b, rfl, s8h_line_coord 0, hD0, hD1,
    fun s n => ⟨?_, ?_⟩⟩
  · rw [s8h_taylor_of_vanish D T M (b 0) s n {fun _ => 0} (fun ν hν' => ?_),
      Finset.sum_singleton, s8h_iterate_line, Function.iterate_zero, id_eq]
    · exact (congrArg (fun c => mulSection D _ _ c _) (s8h_gamma_zero D s n)).trans
        (s8h_mulSection_one D _ _ _)
    · obtain ⟨k, hk⟩ : ∃ k, ν 0 = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 =>
        hν' (Finset.mem_singleton.mpr ((hν ν).trans (by rw [h0])))
      rw [s8h_iterate_line, hk, hit0]
  · have hne : (fun _ => 0 : Fin s8h_line.dim → ℕ) ≠ fun _ => 1 := fun h =>
      zero_ne_one (congrFun h 0)
    rw [s8h_taylor_of_vanish D T M (b 1) s n {fun _ => 0, fun _ => 1} (fun ν hν' => ?_),
      Finset.sum_pair hne, s8h_iterate_line, s8h_iterate_line, Function.iterate_zero, id_eq,
      Function.iterate_one, hD1]
    · exact congrArg₂ (· + ·)
        ((congrArg (fun c => mulSection D _ _ c _) (s8h_gamma_zero D s n)).trans
          (s8h_mulSection_one D _ _ _))
        (congrArg (fun c => mulSection D _ _ c _) (s8h_gamma_one D s n))
    · obtain ⟨k, hk⟩ : ∃ k, ν 0 = k + 2 := ⟨ν 0 - 2, by
        have h0 : ν 0 ≠ 0 := fun h0 => hν' (Finset.mem_insert.mpr
          (Or.inl ((hν ν).trans (by rw [h0]))))
        have h1 : ν 0 ≠ 1 := fun h1 => hν' (Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr ((hν ν).trans (by rw [h1]))))
        omega⟩
      rw [s8h_iterate_line, hk, hit1]

/-- Paper: Complete Example I.3.4.2.4, p. 95. The degree-two Newton term in the scalar
Taylor polynomial combines with the first derivative to transport x² to y². -/
theorem square_transport {B : Type*} [CommRing B] (q x y : B) :
    x^2 + (1 + q) * x * (y - x) + (y - x) * (y - q*x) = y^2 := by ring

/-- Paper: Complete Example I.3.4.2.4, p. 95. A generator fixed by D fails the factorial
test when its image modulo (2,h) is nonzero. -/
theorem fixed_generator_fails (M : ModuleCat.{0} (PowerSeries F.R.obj)) (opD : Fin F.dim → M →+ M)
    (i : Fin F.dim) (v : M) (fixed : opD i v = v)
    (nondiv : ¬ ∃ w z : M, v = 2 • w + (PowerSeries.X : PowerSeries F.R.obj) • z) :
    ¬ F.FactorialQN M opD := by
  intro h
  obtain ⟨k₀, hk⟩ := h v i 2
  obtain ⟨w, z, hwz⟩ := hk k₀ le_rfl
  rw [Function.iterate_fixed fixed] at hwz
  exact nondiv ⟨w, z, hwz⟩

/-- Paper: Complete Example I.3.4.2.4, p. 95. On the rank-one module on the integral line,
D(a) = ∂q(a) + γ(a) obeys the scalar rule and fixes the generator one.
Its iterates on that generator already fail factorial convergence modulo two. -/
theorem rank_one_obstruction : ∃ (F : Frame) (i : Fin F.dim) (e : F.R.obj ≃+* Polynomial ℤ),
    F.dim = 1 ∧ e (F.coord (MvPolynomial.X i)) = Polynomial.X ∧
    let A := PowerSeries F.R.obj
    let opD := fun j => F.partialOp j + (F.shift j).toAddMonoidHom
    opD i 1 = 1 ∧ (∀ a b : A, opD i (a*b) = F.partialOp i a * b + F.shift i a * opD i b) ∧
      ¬ F.FactorialQN (ModuleCat.of A A) opD := by
  refine ⟨s8h_lineFrame, ⟨0, Nat.zero_lt_one⟩,
    (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv, rfl, ?_, ?_⟩
  · show MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) (MvPolynomial.X 0) = Polynomial.X
    simp only [MvPolynomial.uniqueAlgEquiv, AlgEquiv.coe_mk, Equiv.coe_fn_mk,
      MvPolynomial.eval₂_X]
  intro A opD
  have h1 : opD ⟨0, Nat.zero_lt_one⟩ 1 = 1 := by
    simp only [opD, AddMonoidHom.add_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, map_one, s8h_partial_one, zero_add]
  refine ⟨h1, fun a b => ?_, ?_⟩
  · simp only [opD, AddMonoidHom.add_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, map_mul]
    rw [s8h_leibniz]
    ring
  · refine fixed_generator_fails (ModuleCat.of A A) opD _ (1 : A) h1 ?_
    rintro ⟨w, z, hwz⟩
    exact s8h_one_not_div w z hwz

/-- Paper: Complete (I.3.4.2.4), p. 94. The mixed iterate in increasing order. -/
theorem Connection.iterate_apply (M : F.Connection) (ν : Fin F.dim → ℕ) (v : M.M) :
    M.iterate ν v = (List.finRange F.dim).foldr (fun i w => (M.D i)^[ν i] w) v := by rfl

end Masullo.ADII.Site.Frame
