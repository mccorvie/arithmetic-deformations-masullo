module

public import Masullo.AppendixA.AffineDiagram.TaylorOperators
import Masullo.AppendixA.AffineDiagram.TaylorComparison_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.1, p. 46: Lemma 4.2.6 and Example 4.2.1.

The Taylor comparison of ordinary and Jackson forms at precision `hᵐ` (Lemma 4.2.6), built from
the coefficient rings `(R/hᵐR)[1/m!]` and Taylor operators of `Sec4h`, and the translation
computation of Example 4.2.1 over `S₂[1/2]`. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory
open Masullo.ADII (h jacksonComplex)
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section Sec4iJackson

private theorem sec4i_isLocalizedModule (R : Type) [CommRing R] [Algebra S R] (m : ℕ) :
    IsLocalizedModule (Submonoid.powers ((m.factorial : ℕ) : S)) (rmLocOf R m).toLinearMap := by
  refine isLocalizedModule_iff_isLocalization.mpr ?_
  have he : Algebra.algebraMapSubmonoid (Rm R m) (Submonoid.powers ((m.factorial : ℕ) : S)) =
      Submonoid.powers ((m.factorial : ℕ) : Rm R m) := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact congrArg Submonoid.powers (map_natCast (algebraMap S (Rm R m)) _)
  rw [he]
  exact instIsLocRmLocSec4h R m

/-- Two `S`-linear endomorphisms of `(R/hᵐR)[1/m!]` agreeing on reductions of the completion
agree. -/
private theorem sec4i_ext (R : Type) [CommRing R] [Algebra S R] (m : ℕ)
    (N N' : RmLoc R m →ₗ[S] RmLoc R m)
    (hN : ∀ b : AdicCompletion (hIdeal R) R,
      N (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m)) =
        N' (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m))) : N = N' := by
  have := sec4i_isLocalizedModule R m
  refine IsLocalizedModule.linearMap_ext (Submonoid.powers ((m.factorial : ℕ) : S))
    (rmLocOf R m).toLinearMap (rmLocOf R m).toLinearMap (LinearMap.ext fun y ↦ ?_)
  obtain ⟨b, rfl⟩ := AdicCompletion.surjective_evalₐ (hIdeal R) m y
  exact hN b

open scoped Pointwise in
private theorem sec4i_jackson_ker {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d)
    (m : ℕ) (i : Fin d) (b : AdicCompletion (hIdeal R) R)
    (hb : AdicCompletion.evalₐ (hIdeal R) m b = 0) :
    AdicCompletion.evalₐ (hIdeal R) m (g.jackson i b) = 0 := by
  have he : (hIdeal R ^ m • ⊤ : Ideal R) = hIdeal R ^ m := by simp
  have hb' : AdicCompletion.eval (hIdeal R) R m b = 0 := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval (hIdeal R) b (le_of_eq he.symm), hb, map_zero]
  have hfg : (hIdeal R).FG := Submodule.fg_span_singleton _
  have hI : hIdeal R = Ideal.span {algebraMap S R h} := rfl
  have hpow : hIdeal R ^ m = Ideal.span {algebraMap S R (h ^ m)} := by
    rw [hI, Ideal.span_singleton_pow, map_pow]
  have hsm : (hIdeal R ^ m • ⊤ : Submodule R (AdicCompletion (hIdeal R) R)) =
      algebraMap S R (h ^ m) • ⊤ := by
    rw [hpow, Submodule.ideal_span_singleton_smul]
  rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval hfg, hsm] at hb'
  obtain ⟨c, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hb'
  rw [algebraMap_smul, map_smul, ← algebraMap_smul R, map_smul, Algebra.smul_def]
  have h0 : algebraMap R (R ⧸ hIdeal R ^ m) (algebraMap S R (h ^ m)) = 0 := by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) m
  rw [h0, zero_mul]

private theorem sec4i_jackson_descend {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (i : Fin d) :
    ∃ N₀ : Rm R m →ₗ[S] Rm R m, ∀ b : AdicCompletion (hIdeal R) R,
      N₀ (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m) =
        (AdicCompletion.evalₐ (hIdeal R) m (g.jackson i b) : Rm R m) := by
  let π : AdicCompletion (hIdeal R) R →ₗ[S] Rm R m :=
    ((AdicCompletion.evalₐ (hIdeal R) m).restrictScalars S).toLinearMap
  have hπ : Function.Surjective π := AdicCompletion.surjective_evalₐ (hIdeal R) m
  have hle : LinearMap.ker π ≤ LinearMap.ker (π ∘ₗ g.jackson i) := fun b hb ↦
    sec4i_jackson_ker g m i b hb
  refine ⟨(LinearMap.ker π).liftQ (π ∘ₗ g.jackson i) hle ∘ₗ
    (π.quotKerEquivOfSurjective hπ).symm.toLinearMap, fun b ↦ ?_⟩
  have hs : (π.quotKerEquivOfSurjective hπ).symm (π b) = Submodule.Quotient.mk b :=
    (LinearEquiv.symm_apply_eq _).mpr rfl
  exact congrArg ((LinearMap.ker π).liftQ (π ∘ₗ g.jackson i) hle) hs

private theorem sec4i_denominator_injective {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (i : Fin d) :
    Function.Injective
      ((algebraMap S (AdicCompletion (hIdeal R) R) h * g.coord i) * ·) := by
  intro z z' hz
  have h1 : algebraMap S (AdicCompletion (hIdeal R) R) h * g.coord i * (z - z') =
      g.scaling i 0 - 0 := by
    rw [mul_sub, sub_eq_zero.mpr hz, map_zero, sub_zero]
  have h2 : algebraMap S (AdicCompletion (hIdeal R) R) h * g.coord i * 0 =
      g.scaling i 0 - 0 := by
    rw [mul_zero, map_zero, sub_zero]
  exact sub_eq_zero.mp ((g.existsUnique_difference i 0).unique h1 h2)

private theorem sec4i_jackson_commute {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (i j : Fin d) : Function.Commute (g.jackson i) (g.jackson j) := by
  by_cases hij : i = j
  · subst j
    exact fun _ ↦ rfl
  let a (k : Fin d) := algebraMap S (AdicCompletion (hIdeal R) R) h * g.coord k
  have exchange (k l : Fin d) (hkl : k ≠ l) (b : AdicCompletion (hIdeal R) R) :
      a k * (a l * g.jackson k (g.jackson l b)) =
        g.scaling k (g.scaling l b) - g.scaling k b - (g.scaling l b - b) := by
    have fixh : g.scaling k (algebraMap S (AdicCompletion (hIdeal R) R) h) =
        algebraMap S (AdicCompletion (hIdeal R) R) h :=
      (g.scaling k).toAlgHom.map_algebraMap h
    have fix : g.scaling k (a l) = a l := by
      dsimp only [a]
      rw [map_mul, fixh, (g.scaling_spec k).2.2.2, ite_eq_right hkl.symm]
    calc
      _ = a l * (a k * g.jackson k (g.jackson l b)) := mul_left_comm ..
      _ = a l * (g.scaling k (g.jackson l b) - g.jackson l b) := by rw [g.jackson_spec]
      _ = g.scaling k (a l * g.jackson l b) - a l * g.jackson l b := by
        rw [mul_sub, map_mul, fix]
      _ = _ := by rw [g.jackson_spec, map_sub]
  intro b
  apply (sec4i_denominator_injective g i).comp (sec4i_denominator_injective g j)
  change a i * (a j * g.jackson i (g.jackson j b)) = a i * (a j * g.jackson j (g.jackson i b))
  rw [exchange i j hij, mul_left_comm (a i) (a j), exchange j i (Ne.symm hij),
    g.scaling_commute i j b]
  ring

/-- Reduction `R̂ → (R/hᵐR)[1/m!]` as a ring map. -/
private theorem sec4i_red (R : Type) [CommRing R] [Algebra S R] (m : ℕ) :
    ∃ ρ : AdicCompletion (hIdeal R) R →+* RmLoc R m,
      (∀ b, rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m) = ρ b) ∧
      (∀ r : R, ρ (algebraMap R _ r) = rmLocOf R m (rmMk R m r)) ∧
      ∀ s : S, ρ (algebraMap S _ s) = algebraMap S _ s := by
  let ρ : AdicCompletion (hIdeal R) R →+* RmLoc R m :=
    (rmLocOf R m).toRingHom.comp (AdicCompletion.evalₐ (hIdeal R) m).toRingHom
  have h3 : ∀ r : R, ρ (algebraMap R _ r) = rmLocOf R m (rmMk R m r) := fun r ↦
    congrArg (rmLocOf R m) (AdicCompletion.evalₐ_of (hIdeal R) m r)
  refine ⟨ρ, fun _ ↦ rfl, h3, fun s ↦ ?_⟩
  rw [IsScalarTower.algebraMap_apply S R (AdicCompletion (hIdeal R) R), h3, AlgHom.commutes,
    AlgHom.commutes]

private theorem sec4i_jackson_one {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d)
    (i : Fin d) : g.jackson i 1 = 0 := by
  apply sec4i_denominator_injective g i
  change algebraMap S (AdicCompletion (hIdeal R) R) h * g.coord i * g.jackson i 1 =
    algebraMap S (AdicCompletion (hIdeal R) R) h * g.coord i * 0
  rw [g.jackson_spec, map_one, sub_self, mul_zero]

end Sec4iJackson

section Sec4iIntertwine

private theorem sec4i_rmLocMap_algebraMap {A B : Type} [CommRing A] [Algebra S A] [CommRing B]
    [Algebra S B] (f : A →ₐ[S] B) (m : ℕ) (s : S) :
    rmLocMap f m (algebraMap S (RmLoc A m) s) = algebraMap S (RmLoc B m) s := by
  rw [← (rmLocOf A m).commutes s, rmLocMap_of, (rmMap f m).commutes, (rmLocOf B m).commutes]

private theorem sec4i_coordLoc_id (n m : ℕ) (j : Fin n) :
    coordLoc (Graph.identityChart n) m j = rmLocOf P[n] m (rmMk P[n] m (MvPolynomial.X j)) := by
  rw [coordLoc, Graph.identityChart_map]
  rfl

/-- A ring map `rmLocMap f` out of a polynomial factor intertwines two derivations as soon as it
does so on the coordinates. -/
private theorem sec4i_intertwine {n : ℕ} {B : Type} [CommRing B] [Algebra S B] (m : ℕ)
    (f : P[n] →ₐ[S] B) (D : Derivation S (RmLoc P[n] m) (RmLoc P[n] m))
    (D' : Derivation S (RmLoc B m) (RmLoc B m))
    (hX : ∀ j, D' (rmLocMap f m (rmLocOf P[n] m (rmMk P[n] m (MvPolynomial.X j)))) =
      rmLocMap f m (D (rmLocOf P[n] m (rmMk P[n] m (MvPolynomial.X j)))))
    (b : RmLoc P[n] m) : D' (rmLocMap f m b) = rmLocMap f m (D b) := by
  have hmul : ∀ a c : RmLoc P[n] m, D' (rmLocMap f m a) = rmLocMap f m (D a) →
      D' (rmLocMap f m c) = rmLocMap f m (D c) →
      D' (rmLocMap f m (a * c)) = rmLocMap f m (D (a * c)) := by
    intro a c ha hc
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, hc, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  have hpoly : ∀ p : P[n], D' (rmLocMap f m (rmLocOf P[n] m (rmMk P[n] m p))) =
      rmLocMap f m (D (rmLocOf P[n] m (rmMk P[n] m p))) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C s =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
        sec4i_rmLocMap_algebraMap, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul]
      exact hmul _ _ hp (hX j)
  obtain ⟨k, y, hy⟩ := IsLocalization.Away.surj ((m.factorial : ℕ) : Rm P[n] m) b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hN : algebraMap (Rm P[n] m) (RmLoc P[n] m) ((m.factorial : ℕ) : Rm P[n] m) ^ k =
      ((m.factorial ^ k : ℕ) : RmLoc P[n] m) := by
    rw [map_natCast, Nat.cast_pow]
  rw [hN] at hy
  have h2 : rmLocOf P[n] m (rmMk P[n] m p) = b * ((m.factorial ^ k : ℕ) : RmLoc P[n] m) :=
    hy.symm
  have h1 := hpoly p
  rw [h2, map_mul, map_natCast, Derivation.leibniz, Derivation.leibniz, Derivation.map_natCast,
    Derivation.map_natCast, smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul, smul_eq_mul,
    map_mul, map_natCast] at h1
  have hu : IsUnit ((m.factorial ^ k : ℕ) : RmLoc B m) := by
    rw [Nat.cast_pow]
    exact (isUnit_factorial_rmLoc B m).pow k
  exact hu.mul_left_cancel h1

private theorem sec4i_map_inverse {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (N : ℕ)
    (hu : IsUnit (N : A)) : φ (Ring.inverse (N : A)) = Ring.inverse (N : B) := by
  have h1 : φ (Ring.inverse (N : A)) * (N : B) = 1 := by
    rw [← map_natCast φ, ← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
  have hu' : IsUnit (N : B) := by
    rw [← map_natCast φ]
    exact hu.map φ
  exact hu'.mul_right_cancel (h1.trans (Ring.inverse_mul_cancel _ hu').symm)

/-- A ring map intertwining coordinates and derivations intertwines the Taylor operators. -/
private theorem sec4i_taylor_map {A B : Type} [CommRing A] [Algebra S A] [CommRing B]
    [Algebra S B] (φ : A →+* B) (hφ : ∀ s, φ (algebraMap S A s) = algebraMap S B s)
    (x : A) (D : A →ₗ[S] A) (x' : B) (D' : B →ₗ[S] B) (m : ℕ) (hx : φ x = x')
    (hD : ∀ b, D' (φ b) = φ (D b))
    (hu : ∀ a < m, IsUnit (((a + 1).factorial : ℕ) : A)) (b : A) :
    taylor B x' D' m (φ b) = φ (taylor A x D m b) := by
  have hpow : ∀ (a : ℕ) (c : A), (D' ^ a) (φ c) = φ ((D ^ a) c) := by
    intro a
    induction a with
    | zero => intro c; rfl
    | succ a ih =>
      intro c
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hD]
  rw [taylor, taylor]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow]
  exact Finset.sum_congr rfl fun a ha ↦ by
    rw [hpow, sec4i_map_inverse φ _ (hu a (Finset.mem_range.mp ha)), hφ, hx]

private theorem sec4i_taylor_two {A : Type} [CommRing A] [Algebra S A] (x : A) (D : A →ₗ[S] A)
    (b : A) : taylor A x D 2 b = b + Ring.inverse 2 * algebraMap S A h * x * D b := by
  rw [taylor, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, pow_zero, pow_one, one_apply_eq_self,
    zero_add, Nat.factorial_one, Nat.cast_one, Ring.inverse_one, mul_one, one_smul, smul_eq_mul,
    Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat]

private theorem sec4i_taylorInv_two {A : Type} [CommRing A] [Algebra S A] (x : A)
    (D : A →ₗ[S] A) (b : A) :
    taylorInv A x D 2 b = b - Ring.inverse 2 * algebraMap S A h * x * D b := by
  rw [taylorInv, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
    sec4i_taylor_two]
  ring

private theorem sec4i_hpow_rmLoc (R : Type) [CommRing R] [Algebra S R] (m : ℕ) :
    algebraMap S (RmLoc R m) h ^ m = 0 := by
  rw [← map_pow, IsScalarTower.algebraMap_apply S (Rm R m) (RmLoc R m)]
  have h0 : algebraMap S (Rm R m) (h ^ m) = 0 := by
    change Ideal.Quotient.mk (hIdeal R ^ m) (algebraMap S R (h ^ m)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) m
  rw [h0, map_zero]

private theorem sec4i_isUnit_two (A : Type) [CommRing A] [Algebra S A] :
    IsUnit (2 : RmLoc A 2) := by
  have hu := taylor_factorial_isUnit A 2 1 (by norm_num)
  simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at hu
  exact hu

private theorem sec4i_map_inverse_two {A B : Type} [CommRing A] [Algebra S A] [CommRing B]
    [Algebra S B] (φ : RmLoc A 2 →+* RmLoc B 2) :
    φ (Ring.inverse 2) = Ring.inverse 2 := by
  have hu : IsUnit ((2 : ℕ) : RmLoc A 2) := by
    rw [Nat.cast_ofNat]
    exact sec4i_isUnit_two A
  have h1 := sec4i_map_inverse φ 2 hu
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at h1
  exact h1

end Sec4iIntertwine

/-! ### Lemma 4.2.6: Taylor comparison of ordinary and Jackson forms -/

section Comparison

variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) (m : ℕ)

/-- Paper: Complete Lemma A.4.2.6, p. 514. The ordinary partial derivatives commute. -/
theorem ordPartialLoc_commute (i j : Fin d) :
    Function.Commute (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m)
      (ordPartialLoc g m j : RmLoc R m →ₗ[S] RmLoc R m) := by
  have hc : ∀ (D : Derivation S (RmLoc R m) (RmLoc R m)) (k l : Fin d),
      D (if k = l then (1 : RmLoc R m) else 0) = 0 := by
    intro D k l
    split_ifs
    · exact D.map_one_eq_zero
    · exact map_zero D
  have hE : ordPartialLoc g m i + ⁅ordPartialLoc g m i, ordPartialLoc g m j⁆ =
      ordPartialLoc g m i := by
    refine (exists_ordPartialLoc g m i).unique (fun k ↦ ?_) (ordPartialLoc_coord g m i)
    rw [add_apply, Derivation.commutator_apply, ordPartialLoc_coord,
      ordPartialLoc_coord, hc, hc, sub_zero, add_zero]
  intro z
  have h1 := congrArg (fun D : Derivation S (RmLoc R m) (RmLoc R m) ↦ D z) hE
  simp only [add_apply, Derivation.commutator_apply, add_eq_left] at h1
  exact sub_eq_zero.mp h1

/-- Paper: Complete Lemma A.4.2.6, p. 514. Ordinary differential forms in the étale coordinates at precision
`hᵐ` after inverting `m!`: cochains on increasing wedges with the ordinary differential. -/
@[expose] def ordinaryFormsLoc : CochainComplex (ModuleCat.{0} S) ℕ :=
  jacksonComplex (fun i ↦ (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m)) (ordPartialLoc_commute g m)

/-- Paper: Complete Lemma A.4.2.6, p. 514. The Jackson derivative `∇_{q,i}` of Definition 2.2.3 descends to
`(R/hᵐR)[1/m!]`: it is the unique `S`-linear map acting by `∇_{q,i}` on reductions of elements
of the `h`-adic completion `R̂` (uniqueness because `m!` acts invertibly on the target). -/
theorem exists_jacksonLoc (i : Fin d) :
    ∃! N : RmLoc R m →ₗ[S] RmLoc R m, ∀ b : AdicCompletion (hIdeal R) R,
      N (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m)) =
        rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m (g.jackson i b) : Rm R m) := by
  have := sec4i_isLocalizedModule R m
  obtain ⟨N₀, hN₀⟩ := sec4i_jackson_descend g m i
  have hmap : ∀ b : AdicCompletion (hIdeal R) R,
      IsLocalizedModule.map (Submonoid.powers ((m.factorial : ℕ) : S))
        (rmLocOf R m).toLinearMap (rmLocOf R m).toLinearMap N₀
        (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m)) =
      rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m (g.jackson i b) : Rm R m) := fun b ↦
    (IsLocalizedModule.map_apply (Submonoid.powers ((m.factorial : ℕ) : S))
      (rmLocOf R m).toLinearMap (rmLocOf R m).toLinearMap N₀ _).trans (congrArg _ (hN₀ b))
  exact ⟨_, hmap, fun N' hN' ↦ sec4i_ext R m _ _ fun b ↦ (hN' b).trans (hmap b).symm⟩

/-- Paper: Complete Lemma A.4.2.6, p. 514. The Jackson derivative at precision `hᵐ`, after inverting `m!`. -/
def jacksonLoc (i : Fin d) : RmLoc R m →ₗ[S] RmLoc R m := (exists_jacksonLoc g m i).exists.choose

/-- Paper: Complete Lemma A.4.2.6, p. 514. `jacksonLoc` is the reduction of `∇_{q,i}`. -/
theorem jacksonLoc_spec (i : Fin d) (b : AdicCompletion (hIdeal R) R) :
    jacksonLoc g m i (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m)) =
      rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m (g.jackson i b) : Rm R m) :=
  (exists_jacksonLoc g m i).exists.choose_spec b

/-- Paper: Complete Lemma A.4.2.6, p. 514. The Jackson derivatives commute. -/
theorem jacksonLoc_commute (i j : Fin d) :
    Function.Commute (jacksonLoc g m i) (jacksonLoc g m j) := by
  have hc : jacksonLoc g m i ∘ₗ jacksonLoc g m j = jacksonLoc g m j ∘ₗ jacksonLoc g m i :=
    sec4i_ext R m _ _ fun b ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, jacksonLoc_spec, jacksonLoc_spec,
        jacksonLoc_spec, jacksonLoc_spec, sec4i_jackson_commute g i j b]
  exact fun z ↦ LinearMap.congr_fun hc z

/-- Paper: Complete Lemma A.4.2.6, p. 514. Jackson forms `(q-Ω^•_{R,g}/hᵐ)[1/m!]`. -/
@[expose] def jacksonFormsLoc : CochainComplex (ModuleCat.{0} S) ℕ :=
  jacksonComplex (jacksonLoc g m) (jacksonLoc_commute g m)

section Sec4iWeight

private theorem sec4i_weight_hom {R A : Type} [CommRing R] [CommRing A] (ι : R →+* A) (lam : A)
    (f : Polynomial A)
    (hroot : AdjoinRoot.root f * AdjoinRoot.root f = AdjoinRoot.of f lam * AdjoinRoot.root f)
    (ν : R → A) (hadd : ∀ r s, ν (r + s) = ν r + ν s) (hone : ν 1 = 0)
    (hmul : ∀ r s, ν (r * s) = ν r * ι s + ι r * ν s + lam * ν r * ν s) :
    ∃ Φ : R →+* AdjoinRoot f,
      ∀ r, Φ r = AdjoinRoot.of f (ι r) + AdjoinRoot.of f (ν r) * AdjoinRoot.root f := by
  have hz : ν 0 = 0 := by
    have h0 := hadd 0 0
    rw [add_zero] at h0
    exact left_eq_add.mp h0
  refine ⟨{
    toFun := fun r ↦ AdjoinRoot.of f (ι r) + AdjoinRoot.of f (ν r) * AdjoinRoot.root f
    map_one' := by rw [hone, map_one, map_one, map_zero, zero_mul, add_zero]
    map_mul' := fun r s ↦ by
      simp only [map_mul, map_add, hmul]
      linear_combination (-(AdjoinRoot.of f (ν r) * AdjoinRoot.of f (ν s))) * hroot
    map_zero' := by rw [hz, map_zero, map_zero, zero_mul, add_zero]
    map_add' := fun r s ↦ by
      simp only [map_add, hadd]
      ring }, fun r ↦ rfl⟩

private theorem sec4i_adjoin_inj {A : Type} [CommRing A] [Nontrivial A] (f : Polynomial A)
    (hf : f.Monic) (hdeg : f.natDegree = 2) (n : A)
    (hn : AdjoinRoot.of f n * AdjoinRoot.root f = 0) : n = 0 := by
  have h1 : AdjoinRoot.mk f (Polynomial.C n * Polynomial.X) = 0 := by
    rw [map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    exact hn
  rw [AdjoinRoot.mk_eq_zero] at h1
  by_contra hne
  have hq : (Polynomial.C n * Polynomial.X : Polynomial A) ≠ 0 := by
    intro h0
    have h2 := congrArg (fun p : Polynomial A ↦ p.coeff 1) h0
    simp only [Polynomial.coeff_C_mul_X, ite_true, Polynomial.coeff_zero] at h2
    exact hne h2
  refine hf.not_dvd_of_natDegree_lt hq ?_ h1
  rw [hdeg]
  exact lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
    one_lt_two

/-- Uniqueness of operators of weight `lam` (`ν(rs) = ν(r) s + r ν(s) + lam ν(r) ν(s)`) on an
étale algebra over a polynomial ring, for nilpotent `lam`: such a `ν` is a ring map into
`A[ε]/(ε² − lam ε)`, whose augmentation ideal is nilpotent. -/
private theorem sec4i_weight_unique {σ R A : Type} [CommRing R] [CommRing A]
    (κ : MvPolynomial σ S →+* R) (hκ : κ.Etale) (ι : R →+* A) (lam : A) (n : ℕ)
    (hlam : lam ^ n = 0) (ν ν' : R → A)
    (hadd : ∀ r s, ν (r + s) = ν r + ν s) (hone : ν 1 = 0)
    (hmul : ∀ r s, ν (r * s) = ν r * ι s + ι r * ν s + lam * ν r * ν s)
    (hadd' : ∀ r s, ν' (r + s) = ν' r + ν' s) (hone' : ν' 1 = 0)
    (hmul' : ∀ r s, ν' (r * s) = ν' r * ι s + ι r * ν' s + lam * ν' r * ν' s)
    (hC : ∀ s, ν (κ (MvPolynomial.C s)) = ν' (κ (MvPolynomial.C s)))
    (hX : ∀ j, ν (κ (MvPolynomial.X j)) = ν' (κ (MvPolynomial.X j))) : ν = ν' := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact funext fun r ↦ Subsingleton.elim _ _
  obtain ⟨f, hf⟩ : ∃ f : Polynomial A, f = Polynomial.X * (Polynomial.X - Polynomial.C lam) :=
    ⟨_, rfl⟩
  have hmonic : f.Monic := by
    rw [hf]
    exact Polynomial.monic_X.mul (Polynomial.monic_X_sub_C lam)
  have hdeg : f.natDegree = 2 := by
    rw [hf, Polynomial.Monic.natDegree_mul Polynomial.monic_X (Polynomial.monic_X_sub_C lam),
      Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  have hroot : AdjoinRoot.root f * AdjoinRoot.root f = AdjoinRoot.of f lam * AdjoinRoot.root f := by
    have h1 : AdjoinRoot.mk f (Polynomial.X * (Polynomial.X - Polynomial.C lam)) = 0 := by
      rw [← hf]
      exact AdjoinRoot.mk_self
    rw [map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h1
    linear_combination h1
  have hpow : ∀ k : ℕ, AdjoinRoot.root f ^ (k + 1) = AdjoinRoot.of f (lam ^ k) * AdjoinRoot.root f := by
    intro k
    induction k with
    | zero => rw [pow_zero, map_one, one_mul, zero_add, pow_one]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, map_mul]
      linear_combination AdjoinRoot.of f (lam ^ k) * hroot
  have hI : IsNilpotent (Ideal.span {AdjoinRoot.root f} : Ideal (AdjoinRoot f)) := by
    refine ⟨n + 1, ?_⟩
    rw [Ideal.span_singleton_pow, hpow, hlam, map_zero, zero_mul, Ideal.zero_eq_bot,
      Ideal.span_singleton_eq_bot]
  obtain ⟨Φ, hΦ⟩ := sec4i_weight_hom ι lam f hroot ν hadd hone hmul
  obtain ⟨Φ', hΦ'⟩ := sec4i_weight_hom ι lam f hroot ν' hadd' hone' hmul'
  have hκΦ : ∀ p, Φ (κ p) = Φ' (κ p) := by
    have hcomp : Φ.comp κ = Φ'.comp κ := MvPolynomial.ringHom_ext
      (fun s ↦ by simp only [RingHom.comp_apply, hΦ, hΦ', hC])
      (fun j ↦ by simp only [RingHom.comp_apply, hΦ, hΦ', hX])
    exact fun p ↦ RingHom.congr_fun hcomp p
  let algPR : Algebra (MvPolynomial σ S) R := κ.toAlgebra
  have hE : Algebra.Etale (MvPolynomial σ S) R := hκ
  let algPB : Algebra (MvPolynomial σ S) (AdjoinRoot f) := (Φ.comp κ).toAlgebra
  let g₁ : R →ₐ[MvPolynomial σ S] AdjoinRoot f := { Φ with commutes' := fun p ↦ rfl }
  let g₂ : R →ₐ[MvPolynomial σ S] AdjoinRoot f := { Φ' with commutes' := fun p ↦ (hκΦ p).symm }
  have hg : g₁ = g₂ := Algebra.FormallyUnramified.ext _ hI fun r ↦ by
    refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton'.mpr
      ⟨AdjoinRoot.of f (ν r) - AdjoinRoot.of f (ν' r), ?_⟩)
    change _ = Φ r - Φ' r
    rw [hΦ, hΦ']
    ring
  refine funext fun r ↦ sub_eq_zero.mp (sec4i_adjoin_inj f hmonic hdeg _ ?_)
  have h1 : Φ r = Φ' r := AlgHom.congr_fun hg r
  rw [hΦ, hΦ'] at h1
  rw [map_sub]
  linear_combination h1

private theorem sec4i_jacksonLoc_eq_of_leibniz {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (i : Fin d) (N₂ : RmLoc R m →ₗ[S] RmLoc R m) (hone : N₂ 1 = 0)
    (hmul : ∀ a b, N₂ (a * b) = N₂ a * b + a * N₂ b +
      algebraMap S (RmLoc R m) h * coordLoc g m i * N₂ a * N₂ b)
    (hcoord : ∀ j, N₂ (coordLoc g m j) = if i = j then 1 else 0) : jacksonLoc g m i = N₂ := by
  obtain ⟨ρ, hρ, hρR, hρS⟩ := sec4i_red R m
  let ι : R →+* RmLoc R m := (rmLocOf R m).toRingHom.comp (rmMk R m).toRingHom
  have hι : ∀ r, ι r = ρ (algebraMap R _ r) := fun r ↦ (hρR r).symm
  have hν : ∀ r, jacksonLoc g m i (ι r) = ρ (g.jackson i (algebraMap R _ r)) := by
    intro r
    rw [hι, ← hρ, jacksonLoc_spec, hρ]
  have hx : ρ (g.coord i) = coordLoc g m i := hρR _
  have hlam : (algebraMap S (RmLoc R m) h * coordLoc g m i) ^ m = 0 := by
    rw [mul_pow, sec4i_hpow_rmLoc, zero_mul]
  have hS : ∀ (L : RmLoc R m →ₗ[S] RmLoc R m), L 1 = 0 → ∀ s : S,
      L (ι (g.map (MvPolynomial.C s))) = 0 := by
    intro L hL s
    have h1 : ι (g.map (MvPolynomial.C s)) = s • (1 : RmLoc R m) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def, mul_one]
      exact ((rmLocOf R m).comp (rmMk R m)).commutes s
    rw [h1, map_smul, hL, smul_zero]
  have hJ1 : jacksonLoc g m i 1 = 0 := by
    have h1 := hν 1
    rw [map_one ι, map_one (algebraMap R _), sec4i_jackson_one, map_zero] at h1
    exact h1
  have key := sec4i_weight_unique g.map.toRingHom g.etale ι
    (algebraMap S (RmLoc R m) h * coordLoc g m i) m hlam
    (fun r ↦ jacksonLoc g m i (ι r)) (fun r ↦ N₂ (ι r))
    (fun r s ↦ by simp only [map_add])
    (by simp only [map_one, hJ1])
    (fun r s ↦ by
      have hsc : g.scaling i (algebraMap R _ s) = algebraMap S _ h * g.coord i *
          g.jackson i (algebraMap R _ s) + algebraMap R _ s :=
        eq_add_of_sub_eq (g.jackson_spec i _).symm
      change jacksonLoc g m i (ι (r * s)) = jacksonLoc g m i (ι r) * ι s +
        ι r * jacksonLoc g m i (ι s) +
        algebraMap S (RmLoc R m) h * coordLoc g m i * jacksonLoc g m i (ι r) *
          jacksonLoc g m i (ι s)
      rw [hν, hν, hν, map_mul (algebraMap R _), g.jackson_mul, hsc, hι, hι]
      simp only [map_mul, map_add, hρS, hx]
      ring)
    (fun r s ↦ by simp only [map_add])
    (by simp only [map_one, hone])
    (fun r s ↦ by simp only [map_mul, hmul])
    (fun s ↦ (hS _ hJ1 s).trans (hS _ hone s).symm)
    (fun j ↦ by
      have h1 : ι (g.map (MvPolynomial.X j)) = coordLoc g m j := rfl
      have h2 : ρ (g.coord j) = coordLoc g m j := hρR _
      change jacksonLoc g m i (ι (g.map (MvPolynomial.X j))) = N₂ (ι (g.map (MvPolynomial.X j)))
      rw [h1, hcoord, ← h2, ← hρ, jacksonLoc_spec, g.jackson_coord, hρ]
      split_ifs
      · exact map_one ρ
      · exact map_zero ρ)
  refine sec4i_ext R m _ _ fun b ↦ ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m)
  rw [← hr]
  exact congrFun key r

private theorem sec4i_taylor_one {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d)
    (m : ℕ) (i : Fin d) : taylorChart g m i 1 = 1 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h0 := sec4i_hpow_rmLoc R 0
    rw [pow_zero] at h0
    have hsub : Subsingleton (RmLoc R 0) := subsingleton_of_zero_eq_one h0.symm
    exact Subsingleton.elim _ _
  · have hT : taylorChart g m i = ∑ a ∈ Finset.range m,
        (Ring.inverse (((a + 1).factorial : ℕ) : RmLoc R m) * algebraMap S (RmLoc R m) h ^ a *
          coordLoc g m i ^ a) • (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m) ^ a := rfl
    rw [hT, LinearMap.sum_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm)]
    · simp only [LinearMap.smul_apply, pow_zero, one_apply_eq_self, zero_add, Nat.factorial_one,
        Nat.cast_one, Ring.inverse_one, mul_one, smul_eq_mul]
    · intro a _ ha
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
      have hk : ((ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m) ^ (k + 1)) 1 = 0 := by
        rw [pow_succ, mul_apply_eq_comp, Derivation.coeFn_coe, Derivation.map_one_eq_zero,
          map_zero]
      rw [LinearMap.smul_apply, hk, smul_zero]

/-- Reduction of Lemma 4.2.6 (`∇_{q,i} = T_i ∂_i`) to the weight-`h x_i` product rule for
`T_i ∂_i`. -/
private theorem sec4i_jacksonLoc_eq_taylor_of_leibniz {R : Type} [CommRing R] [Algebra S R]
    {d : ℕ} (g : Chart S R d) (m : ℕ) (i : Fin d)
    (hmul : ∀ a b : RmLoc R m, taylorChart g m i (ordPartialLoc g m i (a * b)) =
      taylorChart g m i (ordPartialLoc g m i a) * b +
        a * taylorChart g m i (ordPartialLoc g m i b) +
        algebraMap S (RmLoc R m) h * coordLoc g m i * taylorChart g m i (ordPartialLoc g m i a) *
          taylorChart g m i (ordPartialLoc g m i b)) :
    jacksonLoc g m i =
      taylorChart g m i ∘ₗ (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m) := by
  refine sec4i_jacksonLoc_eq_of_leibniz g m i _ ?_ hmul ?_
  · change taylorChart g m i (ordPartialLoc g m i 1) = 0
    rw [Derivation.map_one_eq_zero, map_zero]
  · intro j
    change taylorChart g m i (ordPartialLoc g m i (coordLoc g m j)) = _
    rw [ordPartialLoc_coord]
    by_cases hj : j = i
    · rw [ite_eq_left hj, ite_eq_left hj.symm, sec4i_taylor_one]
    · rw [ite_eq_right hj, ite_eq_right fun hk ↦ hj hk.symm, map_zero]

end Sec4iWeight

section Sec4iTaylorLeibniz

open Finset

private theorem rel343_22_deriv_pow_succ {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (n : ℕ) (z : A) :
    ((D : A →ₗ[K] A) ^ (n + 1)) z = D (((D : A →ₗ[K] A) ^ n) z) := by
  rw [pow_succ', mul_apply_eq_comp]
  rfl

private theorem rel343_22_iterated_leibniz {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (n : ℕ) (a b : A) :
    ((D : A →ₗ[K] A) ^ n) (a * b) = ∑ p ∈ antidiagonal n, (n.choose p.1 : A) *
      ((D : A →ₗ[K] A) ^ p.1) a * ((D : A →ₗ[K] A) ^ p.2) b := by
  let E : A →ₗ[K] A := D
  change (E ^ n) (a * b) = _
  simp only [mul_assoc]
  induction n with
  | zero =>
    simp only [Nat.antidiagonal_zero, sum_singleton, pow_zero, one_apply_eq_self,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_mul (fun i j ↦ (E ^ i) a * (E ^ j) b),
      rel343_22_deriv_pow_succ, ih, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ⟨i, j⟩ hij ↦ ?_
    have he : i + j = n := mem_antidiagonal.mp hij
    simp only [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul,
      rel343_22_deriv_pow_succ, ← Nat.choose_symm_of_eq_add he.symm, E]
    ring

private theorem rel343_22_inverse_factorial {A : Type} [CommRing A] (i j : ℕ)
    (hi : IsUnit (i.factorial : A)) (hj : IsUnit (j.factorial : A))
    (hij : IsUnit ((i + j).factorial : A)) :
    Ring.inverse ((i + j).factorial : A) * ((i + j).choose i : A) =
      Ring.inverse (i.factorial : A) * Ring.inverse (j.factorial : A) := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
  rw [Nat.add_sub_cancel_left] at hfac
  apply (hi.mul hj).mul_right_cancel
  calc
    _ = Ring.inverse ((i + j).factorial : A) *
        (((i + j).choose i : A) * (i.factorial : A) * (j.factorial : A)) := by ac_rfl
    _ = 1 := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hfac,
        Ring.inverse_mul_cancel _ hij]
    _ = _ := by
      rw [mul_mul_mul_comm, Ring.inverse_mul_cancel _ hi, Ring.inverse_mul_cancel _ hj, mul_one]

private theorem rel343_22_cross_sum {A : Type} [AddCommMonoid A] (n : ℕ) (f : ℕ → ℕ → A)
    (hf : ∀ i j, n ≤ i + j → f i j = 0) :
    ∑ k ∈ range n, ∑ p ∈ antidiagonal k, f p.1 p.2 =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), f i j := by
  simp only [Nat.sum_antidiagonal_eq_sum_range_succ f, Nat.succ_eq_add_one, sum_range_diag_flip]
  rw [sum_range_succ (fun i ↦ ∑ j ∈ range (n + 1), f i j)]
  have hn : ∑ j ∈ range (n + 1), f n j = 0 :=
    sum_eq_zero fun j _ ↦ hf n j (Nat.le_add_right _ _)
  rw [hn, add_zero]
  refine sum_congr rfl fun i _ ↦ sum_subset (range_mono (by omega)) ?_
  intro j _ hj
  exact hf i j (by rw [mem_range] at hj; omega)

private def rel343_22_taylor_term {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (lam : A) (k : ℕ) (z : A) : A :=
  (Ring.inverse ((k + 1).factorial : A) * lam ^ k) * ((D : A →ₗ[K] A) ^ (k + 1)) z

/-- The two endpoints of the iterated Leibniz formula give the ordinary product rule
terms. The antidiagonal of positive indices gives the correction. -/
private theorem rel343_22_taylor_term_leibniz {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (lam : A) (k : ℕ)
    (hu : ∀ n ≤ k + 2, IsUnit (n.factorial : A)) (a b : A) :
    let F := rel343_22_taylor_term D lam
    F (k + 1) (a * b) - (F (k + 1) a * b + a * F (k + 1) b) =
      ∑ p ∈ antidiagonal k, lam * F p.1 a * F p.2 b := by
  let E : A →ₗ[K] A := D
  let c (k : ℕ) := Ring.inverse ((k + 1).factorial : A) * lam ^ k
  have hD := rel343_22_iterated_leibniz D (k + 1 + 1) a b
  rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ'] at hD
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
    one_apply_eq_self] at hD
  change (E ^ (k + 1 + 1)) (a * b) = _ at hD
  have he : c (k + 1) * (∑ p ∈ antidiagonal k,
      ((k + 1 + 1).choose (p.1 + 1) : A) * (E ^ (p.1 + 1)) a *
        (E ^ (p.2 + 1)) b) =
      ∑ p ∈ antidiagonal k, lam * rel343_22_taylor_term D lam p.1 a *
        rel343_22_taylor_term D lam p.2 b := by
    rw [mul_sum]
    refine sum_congr rfl fun ⟨i, j⟩ hij ↦ ?_
    have hs : i + j = k := mem_antidiagonal.mp hij
    have hsum : i + 1 + (j + 1) = k + 1 + 1 := by omega
    have hcoeff := rel343_22_inverse_factorial (A := A) (i + 1) (j + 1)
      (hu _ (by omega)) (hu _ (by omega)) (hu _ (by omega))
    rw [hsum] at hcoeff
    dsimp only [rel343_22_taylor_term, c]
    calc
      _ = (Ring.inverse ((k + 1 + 1).factorial : A) * ((k + 1 + 1).choose (i + 1) : A)) *
          (lam ^ (k + 1) * (E ^ (i + 1)) a * (E ^ (j + 1)) b) := by ac_rfl
      _ = _ := by rw [hcoeff, ← hs, pow_succ, pow_add]; ac_rfl
  change c (k + 1) * (E ^ (k + 1 + 1)) (a * b) -
    (c (k + 1) * (E ^ (k + 1 + 1)) a * b + a * (c (k + 1) * (E ^ (k + 1 + 1)) b)) = _
  rw [hD, mul_add, mul_add, he]
  ring

private theorem rel343_22_weighted_leibniz {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (lam : A) (m : ℕ) (hnil : lam ^ m = 0)
    (hu : ∀ n ≤ m, IsUnit (n.factorial : A)) (a b : A) :
    let N (z : A) := ∑ k ∈ range m, rel343_22_taylor_term D lam k z
    N (a * b) = N a * b + a * N b + lam * N a * N b := by
  dsimp only
  cases m with
  | zero => simp only [range_zero, sum_empty, zero_mul, mul_zero, add_zero]
  | succ m =>
    let E : A →ₗ[K] A := D
    let F := rel343_22_taylor_term D lam
    let C (i j : ℕ) := lam * F i a * F j b
    let err (k : ℕ) := F k (a * b) - (F k a * b + a * F k b)
    have hzero (i j : ℕ) (hij : m ≤ i + j) : C i j = 0 := by
      have hz : lam ^ (i + j + 1) = 0 := pow_eq_zero_of_le (by omega) hnil
      rw [pow_succ, pow_add] at hz
      dsimp only [C, F, rel343_22_taylor_term]
      calc
        _ = (lam ^ i * lam ^ j * lam) *
            (Ring.inverse ((i + 1).factorial : A) * (E ^ (i + 1)) a *
              Ring.inverse ((j + 1).factorial : A) * (E ^ (j + 1)) b) := by ac_rfl
        _ = 0 := by rw [hz, zero_mul]
    have hbase : err 0 = 0 := by
      simp only [err, F, rel343_22_taylor_term, zero_add, pow_zero, pow_one, Nat.factorial_one,
        Nat.cast_one, Ring.inverse_one, one_mul, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
      ring
    have hsum : ∑ k ∈ range (m + 1), err k =
        ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), C i j := by
      rw [sum_range_succ', hbase, add_zero, ← rel343_22_cross_sum m C hzero]
      exact sum_congr rfl fun k hk ↦ rel343_22_taylor_term_leibniz D lam k
        (fun n hn ↦ hu n (by have := mem_range.mp hk; omega)) a b
    change ∑ k ∈ range (m + 1), F k (a * b) =
      (∑ k ∈ range (m + 1), F k a) * b + a * (∑ k ∈ range (m + 1), F k b) +
        lam * (∑ k ∈ range (m + 1), F k a) * (∑ k ∈ range (m + 1), F k b)
    dsimp only [err, C] at hsum
    rw [sum_sub_distrib, sum_add_distrib, sum_comm] at hsum
    simp only [mul_sum, sum_mul]
    exact sub_eq_iff_eq_add'.mp hsum

end Sec4iTaylorLeibniz

/-- Paper: Complete Lemma A.4.2.6, p. 514. Taylor expansion: `∇_{q,i} = T_i ∂_i`. -/
theorem jacksonLoc_eq_taylor (i : Fin d) :
    jacksonLoc g m i = taylorChart g m i ∘ₗ (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m) := by
  refine sec4i_jacksonLoc_eq_taylor_of_leibniz g m i fun a b ↦ ?_
  let D := ordPartialLoc g m i
  let lam := algebraMap S (RmLoc R m) h * coordLoc g m i
  have hnil : lam ^ m = 0 := by
    dsimp only [lam]
    rw [mul_pow, sec4i_hpow_rmLoc, zero_mul]
  have hfac (n : ℕ) (hn : n ≤ m) : IsUnit (n.factorial : RmLoc R m) := by
    cases n with
    | zero => simp only [Nat.factorial_zero, Nat.cast_one, isUnit_one]
    | succ n => exact taylor_factorial_isUnit R m n (Nat.lt_of_succ_le hn)
  simpa only [rel343_22_taylor_term, lam, D, mul_pow, ← mul_assoc, pow_succ, mul_apply_eq_comp,
    taylorChart, taylor, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Derivation.coeFn_coe]
    using rel343_22_weighted_leibniz D lam m hnil hfac a b

section Sec4iIso

private theorem sec4i_prod_ofFn_succAbove {M : Type} [Monoid M] : ∀ {r : ℕ} (f : Fin (r + 1) → M)
    (_ : ∀ a b, Commute (f a) (f b)) (j : Fin (r + 1)),
    (List.ofFn f).prod = f j * (List.ofFn fun k ↦ f (j.succAbove k)).prod := by
  intro r
  induction r with
  | zero =>
    intro f _ j
    obtain rfl : j = 0 := Fin.ext (by omega)
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons]
  | succ r ih =>
    intro f hf j
    cases j using Fin.cases with
    | zero =>
      rw [List.ofFn_succ, List.prod_cons]
      rfl
    | succ j =>
      rw [List.ofFn_succ, List.prod_cons, ih (fun k ↦ f k.succ) (fun a b ↦ hf _ _) j,
        List.ofFn_succ (f := fun k ↦ f (j.succ.succAbove k)), List.prod_cons, ← mul_assoc,
        ← mul_assoc, (hf 0 j.succ).eq]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]

private theorem sec4i_list_prod_bijective {A : Type} [AddCommGroup A] [Module S A]
    (L : List (A →ₗ[S] A)) (hL : ∀ T ∈ L, Function.Bijective T) : Function.Bijective L.prod := by
  induction L with
  | nil => exact Function.bijective_id
  | cons T L ih =>
    rw [List.prod_cons]
    exact (hL T List.mem_cons_self).comp (ih fun U hU ↦ hL U (List.mem_cons_of_mem _ hU))

private theorem sec4i_partial_taylor_commute {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (i k : Fin d) (hik : i ≠ k) :
    Commute (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m) (taylorChart g m k) := by
  have hDE : Commute (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m)
      (ordPartialLoc g m k : RmLoc R m →ₗ[S] RmLoc R m) :=
    LinearMap.ext fun z ↦ ordPartialLoc_commute g m i k z
  have hT : taylorChart g m k = ∑ a ∈ Finset.range m,
      (Ring.inverse (((a + 1).factorial : ℕ) : RmLoc R m) * algebraMap S (RmLoc R m) h ^ a *
        coordLoc g m k ^ a) • (ordPartialLoc g m k : RmLoc R m →ₗ[S] RmLoc R m) ^ a := rfl
  rw [hT]
  refine Commute.sum_right _ _ _ fun a ha ↦ ?_
  have hu := taylor_factorial_isUnit R m a (Finset.mem_range.mp ha)
  have h1 : ordPartialLoc g m i (Ring.inverse (((a + 1).factorial : ℕ) : RmLoc R m)) = 0 := by
    have h0 : ordPartialLoc g m i (Ring.inverse (((a + 1).factorial : ℕ) : RmLoc R m) *
        (((a + 1).factorial : ℕ) : RmLoc R m)) = 0 := by
      rw [Ring.inverse_mul_cancel _ hu, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, zero_add, smul_eq_mul] at h0
    exact hu.mul_right_eq_zero.mp h0
  have h2 : ordPartialLoc g m i (algebraMap S (RmLoc R m) h ^ a) = 0 := by
    rw [← map_pow, Derivation.map_algebraMap]
  have h3 : ordPartialLoc g m i (coordLoc g m k ^ a) = 0 := by
    rw [Derivation.leibniz_pow, ordPartialLoc_coord, ite_eq_right hik.symm, smul_zero, smul_zero]
  have hc : ordPartialLoc g m i (Ring.inverse (((a + 1).factorial : ℕ) : RmLoc R m) *
      algebraMap S (RmLoc R m) h ^ a * coordLoc g m k ^ a) = 0 := by
    rw [Derivation.leibniz, Derivation.leibniz, h1, h2, h3]
    simp only [smul_zero, add_zero]
  generalize Ring.inverse (((a + 1).factorial : ℕ) : RmLoc R m) *
      algebraMap S (RmLoc R m) h ^ a * coordLoc g m k ^ a = c at hc ⊢
  refine LinearMap.ext fun z ↦ ?_
  have hpow := LinearMap.congr_fun (hDE.pow_right a).eq z
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, smul_eq_mul, Derivation.coeFn_coe] at hpow ⊢
  rw [Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul, hpow]

private theorem sec4i_jackson_complex_iso {A : Type} [AddCommGroup A] [Module S A] {d : ℕ}
    (D N : Fin d → A →ₗ[S] A) (cD : ∀ i j, Function.Commute (D i) (D j))
    (cN : ∀ i j, Function.Commute (N i) (N j)) (T : ∀ r, (Fin r ↪o Fin d) → (A ≃ₗ[S] A))
    (hT : ∀ r (J : Fin (r + 1) ↪o Fin d) (j : Fin (r + 1)) (y : A),
      T (r + 1) J (D (J j) y) = N (J j) (T r (j.succAboveOrderEmb.trans J) y)) :
    ∃ Φ : jacksonComplex D cD ≅ jacksonComplex N cN,
      ∀ (r : ℕ) (x : (jacksonComplex D cD).X r) (I : Fin r ↪o Fin d),
        Φ.hom.f r x I = T r I (x I) := by
  have key : ∀ (i : ℕ) (x : (Fin i ↪o Fin d) → A) (J : Fin (i + 1) ↪o Fin d),
      Masullo.ADII.jacksonDifferential N i (fun I ↦ T i I (x I)) J =
        T (i + 1) J (Masullo.ADII.jacksonDifferential D i x J) := by
    intro i x J
    have hD : ∀ (P : Fin d → A →ₗ[S] A) (w : (Fin i ↪o Fin d) → A),
        Masullo.ADII.jacksonDifferential P i w J = ∑ j : Fin (i + 1),
          ((-1 : ℤ) ^ j.val) • P (J j) (w (j.succAboveOrderEmb.trans J)) := by
      intro P w
      simp only [Masullo.ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [hD, hD, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, hT]
  let f (b : ℕ) : (jacksonComplex D cD).X b ≅ (jacksonComplex N cN).X b :=
    (LinearEquiv.piCongrRight (T b)).toModuleIso
  have hf (i j : ℕ) (hij : (ComplexShape.up ℕ).Rel i j) :
      (f i).hom ≫ (jacksonComplex N cN).d i j = (jacksonComplex D cD).d i j ≫ (f j).hom := by
    have hj : j = i + 1 := hij.symm
    subst j
    rw [show (jacksonComplex D cD).d i (i + 1) =
        ModuleCat.ofHom (Masullo.ADII.jacksonDifferential D i) from
        CochainComplex.of_d (fun b => ModuleCat.of S ((Fin b ↪o Fin d) → A))
          (fun b => ModuleCat.ofHom (Masullo.ADII.jacksonDifferential D b)) i,
      show (jacksonComplex N cN).d i (i + 1) =
        ModuleCat.ofHom (Masullo.ADII.jacksonDifferential N i) from
        CochainComplex.of_d (fun b => ModuleCat.of S ((Fin b ↪o Fin d) → A))
          (fun b => ModuleCat.ofHom (Masullo.ADII.jacksonDifferential N b)) i]
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun J ↦ key i x J)
  exact ⟨HomologicalComplex.Hom.isoOfComponents f hf, fun _ _ _ => rfl⟩

end Sec4iIso

/-- Paper: Complete Lemma A.4.2.6, p. 514. The operators `T_I` on the coefficient of each wedge `dx_I` give a
cochain isomorphism from ordinary differential forms to Jackson forms. -/
theorem exists_taylorIso : ∃ Φ : ordinaryFormsLoc g m ≅ jacksonFormsLoc g m,
    ∀ (r : ℕ) (x : (ordinaryFormsLoc g m).X r) (I : Fin r ↪o Fin d),
      Φ.hom.f r x I = taylorSet g m I (x I) := by
  have hbij : ∀ {r : ℕ} (I : Fin r ↪o Fin d), Function.Bijective (taylorSet g m I) := by
    intro r I
    refine sec4i_list_prod_bijective _ fun T hT ↦ ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hT
    exact Function.bijective_iff_has_inverse.mpr ⟨taylorChartInv g m (I k),
      fun z ↦ LinearMap.congr_fun (taylorChart_inv g m (I k)).2 z,
      fun z ↦ LinearMap.congr_fun (taylorChart_inv g m (I k)).1 z⟩
  refine sec4i_jackson_complex_iso
    (fun i ↦ (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m)) (jacksonLoc g m)
    (ordPartialLoc_commute g m) (jacksonLoc_commute g m)
    (fun r I ↦ LinearEquiv.ofBijective (taylorSet g m I) (hbij I)) ?_
  intro r J j y
  have hsplit : taylorSet g m J =
      taylorChart g m (J j) * taylorSet g m (j.succAboveOrderEmb.trans J) :=
    sec4i_prod_ofFn_succAbove (fun k ↦ taylorChart g m (J k))
      (fun a b ↦ taylorChart_commute g m (J a) (J b)) j
  have hc : Commute (ordPartialLoc g m (J j) : RmLoc R m →ₗ[S] RmLoc R m)
      (taylorSet g m (j.succAboveOrderEmb.trans J)) := by
    refine Commute.list_prod_right _ _ fun T hT ↦ ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hT
    exact sec4i_partial_taylor_commute g m _ _
      fun hk ↦ Fin.succAbove_ne j k (J.injective hk).symm
  change taylorSet g m J (ordPartialLoc g m (J j) y) =
    jacksonLoc g m (J j) (taylorSet g m (j.succAboveOrderEmb.trans J) y)
  rw [jacksonLoc_eq_taylor, hsplit]
  exact congrArg (taylorChart g m (J j)) (LinearMap.congr_fun hc.eq y).symm

/-- Paper: Complete Lemma A.4.2.6, p. 514. The Taylor isomorphisms commute with inclusions of polynomial
factors: for an inclusion of variables `κ`, renaming intertwines `T_i` and `T_{κ(i)}`. -/
theorem taylorChart_rename {n n' : ℕ} (κ : Fin n ↪ Fin n') (i : Fin n) (b : RmLoc P[n] m) :
    taylorChart (Graph.identityChart n') m (κ i) (rmLocMap (MvPolynomial.rename κ) m b) =
      rmLocMap (MvPolynomial.rename κ) m (taylorChart (Graph.identityChart n) m i b) := by
  have hcoord : ∀ j, rmLocMap (MvPolynomial.rename κ : P[n] →ₐ[S] P[n']) m
      (coordLoc (Graph.identityChart n) m j) = coordLoc (Graph.identityChart n') m (κ j) := by
    intro j
    rw [sec4i_coordLoc_id, sec4i_coordLoc_id, rmLocMap_of, rmMap_mk, MvPolynomial.rename_X]
  have hD := sec4i_intertwine m (MvPolynomial.rename κ : P[n] →ₐ[S] P[n'])
    (ordPartialLoc (Graph.identityChart n) m i) (ordPartialLoc (Graph.identityChart n') m (κ i))
    (fun j ↦ by
      rw [← sec4i_coordLoc_id, hcoord, ordPartialLoc_coord, ordPartialLoc_coord]
      by_cases hj : j = i
      · rw [ite_eq_left hj, ite_eq_left (congrArg κ hj), map_one]
      · rw [ite_eq_right hj, ite_eq_right fun hk ↦ hj (κ.injective hk), map_zero])
  exact sec4i_taylor_map (rmLocMap (MvPolynomial.rename κ : P[n] →ₐ[S] P[n']) m)
    (sec4i_rmLocMap_algebraMap _ m) _ _ _ _ m (hcoord i) hD
    (fun a ha ↦ taylor_factorial_isUnit _ m a ha) b

end Comparison

section Sec4iSquare

private theorem sec4i_jackson_sq {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d)
    (i : Fin d) (a : ℤ) :
    g.jackson i ((g.coord i + (a : AdicCompletion (hIdeal R) R)) ^ 2) =
      algebraMap S (AdicCompletion (hIdeal R) R) (Polynomial.X + 1) * g.coord i +
        2 * (a : AdicCompletion (hIdeal R) R) := by
  have h1 : g.jackson i 1 = 0 := sec4i_jackson_one g i
  have hexp : (g.coord i + (a : AdicCompletion (hIdeal R) R)) ^ 2 =
      g.coord i * g.coord i + ((2 * a : ℤ) : S) • g.coord i +
        ((a ^ 2 : ℤ) : S) • (1 : AdicCompletion (hIdeal R) R) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_intCast, map_intCast]
    push_cast
    ring
  rw [hexp, map_add, map_add, map_smul, map_smul, h1, smul_zero, add_zero, g.jackson_mul,
    g.jackson_coord, ite_eq_left rfl, (g.scaling_spec i).2.2.2, ite_eq_left rfl,
    Algebra.smul_def, map_intCast, map_add, map_one]
  push_cast
  ring

private theorem sec4i_jacksonLoc_sq {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (i : Fin d) (a : ℤ) :
    jacksonLoc g m i ((coordLoc g m i + (a : RmLoc R m)) ^ 2) =
      (2 + algebraMap S (RmLoc R m) h) * coordLoc g m i + 2 * (a : RmLoc R m) := by
  obtain ⟨ρ, hρ, hρR, hρS⟩ := sec4i_red R m
  have hρx : ρ (g.coord i) = coordLoc g m i := hρR _
  have key := jacksonLoc_spec g m i ((g.coord i + (a : AdicCompletion (hIdeal R) R)) ^ 2)
  have hq : (Polynomial.X + 1 : S) = 2 + h := by
    have hh : h = Polynomial.X - 1 := rfl
    rw [hh]
    ring
  rw [sec4i_jackson_sq, hρ, hρ] at key
  simp only [map_pow, map_add, map_mul, map_intCast, map_ofNat, hρS, hρx, hq] at key
  exact key

private theorem sec4i_jacksonLoc_coord {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (i : Fin d) : jacksonLoc g m i (coordLoc g m i) = 1 := by
  obtain ⟨ρ, hρ, hρR, -⟩ := sec4i_red R m
  have hρx : ρ (g.coord i) = coordLoc g m i := hρR _
  have key := jacksonLoc_spec g m i (g.coord i)
  rw [g.jackson_coord, ite_eq_left rfl, hρ, hρ, map_one, hρx] at key
  exact key

end Sec4iSquare

/-! ### Example 4.2.1: translation at precision `h²` -/

section Translation

/-- Paper: Complete Example A.4.2.7, p. 514. The translation `τ : S[y] → S[x]`, `y ↦ x + a`, on the line. -/
@[expose] def translation (a : ℤ) : P[1] →ₐ[S] P[1] :=
  MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 + MvPolynomial.C (a : S)

section Sec4iTranslation

private theorem sec4i_translation_coord (a : ℤ) :
    rmLocMap (translation a) 2 (coordLoc (Graph.identityChart 1) 2 0) =
      coordLoc (Graph.identityChart 1) 2 0 + (a : RmLoc P[1] 2) := by
  rw [sec4i_coordLoc_id, rmLocMap_of, rmMap_mk, translation, MvPolynomial.aeval_X, map_add,
    map_add, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, map_intCast]

private theorem sec4i_translation_partial (a : ℤ) (b : RmLoc P[1] 2) :
    ordPartialLoc (Graph.identityChart 1) 2 0 (rmLocMap (translation a) 2 b) =
      rmLocMap (translation a) 2 (ordPartialLoc (Graph.identityChart 1) 2 0 b) := by
  refine sec4i_intertwine 2 (translation a) _ _ (fun j ↦ ?_) b
  rw [Subsingleton.elim j 0, ← sec4i_coordLoc_id, sec4i_translation_coord, map_add,
    Derivation.map_intCast, add_zero, ordPartialLoc_coord, ite_eq_left rfl, map_one]

private theorem sec4i_conj_alg {A : Type} [CommRing A] (t w x a u hh E : A) (hsq : hh ^ 2 = 0) :
    (t - hh * (u * ((x + a) * w))) + u * hh * x * (w - hh * E) = t - u * hh * a * w := by
  linear_combination (-(u * x * E)) * hsq

private theorem sec4i_translation_conjugate (a : ℤ) (b : RmLoc P[1] 2) :
    taylorChart (Graph.identityChart 1) 2 0
        (rmLocMap (translation a) 2 (taylorChartInv (Graph.identityChart 1) 2 0 b)) =
      rmLocMap (translation a) 2 b -
        Ring.inverse 2 * algebraMap S (RmLoc P[1] 2) h * (a : RmLoc P[1] 2) *
          rmLocMap (translation a) 2 (ordPartialLoc (Graph.identityChart 1) 2 0 b) := by
  have hsq := sec4i_hpow_rmLoc P[1] 2
  have hlin : ∀ z, ordPartialLoc (Graph.identityChart 1) 2 0
      (algebraMap S (RmLoc P[1] 2) h * z) =
      algebraMap S (RmLoc P[1] 2) h * ordPartialLoc (Graph.identityChart 1) 2 0 z := by
    intro z
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h0 : taylorChartInv (Graph.identityChart 1) 2 0 b =
      b - Ring.inverse 2 * algebraMap S (RmLoc P[1] 2) h * coordLoc (Graph.identityChart 1) 2 0 *
        ordPartialLoc (Graph.identityChart 1) 2 0 b := sec4i_taylorInv_two _ _ b
  have hc : rmLocMap (translation a) 2 (taylorChartInv (Graph.identityChart 1) 2 0 b) =
      rmLocMap (translation a) 2 b - algebraMap S (RmLoc P[1] 2) h * (Ring.inverse 2 *
        ((coordLoc (Graph.identityChart 1) 2 0 + (a : RmLoc P[1] 2)) *
          rmLocMap (translation a) 2 (ordPartialLoc (Graph.identityChart 1) 2 0 b))) := by
    rw [h0, map_sub, map_mul, map_mul, map_mul, sec4i_map_inverse_two,
      sec4i_rmLocMap_algebraMap, sec4i_translation_coord]
    ring
  have hT : ∀ c, taylorChart (Graph.identityChart 1) 2 0 c =
      c + Ring.inverse 2 * algebraMap S (RmLoc P[1] 2) h * coordLoc (Graph.identityChart 1) 2 0 *
        ordPartialLoc (Graph.identityChart 1) 2 0 c := fun c ↦ sec4i_taylor_two _ _ c
  rw [hT, hc, map_sub, sec4i_translation_partial, hlin]
  exact sec4i_conj_alg _ _ _ _ _ _ _ hsq

end Sec4iTranslation

/-- Paper: Complete Example A.4.2.7, p. 514. At precision `h²` the Taylor operator of the line is
`T_x = 1 + (h/2) x ∂_x`, and `1 − (h/2) y ∂_y` is its inverse `T_y⁻¹`.
Here `1/2` exists since `RmLoc S[x] 2 = (S[x]/h²)[1/2!]`. -/
theorem translation_taylor :
    let g := Graph.identityChart 1
    let x := coordLoc g 2 0
    let half : RmLoc P[1] 2 := Ring.inverse 2
    let hh : RmLoc P[1] 2 := algebraMap S _ h
    (∀ b, taylorChart g 2 0 b = b + half * hh * x * ordPartialLoc g 2 0 b) ∧
      (∀ b, taylorChartInv g 2 0 b = b - half * hh * x * ordPartialLoc g 2 0 b) := by
  intro g x half hh
  exact ⟨fun b ↦ sec4i_taylor_two _ _ b, fun b ↦ sec4i_taylorInv_two _ _ b⟩

/-- Paper: Complete Example A.4.2.7, p. 514, display (A.4.2.7). Conjugating the ordinary pullback of one-forms
by the two Taylor maps gives `b(y) dy ↦ (b(x + a) − (h a/2) b'(x + a)) dx`. -/
theorem translation_conjugate (a : ℤ) (b : RmLoc P[1] 2) :
    let g := Graph.identityChart 1
    let τ := rmLocMap (translation a) 2
    let half : RmLoc P[1] 2 := Ring.inverse 2
    let hh : RmLoc P[1] 2 := algebraMap S _ h
    taylorChart g 2 0 (τ (taylorChartInv g 2 0 b)) =
      τ b - half * hh * (a : RmLoc P[1] 2) * τ (ordPartialLoc g 2 0 b) := by
  intro g τ half hh
  exact sec4i_translation_conjugate a b

/-- Paper: Complete Example A.4.2.7, p. 514, after display (A.4.2.7). The degree-zero check for `b(y) = y²`:
the Jackson differential `(2 + h) y dy` goes to `(2 + h)(x + a − ha/2) = (2 + h)x + 2a` modulo
`h²`, and this is the Jackson derivative `∇_{q,x}((x + a)²)` itself, computed by `jacksonLoc` in
`(S[x]/h²)[1/2]`. The second conjunct is the direct equality of the Jackson derivative (not the
difference quotient multiplied by `hx`, which loses the first-order coefficient when `h² = 0`). -/
theorem translationSquare (a : ℤ) :
    let g := Graph.identityChart 1
    let x := coordLoc g 2 0
    let hh : RmLoc P[1] 2 := algebraMap S _ h
    (2 + hh) * (x + a - Ring.inverse 2 * hh * a) = (2 + hh) * x + 2 * a ∧
      jacksonLoc g 2 0 ((x + a)^2) = (2 + hh) * x + 2 * a := by
  have hsq := sec4i_hpow_rmLoc P[1] 2
  have h1 : (2 + algebraMap S (RmLoc P[1] 2) h) * (coordLoc (Graph.identityChart 1) 2 0 + a -
      Ring.inverse 2 * algebraMap S (RmLoc P[1] 2) h * a) =
      (2 + algebraMap S (RmLoc P[1] 2) h) * coordLoc (Graph.identityChart 1) 2 0 + 2 * a := by
    linear_combination (-(algebraMap S (RmLoc P[1] 2) h * a)) *
      Ring.inverse_mul_cancel _ (sec4i_isUnit_two P[1]) + (-(Ring.inverse 2 * a)) * hsq
  intro g x hh
  exact ⟨h1, sec4i_jacksonLoc_sq (Graph.identityChart 1) 2 0 a⟩

/-- Paper: Complete Example A.4.2.7, p. 514. Non-vacuity of the translation example at precision `h²`: the
translation `y ↦ x + 1` moves the coordinate, `∇_{q,x} x = 1`, and `∇_{q,x}(x²) = (2 + h)x` differs
from the ordinary derivative `2x` (so a computation at `h = 0` cannot detect the first-order
coefficient). -/
theorem translated :
    let g := Graph.identityChart 1
    let x := coordLoc g 2 0
    rmLocMap (translation 1) 2 x ≠ x ∧ jacksonLoc g 2 0 x = 1 ∧
      jacksonLoc g 2 0 (x^2) ≠ 2*x := by
  have hne : ¬ (algebraMap S (RmLoc P[1] 2) h * coordLoc (Graph.identityChart 1) 2 0 = 0) := by
    intro h0
    refine taylorChart_witness (LinearMap.ext fun b ↦ ?_)
    have hT : taylorChart (Graph.identityChart 1) 2 0 b = b + Ring.inverse 2 *
        algebraMap S (RmLoc P[1] 2) h * coordLoc (Graph.identityChart 1) 2 0 *
          ordPartialLoc (Graph.identityChart 1) 2 0 b := sec4i_taylor_two _ _ b
    rw [hT, mul_assoc (Ring.inverse 2), h0, mul_zero, zero_mul, add_zero, LinearMap.id_apply]
  have h01 : (1 : RmLoc P[1] 2) ≠ 0 := by
    intro h1
    apply hne
    rw [← mul_one (_ * _), h1, mul_zero]
  have hA : rmLocMap (translation 1) 2 (coordLoc (Graph.identityChart 1) 2 0) ≠
      coordLoc (Graph.identityChart 1) 2 0 := by
    intro hx
    have h1 := sec4i_translation_coord 1
    rw [Int.cast_one, hx] at h1
    exact h01 (add_left_cancel (h1.symm.trans (add_zero _).symm))
  have hC : jacksonLoc (Graph.identityChart 1) 2 0 (coordLoc (Graph.identityChart 1) 2 0 ^ 2) ≠
      2 * coordLoc (Graph.identityChart 1) 2 0 := by
    intro hx
    have h1 := sec4i_jacksonLoc_sq (Graph.identityChart 1) 2 0 0
    rw [Int.cast_zero, add_zero, mul_zero, add_zero, hx] at h1
    apply hne
    linear_combination -h1
  intro g x
  exact ⟨hA, sec4i_jacksonLoc_coord (Graph.identityChart 1) 2 0, hC⟩

end Translation

end Masullo.ADI.AffineDiagram
