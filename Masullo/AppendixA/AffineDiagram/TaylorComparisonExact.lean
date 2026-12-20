module

public import Masullo.AppendixA.AffineDiagram.TaylorComparison

/-! Complete, Appendix A. Naturality of the Taylor comparison for polynomial factor inclusions. -/

public section
noncomputable section

namespace Masullo.ADI.AffineDiagram

open CategoryTheory
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section FactorMaps

open scoped Classical

variable {n n' : ℕ} (κ : Fin n ↪o Fin n') (m : ℕ+)

/-- Paper: Complete Lemma A.4.2.6, p. 514. In degree `r` a factor inclusion renames the
coefficients and sends the increasing exterior symbol indexed by `J` to the one indexed by
`J.trans κ`. Coefficients of all other symbols are zero. -/
def factorFormsLoc (r : ℕ) :
    ((Fin r ↪o Fin n) → RmLoc P[n] m) →ₗ[S] ((Fin r ↪o Fin n') → RmLoc P[n'] m) :=
  let rename : RmLoc P[n] m →ₐ[S] RmLoc P[n'] m :=
    { toRingHom := rmLocMap (MvPolynomial.rename κ) m
      commutes' := fun s ↦ by
        change rmLocMap (MvPolynomial.rename κ) m (algebraMap S (RmLoc P[n] m) s) =
          algebraMap S (RmLoc P[n'] m) s
        rw [← (rmLocOf P[n] m).commutes s, rmLocMap_of, (rmMap _ m).commutes,
          (rmLocOf P[n'] m).commutes] }
  LinearMap.pi fun K ↦ if hK : ∃ J : Fin r ↪o Fin n, K = J.trans κ then
    rename.toLinearMap.comp (LinearMap.proj hK.choose)
  else 0

/-- The coefficient formula for the map on forms induced by a polynomial factor inclusion. -/
theorem factorFormsLoc_apply (r : ℕ) (x : (Fin r ↪o Fin n) → RmLoc P[n] m)
    (K : Fin r ↪o Fin n') :
    factorFormsLoc κ m r x K =
      if hK : ∃ J : Fin r ↪o Fin n, K = J.trans κ then
        rmLocMap (MvPolynomial.rename κ) m (x hK.choose)
      else 0 := by
  simp only [factorFormsLoc, LinearMap.pi_apply]
  split_ifs <;> rfl

end FactorMaps

section

open scoped Classical
open Masullo.ADII (jacksonDifferential)

variable {n n' : ℕ} (κ : Fin n ↪o Fin n') (m : ℕ+)

private def tce338_renameLoc (v : Fin n → Fin n') : RmLoc P[n] m →ₐ[S] RmLoc P[n'] m where
  toRingHom := rmLocMap (MvPolynomial.rename v) m
  commutes' s := by
    change rmLocMap (MvPolynomial.rename v) m (algebraMap S (RmLoc P[n] m) s) =
      algebraMap S (RmLoc P[n'] m) s
    rw [← (rmLocOf P[n] m).commutes s, rmLocMap_of, (rmMap _ m).commutes,
      (rmLocOf P[n'] m).commutes]

private theorem tce338_rename_mk (v : Fin n → Fin n') (p : P[n]) :
    tce338_renameLoc m v (rmLocOf P[n] m (rmMk P[n] m p)) =
      rmLocOf P[n'] m (rmMk P[n'] m (MvPolynomial.rename v p)) := by
  exact (rmLocMap_of (MvPolynomial.rename v) m _).trans
    (congrArg (rmLocOf P[n'] m) (rmMap_mk (MvPolynomial.rename v) m p))

private theorem tce338_coord (d : ℕ) (i : Fin d) :
    coordLoc (Graph.identityChart d) m i = rmLocOf P[d] m (rmMk P[d] m (MvPolynomial.X i)) := by
  rw [coordLoc, Graph.identityChart_map]
  rfl

private theorem tce338_rename_coord (i : Fin n) :
    tce338_renameLoc m κ (coordLoc (Graph.identityChart n) m i) =
      coordLoc (Graph.identityChart n') m (κ i) := by
  rw [tce338_coord, tce338_coord, tce338_rename_mk, MvPolynomial.rename_X]

private theorem tce338_loc_ext (F G : RmLoc P[n] m →ₗ[S] RmLoc P[n'] m)
    (h : ∀ p : P[n], F (rmLocOf P[n] m (rmMk P[n] m p)) =
      G (rmLocOf P[n] m (rmMk P[n] m p))) : F = G := by
  let M := Submonoid.powers (((m : ℕ).factorial : ℕ) : S)
  have hloc (d : ℕ) : IsLocalizedModule M (rmLocOf P[d] m).toLinearMap := by
    apply isLocalizedModule_iff_isLocalization.mpr
    dsimp only [M, Algebra.algebraMapSubmonoid]
    rw [Submonoid.map_powers, map_natCast]
    exact instIsLocRmLocSec4h P[d] m
  have := hloc n
  have := hloc n'
  refine IsLocalizedModule.linearMap_ext M (rmLocOf P[n] m).toLinearMap
    (rmLocOf P[n'] m).toLinearMap (LinearMap.ext fun y ↦ ?_)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact h p

private theorem tce338_derivation (D : Derivation S (RmLoc P[n] m) (RmLoc P[n] m))
    (D' : Derivation S (RmLoc P[n'] m) (RmLoc P[n'] m))
    (hX : ∀ i, D' (coordLoc (Graph.identityChart n') m (κ i)) =
      tce338_renameLoc m κ (D (coordLoc (Graph.identityChart n) m i)))
    (b : RmLoc P[n] m) :
    D' (tce338_renameLoc m κ b) = tce338_renameLoc m κ (D b) := by
  let ρ := tce338_renameLoc m κ
  let ι := (rmLocOf P[n] m).comp (rmMk P[n] m)
  have H : ∀ p : P[n], D' (ρ (ι p)) = ρ (D (ι p)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C s =>
      rw [← MvPolynomial.algebraMap_eq, ι.commutes, ρ.commutes, Derivation.map_algebraMap,
        Derivation.map_algebraMap, map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      have hi : D' (ρ (ι (MvPolynomial.X i))) = ρ (D (ι (MvPolynomial.X i))) := by
        change D' (tce338_renameLoc m κ (rmLocOf P[n] m (rmMk P[n] m (MvPolynomial.X i)))) =
          tce338_renameLoc m κ (D (rmLocOf P[n] m (rmMk P[n] m (MvPolynomial.X i))))
        rw [← tce338_coord, tce338_rename_coord]
        exact hX i
      rw [map_mul, map_mul, Derivation.leibniz, Derivation.leibniz, hp, hi]
      simp only [smul_eq_mul, map_add, map_mul]
  exact LinearMap.congr_fun (tce338_loc_ext m
    ((D' : _ →ₗ[S] _).comp ρ.toLinearMap) (ρ.toLinearMap.comp (D : _ →ₗ[S] _)) H) b

private theorem tce338_partial_rename (i : Fin n) (b : RmLoc P[n] m) :
    ordPartialLoc (Graph.identityChart n') m (κ i) (tce338_renameLoc m κ b) =
      tce338_renameLoc m κ (ordPartialLoc (Graph.identityChart n) m i b) := by
  apply tce338_derivation κ m _ _ _ b
  intro j
  rw [ordPartialLoc_coord, ordPartialLoc_coord]
  by_cases h : j = i
  · rw [ite_eq_left h, ite_eq_left (congrArg κ h), map_one]
  · rw [ite_eq_right h, ite_eq_right (fun e ↦ h (κ.injective e)), map_zero]

private theorem tce338_partial_off (i : Fin n') (hi : i ∉ Set.range κ) (b : RmLoc P[n] m) :
    ordPartialLoc (Graph.identityChart n') m i (tce338_renameLoc m κ b) = 0 := by
  have h := tce338_derivation κ m 0 (ordPartialLoc (Graph.identityChart n') m i) (by
    intro j
    rw [ordPartialLoc_coord, ite_eq_right (fun h ↦ hi ⟨j, h⟩), zero_apply, map_zero]) b
  simpa only [zero_apply, map_zero] using h

private theorem tce338_factor_image {r : ℕ} (x : (Fin r ↪o Fin n) → RmLoc P[n] m)
    (J : Fin r ↪o Fin n) :
    factorFormsLoc κ m r x (J.trans κ) = tce338_renameLoc m κ (x J) := by
  have h : ∃ L : Fin r ↪o Fin n, J.trans κ = L.trans κ := ⟨J, rfl⟩
  rw [factorFormsLoc_apply, dite_eq_left h]
  have hJ : h.choose = J := by
    refine RelEmbedding.ext fun i ↦ ?_
    exact κ.injective (congrArg (fun L : Fin r ↪o Fin n' ↦ L i) h.choose_spec).symm
  rw [hJ]
  rfl

private theorem tce338_lift_wedge {r : ℕ} (K : Fin r ↪o Fin n')
    (hK : ∀ j, K j ∈ Set.range κ) : ∃ J : Fin r ↪o Fin n, K = J.trans κ := by
  let f (j : Fin r) := (hK j).choose
  have hf (j : Fin r) : κ (f j) = K j := (hK j).choose_spec
  let J := OrderEmbedding.ofStrictMono f fun a b hab ↦
    κ.lt_iff_lt.mp (by rw [hf, hf]; exact K.strictMono hab)
  exact ⟨J, RelEmbedding.ext fun j ↦ (hf j).symm⟩

private theorem tce338_differential (D : Fin n → RmLoc P[n] m →ₗ[S] RmLoc P[n] m)
    (D' : Fin n' → RmLoc P[n'] m →ₗ[S] RmLoc P[n'] m)
    (hD : ∀ i b, D' (κ i) (tce338_renameLoc m κ b) = tce338_renameLoc m κ (D i b))
    (hOff : ∀ i ∉ Set.range κ, ∀ b, D' i (tce338_renameLoc m κ b) = 0)
    (r : ℕ) (x : (Fin r ↪o Fin n) → RmLoc P[n] m) (K : Fin (r + 1) ↪o Fin n') :
    factorFormsLoc κ m (r + 1) (jacksonDifferential D r x) K =
      jacksonDifferential D' r (factorFormsLoc κ m r x) K := by
  by_cases hK : ∃ J : Fin (r + 1) ↪o Fin n, K = J.trans κ
  · obtain ⟨J, rfl⟩ := hK
    rw [tce338_factor_image]
    simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← RelEmbedding.trans_assoc, tce338_factor_image]
    exact congrArg _ (hD (J j) _).symm
  · rw [factorFormsLoc_apply, dite_eq_right hK]
    simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : ∃ J : Fin r ↪o Fin n, j.succAboveOrderEmb.trans K = J.trans κ
    · obtain ⟨J, hJ⟩ := hj
      have hOut : K j ∉ Set.range κ := by
        intro hj
        apply hK
        refine tce338_lift_wedge κ K fun a ↦ ?_
        by_cases ha : a = j
        · rwa [ha]
        · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
          exact ⟨J b, (congrArg (fun L : Fin r ↪o Fin n' ↦ L b) hJ).symm⟩
      rw [hJ, tce338_factor_image, hOff _ hOut, smul_zero]
    · rw [factorFormsLoc_apply, dite_eq_right hj, map_zero, smul_zero]

end

section FactorMaps

open scoped Classical
open Masullo.ADII (jacksonDifferential)

variable {n n' : ℕ} (κ : Fin n ↪o Fin n') (m : ℕ+)

private theorem sw330_84_ordinaryFactor_comm (r : ℕ) :
    (ordinaryFormsLoc (Graph.identityChart n) m).d r (r + 1) ≫
        ModuleCat.ofHom (factorFormsLoc κ m (r + 1)) =
      ModuleCat.ofHom (factorFormsLoc κ m r) ≫
        (ordinaryFormsLoc (Graph.identityChart n') m).d r (r + 1) := by
  let D (d : ℕ) (i : Fin d) : RmLoc P[d] m →ₗ[S] RmLoc P[d] m :=
    ordPartialLoc (Graph.identityChart d) m i
  have hd (d : ℕ) : (ordinaryFormsLoc (Graph.identityChart d) m).d r (r + 1) =
      ModuleCat.ofHom (jacksonDifferential (D d) r) :=
    CochainComplex.of_d (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin d) → RmLoc P[d] m))
      (fun b ↦ ModuleCat.ofHom (jacksonDifferential (D d) b)) r
  rw [hd n, hd n']
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun K ↦
    tce338_differential κ m (D n) (D n') (tce338_partial_rename κ m) (tce338_partial_off κ m) r x K)

end FactorMaps

section

private def tce338_polyLoc (d : ℕ) (m : ℕ+) : P[d] →ₐ[S] RmLoc P[d] m :=
  (rmLocOf P[d] m).comp (rmMk P[d] m)

private def tce338_reduce (d : ℕ) (m : ℕ+) :
    AdicCompletion (hIdeal P[d]) P[d] →+* RmLoc P[d] m :=
  (rmLocOf P[d] m).toRingHom.comp (AdicCompletion.evalₐ (hIdeal P[d]) m).toRingHom

private theorem tce338_reduce_of (d : ℕ) (m : ℕ+) (p : P[d]) :
    tce338_reduce d m (algebraMap P[d] _ p) = tce338_polyLoc d m p :=
  congrArg (rmLocOf P[d] m) (AdicCompletion.evalₐ_of (hIdeal P[d]) m p)

private theorem tce338_jackson_reduce (d : ℕ) (m : ℕ+) (i : Fin d)
    (b : AdicCompletion (hIdeal P[d]) P[d]) :
    jacksonLoc (Graph.identityChart d) m i (tce338_reduce d m b) =
      tce338_reduce d m ((Graph.identityChart d).jackson i b) :=
  jacksonLoc_spec (Graph.identityChart d) m i b

private theorem tce338_jackson_one (d : ℕ) (m : ℕ+) (i : Fin d) :
    jacksonLoc (Graph.identityChart d) m i 1 = 0 := by
  let g := Graph.identityChart d
  have h1 := g.jackson_mul i 1 1
  simp only [one_mul, map_one, mul_one] at h1
  have hz : g.jackson i 1 = 0 := add_left_cancel (h1.symm.trans (add_zero _).symm)
  have key := tce338_jackson_reduce d m i 1
  rw [map_one, hz, map_zero] at key
  exact key

private theorem tce338_jackson_mul_X (d : ℕ) (m : ℕ+) (i j : Fin d) (p : P[d]) :
    jacksonLoc (Graph.identityChart d) m i (tce338_polyLoc d m (p * MvPolynomial.X j)) =
      jacksonLoc (Graph.identityChart d) m i (tce338_polyLoc d m p) *
        (if j = i then algebraMap S (RmLoc P[d] m) Polynomial.X * tce338_polyLoc d m (MvPolynomial.X j)
          else tce338_polyLoc d m (MvPolynomial.X j)) +
      tce338_polyLoc d m p * (if i = j then 1 else 0) := by
  let g := Graph.identityChart d
  let H := AdicCompletion (hIdeal P[d]) P[d]
  let ρ := tce338_reduce d m
  let a : H := algebraMap P[d] H p
  have hcoord : g.coord j = algebraMap P[d] H (MvPolynomial.X j) := by
    rw [Chart.coord, Graph.identityChart_map]
    rfl
  have hρX : ρ (g.coord j) = tce338_polyLoc d m (MvPolynomial.X j) := by
    rw [hcoord, tce338_reduce_of]
  have hρp : ρ a = tce338_polyLoc d m p := tce338_reduce_of d m p
  have hρmul : ρ (a * g.coord j) = tce338_polyLoc d m (p * MvPolynomial.X j) := by
    rw [map_mul, hρp, hρX, map_mul]
  have hρq : ρ (algebraMap S (AdicCompletion (hIdeal P[d]) P[d]) Polynomial.X) =
      algebraMap S (RmLoc P[d] m) Polynomial.X := by
    rw [IsScalarTower.algebraMap_apply S P[d] (AdicCompletion (hIdeal P[d]) P[d]),
      tce338_reduce_of, AlgHom.commutes]
  have key := tce338_jackson_reduce d m i (a * g.coord j)
  rw [hρmul, g.jackson_mul, (g.scaling_spec i).2.2.2, g.jackson_coord,
    map_add ρ, map_mul ρ, map_mul ρ, ← tce338_jackson_reduce, hρp] at key
  simpa only [apply_ite ρ, map_mul ρ, hρq, hρX, map_one, map_zero] using key

private theorem tce338_jackson_rename {n n' : ℕ} (κ : Fin n ↪o Fin n') (m : ℕ+)
    (i : Fin n) (b : RmLoc P[n] m) :
    jacksonLoc (Graph.identityChart n') m (κ i) (tce338_renameLoc m κ b) =
      tce338_renameLoc m κ (jacksonLoc (Graph.identityChart n) m i b) := by
  let ρ := tce338_renameLoc m κ
  let D := jacksonLoc (Graph.identityChart n) m i
  let D' := jacksonLoc (Graph.identityChart n') m (κ i)
  have hp (p : P[n]) : ρ (tce338_polyLoc n m p) =
      tce338_polyLoc n' m (MvPolynomial.rename κ p) := tce338_rename_mk m κ p
  have H (p : P[n]) : D' (ρ (tce338_polyLoc n m p)) = ρ (D (tce338_polyLoc n m p)) := by
    induction p using MvPolynomial.induction_on with
    | C s =>
      simp only [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one,
        map_smul, map_one, D, D', tce338_jackson_one, map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j ih =>
      rw [hp, map_mul, MvPolynomial.rename_X]
      dsimp only [D, D']
      rw [tce338_jackson_mul_X, tce338_jackson_mul_X, ← hp, ih, map_add, map_mul, map_mul]
      have hx : ρ (tce338_polyLoc n m (MvPolynomial.X j)) =
          tce338_polyLoc n' m (MvPolynomial.X (κ j)) := (hp _).trans
        (congrArg (tce338_polyLoc n' m) (MvPolynomial.rename_X _ _))
      by_cases hij : i = j
      · subst j
        simp only [↓reduceIte, map_mul, AlgHom.commutes, hx, map_one, D]
      · have hij' : κ i ≠ κ j := fun e ↦ hij (κ.injective e)
        simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), ite_eq_right hij',
          ite_eq_right hij'.symm, hx, map_zero, D]
  exact LinearMap.congr_fun (tce338_loc_ext m (D'.comp ρ.toLinearMap) (ρ.toLinearMap.comp D) H) b

private theorem tce338_jackson_off {n n' : ℕ} (κ : Fin n ↪o Fin n') (m : ℕ+)
    (i : Fin n') (hi : i ∉ Set.range κ) (b : RmLoc P[n] m) :
    jacksonLoc (Graph.identityChart n') m i (tce338_renameLoc m κ b) = 0 := by
  let D := jacksonLoc (Graph.identityChart n') m i
  have H (p : P[n]) : D (tce338_polyLoc n' m (MvPolynomial.rename κ p)) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C s =>
      simp only [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one,
        map_smul, map_one, D, tce338_jackson_one, smul_zero]
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]
    | mul_X p j ih =>
      have hj : κ j ≠ i := fun e ↦ hi ⟨j, e⟩
      rw [map_mul, MvPolynomial.rename_X]
      dsimp only [D]
      rw [tce338_jackson_mul_X, ih, ite_eq_right hj.symm, zero_mul, mul_zero, add_zero]
  have key := tce338_loc_ext m (D.comp (tce338_renameLoc m κ).toLinearMap) 0 fun p ↦ by
    change D (tce338_renameLoc m κ (rmLocOf P[n] m (rmMk P[n] m p))) = 0
    rw [tce338_rename_mk]
    exact H p
  exact LinearMap.congr_fun key b

end

section FactorMaps

open Masullo.ADII (jacksonDifferential)

variable {n n' : ℕ} (κ : Fin n ↪o Fin n') (m : ℕ+)

private theorem sw330_84_jacksonFactor_comm (r : ℕ) :
    (jacksonFormsLoc (Graph.identityChart n) m).d r (r + 1) ≫
        ModuleCat.ofHom (factorFormsLoc κ m (r + 1)) =
      ModuleCat.ofHom (factorFormsLoc κ m r) ≫
        (jacksonFormsLoc (Graph.identityChart n') m).d r (r + 1) := by
  let D (d : ℕ) := jacksonLoc (Graph.identityChart d) m
  have hd (d : ℕ) : (jacksonFormsLoc (Graph.identityChart d) m).d r (r + 1) =
      ModuleCat.ofHom (jacksonDifferential (D d) r) :=
    CochainComplex.of_d (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin d) → RmLoc P[d] m))
      (fun b ↦ ModuleCat.ofHom (jacksonDifferential (D d) b)) r
  rw [hd n, hd n']
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun K ↦
    tce338_differential κ m (D n) (D n') (tce338_jackson_rename κ m) (tce338_jackson_off κ m) r x K)

/-- Paper: Complete Lemma A.4.2.6, p. 514. The cochain map of ordinary differential forms
induced by the polynomial factor inclusion. -/
def ordinaryFactorMapLoc :
    ordinaryFormsLoc (Graph.identityChart n) m ⟶ ordinaryFormsLoc (Graph.identityChart n') m :=
  CochainComplex.ofHom (fun r ↦ ModuleCat.ofHom (factorFormsLoc κ m r))
    (sw330_84_ordinaryFactor_comm κ m)

/-- The ordinary factor map is induced degreewise by renaming coefficients and exterior symbols. -/
theorem ordinaryFactorMapLoc_apply (r : ℕ)
    (x : (ordinaryFormsLoc (Graph.identityChart n) m).X r) (K : Fin r ↪o Fin n') :
    (ordinaryFactorMapLoc κ m).f r x K = factorFormsLoc κ m r x K := by rfl

/-- Paper: Complete Lemma A.4.2.6, p. 514. The cochain map of Jackson forms induced by the
polynomial factor inclusion. -/
def jacksonFactorMapLoc :
    jacksonFormsLoc (Graph.identityChart n) m ⟶ jacksonFormsLoc (Graph.identityChart n') m :=
  CochainComplex.ofHom (fun r ↦ ModuleCat.ofHom (factorFormsLoc κ m r))
    (sw330_84_jacksonFactor_comm κ m)

/-- The Jackson factor map is induced degreewise by renaming coefficients and exterior symbols. -/
theorem jacksonFactorMapLoc_apply (r : ℕ)
    (x : (jacksonFormsLoc (Graph.identityChart n) m).X r) (K : Fin r ↪o Fin n') :
    (jacksonFactorMapLoc κ m).f r x K = factorFormsLoc κ m r x K := by rfl

end FactorMaps

/-- Paper: Complete Lemma A.4.2.6, p. 514. The cochain isomorphism applying the Taylor operator
`T_I` to the coefficient of `dx_I`. -/
def taylorIsoLoc {n : ℕ} (m : ℕ+) :
    ordinaryFormsLoc (Graph.identityChart n) m ≅ jacksonFormsLoc (Graph.identityChart n) m :=
  (exists_taylorIso (Graph.identityChart n) m).choose

/-- The Taylor isomorphism acts on each coefficient by the operator for its exterior indices. -/
theorem taylorIsoLoc_apply {n : ℕ} (m : ℕ+) (r : ℕ)
    (x : (ordinaryFormsLoc (Graph.identityChart n) m).X r) (J : Fin r ↪o Fin n) :
    (taylorIsoLoc m).hom.f r x J = taylorSet (Graph.identityChart n) m J (x J) :=
  (exists_taylorIso (Graph.identityChart n) m).choose_spec r x J

section

private theorem tce338_taylorSet_rename {n n' r : ℕ} (κ : Fin n ↪o Fin n') (m : ℕ+)
    (J : Fin r ↪o Fin n) (b : RmLoc P[n] m) :
    taylorSet (Graph.identityChart n') m (J.trans κ) (tce338_renameLoc m κ b) =
      tce338_renameLoc m κ (taylorSet (Graph.identityChart n) m J b) := by
  let T := taylorChart (Graph.identityChart n) m
  let T' := taylorChart (Graph.identityChart n') m
  have H (L : List (Fin n)) :
      ∀ a, (L.map (fun i ↦ T' (κ i))).prod (tce338_renameLoc m κ a) =
        tce338_renameLoc m κ ((L.map T).prod a) := by
    induction L with
    | nil => intro a; rfl
    | cons i L ih =>
      intro a
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih]
      exact taylorChart_rename m κ.toEmbedding i _
  rw [taylorSet, taylorSet]
  simp only [RelEmbedding.trans_apply]
  rw [List.ofFn_comp' J T, List.ofFn_comp' J (fun i ↦ T' (κ i))]
  exact H (List.ofFn J) b

end

/-- Paper: Complete Lemma A.4.2.6, p. 514. The Taylor cochain isomorphisms commute with
inclusions of polynomial factors (clause c3). For a face of a string, the inclusion of the
retained blocks is the order embedding `faceVars` of Definition A.4.2.3. -/
theorem taylorIsoLoc_factorInclusion {n n' : ℕ} (κ : Fin n ↪o Fin n') (m : ℕ+) :
    (taylorIsoLoc m).hom ≫ jacksonFactorMapLoc κ m =
      ordinaryFactorMapLoc κ m ≫ (taylorIsoLoc m).hom := by
  classical
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun K ↦ ?_)
  change (jacksonFactorMapLoc κ m).f r ((taylorIsoLoc m).hom.f r x) K =
    (taylorIsoLoc m).hom.f r ((ordinaryFactorMapLoc κ m).f r x) K
  rw [jacksonFactorMapLoc_apply, taylorIsoLoc_apply, ordinaryFactorMapLoc_apply]
  let y : (Fin r ↪o Fin n) → RmLoc P[n] m := fun J ↦ (taylorIsoLoc m).hom.f r x J
  let z : (Fin r ↪o Fin n) → RmLoc P[n] m := fun J ↦ x J
  have hy : ∀ J, y J = taylorSet (Graph.identityChart n) m J (z J) :=
    taylorIsoLoc_apply m r x
  change factorFormsLoc κ m r y K =
    taylorSet (Graph.identityChart n') m K (factorFormsLoc κ m r z K)
  by_cases hK : ∃ J : Fin r ↪o Fin n, K = J.trans κ
  · obtain ⟨J, rfl⟩ := hK
    rw [tce338_factor_image, tce338_factor_image, hy]
    exact (tce338_taylorSet_rename κ m J (z J)).symm
  · rw [factorFormsLoc_apply, factorFormsLoc_apply, dite_eq_right hK, dite_eq_right hK, map_zero]

section

open Masullo.ADII (h)

private theorem tce338_taylor_coordinate_ne :
    taylorChart (Graph.identityChart 1) 2 0 (coordLoc (Graph.identityChart 1) 2 0) ≠
      coordLoc (Graph.identityChart 1) 2 0 := by
  let g := Graph.identityChart 1
  let x := coordLoc g 2 0
  let c := Ring.inverse (2 : RmLoc P[1] 2) * algebraMap S (RmLoc P[1] 2) h * x
  have hT (b : RmLoc P[1] 2) :
      taylorChart g 2 0 b = b + c * ordPartialLoc g 2 0 b := by
    rw [taylorChart, taylor, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, pow_zero, pow_one, one_apply_eq_self,
      zero_add, Nat.factorial_one, Nat.cast_one, Ring.inverse_one, mul_one, one_smul, smul_eq_mul,
      Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, Derivation.coeFn_coe, c, x]
  intro he
  have hX := hT x
  change taylorChart g 2 0 x = x at he
  rw [he, show ordPartialLoc g 2 0 x = 1 from
    (ordPartialLoc_coord g 2 0 0).trans (ite_eq_left rfl), mul_one] at hX
  have hc : c = 0 := add_left_cancel (hX.symm.trans (add_zero x).symm)
  apply taylorChart_witness
  exact LinearMap.ext fun b ↦ by rw [hT, hc, zero_mul, add_zero, LinearMap.id_apply]

private theorem tce338_rename_line_injective (κ : Fin 1 ↪o Fin 2) :
    Function.Injective (tce338_renameLoc 2 κ) := by
  let v : Fin 2 → Fin 1 := fun _ ↦ 0
  have hv : v ∘ κ = id := funext fun i ↦ Subsingleton.elim _ _
  have he : (tce338_renameLoc 2 v).toLinearMap.comp (tce338_renameLoc 2 κ).toLinearMap =
      LinearMap.id := by
    refine tce338_loc_ext 2 _ _ fun p ↦ ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, tce338_rename_mk,
      MvPolynomial.rename_rename, hv, MvPolynomial.rename_id_apply, LinearMap.id_apply]
  have hl : Function.LeftInverse (tce338_renameLoc 2 v) (tce338_renameLoc 2 κ) :=
    fun b ↦ LinearMap.congr_fun he b
  exact hl.injective

end

/-- The inclusion of the second variable of the polynomial plane at precision `h²` detects
the Taylor correction on one-forms and omits the first exterior direction. -/
theorem taylorIsoLoc_factorInclusion_witness :
    let κ : Fin 1 ↪o Fin 2 := Fin.natAddOrderEmb 1
    let x : (ordinaryFormsLoc (Graph.identityChart 1) (2 : ℕ+)).X 1 :=
      fun _ ↦ coordLoc (Graph.identityChart 1) 2 0
    (ordinaryFactorMapLoc κ 2).f 1 x κ = coordLoc (Graph.identityChart 2) 2 1 ∧
      (ordinaryFactorMapLoc κ 2).f 1 x (Fin.castAddOrderEmb 1) = 0 ∧
      (jacksonFactorMapLoc κ 2).f 1 ((taylorIsoLoc 2).hom.f 1 x) κ ≠
        (ordinaryFactorMapLoc κ 2).f 1 x κ := by
  classical
  intro κ x
  let J := OrderEmbedding.id (Fin 1)
  have hJ : J.trans κ = κ := RelEmbedding.refl_trans κ
  let z : (Fin 1 ↪o Fin 1) → RmLoc P[1] (2 : ℕ+) := fun _ ↦ coordLoc (Graph.identityChart 1) 2 0
  let y : (Fin 1 ↪o Fin 1) → RmLoc P[1] (2 : ℕ+) := fun I ↦ (taylorIsoLoc 2).hom.f 1 x I
  have himage (w : (Fin 1 ↪o Fin 1) → RmLoc P[1] (2 : ℕ+)) :
      factorFormsLoc κ 2 1 w κ = tce338_renameLoc 2 κ (w J) :=
    (congrArg (factorFormsLoc κ 2 1 w) hJ.symm).trans (tce338_factor_image κ 2 w J)
  have ho : (ordinaryFactorMapLoc κ 2).f 1 x κ = coordLoc (Graph.identityChart 2) 2 1 := by
    rw [ordinaryFactorMapLoc_apply]
    change factorFormsLoc κ 2 1 z κ = _
    rw [himage]
    exact tce338_rename_coord κ 2 0
  have hoff : ¬ ∃ I : Fin 1 ↪o Fin 1, Fin.castAddOrderEmb 1 = I.trans κ := by
    rintro ⟨I, hI⟩
    have hz : I 0 = 0 := Subsingleton.elim _ _
    have he := congrArg (fun K : Fin 1 ↪o Fin 2 ↦ K 0) hI
    rw [RelEmbedding.trans_apply, hz] at he
    exact (by decide : Fin.castAddOrderEmb 1 (0 : Fin 1) ≠ Fin.natAddOrderEmb 1 (0 : Fin 1)) he
  refine ⟨ho, ?_, ?_⟩
  · rw [ordinaryFactorMapLoc_apply]
    change factorFormsLoc κ 2 1 z (Fin.castAddOrderEmb 1) = 0
    rw [factorFormsLoc_apply, dite_eq_right hoff]
  · rw [jacksonFactorMapLoc_apply, ordinaryFactorMapLoc_apply]
    change factorFormsLoc κ 2 1 y κ ≠ factorFormsLoc κ 2 1 z κ
    rw [himage, himage]
    intro he
    have hy := (tce338_rename_line_injective κ) he
    have hT : y J = taylorChart (Graph.identityChart 1) 2 0 (z J) := by
      have hApply := taylorIsoLoc_apply 2 1 x J
      rw [taylorSet, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at hApply
      exact hApply
    exact tce338_taylor_coordinate_ne (hT.symm.trans hy)

end Masullo.ADI.AffineDiagram
