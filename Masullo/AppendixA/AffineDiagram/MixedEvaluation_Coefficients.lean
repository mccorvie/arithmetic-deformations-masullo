module

public import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Forms
import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Coefficients_Imports

/-! Complete, Lemma A.4.2.21, pp. 523–524.

Starting from an evaluation in degree zero, use inverse Taylor to obtain
a common denominator in all exterior degrees. Check the cochain identity on
polynomials and extend it by continuity.
-/

noncomputable section
namespace Masullo.ADI.AffineDiagram.MixedProof
open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section
variable (m : ℕ) (p : Nat.Primes) (Y : AffObj) {d : ℕ} (ε : P[d] →ₐ[S] Y.ring)
  {V : Type} [AddCommGroup V] [Module S V] (K : ℕ → Submodule S V) (γ : P[d] →ₗ[S] V)
local notation "D" => dComplex m Y.ring
local notation "Dp" => Functor.obj (dpFunctor m p) Y
local notation "pI" => Ideal.span {(p.val : Sm m)}
local notation "W" => AdicCompletion pI (Rm Y.ring m)

/-- Evaluation of coefficients at the mixed augmentation, up to the displayed
power of the factorial and of the residue characteristic. -/
@[expose] public def HasAugmentation : Prop :=
  ∃ (k n : ℕ) (A : V →ₛₗ[algebraMap S (Sm m)] W), (m < p.val → n = 0) ∧
    (∀ a, ∀ x ∈ K a, (A x).val a = 0) ∧ ∀ b,
      A (γ b) = (m.factorial^k * p.val^n) • AdicCompletion.of pI _ (rmMk _ m (ε b))

private theorem prime_part (k n : ℕ) (hn : m < p.val → n = 0) :
    ∃ i l : ℕ, (m < p.val → i = 0) ∧ ¬ p.val ∣ l ∧ 0 < l ∧
      m.factorial^k * p.val^n = l * p.val^i := by
  have hpos := pow_pos (Nat.factorial_pos m) k
  obtain ⟨i,l,hl,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hpos.ne' p.val p.property.ne_one
  refine ⟨i+n, l, ?_, hl, Nat.pos_of_ne_zero (fun h ↦ hl (h ▸ dvd_zero _)), ?_⟩
  · intro h
    rw [hn h, add_zero]
    by_contra hi
    have hd : p.val ∣ m.factorial ^ k := he.symm ▸
      dvd_mul_of_dvd_left (dvd_pow_self _ hi) _
    have hnfac : ∀ b : ℕ, b < p.val → ¬ p.val ∣ b.factorial := by
      intro b
      induction b with
      | zero => exact fun _ ↦ p.property.not_dvd_one
      | succ b ih =>
        intro hb hh
        rw [Nat.factorial_succ] at hh
        exact (p.property.dvd_mul.mp hh).elim (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hb)
          (ih (Nat.lt_of_succ_lt hb))
    exact hnfac _ h (p.property.dvd_of_dvd_pow hd)
  · rw [he, pow_add, mul_comm (p.val ^ i), mul_assoc]

private def rat (r : ℕ) : AdicCompletion pI ((D).X r) →ₗ[Sm m] ((ratCC m).obj Dp).X r :=
  ((ratUnit m).app ((Dp).X r)).hom

private theorem integral_value (hm : 1 ≤ m)
    (hmul : ∀ t : P[d], ∃ F : V →ₗ[S] V, (∀ a, ∀ v ∈ K a, F v ∈ K a) ∧ ∀ b, F (γ b) = γ (t*b))
    (δ : Fin d → V →ₗ[S] V) (hδ : ∀ i a, ∀ v ∈ K a, δ i v ∈ K a)
    (hγ : ∀ i b, δ i (γ b) = γ (ADII.jacksonPolynomial i b))
    (hi : ∀ l : ℕ, ¬ p.val ∣ l → ∃ f : V →ₗ[S] V,
      (∀ a, ∀ x ∈ K a, f x ∈ K a) ∧ ∀ x, l • f x = x)
    (hA : HasAugmentation m p Y ε K γ) {r : ℕ} (I : Fin r ↪o Fin d) :
    ∃ (i : ℕ) (L : V →ₛₗ[algebraMap S (Sm m)] AdicCompletion pI ((D).X r)), (m < p.val → i = 0) ∧
      (∀ a, ∀ x ∈ K a, (L x).val a = 0) ∧ ∀ b,
      rat m p Y r (L (γ b)) = (p.val^i : ℕ) • polyValue m p Y ε I b := by
  obtain ⟨k,n,A,hn,hcont,hval⟩ := hA
  obtain ⟨j,F,hF,hpoly⟩ := inverse_operator m K γ hm hmul δ hδ hγ I
  obtain ⟨i,l,hbig,hl,hlpos,hden⟩ := prime_part m p (k+j) n hn
  obtain ⟨f,hf,hfl⟩ := hi l hl
  let g : Rm Y.ring m →ₗ[Sm m] (D).X r :=
    (LinearMap.toSpanSingleton (Rm Y.ring m) _ (omegaForm m Y ε I)).restrictScalars (Sm m)
  let G := (AdicCompletion.map pI g).restrictScalars (Sm m)
  let H : V →ₛₗ[algebraMap S (Sm m)] AdicCompletion pI ((D).X r) := G.comp (A.comp F)
  refine ⟨i,H.comp f,hbig,?_,?_⟩
  · intro a x hx
    change (AdicCompletion.map pI g (A (F (f x)))).val a = 0
    rw [AdicCompletion.map_val_apply, hcont a _ (hF a _ (hf a _ hx)), map_zero]
  intro b
  obtain ⟨c,hc,hr⟩ := hpoly b
  have hv : rmLocOf _ m (rmMk _ m (ε c)) = ((m.factorial ^ j : ℕ) : RmLoc Y.ring m) *
      rmLocMap ε m (taylorSetInv (Graph.identityChart d) m I (rmLocOf _ m (rmMk _ m b))) := by
    rw [← rmMap_mk, ← rmLocMap_of, ← nsmul_eq_mul, ← map_nsmul]
    exact congrArg (rmLocMap ε m) hr
  have hy := clear_value m p Y ε I b _ _ hv
  rw [natCast_zsmul] at hy
  change _ = rat m p Y r ((pUnitC m p D).f r (rmMk _ m (ε c) • omegaForm m Y ε I)) at hy
  apply tensor_zsmul_injective ((Dp).X r) hlpos
  change (l : ℤ) • rat m p Y r (H (f (γ b))) =
    (l : ℤ) • ((p.val^i : ℕ) • polyValue m p Y ε I b)
  rw [natCast_zsmul, natCast_zsmul, ← map_nsmul, ← map_nsmul, hfl,
    ← mul_smul, ← hden, pow_add, mul_right_comm, mul_smul, hy]
  have he : H (γ b) = (m.factorial^k * p.val^n) •
      ((pUnitC m p D).f r (rmMk _ m (ε c) • omegaForm m Y ε I) : AdicCompletion pI ((D).X r)) := by
    change G (A (F (γ b))) = _
    rw [hc, hval, map_nsmul]
    rfl
  rw [he]
  exact map_nsmul (rat m p Y r) _ _
private theorem bounded_indices (n : ∀ r : ℕ, (Fin r ↪o Fin d) → ℕ)
    (h : ∀ r I, m < p.val → n r I = 0) :
    ∃ N, (m < p.val → N = 0) ∧ ∀ r I, n r I ≤ N := by
  classical
  refine ⟨∑ r ∈ Finset.range (d+1), ∑ I, n r I, fun h' ↦
    Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun I _ ↦ h r I h', fun r I ↦ ?_⟩
  have hr : r ≤ d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective I I.injective
  exact (Finset.single_le_sum (f := n r) (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ I)).trans
    (Finset.single_le_sum (f := fun t ↦ ∑ J, n t J) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))

private theorem integral_family (hm : 1 ≤ m)
    (hmul : ∀ t : P[d], ∃ F : V →ₗ[S] V, (∀ a, ∀ v ∈ K a, F v ∈ K a) ∧ ∀ b, F (γ b) = γ (t*b))
    (δ : Fin d → V →ₗ[S] V) (hδ : ∀ i a, ∀ v ∈ K a, δ i v ∈ K a)
    (hγ : ∀ i b, δ i (γ b) = γ (ADII.jacksonPolynomial i b))
    (hi : ∀ l : ℕ, ¬ p.val ∣ l → ∃ f : V →ₗ[S] V,
      (∀ a, ∀ x ∈ K a, f x ∈ K a) ∧ ∀ x, l • f x = x)
    (hA : HasAugmentation m p Y ε K γ) :
    ∃ (N : ℕ) (L : ∀ r : ℕ, ((Fin r ↪o Fin d) → V) →ₛₗ[algebraMap S (Sm m)] AdicCompletion pI ((D).X r)),
      (m < p.val → N = 0) ∧
      (∀ r a x, (∀ I, x I ∈ K a) → (L r x).val a = 0) ∧
      ∀ r I b, rat m p Y r (L r (single I (γ b))) =
        (p.val^N : ℕ) • polyValue m p Y ε I b := by
  classical
  choose n F hn hF hv using fun r (I : Fin r ↪o Fin d) ↦
    integral_value m p Y ε K γ hm hmul δ hδ hγ hi hA I
  obtain ⟨N,hN,hle⟩ := bounded_indices m p n hn
  let L (r) : ((Fin r ↪o Fin d) → V) →ₛₗ[algebraMap S (Sm m)] AdicCompletion pI ((D).X r) :=
    ∑ I, (p.val ^ (N - n r I)) • ((F r I).comp (LinearMap.proj I))
  refine ⟨N,L,hN,?_,?_⟩
  · intro r a x hx
    change AdicCompletion.eval pI ((D).X r) a (L r x) = 0
    simp only [L, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_nsmul]
    exact (congrArg ((p.val ^ (N - n r I)) • ·) (hF r I a _ (hx I))).trans (smul_zero _)
  · intro r I b
    have he : L r (single I (γ b)) = (p.val ^ (N - n r I)) • (F r I (γ b)) := by
      simp only [L, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single I]
      · rw [single_apply, ite_eq_left rfl]
      · intro J _ hJ
        rw [single_apply, ite_eq_right hJ, map_zero, smul_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    rw [he, map_nsmul, hv, ← mul_smul, ← pow_add, Nat.sub_add_cancel (hle r I)]

end
section
variable {R B V J : Type} [CommRing R] [AddCommGroup B] [Module R B] [AddCommGroup V]
  [Fintype J]

private theorem single_sub (i : J) (x y : V) : single i (x-y) = single i x - single i y := by
  classical
  funext j
  rw [Pi.sub_apply, single_apply, single_apply, single_apply]
  split <;> simp only [sub_zero]

public theorem single_smul {T : Type} [SMulZeroClass T V] (i : J) (t : T) (x : V) :
    single i (t • x) = t • single i x := by
  classical
  funext j
  rw [Pi.smul_apply, single_apply, single_apply]
  split <;> simp only [smul_zero]

/-- Check a continuous additive identity on single polynomial forms.
The integer clearing a coefficient may depend on the precision. -/
public theorem dense_zero (I : Ideal R) [Module.IsTorsionFree ℤ (AdicCompletion I B)]
    (φ : (J → V) →+ AdicCompletion I B) (K : ℕ → V → Prop) (hzero : ∀ a, K a 0)
    (hc : ∀ a x, (∀ j, K a (x j)) → (φ x).val a = 0)
    (hd : ∀ a x, ∃ y : V, K a (x-y) ∧ ∀ j, ∃ l : ℤ, l ≠ 0 ∧ φ (single j (l • y)) = 0)
    (x : J → V) : φ x = 0 := by
  classical
  rw [expand x, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  ext a
  obtain ⟨y,h₁,h₂⟩ := hd a (x j)
  obtain ⟨l,hl,he⟩ := h₂ j
  rw [single_smul, map_zsmul] at he
  have hz := smul_right_injective (AdicCompletion I B) hl (he.trans (smul_zero l).symm)
  have hh := hc a (single j (x j-y)) (fun k ↦ by
    rw [single_apply]; split
    · exact h₁
    · exact hzero a)
  rw [single_sub,map_sub,hz,sub_zero] at hh
  exact hh
end

section
variable (m : ℕ) (p : Nat.Primes) (Y : AffObj) {d : ℕ} (ε : P[d] →ₐ[S] Y.ring)
  {V : Type} [AddCommGroup V] [Module S V] (K : ℕ → Submodule S V) (γ : P[d] →ₗ[S] V)

variable (δ : Fin d → V →ₗ[S] V)
local notation "H" => AdicCompletion (hIdeal P[d]) P[d]
local notation "g" => Graph.identityChart d

private theorem diff (c : ∀ i j, Function.Commute (δ i) (δ j))
    (r : ℕ) (x : (Fin r ↪o Fin d) → V) (I : Fin (r+1) ↪o Fin d) :
    (ADII.jacksonComplex δ c).d r (r+1) x I =
      ∑ i : Fin (r+1), (-1 : ℤ) ^ i.val • δ (I i) (x (i.succAboveOrderEmb.trans I)) := by
  have hh : (ADII.jacksonComplex δ c).d r (r+1) = ModuleCat.ofHom (ADII.jacksonDifferential δ r) :=
    CochainComplex.of_d (V := ModuleCat S) (α := ℕ)
      (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin d) → V))
      (fun b ↦ ModuleCat.ofHom (ADII.jacksonDifferential δ b)) r
  rw [hh]
  change ADII.jacksonDifferential δ r x I = _
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem diff_poly (r : ℕ) (x : (Fin r ↪o Fin d) → P[d]) :
    (g).complex.d r (r+1) (algebraMap P[d] H ∘ x) =
      (algebraMap P[d] H ∘ ADII.jacksonDifferential ADII.jacksonPolynomial r x) := by
  have hh : (g).complex.d r (r+1) = ModuleCat.ofHom ((g).differential r) :=
    CochainComplex.of_d (V := ModuleCat S) (α := ℕ)
      (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin d) → H))
      (fun b ↦ ModuleCat.ofHom ((g).differential b)) r
  rw [hh]
  funext I
  change (g).differential r _ I = _
  rw [Chart.differential_apply]
  simp only [Function.comp_apply, ADII.jacksonDifferential, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_sum, map_zsmul, identity_jackson]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul S, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem diff_image (c : ∀ i j, Function.Commute (δ i) (δ j))
    (hγ : ∀ i b, δ i (γ b) = γ (ADII.jacksonPolynomial i b))
    (r : ℕ) (x : (Fin r ↪o Fin d) → P[d]) :
    (ADII.jacksonComplex δ c).d r (r+1) (γ ∘ x) = γ ∘ ADII.jacksonDifferential ADII.jacksonPolynomial r x := by
  funext I
  rw [diff]
  simp only [Function.comp_apply, ADII.jacksonDifferential, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_sum, map_zsmul, hγ]
end

section
variable (m : ℕ) (p : Nat.Primes) (Y : AffObj) {d : ℕ} (ε : P[d] →ₐ[S] Y.ring)
  {V : Type} [AddCommGroup V] [Module S V] (K : ℕ → Submodule S V) (γ : P[d] →ₗ[S] V)
local notation "D" => dComplex m Y.ring
local notation "Dp" => Functor.obj (dpFunctor m p) Y
local notation "pI" => Ideal.span {(p.val : Sm m)}

variable (δ : Fin d → V →ₗ[S] V)
local notation "H" => AdicCompletion (hIdeal P[d]) P[d]
local notation "g" => Graph.identityChart d

local notation "T" => toSmUnitC m (Chart.complex g) ≫ CategoryTheory.Functor.map (resC m)
  (taylorEvalQ m g ≫ CategoryTheory.Functor.map (ratCC m) (dMap m ε ≫ pUnitC m p D))

private theorem family_value
    (N : ℕ)
    (L : ∀ r : ℕ, ((Fin r ↪o Fin d) → V) →ₛₗ[algebraMap S (Sm m)] AdicCompletion pI ((D).X r))
    (hv : ∀ r I b, rat m p Y r (L r (single I (γ b))) =
        (p.val^N : ℕ) • polyValue m p Y ε I b)
    (r : ℕ) (x : (Fin r ↪o Fin d) → P[d]) :
    rat m p Y r (L r (γ ∘ x)) = (p.val^N : ℕ) • (T).f r (algebraMap P[d] H ∘ x) := by
  classical
  have hx : (algebraMap P[d] H ∘ x : (g).complex.X r) =
      ∑ j, (single j (algebraMap P[d] H (x j)) : (g).complex.X r) :=
    expand (algebraMap P[d] H ∘ x)
  rw [expand (γ ∘ x), map_sum, map_sum, hx]
  refine Eq.trans ?_ (congrArg ((p.val^N) • ·) (map_sum ((T).f r).hom _ _).symm)
  exact (Finset.sum_congr rfl fun i _ ↦ hv r i (x i)).trans
    Finset.smul_sum.symm

public theorem dp_torsionFree (r : ℕ) :
    Module.IsTorsionFree ℤ (AdicCompletion pI ((D).X r)) := by
  have : Module.IsTorsionFree ℤ ((D).X r) := forms_torsionFree Y m r
  exact completion_torsionFree p

private theorem family_poly_comm (c : ∀ i j, Function.Commute (δ i) (δ j))
    (hγ : ∀ i b, δ i (γ b) = γ (ADII.jacksonPolynomial i b))
    (N : ℕ)
    (L : ∀ r : ℕ, ((Fin r ↪o Fin d) → V) →ₛₗ[algebraMap S (Sm m)] AdicCompletion pI ((D).X r))
    (hv : ∀ r I b, rat m p Y r (L r (single I (γ b))) =
        (p.val^N : ℕ) • polyValue m p Y ε I b)
    (r : ℕ) (x : (Fin r ↪o Fin d) → P[d]) :
    (Dp).d r (r+1) (L r (γ ∘ x)) = L (r+1) ((ADII.jacksonComplex δ c).d r (r+1) (γ ∘ x)) := by
  have : Module.IsTorsionFree ℤ ((Dp).X (r+1)) := dp_torsionFree m p Y _
  apply sub_eq_zero.mp
  apply rat_unit_injective m ((Dp).X (r+1))
  let y : (g).complex.X r := algebraMap P[d] H ∘ x
  let d' := ((resC m).obj ((ratCC m).obj Dp)).d r (r+1)
  have ht : d' ((T).f r y) = (T).f (r+1) ((g).complex.d r (r+1) y) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((T).comm r (r+1))) y
  have hnat (v : AdicCompletion pI ((D).X r)) :
      rat m p Y (r+1) ((Dp).d r (r+1) v) = d' (rat m p Y r v) := by rfl
  change rat m p Y (r+1) ((show AdicCompletion pI ((D).X (r+1)) from (Dp).d r (r+1) (L r (γ ∘ x))) -
    L (r+1) ((ADII.jacksonComplex δ c).d r (r+1) (γ ∘ x))) = 0
  rw [map_sub, sub_eq_zero]
  rw [hnat, family_value _ _ _ _ _ _ _ hv, diff_image γ δ c hγ, family_value _ _ _ _ _ _ _ hv]
  exact (map_nsmul d'.hom _ _).trans (congrArg ((p.val^N) • ·)
    (ht.trans (congrArg ((T).f (r+1)) (diff_poly _ x))))

private theorem family_comm (c : ∀ i j, Function.Commute (δ i) (δ j))
    (hγ : ∀ i b, δ i (γ b) = γ (ADII.jacksonPolynomial i b))
    (hδ : ∀ i a, ∀ v ∈ K a, δ i v ∈ K a)
    (hd : ∀ a v, ∃ (x : V) (l : ℤ) (b : P[d]), l ≠ 0 ∧ l • x = γ b ∧ v-x ∈ K a)
    (N : ℕ)
    (L : ∀ r : ℕ, ((Fin r ↪o Fin d) → V) →ₛₗ[algebraMap S (Sm m)] AdicCompletion pI ((D).X r))
    (hv : ∀ r I b, rat m p Y r (L r (single I (γ b))) =
        (p.val^N : ℕ) • polyValue m p Y ε I b)
    (hc : ∀ r a x, (∀ I, x I ∈ K a) → (L r x).val a = 0)
    (r : ℕ) (x : (Fin r ↪o Fin d) → V) :
    (Dp).d r (r+1) (L r x) = L (r+1) ((ADII.jacksonComplex δ c).d r (r+1) x) := by
  classical
  let D₀ := ((D).d r (r+1)).hom
  let d₀ : ((Fin r ↪o Fin d) → V) →ₗ[S] ((Fin (r+1) ↪o Fin d) → V) :=
    ((ADII.jacksonComplex δ c).d r (r+1)).hom
  let φ := (AdicCompletion.map pI D₀).toAddMonoidHom.comp (L r).toAddMonoidHom -
    (L (r+1)).toAddMonoidHom.comp d₀.toAddMonoidHom
  have := dp_torsionFree m p Y (r+1)
  apply sub_eq_zero.mp
  refine dense_zero pI φ (fun a v ↦ v ∈ K a) (fun a ↦ (K a).zero_mem) ?_ ?_ x
  · intro a y hy
    have hh (I) : d₀ y I ∈ K a := by
      change (ADII.jacksonComplex δ c).d r (r+1) y I ∈ K a
      rw [diff]
      exact Submodule.sum_mem _ fun i _ ↦ (K a).toAddSubgroup.zsmul_mem (hδ _ a _ (hy _)) _
    change AdicCompletion.eval pI _ a (AdicCompletion.map pI D₀ (L r y) - L (r+1) (d₀ y)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (show (AdicCompletion.map pI D₀ (L r y)).val a =
        (L (r+1) (d₀ y)).val a by
      rw [AdicCompletion.map_val_apply, hc r a _ hy, map_zero, hc _ a _ hh])
  · intro a v
    obtain ⟨w,l,b,hl,hw,he⟩ := hd a v
    refine ⟨w, he, fun j ↦ ⟨l,hl,?_⟩⟩
    have hs : single j (γ b) = γ ∘ single j b := by
      funext i
      rw [single_apply, Function.comp_apply, single_apply]
      split <;> simp only [map_zero]
    rw [hw, hs]
    exact sub_eq_zero.mpr (family_poly_comm m p Y ε γ δ c hγ N L hv r (single j b))
end
/-- Transposition under extension/restriction of scalars along `S → S_m`, termwise on complexes. -/
private theorem transpose_unique (m : ℕ) (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (L : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (g : K ⟶ (resC m).obj L) :
    ∃! e : (toSmC m).obj K ⟶ L, toSmUnitC m K ≫ (resC m).map e = g := by
  refine ⟨{ f := fun r ↦ ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv
      (K.X r) (L.X r)).symm (g.f r), comm' := ?_ }, ?_, ?_⟩
  · intro i j _
    have h1 := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_naturality_left_symm
      (K.d i j) (g.f j)
    have h2 := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_naturality_right_symm
      (g.f i) (L.d i j)
    have h3 : g.f i ≫ (ModuleCat.restrictScalars (algebraMap S (Sm m))).map (L.d i j) =
        K.d i j ≫ g.f j := g.comm i j
    exact (h2.symm.trans (congrArg _ h3)).trans h1
  · ext r : 1
    exact ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  · intro e' he'
    ext r : 1
    have h : (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv _ _ (e'.f r) =
        g.f r :=
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_unit _ _ _).trans
        (HomologicalComplex.congr_hom he' r)
    exact (Equiv.eq_symm_apply _).2 h

section
variable (m : ℕ) (p : Nat.Primes) (Y : AffObj) {d : ℕ} (ε : P[d] →ₐ[S] Y.ring)
  {V : Type} [AddCommGroup V] [Module S V] (K : ℕ → Submodule S V) (γ : P[d] →ₗ[S] V)
local notation "D" => dComplex m Y.ring
local notation "Dp" => Functor.obj (dpFunctor m p) Y
local notation "pI" => Ideal.span {(p.val : Sm m)}

/-- Extend polynomial inverse Taylor through the Jackson differential.
The degree zero evaluation is the only input involving the coefficient envelopes. -/
public theorem from_augmentation (hm : 1 ≤ m)
    (hmul : ∀ t : P[d], ∃ F : V →ₗ[S] V, (∀ a, ∀ v ∈ K a, F v ∈ K a) ∧ ∀ b, F (γ b) = γ (t*b))
    (δ : Fin d → V →ₗ[S] V) (hδ : ∀ i a, ∀ v ∈ K a, δ i v ∈ K a)
    (hγ : ∀ i b, δ i (γ b) = γ (ADII.jacksonPolynomial i b))
    (hi : ∀ l : ℕ, ¬ p.val ∣ l → ∃ f : V →ₗ[S] V,
      (∀ a, ∀ x ∈ K a, f x ∈ K a) ∧ ∀ x, l • f x = x)
    (hA : HasAugmentation m p Y ε K γ)
    (c : ∀ i j, Function.Commute (δ i) (δ j))
    (hd : ∀ a v, ∃ (x : V) (l : ℤ) (b : P[d]), l ≠ 0 ∧ l • x = γ b ∧ v-x ∈ K a) :
    ∃ (e : (toSmC m).obj (ADII.jacksonComplex δ c) ⟶ (ratCC m).obj Dp)
      (n : ℕ) (u : (toSmC m).obj (ADII.jacksonComplex δ c) ⟶ Dp),
      (m < p.val → n = 0) ∧ (((p.val ^ n : ℕ) : ℤ) • e = u ≫ ratUnitC m _) ∧
      (∀ r a (x : (Fin r ↪o Fin d) → V), (∀ I, x I ∈ K a) →
        (u.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (x : (ADII.jacksonComplex δ c).X r)) :
          AdicCompletion pI ((D).X r)).val a = 0) ∧
      ∀ r I b, e.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
        (single I (γ b) : (ADII.jacksonComplex δ c).X r)) = polyValue m p Y ε I b := by
  obtain ⟨N,L,hN,hc,hv⟩ := integral_family m p Y ε K γ hm hmul δ hδ hγ hi hA
  let J := ADII.jacksonComplex δ c
  let G (r) : J.X r →ₗ[S] ((resC m).obj Dp).X r :=
    { toFun := L r
      map_add' := map_add (L r)
      map_smul' := map_smulₛₗ (L r) }
  let g : J ⟶ (resC m).obj Dp :=
    { f := fun r ↦ ModuleCat.homEquiv.symm (G r)
      comm' := by
        rintro i j (rfl : i+1 = j)
        exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
          family_comm m p Y ε K γ δ c hγ hδ hd N L hv hc i x) }
  obtain ⟨u,hu,_⟩ := transpose_unique m J Dp g
  have heap (r) (x : (Fin r ↪o Fin d) → V) :
      u.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (x : J.X r)) = L r x :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hu r)) x
  let e := u ≫ (ratUnitWith m ((p.val^N : ℕ) : ℚ)⁻¹).app Dp
  have hp := pow_pos p.property.pos N
  have he : ((p.val^N : ℕ) : ℤ) • e = u ≫ ratUnitC m _ := by
    rw [← clear_ratUnitWith m Dp hp, Preadditive.comp_zsmul]
  refine ⟨e,N,u,hN,he,?_,?_⟩
  · intro r a x hx
    rw [heap]
    exact hc _ _ _ hx
  · intro r I b
    apply tensor_zsmul_injective ((Dp).X r) hp
    have hh := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom he r))
      ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (single I (γ b) : J.X r))
    refine hh.trans ?_
    exact (congrArg (rat m p Y r) (heap r _)).trans
      ((hv r I b).trans (natCast_zsmul _ _).symm)
end
end Masullo.ADI.AffineDiagram.MixedProof
