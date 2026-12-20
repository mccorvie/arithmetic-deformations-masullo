module

public import Masullo.AppendixA.Envelopes.ExactLayers
import Masullo.AppendixA.CoordinateChange.FlagFaceMaps_Contraction_Imports

/-! Complete, Appendix A, Proposition A.3.3.20, pp. 480–482.

Relative form of the contraction in `ComparisonSections_Contraction`. The
source here is itself a completed envelope complex with its own differential.
The argument lifts primitives inside successive kernels of the extra Jackson
operators and identifies the quotient complex as acyclic. Keep the termwise
injection as well as the cohomology comparison. -/

noncomputable section
namespace Masullo.ADI.FaceReduction
open CategoryTheory Masullo.ADII
open scoped Classical Pointwise
local notation "S" => Polynomial ℤ

section WedgeDet
variable {r n : ℕ}

private def wedgeDet (I K : Fin r → Fin n) : S :=
  (Matrix.of fun i j : Fin r ↦ if I i = K j then (1 : S) else 0).det

private theorem wedgeDet_perm (I K : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) :
    wedgeDet I (K ∘ σ) = Equiv.Perm.sign σ * wedgeDet I K := by
  rw [wedgeDet, wedgeDet, ← Matrix.det_permute']
  rfl

private theorem wedgeDet_self {K : Fin r → Fin n} (hK : Function.Injective K) :
    wedgeDet K K = 1 := by
  have hM : (Matrix.of fun i j : Fin r ↦ if K i = K j then (1 : S) else 0) = 1 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, hK.eq_iff]
  rw [wedgeDet, hM, Matrix.det_one]

private theorem wedgeDet_eq_zero {I K : Fin r → Fin n} (t : Fin r) (ht : ∀ s, I s ≠ K t) :
    wedgeDet I K = 0 := by
  rw [wedgeDet]
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s ↦ ?_
  simp only [Matrix.of_apply, ht s, ite_false]

private theorem wedgeDet_orderEmb (K K' : Fin r ↪o Fin n) :
    wedgeDet K K' = if K = K' then 1 else 0 := by
  split_ifs with hKK
  · subst hKK; exact wedgeDet_self K.injective
  by_contra hne
  have hsub : Finset.univ.image K' ⊆ Finset.univ.image K := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    by_contra hnot
    refine hne (wedgeDet_eq_zero t fun s hs ↦ hnot ?_)
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩
  have hcard : (Finset.univ.image K).card ≤ (Finset.univ.image K').card := by
    rw [Finset.card_image_of_injective _ K.injective, Finset.card_image_of_injective _ K'.injective]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  apply hKK
  rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
  have := congrArg (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) heq
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at this
  exact this.symm

private theorem exists_sort {v : Fin r → Fin n} (hv : Function.Injective v) :
    ∃ (K : Fin r ↪o Fin n) (σ : Equiv.Perm (Fin r)), v = K ∘ σ := by
  have hcard : (Finset.univ.image v).card = r := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let e := (Finset.univ.image v).orderIsoOfFin hcard
  let π : Fin r → Fin r := fun t ↦ e.symm ⟨v t, Finset.mem_image_of_mem v (Finset.mem_univ t)⟩
  have hπ : Function.Injective π := by
    intro a b hab
    have := congrArg Subtype.val (e.symm.injective hab)
    exact hv this
  refine ⟨(Finset.univ.image v).orderEmbOfFin hcard,
    Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ), ?_⟩
  funext t
  simp only [Function.comp_apply, Equiv.ofBijective_apply, π, ← Finset.coe_orderIsoOfFin_apply,
    e, OrderIso.apply_symm_apply]

end WedgeDet

namespace Contraction
local notation "Ih" => (Ideal.span (singleton Masullo.ADII.h) : Ideal (Polynomial ℤ))

section
variable {U V : Type} [AddCommGroup U] [Module S U] [AddCommGroup V] [Module S V]
  {k : ℕ}

private theorem mem_pow (n : ℕ) (x : U) :
    h ^ n • x ∈ (Ih ^ n • ⊤ : Submodule S U) := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- Successively correct a primitive modulo powers of h. Every correction is in the
prescribed kernels, and separatedness keeps the limit in those kernels. -/
private theorem lift_primitive [IsPrecomplete Ih U] [IsHausdorff Ih U] [IsHausdorff Ih V]
    (f : U →ₗ[S] V) (pred : V → Prop) (D : Fin k → U →ₗ[S] U) (s : Finset (Fin k))
    (step : ∀ z, pred z → ∃ y w, (∀ j ∈ s, D j y = 0) ∧ pred w ∧ z = f y + h • w)
    (z : V) (hz : pred z) : ∃ y, (∀ j ∈ s, D j y = 0) ∧ f y = z := by
  have hs (v : Subtype pred) : ∃ (y : U) (w : Subtype pred),
      (∀ j ∈ s, D j y = 0) ∧ v.val = f y + h • w.val := by
    obtain ⟨y, w, hy, hw, he⟩ := step _ v.property
    exact ⟨y, ⟨w, hw⟩, hy, he⟩
  choose lift next hker hnext using hs
  let residual (n : ℕ) := next^[n] (⟨z, hz⟩ : Subtype pred)
  let partialSum (n : ℕ) := ∑ i ∈ Finset.range n, h ^ i • lift (residual i)
  have hsum (n : ℕ) : f (partialSum n) + h ^ n • (residual n).val = z := by
    induction n with
    | zero =>
      simp only [partialSum, Finset.range_zero, Finset.sum_empty, map_zero, pow_zero, one_smul,
        zero_add, residual, Function.iterate_zero_apply]
    | succ n ih =>
      have hr : residual (n+1) = next (residual n) := Function.iterate_succ_apply' _ _ _
      have ht : partialSum (n+1) = partialSum n + h ^ n • lift (residual n) :=
        Finset.sum_range_succ _ _
      rw [ht, map_add, map_smul, pow_succ, mul_smul, hr]
      change f (partialSum n) + h ^ n • f (lift (residual n)) + _ = z
      rw [add_assoc, ← smul_add, ← hnext, ih]
  have hsucc (n : ℕ) : partialSum n ≡ partialSum (n+1) [SMOD (Ih ^ n • ⊤ : Submodule S U)] := by
    apply SModEq.symm
    have ht : partialSum (n+1) = partialSum n + h ^ n • lift (residual n) :=
      Finset.sum_range_succ _ _
    rw [SModEq.sub_mem, ht, add_sub_cancel_left]
    exact mem_pow n _
  let seq := AdicCompletion.AdicCauchySequence.mk Ih U partialSum hsucc
  obtain ⟨y, hy⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete Ih U) seq.property
  refine ⟨y, fun j hj ↦ ?_, ?_⟩
  · apply IsHausdorff.eq_iff_smodEq (I := Ih).mpr
    intro n
    have ha : D j (partialSum n) ≡ D j y [SMOD (Ih ^ n • ⊤ : Submodule S U)] := by
      refine (SModEq.map (hy n) (D j)).mono ?_
      rw [Submodule.map_smul'']
      exact smul_mono_right _ le_top
    have hz' : D j (partialSum n) = 0 := by
      simp only [partialSum, map_sum, map_smul, hker _ j hj, smul_zero, Finset.sum_const_zero]
    rwa [SModEq.comm, ← hz']
  · apply IsHausdorff.eq_iff_smodEq (I := Ih).mpr
    intro n
    have ha : f (partialSum n) ≡ f y [SMOD (Ih ^ n • ⊤ : Submodule S V)] := by
      refine (SModEq.map (hy n) f).mono ?_
      rw [Submodule.map_smul'']
      exact smul_mono_right _ le_top
    have hb : z ≡ f (partialSum n) [SMOD (Ih ^ n • ⊤ : Submodule S V)] := by
      rw [SModEq.sub_mem, ← hsum n, add_sub_cancel_left]
      exact mem_pow n _
    exact ha.symm.trans hb.symm

private theorem inj_of_reduction [IsHausdorff Ih U] (f : U →ₗ[S] V)
    (reg : IsSMulRegular V h) (hf : ∀ x, f x = 0 → ∃ t, x = h • t) :
    Function.Injective f := by
  have aux (n : ℕ) (x : U) (hx : f x = 0) : ∃ y, x = h ^ n • y := by
    induction n generalizing x with
    | zero => exact ⟨x, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      obtain ⟨t, rfl⟩ := hf x hx
      rw [map_smul] at hx
      obtain ⟨y, rfl⟩ := ih t (reg (hx.trans (smul_zero _).symm))
      exact ⟨y, by rw [pow_succ', mul_smul]⟩
  intro x y he
  apply IsHausdorff.eq_iff_smodEq (I := Ih).mpr
  intro n
  obtain ⟨z, hz⟩ := aux n (x-y) (by rw [map_sub, he, sub_self])
  rw [SModEq.sub_mem, hz]
  exact mem_pow n z

variable {F : Type} [AddCommGroup F] (ρ : V →+ F) (D : Fin k → V →ₗ[S] V)

/-- Simultaneous constants in the directions already removed. -/
private def K (s : Finset (Fin k)) (x : V) : Prop := ∀ j ∈ s, D j x = 0

/-- Representatives of simultaneous constants on the special fibre. -/
private def K₀ (s : Finset (Fin k)) (x : V) : Prop := ∀ j ∈ s, ρ (D j x) = 0

private theorem divide_error (reg : IsSMulRegular V h)
    (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (s : Finset (Fin k)) (x y : V) (hx : K D s x) (hy : K D s y) (he : ρ x = ρ y) :
    ∃ w, K D s w ∧ x = y + h • w := by
  obtain ⟨w, hw⟩ := (ker (x-y)).mp (by rw [map_sub, he, sub_self])
  refine ⟨w, fun j hj ↦ reg ?_, by rw [← hw, add_sub_cancel]⟩
  change h • D j w = h • (0 : V)
  rw [← map_smul, ← hw, map_sub, hx j hj, hy j hj, sub_self, smul_zero]

/-- An equation in one new direction can be solved inside the previous kernels.
Simultaneously lift the common kernels themselves from precision one. -/
private theorem lift_kernels [IsAdicComplete Ih V] (reg : IsSMulRegular V h)
    (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (comm : ∀ i j, Function.Commute (D i) (D j))
    (t : Finset (Fin k))
    (integrate : ∀ s ⊆ t, ∀ i ∈ t, i ∉ s → ∀ x, K₀ ρ D s x →
      ∃ y, K₀ ρ D s y ∧ ρ (D i y) = ρ x)
    (s : Finset (Fin k)) (hs : s ⊆ t) :
    (∀ x, K₀ ρ D s x → ∃ y, K D s y ∧ ρ y = ρ x) ∧
    ∀ i ∈ t, i ∉ s → ∀ x, K D s x → ∃ y, K D s y ∧ D i y = x := by
  have solve (s : Finset (Fin k)) (hs : s ⊆ t)
      (lift : ∀ x, K₀ ρ D s x → ∃ y, K D s y ∧ ρ y = ρ x) :
      ∀ i ∈ t, i ∉ s → ∀ x, K D s x → ∃ y, K D s y ∧ D i y = x := by
    refine fun i hi hni ↦ lift_primitive (D i) (K D s) D s ?_
    intro x hx
    obtain ⟨u, hu, he⟩ := integrate s hs i hi hni x fun j hj ↦ by rw [hx j hj, map_zero]
    obtain ⟨y, hy, hρ⟩ := lift u hu
    obtain ⟨z, hz⟩ := (ker (y-u)).mp (by rw [map_sub, hρ, sub_self])
    have he' : ρ (D i y) = ρ x := by
      rw [← he, ← sub_eq_zero, ← map_sub, ← map_sub, hz, map_smul]
      exact (ker _).mpr ⟨_, rfl⟩
    obtain ⟨w, hw, h⟩ := divide_error ρ D reg ker s x (D i y) hx
      (fun j hj ↦ by rw [comm j i, hy j hj, map_zero]) he'.symm
    exact ⟨y, w, hy, hw, h⟩
  suffices hl : ∀ x, K₀ ρ D s x → ∃ y, K D s y ∧ ρ y = ρ x from ⟨hl, solve s hs hl⟩
  induction s using Finset.induction_on with
  | empty => exact fun x _ ↦ ⟨x, fun j hj ↦ (Finset.notMem_empty j hj).elim, rfl⟩
  | @insert i s hi ih =>
    have ht := Finset.insert_subset_iff.mp hs
    intro x hx
    obtain ⟨y, hy, he⟩ := ih ht.2 x fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    obtain ⟨u, hu⟩ := (ker (y-x)).mp (by rw [map_sub, he, sub_self])
    have hz : ρ (D i y) = 0 := by
      rw [← hx i (Finset.mem_insert_self _ _), ← sub_eq_zero, ← map_sub, ← map_sub, hu, map_smul]
      exact (ker _).mpr ⟨_, rfl⟩
    obtain ⟨z, hZ⟩ := (ker _).mp hz
    have hz' : K D s z := by
      intro j hj
      apply reg
      change h • D j z = h • (0 : V)
      rw [← map_smul, ← hZ, comm j i, hy j hj, map_zero, smul_zero]
    obtain ⟨w, hw, hew⟩ := solve s ht.2 (ih ht.2) i ht.1 hi z hz'
    refine ⟨y - h • w, fun j hj ↦ ?_, ?_⟩
    · rw [map_sub, map_smul]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hew, hZ, sub_self]
      · rw [hy j hj, hw j hj, smul_zero, sub_self]
    · rw [map_sub, (ker _).mpr ⟨w, rfl⟩, sub_zero, he]

end

section Wedges
variable {k r : ℕ} {V : Type} [AddCommGroup V] [Module S V]
local notation "W" b:arg => (Fin b ↪o Fin k)

private theorem omit_range (J : W (r+1)) (j : Fin (r+1)) :
    Set.range J = insert (J j) (Set.range (j.succAboveOrderEmb.trans J)) := by
  ext x
  constructor
  · rintro ⟨l, rfl⟩
    by_cases h : l = j
    · exact Or.inl (by rw [h])
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq h
      exact Or.inr ⟨m, rfl⟩
  · rintro (rfl | ⟨m, rfl⟩)
    · exact ⟨j, rfl⟩
    · exact ⟨j.succAbove m, rfl⟩

private theorem omit_avoids (J : W (r+1)) (j : Fin (r+1)) :
    J j ∉ Set.range (j.succAboveOrderEmb.trans J) := by
  rintro ⟨m, hm⟩
  exact j.succAbove_ne m (J.injective hm)

private theorem insert_coord (I : W r) (i : Fin k) (hi : i ∉ Set.range I) :
    ∃ (J : W (r+1)) (j : Fin (r+1)), J j = i ∧ j.succAboveOrderEmb.trans J = I := by
  let s := Finset.univ.image I
  have hs : (s : Set (Fin k)) = Set.range I := by
    rw [show s = Finset.univ.image I from rfl, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hc : (insert i s).card = r + 1 := by
    rw [Finset.card_insert_of_notMem (by change i ∉ (s : Set _); rwa [hs])]
    rw [show s = Finset.univ.image I from rfl, Finset.card_image_of_injective _ I.injective,
      Finset.card_univ, Fintype.card_fin]
  let J := (insert i s).orderEmbOfFin hc
  have hJ : Set.range J = insert i (Set.range I) := by
    rw [Finset.range_orderEmbOfFin _ hc, Finset.coe_insert, hs]
  obtain ⟨j, hj⟩ : i ∈ Set.range J := hJ.symm ▸ Set.mem_insert _ _
  refine ⟨J, j, hj, OrderEmbedding.eq_of_range_eq ?_⟩
  have hJ' := omit_range J j
  rw [hJ, hj] at hJ'
  have hne := omit_avoids J j
  rw [hj] at hne
  ext x
  by_cases h : x = i
  · subst x; simp only [hne, hi]
  · have := Set.ext_iff.mp hJ' x
    simpa only [Set.mem_insert_iff, h, false_or] using this.symm

private def Avoid (s : Finset (Fin k)) (ω : W r → V) : Prop :=
  ∀ I j, I j ∈ s → ω I = 0

variable (D : Fin k → V →ₗ[S] V)
local notation "δ" => jacksonDifferential D

private theorem d_hit (ω : W r → V) (J : W (r+1)) (j : Fin (r+1))
    (hω : ∀ I : W r, J j ∈ Set.range I → ω I = 0) :
    δ r ω J = (-1 : ℤ) ^ j.val • D (J j) (ω (j.succAboveOrderEmb.trans J)) := by
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_eq_single j (fun l _ hl ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (Ne.symm hl)
  rw [hω _ ⟨m, congrArg J hm⟩, map_zero, smul_zero]

private theorem kernels_of_avoid (s : Finset (Fin k)) (ω : W r → V)
    (ha : Avoid s ω) (hb : Avoid s (δ r ω)) (I : W r) : K D s (ω I) := by
  intro i hi
  by_cases h : i ∈ Set.range I
  · obtain ⟨j, rfl⟩ := h
    rw [ha I j hi, map_zero]
  obtain ⟨J, j, hj, hI⟩ := insert_coord I i h
  have hd := hb J j (hj.symm ▸ hi)
  rw [d_hit D ω J j (by rintro L ⟨l, hl⟩; exact ha L l (by rw [hl, hj]; exact hi)),
    hI, hj] at hd
  exact (IsUnit.neg (isUnit_one (M := ℤ)) |>.pow j.val).smul_eq_zero.mp hd

/-- Integrate the coefficient of each wedge containing i, with the sign of its
position. The primitive itself uses only wedges omitting i. -/
private theorem remove_coord (s : Finset (Fin k)) (i : Fin k)
    (solve : ∀ x, K D s x → ∃ y, K D s y ∧ D i y = x)
    (ω : W (r+1) → V) (ha : Avoid s ω) (hb : Avoid s (δ (r+1) ω)) :
    ∃ η : W r → V, Avoid (insert i s) (ω - δ r η) := by
  have chooseVal (I : W r) : ∃ y : V, K D s y ∧
      (i ∈ Set.range I → y = 0) ∧ (∀ l, I l ∈ s → y = 0) ∧
      ∀ (J : W (r+1)) (j : Fin (r+1)), J j = i → j.succAboveOrderEmb.trans J = I →
        (-1 : ℤ) ^ j.val • D i y = ω J := by
    by_cases h : i ∈ Set.range I
    · refine ⟨0, fun _ _ ↦ map_zero _, fun _ ↦ rfl, fun _ _ ↦ rfl, fun J j hj hJ ↦ ?_⟩
      exact (omit_avoids J j (by rw [hj, hJ]; exact h)).elim
    obtain ⟨J, j, hj, rfl⟩ := insert_coord I i h
    have huniq (L : W (r+1)) (l : Fin (r+1)) (hl : L l = i)
        (he : l.succAboveOrderEmb.trans L = j.succAboveOrderEmb.trans J) : L = J := by
      apply OrderEmbedding.eq_of_range_eq
      rw [omit_range L l, omit_range J j, he, hl, hj]
    by_cases hz : ω J = 0
    · refine ⟨0, fun _ _ ↦ map_zero _, fun _ ↦ rfl, fun _ _ ↦ rfl, fun L l hl he ↦ ?_⟩
      rw [huniq L l hl he, hz, map_zero, smul_zero]
    obtain ⟨y, hy, hD⟩ := solve (ω J) (kernels_of_avoid D s ω ha hb J)
    refine ⟨(-1 : ℤ) ^ j.val • y, fun l hl ↦ by rw [map_zsmul, hy l hl, smul_zero],
      fun he ↦ (h he).elim, fun l hl ↦ (hz (ha J (j.succAbove l) hl)).elim, ?_⟩
    intro L l hl he
    have e := huniq L l hl he
    subst L
    have hlj : l = j := J.injective (hl.trans hj.symm)
    rw [hlj, map_zsmul, hD, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  choose η hη using chooseVal
  refine ⟨η, fun J j hj ↦ ?_⟩
  rw [Pi.sub_apply, d_hit D η J j (by
    intro I hI
    rcases Finset.mem_insert.mp hj with he | he
    · exact (hη I).2.1 (he ▸ hI)
    · obtain ⟨l, hl⟩ := hI
      exact (hη I).2.2.1 l (by rw [hl]; exact he))]
  rcases Finset.mem_insert.mp hj with he | he
  · rw [he, (hη _).2.2.2 J j he rfl, sub_self]
  · rw [ha J j he, (hη _).1 _ he, smul_zero, sub_self]

end Wedges

section Homology
open ShortComplex
variable {A B : ShortComplex (ModuleCat.{0} S)}

private theorem represent (A : ShortComplex (ModuleCat.{0} S)) (x : A.homology) :
    ∃ a : A.X₂, A.g a = 0 ∧ A.homologyι x = A.pOpcycles a := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective A.homologyπ).mp inferInstance x
  refine ⟨A.iCycles y, ?_, ?_⟩
  · rw [← ModuleCat.comp_apply, A.iCycles_g]; rfl
  · rw [← ModuleCat.comp_apply, A.homology_π_ι, ModuleCat.comp_apply]

private theorem image_class (φ : A ⟶ B) (x : A.homology) (a : A.X₂)
    (e : A.homologyι x = A.pOpcycles a) :
    B.homologyι (homologyMap φ x) = B.pOpcycles (φ.τ₂ a) := by
  rw [← ModuleCat.comp_apply, homologyι_naturality, ModuleCat.comp_apply, e,
    ← ModuleCat.comp_apply, p_opcyclesMap, ModuleCat.comp_apply]

private theorem short_iso (φ : A ⟶ B)
    (inject : ∀ a, ∀ b, φ.τ₂ a = B.f b → ∃ c, A.f c = a)
    (surject : ∀ b, B.g b = 0 → ∃ a, A.g a = 0 ∧ ∃ c, B.f c = b - φ.τ₂ a) :
    ShortComplex.QuasiIso φ := by
  rw [ShortComplex.quasiIso_iff]
  have hi : Mono (homologyMap φ) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a, _, ha⟩ := represent A x
    have h := image_class φ x a ha
    rw [hx, map_zero] at h
    obtain ⟨b, hb⟩ := (B.moduleCat_pOpcycles_eq_zero_iff _).mp h.symm
    apply (ModuleCat.mono_iff_injective A.homologyι).mp inferInstance
    rw [ha, map_zero, A.moduleCat_pOpcycles_eq_zero_iff]
    exact inject a b hb.symm
  have he : Epi (homologyMap φ) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    obtain ⟨b, hb, hy⟩ := represent B y
    obtain ⟨a, ha, c, hc⟩ := surject b hb
    let z : A.cycles := A.moduleCatCyclesIso.inv ⟨a, ha⟩
    have hz : A.homologyι (A.homologyπ z) = A.pOpcycles a := by
      rw [← ModuleCat.comp_apply, A.homology_π_ι, ModuleCat.comp_apply]
      exact congrArg _ (A.moduleCatCyclesIso_inv_iCycles_apply ⟨a, ha⟩)
    refine ⟨A.homologyπ z, (ModuleCat.mono_iff_injective B.homologyι).mp inferInstance ?_⟩
    rw [image_class φ _ _ hz, hy, eq_comm, B.moduleCat_pOpcycles_eq_iff]
    exact ⟨c, hc⟩
  exact isIso_of_mono_of_epi _

/-- A degreewise injection is a quasi-isomorphism if every cycle in its quotient
can be reduced to zero by subtracting a boundary. -/
private theorem quasi_of_quotient {C E : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : C ⟶ E) (inj : ∀ r, Function.Injective (f.f r))
    (reduce : ∀ r (ω : E.X r), (∃ x, f.f (r+1) x = E.d r (r+1) ω) →
      ∃ x y, E.d (r-1) r y = ω - f.f r x) : QuasiIso f := by
  have dd (i j k : ℕ) (y : E.X i) : E.d j k (E.d i j y) = 0 := by
    rw [← ModuleCat.comp_apply, E.d_comp_d]; rfl
  have back (r : ℕ) (ω : E.X r) (x : C.X (r+1)) (hx : f.f (r+1) x = E.d r (r+1) ω) :
      ∃ a, C.d r (r+1) a = x := by
    obtain ⟨a, b, hb⟩ := reduce r ω ⟨x, hx⟩
    refine ⟨a, inj _ ?_⟩
    have h := dd (r-1) r (r+1) b
    rw [hb, map_sub, sub_eq_zero, ← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply] at h
    exact h.symm.trans hx.symm
  rw [_root_.quasiIso_iff]
  intro r
  refine (quasiIsoAt_iff' f (r-1) r (r+1) ?_ (by simp)).mpr (short_iso _ ?_ ?_)
  · cases r with
    | zero => exact CochainComplex.prev_nat_zero
    | succ r => exact CochainComplex.prev_nat_succ r
  · change ∀ a b, f.f r a = E.d (r-1) r b → ∃ c, C.d (r-1) r c = a
    cases r with
    | zero =>
      intro a b he
      change f.f 0 a = E.d 0 0 b at he
      rw [E.shape 0 0 (by simp)] at he
      exact ⟨0, by rw [map_zero]; apply inj 0; rw [map_zero, he]; rfl⟩
    | succ r => exact fun a b he ↦ back r b a he
  · change ∀ b, E.d r (r+1) b = 0 → ∃ a, C.d r (r+1) a = 0 ∧
      ∃ c, E.d (r-1) r c = b - f.f r a
    intro b hb
    obtain ⟨a, c, hc⟩ := reduce r b ⟨0, by rw [map_zero, hb]⟩
    refine ⟨a, inj _ ?_, c, hc⟩
    have h := dd (r-1) r (r+1) c
    rw [hc, map_sub, hb, sub_eq_zero, ← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply] at h
    rw [map_zero, ← h]

end Homology

section
variable {k n : ℕ} {V U F : Type} [AddCommGroup V] [Module S V] [AddCommGroup U] [Module S U]
  [AddCommGroup F] {C : CochainComplex (ModuleCat.{0} S) ℕ}
local notation "W" b:arg => (Fin b ↪o Fin k)
variable (D : Fin k → V →ₗ[S] V)
local notation "δ" => jacksonDifferential D

private theorem eliminate (comm : ∀ i j, Function.Commute (D i) (D j)) (t : Finset (Fin k))
    (solve : ∀ s ⊆ t, ∀ i ∈ t, i ∉ s → ∀ x, K D s x → ∃ y, K D s y ∧ D i y = x)
    (r : ℕ) (ω : W (r+1) → V) (hb : Avoid t (δ (r+1) ω)) :
    ∃ η : W r → V, Avoid t (ω - δ r η) := by
  suffices ∀ s ⊆ t, ∃ η : W r → V, Avoid s (ω - δ r η) from this t Finset.Subset.rfl
  intro s hs
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ hj ↦ (Finset.notMem_empty _ hj).elim⟩
  | @insert i s hi ih =>
    obtain ⟨hit, hst⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨η, hη⟩ := ih hst
    have hδ : δ (r+1) (ω - δ r η) = δ (r+1) ω := by
      rw [map_sub, ← LinearMap.comp_apply, jacksonDifferential_sq D comm,
        LinearMap.zero_apply, sub_zero]
    obtain ⟨ψ, hψ⟩ := remove_coord D s i (solve s hst i hit hi) _ hη
      (by rw [hδ]; exact fun J j hj ↦ hb J j (hst hj))
    exact ⟨η + ψ, by rw [map_add, ← sub_sub]; exact hψ⟩

/-- Paper: Complete Proposition A.3.3.20, p. 481. For an inclusion of a coordinate block, it suffices
to integrate each complementary derivative modulo h, respecting any previous kernels,
and to identify the simultaneous constants and the kernel of reduction. -/
private theorem comparison (comm : ∀ i j, Function.Commute (D i) (D j))
    [IsAdicComplete Ih U] [IsAdicComplete Ih V] (reg : IsSMulRegular V h)
    (ρ : V →+ F) (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (v : Fin n ↪ Fin k) (t : Finset (Fin k)) (ht : ∀ i, i ∈ t ↔ i ∉ Set.range v)
    (L : U →ₗ[S] V) (hoff : ∀ x, ∀ i ∈ t, D i (L x) = 0)
    (hinj : ∀ x, ρ (L x) = 0 → ∃ y, x = h • y)
    (hconst : ∀ x, (∀ i ∈ t, ρ (D i x) = 0) → ∃ y, ρ (L y) = ρ x)
    (integrate : ∀ s ⊆ t, ∀ i ∈ t, i ∉ s → ∀ x, (∀ j ∈ s, ρ (D j x) = 0) →
      ∃ y, (∀ j ∈ s, ρ (D j y) = 0) ∧ ρ (D i y) = ρ x)
    (f : C ⟶ jacksonComplex D comm) (src : ∀ r, C.X r ≃ ((Fin r ↪o Fin n) → U))
    (entry : ∀ r x (I : W r), f.f r x I =
       ∑ J : Fin r ↪o Fin n, wedgeDet I (v ∘ J) • L (src r x J)) :
    (∀ r, Function.Injective (f.f r)) ∧ QuasiIso f := by
  have hL := inj_of_reduction L reg fun x hx ↦ hinj x (by rw [hx, map_zero])
  have onto (z : V) (hz : K D t z) : ∃ x, L x = z := by
    suffices ∃ x, (∀ j ∈ (∅ : Finset (Fin k)), (0 : U →ₗ[S] U) x = 0) ∧ L x = z from
      ⟨this.choose, this.choose_spec.2⟩
    refine lift_primitive L (K D t) (fun _ ↦ 0) ∅ ?_ z hz
    intro u hu
    obtain ⟨y, hy⟩ := hconst u fun j hj ↦ by rw [hu j hj, map_zero]
    obtain ⟨w, hw, he⟩ := divide_error ρ D reg ker t u (L y) hu (hoff y) hy.symm
    exact ⟨y, w, fun _ _ ↦ rfl, hw, he⟩

  -- Sorting each image wedge contributes a sign unit, inverted when recovering
  -- the source coefficient in the image calculation below.
  choose w σ hw using fun (r : ℕ) (J : Fin r ↪o Fin n) ↦ exists_sort (v.injective.comp J.injective)
  have hwRange (r : ℕ) (J : Fin r ↪o Fin n) : Set.range (w r J) = v '' Set.range J := by
    rw [← Set.range_comp, hw, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have wi (r : ℕ) : Function.Injective (w r) := by
    intro J J' he
    apply OrderEmbedding.eq_of_range_eq
    apply Set.image_injective.mpr v.injective
    rw [← hwRange, ← hwRange, he]
  let a (r : ℕ) (J : Fin r ↪o Fin n) : Sˣ :=
    Units.map (Int.castRingHom S).toMonoidHom (Equiv.Perm.sign (σ r J))
  have on (r : ℕ) (x : C.X r) (J : Fin r ↪o Fin n) :
      f.f r x (w r J) = (a r J : S) • L (src r x J) := by
    rw [entry, Finset.sum_eq_single J]
    · rw [hw, wedgeDet_perm, wedgeDet_self (w r J).injective, mul_one]
      rfl
    · intro K _ hK
      rw [hw, wedgeDet_perm, wedgeDet_orderEmb,
        ite_eq_right (show w r J ≠ w r K from fun he ↦ hK ((wi r) he.symm)), mul_zero, zero_smul]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have avoid (r : ℕ) (x : C.X r) : Avoid t (f.f r x : W r → V) := by
    intro I j hj
    rw [entry]
    apply Finset.sum_eq_zero
    intro J _
    have hI : I ≠ w r J := by
      rintro rfl
      have hm : w r J j ∈ Set.range (w r J) := Set.mem_range_self j
      rw [hwRange] at hm
      exact (ht _).mp hj (Set.image_subset_range _ _ hm)
    rw [hw, wedgeDet_perm, wedgeDet_orderEmb, ite_eq_right hI, mul_zero, zero_smul]
  have image (r : ℕ) (ω : W r → V) (ha : Avoid t ω) (hb : Avoid t (δ r ω)) :
      ∃ x, f.f r x = ω := by
    choose u hu using fun I ↦ onto (ω I) (kernels_of_avoid D t ω ha hb I)

    refine ⟨(src r).symm (fun J ↦ (↑(a r J)⁻¹ : S) • u (w r J)), funext fun I ↦ ?_⟩
    by_cases hI : ∀ j, I j ∈ Set.range v
    · choose g hg using hI
      have hgi : Function.Injective g := fun i j h ↦ I.injective <| by rw [← hg, h, hg]
      obtain ⟨J, τ, hJ⟩ := exists_sort hgi
      have he : I = w r J := by
        apply OrderEmbedding.eq_of_range_eq
        have he' : v ∘ g = I := funext hg
        rw [hwRange, ← he', Set.range_comp, hJ, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      rw [he, on, Equiv.apply_symm_apply, map_smul, smul_smul, Units.mul_inv, one_smul, hu]
    · obtain ⟨j, hj⟩ := not_forall.mp hI
      exact (avoid r _ I j ((ht _).mpr hj)).trans (ha I j ((ht _).mpr hj)).symm
  have hd (r : ℕ) : (jacksonComplex D comm).d r (r+1) = ModuleCat.ofHom (δ r) :=
    CochainComplex.of_d (fun b ↦ ModuleCat.of S (W b → V))
      (fun b ↦ ModuleCat.ofHom (δ b)) r
  have inj : ∀ r, Function.Injective (f.f r) := by
    intro r x y he
    refine (src r).injective (funext fun J ↦ hL ?_)
    have e := congrFun (congrArg (fun z : (jacksonComplex D comm).X r ↦ (z : W r → V)) he) (w r J)
    have he' : f.f r x (w r J) = f.f r y (w r J) := e
    rw [on, on] at he'
    simpa only [smul_smul, Units.inv_mul, one_smul] using
      congrArg (fun z : V ↦ (↑(a r J)⁻¹ : S) • z) he'
  refine ⟨inj, quasi_of_quotient f inj ?_⟩
  intro r ω hω
  obtain ⟨u, hu⟩ := hω
  rw [hd] at hu
  have hb : Avoid t (δ r ω) := hu ▸ avoid (r+1) u
  cases r with
  | zero =>
    obtain ⟨x, hx⟩ := image 0 ω (fun _ j ↦ Fin.elim0 j) hb
    exact ⟨x, 0, by rw [map_zero, hx, sub_self]⟩
  | succ r =>
    change W (r+1) → V at ω
    obtain ⟨η, hη⟩ := eliminate D comm t
      (fun s hs ↦ (lift_kernels ρ D reg ker comm t integrate s hs).2) r ω hb
    have hδ : δ (r+1) (ω - δ r η) = δ (r+1) ω := by
      rw [map_sub, ← LinearMap.comp_apply, jacksonDifferential_sq D comm,
        LinearMap.zero_apply, sub_zero]
    obtain ⟨x, hx⟩ := image (r+1) _ hη (by rw [hδ]; exact hb)
    refine ⟨x, η, ?_⟩
    change (jacksonComplex D comm).d r (r+1) η = _
    rw [hd, hx]
    exact (sub_sub_cancel ω (δ r η)).symm

end
end Contraction

section
local notation "Ih" => Ideal.span (Set.singleton h)
private theorem complete {A M : Type} [CommRing A] [Algebra S A]
    [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower S A M]
    (hc : IsAdicComplete (hIdeal A) M) : IsAdicComplete Ih M := by
  have hi : Ideal.map (algebraMap S A) Ih = hIdeal A := by
    rw [hIdeal, Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  exact (IsAdicComplete.map_algebraMap_iff Ih M).mp (hi ▸ hc)

/-- Paper: Complete Proposition A.3.3.20, pp. 481–482. Relative contraction
criterion for a strict inclusion. On the special fibre one needs primitives in
the complementary directions and the identification of the common constants. -/
public theorem of_reduction {R Q : Type} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
    (T : PolynomialPresentation R) (U : PolynomialPresentation Q)
    (hT : T.data.RegularEquations) (hU : U.data.RegularEquations)
    (v : Fin T.vars ↪ Fin U.vars) (L : T.data.completedModule →ₗ[S] U.data.completedModule)
    (hoff : ∀ x, ∀ i ∉ Set.range v, U.partialOp i (L x) = 0)
    (f : T.complex ⟶ U.complex)
    (entry : ∀ r (x : (Fin r ↪o Fin T.vars) → T.data.completedModule) (I : Fin r ↪o Fin U.vars),
      f.f r x I = ∑ J : Fin r ↪o Fin T.vars,
        (Matrix.of fun a b : Fin r ↦ if I a = v (J b) then (1 : S) else 0).det • L (x J))
    {F : Type} [AddCommGroup F] (ρ : U.data.completedModule →+ F)
    (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (hinj : ∀ x, ρ (L x) = 0 → ∃ y, x = h • y)
    (hconst : ∀ x, (∀ i ∉ Set.range v, ρ (U.partialOp i x) = 0) → ∃ y, ρ (L y) = ρ x)
    (integrate : ∀ i ∉ Set.range v, ∀ x, ∃ y, ρ (U.partialOp i y) = ρ x ∧
      ∀ j ∉ Set.range v, i ≠ j → ρ (U.partialOp j x) = 0 → ρ (U.partialOp j y) = 0) :
    (∀ r, Function.Injective (f.f r)) ∧ QuasiIso f := by
  let t := Finset.univ.filter fun i ↦ i ∉ Set.range v
  have ht (i : Fin U.vars) : i ∈ t ↔ i ∉ Set.range v :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have : IsAdicComplete Ih T.data.completedModule := complete (T.data.completed_complete hT)
  have : IsAdicComplete Ih U.data.completedModule := complete (U.data.completed_complete hU)
  have reg := (isSMulRegular_algebraMap_iff (MvPolynomial (Fin U.vars) S)).mp
    (U.data.completed_regular hU)
  refine Contraction.comparison U.partialOp U.partial_commute reg ρ ker v t ht L
    (fun x i hi ↦ hoff x i ((ht i).mp hi)) hinj
    (fun x hx ↦ hconst x fun i hi ↦ hx i ((ht i).mpr hi)) ?_ f (fun _ ↦ Equiv.refl _) entry
  intro s hs i hi hni x hx
  obtain ⟨y, hy, h⟩ := integrate i ((ht i).mp hi) x
  exact ⟨y, fun j hj ↦ h j ((ht j).mp (hs hj)) (fun e ↦ hni (e.symm ▸ hj)) (hx j hj), hy⟩

end
end Masullo.ADI.FaceReduction
