module

public import Masullo.PartII.Chapter3.PrimewiseComparison.SourceJets
public import Masullo.PartII.Chapter3.PrimewiseComparison.SourceCompletion
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Masullo.PartII.Chapter3.PrimewiseComparison.SourceJets.Approximation
import Masullo.PartII.Chapter3.PrimewiseComparison.Complete
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Polynomial.Basic
import StacksFrontier.RingTheory.Flat.QuotientMap
import StacksFrontier.RingTheory.Localization.AtPrimeQuotient
import TauCeti.RingTheory.MvPolynomial.Flat

/-!
# Universal rank-one units in oriented coordinates

For Complete II.3.8.1.2, p. 207, use the coordinates `wᵢ = 1 + a Zᵢ` in the
construction of BL 2.5.13–15, p. 29. Only the positive jets vanish. On the
closed fibre the order-zero equation would be the unit 1. Each order `m+1`
introduces a p-th power of the fresh coordinate of order `m` with unit
coefficient by `sourceJet_fibre`, as used in `boxedSourceJet_regular_step`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.TateRankOneJets

open TauCeti DeltaRing MvPolynomial

section Presentation

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [DeltaRing p S]
    (a : S) (E : Type*)
local notation "P" => FreeDeltaAlgebra p S (Empty ⊕ E)
local notation "g" => fun _ : E => (-1 : MvPolynomial Empty S)

/-- The positive jets of the specified family, starting with δ itself. -/
@[expose] def jetIdeal : Ideal P :=
  Ideal.span (Set.range fun j : E × ℕ => sourceJet p a g j.1 (j.2 + 1))

/-- The expression of order zero is the desired unit before imposing relations. -/
theorem sourceJet_zero_eq (e : E) :
    sourceJet p a g e 0 = 1 + algebraMap S P a * FreeDeltaAlgebra.X (.inr e) 0 := by
  rw [sourceJet, Function.iterate_zero_apply, map_neg, map_one, sub_neg_eq_add, add_comm]

/-- Closing the first jets under δ imposes precisely the positive jets. -/
theorem jetIdeal_eq_stabilization :
    jetIdeal p a E =
      deltaStabilization p (Ideal.span (Set.range fun e => sourceJet p a g e 1)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨e, n⟩, rfl⟩
    exact iterate_delta_mem_deltaStabilization (Ideal.subset_span (Set.mem_range_self e)) n
  · apply ClosureOperator.closure_min
    · apply Ideal.span_le.mpr
      rintro _ ⟨e, rfl⟩
      exact Ideal.subset_span ⟨(e, 0), rfl⟩
    · rw [isClosed_deltaStabilization_iff, jetIdeal, forall_delta_mem_span_iff]
      rintro _ ⟨⟨e, n⟩, rfl⟩
      exact Ideal.subset_span ⟨(e, n+1), Function.iterate_succ_apply' _ _ _⟩

end Presentation

section Inclusion

-- Stationarity of iterated kernels makes a surjective endomorphism injective.
private theorem injective_endomorphism {R : Type*} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (hf : Function.Surjective f) : Function.Injective f := by
  let K (n : ℕ) := RingHom.ker (f ^ n)
  have hm : Monotone K := by
    apply monotone_nat_of_le_succ
    intro n x hx
    change (f ^ (n+1)) x = 0
    rw [pow_succ']
    change f ((f ^ n) x) = 0
    rw [show (f ^ n) x = 0 from hx, map_zero]
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) ⟨K, hm⟩
  have hs : Function.Surjective (f ^ n) := by
    clear hn
    induction n with
    | zero => exact Function.surjective_id
    | succ n ih => rw [pow_succ']; exact hf.comp ih
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := hs x
  change y ∈ K n
  rw [show K n = K (n+1) from hn _ n.le_succ]
  change (f ^ (n+1)) y = 0
  rw [pow_succ']
  exact hx

variable (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [DeltaRing p S]
    [IsNoetherianRing S] (E : Type*) [Finite E] (n : ℕ)
local notation "W" => Empty ⊕ E
local notation "P" => FreeDeltaAlgebra p S W
local notation "R" => MvPolynomial (W × Fin (n+1)) S

-- Recover the coordinate inclusion from the public equations for the box.
-- Taking d = 1 and numerator zero gives every coordinate. Thus projecting
-- back onto the box is surjective, hence bijective by Noetherianity.
private theorem inclusion_flat : (sourceJetBoxInclusion p S W n).toRingHom.Flat := by
  let ρ := sourceJetBoxInclusion p S W n
  let π := sourceJetBox p S W n
  let v : W × Fin (n+1) → W × ℕ := fun j => (j.1, j.2.val)
  let ι : R →ₐ[S] P := (sourceJetEquiv p S W).symm.toAlgHom.comp (rename v)
  let z : E → MvPolynomial Empty S := fun _ => 0
  let u : R →ₐ[S] R := aeval fun j => Sum.elim Empty.elim
    (fun e => boxedSourceJet p (1 : S) z n (e, j.2.val)) j.1
  have hu : ρ.comp u = ι := by
    apply algHom_ext
    rintro ⟨i | e, j⟩
    · exact i.elim
    dsimp only [u, ι, ρ, AlgHom.comp_apply]
    rw [aeval_X, rename_X, AlgEquiv.coe_toAlgHom, AlgEquiv.eq_symm_apply]
    simp only [Sum.elim_inr]
    rw [sourceJetBoxInclusion_jet p 1 z n (e, j.val) (Nat.le_of_lt_succ j.isLt)]
    simp only [sourceJet, z, map_one, one_mul, map_zero, sub_zero,
      FreeDeltaAlgebra.delta_iterate_X, zero_add, sourceJetEquiv_X, v]
  have hπ : π.comp ι = AlgHom.id S R := by
    apply algHom_ext
    rintro ⟨i,j⟩
    simp only [ι, π, v, AlgHom.comp_apply, rename_X, AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
    rw [← sourceJetEquiv_X p S W i j.val, AlgEquiv.symm_apply_apply,
      sourceJetBox_X p S W n i j.val (Nat.le_of_lt_succ j.isLt)]
  have hinv : Function.LeftInverse (π.comp ρ) u := fun x =>
    (congrArg π (DFunLike.congr_fun hu x)).trans (DFunLike.congr_fun hπ x)
  have hi := injective_endomorphism (π.comp ρ).toRingHom hinv.surjective
  have he : ι.comp (π.comp ρ) = ρ := by
    rw [← hu]
    exact AlgHom.ext fun x => congrArg ρ (hi (hinv ((π.comp ρ) x)))
  have hv : Function.Injective v := fun i j h =>
    Prod.ext (Prod.mk.inj h).1 (Fin.ext (Prod.mk.inj h).2)
  have hren : (rename v : R →ₐ[S] MvPolynomial (W × ℕ) S).toRingHom.Flat :=
    flat_rename hv
  have hι : ι.toRingHom.Flat := hren.comp (RingHom.Flat.of_bijective
    (f := (sourceJetEquiv p S W).symm.toRingHom) (sourceJetEquiv p S W).symm.bijective)
  change ρ.toRingHom.Flat
  rw [← he]
  exact (RingHom.Flat.of_bijective (f := (π.comp ρ).toRingHom) ⟨hi, hinv.surjective⟩).comp hι

end Inclusion

-- Adapt the private transport arguments in PrimewiseComparison.SourceJets.
section Transport

open RingTheory.Sequence

private theorem jets_flat_quotient_compare {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (I : Ideal B) {J : Ideal C} (h : I.map f = J) :
    (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp h.le)).Flat := by
  subst J
  exact RingHom.flat_quotientMap f hf I

private theorem jets_flat_push_regular {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (x : B) (h : IsRegular x) : IsRegular (f x) := by
  let := f.toAlgebra
  have : Module.Flat B C := hf
  exact isLeftRegular_iff_isRegular.mp (IsSMulRegular.of_flat (S := C) (show IsSMulRegular B x from h.left))

/-- For the finite model, regularity modulo the base ideal and the previous equations
survives flat extension to the local fibre. -/
private theorem jets_append_on_fibre {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (I : Ideal B) (fs : List B) (x : B)
    (h₁ : RingTheory.Sequence.IsWeaklyRegular (C ⧸ I.map f)
      (fs.map ((Ideal.Quotient.mk (I.map f)).comp f)))
    (h₂ : IsRegular (Ideal.Quotient.mk (I ⊔ Ideal.ofList fs) x)) :
    RingTheory.Sequence.IsWeaklyRegular (C ⧸ I.map f)
      ((fs ++ [x]).map ((Ideal.Quotient.mk (I.map f)).comp f)) := by
  rw [List.map_append, List.map_singleton, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
  refine ⟨h₁, ?_⟩
  let J := Ideal.ofList fs
  have h : (I ⊔ J).map f = I.map f ⊔ J.map f := Ideal.map_sup ..
  let g := Ideal.quotientMap _ f (Ideal.map_le_iff_le_comap.mp h.le)
  let e := (DoubleQuot.quotQuotEquivQuotSup (I.map f) (J.map f)).symm
  have hr := jets_flat_push_regular g (jets_flat_quotient_compare f hf _ h) _ h₂
  have hrQuot := jets_flat_push_regular e.toRingHom (RingHom.Flat.of_bijective e.bijective) _ hr
  rw [Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_ofList, ← Ideal.map_map]
  exact hrQuot.left

private theorem jets_local_regular {R : Type*} [CommRing R]
    (I z : Ideal R) [z.IsPrime] (hI : I ≤ z)
    (xs : List R) (hx : ∀ x ∈ xs, x ∈ z) (h : sourceFibreRegularAt I z xs) :
    let l := algebraMap R (Localization.AtPrime z)
    RingTheory.Sequence.IsRegular (Localization.AtPrime z ⧸ I.map l)
      (xs.map ((Ideal.Quotient.mk (I.map l)).comp l)) := by
  intro l
  let W := Localization.AtPrime z
  have hle : I.map l ≤ IsLocalRing.maximalIdeal W := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal z W]
    exact Ideal.map_mono hI
  have : Nontrivial (W ⧸ I.map l) := Ideal.Quotient.nontrivial_iff.mpr
    (hle.trans_lt (IsLocalRing.maximalIdeal.isMaximal W).lt_top).ne
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (I.map l)) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk (I.map l)) Ideal.Quotient.mk_surjective
  refine RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal _ ?_ h
  rintro _ hxMap
  obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp hxMap
  change l x ∈ (IsLocalRing.maximalIdeal _).comap (Ideal.Quotient.mk (I.map l))
  rw [IsLocalRing.maximalIdeal_comap, ← IsLocalization.AtPrime.map_eq_maximalIdeal z W]
  exact Ideal.mem_map_of_mem l (hx x hmem)

section
variable {A R T : Type*} [CommRing A] [CommRing R] [CommRing T]

private theorem jets_push_flat (b : A →+* R) (f : R →+* T) (hf : f.Flat)
    (z : Ideal T) [z.IsPrime] (xs : List R) :
    let y := z.comap f
    let l := algebraMap R (Localization.AtPrime y)
    let k := algebraMap T (Localization.AtPrime z)
    ((Ideal.Quotient.mk ((Ideal.ofList xs).map l)).comp (l.comp b)).Flat →
    ((Ideal.Quotient.mk ((Ideal.ofList (xs.map f)).map k)).comp (k.comp (f.comp b))).Flat := by
  intro y l k h
  let u := Localization.localRingHom y z f rfl
  have hu : u.Flat := hf.localRingHom _ _ rfl
  let I := (Ideal.ofList xs).map l
  let J := (Ideal.ofList (xs.map f)).map k
  have he : I.map u = J := by
    dsimp only [I, J]
    rw [← Ideal.map_ofList, Ideal.map_map, Ideal.map_map, show u.comp l = k.comp f from
      RingHom.ext (Localization.localRingHom_to_map y z f rfl)]
  let v := Ideal.quotientMap _ u (Ideal.map_le_iff_le_comap.mp he.le)
  have hv : v.comp ((Ideal.Quotient.mk I).comp (l.comp b)) =
      (Ideal.Quotient.mk J).comp (k.comp (f.comp b)) :=
    RingHom.ext fun x => congrArg (Ideal.Quotient.mk J)
      (Localization.localRingHom_to_map y z f rfl (b x))
  exact hv ▸ h.comp (jets_flat_quotient_compare u hu I he)

end

-- Every finite linear relation descends to one stage.
private theorem jets_flat_quotient_iSup {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (J : ℕ → Ideal B) (hm : Monotone J) (hf : ∀ n, ((Ideal.Quotient.mk (J n)).comp f).Flat) :
    ((Ideal.Quotient.mk (⨆ n, J n)).comp f).Flat := by
  let := f.toAlgebra
  let K := ⨆ n, J n
  let π (I : Ideal B) := (Ideal.Quotient.mkₐ A I).toLinearMap
  apply Module.Flat.of_forall_isTrivialRelation (R := A) (M := B ⧸ K)
  intro l a x hx
  choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
  have h0 : π K (∑ i, a i • y i) = 0 := by
    rw [map_sum]
    simpa only [map_smul, π, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, hy] using hx
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hm.directed_le).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hrel : ∑ i, a i • π (J n) (y i) = 0 := by
    have he : π (J n) (∑ i, a i • y i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hn
    simpa only [map_sum, map_smul] using he
  have : Module.Flat A (B ⧸ J n) := hf n
  obtain ⟨k, b, z, he, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := a) (x := fun i => π (J n) (y i)) hrel
  let g := (Ideal.quotientMapₐ K (AlgHom.id A B) (show J n ≤ K from le_iSup J n)).toLinearMap
  refine ⟨k, b, fun j => g (z j), fun i => ?_, hz⟩
  calc x i = g (π (J n) (y i)) := (hy i).symm
    _ = _ := by
      have h : π (J n) (y i) = _ := he i
      rw [h, map_sum]
      simp only [map_smul]

private theorem jets_quotient_flat_atPrime {A R : Type*} [CommRing A] [CommRing R]
    (f : A →+* R) (I : Ideal R) (q : Ideal (R ⧸ I)) [q.IsPrime] :
    let z := q.comap (Ideal.Quotient.mk I)
    let l := algebraMap R (Localization.AtPrime z)
    ((Ideal.Quotient.mk (I.map l)).comp (l.comp f)).Flat →
      ((algebraMap (R ⧸ I) (Localization.AtPrime q)).comp ((Ideal.Quotient.mk I).comp f)).Flat := by
  intro z l hf
  let V := Localization.AtPrime z ⧸ I.map l
  let L := Localization.AtPrime q
  have : IsLocalization.AtPrime V q := isLocalization_atPrime_quotient z (Localization.AtPrime z) I q rfl
  let e := IsLocalization.algEquiv q.primeCompl V L
  have he : e.toRingHom.comp ((Ideal.Quotient.mk (I.map l)).comp (l.comp f)) =
      (algebraMap (R ⧸ I) L).comp ((Ideal.Quotient.mk I).comp f) :=
    RingHom.ext fun x => e.commutes (Ideal.Quotient.mk I (f x))
  rw [← he]
  exact hf.comp (RingHom.Flat.of_bijective e.bijective)

end Transport

section Indices

variable {E : Type*}

private def indices (es : List E) : ℕ → List (E × ℕ)
  | 0 => []
  | m+1 => indices es m ++ es.map (fun e => (e, m+1))

private theorem mem_indices (es : List E) (n : ℕ) (j : E × ℕ) :
    j ∈ indices es n ↔ j.1 ∈ es ∧ 0 < j.2 ∧ j.2 ≤ n := by
  obtain ⟨e, m⟩ := j
  induction n with
  | zero => simp [indices]; omega
  | succ n ih =>
    simp only [indices, List.mem_append, ih, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (⟨he, hm, hn⟩ | ⟨i, hi, rfl, rfl⟩)
      · exact ⟨he, hm, Nat.le_succ_of_le hn⟩
      · exact ⟨hi, Nat.succ_pos _, le_rfl⟩
    · rintro ⟨he, hm, hn⟩
      rcases hn.eq_or_lt with h|h
      · exact Or.inr ⟨e, he, rfl, h.symm⟩
      · exact Or.inl ⟨he, hm, Nat.le_of_lt_succ h⟩

private theorem indices_induction (es : List E) (hd : es.Nodup) (n : ℕ)
    (Q : List (E × ℕ) → Prop) (h₀ : Q [])
    (step : ∀ m < n, ∀ e : E, ∀ js, Q js → (∀ j ∈ js, ∀ t < j.2, (j.1, t) ≠ (e, m)) →
      Q (js ++ [(e, m+1)])) : Q (indices es n) := by
  suffices h : ∀ b ≤ n, Q (indices es b) from h _ le_rfl
  intro b
  induction b with
  | zero => exact fun _ => h₀
  | succ b ih =>
    intro hb
    have row (ys : List E) (hy : ys.Nodup) :
        Q (indices es b ++ ys.map (fun i => (i, b+1))) := by
      induction ys using List.reverseRecOn with
      | nil => simpa only [List.map_nil, List.append_nil] using ih (Nat.le_of_succ_le hb)
      | append_singleton ys i ihrow =>
        rw [List.map_append, List.map_singleton, ← List.append_assoc]
        apply step b hb i _ (ihrow (List.nodup_append'.mp hy).1)
        rintro ⟨v, j⟩ h t ht he
        obtain ⟨hvi, htb⟩ := Prod.mk.inj he
        subst i t
        rcases List.mem_append.mp h with h|h
        · exact (Nat.not_lt_of_ge ((mem_indices es b (v, j)).mp h).2.2) ht
        · obtain ⟨w, hw, eq⟩ := List.mem_map.mp h
          exact (List.nodup_append'.mp hy).2.2 hw (List.mem_singleton.mpr (congrArg Prod.fst eq))
    exact row es hd

end Indices

section Flatness

open RingTheory.Sequence

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [DeltaRing p S]
    (a : S) {E : Type*} [Finite E]

local notation "W" => Empty ⊕ E
local notation "P" => FreeDeltaAlgebra p S W
local notation "g" => fun _ : E => (-1 : MvPolynomial Empty S)
local notation "r" => fun j : E × ℕ => sourceJet p a g (Prod.fst j) (Prod.snd j)

private theorem box_flat (es : List E) (hes : es.Nodup) (n : ℕ)
    (z : Ideal (MvPolynomial (W × Fin (n+1)) S)) [z.IsPrime] :
    let b := z.comap C
    let xs := (indices es n).map (boxedSourceJet p a g n)
    let l := algebraMap _ (Localization.AtPrime z)
    (p : S) ∈ b → a ∈ b → IsUnit (Ideal.Quotient.mk b (delta p a)) →
    (∀ x ∈ xs, x ∈ z) →
      ((Ideal.Quotient.mk ((Ideal.ofList xs).map l)).comp (l.comp C)).Flat := by
  intro b xs l hp ha hu hx
  apply FibreCriterion.flat_polynomial_of_regular (B := S) z xs
  refine jets_local_regular (b.map C) z Ideal.map_comap_le xs hx ?_
  let I := (b.map C).map l
  let π := (Ideal.Quotient.mk I).comp l
  let u := boxedSourceJet p a g n
  apply indices_induction es hes n (fun js => IsWeaklyRegular (Localization.AtPrime z ⧸ I)
    ((js.map u).map π))
  · exact IsWeaklyRegular.nil _ _
  · intro m hm e js hprev hbefore
    rw [List.map_append, List.map_singleton]
    exact jets_append_on_fibre l (RingHom.flat_algebraMap_iff.mpr inferInstance)
      (b.map C) (js.map u) (u (e, m+1)) hprev
      (boxedSourceJet_regular_step p a g n b hp ha hu js e m hm hbefore)

private theorem stage_flat [IsNoetherianRing S] (es : List E) (hes : es.Nodup) (n : ℕ)
    (z : Ideal P) [z.IsPrime] :
    let b := z.comap (algebraMap S P)
    let l := algebraMap P (Localization.AtPrime z)
    let xs := (indices es n).map r
    (p : S) ∈ b → a ∈ b → IsUnit (Ideal.Quotient.mk b (delta p a)) →
    (∀ x ∈ xs, x ∈ z) →
      ((Ideal.Quotient.mk ((Ideal.ofList xs).map l)).comp (l.comp (algebraMap S P))).Flat := by
  intro b l xs hp ha hu hx
  let ρ := sourceJetBoxInclusion p S W n
  let y := z.comap ρ.toRingHom
  let ys := (indices es n).map (boxedSourceJet p a g n)
  have he : ys.map ρ.toRingHom = xs := by
    dsimp only [ys, xs]
    rw [List.map_map]
    apply List.map_congr_left
    exact fun j hj => sourceJetBoxInclusion_jet p a g n j ((mem_indices es n j).mp hj).2.2
  have hy : ∀ x ∈ ys, x ∈ y := fun x h =>
    hx (ρ x) (he ▸ List.mem_map_of_mem (f := ρ.toRingHom) h)
  have hc : ρ.toRingHom.comp C = algebraMap S P := RingHom.ext (fun s => ρ.commutes s)
  have hb : y.comap C = b := by rw [Ideal.comap_comap, hc]
  have hf := box_flat p a es hes n y
  dsimp only at hf
  rw [hb] at hf
  have result := jets_push_flat C ρ.toRingHom (inclusion_flat p S E n) z ys (hf hp ha hu hy)
  rw [he, hc] at result
  exact result

private theorem stages (es : List E) (hall : ∀ e, e ∈ es) :
    let F := fun n => Ideal.ofList ((indices es n).map r)
    Monotone F ∧ jetIdeal p a E = ⨆ n, F n := by
  intro F
  constructor
  · intro m n h
    apply Ideal.span_mono
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (show x ∈ (indices es m).map r from hx)
    obtain ⟨hi, ht, hm⟩ := (mem_indices es m j).mp hj
    exact List.mem_map.mpr ⟨j, (mem_indices es n j).mpr ⟨hi, ht, hm.trans h⟩, rfl⟩
  · apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨⟨i,n⟩, rfl⟩
      exact (le_iSup F (n+1)) (Ideal.subset_span
        (show (r) (i,n+1) ∈ (indices es (n+1)).map r from List.mem_map_of_mem
          ((mem_indices es (n+1) (i,n+1)).mpr ⟨hall _, Nat.succ_pos _, le_rfl⟩)))
    · refine iSup_le fun n => Ideal.span_mono ?_
      intro x hx
      obtain ⟨⟨i,m⟩, hj, rfl⟩ := List.mem_map.mp (show x ∈ (indices es n).map r from hx)
      cases m with
      | zero => exact False.elim (Nat.not_lt_zero _ ((mem_indices es n _).mp hj).2.1)
      | succ m => exact ⟨(i, m), rfl⟩

private theorem all_flat [IsNoetherianRing S] (hu : IsUnit (delta p a))
    (z : Ideal P) [z.IsPrime] (hz : jetIdeal p a E ≤ z) :
    let b := z.comap (algebraMap S P)
    let l := algebraMap P (Localization.AtPrime z)
    (p : S) ∈ b → a ∈ b →
      ((Ideal.Quotient.mk ((jetIdeal p a E).map l)).comp (l.comp (algebraMap S P))).Flat := by
  intro b l hp ha
  let := Fintype.ofFinite E
  let es := (Finset.univ : Finset E).toList
  let F := fun n => Ideal.ofList ((indices es n).map r)
  obtain ⟨hm, he⟩ := stages p a es (fun e => Finset.mem_toList.mpr (Finset.mem_univ e))
  rw [he, Ideal.map_iSup]
  apply jets_flat_quotient_iSup _ _ (fun _ _ h => Ideal.map_mono (hm h))
  intro n
  apply stage_flat p a es (Finset.nodup_toList _) n z hp ha (hu.map (Ideal.Quotient.mk b))
  exact fun _ hx => hz (he.symm ▸ (le_iSup F n) (Ideal.subset_span hx))

end Flatness

section Algebra

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [DeltaRing p S]
    (a : S) (E : Type*)
local notation "P" => FreeDeltaAlgebra p S (Empty ⊕ E)
local notation "I" => jetIdeal p a E

/-- The δ-algebra of divided coordinates before completion. -/
@[expose] def JetQuotient := P ⧸ I

local notation "Raw" => JetQuotient p a E

instance jetQuotientRing : CommRing Raw := inferInstanceAs (CommRing (P ⧸ I))

instance jetQuotientAlgebra : Algebra S Raw := inferInstanceAs (Algebra S (P ⧸ I))

/-- The positive jet ideal is closed under δ. -/
theorem jetIdeal_stable : ∀ x ∈ I, delta p x ∈ I := by
  rw [jetIdeal_eq_stabilization]
  exact fun _ => delta_mem_deltaStabilization

instance jetQuotientDelta : DeltaRing p Raw := quotient I (jetIdeal_stable p a E)

/-- Joint completion of the positive jet quotient at the prime and the orientation. -/
@[expose] def Completion :=
  AdicCompletion (Ideal.span {(p : Raw)} ⊔ Ideal.span {algebraMap S Raw a}) Raw

local notation "H" => Ideal.span {(p : Raw)} ⊔ Ideal.span {algebraMap S Raw a}
local notation "A" => Completion p a E

instance completionRing : CommRing A := inferInstanceAs (CommRing (AdicCompletion H Raw))

instance completionAlgebra : Algebra S A := inferInstanceAs (Algebra S (AdicCompletion H Raw))

/-- The completion ideal contains p, as required to extend δ. -/
theorem prime_mem : (p : Raw) ∈ H := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)

instance completionDelta : DeltaRing p A := DeltaRing.adicCompletion (prime_mem p a E)

/-- The completed ring is complete for the ideal generated by the actual images. -/
theorem completion_complete :
    IsAdicComplete (Ideal.span {(p : A)} ⊔ Ideal.span {algebraMap S A a}) A :=
  sourceCompletion_complete (U := Raw) p a

/-- The structure map on the completion commutes with δ. -/
theorem completion_isDeltaMap : IsDeltaMap p (algebraMap S A) := by
  let q : P →+* Raw := Ideal.Quotient.mk I
  have hq : IsDeltaMap p q := isDeltaMap_quotient_mk (jetIdeal_stable p a E)
  have hU : IsDeltaMap p (algebraMap S Raw) :=
    hq.comp FreeDeltaAlgebra.isDeltaMap_algebraMap
  let := DeltaRing.adicCompletion (prime_mem p a E)
  have hj : IsDeltaMap p (algebraMap Raw (AdicCompletion H Raw)) :=
    ⟨fun x => (delta_adicCompletion_algebraMap (prime_mem p a E) x).symm⟩
  exact hj.comp hU

/-- The universal divided coordinates in the completed ring. -/
@[expose] def coordinate (e : E) : A :=
  algebraMap Raw (AdicCompletion H Raw) (Ideal.Quotient.mk I (FreeDeltaAlgebra.X (.inr e) 0))

/-- The rank-one element parameterized by the coordinate indexed by `e`. -/
@[expose] def unitValue (e : E) : A := 1 + algebraMap S A a * coordinate p a E e

/-- Completeness makes each universal element a unit. -/
theorem unitValue_isUnit (e : E) : IsUnit (unitValue p a E e) := by
  have := completion_complete p a E
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson (Ideal.span {(p : A)} ⊔ Ideal.span {algebraMap S A a})
  rw [unitValue, add_sub_cancel_left]
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)

/-- The first jet vanishes in the quotient and remains zero after completion. -/
theorem unitValue_delta (e : E) : delta p (unitValue p a E e) = 0 := by
  let q : P →ₐ[S] Raw := Ideal.Quotient.mkₐ S I
  let j := IsScalarTower.toAlgHom S Raw (AdicCompletion H Raw)
  have hq : IsDeltaMap p q.toRingHom := isDeltaMap_quotient_mk (jetIdeal_stable p a E)
  let := DeltaRing.adicCompletion (prime_mem p a E)
  have hj : IsDeltaMap p j.toRingHom :=
    ⟨fun x => (delta_adicCompletion_algebraMap (prime_mem p a E) x).symm⟩
  let g : E → MvPolynomial Empty S := fun _ => -1
  have h : q (delta p (sourceJet p a g e 0)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(e,0), rfl⟩)
  have hd := congrArg j h
  rw [map_zero, ← AlgHom.comp_apply, sourceJet_zero_eq] at hd
  have hcomp : IsDeltaMap p (j.comp q).toRingHom := hj.comp hq
  change (j.comp q).toRingHom (delta p _) = 0 at hd
  rw [hcomp.map_delta, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, map_one, map_mul,
    AlgHom.commutes] at hd
  exact hd

end Algebra

section Oriented

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [DeltaRing p S]
    [IsNoetherianRing S] {D : Prism p S} (o : D.Orientation) (E : Type*) [Finite E]
local notation "P" => FreeDeltaAlgebra p S (Empty ⊕ E)
local notation "I" => jetIdeal p o.gen E
local notation "Raw" => JetQuotient p o.gen E

/-- Local flatness of the uncompleted quotient at every point above `(p,a)`. -/
theorem jetQuotient_flatAt (q : Ideal Raw) [q.IsPrime]
    (hp : (p : S) ∈ q.comap (algebraMap S Raw)) (ha : o.gen ∈ q.comap (algebraMap S Raw)) :
    ((algebraMap Raw (Localization.AtPrime q)).comp (algebraMap S Raw)).Flat := by
  let q₀ : Ideal (P ⧸ I) := q
  have : q₀.IsPrime := ‹q.IsPrime›
  let z := q₀.comap (Ideal.Quotient.mk I)
  have hz : I ≤ z := fun _ hx =>
    Ideal.mem_comap.mpr ((Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ q₀.zero_mem)
  exact jets_quotient_flat_atPrime (algebraMap S P) I q₀
    (all_flat p o.gen (isDistinguished_iff.mp o.isDistinguished) z hz hp ha)

/-- Flatness of the simultaneous completion for a finite family. The orientation
supplies the unit δ(a), so transversality is unnecessary for this step. -/
theorem completion_flat : Module.Flat S (Completion p o.gen E) :=
  sourceCompletion_flat (U := Raw) p o.gen (jetQuotient_flatAt o E)

end Oriented

section Evaluation

variable (p : ℕ) [Fact p.Prime] {S T : Type*} [CommRing S] [DeltaRing p S]
    [CommRing T] [Algebra S T] [DeltaRing p T] (a : S) {E : Type*}

local notation "P" => FreeDeltaAlgebra p S (Empty ⊕ E)
local notation "I" => jetIdeal p a E
local notation "Raw" => JetQuotient p a E
local notation "H" => Ideal.span {(p : Raw)} ⊔ Ideal.span {algebraMap S Raw a}
local notation "A" => Completion p a E
local notation "J" => Ideal.span {(p : T)} ⊔ Ideal.span {algebraMap S T a}
local notation "Z" => fun e : E => (FreeDeltaAlgebra.X (Sum.inr e) 0 : P)

private theorem eval_raw (hT : IsDeltaMap p (algebraMap S T)) (t : E → T)
    (ht : ∀ e, delta p (1 + algebraMap S T a * t e) = 0) :
    let q : P →ₐ[S] Raw := Ideal.Quotient.mkₐ S I
    ∃! f : Raw →ₐ[S] T, IsDeltaMap p f.toRingHom ∧ ∀ e, f (q (Z e)) = t e := by
  intro q
  let f := FreeDeltaAlgebra.lift p S (Empty ⊕ E) hT (Sum.elim Empty.elim t)
  have hX (e : E) : f.val (Z e) = t e := FreeDeltaAlgebra.lift_apply_X _ _ _ 0
  have hI : I ≤ RingHom.ker f.val.toRingHom := by
    rw [jetIdeal_eq_stabilization]
    apply ClosureOperator.closure_min _ (isClosed_deltaStabilization_iff.mpr f.property.delta_mem_ker)
    apply Ideal.span_le.mpr
    rintro _ ⟨e, rfl⟩
    change f.val.toRingHom (delta p (sourceJet p a (fun _ : E => (-1 : MvPolynomial Empty S))
      e 0)) = 0
    rw [AlgHom.toRingHom_eq_coe, f.property.map_delta, sourceJet_zero_eq,
      AlgHom.coe_toRingHom, map_add, map_one, map_mul, AlgHom.commutes, hX, ht]
  have hzero : ∀ x ∈ I, f.val x = 0 := fun _ hx => RingHom.mem_ker.mp (hI hx)
  let l : Raw →ₐ[S] T := Ideal.Quotient.liftₐ I f.val hzero
  have hl : IsDeltaMap p l.toRingHom :=
    isDeltaMap_quotient_lift (jetIdeal_stable p a E) f.property hzero
  have hq : IsDeltaMap p q.toRingHom := isDeltaMap_quotient_mk (jetIdeal_stable p a E)
  refine ⟨l, ⟨hl, hX⟩, fun k hk => ?_⟩
  have he : k.comp q = l.comp q := by
    refine FreeDeltaAlgebra.isDeltaMap_ext (hk.1.comp hq) (hl.comp hq) ?_
    rintro (i | e)
    · exact i.elim
    · exact (hk.2 e).trans (hX e).symm
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (show P ⧸ I from x)
  exact DFunLike.congr_fun he y

/-- Evaluation at chosen divided coordinates on any jointly complete δ-algebra.
There is no regularity hypothesis when the coordinates themselves are given. -/
theorem coordinate_lift [IsAdicComplete J T] (hT : IsDeltaMap p (algebraMap S T)) (t : E → T)
    (ht : ∀ e, delta p (1 + algebraMap S T a * t e) = 0) :
    ∃! f : A →ₐ[S] T, IsDeltaMap p f.toRingHom ∧ ∀ e, f (coordinate p a E e) = t e := by
  let := DeltaRing.adicCompletion (prime_mem p a E)
  let B := AdicCompletion H Raw
  let j := IsScalarTower.toAlgHom S Raw B
  have hj : IsDeltaMap p j.toRingHom :=
    ⟨fun x => (delta_adicCompletion_algebraMap (prime_mem p a E) x).symm⟩
  have hfg : (H).FG := (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  obtain ⟨f, ⟨hf, hfx⟩, hfu⟩ := eval_raw p a hT t ht
  have hmap : (H).map f.toRingHom ≤ J := by
    simp only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_natCast, AlgHom.commutes, le_refl]
  obtain ⟨g, ⟨hg, he⟩, hgu⟩ := deltaCompletionLift hfg (prime_mem p a E) f.toRingHom hf hmap
  let l : B →ₐ[S] T :=
    { toRingHom := g
      commutes' := fun b => by
        rw [IsScalarTower.algebraMap_apply S Raw B]
        exact (RingHom.congr_fun he _).trans (f.commutes b) }
  refine ⟨l, ⟨hg, fun e => (RingHom.congr_fun he _).trans (hfx e)⟩, fun k hk => ?_⟩
  let k₀ : B →ₐ[S] T := k
  have hk₀ : IsDeltaMap p k₀.toRingHom := hk.1
  have h := hfu (k₀.comp j) ⟨hk₀.comp hj, hk.2⟩
  exact AlgHom.ext fun z => RingHom.congr_fun
    (hgu k₀.toRingHom ⟨hk₀, congrArg AlgHom.toRingHom h⟩) z

/-- Paper: BL Lemma 2.5.13, p. 29. Evaluation at the universal units for a
family over an oriented base. Regularity makes the divided coordinates unique. -/
theorem unitValue_lift [IsAdicComplete J T] (hT : IsDeltaMap p (algebraMap S T))
    (ha : IsLeftRegular (algebraMap S T a)) (w : E → T)
    (hw : ∀ e, w e - 1 ∈ Ideal.span {algebraMap S T a}) (hδ : ∀ e, delta p (w e) = 0) :
    ∃! f : A →ₐ[S] T, IsDeltaMap p f.toRingHom ∧ ∀ e, f (unitValue p a E e) = w e := by
  choose t ht using fun e => Ideal.mem_span_singleton.mp (hw e)
  have he (e) : 1 + algebraMap S T a * t e = w e := by rw [← ht, add_sub_cancel]
  obtain ⟨f, ⟨hf, hfx⟩, hfu⟩ := coordinate_lift p a hT t (fun e => by rw [he, hδ])
  refine ⟨f, ⟨hf, fun e => ?_⟩, fun k hk => hfu k ⟨hk.1, fun e => ?_⟩⟩
  · rw [unitValue, map_add, map_one, map_mul, AlgHom.commutes, hfx, he]
  · have h := hk.2 e
    rw [unitValue, map_add, map_one, map_mul, AlgHom.commutes, ← he e] at h
    exact ha (add_left_cancel h)

end Evaluation

section Transversal

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [DeltaRing p S]
    [IsNoetherianRing S] {D : Prism p S} (o : D.Orientation) (E : Type*) [Finite E]
local notation "A" => Completion p o.gen E

/-- Paper: BL Lemma 2.5.13, p. 29. The zero coordinates give a section on
spectra, so the flat completion over a transversal base is faithfully flat. -/
theorem completion_faithfullyFlat (hD : D.IsTransversal) : Module.FaithfullyFlat S A := by
  have hc := boundedPrism_complete D hD.isBounded o
  rw [o.ideal_eq] at hc
  have hT : IsDeltaMap p (algebraMap S S) := isDeltaMap_id p S
  obtain ⟨f, -, -⟩ := coordinate_lift p o.gen hT (fun _ : E => 0)
    (fun e => by rw [mul_zero, add_zero, delta_one])
  have := completion_flat o E
  refine Module.FaithfullyFlat.of_comap_surjective fun x =>
    ⟨PrimeSpectrum.comap f.toRingHom x, PrimeSpectrum.ext_iff.mpr ?_⟩
  change (x.asIdeal.comap f.toRingHom).comap (algebraMap S A) = x.asIdeal
  rw [Ideal.comap_comap, show f.toRingHom.comp (algebraMap S A) = RingHom.id S from
    RingHom.ext (fun s => f.commutes s), Ideal.comap_id]

/-- Paper: BL Remark 2.5.14, p. 29. The extended Cartier ideal makes the
completed universal algebra a transversal prism. -/
theorem completion_transversal (hD : D.IsTransversal) :
    ∃ Q : Prism p A, Q.IsTransversal ∧ Q.ideal = Ideal.span {algebraMap S A o.gen} := by
  let f := algebraMap S A
  have hf : f.Flat := RingHom.flat_algebraMap_iff.mpr (completion_flat o E)
  have he : D.ideal.map f = Ideal.span {f o.gen} := by
    rw [o.ideal_eq, Ideal.map_span, Set.image_singleton]
  have hc : IsAdicComplete (Ideal.span {(p : A)} ⊔ D.ideal.map f) A := by
    rw [he]
    exact completion_complete p o.gen E
  obtain ⟨Q, _, hQ⟩ := boundedPrism_of_flat_deltaMap D hD.isBounded f hf
    (completion_isDeltaMap p o.gen E) hc
  refine ⟨Q, Q.isTransversal_iff.mpr ?_, hQ.trans he⟩
  rw [hQ]
  have hr := jets_flat_push_regular _ (RingHom.flat_quotientMap f hf D.ideal) _
    (isLeftRegular_iff_isRegular.mp (D.isTransversal_iff.mp hD))
  rw [map_natCast] at hr
  exact hr.left

end Transversal

end Masullo.ADIV.PrimeComparison.TateRankOneJets
