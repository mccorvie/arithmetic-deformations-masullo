module

public import Masullo.AppendixA.CoordinateChange.AffineChartFunctor
public import Masullo.AppendixA.CoordinateChange.PresentationFlags
import Masullo.AppendixA.CoordinateChange.FlagFaceMaps_Imports

/-! Complete, Appendix A.

ADI v1, §§3.3.7, 3.4, 3.6.2. Strict face maps on the complexes,
and the roofs they represent after passage to the derived category. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

namespace PolynomialPresentation
/-- Paper: Complete Proposition A.3.3.20, p. 480. A continuous cochain map induced by polynomial
factor inclusion. On a mixed coefficient given by a fraction p/s its image has numerator
and denominator renamed by the same inclusion. The determinant inserts its exterior wedge. -/
@[expose] def IsInclusion {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
    (T : PolynomialPresentation R) (U : PolynomialPresentation Q) (v : Fin T.vars → Fin U.vars)
    (f : T.complex ⟶ U.complex) : Prop :=
  let loc := algebraMap P[U.vars] (Localization (scalarDenoms P[U.vars]))
  let inc := MvPolynomial.rename v (R := S)
  Function.Injective v ∧
    (∀ r k, ∃ m, ∀ x : T.complex.X r, (∀ J, (x J).val m = 0) → ∀ I, (f.f r x I).val k = 0) ∧
    ∀ (z : T.data.mixedSpan) (p : P[T.vars]) (s : scalarDenoms P[T.vars]),
      z.val = IsLocalization.mk' _ p s → ∃ w : U.data.mixedSpan, loc (inc s.val) * w.val = loc (inc p) ∧
        ∀ r (J : Fin r ↪o Fin T.vars) (I : Fin r ↪o Fin U.vars),
          f.f r (fun K ↦ if K = J then T.data.toCompleted z else 0) I =
            (Matrix.of fun i j : Fin r ↦ if I i = v (J j) then (1 : S) else 0).det • U.data.toCompleted w
end PolynomialPresentation

section Sec3lHelpers
/-! Private helpers for the strict face maps: 0/1 matrices of index maps and
transport of fractions along variable renamings. -/

private theorem sec3l_det_zero {r m : ℕ} (I u : Fin r → Fin m) (i : Fin r) (hi : ∀ j, I i ≠ u j) :
    (Matrix.of fun a b : Fin r ↦ if I a = u b then (1 : S) else 0).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by
    simp only [Matrix.of_apply, hi j, ↓reduceIte]

private theorem sec3l_det_self {r m : ℕ} (I : Fin r ↪o Fin m) :
    (Matrix.of fun a b : Fin r ↦ if I a = I b then (1 : S) else 0).det = 1 := by
  have h : (Matrix.of fun a b : Fin r ↦ if I a = I b then (1 : S) else 0) = 1 := by
    ext a b
    simp only [Matrix.of_apply, Matrix.one_apply, I.injective.eq_iff]
  rw [h, Matrix.det_one]

private theorem sec3l_mul {r m l : ℕ} (K : Fin r → Fin l) (w : Fin m → Fin l) (I : Fin r ↪o Fin m)
    (u : Fin r → Fin m) (hu : ∀ j, u j ∈ Set.range I) :
    (Matrix.of fun a b : Fin r ↦ if K a = w (I b) then (1 : S) else 0) *
      (Matrix.of fun a b : Fin r ↦ if I a = u b then (1 : S) else 0) =
    Matrix.of fun a b : Fin r ↦ if K a = w (u b) then (1 : S) else 0 := by
  ext a b
  obtain ⟨c, hc⟩ := hu b
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · simp only [Matrix.of_apply, hc, ↓reduceIte, mul_one]
  · intro d _ hd
    simp only [Matrix.of_apply, ← hc, I.injective.eq_iff, hd, ↓reduceIte, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h

private theorem sec3l_exists_range {r m : ℕ} (u : Fin r → Fin m) (hu : Function.Injective u) :
    ∃ I0 : Fin r ↪o Fin m, (∀ j, u j ∈ Set.range I0) ∧
      ∀ I : Fin r ↪o Fin m, I ≠ I0 → ∃ i, ∀ j, I i ≠ u j := by
  have hc : (Finset.univ.image u).card = r := by
    rw [Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
  refine ⟨(Finset.univ.image u).orderEmbOfFin hc, fun j ↦ ?_, fun I hI ↦ ?_⟩
  · rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem u (Finset.mem_univ j))
  · by_contra h
    push Not at h
    refine hI (Finset.orderEmbOfFin_unique' hc fun x ↦ ?_)
    obtain ⟨j, hj⟩ := h x
    rw [hj]
    exact Finset.mem_image_of_mem u (Finset.mem_univ j)

private theorem sec3l_rename_mem {a b : ℕ} (v : Fin a → Fin b) {x : P[a]}
    (hx : x ∈ scalarDenoms P[a]) : MvPolynomial.rename (R := S) v x ∈ scalarDenoms P[b] := by
  have hle : scalarDenoms P[a] ≤ (scalarDenoms P[b]).comap (MvPolynomial.rename (R := S) v).toMonoidHom := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    show MvPolynomial.rename (R := S) v (algebraMap S P[a] (Masullo.ADII.qInt (k + 1))) ∈ scalarDenoms P[b]
    rw [(MvPolynomial.rename (R := S) v).commutes]
    exact Submonoid.subset_closure ⟨k, rfl⟩
  exact hle hx

private theorem sec3l_transport {a b c : ℕ} (v1 : Fin a → Fin b) (v2 : Fin b → Fin c)
    (p s : P[a]) (p' : P[b]) (s' : scalarDenoms P[b])
    (w : Localization (scalarDenoms P[b])) (w'' : Localization (scalarDenoms P[c]))
    (h1 : algebraMap P[b] (Localization (scalarDenoms P[b])) (MvPolynomial.rename v1 s) * w =
      algebraMap P[b] (Localization (scalarDenoms P[b])) (MvPolynomial.rename v1 p))
    (h2 : w = IsLocalization.mk' _ p' s')
    (h3 : algebraMap P[c] (Localization (scalarDenoms P[c])) (MvPolynomial.rename v2 s'.val) * w'' =
      algebraMap P[c] (Localization (scalarDenoms P[c])) (MvPolynomial.rename v2 p')) :
    algebraMap P[c] (Localization (scalarDenoms P[c]))
        (MvPolynomial.rename v2 (MvPolynomial.rename v1 s)) * w'' =
      algebraMap P[c] (Localization (scalarDenoms P[c]))
        (MvPolynomial.rename v2 (MvPolynomial.rename v1 p)) := by
  set lb := algebraMap P[b] (Localization (scalarDenoms P[b]))
  set lc := algebraMap P[c] (Localization (scalarDenoms P[c]))
  have hw : lb s'.val * w = lb p' := by
    rw [h2]; exact IsLocalization.mk'_spec' _ p' s'
  have heq : lb (s'.val * MvPolynomial.rename v1 p) = lb (MvPolynomial.rename v1 s * p') := by
    rw [map_mul, map_mul, ← h1, ← hw]; ring
  obtain ⟨d, hd⟩ := (IsLocalization.eq_iff_exists (scalarDenoms P[b]) _).mp heq
  have hd' := congrArg (fun x ↦ lc (MvPolynomial.rename v2 x)) hd
  simp only [map_mul] at hd'
  have hu : IsUnit (lc (MvPolynomial.rename v2 d.val) * lc (MvPolynomial.rename v2 s'.val)) :=
    (IsLocalization.map_units (M := scalarDenoms P[c]) _ ⟨_, sec3l_rename_mem v2 d.property⟩).mul
      (IsLocalization.map_units (M := scalarDenoms P[c]) _ ⟨_, sec3l_rename_mem v2 s'.property⟩)
  refine (hu.mul_left_cancel ?_).symm
  rw [← h3] at hd'
  linear_combination hd'

end Sec3lHelpers

section Sec3lInclusion
/-! Private helpers: the identity and composites of strict inclusions are strict inclusions. -/

private theorem sec3l_isInclusion_id {R : Type*} [CommRing R] [Algebra S R]
    (T : PolynomialPresentation R) (v : Fin T.vars → Fin T.vars) (hv : ∀ k, v k = k) :
    T.IsInclusion T v (𝟙 _) := by
  obtain rfl : v = id := funext hv
  unfold PolynomialPresentation.IsInclusion
  refine ⟨Function.injective_id, fun r k ↦ ⟨k, fun x hx I ↦ hx I⟩, fun z p s hz ↦ ⟨z, ?_, ?_⟩⟩
  · rw [MvPolynomial.rename_id_apply, MvPolynomial.rename_id_apply, hz]
    exact IsLocalization.mk'_spec' _ p s
  · intro r J I
    obtain ⟨I0, hr, hne⟩ := sec3l_exists_range J J.injective
    have hJ : J = I0 := by
      by_contra h
      obtain ⟨i, hi⟩ := hne J h
      exact hi i rfl
    show (if I = J then _ else 0) = _
    simp only [id_eq]
    by_cases hI : I = J
    · subst hI
      rw [ite_eq_left rfl, sec3l_det_self, one_smul]
    · rw [ite_eq_right hI]
      obtain ⟨i, hi⟩ := hne I (hJ ▸ hI)
      rw [sec3l_det_zero I J i hi, zero_smul]

private theorem sec3l_isInclusion_comp {R Q W : Type*} [CommRing R] [Algebra S R] [CommRing Q]
    [Algebra S Q] [CommRing W] [Algebra S W]
    (T : PolynomialPresentation R) (U : PolynomialPresentation Q) (V : PolynomialPresentation W)
    (v1 : Fin T.vars → Fin U.vars) (v2 : Fin U.vars → Fin V.vars) (v3 : Fin T.vars → Fin V.vars)
    (hv : ∀ k, v3 k = v2 (v1 k)) (f : T.complex ⟶ U.complex) (g : U.complex ⟶ V.complex)
    (hf : T.IsInclusion U v1 f) (hg : U.IsInclusion V v2 g) : T.IsInclusion V v3 (f ≫ g) := by
  obtain rfl : v3 = v2 ∘ v1 := funext hv
  unfold PolynomialPresentation.IsInclusion at hf hg ⊢
  obtain ⟨hv1, hc1, hm1⟩ := hf
  obtain ⟨hv2, hc2, hm2⟩ := hg
  refine ⟨hv2.comp hv1, fun r k ↦ ?_, fun z p s hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hc2 r k
    obtain ⟨m', hm'⟩ := hc1 r m
    exact ⟨m', fun x hx I ↦ hm _ (hm' x hx) I⟩
  · obtain ⟨w, hw1, hw2⟩ := hm1 z p s hz
    obtain ⟨⟨p', s'⟩, hps'⟩ := IsLocalization.mk'_surjective (scalarDenoms P[U.vars]) w.val
    obtain ⟨w'', hw''1, hw''2⟩ := hm2 w p' s' hps'.symm
    refine ⟨w'', ?_, fun r J K ↦ ?_⟩
    · rw [← MvPolynomial.rename_rename, ← MvPolynomial.rename_rename]
      exact sec3l_transport v1 v2 p s p' s' w.val w''.val hw1 hps'.symm hw''1
    · obtain ⟨I0, hr, hne⟩ := sec3l_exists_range (fun j ↦ v1 (J j)) (hv1.comp J.injective)
      set d := (Matrix.of fun i j : Fin r ↦ if I0 i = v1 (J j) then (1 : S) else 0).det
      have hfx : f.f r (fun K ↦ if K = J then T.data.toCompleted z else 0) =
          fun I ↦ d • if I = I0 then U.data.toCompleted w else 0 := by
        funext I
        rw [hw2 r J I]
        by_cases hI : I = I0
        · subst hI
          rw [ite_eq_left rfl]
        · obtain ⟨i, hi⟩ := hne I hI
          rw [ite_eq_right hI, smul_zero, sec3l_det_zero I (fun j ↦ v1 (J j)) i hi, zero_smul]
      have hsmul : g.f r (fun I ↦ d • if I = I0 then U.data.toCompleted w else 0) K =
          d • g.f r (fun I ↦ if I = I0 then U.data.toCompleted w else 0) K :=
        congrFun ((g.f r).hom.map_smul d _) K
      show g.f r (f.f r _) K = _
      rw [hfx, hsmul, hw''2 r I0 K, smul_smul, mul_comm, ← Matrix.det_mul,
        sec3l_mul K v2 I0 (fun j ↦ v1 (J j)) hr]
      rfl

end Sec3lInclusion

section Sec3lUnique
/-! Private helpers: a strict inclusion is determined by its variable map (density of the
algebraic coefficients in the two-precision limit). -/

private theorem sec3l_val_eq_zero_of_le {R : Type*} [CommRing R] [Algebra S R]
    (T : PolynomialPresentation R) (x : T.data.completedModule) {n k : ℕ} (hnk : n ≤ k)
    (hx : x.val k = 0) : x.val n = 0 := by
  induction k, hnk using Nat.le_induction with
  | base => exact hx
  | succ k _ ih =>
    have hc : Submodule.factor (T.data.level_anti (Nat.succ_le_succ (Nat.le_succ k))
        (Nat.succ_le_succ (Nat.le_succ k))) (x.val (k+1)) = x.val k := x.2 k
    exact ih (by rw [← hc, hx, map_zero])

private theorem sec3l_pi_ext {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
    (T : PolynomialPresentation R) (U : PolynomialPresentation Q) (r : ℕ)
    (φ ψ : ((Fin r ↪o Fin T.vars) → T.data.completedModule) →ₗ[S]
      ((Fin r ↪o Fin U.vars) → U.data.completedModule))
    (hφ : ∀ k, ∃ m, ∀ x : (Fin r ↪o Fin T.vars) → T.data.completedModule,
      (∀ J, (x J).val m = 0) → ∀ I, (φ x I).val k = 0)
    (hψ : ∀ k, ∃ m, ∀ x : (Fin r ↪o Fin T.vars) → T.data.completedModule,
      (∀ J, (x J).val m = 0) → ∀ I, (ψ x I).val k = 0)
    (hφψ : ∀ (J : Fin r ↪o Fin T.vars) (z : T.data.mixedSpan),
      φ (fun K ↦ if K = J then T.data.toCompleted z else 0) =
        ψ (fun K ↦ if K = J then T.data.toCompleted z else 0)) : φ = ψ := by
  refine LinearMap.ext fun x ↦ funext fun I ↦ Subtype.ext (funext fun k ↦ ?_)
  obtain ⟨m1, hm1⟩ := hφ k
  obtain ⟨m2, hm2⟩ := hψ k
  have happ : ∀ J, ∃ d : T.data.mixedSpan, (x J - T.data.toCompleted d).val (max m1 m2) = 0 := by
    intro J
    obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ ((x J).val (max m1 m2))
    exact ⟨d, sub_eq_zero.mpr hd.symm⟩
  choose d hd using happ
  have hy : ∀ J, (∑ J' : Fin r ↪o Fin T.vars,
      fun K ↦ if K = J' then T.data.toCompleted (d J') else 0) J = T.data.toCompleted (d J) := by
    intro J
    rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ J, ite_eq_left (Finset.mem_univ _)]
  set y : (Fin r ↪o Fin T.vars) → T.data.completedModule :=
    ∑ J' : Fin r ↪o Fin T.vars, fun K ↦ if K = J' then T.data.toCompleted (d J') else 0 with hydef
  have hxy : ∀ m, m ≤ max m1 m2 → ∀ J, ((x - y) J).val m = 0 := by
    intro m hm J
    refine sec3l_val_eq_zero_of_le T _ hm ?_
    rw [Pi.sub_apply, hy J]
    exact hd J
  have e1 := hm1 (x - y) (hxy m1 (le_max_left _ _)) I
  have e2 := hm2 (x - y) (hxy m2 (le_max_right _ _)) I
  rw [map_sub] at e1 e2
  have hyy : φ y = ψ y := by
    rw [hydef, map_sum, map_sum]
    exact Finset.sum_congr rfl fun J _ ↦ hφψ J (d J)
  have e1' : (φ x I).val k = (φ y I).val k := sub_eq_zero.mp e1
  have e2' : (ψ x I).val k = (ψ y I).val k := sub_eq_zero.mp e2
  rw [e1', e2', hyy]

private theorem sec3l_isInclusion_unique {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q]
    [Algebra S Q] (T : PolynomialPresentation R) (U : PolynomialPresentation Q)
    (v : Fin T.vars → Fin U.vars) (f g : T.complex ⟶ U.complex)
    (hf : T.IsInclusion U v f) (hg : T.IsInclusion U v g) : f = g := by
  unfold PolynomialPresentation.IsInclusion at hf hg
  obtain ⟨-, hcf, hmf⟩ := hf
  obtain ⟨-, hcg, hmg⟩ := hg
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext ?_
  refine sec3l_pi_ext T U r (f.f r).hom (g.f r).hom (hcf r) (hcg r) fun J z ↦ ?_
  obtain ⟨⟨p, t⟩, hpt⟩ := IsLocalization.mk'_surjective (scalarDenoms P[T.vars]) z.val
  obtain ⟨w, hw1, hw2⟩ := hmf z p t hpt.symm
  obtain ⟨w', hw'1, hw'2⟩ := hmg z p t hpt.symm
  have hu : IsUnit (algebraMap P[U.vars] (Localization (scalarDenoms P[U.vars]))
      (MvPolynomial.rename v t.val)) :=
    IsLocalization.map_units (M := scalarDenoms P[U.vars]) _ ⟨_, sec3l_rename_mem v t.property⟩
  have hww : w = w' := Subtype.ext (hu.mul_left_cancel (hw1.trans hw'1.symm))
  funext I
  exact (hw2 r J I).trans ((congrArg (fun u ↦ _ • U.data.toCompleted u) hww).trans (hw'2 r J I).symm)

end Sec3lUnique

/-! The grouped-equation construction also appears in `OrderedFamilies` for reindexed full
faces. Here it applies directly to two faces of the same flag. -/

section Rel345_04Wedge
variable {r n : ℕ}

private def rel345_04_wedgeDet (I K : Fin r → Fin n) : S :=
  (Matrix.of fun i j : Fin r ↦ if I i = K j then (1 : S) else 0).det

private theorem rel345_04_wedgeDet_eq_zero {I K : Fin r → Fin n} (t : Fin r) (ht : ∀ s, I s ≠ K t) :
    rel345_04_wedgeDet I K = 0 := by
  rw [rel345_04_wedgeDet]
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s ↦ ?_
  simp only [Matrix.of_apply, ht s, ite_false]
end Rel345_04Wedge

section Rel345_04Pullback

private theorem rel345_04_mem_range_succAbove_iff {r n : ℕ} (J : Fin (r+1) ↪o Fin n) (i : Fin (r+1))
    (x : Fin n) : x ∈ Set.range J ↔ x = J i ∨ x ∈ Set.range (i.succAboveOrderEmb.trans J) := by
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha : a = i
    · exact Or.inl (congrArg J ha)
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      exact Or.inr ⟨b, rfl⟩
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨_, rfl⟩

private theorem rel345_04_not_mem_range_succAbove {r n : ℕ} (J : Fin (r+1) ↪o Fin n) (i : Fin (r+1)) :
    J i ∉ Set.range (i.succAboveOrderEmb.trans J) := by
  rintro ⟨a, ha⟩
  exact Fin.succAbove_ne i a (J.injective ha)

private theorem rel345_04_sum_insert_remove {M : Type*} [AddCommMonoid M] {r n : ℕ} (t : Fin n)
    (G : (Fin r ↪o Fin n) → M) :
    ∑ J : Fin (r+1) ↪o Fin n, ∑ i, (if J i = t then G (i.succAboveOrderEmb.trans J) else 0) =
      ∑ K : Fin r ↪o Fin n, (if t ∉ Set.range K then G K else 0) := by
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ p.2.succAboveOrderEmb.trans p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨J, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hp ⊢
    rw [← hp]
    exact rel345_04_not_mem_range_succAbove J i
  · rintro ⟨J₁, i₁⟩ h₁ ⟨J₂, i₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at h₁ h₂
    simp only at heq
    have hJ : J₁ = J₂ := by
      rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      rw [rel345_04_mem_range_succAbove_iff J₁ i₁, rel345_04_mem_range_succAbove_iff J₂ i₂, h₁, h₂, heq]
    subst hJ
    exact Prod.ext rfl (J₁.injective (h₁.trans h₂.symm))
  · intro K hK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    have htK : t ∉ Finset.univ.image K := fun h ↦ hK (by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
      exact ⟨a, ha⟩)
    let s := Finset.cons t (Finset.univ.image K) htK
    have hs : s.card = r + 1 := by
      rw [Finset.card_cons, Finset.card_image_of_injective _ K.injective, Finset.card_univ,
        Fintype.card_fin]
    let i := (s.orderIsoOfFin hs).symm ⟨t, Finset.mem_cons_self _ _⟩
    have hi : s.orderEmbOfFin hs i = t := by
      simp only [i, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    refine ⟨(s.orderEmbOfFin hs, i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
      exact hi
    · rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      have h1 := rel345_04_mem_range_succAbove_iff (s.orderEmbOfFin hs) i x
      rw [Finset.range_orderEmbOfFin, hi] at h1
      have h2 := rel345_04_not_mem_range_succAbove (s.orderEmbOfFin hs) i
      rw [hi] at h2
      simp only [s, Finset.coe_cons, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff] at h1
      by_cases hx : x = t
      · subst hx
        exact iff_of_false h2 hK
      · simpa only [hx, false_or] using h1.symm

private theorem rel345_04_wedgeDet_succ_column {r n : ℕ} (I : Fin (r+1) ↪o Fin n) (K : Fin (r+1) → Fin n)
    (i : Fin (r+1)) :
    rel345_04_wedgeDet I K = ∑ j : Fin (r+1), (-1 : S) ^ (j + i : ℕ) * (if I j = K i then 1 else 0) *
      rel345_04_wedgeDet (j.succAboveOrderEmb.trans I) (K ∘ i.succAbove) := by
  rw [rel345_04_wedgeDet, Matrix.det_succ_column _ i]
  rfl

private theorem rel345_04_sign_cancel (i j : ℕ) : (-1 : S) ^ (j + i) * (-1) ^ i = (-1) ^ j := by
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem rel345_04_pullback_comm_core {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N]
    [Module S N] {nT nU r : ℕ} (v : Fin nT ↪ Fin nU) (E : Fin nU → M →ₗ[S] N)
    (hE : ∀ u, u ∉ Set.range v → E u = 0) (y : (Fin r ↪o Fin nT) → M)
    (I' : Fin (r+1) ↪o Fin nU) :
    ∑ j : Fin (r+1), (-1 : S) ^ (j : ℕ) •
        ∑ K : Fin r ↪o Fin nT, rel345_04_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K) =
      ∑ J' : Fin (r+1) ↪o Fin nT, rel345_04_wedgeDet I' (v ∘ J') •
        ∑ i : Fin (r+1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
  have hR : ∀ J' : Fin (r+1) ↪o Fin nT, rel345_04_wedgeDet I' (v ∘ J') •
      ∑ i : Fin (r+1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
      ∑ j : Fin (r+1), ∑ i : Fin (r+1), ((-1 : S) ^ (j : ℕ) *
        ((if I' j = v (J' i) then 1 else 0) *
          rel345_04_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')))) •
        E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
    intro J'
    rw [Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rel345_04_wedgeDet_succ_column I' _ i, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (v ∘ J') ∘ i.succAbove = v ∘ (i.succAboveOrderEmb.trans J') := rfl
    have hs (a b : S) : (-1) ^ (j + i : ℕ) * a * b * (-1) ^ (i : ℕ) = (-1) ^ (j : ℕ) * (a * b) := by
      rw [← rel345_04_sign_cancel i j]
      ring
    rw [hc, Function.comp_apply, smul_smul, hs]
  rw [Finset.sum_congr rfl fun J' _ ↦ hR J', Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_smul, ← Finset.smul_sum]
  congr 1
  have hIu : ∀ s, (j.succAboveOrderEmb.trans I') s ≠ I' j := fun s hs ↦
    Fin.succAbove_ne j s (I'.injective hs)
  by_cases hu : I' j ∈ Set.range v
  · obtain ⟨t, ht⟩ := hu
    have hterm : ∀ (J' : Fin (r+1) ↪o Fin nT) (i : Fin (r+1)),
        (if I' j = v (J' i) then (1 : S) else 0) •
          rel345_04_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
        if J' i = t then rel345_04_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (I' j) (y (i.succAboveOrderEmb.trans J')) else 0 := by
      intro J' i
      by_cases hJ : J' i = t
      · rw [ite_eq_left hJ, ← ht, hJ, ite_eq_left rfl, one_smul]
      · rw [ite_eq_right hJ, ← ht, ite_eq_right (fun h ↦ hJ (v.injective h).symm), zero_smul]
    simp only [hterm]
    rw [rel345_04_sum_insert_remove t (fun K ↦ rel345_04_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K))]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hK : t ∈ Set.range K
    · obtain ⟨a, ha⟩ := hK
      rw [ite_eq_right (fun h ↦ h ⟨a, ha⟩), rel345_04_wedgeDet_eq_zero a (fun s hs ↦ hIu s (by
        rw [hs, Function.comp_apply, ha, ht])), zero_smul]
    · rw [ite_eq_left hK]
  · have hE0 := hE _ hu
    rw [hE0]
    simp only [LinearMap.zero_apply, smul_zero, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun J' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [ite_eq_right (fun h ↦ hu ⟨_, h.symm⟩), zero_smul]

end Rel345_04Pullback

section Rel345_04Jackson
open Masullo.ADII (qInt)

private theorem rel345_04_jackson_monomial {e : ℕ} (i : Fin e) (m : Fin e →₀ ℕ) (a : S) :
    ADII.jacksonPolynomial i (MvPolynomial.monomial m a) =
      qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) a :=
  Finsupp.lsum_single S (fun d : Fin e →₀ ℕ ↦
    qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m a

private theorem rel345_04_mapDomain_tsub_single {a b : ℕ} (v : Fin a ↪ Fin b) (t : Fin a)
    (m : Fin a →₀ ℕ) :
    m.mapDomain v - Finsupp.single (v t) 1 = (m - Finsupp.single t 1).mapDomain v := by
  ext x
  by_cases hx : x ∈ Set.range v
  · obtain ⟨s, rfl⟩ := hx
    rw [Finsupp.tsub_apply, Finsupp.mapDomain_apply_of_injective v.injective, Finsupp.mapDomain_apply_of_injective v.injective,
      Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp only [v.injective.eq_iff]
  · rw [Finsupp.tsub_apply, Finsupp.mapDomain_of_notMem_range _ _ hx,
      Finsupp.mapDomain_of_notMem_range _ _ hx, zero_tsub]

private theorem rel345_04_jackson_rename {a b : ℕ} (v : Fin a ↪ Fin b) (t : Fin a) (p : P[a]) :
    ADII.jacksonPolynomial (v t) (MvPolynomial.rename v p) =
      MvPolynomial.rename v (ADII.jacksonPolynomial t p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.rename_monomial, rel345_04_jackson_monomial, rel345_04_jackson_monomial, map_smul,
      MvPolynomial.rename_monomial, Finsupp.mapDomain_apply_of_injective v.injective, rel345_04_mapDomain_tsub_single]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

private theorem rel345_04_jackson_rename_eq_zero {a b : ℕ} (v : Fin a ↪ Fin b) (u : Fin b)
    (hu : u ∉ Set.range v) (p : P[a]) :
    ADII.jacksonPolynomial u (MvPolynomial.rename v p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.rename_monomial, rel345_04_jackson_monomial, Finsupp.mapDomain_of_notMem_range _ _ hu,
      ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty, zero_smul]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]

private theorem rel345_04_jd_apply {k : ℕ} {A : Type*} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (b : ℕ) (y : (Fin b ↪o Fin k) → A) (I : Fin (b+1) ↪o Fin k) :
    ADII.jacksonDifferential D b y I =
      ∑ j : Fin (b+1), (-1 : S) ^ (j : ℕ) • D (I j) (y (j.succAboveOrderEmb.trans I)) := by
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul S]
  push_cast
  rfl
end Rel345_04Jackson

section Rel345_04Lambda
open MvPolynomial TauCeti


private theorem rel345_04_map_lambda_of_adams {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [CharZero B] {L : PreLambdaStructure A} {M : PreLambdaStructure B}
    (f : A →+* B) (h : ∀ n, n ≠ 0 → ∀ x, f (L.adams n x) = M.adams n (f x))
    (n : ℕ) (x : A) : f (L.lambda n x) = M.lambda n (f x) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain rfl | hn := eq_or_ne n 0
    · rw [L.lambda_zero, M.lambda_zero, map_one]
    have he := h n hn x
    rw [L.adams_eq_sum, M.adams_eq_sum, map_add, map_sum, map_mul, map_mul, map_pow,
      map_neg, map_one, map_natCast] at he
    have hs :
        ∑ i ∈ Finset.Ico 1 n, f ((-1) ^ (i + 1) * L.lambda i x * L.adams (n - i) x) =
          ∑ i ∈ Finset.Ico 1 n, (-1) ^ (i + 1) * M.lambda i (f x) * M.adams (n - i) (f x) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin := (Finset.mem_Ico.mp hi).2
      rw [map_mul, map_mul, map_pow, map_neg, map_one, ih i hin, h _ (Nat.sub_ne_zero_of_lt hin)]
    rw [hs, add_right_inj] at he
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr hn)) he

private theorem rel345_04_rename_lambda {R₁ R₂ : Type*} [CommRing R₁] [Algebra S R₁]
    [CommRing R₂] [Algebra S R₂] (T : PolynomialPresentation R₁)
    (W : PolynomialPresentation R₂) (v : Fin T.vars → Fin W.vars) (n : ℕ) (x : P[T.vars]) :
    rename v (T.data.lambda.lambda n x) = W.data.lambda.lambda n (rename v x) := by
  apply rel345_04_map_lambda_of_adams (rename v).toRingHom _ n x
  intro k hk x
  let φ := (rename v (R := S)).toRingHom
  let ψ₁ := T.data.special.adamsRingHom hk
  let ψ₂ := W.data.special.adamsRingHom hk
  have hcomp : φ.comp ψ₁ = ψ₂.comp φ := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro z
        change φ (ψ₁ (z : P[T.vars])) = ψ₂ (φ (z : P[T.vars]))
        simp only [map_intCast]
      · simp only [φ, ψ₁, ψ₂, RingHom.comp_apply, T.data.special.coe_adamsRingHom,
          W.data.special.coe_adamsRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          ← MvPolynomial.algebraMap_eq, T.data.adams_q k hk, W.data.adams_q k hk, map_pow,
          AlgHom.commutes]
    · intro i
      simp only [φ, ψ₁, ψ₂, RingHom.comp_apply, T.data.special.coe_adamsRingHom,
        W.data.special.coe_adamsRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        (T.toric i).adams_eq_pow hk, rename_X, map_pow, (W.toric (v i)).adams_eq_pow hk]
  simpa only [φ, ψ₁, ψ₂, RingHom.comp_apply, T.data.special.coe_adamsRingHom,
    W.data.special.coe_adamsRingHom] using RingHom.congr_fun hcomp x


end Rel345_04Lambda

section Rel345_04Envelope
variable {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
  (T : PolynomialPresentation R) (U : PolynomialPresentation Q) (v : Fin T.vars → Fin U.vars)
local notation "LT" => Localization (scalarDenoms P[T.vars])
local notation "LU" => Localization (scalarDenoms P[U.vars])
local notation "ιT" => algebraMap P[T.vars] LT
local notation "ιU" => algebraMap P[U.vars] LU

/-- Renaming of variables on the localized polynomial rings. -/
private def rel345_04_loc : LT →+* LU :=
  IsLocalization.map (M := scalarDenoms P[T.vars]) (T := scalarDenoms P[U.vars]) LU
    (MvPolynomial.rename v (R := S)).toRingHom (fun _ hx ↦ sec3l_rename_mem v hx)

private theorem rel345_04_loc_alg (p : P[T.vars]) :
    rel345_04_loc T U v (ιT p) = ιU (MvPolynomial.rename v p) :=
  IsLocalization.map_eq (M := scalarDenoms P[T.vars]) (T := scalarDenoms P[U.vars])
    (fun _ hx ↦ sec3l_rename_mem v hx) p

private theorem rel345_04_loc_mk (p : P[T.vars]) (s : scalarDenoms P[T.vars]) :
    rel345_04_loc T U v (IsLocalization.mk' LT p s) =
      IsLocalization.mk' LU (MvPolynomial.rename v p)
        (⟨_, sec3l_rename_mem v s.property⟩ : scalarDenoms P[U.vars]) :=
  IsLocalization.map_mk' (M := scalarDenoms P[T.vars]) (T := scalarDenoms P[U.vars])
    (fun _ hx ↦ sec3l_rename_mem v hx) p s

private theorem rel345_04_rename_algebraMap (c : S) :
    MvPolynomial.rename v (algebraMap S P[T.vars] c) = algebraMap S P[U.vars] c :=
  (MvPolynomial.rename v (R := S)).commutes c

private theorem rel345_04_qInt_unit {n : ℕ} (hn : 0 < n) :
    IsUnit (ιU (algebraMap S P[U.vars] (Masullo.ADII.qInt n))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact IsLocalization.map_units (M := scalarDenoms P[U.vars]) LU
    ⟨_, Submonoid.subset_closure ⟨k, rfl⟩⟩

private theorem rel345_04_loc_power (x : P[T.vars]) (hx : x ∈ RingHom.ker T.data.ε.toRingHom)
    (hx' : MvPolynomial.rename v x ∈ RingHom.ker U.data.ε.toRingHom) (n : ℕ) :
    rel345_04_loc T U v (T.data.power n (ιT x)) =
      U.data.power n (ιU (MvPolynomial.rename v x)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [T.data.power_zero, U.data.power_zero, map_one]
    refine (rel345_04_qInt_unit U hn).mul_left_cancel ?_
    have e := congrArg (rel345_04_loc T U v) (T.data.power_rec x hx hn)
    rw [map_mul, rel345_04_loc_alg, rel345_04_rename_algebraMap, map_sum] at e
    rw [e, U.data.power_rec _ hx' hn]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_Icc.mp hj).1
    rw [map_mul, rel345_04_loc_alg, ih (n - j) (by omega), map_mul (MvPolynomial.rename v), map_pow,
      rel345_04_rename_algebraMap, rel345_04_rename_lambda T U v]

/-- The product of corrected powers attached to a finite family of exponents and equations. -/
private def rel345_04_prod (m : Multiset (ℕ × P[U.vars])) : LU :=
  (m.map fun z ↦ U.data.power z.1 (ιU z.2)).prod

/-- Products of corrected powers of the family `M` with total weight at least `w`. -/
private def rel345_04_fil (M : Multiset P[U.vars]) (w : ℕ) : Submodule P[U.vars] LU :=
  Submodule.span _ {y | ∃ m : Multiset (ℕ × P[U.vars]), m.map Prod.snd = M ∧
    w ≤ (m.map Prod.fst).sum ∧ y = rel345_04_prod U m}

private theorem rel345_04_fil_mul {M N : Multiset P[U.vars]} {a b : ℕ} {x y : LU}
    (hx : x ∈ rel345_04_fil U M a) (hy : y ∈ rel345_04_fil U N b) : x * y ∈ rel345_04_fil U (M + N) (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [rel345_04_fil, rel345_04_fil, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨m, hm, hma, rfl⟩, _, ⟨n, hn, hnb, rfl⟩, rfl⟩
  refine ⟨m + n, ?_, ?_, ?_⟩
  · rw [Multiset.map_add, hm, hn]
  · rw [Multiset.map_add, Multiset.sum_add]
    exact Nat.add_le_add hma hnb
  · simp only [rel345_04_prod, Multiset.map_add, Multiset.prod_add]

private theorem rel345_04_fil_mono {M N : Multiset P[U.vars]} (h : M ≤ N) (w : ℕ) :
    rel345_04_fil U M w ≤ rel345_04_fil U N w := by
  obtain ⟨K, rfl⟩ := Multiset.le_iff_exists_add.mp h
  refine Submodule.span_mono ?_
  rintro _ ⟨m, hm, hw, rfl⟩
  refine ⟨m + K.map fun x ↦ (0, x), ?_, ?_, ?_⟩
  · rw [Multiset.map_add, hm, Multiset.map_map]
    exact congrArg (M + ·) (Multiset.map_id' K)
  · rw [Multiset.map_add, Multiset.sum_add]
    exact hw.trans (Nat.le_add_right _ _)
  · simp only [rel345_04_prod, Multiset.map_add, Multiset.prod_add, Multiset.map_map,
      Function.comp_apply, U.data.power_zero, Multiset.map_const', Multiset.prod_replicate, one_pow,
      mul_one]

private theorem rel345_04_power_zero_arg (n : ℕ) : U.data.power n (ιU 0) = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [U.data.power_zero, ite_eq_left rfl]
  rw [ite_eq_right hn.ne']
  refine (rel345_04_qInt_unit U hn).mul_left_cancel ?_
  rw [U.data.power_rec 0 (zero_mem _) hn, mul_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj' := (Finset.mem_Icc.mp hj).1
  rw [U.data.lambda.lambda_apply_zero, ite_eq_right (by omega), mul_zero, map_zero, zero_mul]

private theorem rel345_04_power_sum (G : Multiset P[U.vars])
    (hG : ∀ x ∈ G, x ∈ RingHom.ker U.data.ε.toRingHom) (n : ℕ) :
    U.data.power n (ιU G.sum) ∈ rel345_04_fil U G n := by
  induction G using Multiset.induction_on generalizing n with
  | empty =>
    rw [Multiset.sum_zero, rel345_04_power_zero_arg]
    split_ifs with h
    · exact Submodule.subset_span ⟨0, rfl, by omega, rfl⟩
    · exact zero_mem _
  | cons a G ih =>
    have ha := hG a (Multiset.mem_cons_self a G)
    have hG' : ∀ x ∈ G, x ∈ RingHom.ker U.data.ε.toRingHom :=
      fun x hx ↦ hG x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons, U.data.power_add _ _ ha (multiset_sum_mem _ hG')]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    have h1 : U.data.power i (ιU a) ∈ rel345_04_fil U {a} i :=
      Submodule.subset_span ⟨{(i, a)}, rfl, le_rfl, by
        simp only [rel345_04_prod, Multiset.map_singleton, Multiset.prod_singleton]⟩
    have h2 := rel345_04_fil_mul U h1 (ih hG' (n - i))
    rwa [Nat.add_sub_cancel' (by omega), Multiset.singleton_add] at h2

private theorem rel345_04_prod_group (LL : Multiset (Multiset P[U.vars]))
    (hL : ∀ G ∈ LL, ∀ x ∈ G, x ∈ RingHom.ker U.data.ε.toRingHom)
    (m : Multiset (ℕ × P[U.vars])) (hm : m.map Prod.snd = LL.map Multiset.sum) :
    rel345_04_prod U m ∈ rel345_04_fil U LL.join (m.map Prod.fst).sum := by
  induction LL using Multiset.induction_on generalizing m with
  | empty =>
    rw [Multiset.map_zero, Multiset.map_eq_zero] at hm
    subst hm
    exact Submodule.subset_span ⟨0, rfl, le_rfl, rfl⟩
  | cons G LL ih =>
    rw [Multiset.map_cons] at hm
    obtain ⟨⟨k, x⟩, hz, hzx, hrest⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hm
    have hcons := Multiset.cons_erase hz
    have h1 := rel345_04_power_sum U G (hL G (Multiset.mem_cons_self _ _)) k
    have h2 := ih (fun G' h' ↦ hL G' (Multiset.mem_cons_of_mem h')) _ hrest
    have h3 := rel345_04_fil_mul U h1 h2
    have hx : x = G.sum := hzx
    subst hx
    have he : rel345_04_prod U m = U.data.power k (ιU G.sum) * rel345_04_prod U (m.erase (k, G.sum)) := by
      conv_lhs => rw [← hcons]
      rw [rel345_04_prod, Multiset.map_cons, Multiset.prod_cons]
      rfl
    have hw : (m.map Prod.fst).sum = k + ((m.erase (k, G.sum)).map Prod.fst).sum := by
      conv_lhs => rw [← hcons]
      rw [Multiset.map_cons, Multiset.sum_cons]
    rw [Multiset.join_cons, he, hw]
    exact h3

private theorem rel345_04_list_lift (L : List P[U.vars]) (m : Multiset (ℕ × P[U.vars]))
    (hm : m.map Prod.snd = (L : Multiset P[U.vars])) :
    ∃ l : List (ℕ × P[U.vars]), (l : Multiset (ℕ × P[U.vars])) = m ∧ l.map Prod.snd = L := by
  induction L generalizing m with
  | nil =>
    rw [Multiset.coe_nil, Multiset.map_eq_zero] at hm
    exact ⟨[], hm.symm, rfl⟩
  | cons a L ih =>
    rw [← Multiset.cons_coe] at hm
    obtain ⟨z, hz, hza, hrest⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hm
    obtain ⟨l, hl, hl'⟩ := ih _ hrest
    refine ⟨z :: l, ?_, ?_⟩
    · rw [← Multiset.cons_coe, hl, Multiset.cons_erase hz]
    · rw [List.map_cons, hza, hl']

private theorem rel345_04_fil_tail (w : ℕ) :
    rel345_04_fil U (List.ofFn U.data.equation : Multiset P[U.vars]) w ≤
      (U.data.tail w).map U.data.mixedSpan.subtype := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, hw, rfl⟩
  obtain ⟨l, rfl, hl⟩ := rel345_04_list_lift U _ m hm
  have hlen : l.length = U.data.arity := by
    have := congrArg List.length hl
    rwa [List.length_map, List.length_ofFn] at this
  have hlf : l = List.ofFn fun i ↦ ((l.get (Fin.cast hlen.symm i)).1, U.data.equation i) := by
    refine List.ext_get (hlen.trans List.length_ofFn.symm) fun k h1 h2 ↦ ?_
    rw [List.get_ofFn]
    refine Prod.ext rfl ?_
    have h3 : (l.map Prod.snd)[k]'(by rwa [List.length_map]) =
        (List.ofFn U.data.equation)[k]'(by rw [List.length_ofFn]; omega) := by
      simp only [hl]
    rw [List.getElem_map, List.getElem_ofFn] at h3
    exact h3
  set ν : Fin U.data.arity → ℕ := fun i ↦ (l.get (Fin.cast hlen.symm i)).1
  refine ⟨U.data.generator ν, Submodule.subset_span ⟨ν, ?_, rfl⟩, ?_⟩
  · have : (Multiset.map Prod.fst (l : Multiset (ℕ × P[U.vars]))).sum = ∑ i, ν i := by
      rw [Multiset.map_coe, Multiset.sum_coe, hlf, List.map_ofFn, List.sum_ofFn]
      rfl
    exact hw.trans_eq this
  · rw [rel345_04_prod, Multiset.map_coe, Multiset.prod_coe, hlf, List.map_ofFn, List.prod_ofFn]
    rfl

/-- Each renamed source equation is a sum of target equations, and different source
equations use different entries of the target list. -/
private def rel345_04_Grouped : Prop :=
  ∃ LL : Multiset (Multiset P[U.vars]), LL.map Multiset.sum =
    ((List.ofFn T.data.equation).map (MvPolynomial.rename v) : List P[U.vars]) ∧
    LL.join ≤ (List.ofFn U.data.equation : Multiset P[U.vars])

variable {T U v}

private theorem rel345_04_eq_mem_ker {x : P[U.vars]} (hx : x ∈ List.ofFn U.data.equation) :
    x ∈ RingHom.ker U.data.ε.toRingHom := by
  rw [← U.data.generates]
  exact Ideal.subset_span (List.mem_ofFn.mp hx)

private theorem rel345_04_loc_mixed (H : rel345_04_Grouped T U v) (ν : Fin T.data.arity → ℕ) :
    rel345_04_loc T U v (T.data.mixed ν) ∈
      (U.data.tail (∑ i, ν i)).map U.data.mixedSpan.subtype := by
  obtain ⟨LL, hsum, hle⟩ := H
  have hker : ∀ G ∈ LL, ∀ x ∈ G, x ∈ RingHom.ker U.data.ε.toRingHom := fun G hG x hx ↦
    rel345_04_eq_mem_ker (Multiset.mem_coe.mp (Multiset.mem_of_le hle (Multiset.mem_join.mpr ⟨G, hG, hx⟩)))
  let m : Multiset (ℕ × P[U.vars]) :=
    (List.ofFn fun i ↦ (ν i, MvPolynomial.rename v (T.data.equation i)) : List (ℕ × P[U.vars]))
  have hm : m.map Prod.snd = LL.map Multiset.sum := by
    rw [hsum, Multiset.map_coe, List.map_ofFn, List.map_ofFn]
    rfl
  have hw : (m.map Prod.fst).sum = ∑ i, ν i := by
    rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  have h := rel345_04_fil_tail U _ (rel345_04_fil_mono U hle _ (rel345_04_prod_group U LL hker m hm))
  rw [hw] at h
  have he : rel345_04_loc T U v (T.data.mixed ν) = rel345_04_prod U m := by
    rw [Presentation.mixed, map_prod, rel345_04_prod, Multiset.map_coe, Multiset.prod_coe,
      List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine rel345_04_loc_power T U v _ (rel345_04_eq_mem_ker (List.mem_ofFn.mpr ⟨i, rfl⟩)) ?_ _
    have hi : MvPolynomial.rename v (T.data.equation i) ∈ LL.map Multiset.sum := by
      rw [hsum]
      exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩)
    obtain ⟨G, hG, hGs⟩ := Multiset.mem_map.mp hi
    rw [← hGs]
    exact multiset_sum_mem _ (hker G hG)
  rwa [he]

private theorem rel345_04_loc_smul (p : P[T.vars]) (z : LT) :
    rel345_04_loc T U v (p • z) = MvPolynomial.rename v p • rel345_04_loc T U v z := by
  rw [Algebra.smul_def, map_mul, rel345_04_loc_alg, Algebra.smul_def]

private theorem rel345_04_loc_mem (H : rel345_04_Grouped T U v) (z : T.data.mixedSpan) :
    rel345_04_loc T U v z.val ∈ U.data.mixedSpan := by
  obtain ⟨z, hz⟩ := z
  dsimp only
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ν, rfl⟩ := hx
    obtain ⟨y, -, hy⟩ := rel345_04_loc_mixed H ν
    exact hy ▸ y.property
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul p x _ hx => rw [rel345_04_loc_smul]; exact Submodule.smul_mem _ _ hx

/-- Renaming on the algebraic mixed spans. -/
private def rel345_04_span (H : rel345_04_Grouped T U v) :
    T.data.mixedSpan →ₛₗ[(MvPolynomial.rename v (R := S)).toRingHom] U.data.mixedSpan where
  toFun z := ⟨rel345_04_loc T U v z.val, rel345_04_loc_mem H z⟩
  map_add' x y := Subtype.ext (map_add (rel345_04_loc T U v) x.val y.val)
  map_smul' p x := Subtype.ext (rel345_04_loc_smul p x.val)

private theorem rel345_04_span_val (H : rel345_04_Grouped T U v) (z : T.data.mixedSpan) :
    (rel345_04_span H z).val = rel345_04_loc T U v z.val := rfl

private theorem rel345_04_span_tail (H : rel345_04_Grouped T U v) (N : ℕ) :
    T.data.tail N ≤ (U.data.tail N).comap (rel345_04_span H) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ν, hν, rfl⟩
  obtain ⟨y, hy, hyz⟩ := rel345_04_loc_mixed H ν
  have he : rel345_04_span H (T.data.generator ν) = y := Subtype.ext hyz.symm
  have ht : U.data.tail (∑ i, ν i) ≤ U.data.tail N :=
    Submodule.span_mono (Set.image_mono fun ν' (h : ∑ i, ν i ≤ ∑ i, ν' i) ↦ show N ≤ _ from le_trans hν h)
  exact Submodule.mem_comap.mpr (he ▸ ht hy)

private theorem rel345_04_span_level (H : rel345_04_Grouped T U v) (m N : ℕ) :
    T.data.level m N ≤ (U.data.level m N).comap (rel345_04_span H) := by
  have hc (c : S) (x : T.data.mixedSpan) : rel345_04_span H (algebraMap S P[T.vars] c • x) =
      algebraMap S P[U.vars] c • rel345_04_span H x := by
    rw [LinearMap.map_smulₛₗ]
    exact congrArg (· • rel345_04_span H x) (rel345_04_rename_algebraMap T U v c)
  refine sup_le ?_ ?_
  · intro x hx
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    refine Submodule.mem_comap.mpr (Submodule.mem_sup_left ?_)
    rw [← map_pow (algebraMap S P[T.vars]), hc, map_pow (algebraMap S P[U.vars])]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    refine Submodule.mem_comap.mpr (Submodule.mem_sup_right ?_)
    rw [hc]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (rel345_04_span_tail H N hy)

/-- Renaming on the two-precision completion. -/
private def rel345_04_coeff (H : rel345_04_Grouped T U v) :
    T.data.completedModule →ₗ[S] U.data.completedModule where
  toFun x := ⟨fun n ↦ Submodule.mapQ _ _ (rel345_04_span H) (rel345_04_span_level H (n+1) (n+1)) (x.val n), by
    intro n
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (x.val (n+1))
    have hx : Submodule.factor (T.data.level_anti (Nat.succ_le_succ (Nat.le_succ n))
        (Nat.succ_le_succ (Nat.le_succ n))) (x.val (n+1)) = x.val n := x.2 n
    dsimp only
    rw [← hx, ← hz]
    rfl⟩
  map_add' x y := Subtype.ext (funext fun n ↦ map_add _ (x.val n) (y.val n))
  map_smul' c x := by
    refine Subtype.ext (funext fun n ↦ ?_)
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (x.val n)
    change Submodule.mapQ _ _ (rel345_04_span H) (rel345_04_span_level H (n+1) (n+1)) (c • x.val n) =
      c • Submodule.mapQ _ _ (rel345_04_span H) (rel345_04_span_level H (n+1) (n+1)) (x.val n)
    rw [← algebraMap_smul P[T.vars] c (x.val n), LinearMap.map_smulₛₗ,
      ← algebraMap_smul P[U.vars] c]
    exact congrArg (· • _) (rel345_04_rename_algebraMap T U v c)

private theorem rel345_04_coeff_cont (H : rel345_04_Grouped T U v) (n : ℕ) (x : T.data.completedModule)
    (hx : x.val n = 0) : (rel345_04_coeff H x).val n = 0 := by
  change Submodule.mapQ _ _ (rel345_04_span H) (rel345_04_span_level H (n+1) (n+1)) (x.val n) = 0
  rw [hx, map_zero]

private theorem rel345_04_coeff_of (H : rel345_04_Grouped T U v) (z : T.data.mixedSpan) :
    rel345_04_coeff H (T.data.toCompleted z) = U.data.toCompleted (rel345_04_span H z) := rfl

private theorem rel345_04_coeff_poly (H : rel345_04_Grouped T U v) (p : P[T.vars]) :
    rel345_04_coeff H (T.coeff p) = U.coeff (MvPolynomial.rename v p) := by
  rw [PolynomialPresentation.coeff, PolynomialPresentation.coeff, rel345_04_coeff_of]
  refine congrArg U.data.toCompleted (Subtype.ext ?_)
  change rel345_04_loc T U v (p • T.data.mixed fun _ ↦ 0) =
    MvPolynomial.rename v p • U.data.mixed fun _ ↦ 0
  rw [rel345_04_loc_smul, T.data.mixed_zero, U.data.mixed_zero, map_one]

private theorem rel345_04_coeff_ext (F G : T.data.completedModule →ₗ[S] U.data.completedModule)
    (hF : ∀ n, ∃ k, ∀ x, x.val k = 0 → (F x).val n = 0)
    (hG : ∀ n, ∃ k, ∀ x, x.val k = 0 → (G x).val n = 0)
    (h : ∀ z, F (T.data.toCompleted z) = G (T.data.toCompleted z)) : F = G := by
  refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨a, ha⟩ := hF n
  obtain ⟨b, hb⟩ := hG n
  obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ (x.val (max a b))
  have hd' : (x - T.data.toCompleted d).val (max a b) = 0 := sub_eq_zero.mpr hd.symm
  have e1 := ha _ (sec3l_val_eq_zero_of_le T _ (le_max_left a b) hd')
  have e2 := hb _ (sec3l_val_eq_zero_of_le T _ (le_max_right a b) hd')
  rw [map_sub] at e1 e2
  have e1' : (F x).val n = (F (T.data.toCompleted d)).val n := sub_eq_zero.mp e1
  have e2' : (G x).val n = (G (T.data.toCompleted d)).val n := sub_eq_zero.mp e2
  rw [e1', e2', h]

private theorem rel345_04_coeff_partial (H : rel345_04_Grouped T U v) (hv : Function.Injective v)
    (t : Fin T.vars) : rel345_04_coeff H ∘ₗ T.partialOp t = U.partialOp (v t) ∘ₗ rel345_04_coeff H := by
  obtain ⟨hT, hTc⟩ := T.partialOp_spec t
  obtain ⟨hU, hUc⟩ := U.partialOp_spec (v t)
  refine rel345_04_coeff_ext _ _ (fun n ↦ ?_) (fun n ↦ ?_) fun z ↦ ?_
  · obtain ⟨k, hk⟩ := hTc n
    exact ⟨k, fun x hx ↦ rel345_04_coeff_cont H n _ (hk x hx)⟩
  · obtain ⟨k, hk⟩ := hUc n
    exact ⟨k, fun x hx ↦ hk _ (rel345_04_coeff_cont H k x hx)⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hT, rel345_04_coeff_of, rel345_04_coeff_of, hU]
    refine congrArg U.data.toCompleted (Subtype.ext ?_)
    change rel345_04_loc T U v (localPartial t z.val) = localPartial (v t) (rel345_04_loc T U v z.val)
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.mk'_surjective (scalarDenoms P[T.vars]) z.val
    rw [← hps]
    dsimp only
    rw [rel345_04_loc_mk, localPartial_fraction, localPartial_fraction, rel345_04_loc_mk]
    exact congrArg (fun x ↦ IsLocalization.mk' LU x _) (rel345_04_jackson_rename ⟨v, hv⟩ t p).symm

private theorem rel345_04_partial_coeff_zero (H : rel345_04_Grouped T U v) (hv : Function.Injective v)
    (u : Fin U.vars) (hu : u ∉ Set.range v) : U.partialOp u ∘ₗ rel345_04_coeff H = 0 := by
  obtain ⟨hU, hUc⟩ := U.partialOp_spec u
  refine rel345_04_coeff_ext _ _ (fun n ↦ ?_) (fun n ↦ ⟨0, fun x _ ↦ rfl⟩) fun z ↦ ?_
  · obtain ⟨k, hk⟩ := hUc n
    exact ⟨k, fun x hx ↦ hk _ (rel345_04_coeff_cont H k x hx)⟩
  · rw [LinearMap.comp_apply, rel345_04_coeff_of, hU, LinearMap.zero_apply, ← map_zero U.data.toCompleted]
    refine congrArg U.data.toCompleted (Subtype.ext ?_)
    change localPartial u (rel345_04_loc T U v z.val) = 0
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.mk'_surjective (scalarDenoms P[T.vars]) z.val
    rw [← hps]
    dsimp only
    rw [rel345_04_loc_mk, localPartial_fraction]
    exact (congrArg (fun x ↦ IsLocalization.mk' LU x _)
      (rel345_04_jackson_rename_eq_zero ⟨v, hv⟩ u hu p)).trans (IsLocalization.mk'_zero _)

/-- The induced map on forms in degree `r`. -/
private def rel345_04_form (H : rel345_04_Grouped T U v) (r : ℕ) :
    ((Fin r ↪o Fin T.vars) → T.data.completedModule) →ₗ[S]
      ((Fin r ↪o Fin U.vars) → U.data.completedModule) :=
  LinearMap.pi fun I ↦ ∑ K : Fin r ↪o Fin T.vars,
    rel345_04_wedgeDet I (v ∘ K) • (rel345_04_coeff H ∘ₗ LinearMap.proj K)

private theorem rel345_04_form_apply (H : rel345_04_Grouped T U v) (r : ℕ)
    (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) (I : Fin r ↪o Fin U.vars) :
    rel345_04_form H r y I = ∑ K : Fin r ↪o Fin T.vars, rel345_04_wedgeDet I (v ∘ K) • rel345_04_coeff H (y K) := by
  simp only [rel345_04_form, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem rel345_04_form_comm (H : rel345_04_Grouped T U v) (hv : Function.Injective v) (r : ℕ)
    (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) :
    ADII.jacksonDifferential U.partialOp r (rel345_04_form H r y) =
      rel345_04_form H (r+1) (ADII.jacksonDifferential T.partialOp r y) := by
  funext I'
  rw [rel345_04_jd_apply, rel345_04_form_apply]
  simp only [rel345_04_form_apply, rel345_04_jd_apply, map_sum, map_smul]
  have hΦ (t : Fin T.vars) (x : T.data.completedModule) :
      rel345_04_coeff H (T.partialOp t x) = (U.partialOp (v t) ∘ₗ rel345_04_coeff H) x := by
    rw [← rel345_04_coeff_partial H hv]
    rfl
  simp only [hΦ]
  exact rel345_04_pullback_comm_core ⟨v, hv⟩ (fun u ↦ U.partialOp u ∘ₗ rel345_04_coeff H)
    (rel345_04_partial_coeff_zero H hv) y I'

private theorem rel345_04_complex_d {R : Type*} [CommRing R] [Algebra S R]
    (W : PolynomialPresentation R) (r : ℕ) :
    W.complex.d r (r+1) = ModuleCat.ofHom (ADII.jacksonDifferential W.partialOp r) := by
  simp only [PolynomialPresentation.complex, ADII.jacksonComplex, CochainComplex.of_d]

/-- Existence of the strict inclusion for a grouped family of equations. -/
private theorem rel345_04_exists_inclusion (H : rel345_04_Grouped T U v) (hv : Function.Injective v) :
    ∃ f : T.complex ⟶ U.complex, T.IsInclusion U v f ∧
      ∀ r (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) (I : Fin r ↪o Fin U.vars),
        f.f r y I = ∑ K : Fin r ↪o Fin T.vars, rel345_04_wedgeDet I (v ∘ K) • rel345_04_coeff H (y K) := by
  let f : T.complex ⟶ U.complex := CochainComplex.ofHom
    (fun r ↦ ModuleCat.ofHom (rel345_04_form H r)) (fun r ↦ by
      rw [rel345_04_complex_d, rel345_04_complex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun y ↦ (rel345_04_form_comm H hv r y).symm))
  have hf (r : ℕ) (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) (I : Fin r ↪o Fin U.vars) :
      f.f r y I = ∑ K : Fin r ↪o Fin T.vars, rel345_04_wedgeDet I (v ∘ K) • rel345_04_coeff H (y K) := rel345_04_form_apply H r y I
  refine ⟨f, ?_, hf⟩
  unfold PolynomialPresentation.IsInclusion
  refine ⟨hv, fun r k ↦ ⟨k, fun x hx I ↦ ?_⟩, fun z p s hz ↦ ⟨rel345_04_span H z, ?_, fun r J I ↦ ?_⟩⟩
  · refine (congrArg (fun t : U.data.completedModule ↦ t.val k) (hf r x I)).trans ?_
    have h0 (K : Fin r ↪o Fin T.vars) : (rel345_04_coeff H (x K)).val k = 0 :=
      rel345_04_coeff_cont H k _ (hx K)
    have hs : ∀ s : Finset (Fin r ↪o Fin T.vars),
        (∑ K ∈ s, rel345_04_wedgeDet I (v ∘ K) • rel345_04_coeff H (x K)).val k = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine (congrArg₂ (· + ·) ?_ ih).trans (add_zero _)
        exact (congrArg (rel345_04_wedgeDet I (v ∘ a) • ·) (h0 a)).trans (smul_zero _)
    exact hs _
  · rw [rel345_04_span_val, hz, rel345_04_loc_mk]
    exact IsLocalization.mk'_spec' LU (MvPolynomial.rename v p)
      (⟨_, sec3l_rename_mem v s.property⟩ : scalarDenoms P[U.vars])
  · refine (hf r _ I).trans ?_
    refine (Finset.sum_eq_single_of_mem J (Finset.mem_univ _) fun K _ hK ↦ ?_).trans ?_
    · rw [ite_eq_right hK, map_zero, smul_zero]
    · rw [ite_eq_left rfl]
      rfl

end Rel345_04Envelope

section FaceComparison

private theorem grouped_comparison {R Q : Type} [CommRing R] [Algebra S R]
    [CommRing Q] [Algebra S Q] {T : PolynomialPresentation R} {U : PolynomialPresentation Q}
    {v : Fin T.vars → Fin U.vars} (H : rel345_04_Grouped T U v)
    (hT : T.data.RegularEquations) (hU : U.data.RegularEquations)
    (e : R ≃ₐ[S] Q) (he : ∀ p, U.data.ε (MvPolynomial.rename v p) = e (T.data.ε p))
    (f : T.complex ⟶ U.complex) (hf : T.IsInclusion U v f) :
    (∀ r, Function.Injective (f.f r)) ∧ QuasiIso f := by
  obtain ⟨g, hg, hentry⟩ := rel345_04_exists_inclusion H hf.1
  rw [sec3l_isInclusion_unique T U v f g hf hg]
  refine FaceReduction.comparison T U ⟨v, hf.1⟩ hT hU e he (rel345_04_coeff H)
    (rel345_04_coeff_cont H) (rel345_04_coeff_poly H) ?_ g hentry
  intro x i hi
  exact LinearMap.congr_fun (rel345_04_partial_coeff_zero H hf.1 i hi) x

end FaceComparison

section Rel345_04Grouping
variable {P : Type*} [AddCommGroup P]

/-- The entries of `M` are sums of disjoint groups of entries of `N`. -/
private def rel345_04_Grp (M N : Multiset P) : Prop :=
  ∃ LL : Multiset (Multiset P), LL.map Multiset.sum = M ∧ LL.join ≤ N

private theorem rel345_04_Grp.of_le {M N : Multiset P} (h : M ≤ N) : rel345_04_Grp M N := by
  refine ⟨M.map fun x ↦ {x}, ?_, ?_⟩
  · rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun x _ ↦ Multiset.sum_singleton x).trans (Multiset.map_id' M)
  · exact (Multiset.sum_map_singleton M).le.trans h

private theorem rel345_04_Grp.add {M N M' N' : Multiset P} (h : rel345_04_Grp M N) (h' : rel345_04_Grp M' N') :
    rel345_04_Grp (M + M') (N + N') := by
  obtain ⟨L, rfl, h2⟩ := h
  obtain ⟨L', rfl, h2'⟩ := h'
  refine ⟨L + L', Multiset.map_add _ _ _, ?_⟩
  rw [Multiset.join_add]
  exact add_le_add h2 h2'

private theorem rel345_04_Grp_congr {L L' M M' : List P} (h : L = L') (h' : M = M')
    (H : rel345_04_Grp (L' : Multiset P) (M' : Multiset P)) :
    rel345_04_Grp (L : Multiset P) (M : Multiset P) := h ▸ h' ▸ H

private theorem rel345_04_Grp_append {L L' M M' : List P}
    (H : rel345_04_Grp (L : Multiset P) (M : Multiset P))
    (H' : rel345_04_Grp (L' : Multiset P) (M' : Multiset P)) :
    rel345_04_Grp ((L ++ L' : List P) : Multiset P) ((M ++ M' : List P) : Multiset P) := by
  rw [← Multiset.coe_add, ← Multiset.coe_add]
  exact H.add H'

private theorem rel345_04_addCases_comp {X Y : Type*} {a b : ℕ} (F : X → Y) (l : Fin a → X)
    (r : Fin b → X) (l' : Fin a → Y) (r' : Fin b → Y) (hl : ∀ t, F (l t) = l' t)
    (hr : ∀ t, F (r t) = r' t) (t : Fin (a + b)) :
    F (Fin.addCases l r t) = Fin.addCases l' r' t := by
  refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) t
  · rw [Fin.addCases_left, Fin.addCases_left, hl]
  · rw [Fin.addCases_right, Fin.addCases_right, hr]

variable {α : Type*} {d : ℕ} (D : α → Fin d → P)

/-- Consecutive differences along a list. -/
private def rel345_04_diffs (l : List α) : List P :=
  (l.zipWith (fun i j ↦ List.ofFn fun k ↦ D j k - D i k) l.tail).flatten

private theorem rel345_04_diffs_cons (a b : α) (l : List α) :
    (rel345_04_diffs D (a :: b :: l) : Multiset P) =
      Finset.univ.val.map (fun k ↦ D b k - D a k) + (rel345_04_diffs D (b :: l) : Multiset P) := by
  rw [Fin.univ_val_map, Multiset.coe_add]
  rfl

private theorem rel345_04_diffs_keep (c : α) (l l' : List α)
    (IH : ∀ c' l₃, l = c' :: l₃ → ∃ (g : Fin d → Multiset P) (LL : Multiset (Multiset P)),
      (∀ k, (g k).sum = D c' k - D c k) ∧ LL.map Multiset.sum = (rel345_04_diffs D (c' :: l₃) : Multiset P) ∧
      (∑ k, g k) + LL.join ≤ (rel345_04_diffs D (c :: l') : Multiset P)) :
    rel345_04_Grp (rel345_04_diffs D (c :: l) : Multiset P) (rel345_04_diffs D (c :: l') : Multiset P) := by
  cases l with
  | nil => exact .of_le (Multiset.zero_le _)
  | cons c' l₃ =>
    obtain ⟨g, LL, hg, hLL, hle⟩ := IH c' l₃ rfl
    refine ⟨Finset.univ.val.map g + LL, ?_, ?_⟩
    · rw [Multiset.map_add, hLL, rel345_04_diffs_cons, Multiset.map_map]
      exact congrArg (· + _) (Multiset.map_congr rfl fun k _ ↦ hg k)
    · rw [Multiset.join_add]
      exact hle

private theorem rel345_04_diffs_path (l' : List α) : ∀ (b c : α) (l : List α), (c :: l).Sublist l' →
    ∃ (g : Fin d → Multiset P) (LL : Multiset (Multiset P)),
      (∀ k, (g k).sum = D c k - D b k) ∧ LL.map Multiset.sum = (rel345_04_diffs D (c :: l) : Multiset P) ∧
      (∑ k, g k) + LL.join ≤ (rel345_04_diffs D (b :: l') : Multiset P) := by
  induction l' with
  | nil => exact fun b c l h ↦ absurd h (by simp)
  | cons x l' ih =>
    intro b c l h
    rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, h⟩
    · obtain ⟨g, LL, hg, hLL, hle⟩ := ih x c l h
      refine ⟨fun k ↦ (D x k - D b k) ::ₘ g k, LL, fun k ↦ ?_, hLL, ?_⟩
      · rw [Multiset.sum_cons, hg]
        abel
      · rw [rel345_04_diffs_cons]
        have : ∑ k, (D x k - D b k) ::ₘ g k =
            Finset.univ.val.map (fun k ↦ D x k - D b k) + ∑ k, g k := by
          simp only [← Multiset.singleton_add, Finset.sum_add_distrib]
          exact congrArg (· + _) (Multiset.sum_map_singleton (Finset.univ.val.map fun k ↦ D x k - D b k) ▸
            congrArg Multiset.sum (Multiset.map_map _ _ _).symm)
        rw [this, add_assoc]
        exact add_le_add le_rfl hle
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      obtain ⟨LL, hLL, hle⟩ := rel345_04_diffs_keep D c l l' fun c' l₃ he ↦ ih c c' l₃ (he ▸ h)
      refine ⟨fun k ↦ {D c k - D b k}, LL, fun k ↦ Multiset.sum_singleton _, hLL, ?_⟩
      rw [rel345_04_diffs_cons]
      refine add_le_add (le_of_eq ?_) hle
      exact (congrArg Multiset.sum (Multiset.map_map _ _ _).symm).trans
        (Multiset.sum_map_singleton (Finset.univ.val.map fun k ↦ D c k - D b k))

private theorem rel345_04_diffs_grp {l l' : List α} (h : l.Sublist l') :
    rel345_04_Grp (rel345_04_diffs D l : Multiset P) (rel345_04_diffs D l' : Multiset P) := by
  cases l with
  | nil => exact .of_le (Multiset.zero_le _)
  | cons c l =>
    cases l' with
    | nil => exact absurd h (by simp)
    | cons x l' =>
      rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, h⟩
      · obtain ⟨g, LL, -, hLL, hle⟩ := rel345_04_diffs_path D l' x c l h
        exact ⟨LL, hLL, (Multiset.le_add_left _ _).trans hle⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
        exact rel345_04_diffs_keep D c l l' fun c' l₃ he ↦ rel345_04_diffs_path D l' c c' l₃ (he ▸ h)

private theorem rel345_04_flatMap_sublist {β : Type*} {l l' : List α} (h : l.Sublist l')
    {f g : α → List β} (hfg : ∀ a, (f a).Sublist (g a)) : (l.flatMap f).Sublist (l'.flatMap g) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons a _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (hfg a).append ih

private theorem rel345_04_map_sort_sublist {α β : Type*} [LinearOrder α] [LinearOrder β] (s : Finset α)
    (t : Finset β) (e : α → β) (he : StrictMono e) (hst : ∀ a ∈ s, e a ∈ t) :
    ((s.sort (· ≤ ·)).map e).Sublist (t.sort (· ≤ ·)) := by
  have hm : (s.map ⟨e, he.injective⟩).sort (· ≤ ·) = (s.sort (· ≤ ·)).map e :=
    (Finset.map_sort ⟨e, he.injective⟩ s (· ≤ ·) (· ≤ ·) fun a _ b _ ↦ he.le_iff_le.symm).symm
  rw [← hm]
  refine List.sublist_of_subperm_of_pairwise (r := (· ≤ ·)) ?_
    (Finset.pairwise_sort _ _) (Finset.pairwise_sort _ _)
  refine (Finset.sort_nodup _ _).subperm fun x hx ↦ ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ((Finset.mem_sort _).mp hx)
  exact (Finset.mem_sort _).mpr (hst a ha)

end Rel345_04Grouping

section FaceDvd
open Masullo.ADII (qInt h)

private theorem face_h_dvd_qInt (k : ℕ) : h ∣ qInt k - (k : S) := by
  rw [Masullo.ADII.qInt_eq_sum]
  have : ((k : ℕ) : S) = ∑ i ∈ Finset.range k, (1 : S) := by simp
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have := sub_dvd_pow_sub_pow (Polynomial.X : S) 1 i
  rwa [one_pow] at this

private theorem face_h_dvd_d (N : ℕ) : h ∣ Masullo.ADII.d N - (N.factorial : S) := by
  induction N with
  | zero => simp [Masullo.ADII.d_eq_prod]
  | succ N ih =>
    have hd : Masullo.ADII.d (N+1) = Masullo.ADII.d N * qInt (N+1) := by
      rw [Masullo.ADII.d_eq_prod, Masullo.ADII.d_eq_prod, Finset.prod_range_succ]
    have e : Masullo.ADII.d (N+1) - ((N+1).factorial : S) =
        (Masullo.ADII.d N - N.factorial) * qInt (N+1) +
          N.factorial * (qInt (N+1) - ((N+1 : ℕ) : S)) := by
      rw [hd, Nat.factorial_succ]; push_cast; ring
    rw [e]
    exact (ih.mul_right _).add ((face_h_dvd_qInt (N+1)).mul_left _)

end FaceDvd

section FaceColon
open Masullo.ADII (qInt h)
open scoped Pointwise
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R] (U : Presentation A R)
local notation "L" => Localization (scalarDenoms A)
local notation "ι" => algebraMap A L
local notation "hA" => algebraMap S A h

private theorem face_mixed_update (ν : Fin U.arity → ℕ) (j : Fin U.arity) (t : ℕ) :
    U.mixed (Function.update ν j t) = U.power t (ι (U.equation j)) *
      ∏ i ∈ Finset.univ.erase j, U.power (ν i) (ι (U.equation i)) := by
  rw [Presentation.mixed, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem face_one_step (ν : Fin U.arity → ℕ) (j : Fin U.arity) :
    ∃ y : U.mixedSpan, U.equation j • U.generator ν -
      ((ν j + 1 : ℕ) : A) • U.generator (Function.update ν j (ν j + 1)) = hA • y := by
  set f := U.equation j
  set k := ν j + 1
  have hf : f ∈ RingHom.ker U.ε.toRingHom := U.generates ▸ Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨e, he⟩ := face_h_dvd_qInt k
  refine ⟨algebraMap S A e • U.generator (Function.update ν j k) -
    ∑ i ∈ Finset.Ioc 1 k, (hA ^ (i - 2) * U.lambda.lambda i f) •
      U.generator (Function.update ν j (k - i)), ?_⟩
  apply Subtype.ext
  simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sum, Algebra.smul_def]
  change ι f * U.mixed ν - _ * U.mixed (Function.update ν j k) = _ *
    (_ * U.mixed (Function.update ν j k) - ∑ i ∈ Finset.Ioc 1 k, _ * U.mixed _)
  have hrec := U.power_rec f hf (Nat.succ_pos (ν j))
  rw [Finset.Icc_eq_cons_Ioc (Nat.succ_pos (ν j)), Finset.sum_cons] at hrec
  have hsum : ∑ i ∈ Finset.Ioc 1 k, ι (hA ^ (i - 1) * U.lambda.lambda i f) * U.power (k - i) (ι f) =
      ι hA * ∑ i ∈ Finset.Ioc 1 k, ι (hA ^ (i - 2) * U.lambda.lambda i f) * U.power (k - i) (ι f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have : i - 1 = (i - 2) + 1 := by have := (Finset.mem_Ioc.mp hi).1; omega
    rw [this, pow_succ', map_mul, map_mul, map_mul]; ring
  rw [hsum, pow_zero, one_mul, U.lambda.lambda_one, Nat.succ_sub_one] at hrec
  change ι (algebraMap S A (qInt k)) * U.power k (ι f) = ι f * U.power (ν j) (ι f) + _ at hrec
  have hν : ν = Function.update ν j (ν j) := (Function.update_eq_self j ν).symm
  have hmν : U.mixed ν = U.power (ν j) (ι f) *
      ∏ i ∈ Finset.univ.erase j, U.power (ν i) (ι (U.equation i)) := by
    conv_lhs => rw [hν]
    exact face_mixed_update U ν j (ν j)
  have hq : ι (algebraMap S A (qInt k)) - ι ((k : ℕ) : A) = ι hA * ι (algebraMap S A e) := by
    rw [← map_mul, ← map_mul, ← map_natCast (algebraMap S A), ← map_sub, ← map_sub, he]
  simp only [face_mixed_update, hmν]
  simp only [← mul_assoc, ← Finset.sum_mul]
  set Rr := ∏ i ∈ Finset.univ.erase j, U.power (ν i) (ι (U.equation i))
  linear_combination (-Rr) * hrec + (U.power k (ι f) * Rr) * hq

private theorem face_iter (ν : Fin U.arity → ℕ) (j : Fin U.arity) (t : ℕ) :
    ∃ y : U.mixedSpan, U.equation j ^ t • U.generator ν -
      (((ν j + t).descFactorial t : ℕ) : A) • U.generator (Function.update ν j (ν j + t)) =
        hA • y := by
  induction t with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_smul, Nat.descFactorial_zero, Nat.cast_one, one_smul, add_zero,
      Function.update_eq_self, sub_self, smul_zero]
  | succ t ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := face_one_step U (Function.update ν j (ν j + t)) j
    rw [Function.update_self, Function.update_idem] at hz
    refine ⟨(((ν j + t).descFactorial t : ℕ) : A) • z + U.equation j • y, ?_⟩
    rw [← add_assoc, Nat.succ_descFactorial_succ, Nat.cast_mul]
    linear_combination (norm := module) U.equation j • hy +
      (((ν j + t).descFactorial t : ℕ) : A) • hz

private theorem face_pow_generator_mem (ν : Fin U.arity → ℕ) (j : Fin U.arity) (N : ℕ) :
    U.equation j ^ N • U.generator ν ∈ U.level 1 N := by
  obtain ⟨y, hy⟩ := face_iter U ν j N
  set γ := U.generator (Function.update ν j (ν j + N))
  have hγ : γ ∈ U.tail N := by
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    have := Finset.single_le_sum (f := Function.update ν j (ν j + N)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
    rw [Function.update_self] at this
    exact le_trans (Nat.le_add_left _ _) this
  obtain ⟨e, he⟩ := face_h_dvd_d N
  have he' : algebraMap S A (Masullo.ADII.d N) - ((N.factorial : ℕ) : A) =
      hA * algebraMap S A e := by
    rw [← map_mul, ← he, map_sub, map_natCast]
  set c : A := (((ν j + N).choose N : ℕ) : A)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hy
  have key : U.equation j ^ N • U.generator ν =
      hA • (y - (c * algebraMap S A e) • γ) + algebraMap S A (Masullo.ADII.d N) • (c • γ) := by
    linear_combination (norm := module) hy - c • he' • γ
  rw [key, Presentation.level, pow_one]
  exact Submodule.add_mem_sup (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
    (Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _ _ hγ))

private theorem face_pow_mem (j : Fin U.arity) (N : ℕ) (a : U.mixedSpan) :
    U.equation j ^ N • a ∈ U.level 1 N := by
  obtain ⟨z, hz⟩ := a
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ν, rfl⟩ := hx
    exact face_pow_generator_mem U ν j N
  | zero => rw [show (⟨0, _⟩ : U.mixedSpan) = 0 from rfl, smul_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, Submodule.add_mem _ hx hy⟩ : U.mixedSpan) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl,
      smul_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx =>
    rw [show (⟨c • x, Submodule.smul_mem _ c hx⟩ : U.mixedSpan) = c • ⟨x, hx⟩ from rfl,
      smul_comm]
    exact Submodule.smul_mem _ _ ihx

private theorem face_pow_colon (j : Fin U.arity) (N m : ℕ) :
    U.equation j ^ (N * m) ∈ (U.level m N).colon Set.univ := by
  rw [Submodule.mem_colon]
  intro a _
  induction m generalizing a with
  | zero =>
    rw [mul_zero, pow_zero, one_smul, Presentation.level]
    refine Submodule.mem_sup_left ?_
    rw [← one_smul A a, ← pow_zero hA]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, mul_comm, mul_smul]
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (ih a (Set.mem_univ _))
    obtain ⟨u', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    obtain ⟨v', hv', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    obtain ⟨w, hw, w', hw', hww⟩ := Submodule.mem_sup.mp (face_pow_mem U j N u')
    obtain ⟨w₀, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    obtain ⟨w₁, hw₁, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw'
    have key : U.equation j ^ N • (U.equation j ^ (N * m) • a) =
        hA ^ (m+1) • w₀ + algebraMap S A (Masullo.ADII.d N) •
          (hA ^ m • w₁ + U.equation j ^ N • v') := by
      rw [← huv, smul_add, smul_comm _ (hA ^ m), ← hww, smul_comm _ (algebraMap S A _),
        smul_add, pow_one, smul_smul, ← pow_succ, smul_add, smul_comm (hA ^ m), add_assoc]
    rw [key, Presentation.level]
    exact Submodule.add_mem_sup (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
      (Submodule.smul_mem_pointwise_smul _ _ _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hw₁) (Submodule.smul_mem _ _ hv')))

private theorem face_exists_pow_colon (m N : ℕ) :
    ∃ r, (hIdeal A ⊔ RingHom.ker U.ε.toRingHom) ^ r ≤ (U.level m N).colon Set.univ := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg (sup_le ?_ ?_) ?_
  · refine (Ideal.span_le).mpr ?_
    rintro _ rfl
    refine ⟨m, ?_⟩
    rw [Submodule.mem_colon]
    intro a _
    rw [Presentation.level]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  · rw [← U.generates]
    refine (Ideal.span_le).mpr ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨N * m, face_pow_colon U j N m⟩
  · rw [← U.generates]
    exact Submodule.FG.sup (Submodule.fg_span (Set.finite_singleton _))
      (Submodule.fg_span (Set.finite_range _))


end FaceColon

section FaceFraming
open MvPolynomial KaehlerDifferential
open scoped TensorProduct

private theorem faceArity {R : Type} [CommRing R] [Algebra S R] [Nontrivial R]
    {d : ℕ} (g : Chart S R d) (W : PolynomialPresentation R)
    (hr : W.data.RegularEquations) : W.data.arity + d = W.vars := by
  let A := P[W.vars]
  let I := RingHom.ker W.data.ε.toRingHom
  let Q := A ⧸ I
  let e : Q ≃ₐ[S] R := Ideal.quotientKerAlgEquivOfSurjective W.data.onto
  let : Nontrivial Q := e.toEquiv.nontrivial
  have hI : Ideal.ofList (List.ofFn W.data.equation) = I := by
    change Ideal.span {x | x ∈ List.ofFn W.data.equation} = I
    rw [show {x | x ∈ List.ofFn W.data.equation} = Set.range W.data.equation from Set.ext fun _ ↦ List.mem_ofFn, W.data.generates]
  have hne : Ideal.ofList (List.ofFn W.data.equation) ≠ ⊤ := by
    rw [hI]
    exact RingHom.ker_ne_top W.data.ε.toRingHom
  have hC := Ideal.free_and_finrank_cotangent_of_isWeaklyRegular _ hr.toIsWeaklyRegular hne
  rw [hI, List.length_ofFn] at hC
  let f := e.symm.toAlgHom.comp g.map
  let : Algebra P[d] Q := f.toRingHom.toAlgebra
  let : IsScalarTower S P[d] Q := IsScalarTower.of_algHom f
  have he : f.toRingHom.Etale := RingHom.Etale.stableUnderComposition _ _ g.etale (RingHom.Etale.of_bijective e.symm.bijective)
  let : Algebra.Etale P[d] Q := he.toAlgebra
  let : Algebra.Smooth S R := W.data.smooth
  let : Algebra.FormallySmooth S Q := Algebra.FormallySmooth.of_equiv e.symm
  let bQ : Module.Basis (Fin d) Q Ω[Q⁄S] :=
    ((KaehlerDifferential.mvPolynomialBasis S (Fin d)).baseChange Q).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S P[d] Q)
  let bA := (KaehlerDifferential.mvPolynomialBasis S (Fin W.vars)).baseChange Q
  have hs : Function.Surjective (algebraMap A Q) := Ideal.Quotient.mk_surjective
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := S) hs).mp
    (inferInstance : Algebra.FormallySmooth S Q)
  let E := (Function.Exact.splitInjectiveEquiv
    (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange S A Q hs)
    (KaehlerDifferential.mapBaseChange_surjective S A Q hs)) ⟨l, hl⟩
  have hker : RingHom.ker (algebraMap A Q) = I := Ideal.mk_ker
  let fI := Ideal.Cotangent.equivOfEq _ _ hker
  let E0 := E.val.trans (LinearEquiv.prodCongr fI (LinearEquiv.refl A _))
  let E' := LinearEquiv.extendScalarsOfSurjective hs E0
  let : Module.Finite Q Ω[Q⁄S] := Module.Finite.of_basis bQ
  let : Module.Finite Q (Q ⊗[A] Ω[A⁄S]) := Module.Finite.of_basis bA
  let : Module.Finite Q I.Cotangent :=
    Module.Finite.of_surjective ((LinearMap.fst Q _ _).comp E'.toLinearMap)
      ((show Function.Surjective (LinearMap.fst Q I.Cotangent Ω[Q⁄S]) from fun x ↦ ⟨(x, 0), rfl⟩).comp E'.surjective)
  let : Module.Free Q I.Cotangent := hC.1
  let : Module.Free Q Ω[Q⁄S] := Module.Free.of_basis bQ
  have hrank := E'.finrank_eq
  rw [Module.finrank_eq_card_basis bA, Module.finrank_prod, Module.finrank_eq_card_basis bQ,
    Fintype.card_fin, Fintype.card_fin] at hrank
  rw [hC.2] at hrank
  exact hrank.symm

private theorem faceJacobian {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d)
    (T : PolynomialPresentation R) (coord : Fin d ↪ Fin T.vars)
    (aux : Fin T.data.arity ≃ {j : Fin T.vars // j ∉ Set.range coord})
    (hext : T.data.ε.comp (rename coord) = g.map) :
    IsUnit (Matrix.of fun i j : Fin T.data.arity ↦
      T.data.ε (pderiv (aux j).val (T.data.equation i))).det := by
  set M : Matrix (Fin T.data.arity) (Fin T.data.arity) R := Matrix.of fun i j ↦
    T.data.ε (pderiv (aux j).val (T.data.equation i)) with hM
  let W : Submodule R (Fin T.data.arity → R) := Submodule.span R (Set.range M)
  let N := (Fin T.data.arity → R) ⧸ W
  let δ (p : P[T.vars]) : N := W.mkQ fun j ↦ T.data.ε (pderiv (aux j).val p)
  let Φ : P[T.vars] →ₐ[S] TrivSqZeroExt R N :=
    aeval fun t ↦ TrivSqZeroExt.inl (T.data.ε (X t)) + TrivSqZeroExt.inr (δ (X t))
  have hΦ (p : P[T.vars]) : Φ p = TrivSqZeroExt.inl (T.data.ε p) + TrivSqZeroExt.inr (δ p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h0 : δ (C c) = 0 := by
        have : (fun j ↦ T.data.ε (pderiv (aux j).val (C c : P[T.vars]))) = 0 :=
          funext fun j ↦ by rw [pderiv_C, map_zero]; rfl
        exact (congrArg W.mkQ this).trans (map_zero _)
      rw [h0, TrivSqZeroExt.inr_zero, add_zero, ← MvPolynomial.algebraMap_eq, Φ.commutes,
        T.data.ε.commutes]
      rfl
    | add p q hp hq =>
      have h0 : δ (p + q) = δ p + δ q := by
        rw [← map_add]
        refine congrArg W.mkQ (funext fun j ↦ ?_)
        rw [map_add, map_add]
        rfl
      rw [map_add, hp, hq, h0, map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
      abel
    | mul_X p t hp =>
      have h0 : δ (p * X t) = T.data.ε p • δ (X t) + T.data.ε (X t) • δ p := by
        rw [← map_smul, ← map_smul, ← map_add]
        refine congrArg W.mkQ (funext fun j ↦ ?_)
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
        rfl
      have hX : Φ (X t) = TrivSqZeroExt.inl (T.data.ε (X t)) + TrivSqZeroExt.inr (δ (X t)) :=
        aeval_X _ _
      rw [map_mul, hp, hX, h0, map_mul]
      ext
      · simp
      · simp
  have hker : ∀ p, T.data.ε p = 0 → Φ p = 0 := by
    intro p hp
    have hp' : p ∈ Ideal.span (Set.range T.data.equation) := by
      rw [T.data.generates]; exact hp
    have hle : Ideal.span (Set.range T.data.equation) ≤ RingHom.ker Φ.toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change Φ _ = 0
      have h1 : T.data.ε (T.data.equation i) = 0 := by
        have : T.data.equation i ∈ RingHom.ker T.data.ε.toRingHom :=
          T.data.generates ▸ Ideal.subset_span ⟨i, rfl⟩
        exact this
      have h2 : δ (T.data.equation i) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i, rfl⟩)
      rw [hΦ, h1, h2, TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero, add_zero]
    exact hle hp'
  let : Algebra P[d] R := g.map.toRingHom.toAlgebra
  have : Algebra.Etale P[d] R := g.etale.toAlgebra
  let Ψ : R →+* TrivSqZeroExt R N :=
    (Ideal.Quotient.lift (RingHom.ker T.data.ε.toRingHom) Φ.toRingHom hker).comp
      (RingHom.quotientKerEquivOfSurjective (f := T.data.ε.toRingHom) T.data.onto).symm.toRingHom
  have hΨ (p : P[T.vars]) : Ψ (T.data.ε p) = Φ p := by
    have : (RingHom.quotientKerEquivOfSurjective (f := T.data.ε.toRingHom) T.data.onto).symm
        (T.data.ε p) = Ideal.Quotient.mk _ p := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    exact (congrArg (Ideal.Quotient.lift (RingHom.ker T.data.ε.toRingHom) Φ.toRingHom hker) this).trans
      (Ideal.Quotient.lift_mk _ _ _)
  let ι₀ : R →+* TrivSqZeroExt R N := TrivSqZeroExt.inlHom R N
  let : Algebra P[d] (TrivSqZeroExt R N) := (ι₀.comp g.map.toRingHom).toAlgebra
  have hcoord : Ψ.comp g.map.toRingHom = ι₀.comp g.map.toRingHom := by
    have hg (p : P[d]) : g.map p = T.data.ε (rename coord p) := (AlgHom.congr_fun hext p).symm
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun t ↦ ?_
    · change Ψ (g.map (C c)) = ι₀ (g.map (C c))
      have h0 : δ (C c) = 0 := by
        have : (fun j ↦ T.data.ε (pderiv (aux j).val (C c : P[T.vars]))) = 0 :=
          funext fun j ↦ by rw [pderiv_C, map_zero]; rfl
        exact (congrArg W.mkQ this).trans (map_zero _)
      rw [hg, rename_C, hΨ, hΦ, h0, TrivSqZeroExt.inr_zero, add_zero]
      rfl
    · change Ψ (g.map (X t)) = ι₀ (g.map (X t))
      have h0 : δ (X (coord t)) = 0 := by
        have : (fun j ↦ T.data.ε (pderiv (aux j).val (X (coord t) : P[T.vars]))) = 0 := by
          funext j
          rw [pderiv_X_of_ne, map_zero]
          · rfl
          · exact fun he ↦ (aux j).property ⟨t, he⟩
        exact (congrArg W.mkQ this).trans (map_zero _)
      rw [hg, rename_X, hΨ, hΦ, h0, TrivSqZeroExt.inr_zero, add_zero]
      rfl
  let Ψ' : R →ₐ[P[d]] TrivSqZeroExt R N := { Ψ with commutes' := RingHom.congr_fun hcoord }
  let ι' : R →ₐ[P[d]] TrivSqZeroExt R N := { ι₀ with commutes' := fun _ ↦ rfl }
  have heq : Ψ' = ι' := by
    refine Algebra.FormallyUnramified.ext' (TrivSqZeroExt.fstHom R R N).toRingHom ?_ Ψ' ι' fun x ↦ ?_
    · refine ⟨2, ?_⟩
      rw [Ideal.zero_eq_bot, eq_bot_iff, pow_two, Ideal.mul_le]
      intro x hx y hy
      have hx' : x.fst = 0 := hx
      have hy' : y.fst = 0 := hy
      rw [Ideal.mem_bot]
      ext
      · rw [TrivSqZeroExt.fst_mul, hx', zero_mul]; rfl
      · rw [TrivSqZeroExt.snd_mul, hx', hy', zero_smul, MulOpposite.op_zero, zero_smul, add_zero]; rfl
    · obtain ⟨p, rfl⟩ := T.data.onto x
      change (Ψ (T.data.ε p)).fst = (ι₀ (T.data.ε p)).fst
      rw [hΨ, hΦ, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      rfl
  have hzero (p : P[T.vars]) : δ p = 0 := by
    have h1 : Ψ (T.data.ε p) = ι₀ (T.data.ε p) := DFunLike.congr_fun heq (T.data.ε p)
    rw [hΨ, hΦ] at h1
    have h2 := congrArg TrivSqZeroExt.snd h1
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at h2
    exact h2
  have htop : W = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun R (Fin T.data.arity)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h1 := (Submodule.Quotient.mk_eq_zero W).mp (hzero (X (aux j).val))
    have h2 : (fun j' ↦ T.data.ε (pderiv (aux j').val (X (aux j).val))) =
        Pi.basisFun R (Fin T.data.arity) j := by
      funext j'
      rw [Pi.basisFun_apply, pderiv_X, Pi.single_apply, Pi.single_apply]
      by_cases hj : j' = j
      · rw [hj, ite_eq_left rfl, ite_eq_left rfl, map_one]
      · rw [ite_eq_right hj, ite_eq_right, map_zero]
        exact fun he ↦ hj (aux.injective (Subtype.ext he)).symm
    exact h2 ▸ h1
  have hsurj : Function.Surjective M.vecMul := by
    intro y
    have hy : y ∈ W := htop ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hy
    refine ⟨c, ?_⟩
    rw [← hc]
    funext j
    rw [Finset.sum_apply]
    rfl
  obtain ⟨B, hB⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp hsurj
  exact IsUnit.of_mul_eq_one_right B.det (by rw [← Matrix.det_mul, hB, Matrix.det_one])


private theorem faceFrame {R : Type} [CommRing R] [Algebra S R] [Nontrivial R]
    {d : ℕ} {g : Chart S R d} (U : FramedPresentation g)
    (W : PolynomialPresentation R) (hr : W.data.RegularEquations)
    (v : Fin U.vars → Fin W.vars) (hv : Function.Injective v)
    (hε : ∀ p, W.data.ε (rename v p) = U.data.ε p) :
    ∃ V : FramedPresentation g, V.toPolynomialPresentation = W := by
  let coord : Fin d ↪ Fin W.vars := U.coord.trans ⟨v,hv⟩
  have hcard : Fintype.card (Fin W.data.arity) =
      Fintype.card {j : Fin W.vars // j ∉ Set.range coord} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have h₂ : Fintype.card {x // x ∈ Set.range coord} = d :=
      (Set.card_range_of_injective coord.injective).trans (Fintype.card_fin _)
    have h₃ := faceArity g W hr
    omega
  let aux := Fintype.equivOfCardEq hcard
  have hext : W.data.ε.comp (rename coord) = g.map := by
    rw [← U.extendsChart]
    refine MvPolynomial.algHom_ext fun t ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, rename_X]
    exact (congrArg W.data.ε (rename_X v (U.coord t))).symm.trans (hε (X (U.coord t)))
  exact ⟨⟨W, coord, aux, hext, hr, faceJacobian g W coord aux hext⟩, rfl⟩

end FaceFraming

section FaceNaturality
variable {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
  {T : PolynomialPresentation R} {U : PolynomialPresentation Q}

private theorem face_coeffMap_cont (T : PolynomialPresentation R) (n : ℕ) :
    ∃ r, ∀ x : AdicCompletion T.ordinaryIdeal P[T.vars], x.val r = 0 → (T.coeffMap x).val n = 0 := by
  obtain ⟨r, hr⟩ := face_exists_pow_colon T.data (n+1) (n+1)
  refine ⟨r, fun x hx ↦ ?_⟩
  have hfg : T.ordinaryIdeal.FG := by
    rw [PolynomialPresentation.ordinaryIdeal, ← T.data.generates]
    exact Submodule.FG.sup (Submodule.fg_span (Set.finite_singleton _))
      (Submodule.fg_span (Set.finite_range _))
  have hmem : x ∈ (T.ordinaryIdeal ^ r • ⊤ : Submodule P[T.vars] (AdicCompletion T.ordinaryIdeal P[T.vars])) :=
    (AdicCompletion.pow_smul_top_eq_ker_eval hfg).ge (LinearMap.mem_ker.mpr hx)
  refine Submodule.smul_induction_on hmem (fun p hp y _ ↦ ?_) fun y z hy hz ↦ ?_
  · rw [map_smul]
    change p • (T.coeffMap y).val n = 0
    obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ ((T.coeffMap y).val n)
    rw [← hd, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_colon.mp (hr hp) d (Set.mem_univ _))
  · rw [map_add]
    exact (congrArg₂ (· + ·) hy hz).trans (add_zero _)

private theorem rel345_04_map_cont {A B : Type*} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]
    {I : Ideal A} {I' : Ideal B} (f : A →ₐ[S] B) (hf : I ≤ I'.comap f) (n : ℕ)
    (x : AdicCompletion I A) (hx : x.val n = 0) : (AdicCompletion.mapₐ f hf x).val n = 0 := by
  have hle : I' ^ n ≤ I' ^ n • ⊤ := by rw [smul_eq_mul, Ideal.mul_top]
  have hge : I ^ n • ⊤ ≤ I ^ n := by rw [smul_eq_mul, Ideal.mul_top]
  have h1 := AdicCompletion.factor_evalₐ_eq_eval I' (AdicCompletion.mapₐ f hf x) hle
  have h2 := AdicCompletion.factor_eval_eq_evalₐ I x hge
  rw [AdicCompletion.eval_apply] at h1 h2
  rw [hx, map_zero] at h2
  rw [← h1, AdicCompletion.evalₐ_mapₐ, ← h2, map_zero, map_zero]

private theorem rel345_04_adic_val_zero_of_le {A : Type*} [CommRing A] {I : Ideal A}
    (x : AdicCompletion I A) {m n : ℕ} (hmn : m ≤ n) (hx : x.val n = 0) : x.val m = 0 := by
  rw [← x.property hmn, hx, map_zero]

variable {φ : R →ₐ[S] Q} (l : ParameterLift T U φ)

/-- The envelope map and the ordinary map agree through the coefficient maps. -/
private theorem rel345_04_coeff_natural (H : rel345_04_Grouped T U l.vars)
    (x : AdicCompletion T.ordinaryIdeal P[T.vars]) :
    rel345_04_coeff H (T.coeffMap x) = U.coeffMap (l.ordinaryMap x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨a, ha⟩ := face_coeffMap_cont T n
  obtain ⟨b, hb⟩ := face_coeffMap_cont U n
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective _ (x.val (max a b))
  set y := algebraMap P[T.vars] (AdicCompletion T.ordinaryIdeal P[T.vars]) p with hy
  have hxy : (x - y).val (max a b) = 0 := by
    rw [AdicCompletion.val_sub_apply, ← hp]
    exact sub_self _
  have e1 : (rel345_04_coeff H (T.coeffMap (x - y))).val n = 0 :=
    rel345_04_coeff_cont H n _ (ha _ (rel345_04_adic_val_zero_of_le _ (le_max_left a b) hxy))
  have e2 : (U.coeffMap (l.ordinaryMap (x - y))).val n = 0 :=
    hb _ (rel345_04_map_cont _ _ b _ (rel345_04_adic_val_zero_of_le _ (le_max_right a b) hxy))
  rw [map_sub, map_sub] at e1 e2
  have hyy : rel345_04_coeff H (T.coeffMap y) = U.coeffMap (l.ordinaryMap y) := by
    have h1 : l.ordinaryMap (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.rename l.vars p) := by
      rw [ParameterLift.ordinaryMap, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
        AdicCompletion.mapₐ_of, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]
    rw [hy, h1, T.ordinary_maps_spec.1, U.ordinary_maps_spec.1, rel345_04_coeff_poly H]
  have e1' : (rel345_04_coeff H (T.coeffMap x)).val n = (rel345_04_coeff H (T.coeffMap y)).val n :=
    sub_eq_zero.mp e1
  have e2' : (U.coeffMap (l.ordinaryMap x)).val n = (U.coeffMap (l.ordinaryMap y)).val n :=
    sub_eq_zero.mp e2
  rw [e1', e2', hyy]

private theorem rel345_04_map_f_apply (r : ℕ) (y : T.ordinaryComplex.X r) (I : Fin r ↪o Fin U.vars) :
    (l.map.f r).hom y I = ∑ K : Fin r ↪o Fin T.vars,
      rel345_04_wedgeDet I (l.vars ∘ K) • l.ordinaryMap (y K) := by
  let z : (Fin r ↪o Fin T.vars) → AdicCompletion T.ordinaryIdeal P[T.vars] := y
  have hz : z = ∑ J, fun K ↦ if K = J then z J else 0 := by
    funext K
    rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ K, ite_eq_left (Finset.mem_univ _)]
  let F : ((Fin r ↪o Fin T.vars) → AdicCompletion T.ordinaryIdeal P[T.vars]) →ₗ[S]
    ((Fin r ↪o Fin U.vars) → AdicCompletion U.ordinaryIdeal P[U.vars]) := (l.map.f r).hom
  change F z I = _
  conv_lhs => rw [hz]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun K _ ↦ l.map_apply r K I (z K)

/-- The strict inclusion of envelopes extends the ordinary parameter lift. -/
private theorem rel345_04_k_natural (H : rel345_04_Grouped T U l.vars) (u : T.complex ⟶ U.complex)
    (hu : T.IsInclusion U l.vars u) : T.k ≫ u = l.map ≫ U.k := by
  obtain ⟨f, hf, hfa⟩ := rel345_04_exists_inclusion H l.vars.injective
  obtain rfl := sec3l_isInclusion_unique T U _ _ _ hu hf
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
  funext I
  have h1 := hfa r (T.k.f r y) I
  have h2 := U.ordinary_maps_spec.2.2 r (l.map.f r y) I
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [show (l.map.f r y) I = _ from rel345_04_map_f_apply l r y I, map_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [LinearMap.map_smul_of_tower, ← rel345_04_coeff_natural l H, ← T.ordinary_maps_spec.2.2 r y K]


end FaceNaturality

section FaceRoof

private theorem faceRoofOne {R Q : CommAlgCat.{0} S} {d e : ℕ} {g : Chart S R d} {g' : Chart S Q e}
    (T : FramedPresentation g) (W : FramedPresentation g') (φ : R →ₐ[S] Q)
    (v : Fin T.vars → Fin W.vars) (hv : Function.Injective v)
    (hG : rel345_04_Grouped T.toPolynomialPresentation W.toPolynomialPresentation v)
    (hε : ∀ p, W.data.ε (MvPolynomial.rename v p) = φ (T.data.ε p))
    (u : T.complex ⟶ W.complex)
    (hu : T.toPolynomialPresentation.IsInclusion W.toPolynomialPresentation v u) :
    overHat.map (T.j ≫ u) = AffineChart.map (X := ⟨R,d,g⟩) (Y := ⟨Q,e,g'⟩) φ ≫ overHat.map W.j := by
  let l : ParameterLift T.toPolynomialPresentation W.toPolynomialPresentation φ :=
    ⟨⟨v,hv⟩, AlgHom.ext hε⟩
  rw [AffineChart.map_of_lift _ T W l]
  have := W.isIso_j
  have h₂ : T.k ≫ u = l.map ≫ W.k := rel345_04_k_natural l hG u hu
  have h₃ : T.j ≫ u = T.ell ≫ l.map ≫ W.k :=
    (Category.assoc _ _ _).trans (congrArg (T.ell ≫ ·) h₂)
  have h₄ : T.pullback W l ≫ overHat.map W.j = overHat.map (T.ell ≫ l.map ≫ W.k) :=
    (Category.assoc _ _ _).trans ((congrArg (overHat.map (T.ell ≫ l.map ≫ W.k) ≫ ·)
      (IsIso.inv_hom_id (overHat.map W.j))).trans (Category.comp_id _))
  exact (congrArg (fun x ↦ overHat.map x) h₃).trans h₄.symm

end FaceRoof

section FaceRoofTransport

private theorem faceFrameTransport {R : Type} [CommRing R] [Algebra S R] [Nontrivial R]
    {d : ℕ} {g : Chart S R d} (U : FramedPresentation g) (P : PolynomialPresentation R)
    (he : U.toPolynomialPresentation = P)
    (W : PolynomialPresentation R) (hr : W.data.RegularEquations)
    (v : Fin P.vars → Fin W.vars) (hv : Function.Injective v)
    (hε : ∀ p, W.data.ε (MvPolynomial.rename v p) = P.data.ε p) :
    ∃ V : FramedPresentation g, V.toPolynomialPresentation = W := by
  subst P
  exact faceFrame U W hr v hv hε

private theorem faceRoofTransport {R Q : CommAlgCat.{0} S} {d e : ℕ}
    {g : Chart S R d} {g' : Chart S Q e}
    (T : FramedPresentation g) (V : FramedPresentation g')
    (P : PolynomialPresentation R) (W : PolynomialPresentation Q)
    (hT : T.toPolynomialPresentation = P) (hV : V.toPolynomialPresentation = W)
    (φ : R →ₐ[S] Q) (v : Fin P.vars → Fin W.vars)
    (hv : Function.Injective v) (hg : rel345_04_Grouped P W v)
    (hε : ∀ p, W.data.ε (MvPolynomial.rename v p) = φ (P.data.ε p))
    (u : P.complex ⟶ W.complex) (hu : P.IsInclusion W v u) :
    overHat.map (T.j ≫ eqToHom (congrArg PolynomialPresentation.complex hT) ≫ u) =
      AffineChart.map (X := ⟨R,d,g⟩) (Y := ⟨Q,e,g'⟩) φ ≫
      overHat.map (V.j ≫ eqToHom (congrArg PolynomialPresentation.complex hV)) := by
  subst P
  subst W
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
    faceRoofOne T V φ v hv hg hε u hu

end FaceRoofTransport

namespace PresentationFlag
variable {n : ℕ} (F : PresentationFlag n) (s : F.Selectors)
local notation "Idx" => Fin (n+1)
variable {E G H : Finset (Fin (n+1))}

section Sec3lIndex
/-! Private helpers: the variable inclusions are functorial in the face. -/

private theorem sec3l_inclusion_refl (E : Finset Idx) (k : Fin (F.faceSize E)) :
    F.inclusion (le_refl E) k = k := by
  unfold PresentationFlag.inclusion
  conv_rhs => rw [← (F.faceIndex E).apply_symm_apply k]
  generalize (F.faceIndex E).symm k = e
  rcases e with ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rfl

private theorem sec3l_inclusion_trans {E G H : Finset Idx} (i : E ⊆ G) (j : G ⊆ H)
    (k : Fin (F.faceSize E)) :
    F.inclusion (fun {_} hx ↦ j (i hx)) k = F.inclusion j (F.inclusion i k) := by
  unfold PresentationFlag.inclusion
  generalize (F.faceIndex E).symm k = e
  rcases e with ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ <;> simp only [Equiv.symm_apply_apply]

end Sec3lIndex

section Rel345_04FaceGroup

private def rel345_04_idx (i : E ⊆ G) (a : E) : G := ⟨a.val, i a.property⟩

private theorem rel345_04_idx_mono (i : E ⊆ G) : StrictMono (rel345_04_idx i) :=
  fun _ _ h ↦ h

private theorem rel345_04_inclusion_injective (hEG : E ⊆ G) : Function.Injective (F.inclusion hEG) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := (F.faceIndex E).surjective x
  obtain ⟨b, rfl⟩ := (F.faceIndex E).surjective y
  simp only [inclusion, Equiv.symm_apply_apply] at hxy
  have h := (F.faceIndex G).injective hxy
  congr 1
  rcases a with ⟨i, t⟩ | ⟨⟨i, j⟩, hij⟩ <;> rcases b with ⟨i', t'⟩ | ⟨⟨i', j'⟩, hij'⟩
  · simp only [Sum.inl.injEq, Sigma.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : i = i' := Subtype.ext h1
    subst h1'
    rw [heq_iff_eq] at h2
    rw [h2]
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : i = i' := Subtype.ext h1
    have h2' : j = j' := Subtype.ext h2
    subst h1' h2'
    rfl

private def rel345_04_rename (i : E ⊆ G) : P[F.faceSize E] →ₐ[S] P[F.faceSize G] :=
  MvPolynomial.rename (F.inclusion i)

private theorem rel345_04_rename_block (i : E ⊆ G) (a : E) (p : P[(F.vertex a.val).vars]) :
    rel345_04_rename F i (F.block E a p) = F.block G (rel345_04_idx i a) p := by
  refine (MvPolynomial.rename_rename _ _ p).trans ?_
  exact congrArg (fun f ↦ MvPolynomial.rename (R := S) f p)
    (funext fun t ↦ calc
      _ = F.inclusion i (F.faceIndex E (Sum.inl ⟨a, t⟩)) := rfl
      _ = _ := by
        unfold PresentationFlag.inclusion
        rw [Equiv.symm_apply_apply]
        rfl)

private def rel345_04_selEq (E : Finset Idx) (a b : E) : Option P[F.faceSize E] :=
  if h : a < b then
    let t : P[F.faceSize E] := MvPolynomial.X (F.faceIndex E (Sum.inr ⟨(a,b),h⟩))
    let inc : P[(F.vertex a.val).vars + (F.vertex b.val).vars] →ₐ[S] P[F.faceSize E] :=
      MvPolynomial.rename (Fin.addCases
      (fun k ↦ F.faceIndex E (Sum.inl ⟨a,k⟩)) (fun k ↦ F.faceIndex E (Sum.inl ⟨b,k⟩)))
    some (t * inc (s.value h) - 1)
  else none

private def rel345_04_blockEq (E : Finset Idx) (a : E) : List P[F.faceSize E] :=
  (List.ofFn (F.vertex a.val).data.equation).map (F.block E a)

private def rel345_04_par (E : Finset Idx) (a : E) (t : Fin F.dim) : P[F.faceSize E] :=
  F.block E a (F.lift a.val t)

private theorem rel345_04_equations (E : Finset Idx) :
    F.equations s E =
      (((Finset.univ : Finset E).sort (· ≤ ·)).flatMap (rel345_04_blockEq F E) ++
        rel345_04_diffs (rel345_04_par F E) (Finset.univ.sort (· ≤ ·))) ++
        (Finset.univ.sort (· ≤ ·)).flatMap fun a ↦
          (Finset.univ.sort (· ≤ ·)).filterMap (rel345_04_selEq F s E a) := rfl

private theorem rel345_04_rename_selEq (i : E ⊆ G) (a b : E) :
    (rel345_04_selEq F s E a b).map (rel345_04_rename F i) =
      rel345_04_selEq F s G (rel345_04_idx i a) (rel345_04_idx i b) := by
  by_cases h : a < b
  · have h' : rel345_04_idx i a < rel345_04_idx i b := h
    rw [rel345_04_selEq, rel345_04_selEq, dite_eq_left h, dite_eq_left h', Option.map_some]
    refine congrArg some ?_
    refine (map_sub _ _ _).trans (congrArg₂ (· - ·) ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) ?_ ?_)) (map_one _))
    · refine (MvPolynomial.rename_X _ _).trans (congrArg (MvPolynomial.X (R := S)) ?_)
      simp only [inclusion, Equiv.symm_apply_apply]
      rfl
    · refine (MvPolynomial.rename_rename _ _ _).trans ?_
      refine congrArg (fun f ↦ MvPolynomial.rename (R := S) f _) (funext fun t ↦ ?_)
      refine rel345_04_addCases_comp (F.inclusion i) _ _ _ _ (fun _ ↦ ?_) (fun _ ↦ ?_) t <;>
        (simp only [inclusion, Equiv.symm_apply_apply]; rfl)
  · have h' : ¬ rel345_04_idx i a < rel345_04_idx i b := h
    rw [rel345_04_selEq, rel345_04_selEq, dite_eq_right h, dite_eq_right h', Option.map_none]

private theorem rel345_04_rename_diffs (i : E ⊆ G) (l : List E) :
    (rel345_04_diffs (rel345_04_par F E) l).map (rel345_04_rename F i) =
      rel345_04_diffs (rel345_04_par F G) (l.map (rel345_04_idx i)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      have h1 {α Q : Type} [AddCommGroup Q] {d : ℕ} (D : α → Fin d → Q) (a b : α) (l : List α) :
          rel345_04_diffs D (a :: b :: l) =
            (List.ofFn fun k ↦ D b k - D a k) ++ rel345_04_diffs D (b :: l) := rfl
      rw [h1, List.map_append, ih, List.map_cons, List.map_cons, List.map_cons, h1, List.map_ofFn]
      refine congrArg (fun x ↦ List.ofFn x ++ _) (funext fun k ↦ ?_)
      rw [Function.comp_apply, map_sub]
      exact congrArg₂ (· - ·) (rel345_04_rename_block F i b _) (rel345_04_rename_block F i a _)

private theorem rel345_04_face_equation (hE : E.Nonempty) :
    List.ofFn (F.face s E hE).data.equation = F.equations s E :=
  (F.exists_face s E hE).choose_spec.2.1

private theorem rel345_04_face_grouped (i : E ⊆ G) (hE : E.Nonempty) (hG : G.Nonempty) :
    rel345_04_Grouped (F.face s E hE) (F.face s G hG) (F.inclusion i) := by
  let L := (Finset.univ : Finset E).sort (· ≤ ·)
  let D := L.map (rel345_04_idx i)
  have hl : D.Sublist ((Finset.univ : Finset G).sort (· ≤ ·)) :=
    rel345_04_map_sort_sublist _ _ _ (rel345_04_idx_mono i) fun _ _ ↦ Finset.mem_univ _
  have e1 : (List.ofFn (F.face s E hE).data.equation).map (rel345_04_rename F i) =
      (D.flatMap (rel345_04_blockEq F G) ++ rel345_04_diffs (rel345_04_par F G) D) ++
        D.flatMap (fun a ↦ D.filterMap (rel345_04_selEq F s G a)) := by
    dsimp only [D, L]
    rw [rel345_04_face_equation, rel345_04_equations, List.map_append, List.map_append,
      rel345_04_rename_diffs, List.map_flatMap, List.map_flatMap, List.flatMap_map, List.flatMap_map]
    refine congrArg₂ (· ++ ·) (congrArg (· ++ _) ?_) ?_
    · refine congrArg (fun f ↦ List.flatMap f _) (funext fun a ↦ ?_)
      exact (List.map_map (f := F.block E a) (g := rel345_04_rename F i)).trans
        (List.map_congr_left fun p _ ↦ rel345_04_rename_block F i a p)
    · refine congrArg (fun f ↦ List.flatMap f _) (funext fun a ↦ ?_)
      rw [List.map_filterMap, List.filterMap_map]
      exact congrArg (fun f ↦ List.filterMap f _) (funext fun b ↦ rel345_04_rename_selEq F s i a b)
  refine rel345_04_Grp_congr e1 ((rel345_04_face_equation F s hG).trans (rel345_04_equations F s G)) ?_
  refine rel345_04_Grp_append (rel345_04_Grp_append (.of_le ?_) (rel345_04_diffs_grp _ hl)) (.of_le ?_)
  · exact (rel345_04_flatMap_sublist hl fun _ ↦ List.Sublist.refl _).subperm
  · exact (rel345_04_flatMap_sublist hl fun _ ↦ hl.filterMap _).subperm

end Rel345_04FaceGroup

/-- Paper: Complete Proposition A.3.6.11, p. 504. Factor inclusion gives a unique continuous map
on all mixed coefficients and exterior symbols. -/
theorem exists_inclusion (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) :
    ∃! f, (F.face s E hE).IsInclusion (F.face s G hG) (F.inclusion i) f := by
  obtain ⟨f, hf, -⟩ := rel345_04_exists_inclusion (rel345_04_face_grouped F s i hE hG)
    (rel345_04_inclusion_injective F i)
  exact ⟨f, hf, fun g hg ↦ sec3l_isInclusion_unique _ _ _ g f hg hf⟩

/-- Paper: Complete Proposition A.3.6.11, p. 504. Strict face arrow in the category of complexes. -/
def map (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) :=
  (F.exists_inclusion s hE hG i).exists.choose

/-- Paper: Complete Proposition A.3.6.11, p. 504. The chosen strict arrow has the prescribed
action on mixed coefficients and parameter factors. -/
theorem map_spec (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) :
    (F.face s E hE).IsInclusion (F.face s G hG) (F.inclusion i) (F.map s hE hG i) :=
  (F.exists_inclusion s hE hG i).exists.choose_spec

/-- Paper: Complete Proposition A.3.6.11, p. 504. Identity face arrows on complexes. -/
theorem map_id (hE : E.Nonempty) : F.map s hE hE (le_refl E) = 𝟙 _ :=
  (F.exists_inclusion s hE hE (le_refl E)).unique (F.map_spec s hE hE _)
    (sec3l_isInclusion_id _ _ (F.sec3l_inclusion_refl E))

/-- Paper: Complete Proposition A.3.6.11, p. 504. All face maps compose before localization. -/
theorem map_comp (hE : E.Nonempty) (hG : G.Nonempty) (hH : H.Nonempty) (i : E ⊆ G) (j : G ⊆ H) :
    F.map s hE hG i ≫ F.map s hG hH j = F.map s hE hH (fun {_} hx ↦ j (i hx)) :=
  (F.exists_inclusion s hE hH _).unique
    (sec3l_isInclusion_comp _ _ _ _ _ _ (F.sec3l_inclusion_trans i j) _ _
      (F.map_spec s hE hG i) (F.map_spec s hG hH j))
    (F.map_spec s hE hH _)

section FaceRoofFlag

private theorem faceVertex_grouped (hG : G.Nonempty) (b : G) :
    rel345_04_Grouped (F.vertex b.val) (F.face s G hG)
      (fun j ↦ F.faceIndex G (Sum.inl ⟨b,j⟩)) := by
  have hb : b ∈ (Finset.univ : Finset G).sort (· ≤ ·) :=
    (Finset.mem_sort _).mpr (Finset.mem_univ _)
  have hblock : [b].Sublist ((Finset.univ : Finset G).sort (· ≤ ·)) :=
    List.singleton_sublist.mpr hb
  have hlist : (rel345_04_blockEq F G b).Sublist (F.equations s G) := by
    rw [rel345_04_equations]
    have h := rel345_04_flatMap_sublist hblock
      (f := rel345_04_blockEq F G) (g := rel345_04_blockEq F G)
      (fun _ ↦ List.Sublist.refl _)
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    exact (h.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
  unfold rel345_04_Grouped
  rw [rel345_04_face_equation F s hG]
  exact rel345_04_Grp.of_le hlist.subperm

private theorem faceVertex_injective (b : G) :
    Function.Injective (fun j : Fin (F.vertex b.val).vars ↦ F.faceIndex G (Sum.inl ⟨b,j⟩)) := by
  intro x y h
  have he := Sum.inl.inj ((F.faceIndex G).injective h)
  exact eq_of_heq (Sigma.mk.inj he).2

private theorem faceVertex_augment (hG : G.Nonempty) (b : G) (p : P[(F.vertex b.val).vars]) :
    (F.face s G hG).data.ε (MvPolynomial.rename (fun j ↦ F.faceIndex G (Sum.inl ⟨b,j⟩)) p) =
      (F.rings.map (homOfLE (Finset.le_max' G b.val b.property))).hom ((F.vertex b.val).data.ε p) := by
  have h : (F.face s G hG).data.ε = F.augment G hG := (F.exists_face s G hG).choose_spec.1
  rw [h]
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun t ↦ ?_ :
    (F.augment G hG).comp (F.block G b) =
      (F.rings.map (homOfLE (Finset.le_max' G b.val b.property))).hom.comp (F.vertex b.val).data.ε) p
  show F.augment G hG (F.block G b (MvPolynomial.X t)) = _
  rw [PresentationFlag.block, MvPolynomial.rename_X, PresentationFlag.augment]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  rw [Equiv.symm_apply_apply]
  rfl

private theorem faceVertex_augment_last (hG : G.Nonempty) (p : P[(F.vertex (G.max' hG)).vars]) :
    (F.face s G hG).data.ε
      (MvPolynomial.rename (fun j ↦ F.faceIndex G (Sum.inl ⟨⟨G.max' hG,G.max'_mem hG⟩,j⟩)) p) =
      (F.vertex (G.max' hG)).data.ε p := by
  rw [faceVertex_augment F s hG ⟨G.max' hG,G.max'_mem hG⟩]
  rw [show homOfLE (Finset.le_max' G (G.max' hG) (G.max'_mem hG)) =
    𝟙 (G.max' hG) from Subsingleton.elim _ _, F.rings.map_id]
  rfl

private theorem faceRegular (hG : G.Nonempty) : (F.face s G hG).data.RegularEquations := by
  show RingTheory.Sequence.IsRegular _ (List.ofFn (F.face s G hG).data.equation)
  rw [rel345_04_face_equation F s hG]
  exact F.equations_regular s G hG

end FaceRoofFlag

/-- Paper: Complete Proposition A.3.6.11, p. 504. The last presentation maps by its polynomial block
into the face, giving the canonical comparison. -/
theorem exists_last (hE : E.Nonempty) :
    let b : E := ⟨E.max' hE, E.max'_mem hE⟩
    ∃! f, (F.vertex b.val).IsInclusion (F.face s E hE)
      (fun j ↦ F.faceIndex E (Sum.inl ⟨b,j⟩)) f := by
  intro b
  obtain ⟨f, hf, -⟩ := rel345_04_exists_inclusion (F.faceVertex_grouped s hE b)
    (F.faceVertex_injective b)
  exact ⟨f, hf, fun g hg ↦ sec3l_isInclusion_unique _ _ _ g f hg hf⟩

/-- Paper: Complete Proposition A.3.6.11, p. 504. The actual inclusion from the last presentation. -/
def lastMap (hE : E.Nonempty) := (F.exists_last s hE).exists.choose

/-- Paper: Complete Proposition A.3.6.11, p. 504. The inclusion from the last presentation is a quasi-isomorphism. -/
theorem last_quasiIso (hE : E.Nonempty) : QuasiIso (F.lastMap s hE) := by
  let b : E := ⟨E.max' hE, E.max'_mem hE⟩
  exact (grouped_comparison (F.faceVertex_grouped s hE b) (F.regular b.val) (F.faceRegular s hE)
    AlgEquiv.refl (F.faceVertex_augment_last s hE) _ (F.exists_last s hE).exists.choose_spec).2

section Sec3lLast
/-! Private helpers: the comparison from the last presentation composed with a face
inclusion keeping the last vertex is again a comparison from the last presentation. -/

private theorem sec3l_lastMap_spec (hE : E.Nonempty) :
    (F.vertex (E.max' hE)).IsInclusion (F.face s E hE)
      (fun j ↦ F.faceIndex E (Sum.inl ⟨⟨E.max' hE, E.max'_mem hE⟩,j⟩)) (F.lastMap s hE) :=
  (F.exists_last s hE).exists.choose_spec

private theorem sec3l_inclusion_inl {E G : Finset Idx} (i : E ⊆ G) (a : E)
    (j : Fin (F.vertex a.val).vars) :
    F.faceIndex G (Sum.inl ⟨⟨a.val, i a.property⟩,j⟩) =
      F.inclusion i (F.faceIndex E (Sum.inl ⟨a,j⟩)) := by
  unfold PresentationFlag.inclusion
  simp only [Equiv.symm_apply_apply]

private theorem sec3l_quasiIso_transport {G : Finset Idx} (hG : G.Nonempty) (a b : Idx)
    (hab : a = b) (ha : a ∈ G) (hb : b ∈ G)
    (f : (F.vertex a).complex ⟶ (F.face s G hG).complex)
    (hf : (F.vertex a).IsInclusion (F.face s G hG)
      (fun j ↦ F.faceIndex G (Sum.inl ⟨⟨a,ha⟩,j⟩)) f)
    (hq : ∀ g, (F.vertex b).IsInclusion (F.face s G hG)
      (fun j ↦ F.faceIndex G (Sum.inl ⟨⟨b,hb⟩,j⟩)) g → QuasiIso g) : QuasiIso f := by
  subst hab
  exact hq f hf

end Sec3lLast

/-- Paper: Complete Proposition A.3.6.11, p. 504. A face inclusion keeping the last vertex is a quasi-isomorphism. -/
theorem map_quasiIso (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) (_last : E.max' hE = G.max' hG) :
    QuasiIso (F.map s hE hG i) := by
  have hcomp : (F.vertex (E.max' hE)).IsInclusion (F.face s G hG)
      (fun j ↦ F.faceIndex G (Sum.inl ⟨⟨E.max' hE, i (E.max'_mem hE)⟩,j⟩))
      (F.lastMap s hE ≫ F.map s hE hG i) :=
    sec3l_isInclusion_comp _ _ _ _ _ _ (F.sec3l_inclusion_inl i ⟨E.max' hE, E.max'_mem hE⟩) _ _
      (F.sec3l_lastMap_spec s hE) (F.map_spec s hE hG i)
  have hq : ∀ g, (F.vertex (G.max' hG)).IsInclusion (F.face s G hG)
      (fun j ↦ F.faceIndex G (Sum.inl ⟨⟨G.max' hG, G.max'_mem hG⟩,j⟩)) g → QuasiIso g := by
    intro g hg
    rw [sec3l_isInclusion_unique _ _ _ g _ hg (F.sec3l_lastMap_spec s hG)]
    exact F.last_quasiIso s hG
  have h1 : QuasiIso (F.lastMap s hE ≫ F.map s hE hG i) :=
    F.sec3l_quasiIso_transport s hG _ _ _last _ _ _ hcomp hq
  have h2 : QuasiIso (F.lastMap s hE) := F.last_quasiIso s hE
  exact quasiIso_of_comp_left (F.lastMap s hE) (F.map s hE hG i)

section ConstantFlag

/-- The augmentations of two nested faces commute with the last-algebra transition. -/
private theorem augment_inclusion (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) :
    let φ := F.rings.map (homOfLE (Finset.le_max' G _ (i (E.max'_mem hE))))
    (F.face s G hG).data.ε.comp (MvPolynomial.rename (F.inclusion i)) =
      φ.hom.comp (F.face s E hE).data.ε := by
  dsimp only
  have h1 : (F.face s G hG).data.ε = F.augment G hG := (F.exists_face s G hG).choose_spec.1
  have h2 : (F.face s E hE).data.ε = F.augment E hE := (F.exists_face s E hE).choose_spec.1
  rw [h1, h2]
  suffices h : ∀ k : Fin (F.faceSize E),
      F.augment G hG (MvPolynomial.X (F.inclusion i k)) =
        (F.rings.map (homOfLE (Finset.le_max' G _ (i (E.max'_mem hE))))).hom
          (F.augment E hE (MvPolynomial.X k)) from
    MvPolynomial.algHom_ext (fun k ↦
      (congrArg (F.augment G hG) (MvPolynomial.rename_X (F.inclusion i) k)).trans (h k))
  have heval (A : Finset (Fin (n+1))) (hA : A.Nonempty) (j : Fin (F.faceSize A)) :
      F.augment A hA (MvPolynomial.X j) =
        match (F.faceIndex A).symm j with
        | Sum.inl ⟨a, t⟩ => (F.rings.map (homOfLE (Finset.le_max' A a.val a.property))).hom
            ((F.vertex a.val).data.ε (MvPolynomial.X t))
        | Sum.inr _ => 1 :=
    MvPolynomial.aeval_X _ _
  intro k
  refine (heval G hG (F.inclusion i k)).trans (?_ :
    _ = (F.rings.map (homOfLE (Finset.le_max' G _ (i (E.max'_mem hE))))).hom
      (F.augment E hE (MvPolynomial.X k)))
  rw [heval E hE k]
  obtain ⟨k, rfl⟩ := (F.faceIndex E).surjective k
  simp only [PresentationFlag.inclusion, Equiv.symm_apply_apply]
  rcases k with ⟨a, t⟩ | ⟨⟨a, b⟩, hab⟩
  · have hcomp : homOfLE (Finset.le_max' E a.val a.property) ≫
        homOfLE (Finset.le_max' G _ (i (E.max'_mem hE))) =
        homOfLE (Finset.le_max' G a.val (i a.property)) := Subsingleton.elim _ _
    have hm := F.rings.map_comp (homOfLE (Finset.le_max' E a.val a.property))
      (homOfLE (Finset.le_max' G _ (i (E.max'_mem hE))))
    rw [hcomp] at hm
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hm) _
  · exact (map_one _).symm

private theorem constant_comparison (R : CommAlgCat.{0} S) (hc : F.rings = (Functor.const _).obj R)
    (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) :
    (∀ r, Function.Injective ((F.map s hE hG i).f r)) ∧ QuasiIso (F.map s hE hG i) := by
  let φ := homOfLE (Finset.le_max' G _ (i (E.max'_mem hE)))
  have : IsIso (F.rings.map φ) := by
    rw [hc]
    change IsIso (𝟙 R)
    infer_instance
  exact grouped_comparison (F.rel345_04_face_grouped s i hE hG)
    (F.faceRegular s hE) (F.faceRegular s hG) (CommAlgCat.algEquivOfIso (asIso (F.rings.map φ)))
    (AlgHom.congr_fun (F.augment_inclusion s hE hG i)) _ (F.map_spec s hE hG i)

end ConstantFlag

/-- Paper: Complete Proposition A.3.3.20, p. 480. For presentations of one algebra with identity
transition maps each face inclusion is termwise injective. -/
theorem constant_injective (R : CommAlgCat.{0} S) (_hc : F.rings = (Functor.const _).obj R)
    (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) (r : ℕ) :
    Function.Injective ((F.map s hE hG i).f r) :=
  (F.constant_comparison s R _hc hE hG i).1 r

/-- Paper: Complete Proposition A.3.3.20, p. 480. Every inclusion in this constant flag is a quasi-isomorphism. -/
theorem constant_quasiIso (R : CommAlgCat.{0} S) (_hc : F.rings = (Functor.const _).obj R)
    (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) :
    QuasiIso (F.map s hE hG i) :=
  (F.constant_comparison s R _hc hE hG i).2

/-- Paper: Complete Proposition A.3.6.11, p. 504. Via the comparisons from the last two presentations,
the face map represents pullback by the composite between the last two algebras. -/
theorem represents_pullback (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G)
    {d e : ℕ} (g : Chart S (F.rings.obj (E.max' hE)) d) (g' : Chart S (F.rings.obj (G.max' hG)) e)
    (T : FramedPresentation g) (U : FramedPresentation g')
    (ht : T.toPolynomialPresentation = F.vertex (E.max' hE)) (hu : U.toPolynomialPresentation = F.vertex (G.max' hG)) :
    let j := T.j ≫ eqToHom (congrArg PolynomialPresentation.complex ht) ≫ F.lastMap s hE
    let j' := U.j ≫ eqToHom (congrArg PolynomialPresentation.complex hu) ≫ F.lastMap s hG
    let φ := (F.rings.map (homOfLE (Finset.le_max' G _ (i (E.max'_mem hE))))).hom
    overHat.map j ≫ overHat.map (F.map s hE hG i) =
      AffineChart.map (X := ⟨_,d,g⟩) (Y := ⟨_,e,g'⟩) φ ≫ overHat.map j' := by
  intro j j' φ
  let b : G := ⟨E.max' hE, i (E.max'_mem hE)⟩
  let c : G := ⟨G.max' hG, G.max'_mem hG⟩
  let v (t : Fin (F.vertex (E.max' hE)).vars) := F.faceIndex G (Sum.inl ⟨b,t⟩)
  let w (t : Fin (F.vertex (G.max' hG)).vars) := F.faceIndex G (Sum.inl ⟨c,t⟩)
  have hv : Function.Injective v := F.faceVertex_injective b
  have hw : Function.Injective w := F.faceVertex_injective c
  have haug : ∀ p, (F.face s G hG).data.ε (MvPolynomial.rename v p) =
      φ ((F.vertex (E.max' hE)).data.ε p) := F.faceVertex_augment s hG b
  have haug' : ∀ p, (F.face s G hG).data.ε (MvPolynomial.rename w p) =
      (F.vertex (G.max' hG)).data.ε p := F.faceVertex_augment_last s hG
  have hcomp : (F.vertex (E.max' hE)).IsInclusion (F.face s G hG) v
      (F.lastMap s hE ≫ F.map s hE hG i) :=
    sec3l_isInclusion_comp _ _ _ _ _ _ (F.sec3l_inclusion_inl i ⟨E.max' hE,E.max'_mem hE⟩) _ _
      (F.sec3l_lastMap_spec s hE) (F.map_spec s hE hG i)
  have hnontriv := F.nonzero (G.max' hG)
  obtain ⟨V, hV⟩ := faceFrameTransport U _ hu _ (F.faceRegular s hG) w hw haug'
  have h₁ := faceRoofTransport T V _ _ ht hV φ v hv (F.faceVertex_grouped s hG b)
    haug _ hcomp
  have h₂ := faceRoofTransport U V _ _ hu hV (AlgHom.id S _) w hw (F.faceVertex_grouped s hG c)
    haug' _ (F.sec3l_lastMap_spec s hG)
  rw [AffineChart.map_id] at h₂
  have h₂' : overHat.map j' = overHat.map (V.j ≫ eqToHom (congrArg PolynomialPresentation.complex hV)) :=
    h₂.trans (Category.id_comp _)
  have hj : j ≫ F.map s hE hG i =
      T.j ≫ eqToHom (congrArg PolynomialPresentation.complex ht) ≫ (F.lastMap s hE ≫ F.map s hE hG i) := by
    dsimp only [j]
    simp only [Category.assoc]
  exact (overHat.map_comp j (F.map s hE hG i)).symm.trans
    ((congrArg (fun f ↦ overHat.map f) hj).trans
      (h₁.trans (congrArg (AffineChart.map (X := ⟨_,d,g⟩) (Y := ⟨_,e,g'⟩) φ ≫ ·) h₂'.symm)))

section Witness

open Crystalline
open scoped Pointwise

private theorem sw340_r44_fibre_nontrivial {R : Type*} [CommRing R] [Algebra S R]
    (e : R ≃ₐ[S] P[1]) : Nontrivial (R ⧸ hIdeal R) := by
  let a : R →ₐ[S] S := (MvPolynomial.aeval fun _ : Fin 1 ↦ (0 : S)).comp e.toAlgHom
  let ev := (Polynomial.evalRingHom (1 : ℤ)).comp a.toRingHom
  have hev : hIdeal R ≤ RingHom.ker ev := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change Polynomial.eval 1 (a (algebraMap S R ADII.h)) = 0
    rw [a.commutes]
    simp only [Algebra.algebraMap_self_apply, ADII.h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  exact (Ideal.Quotient.lift (hIdeal R) ev (fun _ hx ↦ RingHom.mem_ker.mp (hev hx))).domain_nontrivial

private theorem sw340_r44_unit_nonzero {R : Type*} [CommRing R] [Algebra S R]
    (T : PolynomialPresentation R) (hr : T.data.RegularEquations) [Nontrivial (R ⧸ hIdeal R)] :
    T.data.toCompleted (T.data.generator (fun _ ↦ 0)) ≠ 0 := by
  let D := T.data.classicalEnvelope
  let L := pdSystem D.object.dividedPowers
  obtain ⟨p, -, hp⟩ := T.data.classicalEnvelope_reduced_augmentation
  have hlevel : L.level 1 ≤ RingHom.ker p := by
    change ((Nat.factorial 1 : ℕ) : D.object) • D.object.dividedPowers.pdFiltration 1 ≤ _
    rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one, hp]
  intro hz
  obtain ⟨f, -, -, -, hf⟩ := T.data.completed_special hr
  have hu : f (T.data.toCompleted (T.data.generator (fun _ ↦ 0))) = L.of 1 := by
    let red := D.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal P[T.vars]))
    have hD (i : Fin T.data.arity) : red (T.data.equation i) ∈ D.object.ideal := by
      apply (dividedPowerEnvelope_factorization _ _ _ _ D).1
      apply Ideal.mem_map_of_mem
      apply Ideal.mem_map_of_mem
      exact T.data.generates ▸ Ideal.subset_span (Set.mem_range_self i)
    have hmon : (∏ i : Fin T.data.arity, D.object.dividedPowers.dpow 0 (red (T.data.equation i))) = 1 :=
      Finset.prod_eq_one fun i _ ↦ D.object.dividedPowers.dpow_zero (hD i)
    exact (hf (fun _ ↦ 0)).trans (congrArg L.of hmon)
  rw [hz, map_zero] at hu
  have h1 : (1 : D.object) ∈ L.level 1 := Ideal.Quotient.eq_zero_iff_mem.mp
    (congrArg (fun z : L.limit ↦ z.val 1) hu.symm)
  exact one_ne_zero ((map_one p).symm.trans (RingHom.mem_ker.mp (hlevel h1)))

private theorem sw340_r44_inclusion_nonzero {R Q : Type*} [CommRing R] [Algebra S R]
    [CommRing Q] [Algebra S Q] (T : PolynomialPresentation R) (U : PolynomialPresentation Q)
    (v : Fin T.vars → Fin U.vars) (f : T.complex ⟶ U.complex) (hf : T.IsInclusion U v f)
    (hu : U.data.toCompleted (U.data.generator (fun _ ↦ 0)) ≠ 0) : f ≠ 0 := by
  let z := T.data.generator (fun _ ↦ 0)
  have hz : z.val = IsLocalization.mk' (Localization (scalarDenoms P[T.vars])) 1
      (1 : scalarDenoms P[T.vars]) := by
    change T.data.mixed (fun _ ↦ 0) = _
    rw [T.data.mixed_zero, IsLocalization.mk'_one, map_one]
  obtain ⟨-, -, h⟩ := hf
  obtain ⟨w, hw, hwf⟩ := h z 1 1 hz
  have hw' : w = U.data.generator (fun _ ↦ 0) := by
    apply Subtype.ext
    simp only [OneMemClass.coe_one, map_one, one_mul] at hw
    exact hw.trans (U.data.mixed_zero).symm
  let J : Fin 0 ↪o Fin T.vars := OrderEmbedding.ofIsEmpty
  let I : Fin 0 ↪o Fin U.vars := OrderEmbedding.ofIsEmpty
  have hval := hwf 0 J I
  rw [hw', Matrix.det_isEmpty, one_smul] at hval
  intro hf0
  rw [hf0] at hval
  exact hu hval.symm

private theorem sw340_r44_face_unit_nonzero
    (hE : E.Nonempty) (e : F.rings.obj (E.max' hE) ≃ₐ[S] P[1]) :
    (F.face s E hE).data.toCompleted ((F.face s E hE).data.generator (fun _ ↦ 0)) ≠ 0 := by
  have := sw340_r44_fibre_nontrivial e
  apply sw340_r44_unit_nonzero
  show RingTheory.Sequence.IsRegular _ (List.ofFn (F.face s E hE).data.equation)
  rw [show List.ofFn (F.face s E hE).data.equation = F.equations s E from
    (F.exists_face s E hE).choose_spec.2.1]
  exact F.equations_regular s E hE

end Witness

/-- Paper: Complete Proposition A.3.3.20, p. 480. The translated triple has a genuine subdivided edge,
strict inclusion and nonzero source and target. -/
theorem inclusion_witness :
    let E : Finset (Fin 3) := {0,2}
    let G : Finset (Fin 3) := Finset.univ
    ∃ (F : PresentationFlag 2) (s : F.Selectors) (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G),
      E.max' hE = G.max' hG ∧ 1 ∉ E ∧ 1 ∈ G ∧
      (F.face s E hE).IsInclusion (F.face s G hG) (F.inclusion i) (F.map s hE hG i) ∧
      QuasiIso (F.map s hE hG i) ∧ F.map s hE hG i ≠ 0 ∧ F.lastMap s hE ≠ 0 := by
  intro E G
  obtain ⟨F, s, -, hR, -⟩ := translated_flag_witness
  have hE : E.Nonempty := by exact ⟨(2 : Fin 3), by decide⟩
  have hG : G.Nonempty := by exact ⟨(2 : Fin 3), by decide⟩
  have i : E ⊆ G := Finset.subset_univ _
  have htop (A : Finset (Fin 3)) (ha : A.Nonempty) (hm : (2 : Fin 3) ∈ A) :
      A.max' ha = 2 := (Finset.max'_eq_iff A ha 2).mpr ⟨hm, fun j _ ↦ by exact Fin.le_last j⟩
  have hlast : E.max' hE = G.max' hG := (htop E hE (by decide)).trans (htop G hG (by decide)).symm
  refine ⟨F, s, hE, hG, i, hlast, by decide, by decide, F.map_spec s hE hG i,
    F.map_quasiIso s hE hG i hlast, ?_, ?_⟩
  · exact sw340_r44_inclusion_nonzero _ _ _ _ (F.map_spec s hE hG i)
      (F.sw340_r44_face_unit_nonzero s hG (hR (G.max' hG)).some)
  · exact sw340_r44_inclusion_nonzero _ _ _ _ (F.sec3l_lastMap_spec s hE)
      (F.sw340_r44_face_unit_nonzero s hE (hR (E.max' hE)).some)

end PresentationFlag
end Masullo.ADI
