module

public import Masullo.AppendixA.CoordinateChange.LiftGraphExamples
import Masullo.AppendixA.CoordinateChange.OrderedFamilies_Imports

/-! Complete, Appendix A.

ADI v1, §3.4.3. The common complex for a possibly infinite ordered family of frames. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory Limits
open Masullo.ADII (h)
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

section of336Strict
/-! Private helpers for the strict face maps: 0/1 matrices of index maps and
transport of fractions along variable renamings. -/

private theorem of336_det_zero {r m : ℕ} (I u : Fin r → Fin m) (i : Fin r) (hi : ∀ j, I i ≠ u j) :
    (Matrix.of fun a b : Fin r ↦ if I a = u b then (1 : S) else 0).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by
    simp only [Matrix.of_apply, hi j, ↓reduceIte]

private theorem of336_det_self {r m : ℕ} (I : Fin r ↪o Fin m) :
    (Matrix.of fun a b : Fin r ↦ if I a = I b then (1 : S) else 0).det = 1 := by
  have h : (Matrix.of fun a b : Fin r ↦ if I a = I b then (1 : S) else 0) = 1 := by
    ext a b
    simp only [Matrix.of_apply, Matrix.one_apply, I.injective.eq_iff]
  rw [h, Matrix.det_one]

private theorem of336_mul {r m l : ℕ} (K : Fin r → Fin l) (w : Fin m → Fin l) (I : Fin r ↪o Fin m)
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

private theorem of336_exists_range {r m : ℕ} (u : Fin r → Fin m) (hu : Function.Injective u) :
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

private theorem of336_rename_mem {a b : ℕ} (v : Fin a → Fin b) {x : P[a]}
    (hx : x ∈ scalarDenoms P[a]) : MvPolynomial.rename (R := S) v x ∈ scalarDenoms P[b] := by
  have hle : scalarDenoms P[a] ≤ (scalarDenoms P[b]).comap (MvPolynomial.rename (R := S) v).toMonoidHom := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    show MvPolynomial.rename (R := S) v (algebraMap S P[a] (Masullo.ADII.qInt (k + 1))) ∈ scalarDenoms P[b]
    rw [(MvPolynomial.rename (R := S) v).commutes]
    exact Submonoid.subset_closure ⟨k, rfl⟩
  exact hle hx

private theorem of336_transport {a b c : ℕ} (v1 : Fin a → Fin b) (v2 : Fin b → Fin c)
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
    (IsLocalization.map_units (M := scalarDenoms P[c]) _ ⟨_, of336_rename_mem v2 d.property⟩).mul
      (IsLocalization.map_units (M := scalarDenoms P[c]) _ ⟨_, of336_rename_mem v2 s'.property⟩)
  refine (hu.mul_left_cancel ?_).symm
  rw [← h3] at hd'
  linear_combination hd'

end of336Strict

section of336Inclusion
/-! Private helpers: the identity and composites of strict inclusions are strict inclusions. -/

private theorem of336_isInclusion_id {R : Type*} [CommRing R] [Algebra S R]
    (T : PolynomialPresentation R) (v : Fin T.vars → Fin T.vars) (hv : ∀ k, v k = k) :
    T.IsInclusion T v (𝟙 _) := by
  obtain rfl : v = id := funext hv
  unfold PolynomialPresentation.IsInclusion
  refine ⟨Function.injective_id, fun r k ↦ ⟨k, fun x hx I ↦ hx I⟩, fun z p s hz ↦ ⟨z, ?_, ?_⟩⟩
  · rw [MvPolynomial.rename_id_apply, MvPolynomial.rename_id_apply, hz]
    exact IsLocalization.mk'_spec' _ p s
  · intro r J I
    obtain ⟨I0, hr, hne⟩ := of336_exists_range J J.injective
    have hJ : J = I0 := by
      by_contra h
      obtain ⟨i, hi⟩ := hne J h
      exact hi i rfl
    show (if I = J then _ else 0) = _
    simp only [id_eq]
    by_cases hI : I = J
    · subst hI
      rw [ite_eq_left rfl, of336_det_self, one_smul]
    · rw [ite_eq_right hI]
      obtain ⟨i, hi⟩ := hne I (hJ ▸ hI)
      rw [of336_det_zero I J i hi, zero_smul]

private theorem of336_isInclusion_comp {R Q W : Type*} [CommRing R] [Algebra S R] [CommRing Q]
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
      exact of336_transport v1 v2 p s p' s' w.val w''.val hw1 hps'.symm hw''1
    · obtain ⟨I0, hr, hne⟩ := of336_exists_range (fun j ↦ v1 (J j)) (hv1.comp J.injective)
      set d := (Matrix.of fun i j : Fin r ↦ if I0 i = v1 (J j) then (1 : S) else 0).det
      have hfx : f.f r (fun K ↦ if K = J then T.data.toCompleted z else 0) =
          fun I ↦ d • if I = I0 then U.data.toCompleted w else 0 := by
        funext I
        rw [hw2 r J I]
        by_cases hI : I = I0
        · subst hI
          rw [ite_eq_left rfl]
        · obtain ⟨i, hi⟩ := hne I hI
          rw [ite_eq_right hI, smul_zero, of336_det_zero I (fun j ↦ v1 (J j)) i hi, zero_smul]
      have hsmul : g.f r (fun I ↦ d • if I = I0 then U.data.toCompleted w else 0) K =
          d • g.f r (fun I ↦ if I = I0 then U.data.toCompleted w else 0) K :=
        congrFun ((g.f r).hom.map_smul d _) K
      show g.f r (f.f r _) K = _
      rw [hfx, hsmul, hw''2 r I0 K, smul_smul, mul_comm, ← Matrix.det_mul,
        of336_mul K v2 I0 (fun j ↦ v1 (J j)) hr]
      rfl

end of336Inclusion

section of336Unique
/-! Private helpers: a strict inclusion is determined by its variable map (density of the
algebraic coefficients in the two-precision limit). -/

private theorem of336_val_eq_zero_of_le {R : Type*} [CommRing R] [Algebra S R]
    (T : PolynomialPresentation R) (x : T.data.completedModule) {n k : ℕ} (hnk : n ≤ k)
    (hx : x.val k = 0) : x.val n = 0 := by
  induction k, hnk using Nat.le_induction with
  | base => exact hx
  | succ k _ ih =>
    have hc : Submodule.factor (T.data.level_anti (Nat.succ_le_succ (Nat.le_succ k))
        (Nat.succ_le_succ (Nat.le_succ k))) (x.val (k+1)) = x.val k := x.2 k
    exact ih (by rw [← hc, hx, map_zero])

private theorem of336_pi_ext {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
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
    refine of336_val_eq_zero_of_le T _ hm ?_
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

private theorem of336_isInclusion_unique {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q]
    [Algebra S Q] (T : PolynomialPresentation R) (U : PolynomialPresentation Q)
    (v : Fin T.vars → Fin U.vars) (f g : T.complex ⟶ U.complex)
    (hf : T.IsInclusion U v f) (hg : T.IsInclusion U v g) : f = g := by
  unfold PolynomialPresentation.IsInclusion at hf hg
  obtain ⟨-, hcf, hmf⟩ := hf
  obtain ⟨-, hcg, hmg⟩ := hg
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext ?_
  refine of336_pi_ext T U r (f.f r).hom (g.f r).hom (hcf r) (hcg r) fun J z ↦ ?_
  obtain ⟨⟨p, t⟩, hpt⟩ := IsLocalization.mk'_surjective (scalarDenoms P[T.vars]) z.val
  obtain ⟨w, hw1, hw2⟩ := hmf z p t hpt.symm
  obtain ⟨w', hw'1, hw'2⟩ := hmg z p t hpt.symm
  have hu : IsUnit (algebraMap P[U.vars] (Localization (scalarDenoms P[U.vars]))
      (MvPolynomial.rename v t.val)) :=
    IsLocalization.map_units (M := scalarDenoms P[U.vars]) _ ⟨_, of336_rename_mem v t.property⟩
  have hww : w = w' := Subtype.ext (hu.mul_left_cancel (hw1.trans hw'1.symm))
  funext I
  exact (hw2 r J I).trans ((congrArg (fun u ↦ _ • U.data.toCompleted u) hww).trans (hw'2 r J I).symm)

end of336Unique

section of336Wedge
variable {r n : ℕ}

private def of336_wedgeDet (I K : Fin r → Fin n) : S :=
  (Matrix.of fun i j : Fin r ↦ if I i = K j then (1 : S) else 0).det

private theorem of336_wedgeDet_eq_zero {I K : Fin r → Fin n} (t : Fin r) (ht : ∀ s, I s ≠ K t) :
    of336_wedgeDet I K = 0 := by
  rw [of336_wedgeDet]
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s ↦ ?_
  simp only [Matrix.of_apply, ht s, ite_false]
end of336Wedge

section of336Completion

local notation "Ih" => Ideal.span (Set.singleton h)
local notation "restrictBase" => ModuleCat.restrictScalars (algebraMap S Sh)
local notation "baseComplex" =>
  (Functor.mapHomologicalComplex ADII.ToricPresentation.hCompletion (ComplexShape.up ℕ))
local notation "restrictComplex" => (Functor.mapHomologicalComplex restrictBase (ComplexShape.up ℕ))

private theorem of336_complete_pi_of {ι : Type} [Finite ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module S (M i)] (hm : ∀ i, IsAdicComplete Ih (M i)) : IsAdicComplete Ih (∀ i, M i) := by
  let := Fintype.ofFinite ι
  let E := AdicCompletion.piEquivOfFintype Ih M
  have he (x : ∀ i, M i) (i : ι) : E (AdicCompletion.of Ih (∀ i, M i) x) i =
      AdicCompletion.of Ih (M i) (x i) := by
    rw [AdicCompletion.piEquivOfFintype_apply]
    exact AdicCompletion.map_of Ih (LinearMap.proj i : (∀ i, M i) →ₗ[S] M i) x
  apply (AdicCompletion.of_bijective_iff (I := Ih) (M := ∀ i, M i)).1
  constructor
  · intro x y hxy
    funext i
    apply ((AdicCompletion.of_bijective_iff (I := Ih) (M := M i)).2 (hm i)).1
    rw [← he, ← he, hxy]
  · intro y
    choose x hx using fun i ↦
      ((AdicCompletion.of_bijective_iff (I := Ih) (M := M i)).2 (hm i)).2 (E y i)
    exact ⟨x, E.injective (funext fun i ↦ (he x i).trans (hx i))⟩

private def of336_unitOf (M : ModuleCat.{0} S) :
    M ⟶ (restrictBase).obj (ADII.ToricPresentation.hCompletion.obj M) :=
  ModuleCat.ofHom (X := M) (Y := (restrictBase).obj (ADII.ToricPresentation.hCompletion.obj M))
    { toFun := AdicCompletion.of Ih M
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        change AdicCompletion.of Ih M (r • x) = (algebraMap S Sh r) • AdicCompletion.of Ih M x
        rw [IsScalarTower.algebraMap_smul Sh, map_smul] }

private theorem of336_unitOf_comm {M N : ModuleCat.{0} S} (f : M ⟶ N) :
    of336_unitOf M ≫ (restrictBase).map (ADII.ToricPresentation.hCompletion.map f) = f ≫ of336_unitOf N := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact AdicCompletion.map_of Ih f.hom x

private def of336_unitOfComplex (C : CochainComplex (ModuleCat.{0} S) ℕ) :
    C ⟶ (restrictComplex).obj ((baseComplex).obj C) where
  f n := of336_unitOf (C.X n)
  comm' i j _ := of336_unitOf_comm (C.d i j)

private theorem of336_unitOfComplex_iso (C : CochainComplex (ModuleCat.{0} S) ℕ)
    (hC : ∀ n, Function.Bijective (AdicCompletion.of Ih (C.X n))) :
    IsIso (of336_unitOfComplex C) := by
  have h (n : ℕ) : IsIso ((of336_unitOfComplex C).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (hC n)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem of336_quasiIso_completion {C D : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : C ⟶ D) (hC : ∀ n, Function.Bijective (AdicCompletion.of Ih (C.X n)))
    (hD : ∀ n, Function.Bijective (AdicCompletion.of Ih (D.X n))) [QuasiIso f] :
    QuasiIso ((baseComplex).map f) := by
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ restrictBase).1
  have h1 := of336_unitOfComplex_iso C hC
  have h2 := of336_unitOfComplex_iso D hD
  have hcomm : of336_unitOfComplex C ≫ (restrictComplex).map ((baseComplex).map f) =
      f ≫ of336_unitOfComplex D := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact of336_unitOf_comm (f.f n)
  rw [← quasiIso_iff_comp_left (of336_unitOfComplex C) _, hcomm]
  infer_instance

private theorem of336_overHat_isIso {C D : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : C ⟶ D) (hC : ∀ n, Function.Bijective (AdicCompletion.of Ih (C.X n)))
    (hD : ∀ n, Function.Bijective (AdicCompletion.of Ih (D.X n))) [QuasiIso f] :
    IsIso (overHat.map f) := by
  have hq := of336_quasiIso_completion f hC hD
  have he : QuasiIso ((ComplexShape.embeddingUpNat.extendFunctor _).map ((baseComplex).map f)) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).2 hq
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := _)).2 he

private theorem of336_complete_hIdeal (A : Type) [CommRing A] [Algebra S A] (M : Type) [AddCommGroup M]
    [Module A M] [Module S M] [IsScalarTower S A M] (hM : IsAdicComplete (hIdeal A) M) :
    IsAdicComplete Ih M := by
  have hI : Ideal.map (algebraMap S A) Ih = hIdeal A := by
    rw [hIdeal, Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  exact (IsAdicComplete.map_algebraMap_iff Ih M).1 (hI ▸ hM)

end of336Completion

section of336Pullback

private theorem of336_mem_range_succAbove_iff {r n : ℕ} (J : Fin (r+1) ↪o Fin n) (i : Fin (r+1))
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

private theorem of336_not_mem_range_succAbove {r n : ℕ} (J : Fin (r+1) ↪o Fin n) (i : Fin (r+1)) :
    J i ∉ Set.range (i.succAboveOrderEmb.trans J) := by
  rintro ⟨a, ha⟩
  exact Fin.succAbove_ne i a (J.injective ha)

private theorem of336_sum_insert_remove {M : Type*} [AddCommMonoid M] {r n : ℕ} (t : Fin n)
    (G : (Fin r ↪o Fin n) → M) :
    ∑ J : Fin (r+1) ↪o Fin n, ∑ i, (if J i = t then G (i.succAboveOrderEmb.trans J) else 0) =
      ∑ K : Fin r ↪o Fin n, (if t ∉ Set.range K then G K else 0) := by
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ p.2.succAboveOrderEmb.trans p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨J, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hp ⊢
    rw [← hp]
    exact of336_not_mem_range_succAbove J i
  · rintro ⟨J₁, i₁⟩ h₁ ⟨J₂, i₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at h₁ h₂
    simp only at heq
    have hJ : J₁ = J₂ := by
      rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      rw [of336_mem_range_succAbove_iff J₁ i₁, of336_mem_range_succAbove_iff J₂ i₂, h₁, h₂, heq]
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
      have h1 := of336_mem_range_succAbove_iff (s.orderEmbOfFin hs) i x
      rw [Finset.range_orderEmbOfFin, hi] at h1
      have h2 := of336_not_mem_range_succAbove (s.orderEmbOfFin hs) i
      rw [hi] at h2
      simp only [s, Finset.coe_cons, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff] at h1
      by_cases hx : x = t
      · subst hx
        exact iff_of_false h2 hK
      · simpa only [hx, false_or] using h1.symm

private theorem of336_wedgeDet_succ_column {r n : ℕ} (I : Fin (r+1) ↪o Fin n) (K : Fin (r+1) → Fin n)
    (i : Fin (r+1)) :
    of336_wedgeDet I K = ∑ j : Fin (r+1), (-1 : S) ^ (j + i : ℕ) * (if I j = K i then 1 else 0) *
      of336_wedgeDet (j.succAboveOrderEmb.trans I) (K ∘ i.succAbove) := by
  rw [of336_wedgeDet, Matrix.det_succ_column _ i]
  rfl

private theorem of336_sign_cancel (i j : ℕ) : (-1 : S) ^ (j + i) * (-1) ^ i = (-1) ^ j := by
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem of336_pullback_comm_core {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N]
    [Module S N] {nT nU r : ℕ} (v : Fin nT ↪ Fin nU) (E : Fin nU → M →ₗ[S] N)
    (hE : ∀ u, u ∉ Set.range v → E u = 0) (y : (Fin r ↪o Fin nT) → M)
    (I' : Fin (r+1) ↪o Fin nU) :
    ∑ j : Fin (r+1), (-1 : S) ^ (j : ℕ) •
        ∑ K : Fin r ↪o Fin nT, of336_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K) =
      ∑ J' : Fin (r+1) ↪o Fin nT, of336_wedgeDet I' (v ∘ J') •
        ∑ i : Fin (r+1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
  have hR : ∀ J' : Fin (r+1) ↪o Fin nT, of336_wedgeDet I' (v ∘ J') •
      ∑ i : Fin (r+1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
      ∑ j : Fin (r+1), ∑ i : Fin (r+1), ((-1 : S) ^ (j : ℕ) *
        ((if I' j = v (J' i) then 1 else 0) *
          of336_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')))) •
        E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
    intro J'
    rw [Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [of336_wedgeDet_succ_column I' _ i, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (v ∘ J') ∘ i.succAbove = v ∘ (i.succAboveOrderEmb.trans J') := rfl
    have hs (a b : S) : (-1) ^ (j + i : ℕ) * a * b * (-1) ^ (i : ℕ) = (-1) ^ (j : ℕ) * (a * b) := by
      rw [← of336_sign_cancel i j]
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
          of336_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
        if J' i = t then of336_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (I' j) (y (i.succAboveOrderEmb.trans J')) else 0 := by
      intro J' i
      by_cases hJ : J' i = t
      · rw [ite_eq_left hJ, ← ht, hJ, ite_eq_left rfl, one_smul]
      · rw [ite_eq_right hJ, ← ht, ite_eq_right (fun h ↦ hJ (v.injective h).symm), zero_smul]
    simp only [hterm]
    rw [of336_sum_insert_remove t (fun K ↦ of336_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K))]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hK : t ∈ Set.range K
    · obtain ⟨a, ha⟩ := hK
      rw [ite_eq_right (fun h ↦ h ⟨a, ha⟩), of336_wedgeDet_eq_zero a (fun s hs ↦ hIu s (by
        rw [hs, Function.comp_apply, ha, ht])), zero_smul]
    · rw [ite_eq_left hK]
  · have hE0 := hE _ hu
    rw [hE0]
    simp only [LinearMap.zero_apply, smul_zero, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun J' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [ite_eq_right (fun h ↦ hu ⟨_, h.symm⟩), zero_smul]

end of336Pullback

section of336Jackson
open Masullo.ADII (qInt)

private theorem of336_jackson_monomial {e : ℕ} (i : Fin e) (m : Fin e →₀ ℕ) (a : S) :
    ADII.jacksonPolynomial i (MvPolynomial.monomial m a) =
      qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) a :=
  Finsupp.lsum_single S (fun d : Fin e →₀ ℕ ↦
    qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m a

private theorem of336_mapDomain_tsub_single {a b : ℕ} (v : Fin a ↪ Fin b) (t : Fin a)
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

private theorem of336_jackson_rename {a b : ℕ} (v : Fin a ↪ Fin b) (t : Fin a) (p : P[a]) :
    ADII.jacksonPolynomial (v t) (MvPolynomial.rename v p) =
      MvPolynomial.rename v (ADII.jacksonPolynomial t p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.rename_monomial, of336_jackson_monomial, of336_jackson_monomial, map_smul,
      MvPolynomial.rename_monomial, Finsupp.mapDomain_apply_of_injective v.injective, of336_mapDomain_tsub_single]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

private theorem of336_jackson_rename_eq_zero {a b : ℕ} (v : Fin a ↪ Fin b) (u : Fin b)
    (hu : u ∉ Set.range v) (p : P[a]) :
    ADII.jacksonPolynomial u (MvPolynomial.rename v p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.rename_monomial, of336_jackson_monomial, Finsupp.mapDomain_of_notMem_range _ _ hu,
      ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty, zero_smul]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]

private theorem of336_jd_apply {k : ℕ} {A : Type*} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (b : ℕ) (y : (Fin b ↪o Fin k) → A) (I : Fin (b+1) ↪o Fin k) :
    ADII.jacksonDifferential D b y I =
      ∑ j : Fin (b+1), (-1 : S) ^ (j : ℕ) • D (I j) (y (j.succAboveOrderEmb.trans I)) := by
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul S]
  push_cast
  rfl
end of336Jackson

section of336Lambda
open MvPolynomial TauCeti


private theorem of336_map_lambda_of_adams {A B : Type*} [CommRing A] [CommRing B]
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

private theorem of336_rename_lambda {R₁ R₂ : Type*} [CommRing R₁] [Algebra S R₁]
    [CommRing R₂] [Algebra S R₂] (T : PolynomialPresentation R₁)
    (W : PolynomialPresentation R₂) (v : Fin T.vars → Fin W.vars) (n : ℕ) (x : P[T.vars]) :
    rename v (T.data.lambda.lambda n x) = W.data.lambda.lambda n (rename v x) := by
  apply of336_map_lambda_of_adams (rename v).toRingHom _ n x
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


end of336Lambda

section of336Dvd
open Masullo.ADII (qInt)

private theorem of336_h_dvd_qInt (k : ℕ) : h ∣ qInt k - (k : S) := by
  rw [Masullo.ADII.qInt_eq_sum]
  have : ((k : ℕ) : S) = ∑ i ∈ Finset.range k, (1 : S) := by simp
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have := sub_dvd_pow_sub_pow (Polynomial.X : S) 1 i
  rwa [one_pow] at this

private theorem of336_h_dvd_d (N : ℕ) : h ∣ Masullo.ADII.d N - (N.factorial : S) := by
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
    exact (ih.mul_right _).add ((of336_h_dvd_qInt (N+1)).mul_left _)

end of336Dvd

section of336Colon
open Masullo.ADII (qInt)
open scoped Pointwise
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R] (U : Presentation A R)
local notation "L" => Localization (scalarDenoms A)
local notation "ι" => algebraMap A L
local notation "hA" => algebraMap S A h

private theorem of336_mixed_update (ν : Fin U.arity → ℕ) (j : Fin U.arity) (t : ℕ) :
    U.mixed (Function.update ν j t) = U.power t (ι (U.equation j)) *
      ∏ i ∈ Finset.univ.erase j, U.power (ν i) (ι (U.equation i)) := by
  rw [Presentation.mixed, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem of336_one_step (ν : Fin U.arity → ℕ) (j : Fin U.arity) :
    ∃ y : U.mixedSpan, U.equation j • U.generator ν -
      ((ν j + 1 : ℕ) : A) • U.generator (Function.update ν j (ν j + 1)) = hA • y := by
  set f := U.equation j
  set k := ν j + 1
  have hf : f ∈ RingHom.ker U.ε.toRingHom := U.generates ▸ Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨e, he⟩ := of336_h_dvd_qInt k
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
    exact of336_mixed_update U ν j (ν j)
  have hq : ι (algebraMap S A (qInt k)) - ι ((k : ℕ) : A) = ι hA * ι (algebraMap S A e) := by
    rw [← map_mul, ← map_mul, ← map_natCast (algebraMap S A), ← map_sub, ← map_sub, he]
  simp only [of336_mixed_update, hmν]
  simp only [← mul_assoc, ← Finset.sum_mul]
  set Rr := ∏ i ∈ Finset.univ.erase j, U.power (ν i) (ι (U.equation i))
  linear_combination (-Rr) * hrec + (U.power k (ι f) * Rr) * hq

private theorem of336_iter (ν : Fin U.arity → ℕ) (j : Fin U.arity) (t : ℕ) :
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
    obtain ⟨z, hz⟩ := of336_one_step U (Function.update ν j (ν j + t)) j
    rw [Function.update_self, Function.update_idem] at hz
    refine ⟨(((ν j + t).descFactorial t : ℕ) : A) • z + U.equation j • y, ?_⟩
    rw [← add_assoc, Nat.succ_descFactorial_succ, Nat.cast_mul]
    linear_combination (norm := module) U.equation j • hy +
      (((ν j + t).descFactorial t : ℕ) : A) • hz

private theorem of336_pow_generator_mem (ν : Fin U.arity → ℕ) (j : Fin U.arity) (N : ℕ) :
    U.equation j ^ N • U.generator ν ∈ U.level 1 N := by
  obtain ⟨y, hy⟩ := of336_iter U ν j N
  set γ := U.generator (Function.update ν j (ν j + N))
  have hγ : γ ∈ U.tail N := by
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    have := Finset.single_le_sum (f := Function.update ν j (ν j + N)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
    rw [Function.update_self] at this
    exact le_trans (Nat.le_add_left _ _) this
  obtain ⟨e, he⟩ := of336_h_dvd_d N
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

private theorem of336_pow_mem (j : Fin U.arity) (N : ℕ) (a : U.mixedSpan) :
    U.equation j ^ N • a ∈ U.level 1 N := by
  obtain ⟨z, hz⟩ := a
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ν, rfl⟩ := hx
    exact of336_pow_generator_mem U ν j N
  | zero => rw [show (⟨0, _⟩ : U.mixedSpan) = 0 from rfl, smul_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, Submodule.add_mem _ hx hy⟩ : U.mixedSpan) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl,
      smul_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx =>
    rw [show (⟨c • x, Submodule.smul_mem _ c hx⟩ : U.mixedSpan) = c • ⟨x, hx⟩ from rfl,
      smul_comm]
    exact Submodule.smul_mem _ _ ihx

private theorem of336_pow_colon (j : Fin U.arity) (N m : ℕ) :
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
    obtain ⟨w, hw, w', hw', hww⟩ := Submodule.mem_sup.mp (of336_pow_mem U j N u')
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

private theorem of336_exists_pow_colon (m N : ℕ) :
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
    exact ⟨N * m, of336_pow_colon U j N m⟩
  · rw [← U.generates]
    exact Submodule.FG.sup (Submodule.fg_span (Set.finite_singleton _))
      (Submodule.fg_span (Set.finite_range _))


end of336Colon

section of336Envelope
variable {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
  (T : PolynomialPresentation R) (U : PolynomialPresentation Q) (v : Fin T.vars → Fin U.vars)
local notation "LT" => Localization (scalarDenoms P[T.vars])
local notation "LU" => Localization (scalarDenoms P[U.vars])
local notation "ιT" => algebraMap P[T.vars] LT
local notation "ιU" => algebraMap P[U.vars] LU

/-- Renaming of variables on the localized polynomial rings. -/
private def of336_loc : LT →+* LU :=
  IsLocalization.map (M := scalarDenoms P[T.vars]) (T := scalarDenoms P[U.vars]) LU
    (MvPolynomial.rename v (R := S)).toRingHom (fun _ hx ↦ of336_rename_mem v hx)

private theorem of336_loc_alg (p : P[T.vars]) :
    of336_loc T U v (ιT p) = ιU (MvPolynomial.rename v p) :=
  IsLocalization.map_eq (M := scalarDenoms P[T.vars]) (T := scalarDenoms P[U.vars])
    (fun _ hx ↦ of336_rename_mem v hx) p

private theorem of336_loc_mk (p : P[T.vars]) (s : scalarDenoms P[T.vars]) :
    of336_loc T U v (IsLocalization.mk' LT p s) =
      IsLocalization.mk' LU (MvPolynomial.rename v p)
        (⟨_, of336_rename_mem v s.property⟩ : scalarDenoms P[U.vars]) :=
  IsLocalization.map_mk' (M := scalarDenoms P[T.vars]) (T := scalarDenoms P[U.vars])
    (fun _ hx ↦ of336_rename_mem v hx) p s

private theorem of336_rename_algebraMap (c : S) :
    MvPolynomial.rename v (algebraMap S P[T.vars] c) = algebraMap S P[U.vars] c :=
  (MvPolynomial.rename v (R := S)).commutes c

private theorem of336_qInt_unit {n : ℕ} (hn : 0 < n) :
    IsUnit (ιU (algebraMap S P[U.vars] (Masullo.ADII.qInt n))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact IsLocalization.map_units (M := scalarDenoms P[U.vars]) LU
    ⟨_, Submonoid.subset_closure ⟨k, rfl⟩⟩

private theorem of336_loc_power (x : P[T.vars]) (hx : x ∈ RingHom.ker T.data.ε.toRingHom)
    (hx' : MvPolynomial.rename v x ∈ RingHom.ker U.data.ε.toRingHom) (n : ℕ) :
    of336_loc T U v (T.data.power n (ιT x)) =
      U.data.power n (ιU (MvPolynomial.rename v x)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [T.data.power_zero, U.data.power_zero, map_one]
    refine (of336_qInt_unit U hn).mul_left_cancel ?_
    have e := congrArg (of336_loc T U v) (T.data.power_rec x hx hn)
    rw [map_mul, of336_loc_alg, of336_rename_algebraMap, map_sum] at e
    rw [e, U.data.power_rec _ hx' hn]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_Icc.mp hj).1
    rw [map_mul, of336_loc_alg, ih (n - j) (by omega), map_mul (MvPolynomial.rename v), map_pow,
      of336_rename_algebraMap, of336_rename_lambda T U v]

/-- The product of corrected powers attached to a finite family of exponents and equations. -/
private def of336_prod (m : Multiset (ℕ × P[U.vars])) : LU :=
  (m.map fun z ↦ U.data.power z.1 (ιU z.2)).prod

/-- Products of corrected powers of the family `M` with total weight at least `w`. -/
private def of336_fil (M : Multiset P[U.vars]) (w : ℕ) : Submodule P[U.vars] LU :=
  Submodule.span _ {y | ∃ m : Multiset (ℕ × P[U.vars]), m.map Prod.snd = M ∧
    w ≤ (m.map Prod.fst).sum ∧ y = of336_prod U m}

private theorem of336_fil_mul {M N : Multiset P[U.vars]} {a b : ℕ} {x y : LU}
    (hx : x ∈ of336_fil U M a) (hy : y ∈ of336_fil U N b) : x * y ∈ of336_fil U (M + N) (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [of336_fil, of336_fil, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨m, hm, hma, rfl⟩, _, ⟨n, hn, hnb, rfl⟩, rfl⟩
  refine ⟨m + n, ?_, ?_, ?_⟩
  · rw [Multiset.map_add, hm, hn]
  · rw [Multiset.map_add, Multiset.sum_add]
    exact Nat.add_le_add hma hnb
  · simp only [of336_prod, Multiset.map_add, Multiset.prod_add]

private theorem of336_fil_mono {M N : Multiset P[U.vars]} (h : M ≤ N) (w : ℕ) :
    of336_fil U M w ≤ of336_fil U N w := by
  obtain ⟨K, rfl⟩ := Multiset.le_iff_exists_add.mp h
  refine Submodule.span_mono ?_
  rintro _ ⟨m, hm, hw, rfl⟩
  refine ⟨m + K.map fun x ↦ (0, x), ?_, ?_, ?_⟩
  · rw [Multiset.map_add, hm, Multiset.map_map]
    exact congrArg (M + ·) (Multiset.map_id' K)
  · rw [Multiset.map_add, Multiset.sum_add]
    exact hw.trans (Nat.le_add_right _ _)
  · simp only [of336_prod, Multiset.map_add, Multiset.prod_add, Multiset.map_map,
      Function.comp_apply, U.data.power_zero, Multiset.map_const', Multiset.prod_replicate, one_pow,
      mul_one]

private theorem of336_power_zero_arg (n : ℕ) : U.data.power n (ιU 0) = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [U.data.power_zero, ite_eq_left rfl]
  rw [ite_eq_right hn.ne']
  refine (of336_qInt_unit U hn).mul_left_cancel ?_
  rw [U.data.power_rec 0 (zero_mem _) hn, mul_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj' := (Finset.mem_Icc.mp hj).1
  rw [U.data.lambda.lambda_apply_zero, ite_eq_right (by omega), mul_zero, map_zero, zero_mul]

private theorem of336_power_sum (G : Multiset P[U.vars])
    (hG : ∀ x ∈ G, x ∈ RingHom.ker U.data.ε.toRingHom) (n : ℕ) :
    U.data.power n (ιU G.sum) ∈ of336_fil U G n := by
  induction G using Multiset.induction_on generalizing n with
  | empty =>
    rw [Multiset.sum_zero, of336_power_zero_arg]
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
    have h1 : U.data.power i (ιU a) ∈ of336_fil U {a} i :=
      Submodule.subset_span ⟨{(i, a)}, rfl, le_rfl, by
        simp only [of336_prod, Multiset.map_singleton, Multiset.prod_singleton]⟩
    have h2 := of336_fil_mul U h1 (ih hG' (n - i))
    rwa [Nat.add_sub_cancel' (by omega), Multiset.singleton_add] at h2

private theorem of336_prod_group (LL : Multiset (Multiset P[U.vars]))
    (hL : ∀ G ∈ LL, ∀ x ∈ G, x ∈ RingHom.ker U.data.ε.toRingHom)
    (m : Multiset (ℕ × P[U.vars])) (hm : m.map Prod.snd = LL.map Multiset.sum) :
    of336_prod U m ∈ of336_fil U LL.join (m.map Prod.fst).sum := by
  induction LL using Multiset.induction_on generalizing m with
  | empty =>
    rw [Multiset.map_zero, Multiset.map_eq_zero] at hm
    subst hm
    exact Submodule.subset_span ⟨0, rfl, le_rfl, rfl⟩
  | cons G LL ih =>
    rw [Multiset.map_cons] at hm
    obtain ⟨⟨k, x⟩, hz, hzx, hrest⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hm
    have hcons := Multiset.cons_erase hz
    have h1 := of336_power_sum U G (hL G (Multiset.mem_cons_self _ _)) k
    have h2 := ih (fun G' h' ↦ hL G' (Multiset.mem_cons_of_mem h')) _ hrest
    have h3 := of336_fil_mul U h1 h2
    have hx : x = G.sum := hzx
    subst hx
    have he : of336_prod U m = U.data.power k (ιU G.sum) * of336_prod U (m.erase (k, G.sum)) := by
      conv_lhs => rw [← hcons]
      rw [of336_prod, Multiset.map_cons, Multiset.prod_cons]
      rfl
    have hw : (m.map Prod.fst).sum = k + ((m.erase (k, G.sum)).map Prod.fst).sum := by
      conv_lhs => rw [← hcons]
      rw [Multiset.map_cons, Multiset.sum_cons]
    rw [Multiset.join_cons, he, hw]
    exact h3

private theorem of336_list_lift (L : List P[U.vars]) (m : Multiset (ℕ × P[U.vars]))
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

private theorem of336_fil_tail (w : ℕ) :
    of336_fil U (List.ofFn U.data.equation : Multiset P[U.vars]) w ≤
      (U.data.tail w).map U.data.mixedSpan.subtype := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, hw, rfl⟩
  obtain ⟨l, rfl, hl⟩ := of336_list_lift U _ m hm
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
  · rw [of336_prod, Multiset.map_coe, Multiset.prod_coe, hlf, List.map_ofFn, List.prod_ofFn]
    rfl

/-- Each renamed source equation is a sum of target equations, and different source
equations use different entries of the target list. -/
private def of336_Grouped : Prop :=
  ∃ LL : Multiset (Multiset P[U.vars]), LL.map Multiset.sum =
    ((List.ofFn T.data.equation).map (MvPolynomial.rename v) : List P[U.vars]) ∧
    LL.join ≤ (List.ofFn U.data.equation : Multiset P[U.vars])

variable {T U v}

private theorem of336_eq_mem_ker {x : P[U.vars]} (hx : x ∈ List.ofFn U.data.equation) :
    x ∈ RingHom.ker U.data.ε.toRingHom := by
  rw [← U.data.generates]
  exact Ideal.subset_span (List.mem_ofFn.mp hx)

private theorem of336_loc_mixed (H : of336_Grouped T U v) (ν : Fin T.data.arity → ℕ) :
    of336_loc T U v (T.data.mixed ν) ∈
      (U.data.tail (∑ i, ν i)).map U.data.mixedSpan.subtype := by
  obtain ⟨LL, hsum, hle⟩ := H
  have hker : ∀ G ∈ LL, ∀ x ∈ G, x ∈ RingHom.ker U.data.ε.toRingHom := fun G hG x hx ↦
    of336_eq_mem_ker (Multiset.mem_coe.mp (Multiset.mem_of_le hle (Multiset.mem_join.mpr ⟨G, hG, hx⟩)))
  let m : Multiset (ℕ × P[U.vars]) :=
    (List.ofFn fun i ↦ (ν i, MvPolynomial.rename v (T.data.equation i)) : List (ℕ × P[U.vars]))
  have hm : m.map Prod.snd = LL.map Multiset.sum := by
    rw [hsum, Multiset.map_coe, List.map_ofFn, List.map_ofFn]
    rfl
  have hw : (m.map Prod.fst).sum = ∑ i, ν i := by
    rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  have h := of336_fil_tail U _ (of336_fil_mono U hle _ (of336_prod_group U LL hker m hm))
  rw [hw] at h
  have he : of336_loc T U v (T.data.mixed ν) = of336_prod U m := by
    rw [Presentation.mixed, map_prod, of336_prod, Multiset.map_coe, Multiset.prod_coe,
      List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine of336_loc_power T U v _ (of336_eq_mem_ker (List.mem_ofFn.mpr ⟨i, rfl⟩)) ?_ _
    have hi : MvPolynomial.rename v (T.data.equation i) ∈ LL.map Multiset.sum := by
      rw [hsum]
      exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩)
    obtain ⟨G, hG, hGs⟩ := Multiset.mem_map.mp hi
    rw [← hGs]
    exact multiset_sum_mem _ (hker G hG)
  rwa [he]

private theorem of336_loc_smul (p : P[T.vars]) (z : LT) :
    of336_loc T U v (p • z) = MvPolynomial.rename v p • of336_loc T U v z := by
  rw [Algebra.smul_def, map_mul, of336_loc_alg, Algebra.smul_def]

private theorem of336_loc_mem (H : of336_Grouped T U v) (z : T.data.mixedSpan) :
    of336_loc T U v z.val ∈ U.data.mixedSpan := by
  obtain ⟨z, hz⟩ := z
  dsimp only
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ν, rfl⟩ := hx
    obtain ⟨y, -, hy⟩ := of336_loc_mixed H ν
    exact hy ▸ y.property
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul p x _ hx => rw [of336_loc_smul]; exact Submodule.smul_mem _ _ hx

/-- Renaming on the algebraic mixed spans. -/
private def of336_span (H : of336_Grouped T U v) :
    T.data.mixedSpan →ₛₗ[(MvPolynomial.rename v (R := S)).toRingHom] U.data.mixedSpan where
  toFun z := ⟨of336_loc T U v z.val, of336_loc_mem H z⟩
  map_add' x y := Subtype.ext (map_add (of336_loc T U v) x.val y.val)
  map_smul' p x := Subtype.ext (of336_loc_smul p x.val)

private theorem of336_span_val (H : of336_Grouped T U v) (z : T.data.mixedSpan) :
    (of336_span H z).val = of336_loc T U v z.val := rfl

private theorem of336_span_tail (H : of336_Grouped T U v) (N : ℕ) :
    T.data.tail N ≤ (U.data.tail N).comap (of336_span H) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ν, hν, rfl⟩
  obtain ⟨y, hy, hyz⟩ := of336_loc_mixed H ν
  have he : of336_span H (T.data.generator ν) = y := Subtype.ext hyz.symm
  have ht : U.data.tail (∑ i, ν i) ≤ U.data.tail N :=
    Submodule.span_mono (Set.image_mono fun ν' (h : ∑ i, ν i ≤ ∑ i, ν' i) ↦ show N ≤ _ from le_trans hν h)
  exact Submodule.mem_comap.mpr (he ▸ ht hy)

private theorem of336_span_level (H : of336_Grouped T U v) (m N : ℕ) :
    T.data.level m N ≤ (U.data.level m N).comap (of336_span H) := by
  have hc (c : S) (x : T.data.mixedSpan) : of336_span H (algebraMap S P[T.vars] c • x) =
      algebraMap S P[U.vars] c • of336_span H x := by
    rw [LinearMap.map_smulₛₗ]
    exact congrArg (· • of336_span H x) (of336_rename_algebraMap T U v c)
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
    exact Submodule.smul_mem_pointwise_smul _ _ _ (of336_span_tail H N hy)

/-- Renaming on the two-precision completion. -/
private def of336_coeff (H : of336_Grouped T U v) :
    T.data.completedModule →ₗ[S] U.data.completedModule where
  toFun x := ⟨fun n ↦ Submodule.mapQ _ _ (of336_span H) (of336_span_level H (n+1) (n+1)) (x.val n), by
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
    change Submodule.mapQ _ _ (of336_span H) (of336_span_level H (n+1) (n+1)) (c • x.val n) =
      c • Submodule.mapQ _ _ (of336_span H) (of336_span_level H (n+1) (n+1)) (x.val n)
    rw [← algebraMap_smul P[T.vars] c (x.val n), LinearMap.map_smulₛₗ,
      ← algebraMap_smul P[U.vars] c]
    exact congrArg (· • _) (of336_rename_algebraMap T U v c)

private theorem of336_coeff_cont (H : of336_Grouped T U v) (n : ℕ) (x : T.data.completedModule)
    (hx : x.val n = 0) : (of336_coeff H x).val n = 0 := by
  change Submodule.mapQ _ _ (of336_span H) (of336_span_level H (n+1) (n+1)) (x.val n) = 0
  rw [hx, map_zero]

private theorem of336_coeff_of (H : of336_Grouped T U v) (z : T.data.mixedSpan) :
    of336_coeff H (T.data.toCompleted z) = U.data.toCompleted (of336_span H z) := rfl

private theorem of336_coeff_ext (F G : T.data.completedModule →ₗ[S] U.data.completedModule)
    (hF : ∀ n, ∃ k, ∀ x, x.val k = 0 → (F x).val n = 0)
    (hG : ∀ n, ∃ k, ∀ x, x.val k = 0 → (G x).val n = 0)
    (h : ∀ z, F (T.data.toCompleted z) = G (T.data.toCompleted z)) : F = G := by
  refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨a, ha⟩ := hF n
  obtain ⟨b, hb⟩ := hG n
  obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ (x.val (max a b))
  have hd' : (x - T.data.toCompleted d).val (max a b) = 0 := sub_eq_zero.mpr hd.symm
  have e1 := ha _ (of336_val_eq_zero_of_le T _ (le_max_left a b) hd')
  have e2 := hb _ (of336_val_eq_zero_of_le T _ (le_max_right a b) hd')
  rw [map_sub] at e1 e2
  have e1' : (F x).val n = (F (T.data.toCompleted d)).val n := sub_eq_zero.mp e1
  have e2' : (G x).val n = (G (T.data.toCompleted d)).val n := sub_eq_zero.mp e2
  rw [e1', e2', h]

private theorem of336_coeff_partial (H : of336_Grouped T U v) (hv : Function.Injective v)
    (t : Fin T.vars) : of336_coeff H ∘ₗ T.partialOp t = U.partialOp (v t) ∘ₗ of336_coeff H := by
  obtain ⟨hT, hTc⟩ := T.partialOp_spec t
  obtain ⟨hU, hUc⟩ := U.partialOp_spec (v t)
  refine of336_coeff_ext _ _ (fun n ↦ ?_) (fun n ↦ ?_) fun z ↦ ?_
  · obtain ⟨k, hk⟩ := hTc n
    exact ⟨k, fun x hx ↦ of336_coeff_cont H n _ (hk x hx)⟩
  · obtain ⟨k, hk⟩ := hUc n
    exact ⟨k, fun x hx ↦ hk _ (of336_coeff_cont H k x hx)⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hT, of336_coeff_of, of336_coeff_of, hU]
    refine congrArg U.data.toCompleted (Subtype.ext ?_)
    change of336_loc T U v (localPartial t z.val) = localPartial (v t) (of336_loc T U v z.val)
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.mk'_surjective (scalarDenoms P[T.vars]) z.val
    rw [← hps]
    dsimp only
    rw [of336_loc_mk, localPartial_fraction, localPartial_fraction, of336_loc_mk]
    exact congrArg (fun x ↦ IsLocalization.mk' LU x _) (of336_jackson_rename ⟨v, hv⟩ t p).symm

private theorem of336_partial_coeff_zero (H : of336_Grouped T U v) (hv : Function.Injective v)
    (u : Fin U.vars) (hu : u ∉ Set.range v) : U.partialOp u ∘ₗ of336_coeff H = 0 := by
  obtain ⟨hU, hUc⟩ := U.partialOp_spec u
  refine of336_coeff_ext _ _ (fun n ↦ ?_) (fun n ↦ ⟨0, fun x _ ↦ rfl⟩) fun z ↦ ?_
  · obtain ⟨k, hk⟩ := hUc n
    exact ⟨k, fun x hx ↦ hk _ (of336_coeff_cont H k x hx)⟩
  · rw [LinearMap.comp_apply, of336_coeff_of, hU, LinearMap.zero_apply, ← map_zero U.data.toCompleted]
    refine congrArg U.data.toCompleted (Subtype.ext ?_)
    change localPartial u (of336_loc T U v z.val) = 0
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.mk'_surjective (scalarDenoms P[T.vars]) z.val
    rw [← hps]
    dsimp only
    rw [of336_loc_mk, localPartial_fraction]
    exact (congrArg (fun x ↦ IsLocalization.mk' LU x _)
      (of336_jackson_rename_eq_zero ⟨v, hv⟩ u hu p)).trans (IsLocalization.mk'_zero _)

/-- The induced map on forms in degree `r`. -/
private def of336_form (H : of336_Grouped T U v) (r : ℕ) :
    ((Fin r ↪o Fin T.vars) → T.data.completedModule) →ₗ[S]
      ((Fin r ↪o Fin U.vars) → U.data.completedModule) :=
  LinearMap.pi fun I ↦ ∑ K : Fin r ↪o Fin T.vars,
    of336_wedgeDet I (v ∘ K) • (of336_coeff H ∘ₗ LinearMap.proj K)

private theorem of336_form_apply (H : of336_Grouped T U v) (r : ℕ)
    (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) (I : Fin r ↪o Fin U.vars) :
    of336_form H r y I = ∑ K : Fin r ↪o Fin T.vars, of336_wedgeDet I (v ∘ K) • of336_coeff H (y K) := by
  simp only [of336_form, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem of336_form_comm (H : of336_Grouped T U v) (hv : Function.Injective v) (r : ℕ)
    (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) :
    ADII.jacksonDifferential U.partialOp r (of336_form H r y) =
      of336_form H (r+1) (ADII.jacksonDifferential T.partialOp r y) := by
  funext I'
  rw [of336_jd_apply, of336_form_apply]
  simp only [of336_form_apply, of336_jd_apply, map_sum, map_smul]
  have hΦ (t : Fin T.vars) (x : T.data.completedModule) :
      of336_coeff H (T.partialOp t x) = (U.partialOp (v t) ∘ₗ of336_coeff H) x := by
    rw [← of336_coeff_partial H hv]
    rfl
  simp only [hΦ]
  exact of336_pullback_comm_core ⟨v, hv⟩ (fun u ↦ U.partialOp u ∘ₗ of336_coeff H)
    (of336_partial_coeff_zero H hv) y I'

private theorem of336_complex_d {R : Type*} [CommRing R] [Algebra S R]
    (W : PolynomialPresentation R) (r : ℕ) :
    W.complex.d r (r+1) = ModuleCat.ofHom (ADII.jacksonDifferential W.partialOp r) := by
  simp only [PolynomialPresentation.complex, ADII.jacksonComplex, CochainComplex.of_d]

/-- Existence of the strict inclusion for a grouped family of equations. -/
private theorem of336_exists_inclusion (H : of336_Grouped T U v) (hv : Function.Injective v) :
    ∃ f : T.complex ⟶ U.complex, T.IsInclusion U v f ∧
      ∀ r (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) (I : Fin r ↪o Fin U.vars),
        f.f r y I = ∑ K : Fin r ↪o Fin T.vars, of336_wedgeDet I (v ∘ K) • of336_coeff H (y K) := by
  let f : T.complex ⟶ U.complex := CochainComplex.ofHom
    (fun r ↦ ModuleCat.ofHom (of336_form H r)) (fun r ↦ by
      rw [of336_complex_d, of336_complex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun y ↦ (of336_form_comm H hv r y).symm))
  have hf (r : ℕ) (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) (I : Fin r ↪o Fin U.vars) :
      f.f r y I = ∑ K : Fin r ↪o Fin T.vars, of336_wedgeDet I (v ∘ K) • of336_coeff H (y K) := of336_form_apply H r y I
  refine ⟨f, ?_, hf⟩
  unfold PolynomialPresentation.IsInclusion
  refine ⟨hv, fun r k ↦ ⟨k, fun x hx I ↦ ?_⟩, fun z p s hz ↦ ⟨of336_span H z, ?_, fun r J I ↦ ?_⟩⟩
  · refine (congrArg (fun t : U.data.completedModule ↦ t.val k) (hf r x I)).trans ?_
    have h0 (K : Fin r ↪o Fin T.vars) : (of336_coeff H (x K)).val k = 0 :=
      of336_coeff_cont H k _ (hx K)
    have hs : ∀ s : Finset (Fin r ↪o Fin T.vars),
        (∑ K ∈ s, of336_wedgeDet I (v ∘ K) • of336_coeff H (x K)).val k = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine (congrArg₂ (· + ·) ?_ ih).trans (add_zero _)
        exact (congrArg (of336_wedgeDet I (v ∘ a) • ·) (h0 a)).trans (smul_zero _)
    exact hs _
  · rw [of336_span_val, hz, of336_loc_mk]
    exact IsLocalization.mk'_spec' LU (MvPolynomial.rename v p)
      (⟨_, of336_rename_mem v s.property⟩ : scalarDenoms P[U.vars])
  · refine (hf r _ I).trans ?_
    refine (Finset.sum_eq_single_of_mem J (Finset.mem_univ _) fun K _ hK ↦ ?_).trans ?_
    · rw [ite_eq_right hK, map_zero, smul_zero]
    · rw [ite_eq_left rfl]
      rfl

end of336Envelope

section of336Jacobian
open MvPolynomial

/-- Two étale charts on a nonzero algebra have the same number of coordinates. -/
private theorem of336_chart_dim {R : Type} [CommRing R] [Algebra S R] [Nontrivial R] {a b : ℕ}
    (g : Chart S R a) (g' : Chart S R b) : a = b := by
  have key {d : ℕ} (f : Chart S R d) : Nonempty (Module.Basis (Fin d) R (Ω[R⁄S])) := by
    let : Algebra P[d] R := f.map.toRingHom.toAlgebra
    have : Algebra.Etale P[d] R := f.etale.toAlgebra
    have : IsScalarTower S P[d] R := IsScalarTower.of_algHom f.map
    exact ⟨((KaehlerDifferential.mvPolynomialBasis S (Fin d)).baseChange R).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S P[d] R)⟩
  obtain ⟨B⟩ := key g
  obtain ⟨B'⟩ := key g'
  simpa only [Fintype.card_fin] using Fintype.card_congr (B.indexEquiv B')

/-- The relative Jacobian of a square presentation over an étale chart is invertible. -/
private theorem of336_jacobian {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d)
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

end of336Jacobian

section of336Natural
variable {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
  {T : PolynomialPresentation R} {U : PolynomialPresentation Q}

/-- The coefficient map of a polynomial presentation is continuous. -/
private theorem of336_coeffMap_cont (T : PolynomialPresentation R) (n : ℕ) :
    ∃ r, ∀ x : AdicCompletion T.ordinaryIdeal P[T.vars], x.val r = 0 → (T.coeffMap x).val n = 0 := by
  obtain ⟨r, hr⟩ := of336_exists_pow_colon T.data (n+1) (n+1)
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

private theorem of336_map_cont {A B : Type*} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]
    {I : Ideal A} {I' : Ideal B} (f : A →ₐ[S] B) (hf : I ≤ I'.comap f) (n : ℕ)
    (x : AdicCompletion I A) (hx : x.val n = 0) : (AdicCompletion.mapₐ f hf x).val n = 0 := by
  have hle : I' ^ n ≤ I' ^ n • ⊤ := by rw [smul_eq_mul, Ideal.mul_top]
  have hge : I ^ n • ⊤ ≤ I ^ n := by rw [smul_eq_mul, Ideal.mul_top]
  have h1 := AdicCompletion.factor_evalₐ_eq_eval I' (AdicCompletion.mapₐ f hf x) hle
  have h2 := AdicCompletion.factor_eval_eq_evalₐ I x hge
  rw [AdicCompletion.eval_apply] at h1 h2
  rw [hx, map_zero] at h2
  rw [← h1, AdicCompletion.evalₐ_mapₐ, ← h2, map_zero, map_zero]

private theorem of336_adic_val_zero_of_le {A : Type*} [CommRing A] {I : Ideal A}
    (x : AdicCompletion I A) {m n : ℕ} (hmn : m ≤ n) (hx : x.val n = 0) : x.val m = 0 := by
  rw [← x.property hmn, hx, map_zero]

variable {φ : R →ₐ[S] Q} (l : ParameterLift T U φ)

/-- The envelope map and the ordinary map agree through the coefficient maps. -/
private theorem of336_coeff_natural (H : of336_Grouped T U l.vars)
    (x : AdicCompletion T.ordinaryIdeal P[T.vars]) :
    of336_coeff H (T.coeffMap x) = U.coeffMap (l.ordinaryMap x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨a, ha⟩ := of336_coeffMap_cont T n
  obtain ⟨b, hb⟩ := of336_coeffMap_cont U n
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective _ (x.val (max a b))
  set y := algebraMap P[T.vars] (AdicCompletion T.ordinaryIdeal P[T.vars]) p with hy
  have hxy : (x - y).val (max a b) = 0 := by
    rw [AdicCompletion.val_sub_apply, ← hp]
    exact sub_self _
  have e1 : (of336_coeff H (T.coeffMap (x - y))).val n = 0 :=
    of336_coeff_cont H n _ (ha _ (of336_adic_val_zero_of_le _ (le_max_left a b) hxy))
  have e2 : (U.coeffMap (l.ordinaryMap (x - y))).val n = 0 :=
    hb _ (of336_map_cont _ _ b _ (of336_adic_val_zero_of_le _ (le_max_right a b) hxy))
  rw [map_sub, map_sub] at e1 e2
  have hyy : of336_coeff H (T.coeffMap y) = U.coeffMap (l.ordinaryMap y) := by
    have h1 : l.ordinaryMap (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.rename l.vars p) := by
      rw [ParameterLift.ordinaryMap, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
        AdicCompletion.mapₐ_of, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]
    rw [hy, h1, T.ordinary_maps_spec.1, U.ordinary_maps_spec.1, PolynomialPresentation.coeff,
      PolynomialPresentation.coeff, of336_coeff_of]
    refine congrArg U.data.toCompleted (Subtype.ext ?_)
    change of336_loc T U l.vars (p • T.data.mixed fun _ ↦ 0) =
      MvPolynomial.rename l.vars p • U.data.mixed fun _ ↦ 0
    rw [of336_loc_smul, T.data.mixed_zero, U.data.mixed_zero, map_one]
  have e1' : (of336_coeff H (T.coeffMap x)).val n = (of336_coeff H (T.coeffMap y)).val n :=
    sub_eq_zero.mp e1
  have e2' : (U.coeffMap (l.ordinaryMap x)).val n = (U.coeffMap (l.ordinaryMap y)).val n :=
    sub_eq_zero.mp e2
  rw [e1', e2', hyy]

private theorem of336_map_f_apply (r : ℕ) (y : T.ordinaryComplex.X r) (I : Fin r ↪o Fin U.vars) :
    (l.map.f r).hom y I = ∑ K : Fin r ↪o Fin T.vars,
      of336_wedgeDet I (l.vars ∘ K) • l.ordinaryMap (y K) := by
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
private theorem of336_k_natural (H : of336_Grouped T U l.vars) (u : T.complex ⟶ U.complex)
    (hu : T.IsInclusion U l.vars u) : T.k ≫ u = l.map ≫ U.k := by
  obtain ⟨f, hf, hfa⟩ := of336_exists_inclusion H l.vars.injective
  obtain rfl := of336_isInclusion_unique T U _ _ _ hu hf
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
  funext I
  have h1 := hfa r (T.k.f r y) I
  have h2 := U.ordinary_maps_spec.2.2 r (l.map.f r y) I
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [show (l.map.f r y) I = _ from of336_map_f_apply l r y I, map_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [LinearMap.map_smul_of_tower, ← of336_coeff_natural l H, ← T.ordinary_maps_spec.2.2 r y K]

end of336Natural

section of336Roof
variable {R : CommAlgCat.{0} S}

private theorem of336_complete (T : PolynomialPresentation R) (hr : T.data.RegularEquations) (n : ℕ) :
    Function.Bijective (AdicCompletion.of (Ideal.span (Set.singleton h)) (T.complex.X n)) :=
  (AdicCompletion.of_bijective_iff).2
    (of336_complete_pi_of (fun _ : Fin n ↪o Fin T.vars ↦ T.data.completedModule) fun _ ↦
      of336_complete_hIdeal _ _ (Presentation.completed_complete T.data hr))

private theorem of336_complete_chart {d : ℕ} (g : Chart S R d) (n : ℕ) :
    Function.Bijective (AdicCompletion.of (Ideal.span (Set.singleton h)) (g.complex.X n)) :=
  (AdicCompletion.of_bijective_iff).2
    (of336_complete_pi_of (fun _ : Fin n ↪o Fin d ↦ AdicCompletion (hIdeal R) R) fun _ ↦
      of336_complete_hIdeal R _ (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)))

/-- For complete complexes `overHat` detects quasi-isomorphisms. -/
private theorem of336_quasiIso_of_overHat {C D : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : C ⟶ D) (hC : ∀ n, Function.Bijective (AdicCompletion.of (Ideal.span (Set.singleton h)) (C.X n)))
    (hD : ∀ n, Function.Bijective (AdicCompletion.of (Ideal.span (Set.singleton h)) (D.X n)))
    (hf : IsIso (overHat.map f)) : QuasiIso f := by
  let B := Functor.mapHomologicalComplex ADII.ToricPresentation.hCompletion (ComplexShape.up ℕ)
  have he : QuasiIso ((ComplexShape.embeddingUpNat.extendFunctor _).map (B.map f)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := _)).1 hf
  have hq : QuasiIso (B.map f) := (HomologicalComplex.quasiIso_extendMap_iff _ _).1 he
  let r := ModuleCat.restrictScalars (algebraMap S Sh)
  have hq' : QuasiIso ((r.mapHomologicalComplex (ComplexShape.up ℕ)).map (B.map f)) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ r).2 hq
  have h1 := of336_unitOfComplex_iso C hC
  have h2 := of336_unitOfComplex_iso D hD
  have hcomm : of336_unitOfComplex C ≫ (r.mapHomologicalComplex (ComplexShape.up ℕ)).map (B.map f) =
      f ≫ of336_unitOfComplex D := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact of336_unitOf_comm (f.f n)
  rw [← quasiIso_iff_comp_right f (of336_unitOfComplex D), ← hcomm]
  infer_instance

private theorem of336_roof_one {d e : ℕ} {g : Chart S R d} {g' : Chart S R e}
    (T : FramedPresentation g) (W : FramedPresentation g') (v : Fin T.vars → Fin W.vars)
    (hv : Function.Injective v) (hG : of336_Grouped T.toPolynomialPresentation W.toPolynomialPresentation v)
    (hε : ∀ p, W.data.ε (MvPolynomial.rename v p) = T.data.ε p)
    (u : T.complex ⟶ W.complex)
    (hu : T.toPolynomialPresentation.IsInclusion W.toPolynomialPresentation v u) :
    overHat.map (T.j ≫ u) = AffineChart.change g g' ≫ overHat.map W.j := by
  let l : ParameterLift T.toPolynomialPresentation W.toPolynomialPresentation (AlgHom.id S R) :=
    ⟨⟨v, hv⟩, AlgHom.ext hε⟩
  have h1 : AffineChart.change g g' = T.pullback W l :=
    AffineChart.map_of_lift (X := ⟨R,d,g⟩) (Y := ⟨R,e,g'⟩) (AlgHom.id S R) T W l
  have := W.isIso_j
  have h2 : T.k ≫ u = l.map ≫ W.k := of336_k_natural l hG u hu
  have h3 : T.j ≫ u = T.ell ≫ l.map ≫ W.k :=
    (Category.assoc _ _ _).trans (congrArg (T.ell ≫ ·) h2)
  have h4 : T.pullback W l ≫ overHat.map W.j = overHat.map (T.ell ≫ l.map ≫ W.k) :=
    (Category.assoc _ _ _).trans ((congrArg (overHat.map (T.ell ≫ l.map ≫ W.k) ≫ ·)
      (IsIso.inv_hom_id (overHat.map W.j))).trans (Category.comp_id _))
  exact (congrArg (fun x ↦ overHat.map x) h3).trans
    (h4.symm.trans (congrArg (· ≫ overHat.map W.j) h1.symm))

/-- Comparison of two charts through a common presentation carrying a frame. -/
private theorem of336_roof {d e : ℕ} {g : Chart S R d} {g' : Chart S R e}
    (T : FramedPresentation g) (T' : FramedPresentation g') (Q : PolynomialPresentation R)
    (hQ : ∃ W : FramedPresentation g', W.toPolynomialPresentation = Q)
    (v : Fin T.vars → Fin Q.vars) (v' : Fin T'.vars → Fin Q.vars)
    (hG : of336_Grouped T.toPolynomialPresentation Q v)
    (hG' : of336_Grouped T'.toPolynomialPresentation Q v')
    (hε : ∀ p, Q.data.ε (MvPolynomial.rename v p) = T.data.ε p)
    (hε' : ∀ p, Q.data.ε (MvPolynomial.rename v' p) = T'.data.ε p)
    (u : T.complex ⟶ Q.complex) (u' : T'.complex ⟶ Q.complex)
    (hu : T.toPolynomialPresentation.IsInclusion Q v u)
    (hu' : T'.toPolynomialPresentation.IsInclusion Q v' u') :
    AffineChart.change g g' ≫ overHat.map (T'.j ≫ u') = overHat.map (T.j ≫ u) ∧ QuasiIso u := by
  obtain ⟨W, rfl⟩ := hQ
  have hv : Function.Injective v := by
    unfold PolynomialPresentation.IsInclusion at hu; exact hu.1
  have hv' : Function.Injective v' := by
    unfold PolynomialPresentation.IsInclusion at hu'; exact hu'.1
  have h1 := of336_roof_one T W v hv hG hε u hu
  have h2 := of336_roof_one T' W v' hv' hG' hε' u' hu'
  refine ⟨?_, ?_⟩
  · rw [h1, h2]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ overHat.map W.j) (AffineChart.change_cocycle g g' g'))
  · refine of336_quasiIso_of_overHat u (of336_complete _ T.regular) (of336_complete _ W.regular) ?_
    have i1 := W.isIso_j
    have i2 := T.isIso_j
    have i3 := AffineChart.change_isIso g g'
    have i4 : IsIso (overHat.map T.j ≫ overHat.map u) := by
      rw [← Functor.map_comp, h1]
      exact IsIso.comp_isIso' i3 i1
    exact IsIso.of_isIso_comp_left (overHat.map T.j) (overHat.map u)

end of336Roof

section of336Grouping
variable {P : Type*} [AddCommGroup P]

/-- The entries of `M` are sums of disjoint groups of entries of `N`. -/
private def of336_Grp (M N : Multiset P) : Prop :=
  ∃ LL : Multiset (Multiset P), LL.map Multiset.sum = M ∧ LL.join ≤ N

private theorem of336_Grp.of_le {M N : Multiset P} (h : M ≤ N) : of336_Grp M N := by
  refine ⟨M.map fun x ↦ {x}, ?_, ?_⟩
  · rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun x _ ↦ Multiset.sum_singleton x).trans (Multiset.map_id' M)
  · exact (Multiset.sum_map_singleton M).le.trans h

private theorem of336_Grp.add {M N M' N' : Multiset P} (h : of336_Grp M N) (h' : of336_Grp M' N') :
    of336_Grp (M + M') (N + N') := by
  obtain ⟨L, rfl, h2⟩ := h
  obtain ⟨L', rfl, h2'⟩ := h'
  refine ⟨L + L', Multiset.map_add _ _ _, ?_⟩
  rw [Multiset.join_add]
  exact add_le_add h2 h2'

private theorem of336_Grp.mono {M N N' : Multiset P} (h : of336_Grp M N) (hN : N ≤ N') :
    of336_Grp M N' := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨L, h1, h2.trans hN⟩

private theorem of336_Grp_congr {L L' M M' : List P} (h : L = L') (h' : M = M')
    (H : of336_Grp (L' : Multiset P) (M' : Multiset P)) :
    of336_Grp (L : Multiset P) (M : Multiset P) := h ▸ h' ▸ H

private theorem of336_Grp_append {L L' M M' : List P}
    (H : of336_Grp (L : Multiset P) (M : Multiset P))
    (H' : of336_Grp (L' : Multiset P) (M' : Multiset P)) :
    of336_Grp ((L ++ L' : List P) : Multiset P) ((M ++ M' : List P) : Multiset P) := by
  rw [← Multiset.coe_add, ← Multiset.coe_add]
  exact H.add H'

private theorem of336_addCases_comp {X Y : Type*} {a b : ℕ} (F : X → Y) (l : Fin a → X)
    (r : Fin b → X) (l' : Fin a → Y) (r' : Fin b → Y) (hl : ∀ t, F (l t) = l' t)
    (hr : ∀ t, F (r t) = r' t) (t : Fin (a + b)) :
    F (Fin.addCases l r t) = Fin.addCases l' r' t := by
  refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) t
  · rw [Fin.addCases_left, Fin.addCases_left, hl]
  · rw [Fin.addCases_right, Fin.addCases_right, hr]

variable {α : Type*} {d : ℕ} (D : α → Fin d → P)

/-- Consecutive differences along a list. -/
private def of336_diffs (l : List α) : List P :=
  (l.zipWith (fun i j ↦ List.ofFn fun k ↦ D j k - D i k) l.tail).flatten

private theorem of336_diffs_single (a : α) : of336_diffs D [a] = [] := rfl

private theorem of336_diffs_cons (a b : α) (l : List α) :
    (of336_diffs D (a :: b :: l) : Multiset P) =
      Finset.univ.val.map (fun k ↦ D b k - D a k) + (of336_diffs D (b :: l) : Multiset P) := by
  rw [Fin.univ_val_map, Multiset.coe_add]
  rfl

private theorem of336_diffs_keep (c : α) (l l' : List α)
    (IH : ∀ c' l₃, l = c' :: l₃ → ∃ (g : Fin d → Multiset P) (LL : Multiset (Multiset P)),
      (∀ k, (g k).sum = D c' k - D c k) ∧ LL.map Multiset.sum = (of336_diffs D (c' :: l₃) : Multiset P) ∧
      (∑ k, g k) + LL.join ≤ (of336_diffs D (c :: l') : Multiset P)) :
    of336_Grp (of336_diffs D (c :: l) : Multiset P) (of336_diffs D (c :: l') : Multiset P) := by
  cases l with
  | nil => exact .of_le (Multiset.zero_le _)
  | cons c' l₃ =>
    obtain ⟨g, LL, hg, hLL, hle⟩ := IH c' l₃ rfl
    refine ⟨Finset.univ.val.map g + LL, ?_, ?_⟩
    · rw [Multiset.map_add, hLL, of336_diffs_cons, Multiset.map_map]
      exact congrArg (· + _) (Multiset.map_congr rfl fun k _ ↦ hg k)
    · rw [Multiset.join_add]
      exact hle

private theorem of336_diffs_path (l' : List α) : ∀ (b c : α) (l : List α), (c :: l).Sublist l' →
    ∃ (g : Fin d → Multiset P) (LL : Multiset (Multiset P)),
      (∀ k, (g k).sum = D c k - D b k) ∧ LL.map Multiset.sum = (of336_diffs D (c :: l) : Multiset P) ∧
      (∑ k, g k) + LL.join ≤ (of336_diffs D (b :: l') : Multiset P) := by
  induction l' with
  | nil => exact fun b c l h ↦ absurd h (by simp)
  | cons x l' ih =>
    intro b c l h
    rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, h⟩
    · obtain ⟨g, LL, hg, hLL, hle⟩ := ih x c l h
      refine ⟨fun k ↦ (D x k - D b k) ::ₘ g k, LL, fun k ↦ ?_, hLL, ?_⟩
      · rw [Multiset.sum_cons, hg]
        abel
      · rw [of336_diffs_cons]
        have : ∑ k, (D x k - D b k) ::ₘ g k =
            Finset.univ.val.map (fun k ↦ D x k - D b k) + ∑ k, g k := by
          simp only [← Multiset.singleton_add, Finset.sum_add_distrib]
          exact congrArg (· + _) (Multiset.sum_map_singleton (Finset.univ.val.map fun k ↦ D x k - D b k) ▸
            congrArg Multiset.sum (Multiset.map_map _ _ _).symm)
        rw [this, add_assoc]
        exact add_le_add le_rfl hle
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      obtain ⟨LL, hLL, hle⟩ := of336_diffs_keep D c l l' fun c' l₃ he ↦ ih c c' l₃ (he ▸ h)
      refine ⟨fun k ↦ {D c k - D b k}, LL, fun k ↦ Multiset.sum_singleton _, hLL, ?_⟩
      rw [of336_diffs_cons]
      refine add_le_add (le_of_eq ?_) hle
      exact (congrArg Multiset.sum (Multiset.map_map _ _ _).symm).trans
        (Multiset.sum_map_singleton (Finset.univ.val.map fun k ↦ D c k - D b k))

private theorem of336_diffs_grp {l l' : List α} (h : l.Sublist l') :
    of336_Grp (of336_diffs D l : Multiset P) (of336_diffs D l' : Multiset P) := by
  cases l with
  | nil => exact .of_le (Multiset.zero_le _)
  | cons c l =>
    cases l' with
    | nil => exact absurd h (by simp)
    | cons x l' =>
      rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, h⟩
      · obtain ⟨g, LL, -, hLL, hle⟩ := of336_diffs_path D l' x c l h
        exact ⟨LL, hLL, (Multiset.le_add_left _ _).trans hle⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
        exact of336_diffs_keep D c l l' fun c' l₃ he ↦ of336_diffs_path D l' c c' l₃ (he ▸ h)

private theorem of336_flatMap_sublist {β : Type*} {l l' : List α} (h : l.Sublist l')
    {f g : α → List β} (hfg : ∀ a, (f a).Sublist (g a)) : (l.flatMap f).Sublist (l'.flatMap g) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons a _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (hfg a).append ih

private theorem of336_map_sort_sublist {α β : Type*} [LinearOrder α] [LinearOrder β] (s : Finset α)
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

end of336Grouping

/-- Paper: Complete Proposition A.3.4.3, p. 486. One ordered family of framed presentations over
the same nonzero smooth algebra, with a common auxiliary chart and fixed polynomial
lifts of its parameters. Pair selectors will be chosen once for the whole family. -/
structure FrameFamily (ι : Type) where
  ring : CommAlgCat.{0} S
  nonzero : Nontrivial ring
  dim : ι → ℕ
  frame : ∀ i, Chart S ring (dim i)
  vertex : ∀ i, FramedPresentation (frame i)
  size : ℕ
  auxiliary : Chart S ring size
  lift : ∀ i, Fin size → P[(vertex i).vars]
  lifts : ∀ i j, (vertex i).data.ε (lift i j) = auxiliary.map (MvPolynomial.X j)

namespace FrameFamily
variable {ι : Type} [LinearOrder ι] (A : FrameFamily ι)
local notation "Faces" => {E : Finset ι // E.Nonempty}

/-- Paper: Complete Proposition A.3.4.3, p. 486. A nonempty finite face has one more element
than the predecessor of its cardinality. -/
theorem card_pred (E : Faces) : E.val.card = (E.val.card-1)+1 :=
  (Nat.sub_add_cancel E.2.card_pos).symm

/-- Paper: Complete Proposition A.3.4.3, p. 486. Increasing enumeration of the selected family. -/
@[expose] def enumerate (E : Faces) := E.val.orderIsoOfFin (card_pred E)

/-- Paper: Complete Definition A.3.3.16, p. 479. Identity transition maps on the fixed algebra
are étale. -/
theorem id_etale : (AlgHom.id S A.ring).toRingHom.Etale :=
  RingHom.Etale.of_bijective (f := (AlgHom.id S A.ring).toRingHom) Function.bijective_id

/-- Paper: Complete Proposition A.3.4.3, p. 486. A finite subset gives precisely the constant
flag on the indicated presentations, with their original auxiliary lifts. -/
@[expose] def flag (E : Faces) : PresentationFlag (E.val.card-1) where
  rings := (Functor.const _).obj A.ring
  etale _ := A.id_etale
  nonzero _ := A.nonzero
  vertex i := (A.vertex (enumerate E i).val).toPolynomialPresentation
  regular i := (A.vertex (enumerate E i).val).regular
  dim := A.size
  aux := A.auxiliary
  lift i := A.lift (enumerate E i).val
  lift_spec i := A.lifts (enumerate E i).val

/-- Paper: Complete Proposition A.3.4.3, p. 486. The full face for this enumeration, with all
the chosen vertex equations, consecutive differences and pair selectors. -/
@[expose] def face (E : Faces) (s : (A.flag E).Selectors) :=
  (A.flag E).face s Finset.univ ⟨0,Finset.mem_univ _⟩

/-- Paper: Complete Proposition A.3.4.3, p. 486. Slot of an original variable in the full face. -/
@[expose] def varSlot (E : Faces) (i : Fin ((E.val.card-1)+1)) (j : Fin (A.vertex (enumerate E i).val).vars) :=
  (A.flag E).faceIndex Finset.univ (Sum.inl ⟨⟨i,Finset.mem_univ _⟩,j⟩)

/-- Paper: Complete Proposition A.3.4.3, p. 486. Slot of the selector variable for i<j. -/
@[expose] def pairSlot (E : Faces) {i j : Fin ((E.val.card-1)+1)} (hij : i<j) :=
  (A.flag E).faceIndex Finset.univ (Sum.inr ⟨(⟨i,Finset.mem_univ _⟩,⟨j,Finset.mem_univ _⟩),hij⟩)

section of336Flags
variable {n m : ℕ}

/-- The constant flag attached to an arbitrary list of members of the family. -/
private def of336_fl (g : Fin (n+1) → ι) : PresentationFlag n where
  rings := (Functor.const _).obj A.ring
  etale _ := A.id_etale
  nonzero _ := A.nonzero
  vertex i := (A.vertex (g i)).toPolynomialPresentation
  regular i := (A.vertex (g i)).regular
  dim := A.size
  aux := A.auxiliary
  lift i := A.lift (g i)
  lift_spec i := A.lifts (g i)

private theorem of336_flag_eq (E : Faces) :
    A.flag E = A.of336_fl fun i ↦ (enumerate E i).val := rfl

/-- The pair selectors, chosen once for the whole family. -/
private def of336_sel (i j : ι) : P[(A.vertex i).vars + (A.vertex j).vars] :=
  (A.of336_fl (n := 1) (Fin.cons i fun _ ↦ j)).exists_selectors.some.value (i := 0) (j := 1)
    Nat.zero_lt_one

private theorem of336_sel_spec (g : Fin (n+1) → ι) {a b : Fin (n+1)} (hab : a < b) :
    (A.of336_fl g).IsSelector hab (A.of336_sel (g a) (g b)) :=
  (A.of336_fl (n := 1) (Fin.cons (g a) fun _ ↦ g b)).exists_selectors.some.spec (i := 0) (j := 1)
    Nat.zero_lt_one

variable (g : Fin (m+1) → ι) (κ : Fin (n+1) → Fin (m+1))

local notation "FF" => of336_fl A (fun i ↦ g (κ i))
local notation "GG" => of336_fl A g
local notation "UU" => (Finset.univ : Finset (Fin (n+1)))
local notation "VV" => (Finset.univ : Finset (Fin (m+1)))

/-- The map on indices of vertices. -/
private def of336_idx (i : UU) : VV := ⟨κ i.val, Finset.mem_univ _⟩

private theorem of336_idx_mono (hκ : StrictMono κ) : StrictMono (of336_idx κ) := fun _ _ h ↦ hκ h

/-- Labels of variables. -/
private def of336_label (hκ : StrictMono κ) :
    (((i : UU) × Fin ((FF).vertex i.val).vars) ⊕ {p : UU × UU // p.1 < p.2}) →
      (((i : VV) × Fin ((GG).vertex i.val).vars) ⊕ {p : VV × VV // p.1 < p.2})
  | Sum.inl ⟨i, t⟩ => Sum.inl ⟨of336_idx κ i, t⟩
  | Sum.inr ⟨(i, j), h⟩ => Sum.inr ⟨(of336_idx κ i, of336_idx κ j), of336_idx_mono κ hκ h⟩

private theorem of336_label_injective (hκ : StrictMono κ) : Function.Injective (of336_label A g κ hκ) := by
  have hi := (of336_idx_mono κ hκ).injective
  rintro (⟨i, t⟩ | ⟨⟨i, j⟩, h⟩) (⟨i', t'⟩ | ⟨⟨i', j'⟩, h'⟩) he
  · have he := Sum.inl.inj he
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp he
    obtain rfl := hi h1
    rw [eq_of_heq h2]
  · exact (Sum.inl_ne_inr he).elim
  · exact (Sum.inl_ne_inr he.symm).elim
  · have he := congrArg Subtype.val (Sum.inr.inj he)
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain rfl := hi h1
    obtain rfl := hi h2
    rfl

/-- The variable map between the full faces. -/
private def of336_var (hκ : StrictMono κ) (k : Fin ((FF).faceSize UU)) : Fin ((GG).faceSize VV) :=
  (GG).faceIndex VV (of336_label A g κ hκ (((FF).faceIndex UU).symm k))

private theorem of336_var_injective (hκ : StrictMono κ) : Function.Injective (of336_var A g κ hκ) :=
  ((GG).faceIndex VV).injective.comp
    ((of336_label_injective A g κ hκ).comp ((FF).faceIndex UU).symm.injective)

private theorem of336_var_inl (hκ : StrictMono κ) (i : UU) (t : Fin ((FF).vertex i.val).vars) :
    of336_var A g κ hκ ((FF).faceIndex UU (Sum.inl ⟨i, t⟩)) =
      (GG).faceIndex VV (Sum.inl ⟨of336_idx κ i, t⟩) := by
  exact congrArg (fun x ↦ (GG).faceIndex VV (of336_label A g κ hκ x))
    (((FF).faceIndex UU).symm_apply_apply _)

private theorem of336_var_inr (hκ : StrictMono κ) (i j : UU) (h : i < j) :
    of336_var A g κ hκ ((FF).faceIndex UU (Sum.inr ⟨(i, j), h⟩)) =
      (GG).faceIndex VV (Sum.inr ⟨(of336_idx κ i, of336_idx κ j), of336_idx_mono κ hκ h⟩) := by
  exact congrArg (fun x ↦ (GG).faceIndex VV (of336_label A g κ hκ x))
    (((FF).faceIndex UU).symm_apply_apply _)

private theorem of336_rename_block (hκ : StrictMono κ) (i : UU) (p : P[((FF).vertex i.val).vars]) :
    MvPolynomial.rename (of336_var A g κ hκ) ((FF).block UU i p) =
      (GG).block VV (of336_idx κ i) p := by
  refine (MvPolynomial.rename_rename _ _ p).trans ?_
  exact congrArg (fun f ↦ MvPolynomial.rename (R := S) f p)
    (funext fun t ↦ of336_var_inl A g κ hκ i t)

/-- The selector equation of a pair in a full face. -/
private def of336_selEq {k : ℕ} (f : Fin (k+1) → ι) (s : (A.of336_fl f).Selectors)
    (i j : (Finset.univ : Finset (Fin (k+1)))) :
    Option P[(A.of336_fl f).faceSize Finset.univ] :=
  if h : i < j then
    let t := MvPolynomial.X ((A.of336_fl f).faceIndex Finset.univ (Sum.inr ⟨(i,j),h⟩))
    let inc := MvPolynomial.rename (Fin.addCases
      (fun k ↦ (A.of336_fl f).faceIndex Finset.univ (Sum.inl ⟨i,k⟩))
      (fun k ↦ (A.of336_fl f).faceIndex Finset.univ (Sum.inl ⟨j,k⟩)))
    some (t * inc (s.value h) - 1)
  else none

/-- The block of equations of a vertex in a full face. -/
private def of336_blockEq {k : ℕ} (f : Fin (k+1) → ι) (i : (Finset.univ : Finset (Fin (k+1)))) :
    List P[(A.of336_fl f).faceSize Finset.univ] :=
  (List.ofFn ((A.of336_fl f).vertex i.val).data.equation).map ((A.of336_fl f).block Finset.univ i)

/-- The lifted auxiliary parameters in a full face. -/
private def of336_par {k : ℕ} (f : Fin (k+1) → ι) (i : (Finset.univ : Finset (Fin (k+1))))
    (t : Fin A.size) : P[(A.of336_fl f).faceSize Finset.univ] :=
  (A.of336_fl f).block Finset.univ i ((A.of336_fl f).lift i.val t)

private theorem of336_equations {k : ℕ} (f : Fin (k+1) → ι) (s : (A.of336_fl f).Selectors) :
    (A.of336_fl f).equations s Finset.univ =
      ((Finset.univ.sort (· ≤ ·)).flatMap (A.of336_blockEq f) ++
        of336_diffs (A.of336_par f) (Finset.univ.sort (· ≤ ·))) ++
        (Finset.univ.sort (· ≤ ·)).flatMap fun i ↦
          (Finset.univ.sort (· ≤ ·)).filterMap (A.of336_selEq f s i) := rfl

private theorem of336_rename_selEq (hκ : StrictMono κ) (sF : (FF).Selectors) (sG : (GG).Selectors)
    (hs : ∀ i j (h : i < j), sF.value h = sG.value (hκ h)) (i j : UU) :
    (of336_selEq A (fun i ↦ g (κ i)) sF i j).map (MvPolynomial.rename (of336_var A g κ hκ)) =
      of336_selEq A g sG (of336_idx κ i) (of336_idx κ j) := by
  by_cases h : i < j
  · have h' : of336_idx κ i < of336_idx κ j := of336_idx_mono κ hκ h
    rw [of336_selEq, of336_selEq, dite_eq_left h, dite_eq_left h', Option.map_some]
    refine congrArg some ?_
    refine (map_sub _ _ _).trans (congrArg₂ (· - ·) ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) ((MvPolynomial.rename_X _ _).trans
        (congrArg _ (of336_var_inr A g κ hκ i j h))) ?_)) (map_one _))
    refine (MvPolynomial.rename_rename _ _ _).trans ?_
    rw [hs i.val j.val h]
    refine congrArg (fun f ↦ MvPolynomial.rename (R := S) f _) (funext fun t ↦ ?_)
    exact of336_addCases_comp (of336_var A g κ hκ) _ _ _ _ (of336_var_inl A g κ hκ i)
      (of336_var_inl A g κ hκ j) t
  · have h' : ¬ of336_idx κ i < of336_idx κ j := fun h' ↦ h ((of336_idx_mono κ hκ).lt_iff_lt.mp h')
    rw [of336_selEq, of336_selEq, dite_eq_right h, dite_eq_right h', Option.map_none]

private theorem of336_rename_diffs (hκ : StrictMono κ) (l : List UU) :
    (of336_diffs (A.of336_par fun i ↦ g (κ i)) l).map (MvPolynomial.rename (of336_var A g κ hκ)) =
      of336_diffs (A.of336_par g) (l.map (of336_idx κ)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      have h1 {α Q : Type} [AddCommGroup Q] {d : ℕ} (D : α → Fin d → Q) (a b : α) (l : List α) :
          of336_diffs D (a :: b :: l) =
            (List.ofFn fun k ↦ D b k - D a k) ++ of336_diffs D (b :: l) := rfl
      rw [h1, List.map_append, ih, List.map_cons, List.map_cons, List.map_cons, h1, List.map_ofFn]
      refine congrArg (fun x ↦ List.ofFn x ++ _) (funext fun k ↦ ?_)
      rw [Function.comp_apply, map_sub]
      exact congrArg₂ (· - ·) (of336_rename_block A g κ hκ b _) (of336_rename_block A g κ hκ a _)

private theorem of336_face_equation {k : ℕ} (f : Fin (k+1) → ι) (s : (A.of336_fl f).Selectors)
    (h : (Finset.univ : Finset (Fin (k+1))).Nonempty) :
    List.ofFn ((A.of336_fl f).face s Finset.univ h).data.equation =
      (A.of336_fl f).equations s Finset.univ :=
  ((A.of336_fl f).exists_face s Finset.univ h).choose_spec.2.1

private theorem of336_face_grouped (hκ : StrictMono κ) (sF : (FF).Selectors) (sG : (GG).Selectors)
    (hs : ∀ i j (h : i < j), sF.value h = sG.value (hκ h)) (hU : (UU).Nonempty) (hV : (VV).Nonempty) :
    of336_Grouped ((FF).face sF UU hU) ((GG).face sG VV hV) (of336_var A g κ hκ) := by
  have hl : (((Finset.univ : Finset UU).sort (· ≤ ·)).map (of336_idx κ)).Sublist
      ((Finset.univ : Finset VV).sort (· ≤ ·)) :=
    of336_map_sort_sublist _ _ _ (of336_idx_mono κ hκ) fun _ _ ↦ Finset.mem_univ _
  have e1 : (List.ofFn ((FF).face sF UU hU).data.equation).map
      (MvPolynomial.rename (of336_var A g κ hκ)) =
      ((((Finset.univ : Finset UU).sort (· ≤ ·)).map (of336_idx κ)).flatMap (A.of336_blockEq g) ++
        of336_diffs (A.of336_par g) (((Finset.univ : Finset UU).sort (· ≤ ·)).map (of336_idx κ))) ++
        (((Finset.univ : Finset UU).sort (· ≤ ·)).map (of336_idx κ)).flatMap fun i ↦
          (((Finset.univ : Finset UU).sort (· ≤ ·)).map (of336_idx κ)).filterMap
            (A.of336_selEq g sG i) := by
    rw [of336_face_equation, of336_equations, List.map_append, List.map_append,
      of336_rename_diffs, List.map_flatMap, List.map_flatMap, List.flatMap_map, List.flatMap_map]
    refine congrArg₂ (· ++ ·) (congrArg (· ++ _) ?_) ?_
    · refine congrArg (fun f ↦ List.flatMap f _) (funext fun i ↦ ?_)
      exact (List.map_map (f := (FF).block UU i)
        (g := MvPolynomial.rename (R := S) (of336_var A g κ hκ))).trans
          (List.map_congr_left fun p _ ↦ of336_rename_block A g κ hκ i p)
    · refine congrArg (fun f ↦ List.flatMap f _) (funext fun i ↦ ?_)
      rw [List.map_filterMap, List.filterMap_map]
      exact congrArg (fun f ↦ List.filterMap f _)
        (funext fun j ↦ of336_rename_selEq A g κ hκ sF sG hs i j)
  refine of336_Grp_congr e1 ((of336_face_equation A g sG hV).trans (of336_equations A g sG)) ?_
  refine of336_Grp_append (of336_Grp_append (.of_le ?_) (of336_diffs_grp _ hl)) (.of_le ?_)
  · exact (of336_flatMap_sublist hl fun _ ↦ List.Sublist.refl _).subperm
  · exact (of336_flatMap_sublist hl fun _ ↦ hl.filterMap _).subperm

/-- Strict inclusion of one full face into another, for pair selectors that agree. -/
private theorem of336_face_inclusion (hκ : StrictMono κ) (sF : (FF).Selectors) (sG : (GG).Selectors)
    (hs : ∀ i j (h : i < j), sF.value h = sG.value (hκ h)) (hU : (UU).Nonempty) (hV : (VV).Nonempty) :
    ∃ f, ((FF).face sF UU hU).IsInclusion ((GG).face sG VV hV) (of336_var A g κ hκ) f :=
  (of336_exists_inclusion (of336_face_grouped A g κ hκ sF sG hs hU hV)
    (of336_var_injective A g κ hκ)).imp fun _ h ↦ h.1

end of336Flags

section of336Framing
variable {n : ℕ} (f : Fin (n+1) → ι)
local notation "FF" => of336_fl A f
local notation "UU" => (Finset.univ : Finset (Fin (n+1)))

/-- Slot of a variable of one vertex in the full face. -/
private def of336_slot (a : Fin (n+1)) (t : Fin (A.vertex (f a)).vars) : Fin ((FF).faceSize UU) :=
  (FF).faceIndex UU (Sum.inl ⟨⟨a, Finset.mem_univ _⟩, t⟩)

private theorem of336_slot_injective (a : Fin (n+1)) : Function.Injective (of336_slot A f a) := by
  intro t t' h
  have h1 := Sum.inl.inj (((FF).faceIndex UU).injective h)
  exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2

private theorem of336_face_aug (s : (FF).Selectors) (hU : (UU).Nonempty)
    (a : Fin (n+1)) (p : P[(A.vertex (f a)).vars]) :
    ((FF).face s UU hU).data.ε (MvPolynomial.rename (of336_slot A f a) p) =
      (A.vertex (f a)).data.ε p := by
  have h0 : ((FF).face s UU hU).data.ε = (FF).augment UU hU :=
    ((FF).exists_face s UU hU).choose_spec.1
  have h1 : ((FF).augment UU hU).comp (MvPolynomial.rename (of336_slot A f a)) =
      (A.vertex (f a)).data.ε := by
    refine MvPolynomial.algHom_ext fun t ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.rename_X]
    refine (MvPolynomial.aeval_X _ _).trans ?_
    rw [of336_slot, Equiv.symm_apply_apply]
    rfl
  rw [h0]
  exact AlgHom.congr_fun h1 p

private theorem of336_vertex_grouped (s : (FF).Selectors) (hU : (UU).Nonempty)
    (a : Fin (n+1)) :
    of336_Grouped (A.vertex (f a)).toPolynomialPresentation ((FF).face s UU hU)
      (of336_slot A f a) := by
  refine of336_Grp_congr rfl ((of336_face_equation A f s hU).trans (of336_equations A f s))
    (.of_le ?_)
  refine List.Subperm.trans (List.Sublist.subperm ?_)
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).subperm
  have h := of336_flatMap_sublist (f := A.of336_blockEq f) (g := A.of336_blockEq f)
    (List.singleton_sublist.mpr ((Finset.mem_sort (· ≤ ·)).mpr
      (Finset.mem_univ (⟨a, Finset.mem_univ _⟩ : UU)))) fun _ ↦ List.Sublist.refl _
  rwa [List.flatMap_singleton] at h

private theorem of336_arity (i : ι) : (A.vertex i).data.arity + A.size = (A.vertex i).vars := by
  have := A.nonzero
  have h1 := Fintype.card_congr (A.vertex i).auxiliary
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin] at h1
  have h2 : Fintype.card {x // x ∈ Set.range (A.vertex i).coord} = A.dim i := by
    exact (Set.card_range_of_injective (A.vertex i).coord.injective).trans (Fintype.card_fin _)
  have h3 : A.dim i ≤ (A.vertex i).vars := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding (A.vertex i).coord
  have h4 : A.dim i = A.size := of336_chart_dim (A.frame i) A.auxiliary
  omega

private theorem of336_diffs_length {α Q : Type*} [AddCommGroup Q] {d : ℕ} (D : α → Fin d → Q)
    (l : List α) : (of336_diffs D l).length = (l.length - 1) * d := by
  induction l with
  | nil => rw [List.length_nil, Nat.zero_sub, zero_mul]; rfl
  | cons a l ih =>
    cases l with
    | nil => rw [List.length_singleton, Nat.sub_self, zero_mul]; rfl
    | cons b l =>
      have h1 : of336_diffs D (a :: b :: l) =
          (List.ofFn fun k ↦ D b k - D a k) ++ of336_diffs D (b :: l) := rfl
      rw [h1, List.length_append, List.length_ofFn, ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      ring

private theorem of336_length_append3 {α : Type*} (a b c : List α) :
    ((a ++ b) ++ c).length = a.length + b.length + c.length := by
  rw [List.length_append, List.length_append]

private theorem of336_sort_sum {α : Type*} [LinearOrder α] (s : Finset α) (F : α → ℕ) :
    ((s.sort (· ≤ ·)).map F).sum = ∑ x ∈ s, F x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

private theorem of336_selEq_length (s : (FF).Selectors) (i : UU) :
    ((Finset.univ.sort (· ≤ ·)).filterMap (A.of336_selEq f s i)).length =
      (Finset.univ.filter fun j : UU ↦ i < j).card := by
  have h (l : List UU) : (l.filterMap (A.of336_selEq f s i)).length =
      (l.map fun j ↦ if i < j then 1 else 0).sum := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.map_cons, List.sum_cons, ← ih, List.filterMap_cons]
      by_cases hij : i < j
      · simp only [of336_selEq, dite_eq_left hij, ite_eq_left hij, List.length_cons]
        exact Nat.add_comm _ _
      · simp only [of336_selEq, dite_eq_right hij, ite_eq_right hij, Nat.zero_add]
  rw [h, of336_sort_sum, Finset.card_filter]

private theorem of336_face_arity (s : (FF).Selectors) (hU : (UU).Nonempty) :
    ((FF).face s UU hU).data.arity + A.size = (FF).faceSize UU := by
  have h1 := congrArg List.length ((of336_face_equation A f s hU).trans (of336_equations A f s))
  replace h1 := h1.trans (of336_length_append3 _ _ _)
  rw [List.length_ofFn] at h1
  have hc : (Finset.univ : Finset UU).card = n + 1 := by
    rw [Finset.card_univ, Fintype.card_coe, Finset.card_univ, Fintype.card_fin]
  have h2 : (FF).faceSize UU = (∑ i : UU, (A.vertex (f i.val)).vars) +
      ∑ i : UU, (Finset.univ.filter fun j : UU ↦ i < j).card := by
    refine (Fintype.card_sum).trans (congrArg₂ (· + ·) ?_ ?_)
    · rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ Fintype.card_fin _
    · rw [Fintype.card_subtype, ← Finset.univ_product_univ, Finset.card_filter,
        Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter _ _).symm
  have h3 (i : UU) : (A.of336_blockEq f i).length = (A.vertex (f i.val)).data.arity := by
    exact (List.length_map _).trans List.length_ofFn
  have h4 : (∑ i : UU, (A.vertex (f i.val)).data.arity) + (n + 1) * A.size =
      ∑ i : UU, (A.vertex (f i.val)).vars := by
    simp only [← of336_arity, Finset.sum_add_distrib, Finset.sum_const, hc, smul_eq_mul]
  have h5 : (((Finset.univ : Finset UU).sort (· ≤ ·)).flatMap (A.of336_blockEq f)).length =
      ∑ i : UU, (A.vertex (f i.val)).data.arity := by
    rw [List.length_flatMap, of336_sort_sum]
    exact Finset.sum_congr rfl fun i _ ↦ h3 i
  have h6 : (of336_diffs (A.of336_par f) ((Finset.univ : Finset UU).sort (· ≤ ·))).length =
      n * A.size := by
    refine (of336_diffs_length _ _).trans ?_
    rw [Finset.length_sort, hc, Nat.add_sub_cancel]
  have h7 : (((Finset.univ : Finset UU).sort (· ≤ ·)).flatMap fun i ↦
      ((Finset.univ : Finset UU).sort (· ≤ ·)).filterMap (A.of336_selEq f s i)).length =
      ∑ i : UU, (Finset.univ.filter fun j : UU ↦ i < j).card := by
    rw [List.length_flatMap, of336_sort_sum]
    exact Finset.sum_congr rfl fun i _ ↦ of336_selEq_length A f s i
  have h8 := h1.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) h5 h6) h7)
  rw [h8, h2, ← h4]
  ring

/-- The full face, framed by the chart of any of its vertices. -/
private theorem of336_exists_framed (s : (FF).Selectors) (hU : (UU).Nonempty)
    (a : Fin (n+1)) : ∃ V : FramedPresentation (A.frame (f a)),
    V.toPolynomialPresentation = (FF).face s UU hU := by
  have := A.nonzero
  let coord : Fin (A.dim (f a)) ↪ Fin ((FF).face s UU hU).vars :=
    (A.vertex (f a)).coord.trans ⟨_, of336_slot_injective A f a⟩
  have hcard : Fintype.card (Fin ((FF).face s UU hU).data.arity) =
      Fintype.card {j : Fin ((FF).face s UU hU).vars // j ∉ Set.range coord} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have h2 : Fintype.card {x // x ∈ Set.range coord} = A.dim (f a) := by
      exact (Set.card_range_of_injective coord.injective).trans (Fintype.card_fin _)
    have h4 : A.dim (f a) = A.size := of336_chart_dim (A.frame (f a)) A.auxiliary
    have h5 : ((FF).face s UU hU).data.arity + A.size = ((FF).face s UU hU).vars :=
      of336_face_arity A f s hU
    omega
  let aux := Fintype.equivOfCardEq hcard
  have hext : ((FF).face s UU hU).data.ε.comp (MvPolynomial.rename coord) = (A.frame (f a)).map := by
    rw [← (A.vertex (f a)).extendsChart]
    refine MvPolynomial.algHom_ext fun t ↦ ?_
    refine Eq.trans ?_ ((of336_face_aug A f s hU a (MvPolynomial.X ((A.vertex (f a)).coord t))).trans
      (congrArg (A.vertex (f a)).data.ε (MvPolynomial.rename_X _ _).symm))
    have e1 : MvPolynomial.rename (R := S) coord (MvPolynomial.X t) = MvPolynomial.X (coord t) :=
      MvPolynomial.rename_X _ _
    have e2 : MvPolynomial.rename (R := S) (of336_slot A f a)
        (MvPolynomial.X ((A.vertex (f a)).coord t)) =
          MvPolynomial.X (of336_slot A f a ((A.vertex (f a)).coord t)) := MvPolynomial.rename_X _ _
    exact congrArg ((FF).face s UU hU).data.ε (e1.trans e2.symm)
  have hreg : ((FF).face s UU hU).data.RegularEquations := by
    have key := (FF).equations_regular s UU hU
    rw [← of336_face_equation A f s hU] at key
    exact key
  exact ⟨⟨(FF).face s UU hU, coord, aux, hext, hreg, of336_jacobian _ _ coord aux hext⟩, rfl⟩

end of336Framing

/-- Paper: Complete Proposition A.3.4.3, p. 486. The actual face diagram over all finite nonempty
subsets, with fixed pair polynomials. Arrows retain the original variable and pair
labels before completion. The quasi-isomorphisms from the charts into its colimit
identify all the coordinate transports. -/
theorem common_complex [Nonempty ι] :
    let hat := ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)
    let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh) ⋙ DerivedCategory.Q
    ∃ (sel : ∀ {i j : ι}, i < j → P[(A.vertex i).vars + (A.vertex j).vars])
      (s : ∀ E, (A.flag E).Selectors)
      (D : Faces ⥤ CochainComplex (ModuleCat.{0} S) ℕ)
      (e : ∀ E, D.obj E ≅ (A.face E (s E)).complex),
      (∀ E i j (hij : i<j) (h' : (enumerate E i).val < (enumerate E j).val), (s E).value hij = sel h') ∧
      (∀ (E G : Faces) (a : E ⟶ G), QuasiIso (D.map a) ∧
        ∃ v, (A.face E (s E)).IsInclusion (A.face G (s G)) v ((e E).inv ≫ D.map a ≫ (e G).hom) ∧
          (∀ i k j l, (enumerate E i).val = (enumerate G k).val → j.val = l.val →
            v (A.varSlot E i j) = A.varSlot G k l) ∧
          ∀ i j k l (hij : i<j) (hkl : k<l), (enumerate E i).val = (enumerate G k).val →
            (enumerate E j).val = (enumerate G l).val → v (A.pairSlot E hij) = A.pairSlot G hkl) ∧
      let sing := fun i : ι ↦ (⟨{i},Finset.singleton_nonempty i⟩ : Faces)
      ∃ u : ∀ i, (A.vertex i).complex ⟶ D.obj (sing i),
        (∀ i, ∃ v, (A.vertex i).toPolynomialPresentation.IsInclusion (A.face (sing i) (s (sing i))) v
          (u i ≫ (e (sing i)).hom)) ∧
        let η := fun i ↦ hat.map ((A.vertex i).j ≫ u i) ≫ colimit.ι (D ⋙ hat) (sing i)
        (∀ i, QuasiIso (η i)) ∧
        ∀ i j, AffineChart.change (A.frame i) (A.frame j) ≫ Q.map (η j) = Q.map (η i) := by sorry

/-- Paper: Complete Proposition A.3.3.21, p. 482. In any common face, including the chosen
pair and triple, the original block arrows are quasi-isomorphisms. Cancelling the
second composite gives exactly the pair comparison through that face. -/
theorem comparison_in_face (E : Faces) (s : (A.flag E).Selectors) :
    let V := fun i ↦ A.vertex (enumerate E i).val
    ∃ u : ∀ i, (V i).complex ⟶ (A.face E s).complex,
      (∀ i, (V i).toPolynomialPresentation.IsInclusion (A.face E s) (A.varSlot E i) (u i) ∧ QuasiIso (u i)) ∧
      ∀ i j, AffineChart.change (A.frame (enumerate E i).val) (A.frame (enumerate E j).val) ≫
        overHat.map ((V j).j ≫ u j) = overHat.map ((V i).j ≫ u i) := by
  have hU : (Finset.univ : Finset (Fin ((E.val.card-1)+1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  let f := fun i ↦ (enumerate E i).val
  choose u hu _ using fun i ↦ of336_exists_inclusion (of336_vertex_grouped A f s hU i)
    (of336_slot_injective A f i)
  have key (i j) := of336_roof (A.vertex (f i)) (A.vertex (f j)) ((A.of336_fl f).face s Finset.univ hU)
    (of336_exists_framed A f s hU j) _ _ (of336_vertex_grouped A f s hU i)
    (of336_vertex_grouped A f s hU j) (of336_face_aug A f s hU i) (of336_face_aug A f s hU j)
    (u i) (u j) (hu i) (hu j)
  exact ⟨u, fun i ↦ ⟨hu i, (key i i).2⟩, fun i j ↦ (key i j).1⟩

section translated
/-- Translation of the line by a natural number. -/
private noncomputable def tfTr (c : P[1]) : P[1] →ₐ[S] P[1] :=
  MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + c)

private theorem tfTr_comp (n : ℕ) :
    (tfTr (n : P[1])).comp (tfTr (-(n : P[1]))) = AlgHom.id S _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  simp only [tfTr, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_neg, map_natCast,
    AlgHom.id_apply, Fin.zero_eta, Fin.isValue]
  ring

private theorem tfTr_comp' (n : ℕ) :
    (tfTr (-(n : P[1]))).comp (tfTr (n : P[1])) = AlgHom.id S _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  simp only [tfTr, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_natCast,
    AlgHom.id_apply, Fin.zero_eta, Fin.isValue]
  ring

private theorem tfTr_bijective (n : ℕ) : Function.Bijective (tfTr (n : P[1])) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨tfTr (-(n : P[1])), fun x ↦ ?_, fun x ↦ ?_⟩
  · exact congrArg (fun f : P[1] →ₐ[S] P[1] ↦ f x) (tfTr_comp' n)
  · exact congrArg (fun f : P[1] →ₐ[S] P[1] ↦ f x) (tfTr_comp n)

/-- The translated chart X ↦ X + n on the line. -/
private noncomputable def tfChart (n : ℕ) : Chart S (CommAlgCat.of S P[1]) 1 where
  tower := inferInstance
  flatBase := inferInstance
  smooth := inferInstanceAs (Algebra.Smooth S P[1])
  map := tfTr (n : P[1])
  etale := RingHom.Etale.of_bijective (tfTr_bijective n)

private theorem tfNontrivial : Nontrivial (CommAlgCat.of S P[1]) :=
  inferInstanceAs (Nontrivial P[1])

private noncomputable def tfVertex (n : ℕ) : FramedPresentation (tfChart n) :=
  haveI := tfNontrivial
  (FramedPresentation.exists_of_chart (tfChart n)).choose

private theorem tfVertex_coord (n : ℕ) :
    (tfVertex n).data.ε (MvPolynomial.X ((tfVertex n).coord 0)) = MvPolynomial.X 0 + (n : P[1]) := by
  have h := congrArg (fun f ↦ f (MvPolynomial.X 0)) (tfVertex n).extendsChart
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X] at h
  rw [h]
  exact MvPolynomial.aeval_X _ _

private noncomputable def tfFamily : FrameFamily (Fin 3) where
  ring := CommAlgCat.of S P[1]
  nonzero := tfNontrivial
  dim _ := 1
  frame i := tfChart i.val
  vertex i := tfVertex i.val
  size := 1
  auxiliary := tfChart 0
  lift i _ := MvPolynomial.X ((tfVertex i.val).coord 0) - (i.val : P[(tfVertex i.val).vars])
  lifts i j := by
    rw [map_sub, map_natCast, tfVertex_coord]
    change _ = tfTr ((0 : ℕ) : P[1]) (MvPolynomial.X j)
    simp only [tfTr, MvPolynomial.aeval_X, Nat.cast_zero, add_zero]
    ring
end translated

/-- Paper: Complete Example A.3.3.22, p. 482. The three translated charts form one family and
produce a triple face with distinct vertex and selector variables. -/
theorem translated_family_witness :
    ∃ (A : FrameFamily (Fin 3)) (e : A.ring ≃ₐ[S] P[1]),
      (∀ i, ∃ j, e ((A.frame i).map (MvPolynomial.X j)) = MvPolynomial.X 0 + (i.val : P[1])) ∧
      let E : {E : Finset (Fin 3) // E.Nonempty} := ⟨Finset.univ,⟨0,Finset.mem_univ _⟩⟩
      ∃ (s : (A.flag E).Selectors) (i j : Fin ((E.val.card-1)+1)) (hij : i<j)
        (k : Fin (A.vertex (enumerate E i).val).vars),
        A.varSlot E i k ≠ A.pairSlot E hij ∧ (A.face E s).data.RegularEquations := by
  refine ⟨tfFamily, AlgEquiv.refl, fun i ↦ ⟨⟨0, Nat.one_pos⟩, MvPolynomial.aeval_X _ _⟩, ?_⟩
  intro E
  have hc : 1 < (E.val.card - 1) + 1 := by
    simp only [E, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨s⟩ := (tfFamily.flag E).exists_selectors
  refine ⟨s, ⟨0, by omega⟩, ⟨1, hc⟩, Fin.mk_lt_mk.mpr Nat.zero_lt_one,
    (tfFamily.vertex _).coord ⟨0, Nat.one_pos⟩,
    fun hv ↦ Sum.inl_ne_inr ((PresentationFlag.faceIndex _ _).injective hv), ?_⟩
  have hspec := ((tfFamily.flag E).exists_face s Finset.univ ⟨0, Finset.mem_univ _⟩).choose_spec.2.1
  have key := (tfFamily.flag E).equations_regular s Finset.univ ⟨0, Finset.mem_univ _⟩
  rw [← hspec] at key
  exact key

section w356_16_Diagram

local notation "Idx[" E "]" => Fin ((Finset.card (Subtype.val E) - 1) + 1)

/-- Locate a vertex by its label in the increasing enumeration of a face. -/
private def w356_16_position (E : Faces) (i : ι) (hi : i ∈ E.val) : Idx[E] :=
  (enumerate E).symm ⟨i, hi⟩

private theorem w356_16_position_spec (E : Faces) (i : ι) (hi : i ∈ E.val) :
    (enumerate E (w356_16_position E i hi)).val = i :=
  congrArg Subtype.val ((enumerate E).apply_symm_apply ⟨i, hi⟩)

private def w356_16_index {E G : Faces} (a : E ⟶ G) (i : Idx[E]) : Idx[G] :=
  w356_16_position G (enumerate E i).val (leOfHom a (enumerate E i).property)

private theorem w356_16_index_spec {E G : Faces} (a : E ⟶ G) (i : Idx[E]) :
    (enumerate G (w356_16_index a i)).val = (enumerate E i).val :=
  w356_16_position_spec _ _ _

private theorem w356_16_index_mono {E G : Faces} (a : E ⟶ G) : StrictMono (w356_16_index a) := by
  intro i j hij
  apply (enumerate G).lt_iff_lt.mp
  show (enumerate G (w356_16_index a i)).val < (enumerate G (w356_16_index a j)).val
  rw [w356_16_index_spec a i, w356_16_index_spec a j]
  exact (enumerate E).strictMono hij

private theorem w356_16_arrow_aux {n m : ℕ} (f : Fin (n + 1) → ι) (g : Fin (m + 1) → ι)
    (κ : Fin (n + 1) → Fin (m + 1)) (hκ : StrictMono κ) (hf : f = g ∘ κ)
    (sF : (A.of336_fl f).Selectors) (sG : (A.of336_fl g).Selectors)
    (hs : ∀ i j (h : i < j), HEq (sF.value h) (sG.value (hκ h))) :
    let U := (A.of336_fl f).face sF Finset.univ ⟨0, Finset.mem_univ _⟩
    let V := (A.of336_fl g).face sG Finset.univ ⟨0, Finset.mem_univ _⟩
    ∃ (v : Fin U.vars → Fin V.vars) (u : U.complex ⟶ V.complex),
      U.IsInclusion V v u ∧
      (∀ i j t t', κ i = j → t.val = t'.val →
        v (of336_slot A f i t) = of336_slot A g j t') ∧
      ∀ i j k l (hij : i < j) (hkl : k < l), κ i = k → κ j = l →
        v ((A.of336_fl f).faceIndex Finset.univ
          (Sum.inr ⟨(⟨i, Finset.mem_univ _⟩, ⟨j, Finset.mem_univ _⟩), hij⟩)) =
        (A.of336_fl g).faceIndex Finset.univ
          (Sum.inr ⟨(⟨k, Finset.mem_univ _⟩, ⟨l, Finset.mem_univ _⟩), hkl⟩) := by
  subst f
  obtain ⟨u, hu⟩ := of336_face_inclusion A g κ hκ sF sG (fun i j h ↦ eq_of_heq (hs i j h)) ⟨0, Finset.mem_univ _⟩ ⟨0, Finset.mem_univ _⟩
  refine ⟨of336_var A g κ hκ, u, hu, ?_, ?_⟩
  · intro i j t t' hj ht
    subst j
    obtain rfl : t = t' := Fin.ext ht
    exact of336_var_inl A g κ hκ ⟨i, Finset.mem_univ _⟩ t
  · rintro i j _ _ hij _ rfl rfl
    exact of336_var_inr A g κ hκ ⟨i, Finset.mem_univ _⟩ ⟨j, Finset.mem_univ _⟩ hij

private theorem w356_16_selector_heq (sel : ∀ {i j : ι}, i < j → P[(A.vertex i).vars + (A.vertex j).vars]) {i j k l : ι} (hij : i < j) (hkl : k < l)
    (hi : i = k) (hj : j = l) : HEq (sel hij) (sel hkl) := by
  subst k
  subst l
  rfl

/-- Paper: Complete Proposition A.3.3.20, pp. 480–481. Independently enumerated
faces with prescribed compatible selectors admit strict inclusions preserving both types
of named variable slots. -/
theorem face_inclusion_of_compatible
    (s : ∀ E : Faces, (A.flag E).Selectors)
    (sel : ∀ {i j : ι}, i < j → P[(A.vertex i).vars + (A.vertex j).vars])
    (compatible : ∀ (E : Faces) i j (hij : i < j)
    (h' : (enumerate E i).val < (enumerate E j).val), (s E).value hij = sel h') {E G : Faces} (a : E ⟶ G) :
    ∃ (v : Fin (A.face E (s E)).vars → Fin (A.face G (s G)).vars) (u : (A.face E (s E)).complex ⟶ (A.face G (s G)).complex),
      (A.face E (s E)).IsInclusion (A.face G (s G)) v u ∧
      (∀ i k j l, (enumerate E i).val = (enumerate G k).val → j.val = l.val →
        v (A.varSlot E i j) = A.varSlot G k l) ∧
      ∀ i j k l (hij : i < j) (hkl : k < l), (enumerate E i).val = (enumerate G k).val →
        (enumerate E j).val = (enumerate G l).val → v (A.pairSlot E hij) = A.pairSlot G hkl := by
  have hidx (i k) (he : (enumerate E i).val = (enumerate G k).val) : w356_16_index a i = k :=
    (enumerate G).injective (Subtype.ext ((w356_16_index_spec a i).trans he))
  obtain ⟨v, u, hu, hv, hp⟩ := w356_16_arrow_aux A (fun i ↦ (enumerate E i).val)
    (fun i ↦ (enumerate G i).val) (w356_16_index a) (w356_16_index_mono a)
    (funext fun i ↦ (w356_16_index_spec a i).symm) (s E) (s G) (by
      intro i j h
      have hE := (enumerate E).strictMono h
      have hG := (enumerate G).strictMono (w356_16_index_mono a h)
      rw [compatible E i j h hE, compatible G _ _ (w356_16_index_mono a h) hG]
      exact w356_16_selector_heq A sel hE hG (w356_16_index_spec a i).symm
        (w356_16_index_spec a j).symm)
  exact ⟨v, u, hu, fun i k j l he h ↦ hv i k j l (hidx i k he) h,
    fun i j k l hij hkl hi hj ↦ hp i j k l hij hkl (hidx i k hi) (hidx j l hj)⟩

end w356_16_Diagram

end FrameFamily

section

/-- The identity complex map is a strict inclusion for the identity variable map. -/
theorem PolynomialPresentation.IsInclusion.identity {R : Type*} [CommRing R] [Algebra S R]
    (T : PolynomialPresentation R) (v : Fin T.vars → Fin T.vars) (hv : ∀ k, v k = k) :
    T.IsInclusion T v (𝟙 _) :=
  of336_isInclusion_id T v hv

/-- Strict inclusion maps compose with the corresponding composed variable map. -/
theorem PolynomialPresentation.IsInclusion.compose {R Q W : Type*} [CommRing R] [Algebra S R] [CommRing Q]
    [Algebra S Q] [CommRing W] [Algebra S W]
    (T : PolynomialPresentation R) (U : PolynomialPresentation Q) (V : PolynomialPresentation W)
    (v1 : Fin T.vars → Fin U.vars) (v2 : Fin U.vars → Fin V.vars) (v3 : Fin T.vars → Fin V.vars)
    (hv : ∀ k, v3 k = v2 (v1 k)) (f : T.complex ⟶ U.complex) (g : U.complex ⟶ V.complex)
    (hf : T.IsInclusion U v1 f) (hg : U.IsInclusion V v2 g) : T.IsInclusion V v3 (f ≫ g) :=
  of336_isInclusion_comp T U V v1 v2 v3 hv f g hf hg

/-- A strict inclusion of envelope complexes is determined by its variable map. -/
theorem PolynomialPresentation.IsInclusion.eq_of_same_variables {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q]
    [Algebra S Q] (T : PolynomialPresentation R) (U : PolynomialPresentation Q)
    (v : Fin T.vars → Fin U.vars) (f g : T.complex ⟶ U.complex)
    (hf : T.IsInclusion U v f) (hg : T.IsInclusion U v g) : f = g :=
  of336_isInclusion_unique T U v f g hf hg

end

end Masullo.ADI
