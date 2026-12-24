module

public import Masullo.AppendixA.Envelopes.ComparisonSections
public import Masullo.AppendixA.Derived.Nakayama
public import Masullo.PartI.Chapter1.DoubleComplex.Augmentations
import Masullo.AppendixA.CoordinateChange.ParameterLifts_Imports

/-! Complete, Appendix A.

ADI v1, §§3.4.1–3.4.3. Polynomial substitution acts on the ordinary
completions. The target coefficient map is applied after substitution. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory
open Masullo.ADII (h qInt)
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Complete Proposition A.3.4.3, p. 486. Give termwise h-complete S-complexes their completed
base action, extend by zero to negative degrees and pass to the derived category of Ŝ. -/
@[expose] def overHat : CochainComplex (ModuleCat.{0} S) ℕ ⥤ DerivedCategory (ModuleCat.{0} Sh) :=
  (ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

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

private theorem sum_wedgeDet (G : (Fin r → Fin n) → S)
    (hG : ∀ K (σ : Equiv.Perm (Fin r)), G (K ∘ σ) = Equiv.Perm.sign σ * G K) {v : Fin r → Fin n}
    (hv : Function.Injective v) :
    ∑ K : Fin r ↪o Fin n, G K * wedgeDet K v = G v := by
  obtain ⟨K₀, σ, rfl⟩ := exists_sort hv
  simp only [wedgeDet_perm, wedgeDet_orderEmb, hG, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ K₀, ite_eq_left (Finset.mem_univ _), mul_comm]

end WedgeDet

section PermExtend

private theorem exists_perm_extend {α β : Type*} [DecidableEq α] (c : α → β) :
    ∀ (m : ℕ) (f g : Fin m → α), Function.Injective f → Function.Injective g →
      (∀ i, c (f i) = c (g i)) →
      ∃ σ : Equiv.Perm α, (∀ i, σ (f i) = g i) ∧ ∀ x, c (σ x) = c x := by
  intro m
  induction m with
  | zero => exact fun f g _ _ _ ↦ ⟨1, fun i ↦ i.elim0, fun x ↦ rfl⟩
  | succ m ih =>
    intro f g hf hg hc
    obtain ⟨σ, hσ, hcσ⟩ := ih (f ∘ Fin.castSucc) (g ∘ Fin.castSucc)
      (hf.comp (Fin.castSucc_injective m)) (hg.comp (Fin.castSucc_injective m)) (fun i ↦ hc _)
    have hxy : c (σ (f (Fin.last m))) = c (g (Fin.last m)) := (hcσ _).trans (hc _)
    refine ⟨Equiv.swap (σ (f (Fin.last m))) (g (Fin.last m)) * σ, fun i ↦ ?_, fun z ↦ ?_⟩
    · rw [Equiv.Perm.mul_apply]
      induction i using Fin.lastCases with
      | last => exact Equiv.swap_apply_left _ _
      | cast i =>
        have h1 : σ (f i.castSucc) = g i.castSucc := hσ i
        rw [h1]
        refine Equiv.swap_apply_of_ne_of_ne (fun h ↦ ?_) (fun h ↦ ?_)
        · exact (Fin.castSucc_lt_last i).ne (hf (σ.injective (h1.trans h)))
        · exact (Fin.castSucc_lt_last i).ne (hg h)
    · rw [Equiv.Perm.mul_apply, ← hcσ z]
      by_cases h1 : σ z = σ (f (Fin.last m))
      · rw [h1, Equiv.swap_apply_left, hxy]
      · by_cases h2 : σ z = g (Fin.last m)
        · rw [h2, Equiv.swap_apply_right, hxy]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

end PermExtend

section JacksonExt
variable {k : ℕ} {A : Type*} [AddCommGroup A] [Module S A] {D : Fin k → A →ₗ[S] A}
  {comm : ∀ i j, Function.Commute (D i) (D j)}

private theorem jackson_decomp {r : ℕ} (x : (Fin r ↪o Fin k) → A) :
    x = ∑ J, (fun K ↦ if K = J then x J else 0) := by
  funext K
  rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ K, ite_eq_left (Finset.mem_univ _)]

private theorem jackson_decomp' {ι : Type*} [Fintype ι] (x : ι → A) :
    x = ∑ J, (fun K ↦ if K = J then x J else 0) := by
  funext K
  rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ K, ite_eq_left (Finset.mem_univ _)]

private theorem jackson_hom_ext {C : CochainComplex (ModuleCat S) ℕ}
    (f g : ADII.jacksonComplex D comm ⟶ C)
    (hfg : ∀ r (J : Fin r ↪o Fin k) (b : A), f.f r (fun K ↦ if K = J then b else 0) =
      g.f r (fun K ↦ if K = J then b else 0)) : f = g := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext ?_
  have key : ∀ φ ψ : ((Fin r ↪o Fin k) → A) →ₗ[S] C.X r,
      (∀ J b, φ (fun K ↦ if K = J then b else 0) = ψ (fun K ↦ if K = J then b else 0)) →
        φ = ψ := by
    intro φ ψ hφψ
    refine LinearMap.pi_ext fun J b ↦ ?_
    have hs : (Pi.single J b : (Fin r ↪o Fin k) → A) = fun K ↦ if K = J then b else 0 := by
      funext K
      rw [Pi.single_apply]
    rw [hs]
    exact hφψ J b
  exact key (f.f r).hom (g.f r).hom (hfg r)

private theorem pi_linear_apply {ι κ B : Type*} [Fintype ι] [AddCommGroup B] [Module S B]
    (φ : (ι → A) →ₗ[S] (κ → B)) (y : ι → A) (t : κ) :
    φ y t = ∑ J, φ (fun K ↦ if K = J then y J else 0) t := by
  conv_lhs => rw [jackson_decomp' y]
  rw [map_sum, Finset.sum_apply]

end JacksonExt

section OrdinaryExt
variable {R : Type*} [CommRing R] [Algebra S R] {T : PolynomialPresentation R}

private theorem ordinary_hom_ext {C : CochainComplex (ModuleCat S) ℕ}
    (f g : T.ordinaryComplex ⟶ C)
    (hfg : ∀ r (J : Fin r ↪o Fin T.vars) b, f.f r (fun K ↦ if K = J then b else 0) =
      g.f r (fun K ↦ if K = J then b else 0)) : f = g :=
  jackson_hom_ext f g hfg

end OrdinaryExt

section CompletionIso

local notation "Ih" => Ideal.span (Set.singleton h)
local notation "restrictBase" => ModuleCat.restrictScalars (algebraMap S Sh)
local notation "baseComplex" =>
  (Functor.mapHomologicalComplex ADII.ToricPresentation.hCompletion (ComplexShape.up ℕ))
local notation "restrictComplex" => (Functor.mapHomologicalComplex restrictBase (ComplexShape.up ℕ))

private theorem complete_pi_of {ι : Type} [Finite ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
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

private def unitOf (M : ModuleCat.{0} S) :
    M ⟶ (restrictBase).obj (ADII.ToricPresentation.hCompletion.obj M) :=
  ModuleCat.ofHom (X := M) (Y := (restrictBase).obj (ADII.ToricPresentation.hCompletion.obj M))
    { toFun := AdicCompletion.of Ih M
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        change AdicCompletion.of Ih M (r • x) = (algebraMap S Sh r) • AdicCompletion.of Ih M x
        rw [IsScalarTower.algebraMap_smul Sh, map_smul] }

private theorem unitOf_comm {M N : ModuleCat.{0} S} (f : M ⟶ N) :
    unitOf M ≫ (restrictBase).map (ADII.ToricPresentation.hCompletion.map f) = f ≫ unitOf N := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact AdicCompletion.map_of Ih f.hom x

private def unitOfComplex (C : CochainComplex (ModuleCat.{0} S) ℕ) :
    C ⟶ (restrictComplex).obj ((baseComplex).obj C) where
  f n := unitOf (C.X n)
  comm' i j _ := unitOf_comm (C.d i j)

private theorem unitOfComplex_iso (C : CochainComplex (ModuleCat.{0} S) ℕ)
    (hC : ∀ n, Function.Bijective (AdicCompletion.of Ih (C.X n))) :
    IsIso (unitOfComplex C) := by
  have h (n : ℕ) : IsIso ((unitOfComplex C).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (hC n)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem quasiIso_completion {C D : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : C ⟶ D) (hC : ∀ n, Function.Bijective (AdicCompletion.of Ih (C.X n)))
    (hD : ∀ n, Function.Bijective (AdicCompletion.of Ih (D.X n))) [QuasiIso f] :
    QuasiIso ((baseComplex).map f) := by
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ restrictBase).1
  have h1 := unitOfComplex_iso C hC
  have h2 := unitOfComplex_iso D hD
  have hcomm : unitOfComplex C ≫ (restrictComplex).map ((baseComplex).map f) =
      f ≫ unitOfComplex D := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact unitOf_comm (f.f n)
  rw [← quasiIso_iff_comp_left (unitOfComplex C) _, hcomm]
  infer_instance

private theorem overHat_isIso {C D : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : C ⟶ D) (hC : ∀ n, Function.Bijective (AdicCompletion.of Ih (C.X n)))
    (hD : ∀ n, Function.Bijective (AdicCompletion.of Ih (D.X n))) [QuasiIso f] :
    IsIso (overHat.map f) := by
  have hq := quasiIso_completion f hC hD
  have he : QuasiIso ((ComplexShape.embeddingUpNat.extendFunctor _).map ((baseComplex).map f)) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).2 hq
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := _)).2 he

private theorem complete_hIdeal (A : Type) [CommRing A] [Algebra S A] (M : Type) [AddCommGroup M]
    [Module A M] [Module S M] [IsScalarTower S A M] (hM : IsAdicComplete (hIdeal A) M) :
    IsAdicComplete Ih M := by
  have hI : Ideal.map (algebraMap S A) Ih = hIdeal A := by
    rw [hIdeal, Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  exact (IsAdicComplete.map_algebraMap_iff Ih M).1 (hI ▸ hM)

end CompletionIso

section PullbackComm

private theorem mem_range_succAbove_iff {r n : ℕ} (J : Fin (r+1) ↪o Fin n) (i : Fin (r+1))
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

private theorem not_mem_range_succAbove {r n : ℕ} (J : Fin (r+1) ↪o Fin n) (i : Fin (r+1)) :
    J i ∉ Set.range (i.succAboveOrderEmb.trans J) := by
  rintro ⟨a, ha⟩
  exact Fin.succAbove_ne i a (J.injective ha)

private theorem sum_insert_remove {M : Type*} [AddCommMonoid M] {r n : ℕ} (t : Fin n)
    (G : (Fin r ↪o Fin n) → M) :
    ∑ J : Fin (r+1) ↪o Fin n, ∑ i, (if J i = t then G (i.succAboveOrderEmb.trans J) else 0) =
      ∑ K : Fin r ↪o Fin n, (if t ∉ Set.range K then G K else 0) := by
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ p.2.succAboveOrderEmb.trans p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨J, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hp ⊢
    rw [← hp]
    exact not_mem_range_succAbove J i
  · rintro ⟨J₁, i₁⟩ h₁ ⟨J₂, i₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at h₁ h₂
    simp only at heq
    have hJ : J₁ = J₂ := by
      rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      rw [mem_range_succAbove_iff J₁ i₁, mem_range_succAbove_iff J₂ i₂, h₁, h₂, heq]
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
      have h1 := mem_range_succAbove_iff (s.orderEmbOfFin hs) i x
      rw [Finset.range_orderEmbOfFin, hi] at h1
      have h2 := not_mem_range_succAbove (s.orderEmbOfFin hs) i
      rw [hi] at h2
      simp only [s, Finset.coe_cons, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff] at h1
      by_cases hx : x = t
      · subst hx
        exact iff_of_false h2 hK
      · simpa only [hx, false_or] using h1.symm

private theorem wedgeDet_succ_column {r n : ℕ} (I : Fin (r+1) ↪o Fin n) (K : Fin (r+1) → Fin n)
    (i : Fin (r+1)) :
    wedgeDet I K = ∑ j : Fin (r+1), (-1 : S) ^ (j + i : ℕ) * (if I j = K i then 1 else 0) *
      wedgeDet (j.succAboveOrderEmb.trans I) (K ∘ i.succAbove) := by
  rw [wedgeDet, Matrix.det_succ_column _ i]
  rfl

private theorem sign_cancel (i j : ℕ) : (-1 : S) ^ (j + i) * (-1) ^ i = (-1) ^ j := by
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem pullback_comm_core {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N]
    [Module S N] {nT nU r : ℕ} (v : Fin nT ↪ Fin nU) (E : Fin nU → M →ₗ[S] N)
    (hE : ∀ u, u ∉ Set.range v → E u = 0) (y : (Fin r ↪o Fin nT) → M)
    (I' : Fin (r+1) ↪o Fin nU) :
    ∑ j : Fin (r+1), (-1 : S) ^ (j : ℕ) •
        ∑ K : Fin r ↪o Fin nT, wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K) =
      ∑ J' : Fin (r+1) ↪o Fin nT, wedgeDet I' (v ∘ J') •
        ∑ i : Fin (r+1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
  have hR : ∀ J' : Fin (r+1) ↪o Fin nT, wedgeDet I' (v ∘ J') •
      ∑ i : Fin (r+1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
      ∑ j : Fin (r+1), ∑ i : Fin (r+1), ((-1 : S) ^ (j : ℕ) *
        ((if I' j = v (J' i) then 1 else 0) *
          wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')))) •
        E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
    intro J'
    rw [Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [wedgeDet_succ_column I' _ i, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (v ∘ J') ∘ i.succAbove = v ∘ (i.succAboveOrderEmb.trans J') := rfl
    have hs (a b : S) : (-1) ^ (j + i : ℕ) * a * b * (-1) ^ (i : ℕ) = (-1) ^ (j : ℕ) * (a * b) := by
      rw [← sign_cancel i j]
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
          wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
        if J' i = t then wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (I' j) (y (i.succAboveOrderEmb.trans J')) else 0 := by
      intro J' i
      by_cases hJ : J' i = t
      · rw [ite_eq_left hJ, ← ht, hJ, ite_eq_left rfl, one_smul]
      · rw [ite_eq_right hJ, ← ht, ite_eq_right (fun h ↦ hJ (v.injective h).symm), zero_smul]
    simp only [hterm]
    rw [sum_insert_remove t (fun K ↦ wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K))]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hK : t ∈ Set.range K
    · obtain ⟨a, ha⟩ := hK
      rw [ite_eq_right (fun h ↦ h ⟨a, ha⟩), wedgeDet_eq_zero a (fun s hs ↦ hIu s (by
        rw [hs, Function.comp_apply, ha, ht])), zero_smul]
    · rw [ite_eq_left hK]
  · have hE0 := hE _ hu
    rw [hE0]
    simp only [LinearMap.zero_apply, smul_zero, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun J' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [ite_eq_right (fun h ↦ hu ⟨_, h.symm⟩), zero_smul]

end PullbackComm

section AdicDensity

private theorem adic_val_eq_zero_of_le {A : Type*} [CommRing A] {I : Ideal A}
    (x : AdicCompletion I A) {m n : ℕ} (hmn : m ≤ n) (hx : x.val n = 0) : x.val m = 0 := by
  rw [← x.property hmn, hx, map_zero]

private theorem adic_hom_ext {A B : Type*} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]
    {I : Ideal A} {I' : Ideal B} (f g : AdicCompletion I A →ₗ[S] AdicCompletion I' B)
    (hf : ∀ n, ∃ s, ∀ x : AdicCompletion I A, x.val s = 0 → (f x).val n = 0)
    (hg : ∀ n, ∃ s, ∀ x : AdicCompletion I A, x.val s = 0 → (g x).val n = 0)
    (hfg : ∀ p : A, f (algebraMap A _ p) = g (algebraMap A _ p)) : f = g := by
  refine LinearMap.ext fun x ↦ AdicCompletion.ext fun n ↦ ?_
  obtain ⟨s₁, hs₁⟩ := hf n
  obtain ⟨s₂, hs₂⟩ := hg n
  obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (x.val (max s₁ s₂))
  have hz : (x - algebraMap A _ p).val (max s₁ s₂) = 0 := by
    rw [← AdicCompletion.eval_apply, map_sub, AdicCompletion.eval_apply, AdicCompletion.eval_apply,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.of_apply,
      Submodule.mkQ_apply, hp, sub_self]
  have h₁ := hs₁ _ (adic_val_eq_zero_of_le _ (le_max_left _ _) hz)
  have h₂ := hs₂ _ (adic_val_eq_zero_of_le _ (le_max_right _ _) hz)
  rw [map_sub, ← AdicCompletion.eval_apply, map_sub, sub_eq_zero, AdicCompletion.eval_apply,
    AdicCompletion.eval_apply] at h₁ h₂
  rw [h₁, h₂, hfg]

private theorem mapₐ_cont {A B : Type*} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]
    {I : Ideal A} {I' : Ideal B} (f : A →ₐ[S] B) (hf : I ≤ I'.comap f) (n : ℕ)
    (x : AdicCompletion I A) (hx : x.val n = 0) : (AdicCompletion.mapₐ f hf x).val n = 0 := by
  have hle : I' ^ n ≤ I' ^ n • ⊤ := by rw [smul_eq_mul, Ideal.mul_top]
  have hge : I ^ n • ⊤ ≤ I ^ n := by rw [smul_eq_mul, Ideal.mul_top]
  have h1 := AdicCompletion.factor_evalₐ_eq_eval I' (AdicCompletion.mapₐ f hf x) hle
  have h2 := AdicCompletion.factor_eval_eq_evalₐ I x hge
  rw [AdicCompletion.eval_apply] at h1 h2
  rw [hx, map_zero] at h2
  rw [← h1, AdicCompletion.evalₐ_mapₐ, ← h2, map_zero, map_zero]

private theorem jackson_monomial {e : ℕ} (i : Fin e) (m : Fin e →₀ ℕ) (a : S) :
    ADII.jacksonPolynomial i (MvPolynomial.monomial m a) =
      qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) a :=
  Finsupp.lsum_single S (fun d : Fin e →₀ ℕ ↦
    qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m a

private theorem mapDomain_tsub_single {a b : ℕ} (v : Fin a ↪ Fin b) (t : Fin a)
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

private theorem jackson_rename {a b : ℕ} (v : Fin a ↪ Fin b) (t : Fin a) (p : P[a]) :
    ADII.jacksonPolynomial (v t) (MvPolynomial.rename v p) =
      MvPolynomial.rename v (ADII.jacksonPolynomial t p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.rename_monomial, jackson_monomial, jackson_monomial, map_smul,
      MvPolynomial.rename_monomial, Finsupp.mapDomain_apply_of_injective v.injective, mapDomain_tsub_single]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

private theorem jackson_rename_eq_zero {a b : ℕ} (v : Fin a ↪ Fin b) (u : Fin b)
    (hu : u ∉ Set.range v) (p : P[a]) :
    ADII.jacksonPolynomial u (MvPolynomial.rename v p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.rename_monomial, jackson_monomial, Finsupp.mapDomain_of_notMem_range _ _ hu,
      ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty, zero_smul]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]

private theorem jd_apply {k : ℕ} {A : Type*} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (b : ℕ) (y : (Fin b ↪o Fin k) → A) (I : Fin (b+1) ↪o Fin k) :
    ADII.jacksonDifferential D b y I =
      ∑ j : Fin (b+1), (-1 : S) ^ (j : ℕ) • D (I j) (y (j.succAboveOrderEmb.trans I)) := by
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul S]
  push_cast
  rfl

variable {A : Type*} [CommRing A] [Algebra S A]

/-- Continuity of the ordinary coordinate operators: each output precision is controlled by
a finite input precision. This is the second clause of `exists_ordinaryPartial`; it is not
derivable in this module because `ordinaryPartial` is not exposed. -/
private def OrdinaryCont (W : PolynomialPresentation A) : Prop :=
  ∀ (t : Fin W.vars) r, ∃ s, ∀ x : AdicCompletion W.ordinaryIdeal P[W.vars], x.val s = 0 →
    (W.ordinaryPartial t x).val r = 0

private theorem ordinaryComplex_d (W : PolynomialPresentation A) (r : ℕ) :
    W.ordinaryComplex.d r (r+1) = ModuleCat.ofHom (ADII.jacksonDifferential W.ordinaryPartial r) := by
  unfold PolynomialPresentation.ordinaryComplex ADII.jacksonComplex
  exact CochainComplex.of_d (V := ModuleCat S) (α := ℕ)
    (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin W.vars) → AdicCompletion W.ordinaryIdeal P[W.vars]))
    (fun b ↦ ModuleCat.ofHom (ADII.jacksonDifferential W.ordinaryPartial b)) r

end AdicDensity

/-- Paper: Complete Definition A.3.4.4, p. 487. A lift carrying the ambient parameters to distinct
parameters of the target and commuting with the two quotient maps. -/
structure ParameterLift {R R' : Type*} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    (T : PolynomialPresentation R) (U : PolynomialPresentation R') (φ : R →ₐ[S] R') where
  vars : Fin T.vars ↪ Fin U.vars
  over : U.data.ε.comp (MvPolynomial.rename vars) = φ.comp T.data.ε

namespace ParameterLift
variable {R R' R'' : Type*} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    [CommRing R''] [Algebra S R''] {T : PolynomialPresentation R} {U : PolynomialPresentation R'}
    {V : PolynomialPresentation R''} {φ : R →ₐ[S] R'} {ψ : R' →ₐ[S] R''} (l : ParameterLift T U φ)

/-- Paper: Complete Proposition A.3.4.6, p. 488. Compatibility of ordinary ideals for the lifted map. -/
theorem ideal_le : T.ordinaryIdeal ≤ U.ordinaryIdeal.comap (MvPolynomial.rename l.vars (R := S)) := by
  rw [PolynomialPresentation.ordinaryIdeal, sup_le_iff]
  constructor
  · rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      AlgHom.commutes]
    exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  · intro p hp
    rw [RingHom.mem_ker] at hp
    rw [Ideal.mem_comap]
    refine Ideal.mem_sup_right ?_
    rw [RingHom.mem_ker]
    have := congrArg (fun f => f p) l.over
    simp only [AlgHom.comp_apply] at this
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp ⊢
    rw [this, hp, map_zero]

/-- Paper: Complete (A.3.4.13), p. 488. The continuous map between ordinary completions. -/
@[expose] def ordinaryMap := AdicCompletion.mapₐ (MvPolynomial.rename l.vars (R := S)) l.ideal_le

section MapConstruction

private theorem ordinaryMap_algebraMap (p : P[T.vars]) :
    l.ordinaryMap (algebraMap _ (AdicCompletion T.ordinaryIdeal _) p) =
      algebraMap _ (AdicCompletion U.ordinaryIdeal _) (MvPolynomial.rename l.vars p) := by
  rw [ordinaryMap, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
    AdicCompletion.mapₐ_of, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]

private theorem ordinaryMap_partial (hT : OrdinaryCont T) (hU : OrdinaryCont U) (t : Fin T.vars) :
    l.ordinaryMap.toLinearMap ∘ₗ T.ordinaryPartial t =
      U.ordinaryPartial (l.vars t) ∘ₗ l.ordinaryMap.toLinearMap := by
  refine adic_hom_ext _ _ (fun n ↦ ?_) (fun n ↦ ?_) fun p ↦ ?_
  · obtain ⟨s, hs⟩ := hT t n
    exact ⟨s, fun x hx ↦ mapₐ_cont _ _ n _ (hs x hx)⟩
  · obtain ⟨s, hs⟩ := hU (l.vars t) n
    exact ⟨s, fun x hx ↦ hs _ (mapₐ_cont _ _ s x hx)⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, T.ordinaryPartial_algebraMap, ordinaryMap_algebraMap,
      ordinaryMap_algebraMap, U.ordinaryPartial_algebraMap, jackson_rename]

private theorem partial_ordinaryMap_eq_zero (hU : OrdinaryCont U) (u : Fin U.vars)
    (hu : u ∉ Set.range l.vars) :
    U.ordinaryPartial u ∘ₗ l.ordinaryMap.toLinearMap = 0 := by
  refine adic_hom_ext _ _ (fun n ↦ ?_) (fun n ↦ ⟨0, fun x _ ↦ rfl⟩) fun p ↦ ?_
  · obtain ⟨s, hs⟩ := hU u n
    exact ⟨s, fun x hx ↦ hs _ (mapₐ_cont _ _ s x hx)⟩
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ordinaryMap_algebraMap,
      U.ordinaryPartial_algebraMap, jackson_rename_eq_zero _ _ hu, map_zero, LinearMap.zero_apply]

/-- The pullback of forms along the parameter lift in degree `r`. -/
private def formMap (r : ℕ) : ((Fin r ↪o Fin T.vars) → AdicCompletion T.ordinaryIdeal P[T.vars]) →ₗ[S]
    ((Fin r ↪o Fin U.vars) → AdicCompletion U.ordinaryIdeal P[U.vars]) :=
  LinearMap.pi fun I ↦ ∑ K : Fin r ↪o Fin T.vars,
    wedgeDet I (l.vars ∘ K) • (l.ordinaryMap.toLinearMap ∘ₗ LinearMap.proj K)

private theorem formMap_apply (r : ℕ) (y : (Fin r ↪o Fin T.vars) → AdicCompletion T.ordinaryIdeal P[T.vars])
    (I : Fin r ↪o Fin U.vars) :
    l.formMap r y I = ∑ K : Fin r ↪o Fin T.vars, wedgeDet I (l.vars ∘ K) • l.ordinaryMap (y K) := by
  simp only [formMap, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, AlgHom.toLinearMap_apply]

private theorem formMap_comm (hT : OrdinaryCont T) (hU : OrdinaryCont U) (r : ℕ)
    (y : (Fin r ↪o Fin T.vars) → AdicCompletion T.ordinaryIdeal P[T.vars]) :
    ADII.jacksonDifferential U.ordinaryPartial r (l.formMap r y) =
      l.formMap (r+1) (ADII.jacksonDifferential T.ordinaryPartial r y) := by
  funext I'
  rw [jd_apply, formMap_apply]
  simp only [formMap_apply, jd_apply, map_sum, map_smul]
  have hΦ (t : Fin T.vars) (x : AdicCompletion T.ordinaryIdeal P[T.vars]) :
      l.ordinaryMap (T.ordinaryPartial t x) =
        (U.ordinaryPartial (l.vars t) ∘ₗ l.ordinaryMap.toLinearMap) x := by
    rw [← l.ordinaryMap_partial hT hU]
    rfl
  simp only [hΦ]
  exact pullback_comm_core l.vars (fun u ↦ U.ordinaryPartial u ∘ₗ l.ordinaryMap.toLinearMap)
    (l.partial_ordinaryMap_eq_zero hU) y I'

/-- `exists_map`, assuming continuity of the ordinary coordinate operators of both
presentations (the second clause of `PolynomialPresentation.exists_ordinaryPartial`). -/
private theorem exists_map_of_cont (hT : OrdinaryCont T) (hU : OrdinaryCont U) :
    ∃ f : T.ordinaryComplex ⟶ U.ordinaryComplex,
    ∀ r (J : Fin r ↪o Fin T.vars) (I : Fin r ↪o Fin U.vars) b,
      f.f r (fun K ↦ if K = J then b else 0) I =
        (Matrix.of fun i j : Fin r ↦ if I i = l.vars (J j) then (1 : S) else 0).det •
        l.ordinaryMap b := by
  refine ⟨CochainComplex.ofHom
    (fun r ↦ ModuleCat.ofHom (l.formMap r)) (fun r ↦ ?_), fun r J I b ↦ ?_⟩
  · rw [ordinaryComplex_d, ordinaryComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun y ↦ (l.formMap_comm hT hU r y).symm)
  · refine (l.formMap_apply r _ I).trans ?_
    refine (Finset.sum_eq_single_of_mem J (Finset.mem_univ _) fun K _ hK ↦ ?_).trans ?_
    · rw [ite_eq_right hK, map_zero, smul_zero]
    · rw [ite_eq_left rfl]
      rfl

end MapConstruction

/-- Paper: Complete (A.3.4.13), p. 488. On an exterior symbol apply the coefficient map
and insert the distinct parameters, including the permutation sign. -/
theorem exists_map : ∃ f : T.ordinaryComplex ⟶ U.ordinaryComplex,
    ∀ r (J : Fin r ↪o Fin T.vars) (I : Fin r ↪o Fin U.vars) b,
      f.f r (fun K ↦ if K = J then b else 0) I =
        (Matrix.of fun i j : Fin r ↦ if I i = l.vars (J j) then (1 : S) else 0).det •
        l.ordinaryMap b :=
  l.exists_map_of_cont (fun t r ↦ T.ordinaryPartial_cont t r) (fun t r ↦ U.ordinaryPartial_cont t r)

/-- Paper: Complete (A.3.4.13), p. 488. The lift on ordinary Jackson complexes. -/
def map : T.ordinaryComplex ⟶ U.ordinaryComplex := l.exists_map.choose

/-- Paper: Complete Proposition A.3.4.6, p. 488. Evaluation of the chosen lift on a coefficient
and a single exterior wedge. -/
theorem map_apply (r : ℕ) (J : Fin r ↪o Fin T.vars) (I : Fin r ↪o Fin U.vars) b :
    l.map.f r (fun K ↦ if K = J then b else 0) I =
      (Matrix.of fun i j : Fin r ↦ if I i = l.vars (J j) then (1 : S) else 0).det • l.ordinaryMap b :=
  l.exists_map.choose_spec r J I b

/-- Paper: Complete Lemma A.3.4.18, p. 495. The equality of augmentations for the composite injection. -/
theorem comp_over (m : ParameterLift U V ψ) :
    V.data.ε.comp (MvPolynomial.rename (l.vars.trans m.vars)) = (ψ.comp φ).comp T.data.ε := by
  rw [show (l.vars.trans m.vars : _ → _) = m.vars ∘ l.vars from rfl,
    ← MvPolynomial.rename_comp_rename, ← AlgHom.comp_assoc, m.over, AlgHom.comp_assoc, l.over,
    AlgHom.comp_assoc]

/-- Paper: Complete Lemma A.3.4.18, p. 495. Composition preserves distinctness and the quotient identity. -/
@[expose] def comp (m : ParameterLift U V ψ) : ParameterLift T V (ψ.comp φ) :=
  ⟨l.vars.trans m.vars, l.comp_over m⟩

section MapComp

private theorem map_f_apply (r : ℕ) (y : T.ordinaryComplex.X r) (I : Fin r ↪o Fin U.vars) :
    (l.map.f r).hom y I = ∑ K : Fin r ↪o Fin T.vars, wedgeDet I (l.vars ∘ K) • l.ordinaryMap (y K) := by
  refine (pi_linear_apply (ι := Fin r ↪o Fin T.vars) (κ := Fin r ↪o Fin U.vars)
    (l.map.f r).hom y I).trans ?_
  exact Finset.sum_congr rfl fun K _ ↦ l.map_apply r K I (y K)

private theorem ordinaryMap_comp (m : ParameterLift U V ψ) (b) :
    (l.comp m).ordinaryMap b = m.ordinaryMap (l.ordinaryMap b) := by
  simp only [ordinaryMap, AdicCompletion.mapₐ_mapₐ]
  refine AdicCompletion.mapₐ_congr (fun s ↦ ?_) b
  simp only [comp, AlgHom.comp_apply, MvPolynomial.rename_rename]
  rfl

end MapComp

/-- Paper: Complete Proposition A.3.4.19, p. 496. The cochain maps on ordinary completions compose strictly. -/
theorem map_comp (m : ParameterLift U V ψ) : (l.comp m).map = l.map ≫ m.map := by
  ext r y : 3
  funext I
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, map_f_apply,
    map_f_apply]
  have hR (K : Fin r ↪o Fin U.vars) := l.map_f_apply r y K
  simp only [hR, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← Finset.sum_smul, sum_wedgeDet (fun v ↦ wedgeDet I (m.vars ∘ v))
    (fun v σ ↦ wedgeDet_perm I (m.vars ∘ v) σ) (l.vars.injective.comp K.injective),
    ordinaryMap_comp]
  rfl

section Refl

private theorem mapₐ_eq_id {A : Type*} [CommRing A] [Algebra S A] {I : Ideal A} (f : A →ₐ[S] A)
    (hf : I ≤ I.comap f) (he : f = AlgHom.id S A) (x : AdicCompletion I A) :
    AdicCompletion.mapₐ f hf x = x := by
  subst he
  rw [AdicCompletion.mapₐ_id, AlgHom.id_apply]

/-- The identity lift of a presentation to itself. -/
private def refl (T : PolynomialPresentation R) : ParameterLift T T (AlgHom.id S R) :=
  ⟨Function.Embedding.refl _, by
    rw [show ⇑(Function.Embedding.refl (Fin T.vars)) = id from rfl, MvPolynomial.rename_id,
      AlgHom.comp_id, AlgHom.id_comp]⟩

private theorem refl_map (T : PolynomialPresentation R) : (refl T).map = 𝟙 _ := by
  ext r y : 3
  funext I
  rw [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply, map_f_apply]
  have hΦ (b : AdicCompletion T.ordinaryIdeal _) : (refl T).ordinaryMap b = b := by
    exact mapₐ_eq_id _ _ MvPolynomial.rename_id b
  have hw (K : Fin r ↪o Fin T.vars) : wedgeDet I ((refl T).vars ∘ K) = if I = K then 1 else 0 :=
    wedgeDet_orderEmb I K
  simp only [hΦ, hw, ite_smul, one_smul, zero_smul]
  exact (Finset.sum_eq_single_of_mem I (Finset.mem_univ _) fun K _ hK ↦ ite_eq_right (Ne.symm hK)).trans
    (ite_eq_left rfl)

end Refl

section LiftChange

private theorem map_congr {φ' : R →ₐ[S] R'} (hφ : φ = φ') (l₁ : ParameterLift T U φ)
    (l₂ : ParameterLift T U φ') (h : l₁.vars = l₂.vars) : l₁.map = l₂.map := by
  subst hφ
  obtain ⟨v, o⟩ := l₁
  obtain ⟨v', o'⟩ := l₂
  have h' : v = v' := h
  subst h'
  rfl

/-- Lemma 3.4.15, first step: the partial bijection between two lifts extends to a
permutation of the target parameters preserving the augmentation. -/
private theorem exists_perm_lift (l l' : ParameterLift T U φ) :
    ∃ β : ParameterLift U U (AlgHom.id S R'), Function.Surjective β.vars ∧
      ∀ t, β.vars (l.vars t) = l'.vars t := by
  have hfib (t : Fin T.vars) : U.data.ε (MvPolynomial.X (l.vars t)) =
      U.data.ε (MvPolynomial.X (l'.vars t)) := by
    have h1 := congrArg (fun f ↦ f (MvPolynomial.X t)) l.over
    have h2 := congrArg (fun f ↦ f (MvPolynomial.X t)) l'.over
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X] at h1 h2
    exact h1.trans h2.symm
  obtain ⟨σ, hσ, hc⟩ := exists_perm_extend (fun u : Fin U.vars ↦ U.data.ε (MvPolynomial.X u))
    T.vars l.vars l'.vars l.vars.injective l'.vars.injective hfib
  refine ⟨⟨σ.toEmbedding, ?_⟩, σ.surjective, hσ⟩
  refine MvPolynomial.algHom_ext fun u ↦ ?_
  rw [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.id_comp]
  exact hc u

private theorem map_eq_comp_perm (l l' : ParameterLift T U φ)
    (β : ParameterLift U U (AlgHom.id S R')) (hβ : ∀ t, β.vars (l.vars t) = l'.vars t) :
    l'.map = l.map ≫ β.map := by
  rw [← map_comp]
  exact map_congr (AlgHom.id_comp φ).symm l' (l.comp β)
    (Function.Embedding.ext fun t ↦ (hβ t).symm)

end LiftChange

end ParameterLift

section OverHatHomotopy

private theorem hCompletion_additive : ADII.ToricPresentation.hCompletion.Additive where
  map_add {X Y f g} := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_add]
    exact (congrArg (AdicCompletion.map (Ideal.span (Set.singleton h))) (ModuleCat.hom_add f g)).trans
      (map_add _ _ _)

/-- Homotopic cochain maps have the same image in the derived category of the completed base. -/
private theorem overHat_map_eq_of_homotopy {C D : CochainComplex (ModuleCat.{0} S) ℕ}
    {f g : C ⟶ D} (H : Homotopy f g) : overHat.map f = overHat.map g := by
  have := hCompletion_additive
  exact DerivedCategory.Q_map_eq_of_homotopy _
    ((ADII.ToricPresentation.hCompletion.mapHomotopy H).extend ComplexShape.embeddingUpNat)

end OverHatHomotopy

section WedgeForm

/-- Paper: Complete Proposition A.3.4.14, p. 493. The exterior form `b·dX_{v 0} ∧ … ∧ dX_{v (r-1)}` for an
arbitrary list `v` of variables, in the basis of increasing lists. It vanishes when `v` repeats a
variable and carries the sign of the sorting permutation otherwise. -/
@[expose] def wedgeForm {B : Type*} [AddCommGroup B] [Module S B] {n r : ℕ} (v : Fin r → Fin n)
    (b : B) : (Fin r ↪o Fin n) → B :=
  fun K ↦ (Matrix.of fun s t : Fin r ↦ if K s = v t then (1 : S) else 0).det • b

/-- Paper: Complete Proposition A.3.4.14, p. 493. The components of `wedgeForm`. -/
theorem wedgeForm_apply {B : Type*} [AddCommGroup B] [Module S B] {n r : ℕ} (v : Fin r → Fin n)
    (b : B) (K : Fin r ↪o Fin n) :
    wedgeForm v b K = (Matrix.of fun s t : Fin r ↦ if K s = v t then (1 : S) else 0).det • b := rfl

/-- Paper: Complete Proposition A.3.4.14, p. 493. On an increasing list `wedgeForm` is the basis form. -/
theorem wedgeForm_orderEmb {B : Type*} [AddCommGroup B] [Module S B] {n r : ℕ}
    (J : Fin r ↪o Fin n) (b : B) : wedgeForm J b = fun K ↦ if K = J then b else 0 := by
  funext K
  refine (congrArg (· • b) (wedgeDet_orderEmb K J)).trans ?_
  split_ifs
  · exact one_smul S b
  · exact zero_smul S b

end WedgeForm

section CyclotomicNumerators
open Masullo.ADII (d)

/-! ### line elements -/

private theorem pl321_lambda_line_mul {B : Type*} [CommRing B] [IsAddTorsionFree B]
    (Λ : TauCeti.PreLambdaStructure B) (hΛ : Λ.IsSpecial) {q : B} (hq : Λ.IsLine q)
    (z : B) (n : ℕ) : Λ.lambda n (q * z) = q ^ n * Λ.lambda n z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp only [hn, Λ.lambda_zero, pow_zero, one_mul]
    have had (k : ℕ) (hk : k ≠ 0) : Λ.adams k (q * z) = q ^ k * Λ.adams k z := by
      rw [hΛ.adams_mul, hq.adams_eq_pow hk]
    have hs :
        (∑ i ∈ Finset.Ico 1 n, (-1) ^ (i + 1) * Λ.lambda i (q * z) * Λ.adams (n - i) (q * z)) =
        q ^ n * ∑ i ∈ Finset.Ico 1 n, (-1) ^ (i + 1) * Λ.lambda i z * Λ.adams (n - i) z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hil := (Finset.mem_Ico.mp hi).2
      rw [ih i hil, had _ (by omega),
        show q ^ n = q ^ i * q ^ (n - i) by rw [← pow_add, Nat.add_sub_of_le hil.le]]
      ac_rfl
    have he := congrArg (q ^ n * ·) (Λ.adams_eq_sum n z)
    rw [← had n hn, mul_add, ← hs, Λ.adams_eq_sum n (q * z)] at he
    have hc := add_left_cancel he
    apply eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
    have hs' : IsUnit ((-1 : B) ^ (n + 1)) := (isUnit_one.neg).pow _
    apply hs'.mul_left_cancel
    convert hc using 1 <;> simp only [nsmul_eq_mul] <;> ac_rfl

private theorem pl321_isLine_mul {B : Type*} [CommRing B] [IsAddTorsionFree B]
    {Λ : TauCeti.PreLambdaStructure B} (hΛ : Λ.IsSpecial) {a b : B} (ha : Λ.IsLine a)
    (hb : Λ.IsLine b) : Λ.IsLine (a * b) := by
  refine (TauCeti.PreLambdaStructure.isLine_iff Λ).mpr fun k hk ↦ ?_
  rw [pl321_lambda_line_mul Λ hΛ ha, hb.lambda_eq_zero hk, mul_zero]

private theorem pl321_isLine_pow {B : Type*} [CommRing B] [IsAddTorsionFree B]
    {Λ : TauCeti.PreLambdaStructure B} (hΛ : Λ.IsSpecial) {a : B} (ha : Λ.IsLine a) (k : ℕ) :
    Λ.IsLine (a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact hΛ.isLine_one
  | succ k ih => rw [pow_succ]; exact pl321_isLine_mul hΛ ih ha

private theorem pl321_isLine_prod {B : Type*} [CommRing B] [IsAddTorsionFree B] {ι : Type*}
    {Λ : TauCeti.PreLambdaStructure B} (hΛ : Λ.IsSpecial) (s : Finset ι) (f : ι → B)
    (hf : ∀ i ∈ s, Λ.IsLine (f i)) : Λ.IsLine (∏ i ∈ s, f i) :=
  Finset.prod_induction f (fun x ↦ Λ.IsLine x) (fun _ _ ↦ pl321_isLine_mul hΛ) hΛ.isLine_one hf

/-! ### q-arithmetic -/

private theorem pl321_qInt_split {i n : ℕ} (hi : i ≤ n) :
    qInt i + Polynomial.X ^ i * qInt (n - i) = qInt n := by
  simp only [Masullo.ADII.qInt_eq_sum, Finset.mul_sum]
  rw [← Finset.sum_range_add_sum_Ico (fun k ↦ (Polynomial.X : S) ^ k) hi,
    Finset.sum_Ico_eq_sum_range]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ (pow_add _ i k).symm)

private theorem pl321_d_succ (k : ℕ) : d (k + 1) = d k * qInt (k + 1) := by
  rw [Masullo.ADII.d_eq_prod, Finset.prod_range_succ, ← Masullo.ADII.d_eq_prod]

private theorem pl321_d_dvd {a b : ℕ} (hab : a ≤ b) : d a ∣ d b := by
  simp only [Masullo.ADII.d_eq_prod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hab)

private theorem pl321_qInt_dvd_d {n : ℕ} (hn : 0 < n) : qInt n ∣ d n := by
  rw [Masullo.ADII.d_eq_prod]
  have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hd := Finset.dvd_prod_of_mem (fun k ↦ qInt (k + 1)) hmem
  rwa [show n - 1 + 1 = n by omega] at hd

private theorem pl321_factorial_dvd : ∀ n i : ℕ, i ≤ n → d i * d (n - i) ∣ d n := by
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [Nat.le_zero.mp hi]
    simp only [Nat.zero_sub, Masullo.ADII.d_zero, one_mul]
    exact dvd_rfl
  | succ n ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [Masullo.ADII.d_zero, one_mul, Nat.sub_zero]
      exact dvd_rfl
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simp only [Nat.sub_self, Masullo.ADII.d_zero, mul_one]
      exact dvd_rfl
    obtain ⟨a, ha⟩ := ih (i - 1) (by omega)
    obtain ⟨b, hb⟩ := ih i (by omega)
    refine ⟨a + Polynomial.X ^ i * b, ?_⟩
    have hA1 : d (n + 1) = d n * qInt (n + 1) := pl321_d_succ n
    have hA2 : d i = d (i - 1) * qInt i := by
      have := pl321_d_succ (i - 1)
      rwa [show i - 1 + 1 = i by omega] at this
    have hA3 : d (n + 1 - i) = d (n - i) * qInt (n + 1 - i) := by
      have := pl321_d_succ (n - i)
      rwa [show n - i + 1 = n + 1 - i by omega] at this
    have hA4 : d n = d (i - 1) * d (n + 1 - i) * a := by
      rw [show n + 1 - i = n - (i - 1) by omega]; exact ha
    have hA5 : d n = d i * d (n - i) * b := hb
    have hA6 : qInt i + Polynomial.X ^ i * qInt (n + 1 - i) = qInt (n + 1) := by
      have := pl321_qInt_split (i := i) (n := n + 1) hi
      rwa [show n + 1 - i = n + 1 - i from rfl] at this
    linear_combination hA1 - d n * hA6 + qInt i * hA4 - (d (n + 1 - i) * a) * hA2 +
      (Polynomial.X ^ i * qInt (n + 1 - i)) * hA5 - (d i * Polynomial.X ^ i * b) * hA3

/-! ### cyclotomic divisibility -/

private theorem pl321_prime_cyclotomic {n : ℕ} (hn : 0 < n) : Prime (Polynomial.cyclotomic n ℤ) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (Polynomial.cyclotomic.irreducible hn)

private theorem pl321_prime_cyclotomic_rat {n : ℕ} (hn : 0 < n) :
    Prime (Polynomial.cyclotomic n ℚ) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (Polynomial.cyclotomic.irreducible_rat hn)

private theorem pl321_cyclotomic_dvd_qInt {n : ℕ} (hn : 1 < n) :
    Polynomial.cyclotomic n ℤ ∣ qInt n := by
  have hp := Polynomial.prod_cyclotomic_eq_geom_sum (show 0 < n by omega) ℤ
  rw [Masullo.ADII.qInt_eq_sum, ← hp]
  exact Finset.dvd_prod_of_mem _
    (Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors_self n (by omega)⟩)

private theorem pl321_not_dvd_qInt {j n : ℕ} (hj : 0 < j) (hjn : j < n) :
    ¬ (Polynomial.cyclotomic n ℤ ∣ qInt j) := by
  intro hdvd
  have hmapped := map_dvd (Polynomial.mapRingHom (Int.castRingHom ℚ)) hdvd
  simp only [Polynomial.coe_mapRingHom] at hmapped
  rw [Polynomial.map_cyclotomic_int, Masullo.ADII.qInt_eq_sum, Polynomial.map_sum] at hmapped
  simp only [Polynomial.map_pow, Polynomial.map_X] at hmapped
  rw [← Polynomial.prod_cyclotomic_eq_geom_sum hj ℚ] at hmapped
  obtain ⟨e, he, hdve⟩ :=
    Prime.exists_mem_finset_dvd (pl321_prime_cyclotomic_rat (show 0 < n by omega)) hmapped
  have hej : e ≤ j := by
    obtain ⟨-, hdiv⟩ := Finset.mem_erase.mp he
    obtain ⟨hd, hj0⟩ := Nat.mem_divisors.mp hdiv
    exact Nat.le_of_dvd hj hd
  exact (Polynomial.cyclotomic.irreducible_rat (show 0 < n by omega)).not_isUnit
    ((Polynomial.cyclotomic.isCoprime_rat (show n ≠ e by omega)).isUnit_of_dvd' dvd_rfl hdve)

private theorem pl321_not_dvd_d {i n : ℕ} (hin : i < n) (hn : 0 < n) :
    ¬ (Polynomial.cyclotomic n ℤ ∣ d i) := by
  intro hdvd
  rw [Masullo.ADII.d_eq_prod] at hdvd
  obtain ⟨k, hk, hdvk⟩ := Prime.exists_mem_finset_dvd (pl321_prime_cyclotomic hn) hdvd
  exact pl321_not_dvd_qInt (Nat.succ_pos k) (by have := Finset.mem_range.mp hk; omega) hdvk

private theorem pl321_cyclotomic_dvd_binom {i n : ℕ} (hi : 0 < i) (hin : i < n) :
    ∃ c : S, d n = d i * d (n - i) * c ∧ Polynomial.cyclotomic n ℤ ∣ c := by
  obtain ⟨c, hc⟩ := pl321_factorial_dvd n i hin.le
  have hn : 0 < n := by omega
  refine ⟨c, hc, ?_⟩
  have hdn : Polynomial.cyclotomic n ℤ ∣ d n :=
    (pl321_cyclotomic_dvd_qInt (by omega)).trans (pl321_qInt_dvd_d hn)
  rw [hc] at hdn
  rcases ((pl321_prime_cyclotomic hn).dvd_mul).mp hdn with h1 | h2
  · rcases ((pl321_prime_cyclotomic hn).dvd_mul).mp h1 with h3 | h4
    · exact absurd h3 (pl321_not_dvd_d hin hn)
    · exact absurd h4 (pl321_not_dvd_d (show n - i < n by omega) hn)
  · exact h2

/-! ### localization is injective on the polynomial ambient -/

private theorem pl321_loc_injective (m : ℕ) :
    Function.Injective (algebraMap P[m] (Localization (scalarDenoms P[m]))) := by
  have hle : scalarDenoms P[m] ≤ nonZeroDivisors P[m] := by
    rw [scalarDenoms, Submonoid.closure_le]
    rintro _ ⟨k, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rw [MvPolynomial.algebraMap_eq, ne_eq, MvPolynomial.C_eq_zero]
    intro hz
    have hev : ((k + 1 : ℕ) : ℤ) = 0 := by
      have h0 := congrArg (Polynomial.eval 1) hz
      simpa only [Masullo.ADII.qInt_eq_sum, Polynomial.eval_finsetSum, Polynomial.eval_pow,
        Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_one,
        Polynomial.eval_zero] using h0
    omega
  exact IsLocalization.injective _ hle

/-! ### corrected powers: convolution, vanishing, integral numerators -/

section Powers
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]

private theorem pl321_power_add (U : Presentation A R)
    (x y : Localization (scalarDenoms A)) (k : ℕ) :
    U.power k (x + y) = ∑ i ∈ Finset.range (k + 1), U.power i x * U.power (k - i) y := by
  apply U.localization_injective
  rw [U.power_spec, map_sum]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.range (k+1)) ↦
    show toPowerLocalization A (U.power i x * U.power (k - i) y) =
      U.powerInL' i x * U.powerInL' (k - i) y by rw [map_mul, U.power_spec, U.power_spec])]
  simp only [Presentation.powerInL', map_add, add_mul, U.powerLambda.lambda_add,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hi' : i ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  rw [← Nat.add_sub_of_le hi', pow_add, Nat.add_sub_cancel_left]
  ac_rfl

private theorem pl321_power_zero_arg (U : Presentation A R) {k : ℕ} (hk : k ≠ 0) :
    U.power k (0 : Localization (scalarDenoms A)) = 0 := by
  apply U.localization_injective
  rw [U.power_spec, map_zero, Presentation.powerInL', map_zero, zero_mul,
    U.powerLambda.lambda_apply_zero_of_ne_zero hk, mul_zero]

private theorem pl321_exists_num (U : Presentation A R) (v : A) (k : ℕ) :
    ∃ z : A, algebraMap A (Localization (scalarDenoms A)) z =
      algebraMap A (Localization (scalarDenoms A)) (algebraMap S A (Masullo.ADII.d k)) *
        U.power k (algebraMap A (Localization (scalarDenoms A)) v) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      exact ⟨1, by rw [map_one, Masullo.ADII.d_zero, map_one, map_one, U.power_zero, mul_one]⟩
    | (k + 1) =>
      obtain ⟨F, hF⟩ : ∃ F : ℕ → A, ∀ j ≤ k,
          algebraMap A (Localization (scalarDenoms A)) (F j) =
            algebraMap A (Localization (scalarDenoms A)) (algebraMap S A (Masullo.ADII.d j)) *
              U.power j (algebraMap A (Localization (scalarDenoms A)) v) := by
        have hx : ∀ j : ℕ, ∃ z : A, j ≤ k →
            algebraMap A (Localization (scalarDenoms A)) z =
              algebraMap A (Localization (scalarDenoms A)) (algebraMap S A (Masullo.ADII.d j)) *
                U.power j (algebraMap A (Localization (scalarDenoms A)) v) := by
          intro j
          by_cases hj : j ≤ k
          · obtain ⟨z, hz⟩ := ih j (by omega)
            exact ⟨z, fun _ ↦ hz⟩
          · exact ⟨0, fun hc ↦ absurd hc hj⟩
        choose F hF using hx
        exact ⟨F, fun j hj ↦ hF j hj⟩
      obtain ⟨G, hG⟩ : ∃ G : ℕ → S, ∀ j ≤ k, Masullo.ADII.d k = Masullo.ADII.d j * G j := by
        have hx : ∀ j : ℕ, ∃ c : S, j ≤ k → Masullo.ADII.d k = Masullo.ADII.d j * c := by
          intro j
          by_cases hj : j ≤ k
          · obtain ⟨c, hc⟩ := pl321_d_dvd hj
            exact ⟨c, fun _ ↦ hc⟩
          · exact ⟨0, fun hc ↦ absurd hc hj⟩
        choose G hG using hx
        exact ⟨G, fun j hj ↦ hG j hj⟩
      refine ⟨∑ j ∈ Finset.Icc 1 (k + 1), algebraMap S A (G (k + 1 - j)) *
        algebraMap S A Masullo.ADII.h ^ (j - 1) * U.lambda.lambda j v * F (k + 1 - j), ?_⟩
      have hspec := U.existsUnique_scalarLambda.exists.choose_spec
      have hrec := U.power_rec_localized (algebraMap A (Localization (scalarDenoms A)) v)
        (Nat.succ_pos k)
      simp only [hspec.2] at hrec
      rw [map_sum, pl321_d_succ k, map_mul, map_mul, mul_assoc, hrec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      have hj' : k + 1 - j ≤ k := by omega
      have hGj : algebraMap A (Localization (scalarDenoms A))
            (algebraMap S A (Masullo.ADII.d k)) =
          algebraMap A (Localization (scalarDenoms A))
            (algebraMap S A (Masullo.ADII.d (k + 1 - j))) *
          algebraMap A (Localization (scalarDenoms A)) (algebraMap S A (G (k + 1 - j))) := by
        rw [← map_mul, ← map_mul, ← hG _ hj']
      simp only [map_mul, map_pow]
      rw [hF _ hj', hGj]
      ring

private theorem pl321_num_line (U : Presentation A R) {l : A} (hl : U.lambda.IsLine l) (k : ℕ) :
    algebraMap A (Localization (scalarDenoms A)) (l ^ k) =
      algebraMap A (Localization (scalarDenoms A)) (algebraMap S A (Masullo.ADII.d k)) *
        U.power k (algebraMap A (Localization (scalarDenoms A)) l) := by
  induction k with
  | zero => rw [pow_zero, map_one, Masullo.ADII.d_zero, map_one, map_one, U.power_zero, mul_one]
  | succ k ih =>
    have hspec := U.existsUnique_scalarLambda.exists.choose_spec
    have hrec := U.power_rec_localized (algebraMap A (Localization (scalarDenoms A)) l)
      (Nat.succ_pos k)
    simp only [hspec.2] at hrec
    rw [pl321_d_succ k, map_mul, map_mul, mul_assoc, hrec,
      Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) ?_]
    · rw [show (1 : ℕ) - 1 = 0 from rfl, show k + 1 - 1 = k from rfl, pow_zero,
        U.lambda.lambda_one, one_mul, pow_succ, map_mul, ih]
      ring
    · intro j hj hne
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      rw [hl.lambda_eq_zero (show 2 ≤ j by omega), map_zero, mul_zero, zero_mul]

end Powers

end CyclotomicNumerators

/- For A.3.4.16 and A.3.4.19 we need an inclusion on completed envelopes only when
the equations of one presentation occur among those of the other. The mixed
generators then retain their total weights. The constructions below specialize
the renaming and continuity arguments also used in OrderedFamilies, which
depends on this file through the affine pullback. -/
section CommonEnvelope

-- For the two vertex inclusions the renamed list is a sublist of the face
-- equations. We only need preservation of weights for those inclusions.
private theorem pl349_rename_mem {a b : ℕ} (v : Fin a → Fin b) {x : P[a]}
    (hx : x ∈ scalarDenoms P[a]) : MvPolynomial.rename (R := S) v x ∈ scalarDenoms P[b] := by
  have hle : scalarDenoms P[a] ≤ (scalarDenoms P[b]).comap (MvPolynomial.rename (R := S) v).toMonoidHom := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    show MvPolynomial.rename (R := S) v (algebraMap S P[a] (Masullo.ADII.qInt (k + 1))) ∈ scalarDenoms P[b]
    rw [(MvPolynomial.rename (R := S) v).commutes]
    exact Submonoid.subset_closure ⟨k, rfl⟩
  exact hle hx

private theorem pl349_val_eq_zero_of_le {R : Type*} [CommRing R] [Algebra S R]
    (T : PolynomialPresentation R) (x : T.data.completedModule) {n k : ℕ} (hnk : n ≤ k)
    (hx : x.val k = 0) : x.val n = 0 := by
  induction k, hnk using Nat.le_induction with
  | base => exact hx
  | succ k _ ih =>
    have hc : Submodule.factor (T.data.level_anti (Nat.succ_le_succ (Nat.le_succ k))
        (Nat.succ_le_succ (Nat.le_succ k))) (x.val (k+1)) = x.val k := x.2 k
    exact ih (by rw [← hc, hx, map_zero])

section Pl349Lambda
open MvPolynomial TauCeti

private theorem pl349_map_lambda_of_adams {A B : Type*} [CommRing A] [CommRing B]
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

private theorem pl349_rename_lambda {R₁ R₂ : Type*} [CommRing R₁] [Algebra S R₁]
    [CommRing R₂] [Algebra S R₂] (T : PolynomialPresentation R₁)
    (W : PolynomialPresentation R₂) (v : Fin T.vars → Fin W.vars) (n : ℕ) (x : P[T.vars]) :
    rename v (T.data.lambda.lambda n x) = W.data.lambda.lambda n (rename v x) := by
  apply pl349_map_lambda_of_adams (rename v).toRingHom _ n x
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

end Pl349Lambda
section Pl349Envelope
variable {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
  (T : PolynomialPresentation R) (U : PolynomialPresentation Q) (v : Fin T.vars → Fin U.vars)
local notation "LT" => Localization (scalarDenoms P[T.vars])
local notation "LU" => Localization (scalarDenoms P[U.vars])
local notation "ιT" => algebraMap P[T.vars] LT
local notation "ιU" => algebraMap P[U.vars] LU

/-- Renaming of variables on the localized polynomial rings. -/
private def pl349_loc : LT →+* LU :=
  IsLocalization.map (M := scalarDenoms P[T.vars]) (T := scalarDenoms P[U.vars]) LU
    (MvPolynomial.rename v (R := S)).toRingHom (fun _ hx ↦ pl349_rename_mem v hx)

private theorem pl349_loc_alg (p : P[T.vars]) :
    pl349_loc T U v (ιT p) = ιU (MvPolynomial.rename v p) :=
  IsLocalization.map_eq (M := scalarDenoms P[T.vars]) (T := scalarDenoms P[U.vars])
    (fun _ hx ↦ pl349_rename_mem v hx) p

private theorem pl349_loc_mk (p : P[T.vars]) (s : scalarDenoms P[T.vars]) :
    pl349_loc T U v (IsLocalization.mk' LT p s) =
      IsLocalization.mk' LU (MvPolynomial.rename v p)
        (⟨_, pl349_rename_mem v s.property⟩ : scalarDenoms P[U.vars]) :=
  IsLocalization.map_mk' (M := scalarDenoms P[T.vars]) (T := scalarDenoms P[U.vars])
    (fun _ hx ↦ pl349_rename_mem v hx) p s

private theorem pl349_rename_algebraMap (c : S) :
    MvPolynomial.rename v (algebraMap S P[T.vars] c) = algebraMap S P[U.vars] c :=
  (MvPolynomial.rename v (R := S)).commutes c

private theorem pl349_qInt_unit {n : ℕ} (hn : 0 < n) :
    IsUnit (ιU (algebraMap S P[U.vars] (Masullo.ADII.qInt n))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact IsLocalization.map_units (M := scalarDenoms P[U.vars]) LU
    ⟨_, Submonoid.subset_closure ⟨k, rfl⟩⟩

private theorem pl349_loc_power (x : P[T.vars]) (hx : x ∈ RingHom.ker T.data.ε.toRingHom)
    (hx' : MvPolynomial.rename v x ∈ RingHom.ker U.data.ε.toRingHom) (n : ℕ) :
    pl349_loc T U v (T.data.power n (ιT x)) =
      U.data.power n (ιU (MvPolynomial.rename v x)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [T.data.power_zero, U.data.power_zero, map_one]
    refine (pl349_qInt_unit U hn).mul_left_cancel ?_
    have e := congrArg (pl349_loc T U v) (T.data.power_rec x hx hn)
    rw [map_mul, pl349_loc_alg, pl349_rename_algebraMap, map_sum] at e
    rw [e, U.data.power_rec _ hx' hn]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_Icc.mp hj).1
    rw [map_mul, pl349_loc_alg, ih (n - j) (by omega), map_mul (MvPolynomial.rename v), map_pow,
      pl349_rename_algebraMap, pl349_rename_lambda T U v]

/-- The product of corrected powers attached to a finite family of exponents and equations. -/
private def pl349_prod (m : Multiset (ℕ × P[U.vars])) : LU :=
  (m.map fun z ↦ U.data.power z.1 (ιU z.2)).prod

/-- Products of corrected powers of the family `M` with total weight at least `w`. -/
private def pl349_fil (M : Multiset P[U.vars]) (w : ℕ) : Submodule P[U.vars] LU :=
  Submodule.span _ {y | ∃ m : Multiset (ℕ × P[U.vars]), m.map Prod.snd = M ∧
    w ≤ (m.map Prod.fst).sum ∧ y = pl349_prod U m}

private theorem pl349_fil_mono {M N : Multiset P[U.vars]} (h : M ≤ N) (w : ℕ) :
    pl349_fil U M w ≤ pl349_fil U N w := by
  obtain ⟨K, rfl⟩ := Multiset.le_iff_exists_add.mp h
  refine Submodule.span_mono ?_
  rintro _ ⟨m, hm, hw, rfl⟩
  refine ⟨m + K.map fun x ↦ (0, x), ?_, ?_, ?_⟩
  · rw [Multiset.map_add, hm, Multiset.map_map]
    exact congrArg (M + ·) (Multiset.map_id' K)
  · rw [Multiset.map_add, Multiset.sum_add]
    exact hw.trans (Nat.le_add_right _ _)
  · simp only [pl349_prod, Multiset.map_add, Multiset.prod_add, Multiset.map_map,
      Function.comp_apply, U.data.power_zero, Multiset.map_const', Multiset.prod_replicate, one_pow,
      mul_one]

private theorem pl349_list_lift (L : List P[U.vars]) (m : Multiset (ℕ × P[U.vars]))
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

private theorem pl349_fil_tail (w : ℕ) :
    pl349_fil U (List.ofFn U.data.equation : Multiset P[U.vars]) w ≤
      (U.data.tail w).map U.data.mixedSpan.subtype := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, hw, rfl⟩
  obtain ⟨l, rfl, hl⟩ := pl349_list_lift U _ m hm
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
  · rw [pl349_prod, Multiset.map_coe, Multiset.prod_coe, hlf, List.map_ofFn, List.prod_ofFn]
    rfl

private def pl349_subperm : Prop :=
  List.Subperm ((List.ofFn T.data.equation).map (MvPolynomial.rename v))
    (List.ofFn U.data.equation)

variable {T U v}

private theorem pl349_eq_mem_ker {x : P[U.vars]} (hx : x ∈ List.ofFn U.data.equation) :
    x ∈ RingHom.ker U.data.ε.toRingHom := by
  rw [← U.data.generates]
  exact Ideal.subset_span (List.mem_ofFn.mp hx)

private theorem pl349_loc_mixed (H : pl349_subperm T U v) (ν : Fin T.data.arity → ℕ) :
    pl349_loc T U v (T.data.mixed ν) ∈
      (U.data.tail (∑ i, ν i)).map U.data.mixedSpan.subtype := by
  let l := (List.ofFn T.data.equation).map (MvPolynomial.rename v)
  have hle : (l : Multiset P[U.vars]) ≤ (List.ofFn U.data.equation : Multiset _) := H
  let m : Multiset (ℕ × P[U.vars]) :=
    (List.ofFn fun i ↦ (ν i, MvPolynomial.rename v (T.data.equation i)) : List (ℕ × P[U.vars]))
  have hm : m.map Prod.snd = (l : Multiset _) := by
    dsimp only [l]
    rw [Multiset.map_coe, List.map_ofFn, List.map_ofFn]
    rfl
  have h := pl349_fil_tail U (∑ i, ν i) (pl349_fil_mono U hle _ (Submodule.subset_span
    (show pl349_prod U m ∈ {y | ∃ z : Multiset (ℕ × P[U.vars]), z.map Prod.snd = (l : Multiset _) ∧
      ∑ i, ν i ≤ (z.map Prod.fst).sum ∧ y = pl349_prod U z} from
      ⟨m, hm, by rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]; exact le_rfl, rfl⟩)))
  have he : pl349_loc T U v (T.data.mixed ν) = pl349_prod U m := by
    rw [Presentation.mixed, map_prod, pl349_prod, Multiset.map_coe, Multiset.prod_coe,
      List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine pl349_loc_power T U v _ (pl349_eq_mem_ker (List.mem_ofFn.mpr ⟨i, rfl⟩)) ?_ _
    exact pl349_eq_mem_ker (H.subset (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩))
  rwa [he]

private theorem pl349_loc_smul (p : P[T.vars]) (z : LT) :
    pl349_loc T U v (p • z) = MvPolynomial.rename v p • pl349_loc T U v z := by
  rw [Algebra.smul_def, map_mul, pl349_loc_alg, Algebra.smul_def]

private theorem pl349_loc_mem (H : pl349_subperm T U v) (z : T.data.mixedSpan) :
    pl349_loc T U v z.val ∈ U.data.mixedSpan := by
  obtain ⟨z, hz⟩ := z
  dsimp only
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ν, rfl⟩ := hx
    obtain ⟨y, -, hy⟩ := pl349_loc_mixed H ν
    exact hy ▸ y.property
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul p x _ hx => rw [pl349_loc_smul]; exact Submodule.smul_mem _ _ hx

/-- Renaming on the algebraic mixed spans. -/
private def pl349_span (H : pl349_subperm T U v) :
    T.data.mixedSpan →ₛₗ[(MvPolynomial.rename v (R := S)).toRingHom] U.data.mixedSpan where
  toFun z := ⟨pl349_loc T U v z.val, pl349_loc_mem H z⟩
  map_add' x y := Subtype.ext (map_add (pl349_loc T U v) x.val y.val)
  map_smul' p x := Subtype.ext (pl349_loc_smul p x.val)

private theorem pl349_span_tail (H : pl349_subperm T U v) (N : ℕ) :
    T.data.tail N ≤ (U.data.tail N).comap (pl349_span H) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ν, hν, rfl⟩
  obtain ⟨y, hy, hyz⟩ := pl349_loc_mixed H ν
  have he : pl349_span H (T.data.generator ν) = y := Subtype.ext hyz.symm
  have ht : U.data.tail (∑ i, ν i) ≤ U.data.tail N :=
    Submodule.span_mono (Set.image_mono fun ν' (h : ∑ i, ν i ≤ ∑ i, ν' i) ↦ show N ≤ _ from le_trans hν h)
  exact Submodule.mem_comap.mpr (he ▸ ht hy)

private theorem pl349_span_level (H : pl349_subperm T U v) (m N : ℕ) :
    T.data.level m N ≤ (U.data.level m N).comap (pl349_span H) := by
  have hc (c : S) (x : T.data.mixedSpan) : pl349_span H (algebraMap S P[T.vars] c • x) =
      algebraMap S P[U.vars] c • pl349_span H x := by
    rw [LinearMap.map_smulₛₗ]
    exact congrArg (· • pl349_span H x) (pl349_rename_algebraMap T U v c)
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
    exact Submodule.smul_mem_pointwise_smul _ _ _ (pl349_span_tail H N hy)

/-- Renaming on the two-precision completion. -/
private def pl349_coeff (H : pl349_subperm T U v) :
    T.data.completedModule →ₗ[S] U.data.completedModule where
  toFun x := ⟨fun n ↦ Submodule.mapQ _ _ (pl349_span H) (pl349_span_level H (n+1) (n+1)) (x.val n), by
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
    change Submodule.mapQ _ _ (pl349_span H) (pl349_span_level H (n+1) (n+1)) (c • x.val n) =
      c • Submodule.mapQ _ _ (pl349_span H) (pl349_span_level H (n+1) (n+1)) (x.val n)
    rw [← algebraMap_smul P[T.vars] c (x.val n), LinearMap.map_smulₛₗ,
      ← algebraMap_smul P[U.vars] c]
    exact congrArg (· • _) (pl349_rename_algebraMap T U v c)

private theorem pl349_coeff_cont (H : pl349_subperm T U v) (n : ℕ) (x : T.data.completedModule)
    (hx : x.val n = 0) : (pl349_coeff H x).val n = 0 := by
  change Submodule.mapQ _ _ (pl349_span H) (pl349_span_level H (n+1) (n+1)) (x.val n) = 0
  rw [hx, map_zero]

private theorem pl349_coeff_of (H : pl349_subperm T U v) (z : T.data.mixedSpan) :
    pl349_coeff H (T.data.toCompleted z) = U.data.toCompleted (pl349_span H z) := rfl

private theorem pl349_coeff_ext (F G : T.data.completedModule →ₗ[S] U.data.completedModule)
    (hF : ∀ n, ∃ k, ∀ x, x.val k = 0 → (F x).val n = 0)
    (hG : ∀ n, ∃ k, ∀ x, x.val k = 0 → (G x).val n = 0)
    (h : ∀ z, F (T.data.toCompleted z) = G (T.data.toCompleted z)) : F = G := by
  refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨a, ha⟩ := hF n
  obtain ⟨b, hb⟩ := hG n
  obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ (x.val (max a b))
  have hd' : (x - T.data.toCompleted d).val (max a b) = 0 := sub_eq_zero.mpr hd.symm
  have e1 := ha _ (pl349_val_eq_zero_of_le T _ (le_max_left a b) hd')
  have e2 := hb _ (pl349_val_eq_zero_of_le T _ (le_max_right a b) hd')
  rw [map_sub] at e1 e2
  have e1' : (F x).val n = (F (T.data.toCompleted d)).val n := sub_eq_zero.mp e1
  have e2' : (G x).val n = (G (T.data.toCompleted d)).val n := sub_eq_zero.mp e2
  rw [e1', e2', h]

private theorem pl349_coeff_partial (H : pl349_subperm T U v) (hv : Function.Injective v)
    (t : Fin T.vars) : pl349_coeff H ∘ₗ T.partialOp t = U.partialOp (v t) ∘ₗ pl349_coeff H := by
  obtain ⟨hT, hTc⟩ := T.partialOp_spec t
  obtain ⟨hU, hUc⟩ := U.partialOp_spec (v t)
  refine pl349_coeff_ext _ _ (fun n ↦ ?_) (fun n ↦ ?_) fun z ↦ ?_
  · obtain ⟨k, hk⟩ := hTc n
    exact ⟨k, fun x hx ↦ pl349_coeff_cont H n _ (hk x hx)⟩
  · obtain ⟨k, hk⟩ := hUc n
    exact ⟨k, fun x hx ↦ hk _ (pl349_coeff_cont H k x hx)⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hT, pl349_coeff_of, pl349_coeff_of, hU]
    refine congrArg U.data.toCompleted (Subtype.ext ?_)
    change pl349_loc T U v (localPartial t z.val) = localPartial (v t) (pl349_loc T U v z.val)
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.mk'_surjective (scalarDenoms P[T.vars]) z.val
    rw [← hps]
    dsimp only
    rw [pl349_loc_mk, localPartial_fraction, localPartial_fraction, pl349_loc_mk]
    exact congrArg (fun x ↦ IsLocalization.mk' LU x _) (jackson_rename ⟨v, hv⟩ t p).symm

private theorem pl349_partial_coeff_zero (H : pl349_subperm T U v) (hv : Function.Injective v)
    (u : Fin U.vars) (hu : u ∉ Set.range v) : U.partialOp u ∘ₗ pl349_coeff H = 0 := by
  obtain ⟨hU, hUc⟩ := U.partialOp_spec u
  refine pl349_coeff_ext _ _ (fun n ↦ ?_) (fun n ↦ ⟨0, fun x _ ↦ rfl⟩) fun z ↦ ?_
  · obtain ⟨k, hk⟩ := hUc n
    exact ⟨k, fun x hx ↦ hk _ (pl349_coeff_cont H k x hx)⟩
  · rw [LinearMap.comp_apply, pl349_coeff_of, hU, LinearMap.zero_apply, ← map_zero U.data.toCompleted]
    refine congrArg U.data.toCompleted (Subtype.ext ?_)
    change localPartial u (pl349_loc T U v z.val) = 0
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.mk'_surjective (scalarDenoms P[T.vars]) z.val
    rw [← hps]
    dsimp only
    rw [pl349_loc_mk, localPartial_fraction]
    exact (congrArg (fun x ↦ IsLocalization.mk' LU x _)
      (jackson_rename_eq_zero ⟨v, hv⟩ u hu p)).trans (IsLocalization.mk'_zero _)

/-- The induced map on forms in degree `r`. -/
private def pl349_form (H : pl349_subperm T U v) (r : ℕ) :
    ((Fin r ↪o Fin T.vars) → T.data.completedModule) →ₗ[S]
      ((Fin r ↪o Fin U.vars) → U.data.completedModule) :=
  LinearMap.pi fun I ↦ ∑ K : Fin r ↪o Fin T.vars,
    wedgeDet I (v ∘ K) • (pl349_coeff H ∘ₗ LinearMap.proj K)

private theorem pl349_form_apply (H : pl349_subperm T U v) (r : ℕ)
    (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) (I : Fin r ↪o Fin U.vars) :
    pl349_form H r y I = ∑ K : Fin r ↪o Fin T.vars, wedgeDet I (v ∘ K) • pl349_coeff H (y K) := by
  simp only [pl349_form, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem pl349_form_comm (H : pl349_subperm T U v) (hv : Function.Injective v) (r : ℕ)
    (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) :
    ADII.jacksonDifferential U.partialOp r (pl349_form H r y) =
      pl349_form H (r+1) (ADII.jacksonDifferential T.partialOp r y) := by
  funext I'
  rw [jd_apply, pl349_form_apply]
  simp only [pl349_form_apply, jd_apply, map_sum, map_smul]
  have hΦ (t : Fin T.vars) (x : T.data.completedModule) :
      pl349_coeff H (T.partialOp t x) = (U.partialOp (v t) ∘ₗ pl349_coeff H) x := by
    rw [← pl349_coeff_partial H hv]
    rfl
  simp only [hΦ]
  exact pullback_comm_core ⟨v, hv⟩ (fun u ↦ U.partialOp u ∘ₗ pl349_coeff H)
    (pl349_partial_coeff_zero H hv) y I'

private theorem pl349_complex_d {R : Type*} [CommRing R] [Algebra S R]
    (W : PolynomialPresentation R) (r : ℕ) :
    W.complex.d r (r+1) = ModuleCat.ofHom (ADII.jacksonDifferential W.partialOp r) := by
  simp only [PolynomialPresentation.complex, ADII.jacksonComplex, CochainComplex.of_d]

/-- Existence of the strict inclusion for a sublist of equations. -/
private theorem pl349_exists_inclusion (H : pl349_subperm T U v) (hv : Function.Injective v) :
    ∃ f : T.complex ⟶ U.complex,
      ∀ r (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) (I : Fin r ↪o Fin U.vars),
        f.f r y I = ∑ K : Fin r ↪o Fin T.vars, wedgeDet I (v ∘ K) • pl349_coeff H (y K) := by
  let f : T.complex ⟶ U.complex := CochainComplex.ofHom
    (fun r ↦ ModuleCat.ofHom (pl349_form H r)) (fun r ↦ by
      rw [pl349_complex_d, pl349_complex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun y ↦ (pl349_form_comm H hv r y).symm))
  exact ⟨f, pl349_form_apply H⟩

end Pl349Envelope

section Pl349Dvd
open Masullo.ADII (qInt)

private theorem pl349_h_dvd_qInt (k : ℕ) : h ∣ qInt k - (k : S) := by
  rw [Masullo.ADII.qInt_eq_sum]
  have : ((k : ℕ) : S) = ∑ i ∈ Finset.range k, (1 : S) := by simp
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have := sub_dvd_pow_sub_pow (Polynomial.X : S) 1 i
  rwa [one_pow] at this

private theorem pl349_h_dvd_d (N : ℕ) : h ∣ Masullo.ADII.d N - (N.factorial : S) := by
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
    exact (ih.mul_right _).add ((pl349_h_dvd_qInt (N+1)).mul_left _)

end Pl349Dvd

section Pl349Colon
open Masullo.ADII (qInt)
open scoped Pointwise
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R] (U : Presentation A R)
local notation "L" => Localization (scalarDenoms A)
local notation "ι" => algebraMap A L
local notation "hA" => algebraMap S A h

private theorem pl349_mixed_update (ν : Fin U.arity → ℕ) (j : Fin U.arity) (t : ℕ) :
    U.mixed (Function.update ν j t) = U.power t (ι (U.equation j)) *
      ∏ i ∈ Finset.univ.erase j, U.power (ν i) (ι (U.equation i)) := by
  rw [Presentation.mixed, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem pl349_one_step (ν : Fin U.arity → ℕ) (j : Fin U.arity) :
    ∃ y : U.mixedSpan, U.equation j • U.generator ν -
      ((ν j + 1 : ℕ) : A) • U.generator (Function.update ν j (ν j + 1)) = hA • y := by
  set f := U.equation j
  set k := ν j + 1
  have hf : f ∈ RingHom.ker U.ε.toRingHom := U.generates ▸ Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨e, he⟩ := pl349_h_dvd_qInt k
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
    exact pl349_mixed_update U ν j (ν j)
  have hq : ι (algebraMap S A (qInt k)) - ι ((k : ℕ) : A) = ι hA * ι (algebraMap S A e) := by
    rw [← map_mul, ← map_mul, ← map_natCast (algebraMap S A), ← map_sub, ← map_sub, he]
  simp only [pl349_mixed_update, hmν]
  simp only [← mul_assoc, ← Finset.sum_mul]
  set Rr := ∏ i ∈ Finset.univ.erase j, U.power (ν i) (ι (U.equation i))
  linear_combination (-Rr) * hrec + (U.power k (ι f) * Rr) * hq

private theorem pl349_iter (ν : Fin U.arity → ℕ) (j : Fin U.arity) (t : ℕ) :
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
    obtain ⟨z, hz⟩ := pl349_one_step U (Function.update ν j (ν j + t)) j
    rw [Function.update_self, Function.update_idem] at hz
    refine ⟨(((ν j + t).descFactorial t : ℕ) : A) • z + U.equation j • y, ?_⟩
    rw [← add_assoc, Nat.succ_descFactorial_succ, Nat.cast_mul]
    linear_combination (norm := module) U.equation j • hy +
      (((ν j + t).descFactorial t : ℕ) : A) • hz

private theorem pl349_pow_generator_mem (ν : Fin U.arity → ℕ) (j : Fin U.arity) (N : ℕ) :
    U.equation j ^ N • U.generator ν ∈ U.level 1 N := by
  obtain ⟨y, hy⟩ := pl349_iter U ν j N
  set γ := U.generator (Function.update ν j (ν j + N))
  have hγ : γ ∈ U.tail N := by
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    have := Finset.single_le_sum (f := Function.update ν j (ν j + N)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
    rw [Function.update_self] at this
    exact le_trans (Nat.le_add_left _ _) this
  obtain ⟨e, he⟩ := pl349_h_dvd_d N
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

private theorem pl349_pow_mem (j : Fin U.arity) (N : ℕ) (a : U.mixedSpan) :
    U.equation j ^ N • a ∈ U.level 1 N := by
  obtain ⟨z, hz⟩ := a
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ν, rfl⟩ := hx
    exact pl349_pow_generator_mem U ν j N
  | zero => rw [show (⟨0, _⟩ : U.mixedSpan) = 0 from rfl, smul_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, Submodule.add_mem _ hx hy⟩ : U.mixedSpan) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl,
      smul_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx =>
    rw [show (⟨c • x, Submodule.smul_mem _ c hx⟩ : U.mixedSpan) = c • ⟨x, hx⟩ from rfl,
      smul_comm]
    exact Submodule.smul_mem _ _ ihx

private theorem pl349_pow_colon (j : Fin U.arity) (N m : ℕ) :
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
    obtain ⟨w, hw, w', hw', hww⟩ := Submodule.mem_sup.mp (pl349_pow_mem U j N u')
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

private theorem pl349_exists_pow_colon (m N : ℕ) :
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
    exact ⟨N * m, pl349_pow_colon U j N m⟩
  · rw [← U.generates]
    exact Submodule.FG.sup (Submodule.fg_span (Set.finite_singleton _))
      (Submodule.fg_span (Set.finite_range _))

end Pl349Colon

section Pl349Natural
variable {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
  {T : PolynomialPresentation R} {U : PolynomialPresentation Q}

variable {φ : R →ₐ[S] Q} (l : ParameterLift T U φ)

/-- The coefficient map of a polynomial presentation is continuous. -/
private theorem pl349_coeffMap_cont (T : PolynomialPresentation R) (n : ℕ) :
    ∃ r, ∀ x : AdicCompletion T.ordinaryIdeal P[T.vars], x.val r = 0 → (T.coeffMap x).val n = 0 := by
  obtain ⟨r, hr⟩ := pl349_exists_pow_colon T.data (n+1) (n+1)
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

/-- The envelope map and the ordinary map agree through the coefficient maps. -/
private theorem pl349_coeff_natural (H : pl349_subperm T U l.vars)
    (x : AdicCompletion T.ordinaryIdeal P[T.vars]) :
    pl349_coeff H (T.coeffMap x) = U.coeffMap (l.ordinaryMap x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨a, ha⟩ := pl349_coeffMap_cont T n
  obtain ⟨b, hb⟩ := pl349_coeffMap_cont U n
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective _ (x.val (max a b))
  set y := algebraMap P[T.vars] (AdicCompletion T.ordinaryIdeal P[T.vars]) p with hy
  have hxy : (x - y).val (max a b) = 0 := by
    rw [AdicCompletion.val_sub_apply, ← hp]
    exact sub_self _
  have e1 : (pl349_coeff H (T.coeffMap (x - y))).val n = 0 :=
    pl349_coeff_cont H n _ (ha _ (adic_val_eq_zero_of_le _ (le_max_left a b) hxy))
  have e2 : (U.coeffMap (l.ordinaryMap (x - y))).val n = 0 :=
    hb _ (mapₐ_cont _ l.ideal_le b _ (adic_val_eq_zero_of_le _ (le_max_right a b) hxy))
  rw [map_sub, map_sub] at e1 e2
  have hyy : pl349_coeff H (T.coeffMap y) = U.coeffMap (l.ordinaryMap y) := by
    have h1 : l.ordinaryMap (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.rename l.vars p) := by
      rw [ParameterLift.ordinaryMap, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
        AdicCompletion.mapₐ_of, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]
    rw [hy, h1, T.ordinary_maps_spec.1, U.ordinary_maps_spec.1, PolynomialPresentation.coeff,
      PolynomialPresentation.coeff, pl349_coeff_of]
    refine congrArg U.data.toCompleted (Subtype.ext ?_)
    change pl349_loc T U l.vars (p • T.data.mixed fun _ ↦ 0) =
      MvPolynomial.rename l.vars p • U.data.mixed fun _ ↦ 0
    rw [pl349_loc_smul, T.data.mixed_zero, U.data.mixed_zero, map_one]
  have e1' : (pl349_coeff H (T.coeffMap x)).val n = (pl349_coeff H (T.coeffMap y)).val n :=
    sub_eq_zero.mp e1
  have e2' : (U.coeffMap (l.ordinaryMap x)).val n = (U.coeffMap (l.ordinaryMap y)).val n :=
    sub_eq_zero.mp e2
  rw [e1', e2', hyy]

/-- The inclusion into the common envelope extends the ordinary map. -/
private theorem pl349_k_natural (H : pl349_subperm T U l.vars) :
    ∃ u : T.complex ⟶ U.complex, T.k ≫ u = l.map ≫ U.k := by
  obtain ⟨f, hfa⟩ := pl349_exists_inclusion H l.vars.injective
  refine ⟨f, ?_⟩
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
  funext I
  have h1 := hfa r (T.k.f r y) I
  have h2 := U.ordinary_maps_spec.2.2 r (l.map.f r y) I
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [show (l.map.f r y) I = _ from ParameterLift.map_f_apply l r y I, map_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [LinearMap.map_smul_of_tower, ← pl349_coeff_natural l H, ← T.ordinary_maps_spec.2.2 r y K]

end Pl349Natural

end CommonEnvelope

section Pl349Jacobian
open MvPolynomial

/-- The relative Jacobian of a square presentation over an étale chart is invertible. -/
private theorem pl349_jacobian {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d)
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

end Pl349Jacobian

/- The two-vertex constant flag gives the common presentation in A.3.4.16.
We retain the first coordinate block as the frame. The other vertex will
be compared to it using a permutation on the common target. -/
section CommonFrame

private def pl349_diffs {P α : Type*} [AddCommGroup P] {r : ℕ} (D : α → Fin r → P)
    (l : List α) : List P :=
  (l.zipWith (fun i j ↦ List.ofFn fun k ↦ D j k - D i k) l.tail).flatten

private theorem pl349_flatMap_sublist {α β : Type*} {l l' : List α} (h : l.Sublist l')
    {f g : α → List β} (hfg : ∀ a, (f a).Sublist (g a)) : (l.flatMap f).Sublist (l'.flatMap g) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons a _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (hfg a).append ih

variable {R : Type} [CommRing R] [Algebra S R] {r : ℕ} {g : Chart S R r}
  {ι : Type} (A : ι → FramedPresentation g)

private theorem pl349_nontrivial (T : FramedPresentation g) : Nontrivial R := by
  have hof : Ideal.ofList (List.ofFn T.data.equation) = Ideal.span (Set.range T.data.equation) :=
    congrArg Ideal.span (Set.ext fun a ↦ List.mem_ofFn' _ a)
  by_contra hc
  rw [not_nontrivial_iff_subsingleton] at hc
  apply T.regular.top_ne_smul
  have h1 : (1 : P[T.vars]) ∈ RingHom.ker T.data.ε.toRingHom := by
    rw [RingHom.mem_ker]; exact Subsingleton.elim _ _
  rw [← T.data.generates, ← hof] at h1
  rw [Ideal.smul_eq_mul, Ideal.mul_top, (Ideal.eq_top_iff_one _).mpr h1]

private def pl349_fl {n : ℕ} (f : Fin (n+1) → ι) : PresentationFlag n where
  rings := (Functor.const _).obj (CommAlgCat.of S R)
  etale _ := RingHom.Etale.of_bijective (f := (AlgHom.id S R).toRingHom) Function.bijective_id
  nonzero i := pl349_nontrivial (A (f i))
  vertex i := (A (f i)).toPolynomialPresentation
  regular i := (A (f i)).regular
  dim := r
  aux := g
  lift i t := MvPolynomial.X ((A (f i)).coord t)
  lift_spec i t := by
    have h := AlgHom.congr_fun (A (f i)).extendsChart (MvPolynomial.X t)
    rw [AlgHom.comp_apply, MvPolynomial.rename_X] at h
    exact h

/-- The selector equation of a pair in a full face. -/
private def pl349_selEq {k : ℕ} (f : Fin (k+1) → ι) (s : (pl349_fl A f).Selectors)
    (i j : (Finset.univ : Finset (Fin (k+1)))) :
    Option P[(pl349_fl A f).faceSize Finset.univ] :=
  if h : i < j then
    let t := MvPolynomial.X ((pl349_fl A f).faceIndex Finset.univ (Sum.inr ⟨(i,j),h⟩))
    let inc := MvPolynomial.rename (Fin.addCases
      (fun k ↦ (pl349_fl A f).faceIndex Finset.univ (Sum.inl ⟨i,k⟩))
      (fun k ↦ (pl349_fl A f).faceIndex Finset.univ (Sum.inl ⟨j,k⟩)))
    some (t * inc (s.value h) - 1)
  else none

/-- The block of equations of a vertex in a full face. -/
private def pl349_blockEq {k : ℕ} (f : Fin (k+1) → ι) (i : (Finset.univ : Finset (Fin (k+1)))) :
    List P[(pl349_fl A f).faceSize Finset.univ] :=
  (List.ofFn ((pl349_fl A f).vertex i.val).data.equation).map ((pl349_fl A f).block Finset.univ i)

/-- The lifted auxiliary parameters in a full face. -/
private def pl349_par {k : ℕ} (f : Fin (k+1) → ι) (i : (Finset.univ : Finset (Fin (k+1))))
    (t : Fin r) : P[(pl349_fl A f).faceSize Finset.univ] :=
  (pl349_fl A f).block Finset.univ i ((pl349_fl A f).lift i.val t)

private theorem pl349_equations {k : ℕ} (f : Fin (k+1) → ι) (s : (pl349_fl A f).Selectors) :
    (pl349_fl A f).equations s Finset.univ =
      ((Finset.univ.sort (· ≤ ·)).flatMap (pl349_blockEq A f) ++
        pl349_diffs (pl349_par A f) (Finset.univ.sort (· ≤ ·))) ++
        (Finset.univ.sort (· ≤ ·)).flatMap fun i ↦
          (Finset.univ.sort (· ≤ ·)).filterMap (pl349_selEq A f s i) := rfl

private theorem pl349_face_equation {k : ℕ} (f : Fin (k+1) → ι) (s : (pl349_fl A f).Selectors)
    (h : (Finset.univ : Finset (Fin (k+1))).Nonempty) :
    List.ofFn ((pl349_fl A f).face s Finset.univ h).data.equation =
      (pl349_fl A f).equations s Finset.univ :=
  ((pl349_fl A f).exists_face s Finset.univ h).choose_spec.2.1

variable {n : ℕ} (f : Fin (n+1) → ι)
local notation "FF" => pl349_fl A f
local notation "UU" => (Finset.univ : Finset (Fin (n+1)))

/-- Slot of a variable of one vertex in the full face. -/
private def pl349_slot (a : Fin (n+1)) (t : Fin (A (f a)).vars) : Fin ((FF).faceSize UU) :=
  (FF).faceIndex UU (Sum.inl ⟨⟨a, Finset.mem_univ _⟩, t⟩)

private theorem pl349_slot_injective (a : Fin (n+1)) : Function.Injective (pl349_slot A f a) := by
  intro t t' h
  have h1 := Sum.inl.inj (((FF).faceIndex UU).injective h)
  exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2

private theorem pl349_face_aug (s : (FF).Selectors) (hU : (UU).Nonempty)
    (a : Fin (n+1)) (p : P[(A (f a)).vars]) :
    ((FF).face s UU hU).data.ε (MvPolynomial.rename (pl349_slot A f a) p) =
      (A (f a)).data.ε p := by
  have h0 : ((FF).face s UU hU).data.ε = (FF).augment UU hU :=
    ((FF).exists_face s UU hU).choose_spec.1
  have h1 : ((FF).augment UU hU).comp (MvPolynomial.rename (pl349_slot A f a)) =
      (A (f a)).data.ε := by
    refine MvPolynomial.algHom_ext fun t ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.rename_X]
    refine (MvPolynomial.aeval_X _ _).trans ?_
    rw [pl349_slot, Equiv.symm_apply_apply]
    rfl
  rw [h0]
  exact AlgHom.congr_fun h1 p

private theorem pl349_vertex_subperm (s : (FF).Selectors) (hU : (UU).Nonempty)
    (a : Fin (n+1)) :
    pl349_subperm (A (f a)).toPolynomialPresentation ((FF).face s UU hU)
      (pl349_slot A f a) := by
  have transport {α : Type} (x : List α) {y z : List α} (hy : y = z)
      (hz : x.Subperm z) : x.Subperm y := hy.symm ▸ hz
  refine transport (pl349_blockEq A f ⟨a, Finset.mem_univ _⟩)
    ((pl349_face_equation A f s hU).trans (pl349_equations A f s)) ?_
  refine List.Subperm.trans (List.Sublist.subperm ?_)
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).subperm
  have h := pl349_flatMap_sublist (f := pl349_blockEq A f) (g := pl349_blockEq A f)
    (List.singleton_sublist.mpr ((Finset.mem_sort (· ≤ ·)).mpr
      (Finset.mem_univ (⟨a, Finset.mem_univ _⟩ : UU)))) fun _ ↦ List.Sublist.refl _
  rwa [List.flatMap_singleton] at h

private theorem pl349_arity (i : ι) : (A i).data.arity + r = (A i).vars := by
  have h1 := Fintype.card_congr (A i).auxiliary
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin] at h1
  have h2 : Fintype.card {x // x ∈ Set.range (A i).coord} = r := by
    exact (Set.card_range_of_injective (A i).coord.injective).trans (Fintype.card_fin _)
  have h3 : r ≤ (A i).vars := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding (A i).coord
  omega

private theorem pl349_diffs_length {α Q : Type*} [AddCommGroup Q] {d : ℕ} (D : α → Fin d → Q)
    (l : List α) : (pl349_diffs D l).length = (l.length - 1) * d := by
  induction l with
  | nil => rw [List.length_nil, Nat.zero_sub, zero_mul]; rfl
  | cons a l ih =>
    cases l with
    | nil => rw [List.length_singleton, Nat.sub_self, zero_mul]; rfl
    | cons b l =>
      have h1 : pl349_diffs D (a :: b :: l) =
          (List.ofFn fun k ↦ D b k - D a k) ++ pl349_diffs D (b :: l) := rfl
      rw [h1, List.length_append, List.length_ofFn, ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      ring

private theorem pl349_length_append3 {α : Type*} (a b c : List α) :
    ((a ++ b) ++ c).length = a.length + b.length + c.length := by
  rw [List.length_append, List.length_append]

private theorem pl349_sort_sum {α : Type*} [LinearOrder α] (s : Finset α) (F : α → ℕ) :
    ((s.sort (· ≤ ·)).map F).sum = ∑ x ∈ s, F x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

private theorem pl349_selEq_length (s : (FF).Selectors) (i : UU) :
    ((Finset.univ.sort (· ≤ ·)).filterMap (pl349_selEq A f s i)).length =
      (Finset.univ.filter fun j : UU ↦ i < j).card := by
  have h (l : List UU) : (l.filterMap (pl349_selEq A f s i)).length =
      (l.map fun j ↦ if i < j then 1 else 0).sum := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.map_cons, List.sum_cons, ← ih, List.filterMap_cons]
      by_cases hij : i < j
      · simp only [pl349_selEq, dite_eq_left hij, ite_eq_left hij, List.length_cons]
        exact Nat.add_comm _ _
      · simp only [pl349_selEq, dite_eq_right hij, ite_eq_right hij, Nat.zero_add]
  rw [h, pl349_sort_sum, Finset.card_filter]

private theorem pl349_face_arity (s : (FF).Selectors) (hU : (UU).Nonempty) :
    ((FF).face s UU hU).data.arity + r = (FF).faceSize UU := by
  have h1 := congrArg List.length ((pl349_face_equation A f s hU).trans (pl349_equations A f s))
  replace h1 := h1.trans (pl349_length_append3 _ _ _)
  rw [List.length_ofFn] at h1
  have hc : (Finset.univ : Finset UU).card = n + 1 := by
    rw [Finset.card_univ, Fintype.card_coe, Finset.card_univ, Fintype.card_fin]
  have h2 : (FF).faceSize UU = (∑ i : UU, (A (f i.val)).vars) +
      ∑ i : UU, (Finset.univ.filter fun j : UU ↦ i < j).card := by
    refine (Fintype.card_sum).trans (congrArg₂ (· + ·) ?_ ?_)
    · rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ Fintype.card_fin _
    · rw [Fintype.card_subtype, ← Finset.univ_product_univ, Finset.card_filter,
        Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter _ _).symm
  have h3 (i : UU) : (pl349_blockEq A f i).length = (A (f i.val)).data.arity := by
    exact (List.length_map _).trans List.length_ofFn
  have h4 : (∑ i : UU, (A (f i.val)).data.arity) + (n + 1) * r =
      ∑ i : UU, (A (f i.val)).vars := by
    simp only [← pl349_arity, Finset.sum_add_distrib, Finset.sum_const, hc, smul_eq_mul]
  have h5 : (((Finset.univ : Finset UU).sort (· ≤ ·)).flatMap (pl349_blockEq A f)).length =
      ∑ i : UU, (A (f i.val)).data.arity := by
    rw [List.length_flatMap, pl349_sort_sum]
    exact Finset.sum_congr rfl fun i _ ↦ h3 i
  have h6 : (pl349_diffs (pl349_par A f) ((Finset.univ : Finset UU).sort (· ≤ ·))).length =
      n * r := by
    refine (pl349_diffs_length _ _).trans ?_
    rw [Finset.length_sort, hc, Nat.add_sub_cancel]
  have h7 : (((Finset.univ : Finset UU).sort (· ≤ ·)).flatMap fun i ↦
      ((Finset.univ : Finset UU).sort (· ≤ ·)).filterMap (pl349_selEq A f s i)).length =
      ∑ i : UU, (Finset.univ.filter fun j : UU ↦ i < j).card := by
    rw [List.length_flatMap, pl349_sort_sum]
    exact Finset.sum_congr rfl fun i _ ↦ pl349_selEq_length A f s i
  have h8 := h1.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) h5 h6) h7)
  rw [h8, h2, ← h4]
  ring

/-- The full face, framed by the chart of any of its vertices. -/
private theorem pl349_exists_framed (s : (FF).Selectors) (hU : (UU).Nonempty)
    (a : Fin (n+1)) : ∃ V : FramedPresentation g,
    V.toPolynomialPresentation = (FF).face s UU hU := by
  let coord : Fin (r) ↪ Fin ((FF).face s UU hU).vars :=
    (A (f a)).coord.trans ⟨_, pl349_slot_injective A f a⟩
  have hcard : Fintype.card (Fin ((FF).face s UU hU).data.arity) =
      Fintype.card {j : Fin ((FF).face s UU hU).vars // j ∉ Set.range coord} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have h2 : Fintype.card {x // x ∈ Set.range coord} = r := by
      exact (Set.card_range_of_injective coord.injective).trans (Fintype.card_fin _)
    have h5 : ((FF).face s UU hU).data.arity + r = ((FF).face s UU hU).vars :=
      pl349_face_arity A f s hU
    omega
  let aux := Fintype.equivOfCardEq hcard
  have hext : ((FF).face s UU hU).data.ε.comp (MvPolynomial.rename coord) = g.map := by
    rw [← (A (f a)).extendsChart]
    refine MvPolynomial.algHom_ext fun t ↦ ?_
    refine Eq.trans ?_ ((pl349_face_aug A f s hU a (MvPolynomial.X ((A (f a)).coord t))).trans
      (congrArg (A (f a)).data.ε (MvPolynomial.rename_X _ _).symm))
    have e1 : MvPolynomial.rename (R := S) coord (MvPolynomial.X t) = MvPolynomial.X (coord t) :=
      MvPolynomial.rename_X _ _
    have e2 : MvPolynomial.rename (R := S) (pl349_slot A f a)
        (MvPolynomial.X ((A (f a)).coord t)) =
          MvPolynomial.X (pl349_slot A f a ((A (f a)).coord t)) := MvPolynomial.rename_X _ _
    exact congrArg ((FF).face s UU hU).data.ε (e1.trans e2.symm)
  have hreg : ((FF).face s UU hU).data.RegularEquations := by
    have key := (FF).equations_regular s UU hU
    rw [← pl349_face_equation A f s hU] at key
    exact key
  exact ⟨⟨(FF).face s UU hU, coord, aux, hext, hreg, pl349_jacobian _ _ coord aux hext⟩, rfl⟩

private theorem pl349_common (T U : FramedPresentation g) :
    ∃ W : FramedPresentation g,
      (∃ a : ParameterLift T.toPolynomialPresentation W.toPolynomialPresentation (AlgHom.id S R),
        pl349_subperm T.toPolynomialPresentation W.toPolynomialPresentation a.vars) ∧
      (∃ b : ParameterLift U.toPolynomialPresentation W.toPolynomialPresentation (AlgHom.id S R),
        pl349_subperm U.toPolynomialPresentation W.toPolynomialPresentation b.vars) := by
  let F : Fin 2 → FramedPresentation g := ![T, U]
  let q := pl349_fl F (n := 1) id
  let s := q.exists_selectors.some
  have hU : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨W, hW⟩ := pl349_exists_framed F (n := 1) id s hU 0
  have hinc (Q : PolynomialPresentation R) (hQ : Q = q.face s Finset.univ hU) (i : Fin 2) :
      ∃ a : ParameterLift (F i).toPolynomialPresentation Q (AlgHom.id S R),
        pl349_subperm (F i).toPolynomialPresentation Q a.vars := by
    subst Q
    exact ⟨⟨⟨_, pl349_slot_injective F (n := 1) id i⟩,
      AlgHom.ext (pl349_face_aug F (n := 1) id s hU i)⟩, pl349_vertex_subperm F (n := 1) id s hU i⟩
  exact ⟨W, hinc _ hW 0, hinc _ hW 1⟩

end CommonFrame

/- Uniqueness of sections into an ordinary completion. We first compare the
reductions of elements of the uncompleted source by formal étaleness, then
use the powers of the source ideal to pass to the completion. -/
section LiftedSections
variable {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R'] {d : ℕ}

/-- Formal étaleness: two `S`-algebra maps out of `R` into a ring `D` agree if they agree on the
étale coordinates and modulo a nilpotent ideal. -/
private theorem pl349_unique_lift (g : Chart S R d) {D E : Type} [CommRing D] [CommRing E]
    [Algebra S D] [Algebra S E] (p : D →ₐ[S] E) (hn : IsNilpotent (RingHom.ker p.toRingHom))
    (w w' : R →ₐ[S] D) (hp : p.comp w = p.comp w') (hg : w.comp g.map = w'.comp g.map) :
    w = w' := by
  let : Algebra P[d] R := g.map.toRingHom.toAlgebra
  let : Algebra P[d] D := (w.comp g.map).toRingHom.toAlgebra
  let : Algebra P[d] E := (p.comp (w.comp g.map)).toRingHom.toAlgebra
  let : Algebra.Etale P[d] R := g.etale.toAlgebra
  let : IsScalarTower S P[d] R := IsScalarTower.of_algHom g.map
  let : IsScalarTower S P[d] D := IsScalarTower.of_algHom (w.comp g.map)
  let p' : D →ₐ[P[d]] E := { p.toRingHom with commutes' := fun _ ↦ rfl }
  let w1 : R →ₐ[P[d]] D := { w.toRingHom with commutes' := fun _ ↦ rfl }
  let w2 : R →ₐ[P[d]] D :=
    { w'.toRingHom with commutes' := fun x ↦ (AlgHom.congr_fun hg x).symm }
  have e : w1 = w2 := Algebra.FormallyUnramified.ext' p.toRingHom hn w1 w2
    (fun x ↦ AlgHom.congr_fun hp x)
  exact AlgHom.ext fun x ↦ AlgHom.congr_fun e x

private theorem pl349_factor_nilpotent (A : Type) [CommRing A] [Algebra S A] (I : Ideal A) (n : ℕ) (hn : 0 < n) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.factorₐ S
      (Ideal.pow_le_self hn.ne' : I ^ n ≤ I)).toRingHom) := by
  use n
  change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : I ^ n ≤ I)) ^ n = ⊥
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
  exact Ideal.map_mk_eq_bot_of_le le_rfl

private theorem pl349_factor_evalOne (A : Type) [CommRing A] [Algebra S A] (I : Ideal A) {n : ℕ} (hn : 0 < n)
    (x : AdicCompletion I A) :
    Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : I ^ n ≤ I)
      (AdicCompletion.evalₐ I n x) = AdicCompletion.evalOneₐ I x := by
  rw [← AdicCompletion.factorₐ_evalₐ_one, ← AdicCompletion.factor_evalₐTC hn x,
    Ideal.Quotient.factor_comp_apply]

/-- Elements of the kernel of `evalₐ n` on the completion are multiples of `h ^ n`. -/
private theorem pl349_eval_ker (A : Type) [CommRing A] [Algebra S A] (n : ℕ)
    (x : AdicCompletion (hIdeal A) A) (hx : AdicCompletion.evalₐ (hIdeal A) n x = 0) :
    x ∈ (Ideal.map (algebraMap A (AdicCompletion (hIdeal A) A)) (hIdeal A)) ^ n := by
  have hI : (hIdeal A).FG := Submodule.fg_span_singleton _
  rw [← Ideal.map_pow]
  have he : (hIdeal A ^ n • ⊤ : Ideal A) = hIdeal A ^ n := by simp
  have he' : AdicCompletion.eval (hIdeal A) A n x = 0 := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval (hIdeal A) x (le_of_eq he.symm), hx, map_zero]
  rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval hI, Ideal.smul_top_eq_map] at he'
  exact he'

private theorem pl349_map_ker {I : Ideal R'} (hi : algebraMap S R' h ∈ I) (ψ : AdicCompletion (hIdeal R) R →ₐ[S] AdicCompletion I R')
    (n : ℕ) (z : AdicCompletion (hIdeal R) R)
    (hz : z ∈ (Ideal.map (algebraMap R (AdicCompletion (hIdeal R) R)) (hIdeal R)) ^ n) :
    AdicCompletion.evalₐ I n (ψ z) = 0 := by
  have hh : (ψ.toRingHom.comp (algebraMap R (AdicCompletion (hIdeal R) R)))
        (algebraMap S R h) = algebraMap R' (AdicCompletion I R') (algebraMap S R' h) := by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply S R (AdicCompletion (hIdeal R) R),
      ← IsScalarTower.algebraMap_apply S R' (AdicCompletion I R')]
    exact ψ.commutes h
  have hle : (Ideal.map (algebraMap R (AdicCompletion (hIdeal R) R)) (hIdeal R)).map
      ψ.toRingHom ≤ Ideal.map (algebraMap R' (AdicCompletion I R')) I := by
    rw [Ideal.map_map]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    rw [SetLike.mem_coe, Ideal.mem_comap, hh]
    exact Ideal.mem_map_of_mem _ hi
  have h1 := Ideal.mem_map_of_mem ψ.toRingHom hz
  rw [Ideal.map_pow] at h1
  have h2 := Ideal.pow_right_mono hle n h1
  rw [← Ideal.map_pow] at h2
  have hk : Ideal.map (algebraMap R' (AdicCompletion I R')) (I ^ n) ≤
      RingHom.ker (AdicCompletion.evalₐ I n).toRingHom := by
    refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change AdicCompletion.evalₐ I n (algebraMap R' (AdicCompletion I R') a) = 0
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  exact hk h2

/-- Two `S`-algebra maps between completions agree if they agree modulo `h` and on the étale
coordinates. -/
private theorem pl349_hom_ext (g : Chart S R d) {I : Ideal R'} (hi : algebraMap S R' h ∈ I)
    (ψ₁ ψ₂ : AdicCompletion (hIdeal R) R →ₐ[S] AdicCompletion I R')
    (hs : ∀ b : R, AdicCompletion.evalOneₐ I (ψ₁ (algebraMap R (AdicCompletion (hIdeal R) R) b)) = AdicCompletion.evalOneₐ I (ψ₂ (algebraMap R (AdicCompletion (hIdeal R) R) b)))
    (hc : ∀ j, ψ₁ (g.coord j) = ψ₂ (g.coord j)) : ψ₁ = ψ₂ := by
  have key : ∀ n (r : R), AdicCompletion.evalₐ I n (ψ₁ (algebraMap R (AdicCompletion (hIdeal R) R) r)) =
      AdicCompletion.evalₐ I n (ψ₂ (algebraMap R (AdicCompletion (hIdeal R) R) r)) := by
    intro n r
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton (R' ⧸ I ^ 0) := by
        rw [pow_zero, Ideal.one_eq_top]; infer_instance
      exact Subsingleton.elim _ _
    · let e : AdicCompletion I R' →ₐ[S] R' ⧸ I ^ n :=
        (AdicCompletion.evalₐ I n).restrictScalars S
      let ι : R →ₐ[S] AdicCompletion (hIdeal R) R := IsScalarTower.toAlgHom S R (AdicCompletion (hIdeal R) R)
      have hw := pl349_unique_lift g (Ideal.Quotient.factorₐ S
        (Ideal.pow_le_self hn.ne' : I ^ n ≤ I))
        (pl349_factor_nilpotent R' I n hn) ((e.comp ψ₁).comp ι) ((e.comp ψ₂).comp ι) ?_ ?_
      · exact AlgHom.congr_fun hw r
      · refine AlgHom.ext fun x ↦ ?_
        change Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : I ^ n ≤ I) (AdicCompletion.evalₐ I n (ψ₁ (algebraMap R (AdicCompletion (hIdeal R) R) x))) =
          Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : I ^ n ≤ I) (AdicCompletion.evalₐ I n (ψ₂ (algebraMap R (AdicCompletion (hIdeal R) R) x)))
        rw [pl349_factor_evalOne R' I hn, pl349_factor_evalOne R' I hn]
        exact hs _
      · refine MvPolynomial.algHom_ext fun j ↦ ?_
        change AdicCompletion.evalₐ I n (ψ₁ (algebraMap R (AdicCompletion (hIdeal R) R) (g.map (MvPolynomial.X j)))) =
          AdicCompletion.evalₐ I n (ψ₂ (algebraMap R (AdicCompletion (hIdeal R) R) (g.map (MvPolynomial.X j))))
        exact congrArg _ (hc j)
  refine AlgHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal R) n x)
  have hxy : x - algebraMap R (AdicCompletion (hIdeal R) R) y ∈ (Ideal.map (algebraMap R (AdicCompletion (hIdeal R) R))
      (hIdeal R)) ^ n := by
    refine pl349_eval_ker R n _ ?_
    rw [map_sub, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of, hy, sub_self]
  have p1 := pl349_map_ker hi ψ₁ n _ hxy
  have p2 := pl349_map_ker hi ψ₂ n _ hxy
  rw [map_sub, map_sub, sub_eq_zero] at p1 p2
  rw [p1, p2, key]

end LiftedSections

/- For A.3.4.19 the second map need not be étale. Its graph selector still
comes from the diagonal idempotent of the middle chart. We use the two-factor
version of the argument in PresentationFlags, with the difference of the
parameters taken in the order of the graph equations. -/
section GraphSelector
open scoped TensorProduct

private theorem pl349_sel_exists_factor {A B Q : Type*} [CommRing A] [Algebra S A] [CommRing B]
    [Algebra S B] [CommRing Q] [Algebra S Q] (f : A →ₐ[S] B) (hf : Function.Surjective f)
    (g : A →ₐ[S] Q) (h : ∀ a, f a = 0 → g a = 0) : ∃ α : B →ₐ[S] Q, ∀ a, α (f a) = g a := by
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) g (fun a ha ↦ h a ha)).comp
    (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom, fun a ↦ ?_⟩
  show Ideal.Quotient.liftₐ (RingHom.ker f) g (fun a ha ↦ h a ha)
    ((Ideal.quotientKerAlgEquivOfSurjective hf).symm (f a)) = g a
  rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
  rfl

private theorem pl349_sel_abstract {d : ℕ} {Pi Pj P Ri Rj : Type*} [CommRing Pi] [Algebra S Pi]
    [CommRing Pj] [Algebra S Pj] [CommRing P] [Algebra S P] [CommRing Ri] [Algebra S Ri]
    [CommRing Rj] [Algebra S Rj]
    (f : Pi →ₐ[S] Ri) (hf : Function.Surjective f) (g : Pj →ₐ[S] Rj) (hg : Function.Surjective g)
    (φ : Ri →ₐ[S] Rj) (ψ : MvPolynomial (Fin d) S →ₐ[S] Ri) (hψ : ψ.toRingHom.Etale)
    (li : Fin d → Pi) (lj : Fin d → Pj) (hli : ∀ k, f (li k) = ψ (MvPolynomial.X k))
    (hlj : ∀ k, g (lj k) = φ (ψ (MvPolynomial.X k)))
    (l : Pi →ₐ[S] P) (r : Pj →ₐ[S] P) (ε : P →ₐ[S] Rj)
    (hεl : ∀ b, ε (l b) = φ (f b)) (hεr : ∀ c, ε (r c) = g c) :
    let J := (RingHom.ker f.toRingHom).map l ⊔ (RingHom.ker g.toRingHom).map r ⊔
      Ideal.span (Set.range fun k ↦ l (li k) - r (lj k))
    ∃ s : P, ε s = 1 ∧ s*s-s ∈ J ∧ ∀ b c, φ (f b) = g c → s * (l b - r c) ∈ J := by
  intro J
  let Q := P ⧸ J
  let π : P →ₐ[S] Q := Ideal.Quotient.mkₐ S J
  have hπ : ∀ x, π x = 0 ↔ x ∈ J := fun x ↦ Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨α, hα⟩ := pl349_sel_exists_factor f hf (π.comp l) (fun a ha ↦ by
    rw [AlgHom.comp_apply, hπ]
    exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)))
  obtain ⟨β, hβ⟩ := pl349_sel_exists_factor g hg (π.comp r) (fun a ha ↦ by
    rw [AlgHom.comp_apply, hπ]
    exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ha)))
  obtain ⟨εb, hεb⟩ : ∃ εb : Q →ₐ[S] Rj, ∀ x, εb (π x) = ε x := by
    refine ⟨Ideal.Quotient.liftₐ J ε (fun x hx ↦ ?_), fun x ↦ rfl⟩
    have hJ : J ≤ RingHom.ker ε := by
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro b hb
        rw [Ideal.mem_comap, RingHom.mem_ker, hεl,
          show f b = 0 from hb, map_zero]
      · rw [Ideal.map_le_iff_le_comap]
        intro c hc
        rw [Ideal.mem_comap, RingHom.mem_ker, hεr]
        exact hc
      · rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, hεl, hεr, hli, hlj, sub_self]
    exact hJ hx
  have hεα : ∀ x, εb (α x) = φ x := fun x ↦ by
    obtain ⟨b, rfl⟩ := hf x
    rw [hα, AlgHom.comp_apply, hεb, hεl]
  have hεβ : ∀ x, εb (β x) = x := fun x ↦ by
    obtain ⟨c, rfl⟩ := hg x
    rw [hβ, AlgHom.comp_apply, hεb, hεr]
  let T := MvPolynomial (Fin d) S
  let _ : Algebra T Ri := ψ.toRingHom.toAlgebra
  have hψ' : Algebra.Etale T Ri := hψ
  let _ : Algebra T Q := (α.toRingHom.comp ψ.toRingHom).toAlgebra
  have hcompat : ∀ t, β (φ (ψ t)) = α (ψ t) := by
    have : ((β.comp φ).comp ψ : T →ₐ[S] Q) = (α.comp ψ) := by
      refine MvPolynomial.algHom_ext fun k ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, ← hlj, ← hli, hα, hβ,
        AlgHom.comp_apply, AlgHom.comp_apply]
      symm
      rw [← sub_eq_zero, ← map_sub, hπ]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩)
    exact fun t ↦ AlgHom.congr_fun this t
  let αT : Ri →ₐ[T] Q := { toRingHom := (α : Ri →+* Q), commutes' := fun _ ↦ rfl }
  let βT : Ri →ₐ[T] Q :=
    { toRingHom := ((β.comp φ : Ri →ₐ[S] Q) : Ri →+* Q), commutes' := fun t ↦ hcompat t }
  let Φ : Ri ⊗[T] Ri →ₐ[T] Q := Algebra.TensorProduct.lift αT βT (fun _ _ ↦ Commute.all _ _)
  have hΦ : ∀ x y, Φ (x ⊗ₜ y) = α x * β (φ y) := fun x y ↦ by
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  obtain ⟨e, he, he1, hekill, -⟩ := diagonal_idempotent hψ'
  have hεΦ : ∀ z, εb (Φ z) = φ (Algebra.TensorProduct.lmul' T z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [hΦ, map_mul, hεα, hεβ, Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (Φ e)
  have hs' : π s = Φ e := hs
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [← hεb, hs', hεΦ, he1, map_one]
  · rw [← hπ, map_sub, map_mul, hs', ← map_mul, he.eq, sub_self]
  · intro b c hbc
    rw [← hπ, map_mul, map_sub, hs', ← AlgHom.comp_apply π l, ← AlgHom.comp_apply π r,
      ← hα, ← hβ, ← hbc]
    have h1 : α (f b) = Φ (f b ⊗ₜ 1) := by rw [hΦ, map_one, map_one, mul_one]
    have h2 : β (φ (f b)) = Φ (1 ⊗ₜ f b) := by rw [hΦ, map_one, one_mul]
    rw [h1, h2, ← map_sub, ← map_mul, hekill, map_zero]
    rw [map_sub, Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
      mul_one, one_mul, sub_self]

open RingTheory.Sequence

private theorem pl349_wr_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : f.Flat)
    {l : List A} (hl : IsWeaklyRegular A l) : IsWeaklyRegular B (l.map f) := by
  let := f.toAlgebra
  have : Module.Flat A B := hf
  exact hl.of_flat

/-- Concatenation through a quotient ring. -/
private theorem pl349_wr_append {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) {l l' : List A} (hk : RingHom.ker f = Ideal.ofList l)
    (hl : IsWeaklyRegular A l) (hl' : IsWeaklyRegular B (l'.map f)) :
    IsWeaklyRegular A (l ++ l') := by
  let := f.toAlgebra
  have hk' : (Ideal.ofList l • ⊤ : Submodule A A) = LinearMap.ker (Algebra.linearMap A B) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← hk]
    rfl
  rw [isWeaklyRegular_append_iff]
  refine ⟨hl, ?_⟩
  rw [((Submodule.quotEquivOfEq _ _ hk').trans
    ((Algebra.linearMap A B).quotKerEquivOfSurjective hf)).isWeaklyRegular_congr]
  have h : IsWeaklyRegular B (l'.map (algebraMap A B)) := hl'
  exact (isWeaklyRegular_map_algebraMap_iff B B l').mp h

/-- Weak regularity of a list, tested at each element modulo an arbitrary admissible prefix. -/
private theorem pl349_prefix {W α : Type} [CommRing W] {l₀ : List W} (h₀ : IsWeaklyRegular W l₀)
    (eq : α → W) (r : α → α → Prop) (H : ∀ a (L' : List α), (∀ b ∈ L', r b a) →
      IsSMulRegular (W ⧸ Ideal.ofList (l₀ ++ L'.map eq)) (eq a)) (L : List α) (hL : L.Pairwise r) :
    IsWeaklyRegular W (l₀ ++ L.map eq) := by
  induction L using List.reverseRecOn with
  | nil => rwa [List.map_nil, List.append_nil]
  | append_singleton L a ih =>
    rw [List.pairwise_append] at hL
    rw [List.map_append, ← List.append_assoc, isWeaklyRegular_append_iff]
    refine ⟨ih hL.1, (isWeaklyRegular_singleton_iff _ _).mpr ?_⟩
    have h : (Ideal.ofList (l₀ ++ L.map eq) • ⊤ : Submodule W W) =
        Ideal.ofList (l₀ ++ L.map eq) := by rw [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [h]
    exact H a L fun b hb ↦ hL.2.2 b hb a (List.mem_singleton_self a)

/-- A ring map to polynomials over a quotient that splits the quotient map detects regularity. -/
private theorem pl349_nzd {W : Type} [CommRing W] (l : List W)
    (θ : W →+* Polynomial (W ⧸ Ideal.ofList l)) (hl : ∀ g ∈ l, θ g = 0) (a : W ⧸ Ideal.ofList l)
    (ev : ∀ w, (θ w).eval a = Ideal.Quotient.mk (Ideal.ofList l) w) (x : W)
    (hx : ∀ g, θ x * g = 0 → g = 0) : IsSMulRegular (W ⧸ Ideal.ofList l) x := by
  have hJ : Ideal.ofList l ≤ RingHom.ker θ := Ideal.span_le.mpr fun g hg ↦ hl g hg
  refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun m hm ↦ ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective m
  have h1 : x * f ∈ Ideal.ofList l := Ideal.Quotient.eq_zero_iff_mem.mp hm
  have h2 : θ x * θ f = 0 := by rw [← map_mul]; exact hJ h1
  rw [← ev, hx _ h2, Polynomial.eval_zero]

/-- Multiplication by `aX - 1` is injective on polynomials, for every `a`. -/
private theorem pl349_mul_X_sub_one {B : Type} [CommRing B] (a : B) (g : Polynomial B)
    (h : (Polynomial.C a * Polynomial.X - 1) * g = 0) : g = 0 := by
  have hg : g = Polynomial.C a * (Polynomial.X * g) := by
    rw [sub_mul, one_mul, sub_eq_zero, mul_assoc] at h
    exact h.symm
  ext n
  rw [Polynomial.coeff_zero]
  induction n with
  | zero => rw [hg, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero]
  | succ n ih => rw [hg, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih, mul_zero]

/-- The equations `U_p s_p - 1` in distinct fresh variables extend any weakly regular sequence. -/
private theorem pl349_pairs {T σ : Type} [CommRing T] {l₀ : List T} (h₀ : IsWeaklyRegular T l₀)
    (s : σ → T) (L : List σ) (hL : L.Nodup) :
    IsWeaklyRegular (MvPolynomial σ T) (l₀.map MvPolynomial.C ++
      L.map fun p ↦ MvPolynomial.X p * MvPolynomial.C (s p) - 1) := by
  classical
  refine pl349_prefix (pl349_wr_map MvPolynomial.C
    (RingHom.flat_algebraMap_iff.mpr inferInstance) h₀) _ (· ≠ ·) (fun q L' hq ↦ ?_) L hL
  set l := l₀.map MvPolynomial.C ++
    L'.map fun p ↦ (MvPolynomial.X p * MvPolynomial.C (s p) - 1 : MvPolynomial σ T) with hl
  let mk := Ideal.Quotient.mk (Ideal.ofList l)
  have hmk : ∀ g ∈ l, mk g = 0 := fun g hg ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg)
  let θ : MvPolynomial σ T →+* Polynomial (MvPolynomial σ T ⧸ Ideal.ofList l) :=
    MvPolynomial.eval₂Hom ((Polynomial.C.comp mk).comp MvPolynomial.C) fun p ↦
      if p = q then Polynomial.C (mk (MvPolynomial.X p)) * Polynomial.X
      else Polynomial.C (mk (MvPolynomial.X p))
  have hC : ∀ t, θ (MvPolynomial.C t) = Polynomial.C (mk (MvPolynomial.C t)) := fun t ↦
    MvPolynomial.eval₂Hom_C _ _ _
  have hX : ∀ p, θ (MvPolynomial.X p) =
      if p = q then Polynomial.C (mk (MvPolynomial.X p)) * Polynomial.X
      else Polynomial.C (mk (MvPolynomial.X p)) := fun p ↦ MvPolynomial.eval₂Hom_X' _ _ _
  refine pl349_nzd l θ (fun g hg ↦ ?_) 1 (fun w ↦ ?_) _ fun g hg ↦ ?_
  · have hg0 := hmk g hg
    rw [hl, List.mem_append, List.mem_map, List.mem_map] at hg
    rcases hg with ⟨t, -, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [hC, hg0, map_zero]
    · rw [map_sub, map_mul, map_one, hC, hX, ite_eq_right (hq p hp), ← map_mul, ← map_one Polynomial.C,
        ← map_sub, ← map_one mk, ← map_mul, ← map_sub, hg0, map_zero]
  · refine RingHom.congr_fun (f := (Polynomial.evalRingHom 1).comp θ) (g := mk)
      (MvPolynomial.ringHom_ext (fun t ↦ ?_) fun p ↦ ?_) w
    · change (θ (MvPolynomial.C t)).eval 1 = _
      rw [hC, Polynomial.eval_C]
    · change (θ (MvPolynomial.X p)).eval 1 = _
      rw [hX]
      split_ifs
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one]
      · rw [Polynomial.eval_C]
  · rw [map_sub, map_mul, map_one, hC, hX, ite_eq_left rfl, mul_right_comm, ← map_mul] at hg
    exact pl349_mul_X_sub_one _ g hg

end GraphSelector

section GraphRegular
open scoped TensorProduct
open MvPolynomial RingTheory.Sequence
variable {k n : ℕ}

/-- Collect the last block of variables over the polynomial ring in the first block. -/
private def pl349_split (k n : ℕ) : P[k+n] ≃ₐ[S] MvPolynomial (Fin n) P[k] :=
  (renameEquiv S (finSumFinEquiv.symm.trans (Equiv.sumComm _ _))).trans
    (sumAlgEquiv S (Fin n) (Fin k))

private theorem pl349_split_left (p : P[k]) : pl349_split k n (Graph.left k n p) = C p := by
  have e : (pl349_split k n).toAlgHom.comp (Graph.left k n) =
      IsScalarTower.toAlgHom S P[k] (MvPolynomial (Fin n) P[k]) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [pl349_split, Graph.left, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.trans_apply, rename_X, renameEquiv_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl, sumAlgEquiv_X_inr,
      IsScalarTower.coe_toAlgHom', algebraMap_eq]
  exact AlgHom.congr_fun e p

private theorem pl349_split_right (i : Fin n) : pl349_split k n (X (Fin.natAdd k i)) = X i := by
  simp only [pl349_split, AlgEquiv.trans_apply, rename_X, renameEquiv_apply, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inr, sumAlgEquiv_X_inl]

/-- Translation of the variables of a polynomial ring by constants. -/
private def pl349_translate {Q : Type*} [CommRing Q] (c : Fin n → Q) :
    MvPolynomial (Fin n) Q ≃ₐ[Q] MvPolynomial (Fin n) Q :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ X i + C (c i)) (aeval fun i ↦ X i - C (c i))
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, aeval_X, map_sub, aeval_X, ← algebraMap_eq, AlgHom.commutes,
        add_sub_cancel_right, AlgHom.id_apply])
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, aeval_X, map_add, aeval_X, ← algebraMap_eq, AlgHom.commutes,
        sub_add_cancel, AlgHom.id_apply])

private theorem pl349_translate_apply {Q : Type*} [CommRing Q] (c : Fin n → Q) (i : Fin n) :
    pl349_translate c (X i - C (c i)) = X i := by
  rw [map_sub, ← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq]
  change aeval (fun i ↦ X i + C (c i)) (X i) - C (c i) = X i
  rw [aeval_X, add_sub_cancel_right]

/-- After translating the new variables, every graph equation becomes a variable. -/
private def pl349_frame (c : Fin n → P[k]) : P[k+n] ≃+* MvPolynomial (Fin n) P[k] :=
  (pl349_split k n).toRingEquiv.trans (pl349_translate c).toRingEquiv

private theorem pl349_frame_left (c : Fin n → P[k]) (p : P[k]) :
    pl349_frame c (Graph.left k n p) = C p := by
  change pl349_translate c (pl349_split k n (Graph.left k n p)) = C p
  rw [pl349_split_left, ← algebraMap_eq, AlgEquiv.commutes]

private theorem pl349_frame_equation (c : Fin n → P[k]) (i : Fin n) :
    pl349_frame c (Graph.equation c i) = X i := by
  change pl349_translate c (pl349_split k n (Graph.equation c i)) = X i
  rw [Graph.equation, map_sub, pl349_split_right, pl349_split_left, pl349_translate_apply]

/-- Over any coefficient ring, a weakly regular sequence of constants followed by the
variables is weakly regular. -/
private theorem pl349_constants_variables {Q : Type*} [CommRing Q] (L : List Q)
    (hL : IsWeaklyRegular Q L) :
    IsWeaklyRegular (MvPolynomial (Fin n) Q)
      (L.map C ++ List.ofFn (X : Fin n → MvPolynomial (Fin n) Q)) := by
  let I := Ideal.ofList L
  let m : MvPolynomial (Fin n) Q →+* MvPolynomial (Fin n) (Q ⧸ I) := map (Ideal.Quotient.mk I)
  have hm : Function.Surjective m := map_surjective _ Ideal.Quotient.mk_surjective
  have hker : (Ideal.ofList (L.map (C (σ := Fin n))) • ⊤ : Ideal (MvPolynomial (Fin n) Q)) =
      RingHom.ker m := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, MvPolynomial.ker_map, Ideal.mk_ker]
    exact (Ideal.map_ofList C L).symm
  rw [isWeaklyRegular_append_iff]
  refine ⟨hL.of_flat («S» := MvPolynomial (Fin n) Q), ?_⟩
  let e := (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hm)
  have hX := isWeaklyRegular_map_X (R := Q ⧸ I) (List.finRange n) (List.nodup_finRange n)
  rw [← List.ofFn_eq_map] at hX
  refine (e.toAddEquiv.isWeaklyRegular_congr
    (bs := List.ofFn (X : Fin n → MvPolynomial (Fin n) (Q ⧸ I))) ?_).mpr hX
  refine List.forall₂_of_length_eq_of_get (by simp only [List.length_ofFn]) fun i hi hj x ↦ ?_
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change m (X _ * p) = X _ * m p
  rw [map_mul]
  exact congrArg (· * m p) (map_X _ _)

/-- Old equations followed by graph equations of fresh variables stay weakly regular. -/
private theorem pl349_weaklyRegular (L : List P[k]) (hL : IsWeaklyRegular P[k] L)
    (c : Fin n → P[k]) :
    IsWeaklyRegular P[k+n] (L.map (Graph.left k n) ++ List.ofFn (Graph.equation c)) := by
  have hr := pl349_constants_variables (n := n) L hL
  have he : L.map C ++ List.ofFn (X : Fin n → MvPolynomial (Fin n) P[k]) =
      (L.map (Graph.left k n) ++ List.ofFn (Graph.equation c)).map (pl349_frame c) := by
    rw [List.map_append, List.map_map, List.map_ofFn]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun p _ ↦ (pl349_frame_left c p).symm)
      (congrArg List.ofFn (funext fun i ↦ (pl349_frame_equation c i).symm))
  rw [he] at hr
  exact ((pl349_frame c).toAddEquiv.isWeaklyRegular_congr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun r _ x ↦ map_mul (pl349_frame c) r x))).mpr hr


/-- Flatness of a change of coefficients in the polynomial ring. -/
private theorem pl349_flat_map {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Flat) (k : ℕ) : (MvPolynomial.map (σ := Fin k) f).Flat := by
  let := f.toAlgebra
  have : Module.Flat A B := hf
  let D := MvPolynomial (Fin k) A
  let e := (Algebra.TensorProduct.comm A D B).trans
    ((MvPolynomial.algebraTensorAlgEquiv (σ := Fin k) A B).restrictScalars A)
  have he : MvPolynomial.map (σ := Fin k) f = e.toRingHom.comp (algebraMap D (D ⊗[A] B)) := by
    refine RingHom.ext fun p ↦ ?_
    change MvPolynomial.map f p = MvPolynomial.algebraTensorAlgEquiv A B (1 ⊗ₜ[A] p)
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    rfl
  rw [he]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
    (RingHom.Flat.of_bijective e.bijective)

private def pl349_blocks (k n : ℕ) : P[k+n] ≃ₐ[S] MvPolynomial (Fin k) P[n] :=
  (renameEquiv S finSumFinEquiv.symm).trans (sumAlgEquiv S (Fin k) (Fin n))

private theorem pl349_blocks_right (p : P[n]) :
    pl349_blocks k n (Graph.right k n p) = C p := by
  have e : (pl349_blocks k n).toAlgHom.comp (Graph.right k n) =
      IsScalarTower.toAlgHom S P[n] (MvPolynomial (Fin k) P[n]) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [pl349_blocks, Graph.right, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.trans_apply, rename_X, renameEquiv_apply, finSumFinEquiv_symm_apply_natAdd,
      sumAlgEquiv_X_inr, IsScalarTower.coe_toAlgHom', algebraMap_eq]
  exact AlgHom.congr_fun e p

private theorem pl349_blocks_left {A : Type} [CommRing A] [Algebra S A]
    (u : P[n] →ₐ[S] A) (p : P[k]) :
    MvPolynomial.map u.toRingHom (pl349_blocks k n (Graph.left k n p)) =
      MvPolynomial.map (algebraMap S A) p := by
  have e : (mapAlgHom u).comp ((pl349_blocks k n).toAlgHom.comp (Graph.left k n)) =
      mapAlgHom (σ := Fin k) (Algebra.ofId S A) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [pl349_blocks, Graph.left, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.trans_apply, rename_X, renameEquiv_apply, finSumFinEquiv_symm_apply_castAdd,
      sumAlgEquiv_X_inl, mapAlgHom_apply, map_X]
  exact AlgHom.congr_fun e p

private theorem pl349_ofList {A : Type} [CommRing A] {k : ℕ} (x : Fin k → A) :
    Ideal.ofList (List.ofFn x) = Ideal.span (Set.range x) :=
  congrArg Ideal.span (Set.ext fun a ↦ List.mem_ofFn' _ a)

private theorem pl349_first_block {A : Type} [CommRing A] [Algebra S A]
    (u : P[n] →ₐ[S] A) (hu : Function.Surjective u) (L : List P[n])
    (hk : RingHom.ker u.toRingHom = Ideal.ofList L) (hl : IsWeaklyRegular P[n] L)
    (M : List P[k+n])
    (hm : IsWeaklyRegular (MvPolynomial (Fin k) A)
      (M.map ((MvPolynomial.map u.toRingHom).comp (pl349_blocks k n).toRingHom))) :
    IsWeaklyRegular P[k+n] (L.map (Graph.right k n) ++ M) := by
  let e := (pl349_blocks k n).toRingEquiv
  let π := (MvPolynomial.map u.toRingHom).comp e.toRingHom
  have hL : (L.map (Graph.right k n)).map e.toRingHom = L.map C := by
    rw [List.map_map]
    exact List.map_congr_left fun p _ ↦ pl349_blocks_right p
  have he : RingHom.ker π = Ideal.ofList (L.map (Graph.right k n)) := by
    have hmap : Ideal.map e.toRingHom (Ideal.ofList (L.map (Graph.right k n))) =
        RingHom.ker (MvPolynomial.map (σ := Fin k) u.toRingHom) := by
      rw [Ideal.map_ofList, hL, ← Ideal.map_ofList, ← hk, MvPolynomial.ker_map]
    exact (congrArg (Ideal.comap e.toRingHom) hmap.symm).trans
      (Ideal.comap_map_of_bijective e.toRingHom e.bijective)
  refine pl349_wr_append π ((map_surjective _ hu).comp e.surjective) he ?_ hm
  have hl' : IsWeaklyRegular (MvPolynomial (Fin k) P[n]) ((L.map (Graph.right k n)).map e.toRingHom) := by
    rw [hL]
    exact hl.of_flat («S» := MvPolynomial (Fin k) P[n])
  exact (e.toAddEquiv.isWeaklyRegular_congr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun r _ x ↦ map_mul e r x))).mpr hl'

private theorem pl349_with_selector (L : List P[k]) (hL : IsWeaklyRegular P[k] L) (s : P[k]) :
    IsWeaklyRegular P[k+1] (L.map (Graph.left k 1) ++
      [X (Fin.natAdd k (0 : Fin 1)) * Graph.left k 1 s - 1]) := by
  have hr := pl349_pairs hL (fun _ : Fin 1 ↦ s) [0] (List.nodup_singleton _)
  let e := pl349_split k 1
  have he : L.map C ++ ([0] : List (Fin 1)).map (fun p ↦ X p * C s - 1) =
      (L.map (Graph.left k 1) ++ [X (Fin.natAdd k (0 : Fin 1)) * Graph.left k 1 s - 1]).map e := by
    rw [List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun p _ ↦ (pl349_split_left p).symm) ?_
    simp only [List.map_singleton, e, map_sub, map_mul, map_one, pl349_split_left, pl349_split_right]
  rw [he] at hr
  exact (e.toRingEquiv.toAddEquiv.isWeaklyRegular_congr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun r _ x ↦ map_mul e r x))).mpr hr

end GraphRegular

section CompositePresentation
open MvPolynomial RingTheory.Sequence
variable {A B : Type} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]
    {d e : ℕ} {g : Chart S A d} {g' : Chart S B e}
    (U : FramedPresentation g) (V : FramedPresentation g') {ψ : A →ₐ[S] B}
    (m : ParameterLift U.toPolynomialPresentation V.toPolynomialPresentation ψ)
local notation "b" => V.vars
local notation "a" => U.vars
local notation "L" => Graph.left b a
local notation "D" => Graph.right b a
local notation "F" => Graph.left (b+a) 1

private def pl349_list : List P[b+a] :=
  (List.ofFn U.data.equation).map D ++ ((List.ofFn V.data.equation).map L ++
    List.ofFn fun i ↦ D (X (U.coord i)) - L (X (m.vars (U.coord i))))

/-- For (A.3.4.43), quotient by the middle equations first. The target equations
and parameter differences then come by flat base change along the middle chart
from a polynomial presentation with graph equations adjoined. -/
private theorem pl349_reg : IsWeaklyRegular P[b+a] (pl349_list U V m) := by
  refine pl349_first_block U.data.ε U.data.onto (List.ofFn U.data.equation)
    (U.data.generates.symm.trans (pl349_ofList _).symm) U.regular.toIsWeaklyRegular _ ?_
  have hf := pl349_flat_map g.map.toRingHom (RingHom.Etale.iff_flat_and_formallyUnramified.mp g.etale).1 b
  have hr := pl349_weaklyRegular _ V.regular.toIsWeaklyRegular (fun i ↦ X (m.vars (U.coord i)))
  have hr' := pl349_wr_map _ ((RingHom.Flat.of_bijective
    (f := (pl349_blocks b d).toRingHom) (pl349_blocks b d).bijective).comp hf) hr
  refine Eq.mp (congrArg (IsWeaklyRegular (MvPolynomial (Fin b) A)) ?_) hr'
  simp only [List.map_append, List.map_ofFn]
  refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun j ↦ ?_)) (congrArg List.ofFn (funext fun i ↦ ?_))
  · exact (pl349_blocks_left g.map _).trans (pl349_blocks_left U.data.ε _).symm
  · have hh := AlgHom.congr_fun U.extendsChart (X i)
    rw [AlgHom.comp_apply, rename_X] at hh
    have hd : Graph.equation (fun i ↦ X (m.vars (U.coord i))) i =
        Graph.right b d (X i) - Graph.left b d (X (m.vars (U.coord i))) := by
      rw [Graph.equation, Graph.right, rename_X]
    suffices MvPolynomial.map g.map.toRingHom (pl349_blocks b d
        (Graph.equation (fun i ↦ X (m.vars (U.coord i))) i)) =
        MvPolynomial.map U.data.ε.toRingHom (pl349_blocks b a
          (D (X (U.coord i)) - L (X (m.vars (U.coord i))))) from this
    rw [hd, map_sub, map_sub, map_sub, map_sub, pl349_blocks_right, pl349_blocks_right,
      map_C, map_C, pl349_blocks_left, pl349_blocks_left]
    exact congrArg (fun x : A ↦ C x - MvPolynomial.map (algebraMap S A)
      (X (m.vars (U.coord i)))) hh.symm

private def pl349_aug : P[b+a] →ₐ[S] B :=
  V.data.ε.comp (Graph.augment (fun i ↦ X (m.vars i)))

private theorem pl349_aug_left (p : P[b]) : pl349_aug U V m (L p) = V.data.ε p := by
  rw [pl349_aug, AlgHom.comp_apply, ← AlgHom.comp_apply (Graph.augment _),
    (Graph.augment_factors _).1, AlgHom.id_apply]

private theorem pl349_aug_right (p : P[a]) : pl349_aug U V m (D p) = ψ (U.data.ε p) := by
  have he : Graph.substitution (fun i ↦ (X (m.vars i) : P[b])) = rename m.vars := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [Graph.substitution, aeval_X, rename_X]
  rw [pl349_aug, AlgHom.comp_apply, ← AlgHom.comp_apply (Graph.augment _),
    (Graph.augment_factors _).2, he, ← AlgHom.comp_apply, m.over, AlgHom.comp_apply]

private theorem pl349_list_ideal :
    Ideal.ofList (pl349_list U V m) = Ideal.map D (RingHom.ker U.data.ε.toRingHom) ⊔
      Ideal.map L (RingHom.ker V.data.ε.toRingHom) ⊔
        Ideal.span (Set.range fun i ↦ D (X (U.coord i)) - L (X (m.vars (U.coord i)))) := by
  have hu := U.data.generates.symm.trans (pl349_ofList _).symm
  have hv := V.data.generates.symm.trans (pl349_ofList _).symm
  have hD : Ideal.map D (Ideal.ofList (List.ofFn U.data.equation)) =
      Ideal.ofList ((List.ofFn U.data.equation).map D) := Ideal.map_ofList (Graph.right b a).toRingHom _
  have hL : Ideal.map L (Ideal.ofList (List.ofFn V.data.equation)) =
      Ideal.ofList ((List.ofFn V.data.equation).map L) := Ideal.map_ofList (Graph.left b a).toRingHom _
  rw [pl349_list, Ideal.ofList_append, Ideal.ofList_append, ← sup_assoc, pl349_ofList,
    hu, hv, hD, hL]

private theorem pl349_sel :
    ∃ s : P[b+a], pl349_aug U V m s = 1 ∧ s*s-s ∈ Ideal.ofList (pl349_list U V m) ∧
      ∀ i, s * (D (X i) - L (X (m.vars i))) ∈ Ideal.ofList (pl349_list U V m) := by
  have hc (i : Fin d) : U.data.ε (X (U.coord i)) = g.map (X i) := by
    have hh := AlgHom.congr_fun U.extendsChart (X i)
    rwa [AlgHom.comp_apply, rename_X] at hh
  have hm (i : Fin a) : V.data.ε (X (m.vars i)) = ψ (U.data.ε (X i)) := by
    have hh := AlgHom.congr_fun m.over (X i)
    rwa [AlgHom.comp_apply, rename_X, AlgHom.comp_apply] at hh
  obtain ⟨s, hs, ht, hx⟩ := pl349_sel_abstract U.data.ε U.data.onto V.data.ε V.data.onto
    ψ g.map g.etale (fun i ↦ X (U.coord i)) (fun i ↦ X (m.vars (U.coord i))) hc
      (fun i ↦ (hm _).trans (congrArg ψ (hc i))) D L (pl349_aug U V m)
      (pl349_aug_right U V m) (pl349_aug_left U V m)
  rw [pl349_list_ideal U V m]
  exact ⟨s, hs, ht, fun i ↦ hx (X i) (X (m.vars i)) (hm i).symm⟩


local notation "Z" => (X (Fin.natAdd (b+a) (0 : Fin 1)) : P[(b+a)+1])
local notation "ρ" => (Graph.augment (fun _ : Fin 1 ↦ (1 : P[b+a])))
local notation "η" => (Graph.augment (fun i ↦ (X (m.vars i) : P[b])))

private def pl349_full (s : P[b+a]) :=
  (pl349_list U V m).map F ++ [Z * F s - 1]

private theorem pl349_kill :
    Ideal.ofList (pl349_list U V m) ≤ RingHom.ker (pl349_aug U V m).toRingHom := by
  rw [pl349_list, Ideal.ofList_append, Ideal.ofList_append, sup_le_iff, sup_le_iff]
  refine ⟨Ideal.span_le.mpr ?_, Ideal.span_le.mpr ?_, Ideal.span_le.mpr ?_⟩
  · rintro _ hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hz : U.data.ε p = 0 := pl349_eq_mem_ker hp
    exact (pl349_aug_right U V m p).trans (by rw [hz, map_zero])
  · rintro _ hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (pl349_aug_left U V m p).trans (pl349_eq_mem_ker hp)
  · rintro _ hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have hh := AlgHom.congr_fun m.over (X (U.coord i))
    rw [AlgHom.comp_apply, rename_X, AlgHom.comp_apply] at hh
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, pl349_aug_right, pl349_aug_left, hh, sub_self]

/-- Inverting the selector forces the two copies of every middle parameter to
agree. The quotient therefore factors through the target augmentation. -/
private theorem pl349_generate (s : P[b+a]) (hs : pl349_aug U V m s = 1)
    (ht : s*s-s ∈ Ideal.ofList (pl349_list U V m))
    (hx : ∀ i, s * (D (X i) - L (X (m.vars i))) ∈ Ideal.ofList (pl349_list U V m)) :
    Ideal.ofList (pl349_full U V m s) = RingHom.ker ((pl349_aug U V m).comp ρ).toRingHom := by
  have hF (p : P[b+a]) : ρ (F p) = p := AlgHom.congr_fun (Graph.augment_factors _).1 p
  have hZ : ρ Z = 1 := by rw [Graph.augment, aeval_X, Fin.addCases_right]
  apply le_antisymm
  · rw [pl349_full, Ideal.ofList_append, sup_le_iff, Ideal.ofList_singleton, Ideal.span_singleton_le_iff_mem]
    refine ⟨Ideal.span_le.mpr ?_, ?_⟩
    · intro x hx'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx'
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, hF]
      exact pl349_kill U V m (Ideal.subset_span hp)
    · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
        map_sub, map_mul, hZ, hF, map_one, one_mul, map_sub, hs, map_one, sub_self]
  let I := Ideal.ofList (pl349_full U V m s)
  let π := Ideal.Quotient.mkₐ S I
  let α := π.comp F
  let β := α.comp L
  have hα : Ideal.ofList (pl349_list U V m) ≤ RingHom.ker α.toRingHom := by
    refine Ideal.span_le.mpr fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    exact Ideal.subset_span (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  have hmul : π Z * α s = 1 := by
    have hz : π (Z * F s - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (List.mem_append_right _ (List.mem_singleton_self _)))
    rw [map_sub, map_mul, map_one, sub_eq_zero] at hz
    exact hz
  have kill (x : P[b+a]) (h : s*x ∈ Ideal.ofList (pl349_list U V m)) : α x = 0 := by
    have hz : α (s*x) = 0 := hα h
    rw [← one_mul (α x), ← hmul, mul_assoc, ← map_mul, hz, mul_zero]
  have hz : π Z = 1 := by
    have h1 := kill (s-1) (by rw [mul_sub, mul_one]; exact ht)
    rw [map_sub, map_one, sub_eq_zero] at h1
    rwa [h1, mul_one] at hmul
  have he : π = α.comp ρ := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    induction i using Fin.addCases with
    | left j =>
      rw [AlgHom.comp_apply, Graph.augment, aeval_X, Fin.addCases_left]
      exact congrArg π (MvPolynomial.rename_X _ _).symm
    | right j =>
      rw [Subsingleton.elim j 0, AlgHom.comp_apply, hZ, map_one]
      exact hz
  have he' : α = β.comp η := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    induction i using Fin.addCases with
    | left j =>
      rw [AlgHom.comp_apply β η, Graph.augment, aeval_X, Fin.addCases_left]
      exact congrArg α (MvPolynomial.rename_X _ _).symm
    | right j =>
      have hh := kill _ (hx j)
      rw [map_sub, sub_eq_zero, Graph.right, rename_X] at hh
      rw [AlgHom.comp_apply β η, Graph.augment, aeval_X, Fin.addCases_right]
      exact hh
  have hβ : RingHom.ker V.data.ε.toRingHom ≤ RingHom.ker β.toRingHom := by
    rw [← V.data.generates]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hα (Ideal.subset_span (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩))))
  intro x hx'
  suffices π x = 0 from Ideal.Quotient.eq_zero_iff_mem.mp this
  rw [he, AlgHom.comp_apply, he', AlgHom.comp_apply]
  exact hβ hx'

private theorem pl349_frame_of_equations {n : ℕ} (ε : P[n] →ₐ[S] B)
    (E : List P[n]) (hker : Ideal.ofList E = RingHom.ker ε.toRingHom)
    (hweak : IsWeaklyRegular P[n] E) (hn' : E.length + e = n)
    (j : Fin b ↪ Fin n) (hv : ∀ p, ε (rename j p) = V.data.ε p)
    (i : Fin a ↪ Fin n) (hi : ε.comp (rename i) = ψ.comp U.data.ε)
    (he : ((List.ofFn U.data.equation).map (rename i)).Subperm E) :
    ∃ (W : FramedPresentation g')
      (u : ParameterLift U.toPolynomialPresentation W.toPolynomialPresentation ψ),
      pl349_subperm U.toPolynomialPresentation W.toPolynomialPresentation u.vars := by
  obtain ⟨Λ, hΛ, hq, hline⟩ := toric_polynomial (Fin n)
  let W : PolynomialPresentation B :=
    ⟨n, {
      lambda := Λ
      special := hΛ
      adams_q := fun _ hn ↦ hq.adams_eq_pow hn
      flat := inferInstance
      finiteType := inferInstance
      smooth := V.data.smooth
      ε := ε
      onto := fun y ↦ by
        obtain ⟨p, rfl⟩ := V.data.onto y
        exact ⟨_, hv p⟩
      arity := E.length
      equation := E.get
      generates := by rw [Set.range_list_get]; exact hker }, hline⟩
  have hE : List.ofFn W.data.equation = E := List.ofFn_get _
  have hreg : W.data.RegularEquations := by
    constructor
    · rw [hE]
      exact hweak
    · have := pl349_nontrivial V
      rw [Ideal.smul_eq_mul, Ideal.mul_top, pl349_ofList, W.data.generates]
      intro h
      have h1 : (1 : P[W.vars]) ∈ RingHom.ker W.data.ε.toRingHom := h ▸ Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
  let c : Fin e ↪ Fin W.vars := V.coord.trans j
  have hc : W.data.ε.comp (rename c) = g'.map := by
    rw [← V.extendsChart]
    refine AlgHom.ext fun p ↦ ?_
    exact (congrArg ε (MvPolynomial.rename_rename (R := S) V.coord j p).symm).trans (hv (rename V.coord p))
  have hn : W.data.arity + e = W.vars := hn'
  have hcard : Fintype.card (Fin W.data.arity) =
      Fintype.card {x : Fin W.vars // x ∉ Set.range c} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have hh : Fintype.card {x // x ∈ Set.range c} = e :=
      (Set.card_range_of_injective c.injective).trans (Fintype.card_fin _)
    omega
  let aux := Fintype.equivOfCardEq hcard
  refine ⟨⟨W, c, aux, hc, hreg, pl349_jacobian _ _ c aux hc⟩, ⟨i, hi⟩, ?_⟩
  exact (congrArg (List.Subperm ((List.ofFn U.data.equation).map (rename i))) hE).mpr he

include m in
private theorem pl349_composite_target :
    ∃ (W : FramedPresentation g')
      (u : ParameterLift U.toPolynomialPresentation W.toPolynomialPresentation ψ),
      pl349_subperm U.toPolynomialPresentation W.toPolynomialPresentation u.vars := by
  obtain ⟨s, hs, ht, hx⟩ := pl349_sel U V m
  have hker := pl349_generate U V m s hs ht hx
  let ε := (pl349_aug U V m).comp ρ
  let E := pl349_full U V m s
  let i : Fin a ↪ Fin ((b+a)+1) :=
    ⟨fun j ↦ Fin.castAdd 1 (Fin.natAdd b j), fun x y h ↦ by
      have hh := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.add_right_inj] at hh
      exact Fin.ext hh⟩
  let j : Fin b ↪ Fin ((b+a)+1) :=
    ⟨fun t ↦ Fin.castAdd 1 (Fin.castAdd a t), fun x y h ↦ by
      have hh := congrArg Fin.val h
      exact Fin.ext hh⟩
  have hi (p : P[a]) : rename i p = F (D p) := by rw [Graph.left, Graph.right, rename_rename]; rfl
  have hj (p : P[b]) : rename j p = F (L p) := by rw [Graph.left, Graph.left, rename_rename]; rfl
  have hF (p : P[b+a]) : ε (F p) = pl349_aug U V m p :=
    congrArg (pl349_aug U V m) (AlgHom.congr_fun (Graph.augment_factors _).1 p)
  have hv (p : P[b]) : ε (rename j p) = V.data.ε p := by rw [hj, hF, pl349_aug_left]
  have hn : E.length + e = (b+a)+1 := by
    have h₁ : U.data.arity + d = a := pl349_arity (fun _ : Unit ↦ U) ()
    have h₂ : V.data.arity + e = b := pl349_arity (fun _ : Unit ↦ V) ()
    simp only [E, pl349_full, pl349_list, List.length_append, List.length_map, List.length_ofFn,
        List.length_singleton]
    omega
  have hi' : ε.comp (rename i) = ψ.comp U.data.ε := by
    refine AlgHom.ext fun p ↦ ?_
    rw [AlgHom.comp_apply, hi, hF, pl349_aug_right, AlgHom.comp_apply]
  have he : ((List.ofFn U.data.equation).map (rename i)).Subperm E := by
    rw [show E = (pl349_list U V m).map F ++ [Z * F s - 1] from rfl, pl349_list,
      List.map_append, List.map_map]
    have hm : (List.ofFn U.data.equation).map (rename i) =
        (List.ofFn U.data.equation).map (F ∘ D) := List.map_congr_left fun p _ ↦ hi p
    rw [hm]
    exact ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).subperm
  exact pl349_frame_of_equations U V ε E hker (pl349_with_selector _ (pl349_reg U V m) s)
    hn j hv i hi' he

end CompositePresentation

namespace Presentation
section CoefficientFlatness
open Masullo.ADII (h qInt d)
open scoped Classical Pointwise
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : Presentation A R)
local notation "hA" => algebraMap S A h
local notation "V" => (Fin U.arity → ℕ) →₀ A

/- The cancellation lemma of ExactLayers/Layers is private there. Repeat its
digit argument here to cancel an arbitrary integer on the first h-layer. -/
open Masullo.Koszul

private theorem flat_symbols : Module.Flat S V := by
  let : Module.Flat S A := U.flat
  exact Module.Flat.trans S A V

private theorem torsion_mod_h {M : Type*} [AddCommGroup M] [Module A M] [Module S M]
    [IsScalarTower S A M] [Module.Flat S M] {n : ℕ} (hn : 0 < n) {w y : M}
    (H : (n : A) • w = hA • y) : ∃ z, w = hA • z := by
  have H' : (n : S) • w = (Polynomial.X - 1 : S) • y := by
    rw [← algebraMap_smul A (n : S) w, map_natCast, H, algebraMap_smul A h y]
    rfl
  obtain ⟨z, hz⟩ := Masullo.IntPolynomialFlat.flat_torsion hn H'
  exact ⟨z, by rw [hz, algebraMap_smul A h z]; rfl⟩

private theorem qInt_sub_dvd (n : ℕ) : hA ∣ algebraMap S A (qInt n) - n := by
  have hS : h ∣ qInt n - (n : S) := by
    simpa only [h, map_one, qInt_eval_one, Polynomial.C_eq_natCast] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (p := qInt n) (a := (1 : ℤ)))
  simpa only [map_sub, map_natCast] using map_dvd (algebraMap S A) hS

private theorem mem_relations_iff (r : V) :
    r ∈ U.relations ↔ ∃ u : Fin U.arity → V, r = ∑ i, U.relation i (u i) := by
  constructor
  · intro hr
    rw [relations] at hr
    refine Submodule.iSup_induction _ (motive := fun r ↦ ∃ u : Fin U.arity → V,
      r = ∑ i, U.relation i (u i)) hr ?_ ?_ ?_
    · rintro i _ ⟨v, rfl⟩
      refine ⟨Pi.single i v, ?_⟩
      rw [Fintype.sum_eq_single i (fun l hl ↦ by rw [Pi.single_eq_of_ne hl, map_zero]),
        Pi.single_eq_same]
    · exact ⟨0, by simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]⟩
    · rintro _ _ ⟨u, rfl⟩ ⟨u', rfl⟩
      exact ⟨u + u', by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]⟩
  · rintro ⟨u, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦
      (le_iSup (fun j ↦ LinearMap.range (U.relation j)) i) ⟨u i, rfl⟩

private theorem relation_single_decomp (i : Fin U.arity) (ν : Fin U.arity → ℕ) (b : A) :
    ∃ X : V, U.relation i (Finsupp.single ν b) = U.equation i • Finsupp.single ν b -
      algebraMap S A (qInt (ν i + 1)) • Finsupp.single (Function.update ν i (ν i + 1)) b +
        hA • X := by
  refine ⟨∑ r ∈ Finset.Icc 1 (ν i), Finsupp.single (Function.update ν i (ν i - r))
    (b * (hA ^ (r - 1) * U.lambda.lambda (r+1) (U.equation i))), ?_⟩
  rw [relation, Finsupp.linearCombination_single, smul_add, smul_sub, Finset.smul_sum,
    Finset.smul_sum]
  simp only [Finsupp.smul_single, smul_eq_mul]
  congr 1
  · rw [mul_comm b, mul_comm b]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    congr 1
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := (Finset.mem_Icc.mp hr).1; omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring

private theorem decomp_pair {a b : A} (v : V) (hv : ∀ μ, v μ ∈ Ideal.span {a, b}) :
    ∃ s t : V, v = a • s + b • t := by
  choose s t hst using fun μ ↦ Ideal.mem_span_pair.mp (hv μ)
  refine ⟨∑ μ ∈ v.support, Finsupp.single μ (s μ), ∑ μ ∈ v.support, Finsupp.single μ (t μ), ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  conv_lhs => rw [← Finsupp.sum_single v]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add, smul_eq_mul, smul_eq_mul,
    mul_comm a, mul_comm b, hst μ]

/-- Coefficientwise reduction of free symbols modulo an ideal. -/
private def red (I : Ideal A) : V →+ ((Fin U.arity → ℕ) →₀ A ⧸ I) :=
  Finsupp.mapRange.addMonoidHom (Ideal.Quotient.mk I).toAddMonoidHom

private theorem red_apply (I : Ideal A) (v : V) (μ : Fin U.arity → ℕ) :
    U.red I v μ = Ideal.Quotient.mk I (v μ) := rfl

private theorem red_single (I : Ideal A) (ν : Fin U.arity → ℕ) (b : A) :
    U.red I (Finsupp.single ν b) = Finsupp.single ν (Ideal.Quotient.mk I b) := by
  ext μ
  rw [red_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp only [map_zero]

private theorem red_smul (I : Ideal A) (a : A) (v : V) :
    U.red I (a • v) = Ideal.Quotient.mk I a • U.red I v := by
  ext μ
  rw [red_apply, Finsupp.smul_apply, Finsupp.smul_apply, red_apply, smul_eq_mul, smul_eq_mul,
    map_mul]

/-- Lift coefficients without enlarging the support. -/
private theorem red_lift (I : Ideal A) (w : (Fin U.arity → ℕ) →₀ A ⧸ I) :
    ∃ v, U.red I v = w ∧ ∀ μ, w μ = 0 → v μ = 0 := by
  let g : A ⧸ I → A := fun x ↦ if x = 0 then 0 else (Ideal.Quotient.mk_surjective x).choose
  have hg (x : A ⧸ I) : Ideal.Quotient.mk I (g x) = x := by
    by_cases hx : x = 0
    · simp only [g, hx, ite_true, map_zero]
    · simp only [g, hx, ite_false]
      exact (Ideal.Quotient.mk_surjective x).choose_spec
  have hg0 : g 0 = 0 := by simp only [g, ite_true]
  refine ⟨Finsupp.mapRange g hg0 w, ?_, fun μ hμ ↦ ?_⟩
  · ext μ
    rw [red_apply, Finsupp.mapRange_apply, hg]
  · rw [Finsupp.mapRange_apply, hμ, hg0]

private theorem reduce_relation (I : Ideal A) (hI : hA ∈ I) (i : Fin U.arity) (v : V) :
    U.red I (U.relation i v) =
      bbar (fun l ↦ Ideal.Quotient.mk I (U.equation l)) i (U.red I v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single ν b =>
    obtain ⟨X, hX⟩ := U.relation_single_decomp i ν b
    have hq : Ideal.Quotient.mk I (algebraMap S A (qInt (ν i + 1))) = ((ν i + 1 : ℕ) : A ⧸ I) := by
      obtain ⟨c, hc⟩ := qInt_sub_dvd (A := A) (ν i + 1)
      rw [← sub_eq_zero, ← map_natCast (Ideal.Quotient.mk I), ← map_sub, hc,
        Ideal.Quotient.eq_zero_iff_mem]
      exact I.mul_mem_right _ hI
    rw [hX, map_add, map_sub, red_smul, red_smul, red_smul, Ideal.Quotient.eq_zero_iff_mem.mpr hI,
      zero_smul, add_zero, red_single, red_single, bbar_apply, tau_single, hq,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
      mul_comm (((ν i + 1 : ℕ) : A ⧸ I))]

private theorem flat_h_regular (B : Type*) [CommRing B] [Algebra S B] [Module.Flat S B] :
    IsRegular (algebraMap S B h) := by
  refine isLeftRegular_iff_isRegular.mp (IsSMulRegular.of_flat (IsRegular.of_ne_zero ?_).left)
  simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)

/-- A scalar syzygy modulo (h,n) comes from an actual syzygy. The case n = 0
gives the syzygies needed for the degree filtration over A/h. -/
private theorem lift_syzygy (hr : U.RegularEquations) (n : ℕ) (a : Fin U.arity → A)
    (ha : ∑ i, U.equation i * a i ∈ Ideal.span {hA, (n : A)}) :
    ∃ c : Fin U.arity → Fin U.arity → A,
      ∀ i, a i - ∑ l, U.equation l * alt c i l ∈ Ideal.span {hA, (n : A)} := by
  let : Algebra.Smooth S R := U.smooth
  have hex : ∃ β γ : A, β * hA + γ * n = ∑ i, U.equation i * a i ∧
      U.ε β = 0 ∧ U.ε γ = 0 := by
    obtain ⟨β, γ, he⟩ := Ideal.mem_span_pair.mp ha
    have hε (i : Fin U.arity) : U.ε (U.equation i) = 0 := by
      have hmem : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
        U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
      exact hmem
    have hR := congrArg U.ε he
    simp only [map_sum, map_mul, hε, zero_mul, Finset.sum_const_zero, map_add,
      AlgHom.commutes, map_natCast] at hR
    have hreg := (flat_h_regular R).right
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, mul_zero, add_zero] at he hR
      exact ⟨β, 0, by simpa only [Nat.cast_zero, mul_zero, add_zero] using he,
        hreg (hR.trans (zero_mul _).symm), map_zero _⟩
    have hmul : (n : R) • U.ε γ = algebraMap S R h • (-U.ε β) := by
      rw [smul_eq_mul, smul_eq_mul, mul_neg, mul_comm, mul_comm _ (U.ε β)]
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hR)
    obtain ⟨y, hy⟩ := torsion_mod_h hn hmul
    obtain ⟨z, rfl⟩ := U.onto y
    refine ⟨β + z * n, γ - z * hA, by rw [← he]; ring, ?_, ?_⟩
    · apply hreg
      dsimp only
      rw [map_add, map_mul, map_natCast, add_mul, zero_mul, mul_right_comm _ (n : R),
        mul_comm (U.ε z), ← smul_eq_mul (algebraMap S R h) (U.ε z), ← hy]
      exact hR
    · rw [map_sub, map_mul, AlgHom.commutes, hy, smul_eq_mul, mul_comm, sub_self]
  obtain ⟨β, γ, he, hβ, hγ⟩ := hex
  have hker (x : A) (hx : U.ε x = 0) : ∃ b : Fin U.arity → A, ∑ i, b i * U.equation i = x :=
    Ideal.mem_span_range_iff_exists_fun.mp (U.generates ▸ hx)
  obtain ⟨b, hb⟩ := hker β hβ
  obtain ⟨g, hg⟩ := hker γ hγ
  have hz : ∑ i, U.equation i • (a i - (b i * hA + g i * n)) = 0 := by
    simp only [smul_eq_mul, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← he, ← hb, ← hg, Finset.sum_mul, Finset.sum_mul, sub_eq_zero]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨c, hc⟩ := koszul_h1 U.equation hr.toIsWeaklyRegular _ hz
  refine ⟨c, fun i ↦ Ideal.mem_span_pair.mpr ⟨b i, g i, ?_⟩⟩
  simp only [smul_eq_mul] at hc
  rw [← hc i, sub_sub_cancel]

private theorem reduced_h1 (hr : U.RegularEquations) (n : ℕ) (I : Ideal A)
    (hI : I = Ideal.span {hA, (n : A)}) (a : Fin U.arity → A ⧸ I)
    (ha : ∑ i, Ideal.Quotient.mk I (U.equation i) * a i = 0) :
    ∃ c : Fin U.arity → Fin U.arity → A ⧸ I,
      ∀ i, a i = ∑ l, Ideal.Quotient.mk I (U.equation l) * alt c i l := by
  choose a' ha' using fun i ↦ Ideal.Quotient.mk_surjective (I := I) (a i)
  have hsum : ∑ i, U.equation i * a' i ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simpa only [map_mul, ha'] using ha
  obtain ⟨c, hc⟩ := U.lift_syzygy hr n a' (hI ▸ hsum)
  refine ⟨fun x y ↦ Ideal.Quotient.mk I (c x y), fun i ↦ ?_⟩
  have he : Ideal.Quotient.mk I (a' i - ∑ l, U.equation l * alt c i l) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ hc i)
  rw [map_sub, ha', map_sum, sub_eq_zero] at he
  rw [he]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul]
  congr 1
  exact alt_map (Ideal.Quotient.mk I).toAddMonoidHom c i l

/-- The digit argument works for any integer p > 1, including a factorial. -/
private theorem cancel_nat_mod_h (hr : U.RegularEquations) {p : ℕ} (hp : 1 < p) {w : V}
    (hw : (p : A) • w ∈ hA • (⊤ : Submodule A V) ⊔ U.relations) :
    w ∈ hA • (⊤ : Submodule A V) ⊔ U.relations := by
  let I : Ideal A := Ideal.span {hA, (p : A)}
  have h1 : Ideal.Quotient.mk I hA = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have h2 : Ideal.Quotient.mk I (p : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let fb : Fin U.arity → A ⧸ I := fun l ↦ Ideal.Quotient.mk I (U.equation l)
  obtain ⟨x, hx, r, hr', hxr⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨u, rfl⟩ := (U.mem_relations_iff r).mp hr'
  have hcyc : ∑ i, bbar fb i (U.red I (u i)) = 0 := by
    have := congrArg (U.red I) hxr
    rw [map_add, red_smul, red_smul, h1, h2, zero_smul, zero_smul, zero_add, map_sum] at this
    simpa only [reduce_relation U I (Ideal.subset_span (Set.mem_insert _ _))] using this
  have hpk : ((p : ℕ) : A ⧸ I) = 0 := by rw [← map_natCast (Ideal.Quotient.mk I), h2]
  obtain ⟨C, hC⟩ := graded_h1 p hp hpk fb (U.reduced_h1 hr p I rfl) _ hcyc
  choose c hc using fun a b ↦ (U.red_lift I (C a b)).imp fun _ hv ↦ hv.1
  have hdiff (i : Fin U.arity) :
      ∃ s t : V, u i - ∑ l, U.relation l (alt c i l) = hA • s + (p : A) • t := by
    apply decomp_pair
    intro μ
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← red_apply]
    have hz : U.red I (u i - ∑ l, U.relation l (alt c i l)) = 0 := by
      rw [map_sub, map_sum, hC i, sub_eq_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [reduce_relation U I (Ideal.subset_span (Set.mem_insert _ _))]
      congr 1
      rw [alt_map (U.red I) c i l]
      simp only [hc]
    rw [hz, Finsupp.coe_zero, Pi.zero_apply]
  choose s t hst using hdiff
  have hzero := sum_sum_alt (fun i ↦ (U.relation i).toAddMonoidHom)
    (fun i l x ↦ U.relation_commute i l x) c
  simp only [LinearMap.toAddMonoidHom_coe] at hzero
  have hsum : ∑ i, U.relation i (u i) =
      hA • ∑ i, U.relation i (s i) + (p : A) • ∑ i, U.relation i (t i) := by
    have hu (i : Fin U.arity) : u i = ∑ l, U.relation l (alt c i l) + (hA • s i + (p : A) • t i) :=
      eq_add_of_sub_eq' (hst i)
    simp only [hu, map_add, map_smul, Finset.sum_add_distrib, hzero, zero_add, Finset.smul_sum]
  have key : (p : A) • (w - ∑ i, U.relation i (t i)) = hA • (a + ∑ i, U.relation i (s i)) := by
    rw [smul_sub, smul_add, ← hxr, hsum]
    abel
  let : Module.Flat S V := U.flat_symbols
  obtain ⟨z, hz⟩ := torsion_mod_h (M := V) (by omega) key
  rw [sub_eq_iff_eq_add] at hz
  rw [hz]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
    (Submodule.mem_sup_right ((U.mem_relations_iff _).mpr ⟨t, rfl⟩))

private theorem sec_factor_of_le {M : Type*} [AddCommGroup M] [Module A M] {K : ℕ → Submodule A M} {hK : Antitone K}
    (x : System.sections K hK) {a b : ℕ} (hab : a ≤ b) :
    Submodule.factor (hK hab) (x.val b) = x.val a := by
  induction b, hab using Nat.le_induction with
  | base =>
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (x.val a)
    rw [← hv, Submodule.factor_mk]
  | succ b hab ih =>
    rw [← ih, ← x.2 b, Submodule.factor_comp_apply]

private theorem layer_cancel (hr : U.RegularEquations) {n : ℕ} (hn : 0 < n)
    (x : U.layer 1) (hx : n • x = 0) : x = 0 := by
  refine Subtype.ext (funext fun k ↦ ?_)
  let b := n + k
  have hkb : k ≤ b := Nat.le_add_left k n
  obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (x.val b)
  have he : (n : A) • v ∈ U.weightedLevel 1 (b+1) (b+1) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_smul, hv, Nat.cast_smul_eq_nsmul]
    exact congrArg (fun z : U.layer 1 ↦ z.val b) hx
  have hd : n * (k+1).factorial ∣ (b+1).factorial :=
    (Nat.mul_dvd_mul (Nat.dvd_factorial hn le_rfl) dvd_rfl).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add n (k+1))
  obtain ⟨u, hu, t, ht, hut⟩ := Submodule.mem_sup.mp he
  obtain ⟨a, ha, w, hw, haw⟩ := Submodule.mem_sup.mp hu
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
  obtain ⟨c, hc⟩ := hd
  let z := ((k+1).factorial : A) • ((c : A) • y)
  have hz : (n : A) • (v - z) ∈ hA • (⊤ : Submodule A V) ⊔ U.relations := by
    have e : (n : A) • z = ((b+1).factorial : A) • y := by
      rw [hc, Nat.cast_mul, Nat.cast_mul, mul_smul, mul_smul]
    rw [smul_sub, e, ← hut, ← haw, add_right_comm, add_sub_cancel_right]
    rw [pow_one] at ha
    exact Submodule.add_mem_sup ha ht
  have hs : v - z ∈ hA • (⊤ : Submodule A V) ⊔ U.relations := by
    rcases eq_or_lt_of_le (show 1 ≤ n from hn) with rfl | hl
    · simpa only [Nat.cast_one, one_smul] using hz
    exact U.cancel_nat_mod_h hr hl hz
  rw [← sec_factor_of_le (K := fun n ↦ U.weightedLevel 1 (n+1) (n+1))
    (hK := U.weightedLevel_anti 1) x hkb, ← hv, Submodule.factor_mk, Submodule.mkQ_apply]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have hle : U.weighted 1 (b+1) ≤ U.weighted 1 (k+1) := by
    refine sup_le_sup_left (iSup_mono fun j ↦ smul_mono_right _ ?_) _
    exact Finsupp.supported_mono (fun _ hw ↦ le_trans (Nat.sub_le_sub_right (Nat.succ_le_succ hkb) _) hw)
  rw [← sub_add_cancel v z, weightedLevel, pow_one]
  exact add_mem ((sup_le_sup_right (le_sup_left : hA • (⊤ : Submodule A V) ≤ _ ⊔
    ((k+1).factorial : A) • U.weighted 1 (k+1)) U.relations) hs)
    (Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _ _ (hle hy)))))

private theorem quot_cancel_aux {Y : Type*} [AddCommGroup Y] [Module A Y]
    (π : U.completedModule →ₗ[A] Y)
    (hk : LinearMap.ker π = hA • (⊤ : Submodule A U.completedModule))
    {n : ℕ} (hy0 : ∀ y : Y, n • y = 0 → y = 0)
    (x : QuotSMulTop h U.completedModule) (hx : n • x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨a, -, ha⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have hy : n • y ∈ LinearMap.ker π := by
    rw [hk, ← ha, ← algebraMap_smul A h]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  have hy' := hy0 (π y) (by rw [← map_nsmul]; exact LinearMap.mem_ker.mp hy)
  have hmem : y ∈ LinearMap.ker π := LinearMap.mem_ker.mpr hy'
  rw [hk] at hmem
  obtain ⟨b, -, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hb, algebraMap_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

private theorem quot_cancel (hr : U.RegularEquations) {n : ℕ} (hn : 0 < n)
    (x : QuotSMulTop h U.completedModule) (hx : n • x = 0) : x = 0 := by
  have proj := U.exists_layerProjection hr 1
  rw [PNat.one_coe, pow_one] at proj
  obtain ⟨π, -, hk, -⟩ := proj
  exact U.quot_cancel_aux π hk (U.layer_cancel hr hn) x hx

private theorem completed_flat (hr : U.RegularEquations) : Module.Flat S U.completedModule := by
  let I := Ideal.span ({h} : Set S)
  have hi : I.map (algebraMap S A) = hIdeal A := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  have : IsAdicComplete I U.completedModule :=
    (IsAdicComplete.map_algebraMap_iff I _).mp (hi ▸ U.completed_complete hr)
  let e : (S ⧸ I) ≃+* ℤ := by
    rw [show I = Ideal.span ({Polynomial.X - Polynomial.C (1 : ℤ)} : Set S) by
      rw [map_one]; rfl]
    exact (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  have : IsDomain (S ⧸ I) := e.injective.isDomain e
  have : IsPrincipalIdealRing (S ⧸ I) := IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
  have : Module.IsTorsionFree (S ⧸ I) (QuotSMulTop h U.completedModule) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun a x hx ↦ ?_
    obtain ⟨z, rfl⟩ := e.symm.surjective a
    by_cases hz : z = 0
    · exact Or.inl (by rw [hz, map_zero])
    right
    apply U.quot_cancel hr (Int.natAbs_pos.mpr hz)
    rw [show e.symm z = (z : S ⧸ I) by simpa only [Int.cast_id] using map_intCast e.symm z,
      Int.cast_smul_eq_zsmul] at hx
    rcases Int.natAbs_eq z with he | he
    · rwa [he, natCast_zsmul] at hx
    · rwa [he, neg_smul, natCast_zsmul, neg_eq_zero] at hx
  have : Module.Flat (S ⧸ I) (QuotSMulTop h U.completedModule) := inferInstance
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete
    ((isSMulRegular_algebraMap_iff A).mp (U.completed_regular hr))
end CoefficientFlatness
end Presentation

section CoefficientBounds
open scoped Pointwise
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
  {E : Type*} [AddCommGroup E] [Module A E]

private theorem power_split {a b z : A} (hab : z ∣ a - b) (m : ℕ) :
    ∃ c t, a ^ m = b * c + z ^ m * t := by
  obtain ⟨u, hu⟩ := hab
  have he : a - z * u = b := by linear_combination hu
  obtain ⟨c, hc⟩ := he ▸ sub_dvd_pow_sub_pow a (z * u) m
  rw [mul_pow] at hc
  exact ⟨c, u ^ m, by linear_combination hc⟩

private theorem nat_annihilator [IsNoetherian A E] :
    ∃ L : ℕ, 0 < L ∧ ∀ x : E, ∀ n : ℕ, 0 < n → n • x = 0 → L • x = 0 := by
  let K (n : ℕ) := LinearMap.ker (n.factorial • LinearMap.id : E →ₗ[A] E)
  have hk (n : ℕ) (x : E) : x ∈ K n ↔ n.factorial • x = 0 := LinearMap.mem_ker
  have hm : Monotone K := by
    intro i j hij x hx
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hij
    rw [hk, hc, mul_comm, mul_smul, (hk i x).mp hx, smul_zero]
  obtain ⟨b, hb⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A E) ⟨K, hm⟩
  refine ⟨_, Nat.factorial_pos b, fun x n hn hx ↦ (hk b x).mp ?_⟩
  have he : K b = K (max b n) := hb _ (le_max_left _ _)
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hn (le_max_right b n)
  rw [he, hk, hc, mul_comm, mul_smul, hx, smul_zero]

variable (U : Presentation A R)
local notation "D" => U.mixedSpan
local notation "hA" => algebraMap S A h
local notation "I" => (hIdeal A ⊔ RingHom.ker U.ε.toRingHom)

/-- A fixed integer sends the entire finite quotient into the span of the
finitely many symbols below the cutoff. -/
private theorem finite_annihilator [IsNoetherianRing A] (m k : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ x : D ⧸ U.level m k, ∀ n : ℕ, 0 < n → n • x = 0 → L • x = 0 := by
  let π := (U.level m k).mkQ
  let f (ν : Fin U.arity → Fin (k+1)) := π (U.generator (fun i ↦ ν i))
  let F := Submodule.span A (Set.range f)
  have : IsNoetherian A F := isNoetherian_of_fg_of_noetherian F
    (Submodule.fg_span (Set.finite_range _))
  obtain ⟨L, hL, h⟩ := nat_annihilator (A := A) (E := F)
  let a := k.factorial ^ m
  have hf (x : D) : a • π x ∈ F := by
    obtain ⟨x, hx⟩ := x
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ν, rfl⟩ := hx
      by_cases hv : k ≤ ∑ i, ν i
      · have hd := map_dvd (algebraMap S A) (pl349_h_dvd_d k)
        rw [map_sub, map_natCast, dvd_sub_comm] at hd
        obtain ⟨c, t, ht⟩ := power_split hd m
        have hz : a • π (U.generator ν) = 0 := by
          dsimp only [a, π]
          rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
            ← Nat.cast_smul_eq_nsmul A, Nat.cast_pow, ht, add_smul, mul_smul, mul_smul]
          exact add_mem (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _
            (Submodule.smul_mem _ c (Submodule.subset_span ⟨ν, hv, rfl⟩))))
            (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
        exact (hz.symm ▸ F.zero_mem : a • π (U.generator ν) ∈ F)
      · have hv' : ∀ i, ν i ≤ k := fun i ↦
          (Finset.single_le_sum (f := ν) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
            (le_of_not_ge hv)
        let ν' : Fin U.arity → Fin (k+1) := fun i ↦ ⟨ν i, Nat.lt_succ_of_le (hv' i)⟩
        have hν : f ν' ∈ F := Submodule.subset_span (Set.mem_range_self ν')
        exact nsmul_mem hν a
    | zero => rw [show (⟨0, Submodule.zero_mem _⟩ : D) = 0 from rfl, map_zero, smul_zero]; exact F.zero_mem
    | add x y hx hy ihx ihy =>
      rw [show (⟨x+y, Submodule.add_mem _ hx hy⟩ : D) = ⟨x,hx⟩ + ⟨y,hy⟩ from rfl, map_add, smul_add]
      exact add_mem ihx ihy
    | smul c x hx ih =>
      rw [show (⟨c • x, Submodule.smul_mem _ c hx⟩ : D) = c • ⟨x,hx⟩ from rfl, map_smul, smul_comm]
      exact F.smul_mem c ih
  refine ⟨L * a, Nat.mul_pos hL (pow_pos (Nat.factorial_pos k) m), fun x n hn hx ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (U.level m k).mkQ_surjective x
  rw [mul_smul]
  exact congrArg Subtype.val (h ⟨_, hf v⟩ n hn (Subtype.ext (by
    simp only [Submodule.coe_smul_of_tower, Submodule.coe_zero]
    dsimp only [π]
    rw [smul_comm, hx, smul_zero])))

private theorem many_blocks (r m : ℕ) (hm : 0 < m) :
    ∃ b, ∀ n : ℕ, b ≤ n → ∃ a : ℕ, r * a ≤ n ∧ n ^ m < 2 ^ a := by
  let c := (r+1) * (2*m)
  have hc : 0 < c := Nat.mul_pos (Nat.succ_pos r) (by omega)
  refine ⟨c * c, fun n hn ↦ ?_⟩
  let k := n / c
  have hk : c ≤ k := (Nat.le_div_iff_mul_le hc).mpr hn
  have hlt : n < 2 ^ (2*k) := by
    refine (Nat.lt_mul_div_succ n hc).trans_le ?_
    exact (Nat.mul_le_mul_right (k+1) hk).trans (le_trans (by nlinarith : k * (k+1) ≤ 2*k^2+1)
      (Nat.two_mul_sq_add_one_le_two_pow_two_mul k))
  refine ⟨2*k*m, ?_, by rw [pow_mul]; exact Nat.pow_lt_pow_left hlt hm.ne'⟩
  calc
    _ ≤ (r+1) * (2*k*m) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = c * k := by dsimp only [c]; ring
    _ ≤ n := Nat.mul_div_le _ _

/-- Peel off one factor of L each time the denominator has a nontrivial
common divisor with L. Each such step at least halves the denominator. -/
private theorem cancel_blocks {B : Type*} [AddCommGroup B]
    (ht : ∀ n : ℕ, 0 < n → ∀ x : B, n • x = 0 → x = 0)
    (L : ℕ) (x : B) (a n : ℕ) (hn : 0 < n) (hlt : n < 2^a)
    (hy : ∃ y : B, n • x = (L ^ a) • y) : ∃ z : B, x = L • z := by
  induction a generalizing n with
  | zero => rw [pow_zero] at hlt; omega
  | succ a ih =>
    obtain ⟨y, hy⟩ := hy
    rw [pow_succ', mul_smul] at hy
    by_cases hg : n.Coprime L
    · obtain ⟨u, v, huv⟩ := hg.isCoprime
      refine ⟨u • (L^a • y) + v • x, ?_⟩
      calc
        x = (u * (n : ℤ) + v * (L : ℤ)) • x := by rw [huv, one_smul]
        _ = _ := by
          rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hy, smul_add,
            smul_comm u, smul_comm v]
    have hg0 := Nat.gcd_pos_of_pos_left L hn
    have hg2 : 2 ≤ n.gcd L := by rw [Nat.coprime_iff_gcd_eq_one] at hg; omega
    obtain ⟨t, ht'⟩ := Nat.gcd_dvd_left n L
    obtain ⟨u, hu⟩ := Nat.gcd_dvd_right n L
    rw [pow_succ'] at hlt
    refine ih t (by nlinarith) (by nlinarith) ⟨u • y, sub_eq_zero.mp ?_⟩
    apply ht _ hg0
    rw [smul_sub, smul_comm (L^a) u y, ← mul_smul (n.gcd L) t x, ← mul_smul (n.gcd L) u (L^a • y),
      ← ht', ← hu, hy, sub_self]

private theorem cancel_mod_power [Module S E] [IsScalarTower S A E] [Module.Flat S E]
    (m : ℕ) (n : ℕ) (hn : 0 < n) (x : E ⧸ (hA ^ m • (⊤ : Submodule A E)))
    (hx : n • x = 0) : x = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  suffices ∀ k : ℕ, ∀ u y : E, hA ^ k • y = n • u → ∃ t, u = hA ^ k • t by
    obtain ⟨t, he⟩ := this m v z hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, he]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  intro k
  induction k with
  | zero => exact fun u _ _ ↦ ⟨u, by rw [pow_zero, one_smul]⟩
  | succ k ih =>
    intro u y hy
    rw [pow_succ', mul_smul] at hy
    obtain ⟨w, hw⟩ := Masullo.IntPolynomialFlat.flat_torsion (M := E) hn
      (w := u) (y := hA ^ k • y) (by
        rw [Nat.cast_smul_eq_nsmul, ← hy, algebraMap_smul]; rfl)
    have he : u = hA • w := by rw [algebraMap_smul]; exact hw
    rw [he, smul_comm n] at hy
    have hr : IsSMulRegular E h := Module.Flat.isSMulRegular_of_isRegular
      (IsRegular.of_ne_zero (by simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)))
    rw [algebraMap_smul, algebraMap_smul] at hy
    obtain ⟨t, ht⟩ := ih w y (hr hy)
    exact ⟨t, by rw [he, ht, pow_succ', mul_smul]⟩

private theorem block_factor (L m : ℕ) (hL : 0 < L) :
    ∃ c t : A, algebraMap S A (ADII.d (m*L)) = (L : A) * c + hA ^ m * t := by
  have hd : ADII.d L ^ m ∣ ADII.d (m * L) := by
    induction m with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ m ih =>
      rw [Nat.succ_mul, pow_succ']
      have hh := pl321_factorial_dvd (m*L+L) L (Nat.le_add_left _ _)
      rw [Nat.add_sub_cancel] at hh
      exact (mul_dvd_mul_left _ ih).trans hh
  obtain ⟨u, hu⟩ := map_dvd (algebraMap S A) hd
  have hh := map_dvd (algebraMap S A) (pl349_h_dvd_d L)
  rw [map_sub, map_natCast] at hh
  obtain ⟨c, t, ht⟩ := power_split hh m
  obtain ⟨v, hv⟩ := Nat.dvd_factorial hL le_rfl
  refine ⟨v * c * u, t * u, ?_⟩
  rw [hu, map_pow, ht, hv, Nat.cast_mul]
  ring

private theorem block_colon (m L : ℕ) (hL : 0 < L) :
    ∃ r, ∀ a : ℕ, I ^ (r * a) ≤
      (hA ^ m • (⊤ : Submodule A D) ⊔ ((L^a : ℕ) : A) • (⊤ : Submodule A D)).colon Set.univ := by
  obtain ⟨r, hr⟩ := pl349_exists_pow_colon U m (m*L)
  obtain ⟨c, t, ht⟩ := block_factor (A := A) L m hL
  refine ⟨r, fun a ↦ ?_⟩
  induction a with
  | zero =>
    rw [pow_zero, Nat.cast_one, one_smul, sup_top_eq]
    exact fun p _ ↦ Submodule.mem_colon.mpr fun x _ ↦ Submodule.mem_top
  | succ a ih =>
    rw [Nat.mul_succ, pow_add]
    refine Ideal.mul_le.mpr fun p hp q hq ↦ Submodule.mem_colon.mpr fun x _ ↦ ?_
    obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp
      (Submodule.mem_colon.mp (hr hq) x (Set.mem_univ _))
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    obtain ⟨u, hu, v, hv, he'⟩ := Submodule.mem_sup.mp
      (Submodule.mem_colon.mp (ih hp) (c • z) (Set.mem_univ _))
    obtain ⟨y', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    obtain ⟨z', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    have e : (p*q) • x = hA ^ m • (p • y + (L : A) • y' + p • t • z) +
        ((L^(a+1) : ℕ) : A) • z' := by
      rw [mul_smul, ← he, ht, add_smul, mul_smul, mul_smul, smul_add, smul_add,
        smul_comm p (L : A), ← he', pow_succ', Nat.cast_mul, mul_smul,
        smul_comm p (hA ^ m), smul_comm p (hA ^ m), smul_add (L : A),
        smul_comm (L : A) (hA ^ m), smul_add (hA ^ m), smul_add (hA ^ m)]
      abel
    rw [e]
    exact Submodule.add_mem_sup (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
      (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)

local notation "M" => U.completedModule
local notation "H" m => hA ^ m • (⊤ : Submodule A M)

private theorem projected_blocks (m a L : ℕ) (b : A) (v : D) (w : M) (n : ℕ)
    (hw : qInt n • w = U.toCompleted (b • v))
    (hb : b • v ∈ hA ^ m • (⊤ : Submodule A D) ⊔ ((L^a : ℕ) : A) • (⊤ : Submodule A D)) :
    ∃ y : M ⧸ (H m), (n^m) • (H m).mkQ w = (L^a) • y := by
  have hd := map_dvd (algebraMap S A) (pl349_h_dvd_qInt n)
  rw [map_sub, map_natCast, dvd_sub_comm] at hd
  obtain ⟨c, t, ht⟩ := power_split hd m
  obtain ⟨u, hu, s, hs, he⟩ := Submodule.mem_sup.mp hb
  obtain ⟨x, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
  obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hs
  have hz (y : M) : (H m).mkQ (hA ^ m • y) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  refine ⟨c • (H m).mkQ (U.toCompleted z), ?_⟩
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul A, Nat.cast_pow, ht, add_smul, mul_smul, mul_smul,
    map_add, hz, add_zero, smul_comm _ c, algebraMap_smul, hw, ← he, map_add, map_smul,
    map_smul, map_smul, map_add, hz, zero_add, map_smul, Nat.cast_smul_eq_nsmul, smul_comm]

private theorem projected_zero (k n : ℕ) (b : A) (v : D) (w : M)
    (hw : qInt n • w = U.toCompleted (b • v)) (hb : b • v ∈ U.level (k+1) (k+1)) :
    n^(k+1) • w.val k = 0 := by
  let π : M →ₗ[A] D ⧸ U.level (k+1) (k+1) := (LinearMap.proj k).comp U.completedModule.subtype
  have hz (y : M) : π (hA ^ (k+1) • y) = 0 := by
    rw [map_smul]
    obtain ⟨x, hx⟩ := (U.level (k+1) (k+1)).mkQ_surjective (π y)
    rw [← hx, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  have hd := map_dvd (algebraMap S A) (pl349_h_dvd_qInt n)
  rw [map_sub, map_natCast, dvd_sub_comm] at hd
  obtain ⟨c, t, ht⟩ := power_split hd (k+1)
  have he : π (U.toCompleted (b • v)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hb
  suffices n^(k+1) • π w = 0 from this
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul A, Nat.cast_pow, ht, add_smul, mul_smul, mul_smul,
    map_add, hz, add_zero, smul_comm _ c, algebraMap_smul, hw, map_smul, he, smul_zero]

private theorem coefficient_limit [IsNoetherianRing A] [Module.Flat S M] (k : ℕ) :
    ∃ b₀, ∀ n : ℕ, 0 < n → b₀ ≤ n → ∀ b ∈ I ^ n, ∀ (v : D) (w : M),
      qInt n • w = U.toCompleted (b • v) → w.val k = 0 := by
  obtain ⟨L, hL, ht⟩ := finite_annihilator U (k+1) (k+1)
  obtain ⟨s, hs⟩ := pl349_exists_pow_colon U (k+1) (k+1)
  obtain ⟨r, hr⟩ := block_colon U (k+1) L hL
  obtain ⟨t, h⟩ := many_blocks r (k+1) k.succ_pos
  refine ⟨max s t, fun n hn hn' b hb v w hw ↦ ?_⟩
  obtain ⟨hsn, htn⟩ := max_le_iff.mp hn'
  obtain ⟨a, ha, ha'⟩ := h n htn
  have hn0 := pow_pos hn (k+1)
  have hz := projected_zero U k n b v w hw (Submodule.mem_colon.mp
    (hs (Ideal.pow_le_pow_right hsn hb)) v (Set.mem_univ _))
  obtain ⟨z, he⟩ := cancel_blocks (cancel_mod_power (A := A) (E := M) (k+1)) L _ a _ hn0 ha'
    (projected_blocks U (k+1) a L b v w n hw (Submodule.mem_colon.mp
      (hr a (Ideal.pow_le_pow_right ha hb)) v (Set.mem_univ _)))
  obtain ⟨x, rfl⟩ := (H (k+1)).mkQ_surjective z
  rw [← map_nsmul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp he
  have hk : hA^(k+1) • y.val k = 0 := by
    obtain ⟨u, hu⟩ := (U.level (k+1) (k+1)).mkQ_surjective (y.val k)
    rw [← hu, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  have he' : w.val k = L • x.val k :=
    sub_eq_zero.mp ((congrArg (fun z : M ↦ z.val k) hy.symm).trans hk)
  rw [he'] at hz ⊢
  exact ht _ (n^(k+1) * L) (Nat.mul_pos hn0 hL) (by rw [mul_smul, hz])

end CoefficientBounds

namespace FramedPresentation
variable {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    [CommRing R''] [Algebra S R''] {d e f : ℕ} {g : Chart S R d} {g' : Chart S R' e}
    {g'' : Chart S R'' f} (T : FramedPresentation g) (U : FramedPresentation g')
    (V : FramedPresentation g'') {φ : R →ₐ[S] R'} {ψ : R' →ₐ[S] R''}
local notation "P₁" => T.toPolynomialPresentation
local notation "P₂" => U.toPolynomialPresentation
local notation "P₃" => V.toPolynomialPresentation

/-- Paper: Complete Proposition A.3.4.6, p. 488. The target comparison is invertible in D(Ŝ). -/
theorem isIso_j : IsIso (overHat.map T.j) := by
  have := T.quasiIso_j
  refine overHat_isIso T.j (fun n ↦ (AdicCompletion.of_bijective_iff).2 ?_)
    (fun n ↦ (AdicCompletion.of_bijective_iff).2 ?_)
  · refine complete_pi_of (fun _ : Fin n ↪o Fin d ↦ AdicCompletion (hIdeal R) R) fun _ ↦ ?_
    exact complete_hIdeal R _ (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  · refine complete_pi_of (fun _ : Fin n ↪o Fin T.vars ↦ T.data.completedModule) fun _ ↦ ?_
    exact complete_hIdeal _ _ (Presentation.completed_complete T.data T.regular)

/-- Paper: Complete (A.3.4.14), p. 488. The chosen pullback is j₂⁻¹ k₂ J(Φ) ℓ₁. -/
@[expose] def pullback (l : ParameterLift P₁ P₂ φ) :
    overHat.obj g.complex ⟶ overHat.obj g'.complex :=
  letI := U.isIso_j
  overHat.map (T.ell ≫ l.map ≫ U.k) ≫ inv (overHat.map U.j)

/-- Paper: Complete Lemma A.3.4.12, p. 491. The integral numerator of a corrected power agrees with
the dth Adams operation modulo the dth cyclotomic polynomial. -/
theorem cyclotomic {R : Type*} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
    (n : ℕ) (hn : 1 < n) (v : P[T.vars]) :
    let loc := algebraMap P[T.vars] (Localization (scalarDenoms P[T.vars]))
    ∃ z : P[T.vars], loc z = loc (MvPolynomial.C (ADII.d n)) * T.data.power n (loc v) ∧
      (MvPolynomial.C (Polynomial.cyclotomic n ℤ)) ∣ z - T.data.lambda.adams n v := by
  intro loc
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have hinj := pl321_loc_injective T.vars
  obtain ⟨Fk, hFk⟩ : ∃ Fk : ℕ → P[T.vars] → P[T.vars], ∀ k w,
      loc (Fk k w) = loc (MvPolynomial.C (Masullo.ADII.d k)) * T.data.power k (loc w) :=
    ⟨fun k w ↦ (pl321_exists_num T.data w k).choose,
      fun k w ↦ (pl321_exists_num T.data w k).choose_spec⟩
  -- the numerator of the zero element vanishes
  have hzero : Fk (N + 2) 0 = 0 := by
    apply hinj
    rw [hFk, map_zero, pl321_power_zero_arg T.data (Nat.succ_ne_zero _), mul_zero]
  -- additivity of the numerator modulo the cyclotomic polynomial
  have hadd : ∀ w₁ w₂ : P[T.vars], ∃ m : P[T.vars],
      Fk (N + 2) (w₁ + w₂) = Fk (N + 2) w₁ + Fk (N + 2) w₂ +
        MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) * m := by
    intro w₁ w₂
    obtain ⟨E, hE⟩ : ∃ E : ℕ → S, ∀ i, 0 < i → i < N + 2 →
        Masullo.ADII.d (N + 2) = Masullo.ADII.d i * Masullo.ADII.d (N + 2 - i) *
          (Polynomial.cyclotomic (N + 2) ℤ * E i) := by
      have hx : ∀ i : ℕ, ∃ e : S, 0 < i → i < N + 2 →
          Masullo.ADII.d (N + 2) = Masullo.ADII.d i * Masullo.ADII.d (N + 2 - i) *
            (Polynomial.cyclotomic (N + 2) ℤ * e) := by
        intro i
        by_cases hi : 0 < i ∧ i < N + 2
        · obtain ⟨c, hc, hdvd⟩ := pl321_cyclotomic_dvd_binom hi.1 hi.2
          obtain ⟨e, rfl⟩ := hdvd
          exact ⟨e, fun _ _ ↦ hc⟩
        · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hi⟩
      choose E hE using hx
      exact ⟨E, fun i h1 h2 ↦ hE i h1 h2⟩
    refine ⟨∑ i ∈ Finset.range (N + 1), MvPolynomial.C (E (i + 1)) * Fk (i + 1) w₁ *
      Fk (N + 2 - (i + 1)) w₂, ?_⟩
    apply hinj
    have key : ∀ i ∈ Finset.range (N + 1),
        loc (MvPolynomial.C (Masullo.ADII.d (N + 2))) *
            (T.data.power (i + 1) (loc w₁) * T.data.power (N + 2 - (i + 1)) (loc w₂)) =
          loc (MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ)) *
            (loc (MvPolynomial.C (E (i + 1))) * loc (Fk (i + 1) w₁) *
              loc (Fk (N + 2 - (i + 1)) w₂)) := by
      intro i hi
      have hi2 : i + 1 < N + 2 := by have := Finset.mem_range.mp hi; omega
      rw [hE (i + 1) (Nat.succ_pos i) hi2, hFk (i + 1) w₁, hFk (N + 2 - (i + 1)) w₂]
      simp only [map_mul]
      ring
    rw [hFk, map_add, pl321_power_add, Finset.mul_sum, Finset.sum_range_succ,
      Finset.sum_range_succ', Finset.sum_congr rfl key, ← Finset.mul_sum, T.data.power_zero,
      one_mul, Nat.sub_zero, Nat.sub_self, T.data.power_zero, mul_one,
      ← hFk (N + 2) w₂, ← hFk (N + 2) w₁, map_add, map_add, map_mul, map_sum]
    simp only [map_mul]
    ring
  -- the good elements form an additive subgroup
  let Gsub : AddSubgroup P[T.vars] :=
    { carrier := {w | MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) ∣
        Fk (N + 2) w - T.data.lambda.adams (N + 2) w}
      zero_mem' := by
        show MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) ∣
          Fk (N + 2) 0 - T.data.lambda.adams (N + 2) 0
        rw [hzero, map_zero, sub_zero]
        exact dvd_zero _
      add_mem' := by
        intro w₁ w₂ h₁ h₂
        replace h₁ : MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) ∣
          Fk (N + 2) w₁ - T.data.lambda.adams (N + 2) w₁ := h₁
        replace h₂ : MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) ∣
          Fk (N + 2) w₂ - T.data.lambda.adams (N + 2) w₂ := h₂
        obtain ⟨m, hm⟩ := hadd w₁ w₂
        show MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) ∣
          Fk (N + 2) (w₁ + w₂) - T.data.lambda.adams (N + 2) (w₁ + w₂)
        rw [hm, map_add,
          show Fk (N + 2) w₁ + Fk (N + 2) w₂ +
              MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) * m -
              (T.data.lambda.adams (N + 2) w₁ + T.data.lambda.adams (N + 2) w₂) =
            (Fk (N + 2) w₁ - T.data.lambda.adams (N + 2) w₁) +
              (Fk (N + 2) w₂ - T.data.lambda.adams (N + 2) w₂) +
              MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) * m from by ring]
        exact dvd_add (dvd_add h₁ h₂) (Dvd.intro _ rfl)
      neg_mem' := by
        intro w hw
        replace hw : MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) ∣
          Fk (N + 2) w - T.data.lambda.adams (N + 2) w := hw
        obtain ⟨m, hm⟩ := hadd w (-w)
        rw [add_neg_cancel, hzero] at hm
        show MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) ∣
          Fk (N + 2) (-w) - T.data.lambda.adams (N + 2) (-w)
        rw [show Fk (N + 2) (-w) = -Fk (N + 2) w -
            MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) * m from by linear_combination -hm,
          map_neg,
          show -Fk (N + 2) w - MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) * m -
              -T.data.lambda.adams (N + 2) w =
            -(Fk (N + 2) w - T.data.lambda.adams (N + 2) w) -
              MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) * m from by ring]
        exact dvd_sub (dvd_neg.mpr hw) (Dvd.intro _ rfl) }
  -- line elements are good
  have hlinegood : ∀ l : P[T.vars], T.data.lambda.IsLine l → l ∈ Gsub := by
    intro l hl
    have h1 : Fk (N + 2) l = l ^ (N + 2) :=
      hinj (by rw [hFk]; exact (pl321_num_line T.data hl (N + 2)).symm)
    show MvPolynomial.C (Polynomial.cyclotomic (N + 2) ℤ) ∣
      Fk (N + 2) l - T.data.lambda.adams (N + 2) l
    rw [h1, hl.adams_eq_pow (Nat.succ_ne_zero _), sub_self]
    exact dvd_zero _
  -- every monomial is a line, hence good; conclude by additivity
  have hmono : ∀ (u : Fin T.vars →₀ ℕ) (a : S), MvPolynomial.monomial u a ∈ Gsub := by
    intro u a
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact Gsub.add_mem hp hq
    | monomial k z =>
      have hz : MvPolynomial.monomial u (Polynomial.monomial k z) =
          z • MvPolynomial.monomial u ((Polynomial.X : S) ^ k) := by
        rw [← map_zsmul (MvPolynomial.monomial u)]
        congr 1
        rw [zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.C_mul_X_pow_eq_monomial]
        norm_cast
      rw [hz]
      refine AddSubgroup.zsmul_mem _ (hlinegood _ ?_) z
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
      refine pl321_isLine_mul T.data.special ?_ ?_
      · rw [map_pow]
        exact pl321_isLine_pow T.data.special T.data.isLine_q k
      · exact pl321_isLine_prod T.data.special _ _
          fun j _ ↦ pl321_isLine_pow T.data.special (T.toric j) _
  have hv : v ∈ Gsub := by
    induction v using MvPolynomial.induction_on' with
    | monomial u a => exact hmono u a
    | add p q hp hq => exact Gsub.add_mem hp hq
  exact ⟨Fk (N + 2) v, hFk (N + 2) v, hv⟩


section Divisions
open MvPolynomial
open scoped Pointwise
local notation "A" => P[T.vars]
local notation "M" => T.data.completedModule
local notation "φ" n => Polynomial.cyclotomic n ℤ

private theorem div_mul {B : Type*} [AddCommGroup B] [Module S B] [Module.Flat S B]
    {p q : S} (hpq : IsRelPrime p q) {b : B} (hp : ∃ u, p • u = b) (hq : ∃ v, q • v = b) :
    ∃ w, (p * q) • w = b := by
  obtain ⟨u, rfl⟩ := hp
  obtain ⟨v, hv⟩ := hq
  obtain ⟨k, a, y, hxy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := ![p, -q]) (x := ![u, v]) (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, hv, add_neg_cancel])
  have hj (j : Fin k) : q ∣ a 0 j := by
    have h := ha j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul,
      ← sub_eq_add_neg, sub_eq_zero] at h
    exact hpq.symm.dvd_of_dvd_mul_left ⟨_, h⟩
  choose t ht using hj
  refine ⟨∑ j, t j • y j, ?_⟩
  rw [mul_smul, show u = ![u, v] 0 from rfl, hxy 0]
  apply congrArg (p • ·)
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ht j, mul_smul]

private theorem div_prod {B : Type*} [AddCommGroup B] [Module S B] [Module.Flat S B]
    (s : Finset ℕ) (b : B) (hs : ∀ n ∈ s, 1 < n)
    (hb : ∀ n ∈ s, ∃ u : B, (φ n) • u = b) :
    ∃ w : B, (∏ n ∈ s, φ n) • w = b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by rw [Finset.prod_empty, one_smul]⟩
  | @insert n s hn ih =>
    rw [Finset.forall_mem_insert] at hs hb
    rw [Finset.prod_insert hn]
    refine div_mul (IsRelPrime.prod_right fun j hj ↦ ?_) hb.1 (ih hs.2 hb.2)
    have hj' := hs.2 j hj
    rcases lt_or_gt_of_ne (show n ≠ j from fun e ↦ hn (e.symm ▸ hj)) with hlt | hlt
    · exact ((Polynomial.cyclotomic.irreducible (by omega : 0 < j)).isRelPrime_iff_not_dvd.mpr
        (fun h ↦ pl321_not_dvd_qInt (by omega) hlt (h.trans (pl321_cyclotomic_dvd_qInt hs.1)))).symm
    · exact (Polynomial.cyclotomic.irreducible (by omega : 0 < n)).isRelPrime_iff_not_dvd.mpr
        (fun h ↦ pl321_not_dvd_qInt (by omega) hlt (h.trans (pl321_cyclotomic_dvd_qInt hj')))

private theorem div_q {B : Type*} [AddCommGroup B] [Module S B] [Module.Flat S B]
    (n : ℕ+) (b : B) (hb : ∀ j : ℕ, 1 < j → j ∣ (n : ℕ) → ∃ u : B, (φ j) • u = b) :
    ∃! w : B, qInt n • w = b := by
  have hn := n.pos
  have hq : qInt n ≠ 0 := by
    intro he
    have h0 := qInt_eval_one n
    rw [he, Polynomial.eval_zero] at h0
    omega
  have hdiv (j : ℕ) (hj : j ∈ n.val.divisors.erase 1) : 1 < j ∧ j ∣ n.val := by
    obtain ⟨hne, h⟩ := Finset.mem_erase.mp hj
    obtain ⟨hd, -⟩ := Nat.mem_divisors.mp h
    have := Nat.pos_of_dvd_of_pos hd hn
    exact ⟨by omega, hd⟩
  obtain ⟨w, hw⟩ := div_prod (n.val.divisors.erase 1) b (fun j hj ↦ (hdiv j hj).1)
    (fun j hj ↦ hb j (hdiv j hj).1 (hdiv j hj).2)
  rw [Polynomial.prod_cyclotomic_eq_geom_sum hn, ← ADII.qInt_eq_sum] at hw
  have reg : IsSMulRegular B (qInt n) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero hq)
  exact ⟨w, hw, fun z hz ↦ reg (hz.trans hw.symm)⟩

private def divIdeal (p : S) : Ideal A :=
  (p • (⊤ : Submodule A M)).comap
    (T.data.toCompleted.comp (LinearMap.id.smulRight (T.data.generator (fun _ ↦ 0))))

private theorem div_mem (p : S) (a : A) :
    a ∈ divIdeal T p ↔ ∃ u : M, p • u = T.coeff a := by
  refine (Submodule.mem_smul_pointwise_iff_exists (T.coeff a) p (⊤ : Submodule A M)).trans ?_
  simp only [Submodule.mem_top, true_and]

private theorem div_scalar (p : S) : C p ∈ divIdeal T p := by
  refine (div_mem T _ _).mpr ⟨T.data.toCompleted (T.data.generator (fun _ ↦ 0)), ?_⟩
  rw [PolynomialPresentation.coeff, map_smul, ← algebraMap_smul A p, MvPolynomial.algebraMap_eq]

private theorem div_equation {n : ℕ} (hn : 1 < n) (i : Fin T.data.arity) :
    T.data.lambda.adams n (T.data.equation i) ∈ divIdeal T (φ n) := by
  let loc := algebraMap A (Localization (scalarDenoms A))
  obtain ⟨z, hz, u, hu⟩ := cyclotomic T.toPolynomialPresentation n hn (T.data.equation i)
  have hv : z ∈ divIdeal T (φ n) := by
    obtain ⟨c, hc⟩ := (pl321_cyclotomic_dvd_qInt hn).trans (pl321_qInt_dvd_d (by omega))
    let ν := Function.update (fun _ : Fin T.data.arity ↦ 0) i n
    refine (div_mem T _ _).mpr ⟨T.data.toCompleted ((C c : A) • T.data.generator ν), ?_⟩
    rw [← algebraMap_smul A (φ n), MvPolynomial.algebraMap_eq, PolynomialPresentation.coeff,
      ← map_smul, smul_smul, ← map_mul, ← hc]
    apply congrArg T.data.toCompleted
    apply Subtype.ext
    have e : T.data.mixed ν = T.data.power n (loc (T.data.equation i)) := by
      dsimp only [ν]
      rw [pl349_mixed_update T.data (fun _ ↦ 0) i n]
      simp only [T.data.power_zero, Finset.prod_const_one, mul_one, loc]
    simp only [Submodule.coe_smul, Algebra.smul_def, Presentation.generator, e,
      T.data.mixed_zero, mul_one]
    exact hz.symm
  have hw : z - T.data.lambda.adams n (T.data.equation i) ∈ divIdeal T (φ n) :=
    hu.symm ▸ Ideal.mul_mem_right _ _ (div_scalar T _)
  simpa only [sub_sub_cancel] using sub_mem hv hw

private theorem div_adams {n : ℕ} (hn : 1 < n) (p : A) (hp : p ∈ RingHom.ker T.data.ε.toRingHom) :
    T.data.lambda.adams n p ∈ divIdeal T (φ n) := by
  rw [← T.data.generates] at hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [T.data.special.adams_mul]
  exact Ideal.mul_mem_left _ _ (div_equation T hn i)

private def numerator (x y : A) (n : ℕ) :=
  ∏ k ∈ Finset.range n, (y - C (Polynomial.X ^ k) * x)

private theorem div_B {n : ℕ} (hn : 1 < n) (i j : Fin T.vars)
    (he : T.data.ε (X i) = T.data.ε (X j)) :
    numerator T (X i) (X j) n ∈ divIdeal T (φ n) := by
  have hp : X j - X i ∈ RingHom.ker T.data.ε.toRingHom :=
    RingHom.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr he.symm)
  obtain ⟨z, hz, u, hu⟩ := cyclotomic T.toPolynomialPresentation n hn (X j - X i)
  have hze : numerator T (X i) (X j) n = z := by
    apply pl321_loc_injective T.vars
    rw [hz, numerator, map_prod]
    simpa only [MvPolynomial.algebraMap_eq, map_pow] using
      (T.data.power_sub_lines (X i) (X j) (T.toric i) (T.toric j) n).symm
  rw [hze, ← sub_add_cancel z (T.data.lambda.adams n (X j - X i)), hu]
  exact add_mem (Ideal.mul_mem_right _ _ (div_scalar T _)) (div_adams T hn _ hp)

private theorem exact_divisions (i j : Fin T.vars) (he : T.data.ε (X i) = T.data.ε (X j)) :
    (∀ n : ℕ+, ∃! u : M, qInt n • u = T.coeff (X j ^ n.val - X i ^ n.val)) ∧
    (∀ n : ℕ+, ∃! w : M, qInt n • w = T.coeff (numerator T (X i) (X j) n)) := by
  have : Module.Flat S M := T.data.completed_flat T.regular
  constructor
  · intro n
    apply div_q (B := M) n
    intro k hk hd
    apply (div_mem T (φ k) _).mp
    have hp : X j - X i ∈ RingHom.ker T.data.ε.toRingHom :=
      RingHom.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr he.symm)
    have hv := div_adams T hk _ hp
    have hk0 : k ≠ 0 := by omega
    rw [map_sub, (T.toric j).adams_eq_pow hk0, (T.toric i).adams_eq_pow hk0] at hv
    obtain ⟨a, ha⟩ := hd
    rw [ha, pow_mul, pow_mul]
    exact Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) hv
  · intro n
    apply div_q (B := M) n
    intro k hk hd
    apply (div_mem T (φ k) _).mp
    have hprod : numerator T (X i) (X j) k ∣ numerator T (X i) (X j) n :=
      Finset.prod_dvd_prod_of_subset _ _ (fun a ↦ (X j : A) - C (Polynomial.X ^ a) * X i)
        (Finset.range_mono (Nat.le_of_dvd n.pos hd))
    exact Ideal.mem_of_dvd _ hprod (div_B T hk i j he)

private theorem swap_factor_mem (i j : Fin T.vars) (he : T.data.ε (X i) = T.data.ε (X j))
    (a : ℕ) : X j - C (Polynomial.X ^ a) * X i ∈ T.ordinaryIdeal := by
  have hd : h ∣ (Polynomial.X : S) ^ a - 1 := by
    simpa only [h, one_pow] using sub_dvd_pow_sub_pow (Polynomial.X : S) 1 a
  have hc : C (Polynomial.X ^ a) - 1 ∈ hIdeal A := by
    rw [hIdeal, Ideal.mem_span_singleton, MvPolynomial.algebraMap_eq, ← map_one (C : S →+* A),
      ← map_sub]
    exact map_dvd _ hd
  have hx : X j - X i ∈ RingHom.ker T.data.ε.toRingHom :=
    RingHom.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr he.symm)
  rw [show (X j - C (Polynomial.X ^ a) * X i : A) =
      X j - X i - (C (Polynomial.X ^ a) - 1) * X i by ring]
  exact sub_mem (Ideal.mem_sup_right hx) (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ hc))

private theorem swap_product_mem (i j : Fin T.vars) (he : T.data.ε (X i) = T.data.ε (X j))
    (n : ℕ) : numerator T (X i) (X j) n ∈ T.ordinaryIdeal ^ n := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    rw [numerator, Finset.prod_range_succ, pow_succ]
    exact Ideal.mul_mem_mul ih (swap_factor_mem T i j he n)

end Divisions

/-- Paper: Complete Lemma A.3.4.13, p. 492. Exact divisions by [n]q for two variables of equal
augmentation. The successive product quotients eventually vanish at each finite precision. -/
theorem permutation_coefficients (i j : Fin T.vars) (_hne : i ≠ j)
    (_heq : T.data.ε (MvPolynomial.X i) = T.data.ε (MvPolynomial.X j)) :
    let x : P[T.vars] := MvPolynomial.X i
    let y : P[T.vars] := MvPolynomial.X j
    let B := fun n ↦ ∏ k ∈ Finset.range n, (y - MvPolynomial.C (Polynomial.X ^ k) * x)
    (∀ n : ℕ+, ∃! u : T.data.completedModule, (qInt n) • u = T.coeff (y^(n : ℕ) - x^(n : ℕ))) ∧
    (∀ n : ℕ+, ∃! w : T.data.completedModule, (qInt n) • w = T.coeff (B n)) ∧
    ∀ k, ∃ n₀, ∀ n : ℕ+, n₀ ≤ (n : ℕ) → ∀ w : T.data.completedModule,
      (qInt n) • w = T.coeff (B n) → w.val k = 0 := by
  intro x y B
  obtain ⟨hu, hw⟩ := exact_divisions T i j _heq
  refine ⟨hu, hw, fun k ↦ ?_⟩
  have : Module.Flat S T.data.completedModule := T.data.completed_flat T.regular
  obtain ⟨b, hb⟩ := coefficient_limit T.data k
  exact ⟨b, fun n hn w he ↦ hb n.val n.pos hn (B n) (swap_product_mem T i j _heq n)
    (T.data.generator (fun _ ↦ 0)) w he⟩

/-- Paper: Complete (A.3.4.25), p. 492, and (A.3.4.30), p. 493. The divided difference
`U_{n+1} = (y^{n+1} − x^{n+1})/[n+1]_q` of two variables `x = X_i`, `y = X_j` with the same
augmentation, as an element of the completed module. -/
def dividedDifference (i j : Fin T.vars) (hne : i ≠ j)
    (heq : T.data.ε (MvPolynomial.X i) = T.data.ε (MvPolynomial.X j)) (n : ℕ) : T.data.completedModule :=
  ((T.permutation_coefficients i j hne heq).1 n.succPNat).exists.choose

/-- Paper: Complete (A.3.4.25), p. 492. The defining equation `[n+1]_q U_{n+1} = y^{n+1} − x^{n+1}`. -/
theorem dividedDifference_spec (i j : Fin T.vars) (hne : i ≠ j)
    (heq : T.data.ε (MvPolynomial.X i) = T.data.ε (MvPolynomial.X j)) (n : ℕ) :
    qInt (n + 1) • T.dividedDifference i j hne heq n =
      T.coeff (MvPolynomial.X j ^ (n + 1) - MvPolynomial.X i ^ (n + 1)) :=
  ((T.permutation_coefficients i j hne heq).1 n.succPNat).exists.choose_spec

/-- Paper: Complete Proposition A.3.4.14, p. 493. A lift of the identity which exchanges two variables
forces them to have the same augmentation. -/
theorem aug_eq_of_swap (l : ParameterLift P₁ P₁ (AlgHom.id S R)) {i j : Fin T.vars}
    (hs : ∀ k, l.vars k = Equiv.swap i j k) :
    T.data.ε (MvPolynomial.X i) = T.data.ε (MvPolynomial.X j) := by
  have h1 := AlgHom.congr_fun l.over (MvPolynomial.X i)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, hs, Equiv.swap_apply_left] at h1
  exact h1.symm

/-- Paper: Complete (A.3.4.30)–(A.3.4.32), p. 493. The formula for the homotopy `D` of the transposition of
`x = X_i` and `y = X_j`, on the polynomial monomial forms. Let `dX_v` be a product of differentials
of variables other than `x, y`, let `X^m = M·x^a·y^b` with `M` a monomial in the other variables,
and let `U_n = (yⁿ − xⁿ)/[n]_q`. Expanding
`D(α ⊗ η) = B(α) E_x(η) − (−1)^{|α|} E_x(α) B(η)` with `B(tⁿ⁻¹dt) = U_n` and the product
`(a dX_I)(b dX_J) = a σ_I(b) dX_I ∧ dX_J` gives
* `D(X^m dX_v) = 0`;
* `D(X^m dx ∧ dX_v) = M x^b U_{a+1} dX_v`;
* `D(X^m dy ∧ dX_v) = −M x^a U_{b+1} dX_v`;
* `D(X^m dx ∧ dy ∧ dX_v) = M (x^b U_{a+1} + x^a σ_x(U_{b+1})) dx ∧ dX_v`, where `σ_x = 1 + h x ∇_x`.

These are all the monomial forms up to sign. -/
@[expose] def IsTranspositionFormula (i j : Fin T.vars) (hne : i ≠ j)
    (heq : T.data.ε (MvPolynomial.X i) = T.data.ε (MvPolynomial.X j))
    {f : T.ordinaryComplex ⟶ T.complex} (D : Homotopy f T.k) : Prop :=
  let V := T.dividedDifference i j hne heq
  let x : P[T.vars] := MvPolynomial.X i
  let ι := algebraMap P[T.vars] (AdicCompletion T.ordinaryIdeal P[T.vars])
  ∀ m : Fin T.vars →₀ ℕ,
    let Xm := ι (MvPolynomial.monomial m 1)
    let M : P[T.vars] := MvPolynomial.monomial ((m.erase i).erase j) 1
    ∀ (r : ℕ),
      (∀ v : Fin (r + 1) → Fin T.vars, (∀ s, v s ≠ i ∧ v s ≠ j) →
        D.hom (r + 1) r (wedgeForm v Xm) = 0) ∧
      ∀ v : Fin r → Fin T.vars, (∀ s, v s ≠ i ∧ v s ≠ j) →
        D.hom (r + 1) r (wedgeForm (Fin.cons i v) Xm) = wedgeForm v ((M * x ^ m j) • V (m i)) ∧
        D.hom (r + 1) r (wedgeForm (Fin.cons j v) Xm) = -wedgeForm v ((M * x ^ m i) • V (m j)) ∧
        D.hom (r + 2) (r + 1) (wedgeForm (Fin.cons i (Fin.cons j v)) Xm) =
          wedgeForm (Fin.cons i v) (M • (x ^ m j • V (m i) +
            x ^ m i • (V (m j) + (MvPolynomial.C h * x) • T.partialOp i (V (m j)))))

section TranspositionUniqueness
variable {f₀ : T.ordinaryComplex ⟶ T.complex}
    {i j : Fin T.vars}
local notation "P" => P[T.vars]
local notation "H" => AdicCompletion T.ordinaryIdeal P
local notation "ι" => algebraMap P H

private theorem swap_monomial {D E : Homotopy f₀ T.k}
    {hne : i ≠ j} {he : T.data.ε (MvPolynomial.X i) = T.data.ε (MvPolynomial.X j)}
    (hD : T.IsTranspositionFormula i j hne he D)
    (hE : T.IsTranspositionFormula i j hne he E)
    (μ : Fin T.vars →₀ ℕ) (r : ℕ) (v : Fin (r+1) → Fin T.vars) (hv : Function.Injective v) :
    D.hom (r+1) r (wedgeForm v (ι (MvPolynomial.monomial μ 1))) =
      E.hom (r+1) r (wedgeForm v (ι (MvPolynomial.monomial μ 1))) := by
  let z := ι (MvPolynomial.monomial μ 1)
  refine Transposition.wedge_cases i j (fun w ↦ D.hom (r+1) r (wedgeForm w z) =
    E.hom (r+1) r (wedgeForm w z)) ?_ ?_ ?_ ?_ ?_ v hv
  · intro w σ hw
    have hw' : wedgeForm w z = (Equiv.Perm.sign σ.symm : S) • wedgeForm (w ∘ σ) z := by
      have hperm := Transposition.form_perm (w ∘ σ) σ.symm z
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at hperm
      exact hperm
    rw [hw']
    let c : S := Equiv.Perm.sign σ.symm
    exact ((D.hom (r+1) r).hom.map_smul c (wedgeForm (w ∘ σ) z)).trans
      ((congrArg (fun x : T.complex.X r ↦ c • x) hw).trans
        ((E.hom (r+1) r).hom.map_smul c (wedgeForm (w ∘ σ) z)).symm)
  · exact fun w hw ↦ ((hD μ r).1 w hw).trans ((hE μ r).1 w hw).symm
  · exact fun w hw ↦ ((hD μ r).2 w hw).1.trans ((hE μ r).2 w hw).1.symm
  · exact fun w hw ↦ ((hD μ r).2 w hw).2.1.trans ((hE μ r).2 w hw).2.1.symm
  · intro b hb w hw
    subst r
    exact ((hD μ b).2 w hw).2.2.trans ((hE μ b).2 w hw).2.2.symm

private theorem swap_polynomial {D E : Homotopy f₀ T.k}
    {hne : i ≠ j} {he : T.data.ε (MvPolynomial.X i) = T.data.ε (MvPolynomial.X j)}
    (hD : T.IsTranspositionFormula i j hne he D)
    (hE : T.IsTranspositionFormula i j hne he E)
    (r : ℕ) (J : Fin (r+1) ↪o Fin T.vars) (p : P) :
    D.hom (r+1) r (wedgeForm J (ι p)) = E.hom (r+1) r (wedgeForm J (ι p)) := by
  let a : P →ₗ[S] H := (Algebra.linearMap P H).restrictScalars S
  let W : H →ₗ[S] ((Fin (r+1) ↪o Fin T.vars) → H) :=
    LinearMap.pi fun K ↦ (Matrix.of fun s t : Fin (r+1) ↦
      if K s = J t then (1 : S) else 0).det • LinearMap.id
  let F := (D.hom (r+1) r).hom ∘ₗ W ∘ₗ a
  let G := (E.hom (r+1) r).hom ∘ₗ W ∘ₗ a
  suffices F p = G p from this
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial μ c =>
    have hc : MvPolynomial.monomial μ c = c • MvPolynomial.monomial μ 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul]
    exact congrArg (c • ·) (swap_monomial T hD hE μ r J J.injective)

private def swap_cont (D : Homotopy f₀ T.k) : Prop :=
  ∀ a b n, ∃ r, ∀ x : T.ordinaryComplex.X a,
    (∀ I, (x I).val r = 0) → ∀ J, (D.hom a b x J).val n = 0

/-- Approximate at the larger of the two precisions controlling this output projection. -/
private theorem swap_basis {D E : Homotopy f₀ T.k}
    {hne : i ≠ j} {he : T.data.ε (MvPolynomial.X i) = T.data.ε (MvPolynomial.X j)}
    (hD : T.IsTranspositionFormula i j hne he D) (cD : swap_cont T D)
    (hE : T.IsTranspositionFormula i j hne he E) (cE : swap_cont T E)
    (r : ℕ) (J : Fin (r+1) ↪o Fin T.vars) (x : H) :
    D.hom (r+1) r (wedgeForm J x) = E.hom (r+1) r (wedgeForm J x) := by
  funext K
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨s, hs⟩ := cD (r+1) r n
  obtain ⟨t, ht⟩ := cE (r+1) r n
  obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (x.val (max s t))
  have hz : (x - ι p).val (max s t) = 0 := by
    rw [← AdicCompletion.eval_apply, map_sub, AdicCompletion.eval_apply, AdicCompletion.eval_apply,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.of_apply,
      Submodule.mkQ_apply, hp, sub_self]
  have hall (I : Fin (r+1) ↪o Fin T.vars) :
      ((wedgeForm J x - wedgeForm J (ι p)) I).val (max s t) = 0 := by
    rw [Pi.sub_apply, wedgeForm_apply, wedgeForm_apply, ← smul_sub,
      AdicCompletion.val_smul_apply, hz, smul_zero]
  have hd := hs _ (fun I ↦ adic_val_eq_zero_of_le _ (le_max_left s t) (hall I)) K
  have he' := ht _ (fun I ↦ adic_val_eq_zero_of_le _ (le_max_right s t) (hall I)) K
  have hsub (F : T.ordinaryComplex.X (r+1) ⟶ T.complex.X r)
      (u v : T.ordinaryComplex.X (r+1)) (h : (F (u - v) K).val n = 0) :
      (F u K).val n = (F v K).val n := by
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  have d1 := hsub (D.hom (r+1) r) (wedgeForm J x) (wedgeForm J (ι p)) hd
  have e1 := hsub (E.hom (r+1) r) (wedgeForm J x) (wedgeForm J (ι p)) he'
  rw [d1, e1, swap_polynomial T hD hE]

private theorem swap_unique {D E : Homotopy f₀ T.k}
    {hne : i ≠ j} {he : T.data.ε (MvPolynomial.X i) = T.data.ε (MvPolynomial.X j)}
    (hD : T.IsTranspositionFormula i j hne he D) (cD : swap_cont T D)
    (hE : T.IsTranspositionFormula i j hne he E) (cE : swap_cont T E) : D = E := by
  apply Homotopy.ext
  funext a b
  by_cases hab : b+1 = a
  · subst a
    refine ModuleCat.hom_ext ?_
    have h : ∀ F G : ((Fin (b+1) ↪o Fin T.vars) → H) →ₗ[S] T.complex.X b,
        (∀ (J : Fin (b+1) ↪o Fin T.vars) x, F (wedgeForm J x) = G (wedgeForm J x)) → F = G := by
      intro F G h
      refine LinearMap.pi_ext fun J x ↦ ?_
      have hx : Pi.single J x = wedgeForm J x := by
        rw [wedgeForm_orderEmb]
        funext K
        rw [Pi.single_apply]
      rw [hx, h]
    exact h _ _ (swap_basis T hD cD hE cE b)
  exact (D.zero a b hab).trans (E.zero a b hab).symm

end TranspositionUniqueness

section TranspositionConstruction
open MvPolynomial
local notation "A" => P[T.vars]
local notation "H" => AdicCompletion T.ordinaryIdeal A
local notation "ι" => algebraMap A H
local notation "M" => T.data.completedModule
local notation "I" => T.ordinaryIdeal
local notation "Q" n => T.data.mixedSpan ⧸ T.data.level (n+1) (n+1)

private theorem swap_proj_kill (n : ℕ) : ∃ r, I ^ r • (⊤ : Submodule A (Q n)) = ⊥ := by
  obtain ⟨r, hr⟩ := pl349_exists_pow_colon T.data (n+1) (n+1)
  refine ⟨r, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  refine Submodule.smul_induction_on hx (fun p hp y _ ↦ ?_) (fun y z hy hz ↦ add_mem hy hz)
  obtain ⟨v, rfl⟩ := (T.data.level (n+1) (n+1)).mkQ_surjective y
  rw [Submodule.mem_bot, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_colon.mp (hr hp) v (Set.mem_univ _)

private def swap_divisions (i j : Fin T.vars) (hne : i ≠ j)
    (he : T.data.ε (X i) = T.data.ε (X j)) : Transposition.Divisions T i j where
  ne := hne
  aug := he
  value := T.dividedDifference i j hne he
  spec := T.dividedDifference_spec i j hne he
  unique := (T.permutation_coefficients i j hne he).1
  cutoff := (T.permutation_coefficients i j hne he).2.2
  factor := swap_factor_mem T i j he
  nil := swap_proj_kill T
  rename := fun k p ↦ jackson_rename (Equiv.swap i j).toEmbedding k p

private theorem swap_lift_form (l : ParameterLift P₁ P₁ (AlgHom.id S R)) (i j : Fin T.vars)
    (hs : ∀ k, l.vars k = Equiv.swap i j k) (r : ℕ) (K : Fin r ↪o Fin T.vars) (x : H) :
    (l.map ≫ T.k).f r (wedgeForm K x) =
      wedgeForm (Equiv.swap i j ∘ K) (T.coeffMap (l.ordinaryMap x)) := by
  funext J
  refine (T.ordinary_maps_spec.2.2 r (l.map.f r (wedgeForm K x)) J).trans ?_
  rw [wedgeForm_orderEmb]
  refine (congrArg T.coeffMap (l.map_apply r K J x)).trans ?_
  rw [LinearMap.map_smul_of_tower, wedgeForm_apply]
  simp only [Function.comp_apply, hs]

private theorem swap_k_form (r : ℕ) (K : Fin r ↪o Fin T.vars) (x : H) :
    T.k.f r (wedgeForm K x) = wedgeForm K (T.coeffMap x) := by
  funext J
  refine (T.ordinary_maps_spec.2.2 r (wedgeForm K x) J).trans ?_
  rw [wedgeForm_apply, wedgeForm_apply, LinearMap.map_smul_of_tower]

private theorem swap_exists (l : ParameterLift P₁ P₁ (AlgHom.id S R))
    (i j : Fin T.vars) (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) :
    ∃ D : Homotopy (l.map ≫ T.k) T.k,
      T.IsTranspositionFormula i j hne (T.aug_eq_of_swap l hs) D ∧ swap_cont T D := by
  let g₀ := T.coeffMap.restrictScalars S
  let f₀ := g₀.comp l.ordinaryMap.toLinearMap
  have hf (p : A) : f₀ (ι p) = T.coeff (MvPolynomial.rename (Equiv.swap i j) p) := by
    have he : (l.vars : Fin T.vars → Fin T.vars) = Equiv.swap i j := funext hs
    exact (congrArg T.coeffMap (l.ordinaryMap_algebraMap p)).trans
      ((T.ordinary_maps_spec.1 _).trans (by rw [he]))
  have cf (n : ℕ) : ∃ r, ∀ x : H, x.val r = 0 → (f₀ x).val n = 0 := by
    obtain ⟨r, hr⟩ := pl349_coeffMap_cont P₁ n
    exact ⟨r, fun x hx ↦ hr (l.ordinaryMap x) (mapₐ_cont _ l.ideal_le r x hx)⟩
  obtain ⟨L, B, W, hLBW, hmono, hc⟩ := Transposition.exists_integrals T i j
    (swap_divisions T i j hne (T.aug_eq_of_swap l hs)) f₀ g₀ hf T.ordinary_maps_spec.1 cf
    (pl349_coeffMap_cont P₁)
  obtain ⟨D, hD, cD⟩ := Transposition.exists_homotopy hne hLBW (l.map ≫ T.k) T.k
    (swap_lift_form T l i j hs) (swap_k_form T)
  refine ⟨D, ?_, fun a b n ↦ ?_⟩
  · intro μ _ _ r
    obtain ⟨hL, hB, hW⟩ := hmono μ
    have hr := hD (ι (monomial μ 1)) r
    rw [hL, hB, hW] at hr
    exact hr
  · obtain ⟨r, hr⟩ := hc n
    let π : M →ₗ[A] Q n := (LinearMap.proj n).comp T.data.completedModule.subtype
    exact ⟨r, cD (LinearMap.ker ((AdicCompletion.eval I A r).restrictScalars S))
      (LinearMap.ker (π.restrictScalars S)) hr a b⟩

end TranspositionConstruction

/-- Paper: Complete Proposition A.3.4.14, p. 493. For the transposition of two variables with the same
augmentation there is exactly one continuous homotopy from `k J(β̂)` to `k` given on polynomial
forms by the printed formula (`IsTranspositionFormula`). Uniqueness holds because the polynomial forms
are dense in the ordinary completion and the target is separated. -/
theorem existsUnique_transpositionHomotopy (l : ParameterLift P₁ P₁ (AlgHom.id S R))
    (i j : Fin T.vars) (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) :
    ∃! D : Homotopy (l.map ≫ T.k) T.k,
      T.IsTranspositionFormula i j hne (T.aug_eq_of_swap l hs) D ∧
      ∀ a b n, ∃ r, ∀ x : T.ordinaryComplex.X a,
        (∀ I, (x I).val r = 0) → ∀ J, (D.hom a b x J).val n = 0 := by
  obtain ⟨D, hD, cD⟩ := swap_exists T l i j hne hs
  exact ⟨D, ⟨hD, cD⟩, fun E hE ↦ swap_unique T hE.1 hE.2 hD cD⟩

/-- Paper: Complete Proposition A.3.4.14, p. 493, and Definition A.3.6.3, p. 502. The homotopy `D` of the
transposition of two variables with the same image in `R`: the one constructed in the proof of
Proposition A.3.4.14, fixed once and used in Lemmas A.3.6.4, A.3.6.6 and A.3.6.8. -/
def transpositionHomotopy (l : ParameterLift P₁ P₁ (AlgHom.id S R))
    (i j : Fin T.vars) (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) :
    Homotopy (l.map ≫ T.k) T.k :=
  (T.existsUnique_transpositionHomotopy l i j hne hs).exists.choose

/-- Paper: Complete Proposition A.3.4.14, p. 493. The homotopy `D` satisfies the printed formula on
polynomial forms and is continuous. -/
theorem transpositionHomotopy_spec (l : ParameterLift P₁ P₁ (AlgHom.id S R))
    (i j : Fin T.vars) (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) :
    T.IsTranspositionFormula i j hne (T.aug_eq_of_swap l hs) (T.transpositionHomotopy l i j hne hs) ∧
      ∀ a b n, ∃ r, ∀ x : T.ordinaryComplex.X a,
        (∀ I, (x I).val r = 0) →
          ∀ J, ((T.transpositionHomotopy l i j hne hs).hom a b x J).val n = 0 :=
  (T.existsUnique_transpositionHomotopy l i j hne hs).exists.choose_spec

section PermutationHomotopy

/-- Substitution and the finite wedge expansion preserve ordinary precision. -/
private theorem pl342_map_precision (l : ParameterLift P₁ P₁ (AlgHom.id S R))
    (i r : ℕ) (x : T.ordinaryComplex.X i) (hx : ∀ I, (x I).val r = 0)
    (J : Fin i ↪o Fin T.vars) : (l.map.f i x J).val r = 0 := by
  rw [ParameterLift.map_f_apply, ← AdicCompletion.eval_apply, map_sum]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  have hI : (l.ordinaryMap (x I)).val r = 0 := mapₐ_cont _ l.ideal_le r _ (hx I)
  rw [← IsScalarTower.algebraMap_smul P[T.vars] (wedgeDet J (l.vars ∘ I)),
    map_smul, AdicCompletion.eval_apply, hI, smul_zero]

private def pl342_continuous (f : T.ordinaryComplex ⟶ T.ordinaryComplex) : Prop :=
  ∃ H : Homotopy (f ≫ T.k) T.k, ∀ i j n, ∃ r, ∀ x : T.ordinaryComplex.X i,
    (∀ I, (x I).val r = 0) → ∀ J, (H.hom i j x J).val n = 0

private theorem pl342_comp (l s : ParameterLift P₁ P₁ (AlgHom.id S R))
    (hl : pl342_continuous T l.map) (hs : pl342_continuous T s.map) :
    pl342_continuous T (l.map ≫ s.map) := by
  obtain ⟨H, hH⟩ := hl
  obtain ⟨K, hK⟩ := hs
  rw [pl342_continuous, Category.assoc]
  refine ⟨(K.compLeft l.map).trans H, fun i j n ↦ ?_⟩
  obtain ⟨a, ha⟩ := hH i j n
  obtain ⟨b, hb⟩ := hK i j n
  refine ⟨max a b, fun x hx J ↦ ?_⟩
  have h₁ := ha x (fun I ↦ adic_val_eq_zero_of_le _ (le_max_left a b) (hx I)) J
  have h₂ := hb (l.map.f i x) (pl342_map_precision T l i b x
    (fun I ↦ adic_val_eq_zero_of_le _ (le_max_right a b) (hx I))) J
  rw [Homotopy.trans_hom, Homotopy.compLeft_hom]
  exact (congrArg₂ (· + ·) h₂ h₁).trans (zero_add _)

/-- Swapping a variable with its image preserves the augmentation. -/
private theorem pl342_swap (l : ParameterLift P₁ P₁ (AlgHom.id S R)) (i : Fin T.vars) :
    ∃ s : ParameterLift P₁ P₁ (AlgHom.id S R), ∀ t, s.vars t = Equiv.swap i (l.vars i) t := by
  have he := AlgHom.congr_fun l.over (MvPolynomial.X i)
  rw [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.id_comp] at he
  refine ⟨⟨(Equiv.swap i (l.vars i)).toEmbedding, ?_⟩, fun _ ↦ rfl⟩
  refine MvPolynomial.algHom_ext fun t ↦ ?_
  rw [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.id_comp, Equiv.toEmbedding_apply]
  by_cases ht : t = i
  · rw [ht, Equiv.swap_apply_left, he]
  by_cases hu : t = l.vars i
  · rw [hu, Equiv.swap_apply_right, he]
  rw [Equiv.swap_apply_of_ne_of_ne ht hu]

/-- Remove one possible moved variable at a time by postcomposing with a swap. -/
private theorem pl342_induction (F : Finset (Fin T.vars)) :
    ∀ l : ParameterLift P₁ P₁ (AlgHom.id S R), (∀ t ∉ F, l.vars t = t) →
      pl342_continuous T l.map := by
  induction F using Finset.induction_on with
  | empty =>
    intro l hl
    have he : l.map = (ParameterLift.refl P₁).map :=
      ParameterLift.map_congr rfl _ _ (Function.Embedding.ext fun t ↦ hl t (Finset.notMem_empty t))
    rw [he, ParameterLift.refl_map, pl342_continuous, Category.id_comp]
    exact ⟨Homotopy.refl _, fun _ _ _ ↦ ⟨0, fun _ _ _ ↦ rfl⟩⟩
  | @insert i F _ ih =>
    intro l hl
    by_cases hi : i = l.vars i
    · apply ih l
      intro t ht
      by_cases hti : t = i
      · exact hti ▸ hi.symm
      exact hl t (by simp only [Finset.mem_insert, hti, ht, or_self, not_false_eq_true])
    obtain ⟨s, hs⟩ := pl342_swap T l i
    have hfix : ∀ t ∉ F, (l.comp s).vars t = t := by
      intro t ht
      rw [ParameterLift.comp, Function.Embedding.trans_apply, hs]
      by_cases hti : t = i
      · rw [hti, Equiv.swap_apply_right]
      have hlt := hl t (by simp only [Finset.mem_insert, hti, ht, or_self, not_false_eq_true])
      rw [hlt, Equiv.swap_apply_of_ne_of_ne hti (fun h ↦ hti (l.vars.injective (hlt.trans h)))]
    have he : l.map = (l.comp s).map ≫ s.map := by
      rw [← ParameterLift.map_comp]
      refine ParameterLift.map_congr rfl _ _ (Function.Embedding.ext fun t ↦ ?_)
      simp only [ParameterLift.comp, Function.Embedding.trans_apply, hs, Equiv.swap_apply_self]
    rw [he]
    exact pl342_comp T (l.comp s) s (ih _ hfix)
      ⟨T.transpositionHomotopy s i _ hi hs, (T.transpositionHomotopy_spec s i _ hi hs).2⟩

end PermutationHomotopy

/-- Paper: Complete Proposition A.3.4.14, p. 493. A quotient-preserving permutation is homotopic
to the identity after the coefficient map for the original regular list. At finite output
precision each component of the homotopy factors through a finite ordinary input precision. -/
theorem permutation_homotopy (l : ParameterLift P₁ P₁ (AlgHom.id S R))
    (_hperm : Function.Surjective l.vars) :
    ∃ H : Homotopy (l.map ≫ T.k) T.k, ∀ i j n, ∃ r, ∀ x : T.ordinaryComplex.X i,
      (∀ I, (x I).val r = 0) → ∀ J, (H.hom i j x J).val n = 0 := by
  exact pl342_induction T Finset.univ l fun t ht ↦ (ht (Finset.mem_univ t)).elim

/-- Paper: Complete Lemma A.3.4.15, p. 494. Changing a lift into the same presentation preserves pullback. -/
theorem pullback_eq_of_lifts (l l' : ParameterLift P₁ P₂ φ) :
    T.pullback U l = T.pullback U l' := by
  obtain ⟨β, hsurj, hβ⟩ := ParameterLift.exists_perm_lift l l'
  obtain ⟨H, -⟩ := U.permutation_homotopy β hsurj
  have hk : overHat.map (β.map ≫ U.k) = overHat.map U.k := overHat_map_eq_of_homotopy H
  have hmap : overHat.map (T.ell ≫ l.map ≫ β.map ≫ U.k) = overHat.map (T.ell ≫ l.map ≫ U.k) := by
    rw [← Category.assoc T.ell, Functor.map_comp, hk, ← Functor.map_comp, Category.assoc]
  rw [pullback, pullback, ParameterLift.map_eq_comp_perm l l' β hβ, Category.assoc, hmap]

/-- Paper: Complete Proposition A.3.4.10, p. 489. Lift-level form of the square of coordinate
changes: if a change of source presentation `a`, a change of target presentation `b` and the two
lifts `l₁`, `l₂` of the same algebra map commute on parameters, then the induced cochain maps on
the ordinary completions satisfy `a.map ≫ l₂.map = l₁.map ≫ b.map`. This is the part of
Proposition A.3.4.10 that holds strictly on lifts; it uses only the strict composition law
`ParameterLift.map_comp` and not the independence of lifts `pullback_eq` (A.3.4.16). -/
theorem _root_.Masullo.ADI.ParameterLift.map_square {R₁ R₂ : Type*} [CommRing R₁] [Algebra S R₁]
    [CommRing R₂] [Algebra S R₂] {T₁ T₂ : PolynomialPresentation R₁}
    {U₁ U₂ : PolynomialPresentation R₂} {ξ : R₁ →ₐ[S] R₂}
    (a : ParameterLift T₁ T₂ (AlgHom.id S R₁)) (l₂ : ParameterLift T₂ U₂ ξ)
    (l₁ : ParameterLift T₁ U₁ ξ) (b : ParameterLift U₁ U₂ (AlgHom.id S R₂))
    (hsq : ∀ t, l₂.vars (a.vars t) = b.vars (l₁.vars t)) :
    a.map ≫ l₂.map = l₁.map ≫ b.map := by
  rw [← ParameterLift.map_comp a l₂, ← ParameterLift.map_comp l₁ b]
  exact ParameterLift.map_congr ((AlgHom.comp_id ξ).trans (AlgHom.id_comp ξ).symm) _ _
    (Function.Embedding.ext fun t ↦ hsq t)

section PullbackChange

private theorem pl349_eval_lift (l : ParameterLift P₁ P₂ φ) (p : P[T.vars]) :
    AdicCompletion.evalOneₐ U.ordinaryIdeal (l.ordinaryMap (T.sectionMap
      (algebraMap R (AdicCompletion (hIdeal R) R) (T.data.ε p)))) =
        Ideal.Quotient.mk U.ordinaryIdeal (MvPolynomial.rename l.vars p) := by
  have hh := T.sectionMap_spec.2 p
  rw [← AdicCompletion.factorₐ_evalₐ_one] at hh ⊢
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ T.ordinaryIdeal 1
    (T.sectionMap (algebraMap R (AdicCompletion (hIdeal R) R) (T.data.ε p))))
  rw [← hb, Ideal.Quotient.factor_mk] at hh
  rw [ParameterLift.ordinaryMap, AdicCompletion.evalₐ_mapₐ, ← hb, Ideal.quotientMap_mk,
    Ideal.Quotient.factor_mk]
  have he := l.ideal_le (Ideal.Quotient.eq.mp hh)
  rw [Ideal.mem_comap, map_sub] at he
  exact Ideal.Quotient.eq.mpr he

private theorem pl349_sections (T' : FramedPresentation g)
    (l : ParameterLift P₁ P₂ φ) (l' : ParameterLift T'.toPolynomialPresentation P₂ φ)
    (hc : ∀ t, l.vars (T.coord t) = l'.vars (T'.coord t)) :
    l.ordinaryMap.comp T.sectionMap = l'.ordinaryMap.comp T'.sectionMap := by
  refine pl349_hom_ext g (I := U.ordinaryIdeal) (Ideal.mem_sup_left (Ideal.subset_span rfl)) _ _ ?_ ?_
  · intro b
    obtain ⟨p, hp⟩ := T.data.onto b
    obtain ⟨p', hp'⟩ := T'.data.onto b
    simp only [AlgHom.comp_apply]
    conv_lhs => rw [← hp, pl349_eval_lift]
    conv_rhs => rw [← hp', pl349_eval_lift]
    refine Ideal.Quotient.eq.mpr (Ideal.mem_sup_right ?_)
    have h₁ := AlgHom.congr_fun l.over p
    have h₂ := AlgHom.congr_fun l'.over p'
    simp only [AlgHom.comp_apply, hp, hp'] at h₁ h₂
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h₁.trans h₂.symm
  · intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, T.sectionMap_spec.1, T'.sectionMap_spec.1,
      ParameterLift.ordinaryMap_algebraMap, ParameterLift.ordinaryMap_algebraMap,
      MvPolynomial.rename_X, MvPolynomial.rename_X, hc]

private theorem pl349_ell_map (l : ParameterLift P₁ P₂ φ) (r : ℕ)
    (J : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) (I : Fin r ↪o Fin U.vars) :
    ((T.ell ≫ l.map).f r).hom (fun K ↦ if K = J then b else 0) I =
      wedgeDet I (l.vars ∘ T.coord ∘ J) • (l.ordinaryMap.comp T.sectionMap) b := by
  refine (ParameterLift.map_f_apply l r
    ((T.ell.f r).hom (fun K ↦ if K = J then b else 0)) I).trans ?_
  have ht (K : Fin r ↪o Fin T.vars) :
      (T.ell.f r).hom (fun L ↦ if L = J then b else 0) K = wedgeDet K (T.coord ∘ J) • T.sectionMap b :=
    T.ell_apply r J K b
  simp only [ht, map_smul, smul_smul]
  rw [← Finset.sum_smul, sum_wedgeDet (fun v ↦ wedgeDet I (l.vars ∘ v))
    (fun v σ ↦ wedgeDet_perm I (l.vars ∘ v) σ) (T.coord.injective.comp J.injective)]
  rfl

private theorem pl349_aligned (T' : FramedPresentation g)
    (l : ParameterLift P₁ P₂ φ) (l' : ParameterLift T'.toPolynomialPresentation P₂ φ)
    (hc : ∀ t, l.vars (T.coord t) = l'.vars (T'.coord t)) :
    T.ell ≫ l.map = T'.ell ≫ l'.map := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext ?_
  refine LinearMap.pi_ext (ι := Fin r ↪o Fin d) fun J b ↦ ?_
  have hs : (Pi.single J b : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R) =
      fun K ↦ if K = J then b else 0 := by funext K; rw [Pi.single_apply]
  rw [hs]
  funext I
  have he : l.vars ∘ T.coord ∘ J = l'.vars ∘ T'.coord ∘ J := funext fun t ↦ hc (J t)
  refine (pl349_ell_map T U l r J b I).trans (Eq.trans ?_ (pl349_ell_map T' U l' r J b I).symm)
  rw [he, pl349_sections T U T' l l' hc]

private theorem pl349_coord (l : ParameterLift P₁ P₂ φ) (t : Fin d) :
    U.data.ε (MvPolynomial.X (l.vars (T.coord t))) = φ (g.map (MvPolynomial.X t)) := by
  rw [← MvPolynomial.rename_X, ← AlgHom.comp_apply, l.over, AlgHom.comp_apply,
    ← MvPolynomial.rename_X, ← AlgHom.comp_apply T.data.ε, T.extendsChart]

private theorem pl349_source (T' : FramedPresentation g)
    (l : ParameterLift P₁ P₂ φ) (l' : ParameterLift T'.toPolynomialPresentation P₂ φ) :
    T.pullback U l = T'.pullback U l' := by
  obtain ⟨σ, hσ, hc⟩ := exists_perm_extend (fun u : Fin U.vars ↦ U.data.ε (MvPolynomial.X u))
    d (l.vars ∘ T.coord) (l'.vars ∘ T'.coord) (l.vars.injective.comp T.coord.injective)
      (l'.vars.injective.comp T'.coord.injective)
      (fun t ↦ (pl349_coord T U l t).trans (pl349_coord T' U l' t).symm)
  have hβ : U.data.ε.comp (MvPolynomial.rename σ.toEmbedding) = (AlgHom.id S R').comp U.data.ε := by
    refine MvPolynomial.algHom_ext fun u ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.id_comp]
    exact hc u
  let β : ParameterLift P₂ P₂ (AlgHom.id S R') := ⟨σ.toEmbedding, hβ⟩
  have he := pl349_aligned T U T' (φ := φ) (l.comp β) l' hσ
  refine (T.pullback_eq_of_lifts U l (l.comp β)).trans ?_
  have := U.isIso_j
  have eq := congrArg (fun f ↦ overHat.map (f ≫ U.k) ≫ inv (overHat.map U.j))
    he
  simp only [Category.assoc] at eq
  exact eq

private theorem pl349_id (T' : FramedPresentation g)
    (a : ParameterLift P₁ T'.toPolynomialPresentation (AlgHom.id S R)) :
    T.pullback T' a = 𝟙 _ := by
  rw [pl349_source T T' T' a (ParameterLift.refl _), pullback, ParameterLift.refl_map,
    Category.id_comp, ← j]
  exact @IsIso.hom_inv_id _ _ _ _ _ T'.isIso_j

private theorem pl349_target (W : FramedPresentation g') (l : ParameterLift P₁ P₂ φ)
    (a : ParameterLift P₂ W.toPolynomialPresentation (AlgHom.id S R'))
    (ha : pl349_subperm P₂ W.toPolynomialPresentation a.vars) :
    T.pullback U l = T.pullback W (l.comp a) := by
  obtain ⟨u, hu⟩ := pl349_k_natural a ha
  have := U.isIso_j
  have := W.isIso_j
  have hj : overHat.map U.j ≫ overHat.map u = overHat.map W.j := by
    have hi := congrArg (fun f ↦ f ≫ overHat.map W.j) (pl349_id U W a)
    simp only [pullback, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp] at hi
    rw [← Functor.map_comp, j, Category.assoc, hu, hi]
  have hinv : inv (overHat.map U.j) = overHat.map u ≫ inv (overHat.map W.j) := by
    apply (cancel_epi (overHat.map U.j)).mp
    rw [IsIso.hom_inv_id, ← Category.assoc, hj, IsIso.hom_inv_id]
  rw [pullback, pullback, hinv, ← Category.assoc, ← Functor.map_comp, Category.assoc,
    Category.assoc, hu, ParameterLift.map_comp, Category.assoc]

end PullbackChange

/-- Paper: Complete Lemma A.3.4.16, p. 495. Both source and target presentations may be changed while
retaining their chart. The two lifts are chosen independently. -/
theorem pullback_eq (T' : FramedPresentation g) (U' : FramedPresentation g')
    (l : ParameterLift P₁ P₂ φ) (l' : ParameterLift T'.toPolynomialPresentation U'.toPolynomialPresentation φ) :
    T.pullback U l = T'.pullback U' l' := by
  obtain ⟨W, ⟨a, ha⟩, ⟨b, hb⟩⟩ := pl349_common U U'
  rw [pl349_target T U W l a ha, pl349_target T' U' W l' b hb]
  exact pl349_source T W T' (l.comp a) (l'.comp b)

/- Apply A.3.4.16 to replace the last presentation by the graph presentation.
The middle equations occur there verbatim, so naturality of the coefficient
map cancels the inverse comparison as in (A.3.4.46). -/
section Composition

private theorem pl349_comp (l : ParameterLift P₁ P₂ φ) (m : ParameterLift P₂ P₃ ψ)
    (hm : pl349_subperm P₂ P₃ m.vars) :
    T.pullback V (l.comp m) = T.pullback U l ≫ U.pullback V m := by
  obtain ⟨u, hu⟩ := pl349_k_natural m hm
  have := U.isIso_j
  have hj : inv (overHat.map U.j) ≫ overHat.map (U.ell ≫ m.map ≫ V.k) = overHat.map u := by
    rw [← hu, ← Category.assoc, ← j, Functor.map_comp, IsIso.inv_hom_id_assoc]
  rw [pullback, pullback, pullback, Category.assoc, ← Category.assoc (inv (overHat.map U.j)),
    hj, ← Category.assoc _ (overHat.map u), ← Functor.map_comp]
  simp only [Category.assoc, hu, ParameterLift.map_comp]

end Composition

/-- Paper: Complete Proposition A.3.4.19, p. 496. The composite lift represents the composite pullback. -/
theorem pullback_comp (l : ParameterLift P₁ P₂ φ) (m : ParameterLift P₂ P₃ ψ) :
    T.pullback V (l.comp m) = T.pullback U l ≫ U.pullback V m := by
  obtain ⟨W, a, ha⟩ := pl349_composite_target U V m
  rw [T.pullback_eq V T W (l.comp m) (l.comp a), U.pullback_eq V U W m a]
  exact pl349_comp T U W l a ha

/-- Paper: Complete Proposition A.3.4.19, p. 496. Every lift of the identity between presentations
in the same chart induces the identity. -/
theorem pullback_id (T' : FramedPresentation g)
    (l : ParameterLift P₁ T'.toPolynomialPresentation (AlgHom.id S R)) :
    T.pullback T' l = 𝟙 _ := by
  rw [T.pullback_eq T' T T l (ParameterLift.refl P₁), pullback, ParameterLift.refl_map,
    Category.id_comp, ← j]
  exact @IsIso.hom_inv_id _ _ _ _ _ T.isIso_j

section PermutationWitness

/-- A cochain complex of modules with a nonzero degree-`0` cocycle has nonzero image in the
derived category after extension by zero. -/
private theorem pl349_Q_extend_ne_zero {A : Type} [CommRing A] (K : CochainComplex (ModuleCat.{0} A) ℕ)
    (x : K.X 0) (hx : x ≠ 0) (hdx : (K.d 0 1).hom x = 0) :
    ¬ Limits.IsZero (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) := by
  intro hz
  have h1 := (DerivedCategory.homologyFunctor (ModuleCat.{0} A) 0).map_isZero hz
  have h2 := h1.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} A) 0).app
    (K.extend ComplexShape.embeddingUpNat)).symm
  have h3 : (K.extend ComplexShape.embeddingUpNat).ExactAt (0 : ℤ) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 h2
  have h4 : K.ExactAt 0 :=
    (HomologicalComplex.extend_exactAt_iff K ComplexShape.embeddingUpNat (j := 0) (j' := (0 : ℤ))
      rfl).1 h3
  have h5 := (HomologicalComplex.exactAt_iff' K 0 0 1
    (ComplexShape.prev_eq_self _ _ (by simp)) (by simp)).1 h4
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 h5 x hdx
  apply hx
  rw [← hy]
  change (K.d 0 0).hom y = 0
  rw [K.shape 0 0 (by simp)]
  rfl

private theorem pl349_jackson_one {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d)
    (i : Fin d) : g.jackson i 1 = 0 := by
  have := g.jackson_mul i 1 1
  rw [mul_one, _root_.map_one (g.scaling i), mul_one, one_mul] at this
  have h2 : g.jackson i 1 + g.jackson i 1 = g.jackson i 1 + 0 := by
    rw [add_zero]; exact this.symm
  exact add_left_cancel h2

/-- The completed Aomoto–Jackson complex of a chart over a ring with nontrivial completion has
nonzero image in `D(Ŝ)`: the constant function `1` is a nonzero cocycle in degree `0`. -/
private theorem pl349_overHat_ne_zero {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d)
    [Nontrivial (AdicCompletion (hIdeal R) R)] : ¬ Limits.IsZero (overHat.obj g.complex) := by
  let ω0 : g.complex.X 0 := fun _ ↦ (1 : AdicCompletion (hIdeal R) R)
  refine pl349_Q_extend_ne_zero
    ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex)
    (AdicCompletion.of (Ideal.span (Set.singleton h)) (g.complex.X 0) ω0) ?_ ?_
  · intro h0
    let J0 : Fin 0 ↪o Fin d := Fin.castLEOrderEmb (Nat.zero_le d)
    let proj : g.complex.X 0 →ₗ[S] AdicCompletion (hIdeal R) R := LinearMap.proj J0
    have h1 : AdicCompletion.map (Ideal.span (Set.singleton h)) proj
        (AdicCompletion.of (Ideal.span (Set.singleton h)) (g.complex.X 0) ω0) = 0 := by
      have : (AdicCompletion.of (Ideal.span (Set.singleton h)) (g.complex.X 0) ω0) = 0 := h0
      rw [this, map_zero]
    rw [AdicCompletion.map_of] at h1
    have hinj := ((AdicCompletion.of_bijective_iff (I := Ideal.span (Set.singleton h))
      (M := AdicCompletion (hIdeal R) R)).2 (complete_hIdeal R _ (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)))).1
    exact one_ne_zero (hinj (h1.trans (map_zero _).symm))
  · have hd : ∀ r, g.complex.d r (r + 1) = ModuleCat.ofHom (g.differential r) := fun r ↦ by
      simp only [Chart.complex, CochainComplex.of_d]
    have hω : g.differential 0 ω0 = 0 := by
      funext J
      rw [g.differential_apply 0 ω0 J]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      change (-1 : S) ^ a.val • g.jackson (J a) 1 = 0
      rw [pl349_jackson_one, smul_zero]
    change (AdicCompletion.map (Ideal.span (Set.singleton h)) (g.complex.d 0 1).hom)
      (AdicCompletion.of (Ideal.span (Set.singleton h)) (g.complex.X 0) ω0) = 0
    rw [AdicCompletion.map_of, hd 0]
    change AdicCompletion.of (Ideal.span (Set.singleton h)) (g.complex.X 1)
      (g.differential 0 ω0) = 0
    rw [hω]
    exact map_zero (AdicCompletion.of (Ideal.span (Set.singleton h)) (g.complex.X 1))

/-- Specializing the base variable to one gives a nonzero quotient of the completion. -/
private theorem pl349_nontrivial_completion {A : Type} [CommRing A] [Algebra S A]
    (I : Ideal A) (ε : A →ₐ[S] P[1]) (hI : I ≤ hIdeal A ⊔ RingHom.ker ε.toRingHom) :
    Nontrivial (AdicCompletion I A) := by
  let ev : P[1] →+* ℤ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ 0)
  let φ := ev.comp ε.toRingHom
  have hf : I ≤ RingHom.ker φ := by
    refine hI.trans (sup_le ?_ ?_)
    · rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff]
      suffices ev (ε (algebraMap S A h)) = 0 from this
      rw [AlgHom.commutes, MvPolynomial.algebraMap_eq]
      have hh : Polynomial.eval 1 h = 0 := by
        rw [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
      exact (MvPolynomial.eval₂Hom_C _ _ _).trans hh
    · intro x hx
      rw [RingHom.mem_ker] at hx
      exact (congrArg ev hx).trans (map_zero ev)
  let e : AdicCompletion I A →+* ℤ :=
    (Ideal.Quotient.lift _ φ (fun _ hx ↦ hf hx)).comp (AdicCompletion.evalOneₐ I).toRingHom
  exact ⟨⟨0, 1, fun eq ↦ zero_ne_one ((map_zero e).symm.trans ((congrArg e eq).trans (map_one e)))⟩⟩

/-- Promote a regular presentation with a repeated parameter to a frame of the line. -/
private theorem pl349_line_frame {n : ℕ} (Q : Presentation P[n] P[1])
    (hline : ∀ k, Q.lambda.IsLine (MvPolynomial.X k)) (hr : Q.RegularEquations)
    (hn : Q.arity + 1 = n) (c : Fin 1 ↪ Fin n)
    (he : Q.ε.comp (MvPolynomial.rename c) = (Graph.identityChart 1).map)
    (i j : Fin n) (hne : i ≠ j) (hi : Q.ε (MvPolynomial.X i) = MvPolynomial.X 0)
    (hj : Q.ε (MvPolynomial.X j) = MvPolynomial.X 0) :
    ∃ (W : FramedPresentation (Graph.identityChart 1)) (i j : Fin W.vars), i ≠ j ∧
      W.data.ε (MvPolynomial.X i) = MvPolynomial.X 0 ∧
      W.data.ε (MvPolynomial.X j) = MvPolynomial.X 0 := by
  have hcard : Fintype.card (Fin Q.arity) =
      Fintype.card {k : Fin n // k ∉ Set.range c} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have hc : Fintype.card {k // k ∈ Set.range c} = 1 :=
      (Set.card_range_of_injective c.injective).trans (Fintype.card_fin _)
    omega
  let aux := Fintype.equivOfCardEq hcard
  let W : PolynomialPresentation P[1] := ⟨n, Q, hline⟩
  exact ⟨⟨W, c, aux, he, hr, pl349_jacobian (Graph.identityChart 1) W c aux he⟩, i, j, hne, hi, hj⟩

/-- The graph of the identity has two distinct variables with the same image. -/
private theorem pl349_duplicate :
    ∃ (W : FramedPresentation (Graph.identityChart 1)) (i j : Fin W.vars), i ≠ j ∧
      W.data.ε (MvPolynomial.X i) = MvPolynomial.X 0 ∧
      W.data.ε (MvPolynomial.X j) = MvPolynomial.X 0 := by
  let x : Fin 1 → P[1] := fun _ ↦ MvPolynomial.X 0
  obtain ⟨Q, hε, hlist, hline⟩ := Graph.exists_presentation x
  let c : Fin 1 ↪ Fin (1+1) := ⟨Fin.castAdd 1, fun i j _ ↦ Subsingleton.elim i j⟩
  have he : Q.ε.comp (MvPolynomial.rename c) = (Graph.identityChart 1).map := by
    rw [hε, Graph.identityChart_map]
    exact (Graph.augment_factors x).1
  have hr : Q.RegularEquations := by
    rw [Presentation.RegularEquations, hlist]
    exact Graph.regular_equations x
  have hl := congrArg List.length hlist
  rw [List.length_ofFn, List.length_ofFn] at hl
  refine pl349_line_frame Q hline hr (congrArg (· + 1) hl) c he
    (Fin.castAdd 1 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 1)) (by decide) ?_ ?_
  · rw [hε, Graph.augment, MvPolynomial.aeval_X, Fin.addCases_left]
  · rw [hε, Graph.augment, MvPolynomial.aeval_X, Fin.addCases_right]

private theorem pl349_swap_lift (W : FramedPresentation (Graph.identityChart 1)) (i j : Fin W.vars)
    (he : W.data.ε (MvPolynomial.X i) = W.data.ε (MvPolynomial.X j)) :
    ∃ l : ParameterLift W.toPolynomialPresentation W.toPolynomialPresentation (AlgHom.id S P[1]),
      l.vars i = j ∧ l.vars j = i ∧ Function.Surjective l.vars := by
  refine ⟨⟨(Equiv.swap i j).toEmbedding, ?_⟩, Equiv.swap_apply_left _ _,
    Equiv.swap_apply_right _ _, (Equiv.swap i j).surjective⟩
  refine MvPolynomial.algHom_ext fun t ↦ ?_
  rw [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.id_comp, Equiv.toEmbedding_apply]
  by_cases hi : t = i
  · rw [hi, Equiv.swap_apply_left, he]
  by_cases hj : t = j
  · rw [hj, Equiv.swap_apply_right, he]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Differentiating in the first variable distinguishes its image from the second,
even though both variables have the same augmentation. -/
private theorem pl349_moved (W : FramedPresentation (Graph.identityChart 1)) (i j : Fin W.vars)
    (hne : i ≠ j)
    (l : ParameterLift W.toPolynomialPresentation W.toPolynomialPresentation (AlgHom.id S P[1]))
    (hi : l.vars i = j) : l.ordinaryMap ≠ AlgHom.id S _ := by
  have := pl349_nontrivial_completion W.ordinaryIdeal W.data.ε le_rfl
  have hx := ADII.jacksonPolynomial_X_pow i 1
  simp only [pow_one, Nat.sub_self, pow_zero, mul_one, ADII.qInt_eq_sum,
    Finset.sum_range_one, MvPolynomial.C_1] at hx
  have hy : ADII.jacksonPolynomial i (MvPolynomial.X j) = 0 := by
    rw [MvPolynomial.X, jackson_monomial, Finsupp.single_eq_of_ne' hne.symm, ADII.qInt_eq_sum,
      Finset.range_zero, Finset.sum_empty, zero_smul]
  intro hl
  have he := l.ordinaryMap_algebraMap (MvPolynomial.X i)
  rw [hl, AlgHom.id_apply, MvPolynomial.rename_X, hi] at he
  have hd := congrArg (W.ordinaryPartial i) he
  rw [W.ordinary_maps_spec.2.1, W.ordinary_maps_spec.2.1, hx, hy, map_one, map_zero] at hd
  exact one_ne_zero hd

private theorem pl349_moved_complex
    (l : ParameterLift P₁ P₁ (AlgHom.id S R)) (hl : l.ordinaryMap ≠ AlgHom.id S _) :
    l.map ≠ 𝟙 _ := by
  intro hmap
  apply hl
  refine AlgHom.ext fun x ↦ ?_
  let J : Fin 0 ↪o Fin T.vars := OrderEmbedding.ofIsEmpty
  have h0 := l.map_apply 0 J J x
  rw [hmap, HomologicalComplex.id_f, Matrix.det_isEmpty, one_smul] at h0
  have hx : (if J = J then x else 0) = l.ordinaryMap x := h0
  rw [ite_eq_left rfl] at hx
  exact hx.symm

end PermutationWitness

/-- Paper: Complete Proposition A.3.4.14, p. 493. On the line one can take two distinct variables
with the same nonconstant augmentation. The transposition is nontrivial on the ordinary
completion and induces the identity pullback. -/
theorem permutation_witness :
    let B := P[1]
    ∃ (T : FramedPresentation (Graph.identityChart 1)) (i j : Fin T.vars)
      (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S B)),
      i ≠ j ∧ l.vars i = j ∧ l.vars j = i ∧ Function.Surjective l.vars ∧
      T.data.ε (MvPolynomial.X i) = MvPolynomial.X 0 ∧ T.data.ε (MvPolynomial.X j) = MvPolynomial.X 0 ∧
      l.ordinaryMap ≠ AlgHom.id S _ ∧ l.map ≠ 𝟙 _ ∧ T.pullback T l = 𝟙 _ ∧
      ¬ Limits.IsZero (overHat.obj (Graph.identityChart 1).complex) := by
  obtain ⟨W, i, j, hne, hi, hj⟩ := pl349_duplicate
  obtain ⟨l, h₁, h₂, hs⟩ := pl349_swap_lift W i j (hi.trans hj.symm)
  have hm := pl349_moved W i j hne l h₁
  have := pl349_nontrivial_completion (hIdeal P[1]) (AlgHom.id S P[1]) le_sup_left
  exact ⟨W, i, j, l, hne, h₁, h₂, hs, hi, hj, hm, pl349_moved_complex W l hm,
    W.pullback_id W l, pl349_overHat_ne_zero _⟩

end FramedPresentation
end Masullo.ADI
