module

public import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Prime

/-! Complete, Lemma A.4.2.21, pp. 523–524.

Identify the two maps on polynomial coefficients inside the mixed
tensor. For forms we also need the effect of sorting the included coordinates.
-/

noncomputable section
namespace Masullo.ADI.AffineDiagram.MixedProof
open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

private theorem base_smul {A R M : Type} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module A M] (c : A) (z : M) :
    (1 : R) ⊗ₜ[A] (c • z) = algebraMap A R c • ((1 : R) ⊗ₜ[A] z) := by
  rw [TensorProduct.smul_tmul', algebraMap_smul R, TensorProduct.smul_tmul]

section
variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y) (aF : Situation Y) (p : Nat.Primes) (m : ℕ)
variable (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f aF.nonempty p U)
local notation "R" => Pmix Ch f aF.nonempty p U
local notation "A" => P[U.vars]
local notation "B" => MvPolynomial (Fin (vars Ch (ofHom f) aF.nonempty)) (Sp p)
local notation "E" => envelopeAlg p (idealAt Ch p (ofHom f) aF.nonempty)
local notation "Q" a => (rectIdeal p A a m) • (⊤ : Submodule A U.data.completedModule)
local notation "V" => nLim Ch f aF.nonempty p m U s
local notation "π" => nLimProj Ch f aF.nonempty p m U s
local notation "nn" => vars Ch (ofHom f) aF.nonempty + U.data.arity

local notation "n" => vars Ch (ofHom f) aF.nonempty
local notation "Qₑ" a => E ⧸ rectIdeal p E a m
public theorem first_block (b : A) :
    algebraMap A R b = toSp p nn (MvPolynomial.rename (mixDir Ch f aF.nonempty U) b) := by
  let f₁ : A →ₐ[S] R := MvPolynomial.aeval («R» := S) fun j ↦
    (MvPolynomial.X (mixDir Ch f aF.nonempty U j) : R)
  let f₂ : P[nn] →ₐ[S] R := toSp p nn
  have he : f₁ = f₂.comp (MvPolynomial.rename (mixDir Ch f aF.nonempty U)) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.rename_X]
    exact (MvPolynomial.aeval_X _ _).trans (MvPolynomial.map_X _ _).symm
  exact AlgHom.congr_fun he b

public theorem a_coeff (u : V) (hu : ∀ a, π a u = LocalizedModule.mk
    (((1 : R) ⊗ₜ[A] ((Q a).mkQ (U.coeff 1))) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] (1 : Qₑ a))) 1)
    (v : V) (b : A)
    (hv : ∀ a, π a v = LocalizedModule.mk
      (((1 : R) ⊗ₜ[A] ((Q a).mkQ (U.coeff b))) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] (1 : Qₑ a))) 1) :
    v = (show R from toSp p nn (MvPolynomial.rename (mixDir Ch f aF.nonempty U) b)) • u := by
  refine Subtype.ext (funext fun a ↦ ?_)
  change π a v = π a ((show R from toSp p nn (MvPolynomial.rename (mixDir Ch f aF.nonempty U) b)) • u)
  rw [map_smul, hu, hv, ← first_block Ch f aF p U, PolynomialPresentation.coeff,
    PolynomialPresentation.coeff,one_smul,map_smul,map_smul,base_smul]
  exact (LocalizedModule.mkLinearMap (Submonoid.powers s) (mixT Ch f aF.nonempty p m U a)).map_smul
    (algebraMap A R b) (((1 : R) ⊗ₜ[A] ((Q a).mkQ (U.data.toCompleted (U.data.generator 0)))) ⊗ₜ[R]
      ((1 : R) ⊗ₜ[B] (1 : Qₑ a)))

public theorem b_coeff (u : V) (hu : ∀ a, π a u = LocalizedModule.mk
    (((1 : R) ⊗ₜ[A] ((Q a).mkQ (U.coeff 1))) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] (1 : Qₑ a))) 1)
    (v : V) (b : P[n])
    (hv : ∀ a, π a v = LocalizedModule.mk
      (((1 : R) ⊗ₜ[A] ((Q a).mkQ (U.coeff 1))) ⊗ₜ[R] ((1 : R) ⊗ₜ[B]
        (Ideal.Quotient.mk (rectIdeal p E a m) (algebraMap B E (toSp p n b))))) 1) :
    v = (show R from toSp p nn (MvPolynomial.rename (Fin.castAdd U.data.arity) b)) • u := by
  have hr : (show R from toSp p nn (MvPolynomial.rename (Fin.castAdd U.data.arity) b)) =
      algebraMap B R (toSp p n b) := MvPolynomial.map_rename _ _ _
  rw [hr]
  refine Subtype.ext (funext fun a ↦ ?_)
  let : Module B (Qₑ a) := Algebra.toModule
  let c : B := toSp p n b
  change π a v = algebraMap B R c • π a u
  have h₁ : Ideal.Quotient.mk (rectIdeal p E a m) (algebraMap B E (toSp p n b)) =
      c • (1 : Qₑ a) := by
    rw [Algebra.smul_def, mul_one]
    rfl
  have he := base_smul («A» := B) («R» := R) c (1 : Qₑ a)
  rw [hu,hv,h₁]
  erw [he]
  let t : mixM Ch f aF.nonempty p m U a := (1 : R) ⊗ₜ[A] ((Q a).mkQ (U.coeff 1))
  let w : mixE Ch f aF.nonempty p m U a := (1 : R) ⊗ₜ[B] (1 : Qₑ a)
  let F := LocalizedModule.mkLinearMap (Submonoid.powers s) (mixT Ch f aF.nonempty p m U a)
  exact (congrArg F (TensorProduct.tmul_smul (algebraMap B R c) t w)).trans
    (F.map_smul _ _)
end
section
variable {d e r : ℕ} {V Z : Type} [AddCommGroup V] [AddCommGroup Z]
  (v : Fin d ↪ Fin e)

private theorem sort_image (I : Fin r ↪o Fin d) :
    ∃ (K : Fin r ↪o Fin e) (σ : Equiv.Perm (Fin r)), ∀ t, K (σ t) = v (I t) := by
  let u := v ∘ I
  have hinj : Function.Injective u := v.injective.comp I.injective
  let a := Finset.univ.image u
  have ha : a.card = r := by
    dsimp only [a]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let e := a.orderIsoOfFin ha
  let g := fun t ↦ e.symm ⟨u t, Finset.mem_image_of_mem u (Finset.mem_univ t)⟩
  have hg : Function.Injective g := fun _ _ ht ↦ hinj (congrArg Subtype.val (e.symm.injective ht))
  let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  refine ⟨a.orderEmbOfFin ha, σ, fun t ↦ ?_⟩
  change a.orderEmbOfFin ha (σ t) = u t
  simp only [σ, Equiv.ofBijective_apply, g, ← Finset.coe_orderIsoOfFin_apply, e,
    OrderIso.apply_symm_apply]

public theorem push_single (I : Fin r ↪o Fin d) (x : (Fin r ↪o Fin e) → V) (z : V)
    (h : ∀ K : Fin r ↪o Fin e, ∀ σ : Equiv.Perm (Fin r),
      (∀ t, K (σ t) = v (I t)) → x K = (Equiv.Perm.sign σ : ℤ) • z)
    (h₀ : ∀ K : Fin r ↪o Fin e, (¬ ∃ σ : Equiv.Perm (Fin r), ∀ t, K (σ t) = v (I t)) → x K = 0) :
    ∃ (K : Fin r ↪o Fin e) (σ : Equiv.Perm (Fin r)), (∀ t, K (σ t) = v (I t)) ∧
      x = (Equiv.Perm.sign σ : ℤ) • single K z := by
  classical
  obtain ⟨K,σ,hs⟩ := sort_image v I
  refine ⟨K,σ,hs,?_⟩
  funext J
  rw [Pi.smul_apply, single_apply]
  split
  · rename_i he; subst J; exact h K σ hs
  rw [smul_zero]
  apply h₀ J
  rintro ⟨τ,hτ⟩
  rename_i hne
  apply hne
  rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨σ (τ.symm i), by rw [hs, ← hτ, τ.apply_symm_apply]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨τ (σ.symm i), by rw [hτ, ← hs, σ.apply_symm_apply]⟩

public theorem initial {k : ℕ} (K : Fin r ↪o Fin (d+k)) :
    (∃ J : Fin r ↪o Fin d, K = J.trans (Fin.castAddOrderEmb k)) ∨ (∃ t, d ≤ (K t).val) := by
  by_cases h : ∀ t, (K t).val < d
  · let J := OrderEmbedding.ofStrictMono (fun t ↦ (⟨(K t).val, h t⟩ : Fin d))
      (fun _ _ hab ↦ K.strictMono hab)
    exact Or.inl ⟨J, by ext t; rfl⟩
  · obtain ⟨t,ht⟩ := not_forall.mp h
    exact Or.inr ⟨t, le_of_not_gt ht⟩
end

end Masullo.ADI.AffineDiagram.MixedProof
