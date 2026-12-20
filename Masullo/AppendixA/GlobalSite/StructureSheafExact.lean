module

public import Masullo.AppendixA.GlobalSite.StructureSheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import Masullo.AppendixA.GlobalSite.StructureSheafExact_Imports

public section

noncomputable section

namespace Masullo.ADI.Globalization

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

local notation "S" => Polynomial ℤ

section AffineSections

private theorem sw331_87_quotientTensor {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (I : Ideal A) (hM : ∀ a ∈ I, ∀ y : M, a • y = 0) :
    ∃ e : ((A ⧸ I) ⊗[A] M) ≃ₗ[A] M,
      ∀ (a : A) (y : M), e (Ideal.Quotient.mk I a ⊗ₜ[A] y) = a • y := by
  have hbot : I • (⊤ : Submodule A M) = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]
    intro a ha y _
    rw [Submodule.mem_bot]
    exact hM a ha y
  refine ⟨(TensorProduct.quotTensorEquivQuotSMul M I).trans (Submodule.quotEquivOfEqBot _ hbot), ?_⟩
  intro a y
  rw [LinearEquiv.trans_apply, TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
    Submodule.quotEquivOfEqBot_apply_mk]

/-- Paper: Complete Definition A.5.7.5, p. 546. For the identity neighbourhood the lift is
`Spec(A/𝔟_T^s)`. Its tensor model identifies with the global sections of the associated module,
sending `ā ⊗ y` to the section associated to `a • y`. -/
theorem structureModule_self_sections {A R : CommAlgCat.{0} S} (T : SitePresentation A R)
    (m N : ℕ+) (s : ℕ+)
    (hM : Module.IsTorsionBySet A (structureModule T m N) ((bIdeal T ^ (s : ℕ) : Ideal A) : Set A)) :
    let I := bIdeal T ^ (s : ℕ)
    let Q := CommRingCat.of (A ⧸ I)
    letI := hM.module
    let M := ModuleCat.of Q (structureModule T m N)
    let Γ := (moduleSpecΓFunctor (R := Q)).obj (tilde M)
    ∃ e : (Q ⊗[A] structureModule T m N) ≃ₗ[A]
        ((ModuleCat.restrictScalars (algebraMap A Q)).obj Γ),
      ∀ (a : A) (y : structureModule T m N),
        e (Ideal.Quotient.mk I a ⊗ₜ[A] y) = (tilde.toOpen M ⊤).hom (a • y) := by
  dsimp only
  let I := bIdeal T ^ (s : ℕ)
  let Q := CommRingCat.of (A ⧸ I)
  let _ := hM.module
  let M := ModuleCat.of Q (structureModule T m N)
  obtain ⟨e, he⟩ := sw331_87_quotientTensor I (fun a ha y ↦ @hM y ⟨a, ha⟩)
  let γ := ((ModuleCat.restrictScalars (algebraMap A Q)).mapIso (tilde.isoTop M)).toLinearEquiv
  refine ⟨e.trans γ, ?_⟩
  intro a y
  exact (congrArg γ (he a y)).trans (by rfl)

end AffineSections

section QuotientCoordinates

private theorem sw339_05_sections_factor {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))
    (hf : Smooth f) (P : SiteTriple f) (p : Precisionᵒᵖ) {s t : ℕ} (hts : t ≤ s)
    (πs : (P.A ⧸ bIdeal P.T ^ s) →+* P.V.left.unop)
    (πt : (P.A ⧸ bIdeal P.T ^ t) →+* P.V.left.unop)
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hπs : IsEtaleLift P.T s P.V (P.A ⧸ bIdeal P.T ^ s) πs)
    (hπt : IsEtaleLift P.T t P.V (P.A ⧸ bIdeal P.T ^ t) πt)
    (hMs : ∀ a ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T p.unop.m p.unop.N, a • y = 0)
    (hMt : ∀ a ∈ bIdeal P.T ^ t, ∀ y : structureModule P.T p.unop.m p.unop.N, a • y = 0)
    (a : P.A) (y : structureModule P.T p.unop.m p.unop.N) :
    let sections := (structureSystem_spec f hf).2.2.choose
    (sections p P s (P.A ⧸ bIdeal P.T ^ s) πs hs hπs hMs).symm
        (Ideal.Quotient.mk (bIdeal P.T ^ s) a ⊗ₜ[P.A] y) =
      (sections p P t (P.A ⧸ bIdeal P.T ^ t) πt ht hπt hMt).symm
        (Ideal.Quotient.mk (bIdeal P.T ^ t) a ⊗ₜ[P.A] y) := by
  intro sections
  let lam := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := bIdeal P.T) hts)
  have hlam : lam.comp (algebraMap P.A (P.A ⧸ bIdeal P.T ^ s)) =
      algebraMap P.A (P.A ⧸ bIdeal P.T ^ t) := by
    simpa only [Ideal.Quotient.algebraMap_eq] using
      Ideal.Quotient.factor_comp_mk (Ideal.pow_le_pow_right (I := bIdeal P.T) hts)
  have hπ : πt.comp lam = πs := by
    apply Ideal.Quotient.ringHom_ext
    rw [← Ideal.Quotient.algebraMap_eq, RingHom.comp_assoc, hlam,
      hπt.2.choose_spec.2.2.2, hπs.2.choose_spec.2.2.2]
  have hres := (structureSystem_spec f hf).2.2.choose_spec.2.1
  have hst := hres p (𝟙 P) s t hts (P.A ⧸ bIdeal P.T ^ s) πs (P.A ⧸ bIdeal P.T ^ t) πt
    hs hπs ht hπt hMs hMt lam (by rw [hlam]; rfl) hπ (Ideal.Quotient.mk _ a) y
  -- Compare the same restriction at level `t` to cancel the coefficient map of the identity.
  have htt := hres p (𝟙 P) t t le_rfl (P.A ⧸ bIdeal P.T ^ t) πt (P.A ⧸ bIdeal P.T ^ t) πt
    ht hπt ht hπt hMt hMt (RingHom.id _) (by rw [RingHom.id_comp]; rfl)
    (by rw [RingHom.comp_id]; rfl) (Ideal.Quotient.mk _ a) y
  dsimp only [lam] at hst
  rw [op_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply,
    Ideal.Quotient.factor_mk] at hst
  rw [op_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply,
    RingHom.id_apply] at htt
  exact (sections p P t (P.A ⧸ bIdeal P.T ^ t) πt ht hπt hMt).injective (hst.trans htt.symm)

end QuotientCoordinates

section IdentityNeighbourhood

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Lemma A.5.7.6, p. 546. Clause c4 identifies the value at `(U, T, U₀)` with
`M_{T;m,N}`. For every thickening on which the module is supported, the identification in the
coordinates of (A.5.7.5) is `A`-linear and sends `ā ⊗ y` to `a • y`. -/
theorem structureSystem_self_exact (hf : Smooth f) (P : SiteTriple f) (m N : ℕ+) :
    let V₀ := @Scheme.AffineEtale.mk _ (CommRingCat.of (P.R ⧸ hIdeal P.R)) (𝟙 (fibreSpec P.R))
      (inferInstance : Etale (𝟙 (fibreSpec P.R)))
    let P₀ : SiteTriple f := { P with V := V₀ }
    let p := op (Precision.mk m N)
    let sections := (structureSystem_spec f hf).2.2.choose
    ∃! e : ((structureSystem f).obj p).obj (op P₀) ≃ₗ[S] structureModule P.T m N,
      ∀ (s : ℕ) (hs : 1 ≤ s) (π : (P.A ⧸ bIdeal P.T ^ s) →+* V₀.left.unop)
        (hπ : IsEtaleLift P.T s V₀ (P.A ⧸ bIdeal P.T ^ s) π)
        (hM : ∀ a ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T m N, a • y = 0),
        ∃ comparison : ((P.A ⧸ bIdeal P.T ^ s) ⊗[P.A] structureModule P.T m N) ≃ₗ[P.A]
            structureModule P.T m N,
          (sections p P₀ s (P.A ⧸ bIdeal P.T ^ s) π hs hπ hM).symm.trans e.toAddEquiv =
            comparison.toAddEquiv ∧
          ∀ (a : P.A) (y : structureModule P.T m N),
            comparison (Ideal.Quotient.mk (bIdeal P.T ^ s) a ⊗ₜ[P.A] y) = a • y := by
  intro V₀ P₀ p sections
  obtain ⟨s₀, hs₀, hM₀⟩ := (structureSystem_spec f hf).2.1 p.unop P₀
  obtain ⟨π₀, hπ₀⟩ := etaleLift_self P.T hs₀
  obtain ⟨c₀, hc₀⟩ := sw331_87_quotientTensor (bIdeal P.T ^ s₀) hM₀
  let E₀ := sections p P₀ s₀ (P.A ⧸ bIdeal P.T ^ s₀) π₀ hs₀ hπ₀ hM₀
  have hlin := (structureSystem_spec f hf).2.2.choose_spec.1 p P₀ s₀
    (P.A ⧸ bIdeal P.T ^ s₀) π₀ hs₀ hπ₀ hM₀
  let e := (E₀.trans c₀.toAddEquiv).toLinearEquiv (R := S) fun r x ↦ by
    show c₀ (E₀ (r • x)) = r • c₀ (E₀ x)
    rw [hlin r x, map_smul, algebraMap_smul]
  have he₀ (a : P.A) (y : structureModule P.T m N) :
      e (E₀.symm (Ideal.Quotient.mk (bIdeal P.T ^ s₀) a ⊗ₜ[P.A] y)) = a • y := by
    show c₀ (E₀ (E₀.symm _)) = a • y
    rw [AddEquiv.apply_symm_apply]
    exact hc₀ a y
  refine ⟨e, ?_, ?_⟩
  · intro s hs π hπ hM
    obtain ⟨comparison, hcomparison⟩ := sw331_87_quotientTensor (bIdeal P.T ^ s) hM
    let L : ((P.A ⧸ bIdeal P.T ^ s) ⊗[P.A] structureModule P.T m N) ≃+
        structureModule P.T m N :=
      (sections p P₀ s (P.A ⧸ bIdeal P.T ^ s) π hs hπ hM).symm.trans e.toAddEquiv
    suffices L = comparison.toAddEquiv from ⟨comparison, this, hcomparison⟩
    apply AddEquiv.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add, map_add, hz, hw]
    | tmul q y =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hb : 1 ≤ max s₀ s := le_max_of_le_left hs₀
      obtain ⟨πb, hπb⟩ := etaleLift_self P.T hb
      have hMb : ∀ x ∈ bIdeal P.T ^ max s₀ s, ∀ w : structureModule P.T m N, x • w = 0 :=
        fun x hx w ↦ hM₀ x (Ideal.pow_le_pow_right (le_max_left _ _) hx) w
      have hleft := sw339_05_sections_factor f hf P₀ p (le_max_left s₀ s) πb π₀
        hb hs₀ hπb hπ₀ hMb hM₀ a y
      have hright := sw339_05_sections_factor f hf P₀ p (le_max_right s₀ s) πb π
        hb hs hπb hπ hMb hM a y
      exact (congrArg e (hright.symm.trans hleft)).trans ((he₀ a y).trans (hcomparison a y).symm)
  · intro e' he'
    obtain ⟨c', hc', hc'_mk⟩ := he' s₀ hs₀ π₀ hπ₀ hM₀
    have hc : c'.toLinearMap = c₀.toLinearMap := by
      apply TensorProduct.ext'
      intro q y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact (hc'_mk a y).trans (hc₀ a y).symm
    apply LinearEquiv.ext
    intro x
    have hx := DFunLike.congr_fun hc' (E₀ x)
    rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply] at hx
    exact hx.trans (DFunLike.congr_fun hc (E₀ x))

end IdentityNeighbourhood

/-- Paper: Complete Lemma A.5.7.6, p. 546. The identity presentation of `Spec ℤ[q]` gives
a nonzero coefficient module and a nonzero sheaf value at precision `(1, 1)`. The quotient by
`𝔟_T²` lifts the identity neighbourhood, and its quotient action on the coefficient module is defined
because `𝔟_T²` annihilates that module. -/
theorem structureSystem_self_exact_witness :
    let R := CommAlgCat.of S S
    let f := 𝟙 (Spec (CommRingCat.of S))
    let V₀ := @Scheme.AffineEtale.mk _ (CommRingCat.of (R ⧸ hIdeal R)) (𝟙 (fibreSpec R))
      (inferInstance : Etale (𝟙 (fibreSpec R)))
    ∃ (T : SitePresentation R R) (over : 𝟙 (Spec (CommRingCat.of R)) ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap S R)))
      (π : (R ⧸ bIdeal T ^ 2) →+* V₀.left.unop),
      Smooth f ∧ T.arity = 0 ∧ T.ε = AlgHom.id S R ∧ bIdeal T = hIdeal R ∧
      IsEtaleLift T 2 V₀ (R ⧸ bIdeal T ^ 2) π ∧
      Module.IsTorsionBySet R (structureModule T 1 1) ((bIdeal T ^ 2 : Ideal R) : Set R) ∧
      Nontrivial (structureModule T 1 1) ∧
      let P : SiteTriple f := ⟨R, 𝟙 _, inferInstance, over, R, T, V₀⟩
      Nontrivial (((structureSystem f).obj (op (Precision.mk 1 1))).obj (op P)) := by
  intro R f V₀
  obtain ⟨T, harity, hideal, hnonzero⟩ := bIdeal_empty_witness
  have hε : T.ε = AlgHom.id S R := AlgHom.ext (fun a ↦ T.ε.commutes a)
  have hover : 𝟙 (Spec (CommRingCat.of R)) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap S R)) := by
    change 𝟙 (Spec (CommRingCat.of S)) ≫ 𝟙 _ = Spec.map (𝟙 (CommRingCat.of S))
    rw [Category.id_comp, Spec.map_id]
  obtain ⟨π, hπ⟩ := etaleLift_self (A := R) (R := R) T (s := 2) (by decide)
  have hkill := nilpotentSupport (A := R) (R := R) T (inferInstance : Module.Flat S R)
    1 1 (by decide) (by decide)
  have hkill₁ : ∀ a : R, a ∈ bIdeal T → ∀ y : structureModule T 1 1, a • y = 0 := by
    intro a ha y
    apply hkill a _ y
    simpa only [harity, zero_mul, zero_add, Nat.mul_one, pow_one] using ha
  have hsmooth : Smooth f := inferInstance
  refine ⟨T, hover, π, hsmooth, harity, hε, hideal, hπ,
    fun y a ↦ hkill₁ a (Ideal.pow_le_self (I := bIdeal T) (n := 2) (by decide) a.property) y,
    hnonzero, ?_⟩
  let P : SiteTriple f := ⟨R, 𝟙 _, inferInstance, hover, R, T, V₀⟩
  obtain ⟨e⟩ := structureSystem_self f hsmooth P 1 1
  let _ : Nontrivial (structureModule P.T (1 : ℕ+) (1 : ℕ+)) := hnonzero
  exact e.surjective.nontrivial

end Masullo.ADI.Globalization
