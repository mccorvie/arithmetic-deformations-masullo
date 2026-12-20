module

public import Masullo.AppendixA.AffineDiagram.ArithmeticFibre

/-! Arithmetic square for Complete, Lemma A.4.2.12, pp. 517–518.

Compare the two completions at fixed precision and prove degreewise exactness of
(A.4.2.17) after transporting both rational terms by a map with bounded denominators.
-/

noncomputable section
namespace Masullo.ADI.AffineDiagram.LastObjectComparison

open CategoryTheory Limits
open Masullo.ADII (h)
open Masullo.ADI.Primewise
open scoped TensorProduct
local notation "S" => Polynomial ℤ

section LastCompletionComparison
open AdicCompletion Submodule
variable (m : ℕ) (p : Nat.Primes)
local notation "U" => ModuleCat.restrictScalars (algebraMap S (Sm m))
local notation "V" => ModuleCat.restrictScalars (algebraMap S (AdicCompletion (phIdeal p S) S))
local notation "J" => phIdeal p S
local notation "I" => Ideal.span {(p.val : Sm m)}

private theorem last_mem_pow (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (p n : ℕ) (x : M) :
    x ∈ ((Ideal.span {(p : R)}) ^ n • ⊤ : Submodule R M) ↔ ∃ y, p ^ n • y = x := by
  simp only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul]

private theorem last_cofinal (M : Type) [AddCommGroup M] [Module S M] (P H : Ideal S)
    (n : ℕ) (hh : H ^ m • (⊤ : Submodule S M) = ⊥) :
    (P ⊔ H) ^ (n + m) • (⊤ : Submodule S M) ≤ P ^ n • (⊤ : Submodule S M) := by
  apply le_trans (Submodule.smul_mono_left (Ideal.sup_pow_add_le_pow_sup_pow
    («I» := P) («J» := H) (n := n) (m := m)))
  rw [Submodule.sup_smul, hh, sup_bot_eq]

/-- On a module over S/(hᵐ), the two filtrations interleave with a shift of m. -/
private theorem last_filtrations (M : ModuleCat.{0} (Sm m)) (n : ℕ) (x : M) :
    (x ∈ ((I) ^ n • ⊤ : Submodule (Sm m) M) → x ∈ ((J) ^ n • ⊤ : Submodule S (((U).obj M)))) ∧
    (x ∈ ((J) ^ (n + m) • ⊤ : Submodule S (((U).obj M))) → x ∈ ((I) ^ n • ⊤ : Submodule (Sm m) M)) := by
  let P : Ideal S := Ideal.span {(p.val : S)}
  let H : Ideal S := Ideal.span {h}
  have eq : phIdeal p S = P ⊔ H := Ideal.span_insert _ _
  have hp : x ∈ ((I) ^ n • ⊤ : Submodule (Sm m) M) ↔ x ∈ (P ^ n • ⊤ : Submodule S (((U).obj M))) := by
    exact (last_mem_pow (Sm m) M p.val n x).trans (last_mem_pow S ((U).obj M) p.val n x).symm
  have hh : H ^ m • (⊤ : Submodule S (((U).obj M))) = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]
    intro a ha y _
    rw [show H = Ideal.span {h} from rfl, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    change algebraMap S (Sm m) a • (y : M) = 0
    rw [show algebraMap S (Sm m) a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr ha), zero_smul]
  have hl : P ^ n • (⊤ : Submodule S ((U).obj M)) ≤ (J) ^ n • (⊤ : Submodule S ((U).obj M)) :=
    Submodule.smul_mono_left (Ideal.pow_right_mono (show P ≤ phIdeal p S by
      rw [eq]
      exact le_sup_left) n)
  exact ⟨fun h₁ ↦ hl (hp.mp h₁),
    fun h₂ ↦ hp.mpr (last_cofinal m ((U).obj M) P H n hh (eq ▸ h₂))⟩

/-- A p-adic Cauchy sequence is (p,h)-adic. In the reverse direction use the
subsequence at indices n + m, since hᵐ acts by zero. -/
private theorem last_complete_equiv (M : ModuleCat.{0} (Sm m)) :
    ∃ e : (U).obj ((pCompletion m p).obj M) ⟶ (V).obj ((phCompletion p).obj ((U).obj M)),
      IsIso e ∧ ∀ a : AdicCauchySequence I M,
        e (mk I M a) = mk J ((U).obj M) ⟨a.val, fun {i _} hij ↦ SModEq.sub_mem.mpr
          ((last_filtrations m p M i _).1 (SModEq.sub_mem.mp (a.property hij)))⟩ := by
  let : Module S M := Module.compHom M (algebraMap S (Sm m))
  let F (a : AdicCauchySequence I M) : AdicCauchySequence J (((U).obj M)) :=
    ⟨a.val, fun {i _} hij ↦ SModEq.sub_mem.mpr
      ((last_filtrations m p M i _).1 (SModEq.sub_mem.mp (a.property hij)))⟩
  let G (x : ((U).obj ((pCompletion m p).obj M))) := (mk_surjective I M x).choose
  have hG (x : ((U).obj ((pCompletion m p).obj M))) : mk I M (G x) = x := (mk_surjective I M x).choose_spec
  let f (x : ((U).obj ((pCompletion m p).obj M))) := mk J (((U).obj M)) (F (G x))
  have hf (a : AdicCauchySequence I M) : f (mk I M a) = mk J (((U).obj M)) (F a) := by
    apply AdicCompletion.ext
    intro i
    exact SModEq.sub_mem.mpr ((last_filtrations m p M i _).1 (SModEq.sub_mem.mp
      (congrArg (fun z : AdicCompletion I M ↦ z.val i) (hG (mk I M a)))))
  let e : ((U).obj ((pCompletion m p).obj M)) ⟶ ((V).obj ((phCompletion p).obj ((U).obj M))) := ModuleCat.ofHom
      (X := (U).obj ((pCompletion m p).obj M)) (Y := (V).obj ((phCompletion p).obj ((U).obj M))) {
    toFun := f
    map_add' := fun x y ↦ by
      obtain ⟨a, rfl⟩ := mk_surjective I M x
      obtain ⟨b, rfl⟩ := mk_surjective I M y
      exact (hf (a + b)).trans (congrArg₂ (· + ·) (hf a).symm (hf b).symm)
    map_smul' := fun r x ↦ by
      obtain ⟨a, rfl⟩ := mk_surjective I M x
      change f (algebraMap S (Sm m) r • mk I M a) = r • f (mk I M a)
      exact (hf (algebraMap S (Sm m) r • a)).trans (congrArg (r • ·) (hf a).symm) }
  refine ⟨e, (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩, hf⟩
  · apply (injective_iff_map_eq_zero e.hom).2
    intro x hx
    obtain ⟨a, rfl⟩ := mk_surjective I M x
    change f (mk I M a) = 0 at hx
    rw [hf] at hx
    exact mk_zero_of I M a ⟨0, fun n _ ↦ ⟨n + m, Nat.le_add_right _ _, n, le_rfl,
      (last_filtrations m p M n _).2 ((Submodule.Quotient.mk_eq_zero _).mp
        (congrArg (fun z : AdicCompletion J (((U).obj M)) ↦ z.val (n+m)) hx))⟩⟩
  · intro y
    obtain ⟨b, rfl⟩ := mk_surjective J (((U).obj M)) y
    let a : AdicCauchySequence I M := ⟨fun i ↦ b (i+m), fun {i j} hij ↦
      SModEq.sub_mem.mpr ((last_filtrations m p M i _).2
        (SModEq.sub_mem.mp (b.property (Nat.add_le_add_right hij m))))⟩
    refine ⟨mk I M a, (hf a).trans ?_⟩
    exact AdicCompletion.ext fun i ↦ (b.property (Nat.le_add_right i m)).symm

local notation "CC" => CochainComplex (ModuleCat (Sm m) : Type 1) ℕ
local notation "P" => (Functor.mapHomologicalComplex (phCompletion p) (ComplexShape.up ℕ))
local notation "V'" => (Functor.mapHomologicalComplex (V) (ComplexShape.up ℕ))
local notation "Kp" => (Functor.mapHomologicalComplex (pCompletion m p) (ComplexShape.up ℕ))

private theorem last_res_lift (K L : CC) (f : (resC m).obj K ⟶ (resC m).obj L) :
    ∃ g : K ⟶ L, (resC m).map g = f := by
  let g (r : ℕ) : K.X r ⟶ L.X r := ModuleCat.ofHom {
    toFun := f.f r
    map_add' := map_add (f.f r).hom
    map_smul' := fun s x ↦ by
      obtain ⟨t, rfl⟩ := algebraMap_Sm_surjective m s
      have ht := (f.f r).hom.map_smul t
      exact ht x }
  exact ⟨⟨g, fun i j _ ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.comm i j)) x)⟩,
    HomologicalComplex.hom_ext _ _ (fun _ ↦ rfl)⟩

private theorem last_comparison (K : CC) :
    ∃ e : (resC m).obj ((Kp).obj K) ⟶ (V').obj ((P).obj ((resC m).obj K)),
      IsIso e ∧ ∀ r (x : K.X r), e.f r ((pUnitC m p K).f r x) =
        AdicCompletion.of (phIdeal p S) (((resC m).obj K).X r) x := by
  choose a ha he using fun r ↦ last_complete_equiv m p (K.X r)
  let e : (resC m).obj ((Kp).obj K) ⟶ (V').obj ((P).obj ((resC m).obj K)) :=
    { f := a
      comm' := fun i j _ ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        obtain ⟨b, rfl⟩ := mk_surjective I (K.X i) x
        refine Eq.trans ?_ (he j (AdicCauchySequence.map I (K.d i j).hom b)).symm
        exact congrArg (((V').obj ((P).obj ((resC m).obj K))).d i j) (he i b) }
  have (i : ℕ) : IsIso (e.f i) := ha i
  exact ⟨e, HomologicalComplex.Hom.isIso_of_components _, fun i x ↦
    he i ⟨fun _ ↦ x, fun {_ _} _ ↦ rfl⟩⟩

/-- A quasi-isomorphism on (p,h)-completions with complete target factors as the
p-adic unit followed by a quasi-isomorphism over the precision ring. -/
public theorem exists_completed_factor {K L : CC} (f : K ⟶ L)
    (q : QuasiIso ((V').map ((P).map ((resC m).map f))))
    (l : (resC m).obj L ⟶ (V').obj ((P).obj ((resC m).obj L)))
    (hl : IsIso l)
    (hu : ∀ r (x : L.X r), l.f r x = AdicCompletion.of (phIdeal p S) (((resC m).obj L).X r) x) :
    ∃ j : (Kp).obj K ⟶ L, QuasiIso j ∧ pUnitC m p K ≫ j = f := by
  obtain ⟨e, he, he'⟩ := last_comparison m p K
  let a := (V').map ((P).map ((resC m).map f))
  obtain ⟨j, hj⟩ := last_res_lift m _ _ (e ≫ a ≫ inv l)
  refine ⟨j, (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.restrictScalars (algebraMap S (Sm m)))).1 ?_, ?_⟩
  · change QuasiIso ((resC m).map j)
    rw [hj]
    have : QuasiIso a := q
    infer_instance
  · have hw : (resC m).map (pUnitC m p K ≫ j) = (resC m).map f := by
      rw [Functor.map_comp, hj, ← cancel_mono l, Category.assoc, Category.assoc, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id]
      ext r x
      exact (congrArg (a.f r) (he' r x)).trans
        ((AdicCompletion.map_of _ (((resC m).map f).f r).hom x).trans (hu r (f.f r x)).symm)
    exact HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hw r)) x)

end LastCompletionComparison

section LastResidue
open AdicCompletion
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (p : ℕ)
local notation "I" => Ideal.span {(p : R)}

private theorem last_approx_p (y : AdicCompletion I M) (n : ℕ) :
    ∃ x z, AdicCompletion.of I M x = y + p ^ n • z := by
  obtain ⟨x, hx⟩ := ((I) ^ n • (⊤ : Submodule R M)).mkQ_surjective (eval I M n y)
  have hz : AdicCompletion.of I M x - y ∈ ((I) ^ n • ⊤ : Submodule R (AdicCompletion I M)) := by
    rw [pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker,
      _root_.map_sub, sub_eq_zero]
    exact hx
  obtain ⟨z, h⟩ := (last_mem_pow R _ p n _).mp hz
  exact ⟨x, z, by rw [h, add_sub_cancel]⟩

private theorem last_descend_p (x : M) (y : AdicCompletion I M)
    (h : AdicCompletion.of I M x = p • y) : ∃ z, x = p • z := by
  have hy : p • y ∈ ((I) ^ 1 • ⊤ : Submodule R (AdicCompletion I M)) :=
    (last_mem_pow R _ p 1 _).mpr ⟨y, by rw [pow_one]⟩
  have hx : x ∈ ((I) ^ 1 • ⊤ : Submodule R M) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change eval I M 1 (AdicCompletion.of I M x) = 0
    rw [h]
    exact pow_smul_top_le_ker_eval _ _ hy
  obtain ⟨z, hz⟩ := (last_mem_pow R M p 1 x).mp hx
  rw [pow_one] at hz
  exact ⟨z, hz.symm⟩

private theorem last_other_p {q : ℕ} (hq : p.Coprime q) :
    Function.Surjective (q • · : AdicCompletion I M → AdicCompletion I M) := by
  let A := AdicCompletion I R
  have hc : IsAdicComplete (Ideal.span {(p : A)}) A := by
    have hh : IsAdicComplete ((I).map (algebraMap R A)) A :=
      (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete
        (Submodule.fg_span_singleton _))
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at hh
  have h : IsCoprime (p : A) (q : A) := by
    simpa only [map_natCast] using hq.isCoprime.map (Int.castRingHom A)
  obtain ⟨a, b, h⟩ := h
  have hu : IsUnit (q : A) := by
    apply isUnit_of_mul_isUnit_right (x := b)
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    apply IsAdicComplete.le_jacobson (Ideal.span {(p : A)})
    rw [← h, sub_add_cancel_right]
    exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  intro x
  obtain ⟨y, hy⟩ := (hu.smul_bijective (β := AdicCompletion I M)).2 x
  exact ⟨y, (Nat.cast_smul_eq_nsmul A q y).symm.trans hy⟩

end LastResidue

section LastProduct
variable (m : ℕ)
local notation "C" => (ModuleCat (Sm m) : Type 1)
local notation "CC" => CochainComplex C ℕ
local notation "Cpl" p:arg => (Functor.mapHomologicalComplex (pCompletion m p) (ComplexShape.up ℕ))

private theorem last_tuple (K : Nat.Primes → CC) (r : ℕ) :
    Function.Bijective (fun x : (∏ᶜ K).X r ↦ fun p ↦ (Pi.π K p).f r x) := by
  let F := HomologicalComplex.eval C (.up ℕ) r
  let e := ModuleCat.piIsoPi (fun p ↦ (K p).X r)
  let c := piComparison F K
  have : IsIso c := inferInstanceAs (IsIso (piComparison F K))
  have ht : (fun x : (∏ᶜ K).X r ↦ fun p ↦ (Pi.π K p).f r x) = ⇑(c ≫ e.hom) := by
    funext x p
    have hi : c ≫ e.hom ≫ ModuleCat.ofHom (LinearMap.proj p) = (Pi.π K p).f r := by
      rw [ModuleCat.piIsoPi_hom_ker_subtype]
      exact piComparison_comp_π F K p
    exact congrArg (fun g : (∏ᶜ K).X r ⟶ (K p).X r ↦ g x) hi.symm
  rw [ht]
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

/-- The diagonal into the product of completions induces a bijection modulo each prime. -/
private theorem last_mod_prime (L : CC) (r : ℕ) (p : ℕ) (hp : p.Prime) :
    let K := fun q ↦ (Cpl q).obj L
    let u : L ⟶ ∏ᶜ K := Pi.lift (fun q ↦ pUnitC m q L)
    (∀ y, ∃ x z, u.f r x = y + p • z) ∧
      (∀ x y, u.f r x = p • y → ∃ z, x = p • z) := by
  intro K u
  let qp : Nat.Primes := ⟨p, hp⟩
  let π := fun q ↦ (Pi.π K q).f r
  have hu (q) (x : L.X r) : π q (u.f r x) = (pUnitC m q L).f r x :=
    congrArg (fun a : L.X r ⟶ (K q).X r ↦ a x) (HomologicalComplex.congr_hom
      (Pi.lift_comp_π (fun q ↦ pUnitC m q L) q) r)
  constructor
  · intro y
    obtain ⟨x, z, hz⟩ := last_approx_p (R := Sm m) (M := L.X r) p (π qp y) 1
    rw [pow_one] at hz
    have h (q : Nat.Primes) : ∃ w : (K q).X r, π q (u.f r x) = π q y + p • w := by
      rw [hu]
      by_cases hq : q = qp
      · subst q
        exact ⟨z, hz⟩
      · have hc := (Nat.coprime_primes q.prop hp).mpr (fun h ↦ hq (Subtype.ext h))
        obtain ⟨w, hw⟩ := last_other_p (R := Sm m) (M := L.X r) q.val hc
          ((pUnitC m q L).f r x - π q y)
        exact ⟨w, (eq_add_of_sub_eq' hw.symm)⟩
    choose w hw using h
    obtain ⟨b, hb⟩ := (last_tuple m K r).2 w
    refine ⟨x, b, (last_tuple m K r).1 (funext fun q ↦ ?_)⟩
    change π q (u.f r x) = π q (y + p • b)
    rw [map_add, map_nsmul, hw, show π q b = w q from congrFun hb q]
  · intro x y h
    exact last_descend_p (R := Sm m) (M := L.X r) p x (π qp y)
      ((hu qp x).symm.trans ((congrArg (π qp) h).trans (map_nsmul (π qp).hom p y)))

private theorem last_rat_bij (M : C) (n : ℕ) (hn : n ≠ 0) :
    Function.Bijective (n • · : (ratC m).obj M → (ratC m).obj M) := by
  let e := TensorProduct.comm ℤ M ℚ
  have h : Function.Bijective (fun x : ℚ ⊗[ℤ] M ↦ n • x) := by
    simp only [← Nat.cast_smul_eq_nsmul ℚ]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)).smul_bijective
  have h' : Function.Bijective (fun x : M ⊗[ℤ] ℚ ↦ n • x) := by
    have hc := e.symm.bijective.comp (h.comp e.bijective)
    simpa only [Function.comp_def, ← map_nsmul, LinearEquiv.symm_apply_apply] using hc
  exact h'

private theorem last_rat_clear (M : C) (x : (ratC m).obj M) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ y, n • x = (ratUnit m).app M y := by
  let c := TensorProduct.comm ℤ M ℚ
  let u := TensorProduct.mk ℤ ℚ M 1
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ) u (c x)
  have hz : (s : ℤ) • x = (ratUnit m).app M y := by
    apply c.injective
    exact (map_zsmul c _ _).trans (hs.trans (TensorProduct.comm_tmul ℤ M ℚ y 1).symm)
  refine ⟨s.val.natAbs, Int.natAbs_ne_zero.mpr (nonZeroDivisors.coe_ne_zero s), ?_⟩
  rcases Int.natAbs_eq_iff.mp (rfl : s.val.natAbs = s.val.natAbs) with h | h
  · exact ⟨y, by rwa [← natCast_zsmul, ← h]⟩
  · exact ⟨-y, by rw [h, neg_smul, natCast_zsmul] at hz; rw [map_neg, ← hz, neg_neg]⟩

end LastProduct

section LastScaled

private theorem last_scaled_inverse {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (F : M →ₗ[R] N) (n : ℕ)
    (hi : Function.Injective F) (hs : ∀ y, ∃ x, F x = n • y) :
    ∃ G : N →ₗ[R] M, G.comp F = n • LinearMap.id ∧ F.comp G = n • LinearMap.id := by
  choose g hg using hs
  let G : N →ₗ[R] M := {
    toFun := g
    map_add' := fun x y ↦ hi (by rw [hg, smul_add, map_add, hg, hg])
    map_smul' := fun a x ↦ hi (by rw [hg, map_smul, hg, smul_comm]; rfl) }
  have hG (y) : F (G y) = n • y := hg _
  refine ⟨G, LinearMap.ext fun x ↦ hi ?_, LinearMap.ext hG⟩
  exact (hG (F x)).trans (map_nsmul F n x).symm

/-- A common bound for the cokernel passes to completions using a scaled inverse. -/
private theorem last_complete_scaled {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (F : M →ₗ[R] N) (n : ℕ) (hn : n ≠ 0)
    (hi : Function.Injective F) (hs : ∀ y, ∃ x, F x = n • y) (I : Ideal R)
    (hM : Module.IsTorsionFree ℤ (AdicCompletion I M)) :
    Function.Injective (AdicCompletion.map I F) ∧
      ∀ y, ∃ x, AdicCompletion.map I F x = n • y := by
  obtain ⟨G, hl, hr⟩ := last_scaled_inverse F n hi hs
  have : HasUniqueDiv (AdicCompletion I M) := HasUniqueDiv.of_isTorsionFree ℤ _
  constructor
  · intro x y h
    apply nsmul_right_injective hn
    have h' := congrArg (AdicCompletion.map I G) h
    rwa [AdicCompletion.map_comp_apply, AdicCompletion.map_comp_apply, hl, map_nsmul,
      AdicCompletion.map_id, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at h'
  · intro y
    refine ⟨AdicCompletion.map I G y, ?_⟩
    rw [AdicCompletion.map_comp_apply, hr, map_nsmul, AdicCompletion.map_id,
      LinearMap.smul_apply, LinearMap.id_apply]

/-- Additive maps between p-completions agree once they agree on the original module. -/
private theorem last_dense_p {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (p : ℕ)
    (f g : AdicCompletion (Ideal.span {(p : R)}) M →+ AdicCompletion (Ideal.span {(p : R)}) N)
    (h : ∀ x, f (AdicCompletion.of _ _ x) = g (AdicCompletion.of _ _ x)) : f = g := by
  let I := Ideal.span {(p : R)}
  ext x n
  obtain ⟨y, z, hz⟩ := last_approx_p p x n
  have he := h y
  rw [hz, map_add, map_nsmul, map_add, map_nsmul] at he
  have hc (v : AdicCompletion I N) : AdicCompletion.eval I N n (p ^ n • v) = 0 :=
    AdicCompletion.pow_smul_top_le_ker_eval I n ((last_mem_pow R _ p n _).mpr ⟨v, rfl⟩)
  have ht := congrArg (AdicCompletion.eval I N n) he
  rw [map_add, map_add, hc, hc, add_zero, add_zero] at ht
  exact ht

variable (m : ℕ)
local notation "C" => (ModuleCat (Sm m) : Type 1)
local notation "CC" => CochainComplex C ℕ
local notation "Cpl" p:arg => (Functor.mapHomologicalComplex (pCompletion m p) (ComplexShape.up ℕ))

private theorem last_scaled_bound {M N : C} (F : M ⟶ N) (t : M ⟶ (ratC m).obj N)
    (c b : ℕ)
    (hi : Function.Injective F) (hs : ∀ y, ∃ x, F x = b • y)
    (ht : ∀ x, c • t x = (ratUnit m).app N (F x))
    (hu : Function.Injective ((ratUnit m).app N)) :
    Function.Injective t ∧ ∀ y : N, ∃ x, t x = b • (ratUnit m).app N y := by
  constructor
  · intro x y h
    apply hi
    apply hu
    rw [← ht, ← ht, h]
  · intro y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨c • x, by rw [map_nsmul, ht, hx, map_nsmul]⟩

/-- After clearing the evaluation denominator, equality on the uncompleted module
determines the comparison on the entire completion. -/
private theorem last_extend_scaled (p : Nat.Primes) {M N : C} (F : M ⟶ N)
    (v : (pCompletion m p).obj M ⟶ (ratC m).obj ((pCompletion m p).obj N))
    (c : ℕ)
    (h : ∀ x, c • v (AdicCompletion.of (Ideal.span {(p.val : Sm m)}) M x) =
      (ratUnit m).app ((pCompletion m p).obj N) (AdicCompletion.of (Ideal.span {(p.val : Sm m)}) N (F x)))
    (hu : Function.Injective ((ratUnit m).app ((pCompletion m p).obj N)))
    (n : ℕ) (hn : n ≠ 0)
    (g : (pCompletion m p).obj M ⟶ (pCompletion m p).obj N)
    (hg : ∀ x, n • v x = (ratUnit m).app ((pCompletion m p).obj N) (g x)) :
    ∀ x, c • v x = (ratUnit m).app ((pCompletion m p).obj N) (((pCompletion m p).map F) x) := by
  let I := Ideal.span {(p.val : Sm m)}
  let f := (pCompletion m p).map F
  let u := (ratUnit m).app ((pCompletion m p).obj N)
  have hh (x : M) : c • g (AdicCompletion.of I M x) = n • f (AdicCompletion.of I M x) := by
    apply hu
    have hf : f (AdicCompletion.of I M x) = AdicCompletion.of I N (F x) :=
      AdicCompletion.map_of I F.hom x
    let y : (pCompletion m p).obj M := AdicCompletion.of I M x
    exact (map_nsmul u.hom c (g y)).trans ((congrArg (c • ·) (hg y).symm).trans
      ((smul_comm c n (v y)).trans ((congrArg (n • ·) ((h x).trans (congrArg u hf.symm))).trans
        (map_nsmul u.hom n (f y)).symm)))
  have he : c • g.hom.toAddMonoidHom = n • f.hom.toAddMonoidHom :=
    last_dense_p (R := Sm m) (M := M) (N := N) p.val _ _ hh
  intro x
  apply (last_rat_bij m _ n hn).1
  have he' : c • g x = n • f x := DFunLike.congr_fun he x
  change n • (c • v x) = n • u (f x)
  rw [smul_comm, hg]
  exact (map_nsmul u.hom c (g x)).symm.trans ((congrArg u he').trans (map_nsmul u.hom n (f x)))

/-- The same integer b that kills the integral cokernel works on each completed term.
Here n from the evaluation bound is used only to compare two integral maps by density. -/
private theorem last_prime_scaled {L D : CC} (F : L ⟶ D) (t : L ⟶ (ratCC m).obj D)
    (p : Nat.Primes) (v : (Cpl p).obj L ⟶ (ratCC m).obj ((Cpl p).obj D))
    (hv : pUnitC m p L ≫ v = t ≫ (ratCC m).map (pUnitC m p D))
    (hg : ∃ n : ℕ, n ≠ 0 ∧ ∃ g : (Cpl p).obj L ⟶ (Cpl p).obj D,
      (n : ℤ) • v = g ≫ ratUnitC m _)
    (r c b : ℕ) (hb : b ≠ 0)
    (hi : Function.Injective (F.f r)) (hs : ∀ y, ∃ x, F.f r x = b • y)
    (ht : ∀ x, c • t.f r x = (ratUnitC m D).f r (F.f r x))
    (hu : Function.Injective ((ratUnitC m ((Cpl p).obj D)).f r))
    (hL : Module.IsTorsionFree ℤ (((Cpl p).obj L).X r)) :
    Function.Injective (v.f r) ∧ ∀ y, ∃ x, v.f r x = b • (ratUnitC m ((Cpl p).obj D)).f r y := by
  let a := (pCompletion m p).map (F.f r)
  obtain ⟨hi', hs'⟩ := last_complete_scaled (F.f r).hom b hb hi hs
    (Ideal.span {(p.val : Sm m)}) hL
  refine last_scaled_bound m a (v.f r) c b hi' hs' ?_ hu
  obtain ⟨n, hn, g, hg⟩ := hg
  refine last_extend_scaled m p (F.f r) (v.f r) c ?_ hu n hn (g.f r) ?_
  · intro x
    let d := ((ratCC m).map (pUnitC m p D)).f r
    have hv' : v.f r ((pUnitC m p L).f r x) = d (t.f r x) :=
      congrArg (fun a : L.X r ⟶ _ ↦ a x) (HomologicalComplex.congr_hom hv r)
    exact (congrArg (c • ·) hv').trans ((map_nsmul d.hom c _).symm.trans (congrArg d (ht x)))
  · intro x
    have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.congr_hom hg r)) x
    exact (natCast_zsmul (v.f r x) n).symm.trans he

end LastScaled

section LastProductBound
variable (m : ℕ)
local notation "C" => (ModuleCat (Sm m) : Type 1)
local notation "CC" => CochainComplex C ℕ

/-- The same integer clears every component, so the lifts form an integral tuple. -/
private theorem last_product_bound {K D : Nat.Primes → CC}
    (e : ∏ᶜ K ⟶ (ratCC m).obj (∏ᶜ D)) (v : ∀ p, K p ⟶ (ratCC m).obj (D p))
    (hm : Mono (piComparison (ratCC m) D))
    (he : e ≫ piComparison (ratCC m) D = Limits.Pi.map v)
    (r b : ℕ)
    (hv : ∀ p, Function.Injective ((v p).f r) ∧
      ∀ y, ∃ x, (v p).f r x = b • (ratUnitC m (D p)).f r y) :
    Function.Injective (e.f r) ∧ ∀ y, ∃ x, e.f r x = b • (ratUnitC m (∏ᶜ D)).f r y := by
  let d := fun p ↦ (ratCC m).map (Pi.π D p)
  have h (p) (x : (∏ᶜ K).X r) :
      (d p).f r (e.f r x) = (v p).f r ((Pi.π K p).f r x) := by
    have h' : e ≫ d p = Pi.π K p ≫ v p := by
      dsimp only [d]
      rw [← piComparison_comp_π, ← Category.assoc, he, Limits.Pi.map_π]
    exact congrArg (fun a : (∏ᶜ K).X r ⟶ _ ↦ a x) (HomologicalComplex.congr_hom h' r)
  constructor
  · intro x y hxy
    exact (last_tuple m K r).1 (funext fun p ↦ (hv p).1
      ((h p x).symm.trans ((congrArg ((d p).f r) hxy).trans (h p y))))
  · intro y
    choose x hx using fun p ↦ (hv p).2 ((Pi.π D p).f r y)
    obtain ⟨z, hz⟩ := (last_tuple m K r).2 x
    refine ⟨z, (ModuleCat.mono_iff_injective ((piComparison (ratCC m) D).f r)).mp
      inferInstance ?_⟩
    apply (last_tuple m (fun p ↦ (ratCC m).obj (D p)) r).1
    funext p
    let a := (Pi.π (fun p ↦ (ratCC m).obj (D p)) p).f r
    have ha (w) : a ((piComparison (ratCC m) D).f r w) = (d p).f r w :=
      congrArg (fun f : ((ratCC m).obj (∏ᶜ D)).X r ⟶ _ ↦ f w)
        (HomologicalComplex.congr_hom (piComparison_comp_π (ratCC m) D p) r)
    refine (ha _).trans (Eq.trans ?_ (ha _).symm)
    rw [h, show (Pi.π K p).f r z = x p from congrFun hz p, hx, map_nsmul]
    rfl

private theorem last_bound_rational {L D : C} (v : L ⟶ (ratC m).obj D)
    (b : ℕ) (hb : b ≠ 0)
    (h : ∀ y, ∃ x, v x = b • (ratUnit m).app D y) :
    ∀ w, ∃ n : ℕ, n ≠ 0 ∧ ∃ y, n • w = v y := by
  intro w
  obtain ⟨n, hn, z, hz⟩ := last_rat_clear m D w
  obtain ⟨x, hx⟩ := h z
  exact ⟨b * n, mul_ne_zero hb hn, x, by rw [mul_smul, hz, hx]⟩

end LastProductBound

section Arithmetic
variable {L P A W : Type} [AddCommGroup L] [AddCommGroup P] [AddCommGroup A] [AddCommGroup W]

/-- Congruences modulo primes suffice for both directions of the arithmetic square. -/
private theorem last_mod_nat (u : L →+ P)
    (hi : ∀ n : ℕ, n ≠ 0 → Function.Injective (n • · : P → P))
    (hp : ∀ p : ℕ, p.Prime →
      (∀ y, ∃ x z, u x = y + p • z) ∧ (∀ x y, u x = p • y → ∃ z, x = p • z))
    (n : ℕ) : n ≠ 0 →
      (∀ y, ∃ x z, u x = y + n • z) ∧ (∀ x y, u x = n • y → ∃ z, x = n • z) := by
  induction n using Nat.recOnMul with
  | zero => exact fun h ↦ (h rfl).elim
  | one =>
    intro _
    refine ⟨fun y ↦ ⟨0, -y, ?_⟩, fun x _ _ ↦ ⟨x, (one_smul _ _).symm⟩⟩
    rw [map_zero, one_smul, add_neg_cancel]
  | prime p h => exact fun _ ↦ hp p h
  | mul a b ha hb =>
    intro h
    have h₁ := left_ne_zero_of_mul h
    obtain ⟨sa, ia⟩ := ha h₁
    obtain ⟨sb, ib⟩ := hb (right_ne_zero_of_mul h)
    constructor
    · intro y
      obtain ⟨x, z, hz⟩ := sa y
      obtain ⟨x', z', hz'⟩ := sb z
      refine ⟨x - a • x', -z', ?_⟩
      rw [map_sub, map_nsmul, hz, hz', smul_add, mul_smul, smul_neg, smul_neg]
      abel
    · intro x y hxy
      rw [mul_smul] at hxy
      obtain ⟨x', rfl⟩ := ia x _ hxy
      rw [map_nsmul] at hxy
      obtain ⟨z, rfl⟩ := ib x' y (hi a h₁ hxy)
      exact ⟨z, (mul_smul _ _ _).symm⟩

/-- The arithmetic sequence with the two rational corners already transported by Taylor. -/
private theorem last_arithmetic (u : L →+ P) (t : L →+ A) (e : P →+ W) (d : A →+ W)
    (comm : ∀ x, d (t x) = e (u x))
    (hti : Function.Injective t) (hei : Function.Injective e)
    (ht : ∀ a, ∃ n : ℕ, n ≠ 0 ∧ ∃ x, n • a = t x)
    (he : ∀ w, ∃ n : ℕ, n ≠ 0 ∧ ∃ y, n • w = e y)
    (ha : ∀ n : ℕ, n ≠ 0 → Function.Bijective (n • · : A → A))
    (hw : ∀ n : ℕ, n ≠ 0 → Function.Injective (n • · : W → W))
    (hp : ∀ p : ℕ, p.Prime →
      (∀ y, ∃ x z, u x = y + p • z) ∧ (∀ x y, u x = p • y → ∃ z, x = p • z)) :
    Function.Injective (fun x ↦ (t x, u x)) ∧
    Function.Exact (fun x ↦ (t x, u x)) (fun z ↦ d z.1 - e z.2) ∧
    Function.Surjective (fun z : A × P ↦ d z.1 - e z.2) := by
  have hi (n : ℕ) (hn : n ≠ 0) : Function.Injective (n • · : P → P) := by
    intro x y hxy
    apply hei
    apply hw n hn
    exact (map_nsmul e n x).symm.trans ((congrArg e hxy).trans (map_nsmul e n y))
  refine ⟨fun _ _ h ↦ hti (congrArg Prod.fst h), ?_, ?_⟩
  · rintro ⟨a, b⟩
    change d a - e b = 0 ↔ ∃ x, (t x, u x) = (a, b)
    rw [sub_eq_zero]
    constructor
    · intro hab
      obtain ⟨n, hn, x, hx⟩ := ht a
      have hu : u x = n • b := hei (by rw [← comm, ← hx, map_nsmul, hab, map_nsmul])
      obtain ⟨z, rfl⟩ := (last_mod_nat u hi hp n hn).2 x b hu
      rw [map_nsmul] at hu hx
      exact ⟨z, Prod.ext ((ha n hn).1 hx.symm) (hi n hn hu)⟩
    · rintro ⟨x, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact comm x
  · intro w
    obtain ⟨n, hn, y, hy⟩ := he w
    obtain ⟨x, z, hz⟩ := (last_mod_nat u hi hp n hn).1 y
    obtain ⟨a, ha'⟩ := (ha n hn).2 (t x)
    refine ⟨(a, z), hw n hn ?_⟩
    change n • a = t x at ha'
    change n • (d a - e z) = n • w
    rw [smul_sub, ← map_nsmul, ha', comm, hz, map_add, map_nsmul, hy, add_sub_cancel_right]

end Arithmetic

section LastExact
variable (m : ℕ)
local notation "C" => (ModuleCat (Sm m) : Type 1)
local notation "CC" => CochainComplex C ℕ
local notation "Cpl" p:arg => (Functor.mapHomologicalComplex (pCompletion m p) (ComplexShape.up ℕ))

private theorem last_biprod {A P : CC} (r : ℕ) :
    Function.Bijective (fun x : (A ⊞ P).X r ↦
      ((biprod.fst : A ⊞ P ⟶ A).f r x, (biprod.snd : A ⊞ P ⟶ P).f r x)) := by
  let f := (biprod.fst : A ⊞ P ⟶ A)
  let g := (biprod.snd : A ⊞ P ⟶ P)
  let i := (biprod.inl : A ⟶ A ⊞ P)
  let j := (biprod.inr : P ⟶ A ⊞ P)
  let s := fun z : A.X r × P.X r ↦ i.f r z.1 + j.f r z.2
  have h (x : (A ⊞ P).X r) : s (f.f r x, g.f r x) = x :=
    congrArg (fun k : (A ⊞ P).X r ⟶ _ ↦ k x)
      (HomologicalComplex.congr_hom (biprod.total (X := A) (Y := P)) r)
  refine ⟨Function.LeftInverse.injective (g := s) h, fun z ↦ ⟨s z, ?_⟩⟩
  change (f.f r (i.f r z.1 + j.f r z.2), g.f r (i.f r z.1 + j.f r z.2)) = z
  simp only [map_add, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, f, g, i, j,
    biprod.inl_fst, biprod.inr_fst, biprod.inl_snd, biprod.inr_snd,
    HomologicalComplex.id_f, HomologicalComplex.zero_f, ModuleCat.id_apply]
  change (z.1 + 0, 0 + z.2) = z
  rw [add_zero, zero_add]

private theorem last_short_exact {L P A W : CC} (u : L ⟶ P) (t : L ⟶ A) (e : P ⟶ W)
    (d : A ⟶ W) (hz : biprod.lift t u ≫ biprod.desc d (-e) = 0)
    (h : ∀ r, Function.Injective (t.f r) ∧ Function.Injective (e.f r) ∧
      (∀ a, ∃ n : ℕ, n ≠ 0 ∧ ∃ x, n • a = t.f r x) ∧
      (∀ w, ∃ n : ℕ, n ≠ 0 ∧ ∃ y, n • w = e.f r y) ∧
      (∀ n : ℕ, n ≠ 0 → Function.Bijective (n • · : A.X r → A.X r)) ∧
      (∀ n : ℕ, n ≠ 0 → Function.Injective (n • · : W.X r → W.X r)) ∧
      (∀ p : ℕ, p.Prime →
        (∀ y, ∃ x z, u.f r x = y + p • z) ∧ (∀ x y, u.f r x = p • y → ∃ z, x = p • z))) :
    (ShortComplex.mk (biprod.lift t u) (biprod.desc d (-e)) hz).ShortExact := by
  have hc : t ≫ d = u ≫ e := by
    rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero] at hz
    exact hz
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro r
  obtain ⟨hti, hei, ht, he, ha, hw, hp⟩ := h r
  obtain ⟨hi, hker, hs⟩ := last_arithmetic (u.f r).hom.toAddMonoidHom (t.f r).hom.toAddMonoidHom
    (e.f r).hom.toAddMonoidHom (d.f r).hom.toAddMonoidHom
    (fun x ↦ congrArg (fun k : L.X r ⟶ W.X r ↦ k x) (HomologicalComplex.congr_hom hc r))
    hti hei ht he ha hw hp
  let φ := fun x : (A ⊞ P).X r ↦
    ((biprod.fst : A ⊞ P ⟶ A).f r x, (biprod.snd : A ⊞ P ⟶ P).f r x)
  have hφ : Function.Bijective φ := last_biprod m r
  have hf (x) : φ ((biprod.lift t u).f r x) = (t.f r x, u.f r x) :=
    Prod.ext (congrArg (fun k : L.X r ⟶ A.X r ↦ k x)
      (HomologicalComplex.congr_hom (biprod.lift_fst t u) r))
      (congrArg (fun k : L.X r ⟶ P.X r ↦ k x) (HomologicalComplex.congr_hom (biprod.lift_snd t u) r))
  have hg (x) : (biprod.desc d (-e)).f r x = d.f r (φ x).1 - e.f r (φ x).2 := by
    rw [biprod.desc_eq, sub_eq_add_neg]
    rfl
  apply ModuleCat.shortComplex_shortExact
  · intro x
    change (biprod.desc d (-e)).f r x = 0 ↔ ∃ y, (biprod.lift t u).f r y = x
    rw [hg]
    exact (hker (φ x)).trans (exists_congr fun y ↦
      (iff_of_eq (congrArg (· = φ x) (hf y).symm)).trans hφ.1.eq_iff)
  · intro x y hxy
    exact hi ((hf x).symm.trans ((congrArg φ hxy).trans (hf y)))
  · intro w
    obtain ⟨z, hz⟩ := hs w
    obtain ⟨x, rfl⟩ := hφ.2 z
    exact ⟨x, (hg x).trans hz⟩

/-- Exactness of the arithmetic sequence after changing the two rational entries.
The integral comparison F represents c times the rational map t and has cokernel killed
by b. The maps v on completions extend t and have integral multiples. Their product e
takes values in the rationalization of the product. -/
public theorem arithmetic_shortExact {L D : CC} (F : L ⟶ D) (t : L ⟶ (ratCC m).obj D)
    (c b : ℕ) (hb : b ≠ 0)
    (hi : ∀ r, Function.Injective (F.f r))
    (hs : ∀ r y, ∃ x, F.f r x = b • y)
    (ht : ∀ r x, c • t.f r x = (ratUnitC m D).f r (F.f r x))
    (hu : ∀ r, Function.Injective ((ratUnitC m D).f r))
    (hu' : ∀ p r, Function.Injective ((ratUnitC m ((Cpl p).obj D)).f r))
    (hL : ∀ p r, Module.IsTorsionFree ℤ (((Cpl p).obj L).X r))
    (v : ∀ p, (Cpl p).obj L ⟶ (ratCC m).obj ((Cpl p).obj D))
    (hv : ∀ p, pUnitC m p L ≫ v p = t ≫ (ratCC m).map (pUnitC m p D))
    (hg : ∀ p, ∃ n : ℕ, n ≠ 0 ∧ ∃ g : (Cpl p).obj L ⟶ (Cpl p).obj D,
      (n : ℤ) • v p = g ≫ ratUnitC m _)
    (e : (∏ᶜ fun p ↦ (Cpl p).obj L) ⟶ (ratCC m).obj (∏ᶜ fun p ↦ (Cpl p).obj D))
    (d : (ratCC m).obj D ⟶ (ratCC m).obj (∏ᶜ fun p ↦ (Cpl p).obj D))
    (hm : Mono (piComparison (ratCC m) (fun p ↦ (Cpl p).obj D)))
    (he : e ≫ piComparison (ratCC m) (fun p ↦ (Cpl p).obj D) = Limits.Pi.map v)
    (hz : biprod.lift t (Pi.lift fun p ↦ pUnitC m p L) ≫ biprod.desc d (-e) = 0) :
    (ShortComplex.mk (biprod.lift t (Pi.lift fun p ↦ pUnitC m p L))
      (biprod.desc d (-e)) hz).ShortExact := by
  apply last_short_exact
  intro r
  obtain ⟨hti, hts⟩ := last_scaled_bound m (F.f r) (t.f r) c b (hi r) (hs r) (ht r) (hu r)
  obtain ⟨hei, hes⟩ := last_product_bound m e v hm he r b (fun p ↦
    last_prime_scaled m F t p (v p) (hv p) (hg p) r c b hb (hi r) (hs r) (ht r) (hu' p r) (hL p r))
  exact ⟨hti, hei, last_bound_rational m (t.f r) b hb hts, last_bound_rational m (e.f r) b hb hes,
    last_rat_bij m (D.X r), fun n hn ↦ (last_rat_bij m _ n hn).1, last_mod_prime m L r⟩

end LastExact

end Masullo.ADI.AffineDiagram.LastObjectComparison
