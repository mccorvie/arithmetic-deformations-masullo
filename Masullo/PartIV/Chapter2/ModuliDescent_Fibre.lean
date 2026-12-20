module

public import Masullo.PartIV.Chapter2.Groupoids
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.PowerSeries.Basic
import Masullo.PartIV.Chapter2.ModuliDescent_Fibre_Imports

/-! Algebraic helpers for the global module descent in Complete IV.2.2.2, Proposition
IV.2.2.2.2 (`sht:descent`), p. 414. The special-fibre Čech complex is computed by
ordinary tensor products. Faithful flatness descends the fibre module and supplies
corrections for lifting invariant sections along powers of the formal parameter. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas.CompletedDescent

open CategoryTheory
open scoped TensorProduct

section ComparisonDescent

variable {A A' A'' : Type*} [CommRing A] [CommRing A'] [CommRing A'']
    {a : A →+* A'} {p q : A' →+* A''}
    {M : Type*} [AddCommGroup M] [Module A M]

/-- Canonical comparison of the two iterated scalar extensions along equal composite ring maps. -/
@[expose] def pairEquiv (ha : p.comp a = q.comp a) (M : Type*) [AddCommGroup M] [Module A M] :
    PullbackModule p (PullbackModule a M) ≃ₗ[A''] PullbackModule q (PullbackModule a M) :=
  ((PullbackModule.compEquiv a p M).trans (PullbackModule.congr ha M)).trans
    (PullbackModule.compEquiv a q M).symm

private theorem pairEquiv_tmul (ha : p.comp a = q.comp a) (x : A'') (y : A') (m : M) :
    pairEquiv ha M (PullbackModule.tmul p x (PullbackModule.tmul a y m)) =
      PullbackModule.tmul q (x * p y) (PullbackModule.tmul a 1 m) := by
  simp only [pairEquiv, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul]

end ComparisonDescent
section InvariantLifts

variable {A S B C : Type*} [CommRing A] [CommRing S] [CommRing B] [CommRing C]
    {M : Type*} [AddCommGroup M] [Module B M] {p q : B →+* C}

-- Projectivity makes pointwise lifts of invariant sections simultaneous and linear.
private theorem linear_invariant_lift {P : Type*} [AddCommGroup P] [Module A P]
    [Module.Projective A P] {a : A →+* B} (ha : p.comp a = q.comp a)
    (δ : PullbackModule p M ≃ₗ[C] PullbackModule q M) (N : Submodule B M)
    (v : P →ₛₗ[a] M ⧸ N)
    (hv : ∀ x, ∃ y, N.mkQ y = v x ∧
      δ (PullbackModule.toBase p M y) = PullbackModule.toBase q M y) :
    ∃ u : P →ₛₗ[a] M, ∀ x, N.mkQ (u x) = v x ∧
      δ (PullbackModule.toBase p M (u x)) = PullbackModule.toBase q M (u x) := by
  let := Module.compHom M a
  let L : Submodule A (P × M) :=
    { carrier := {z | N.mkQ z.2 = v z.1 ∧
        δ (PullbackModule.toBase p M z.2) = PullbackModule.toBase q M z.2}
      zero_mem' := by simp only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, map_zero, and_self]
      add_mem' := by
        intro x y hx hy
        exact ⟨(map_add N.mkQ _ _).trans (by rw [hx.1, hy.1, Prod.fst_add, map_add]),
          (congrArg δ (map_add (PullbackModule.toBase p M) _ _)).trans
            (by rw [map_add, hx.2, hy.2, Prod.snd_add, map_add])⟩
      smul_mem' := by
        intro r z hz
        have he : p (a r) = q (a r) := RingHom.congr_fun ha r
        change N.mkQ (a r • z.2) = v (r • z.1) ∧
          δ (PullbackModule.toBase p M (a r • z.2)) = PullbackModule.toBase q M (a r • z.2)
        rw [map_smul, hz.1, map_smulₛₗ, map_smulₛₗ, map_smul, hz.2, he, map_smulₛₗ]
        exact ⟨rfl, rfl⟩ }
  let π := (LinearMap.fst A P M).comp L.subtype
  have hs : Function.Surjective π := fun x => by
    obtain ⟨y, hy⟩ := hv x
    exact ⟨⟨(x, y), hy⟩, rfl⟩
  obtain ⟨s, h⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let g := (LinearMap.snd A P M).comp (L.subtype.comp s)
  refine ⟨⟨g.toAddHom, fun r x => g.map_smul r x⟩, fun x => ?_⟩
  have hx : (s x).val.1 = x := DFunLike.congr_fun h x
  exact ⟨(s x).property.1.trans (congrArg v hx), (s x).property.2⟩

private theorem invariant_lift_bijective {r : ℕ} (P : Vect A r)
    [Module.Finite B M] [Module.Projective B M]
    (hr : ∀ x, Module.rankAtStalk (R := B) M x = r)
    {a : A →+* B} (I : Ideal B) (hI : I ≤ Ring.jacobson B)
    (u : P.carrier →ₛₗ[a] M)
    (hs : Submodule.span B (Set.range fun x =>
      (I • (⊤ : Submodule B M)).mkQ (u x)) = ⊤) :
    Function.Bijective (PullbackModule.liftSemi a (RingHom.id B) u) := by
  let V := (Vect.pullback a r).obj P
  have : Module.Finite B (PullbackModule a P.carrier) := V.finite
  have : Module.Projective B (PullbackModule a P.carrier) := V.projective
  let g := PullbackModule.liftSemi a (RingHom.id B) u
  refine Module.bijective_of_surjective_of_rankAtStalk_eq (φ := g) ?_
    (fun m _ => (V.rank_eq ⟨m, inferInstance⟩).trans (hr _).symm)
  apply LinearMap.surjective_of_surjective_comp_mkQ g I hI
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← hs, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  refine ⟨PullbackModule.tmul a 1 x, ?_⟩
  simp only [LinearMap.comp_apply, g, PullbackModule.liftSemi_tmul, map_one, one_smul]

private theorem invariant_lift_comm {P : Type*} [AddCommGroup P] [Module A P]
    {f : S →+* B} (i : A →+* S) (h : p.comp f = q.comp f)
    (δ : PullbackModule p M ≃ₗ[C] PullbackModule q M)
    (e : PullbackModule f (PullbackModule i P) ≃ₗ[B] M)
    (he : ∀ x, δ (PullbackModule.tmul p 1 (e (PullbackModule.tmul f 1
        (PullbackModule.tmul i 1 x)))) =
      PullbackModule.tmul q 1 (e (PullbackModule.tmul f 1 (PullbackModule.tmul i 1 x)))) :
    (PullbackModule.mapEquiv p e).trans δ =
      (pairEquiv h (PullbackModule i P)).trans (PullbackModule.mapEquiv q e) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro z
  induction z using PullbackModule.inductionOn with
  | add x y hx hy => simp only [PullbackModule.tmul_add, map_add, hx, hy]
  | tmul b y =>
    induction y using PullbackModule.inductionOn with
    | add x y hx hy => simp only [PullbackModule.tmul_add, map_add, hx, hy]
    | tmul s x =>
      rw [← mul_one s, ← PullbackModule.smul_tmul, PullbackModule.tmul_smul]
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, pairEquiv_tmul,
        PullbackModule.mapEquiv_tmul, one_mul]
      have aux (c : B) : PullbackModule.tmul f c (PullbackModule.tmul i 1 x) =
          c • PullbackModule.tmul f 1 (PullbackModule.tmul i 1 x) := by
        rw [PullbackModule.smul_tmul, mul_one]
      rw [aux (b * f s), map_smul, PullbackModule.tmul_smul, one_mul,
        ← mul_one (p (b * f s)), ← PullbackModule.smul_tmul, map_smul, he,
        PullbackModule.smul_tmul, mul_one]

/-- Extend a vector bundle from the closed fibre and lift its generating map to invariant sections.
Nakayama and constant rank make the resulting scalar extension an isomorphism. -/
theorem vect_of_invariant_lifts {r : ℕ} [Module.Finite B M] [Module.Projective B M]
    (hr : ∀ x, Module.rankAtStalk (R := B) M x = r) {f : S →+* B} (i : A →+* S)
    (h : p.comp f = q.comp f) (δ : PullbackModule p M ≃ₗ[C] PullbackModule q M)
    (I : Ideal B) (hI : I ≤ Ring.jacobson B) (P : Vect A r)
    (v : P.carrier →ₛₗ[f.comp i] M ⧸ (I • (⊤ : Submodule B M)))
    (hs : Submodule.span B (Set.range v) = ⊤)
    (hv : ∀ x, ∃ y, (I • (⊤ : Submodule B M)).mkQ y = v x ∧
      δ (PullbackModule.toBase p M y) = PullbackModule.toBase q M y) :
    ∃ e : PullbackModule f (PullbackModule i P.carrier) ≃ₗ[B] M,
      (PullbackModule.mapEquiv p e).trans δ =
        (pairEquiv h (PullbackModule i P.carrier)).trans (PullbackModule.mapEquiv q e) := by
  obtain ⟨u, hu⟩ := linear_invariant_lift (by rw [← RingHom.comp_assoc, h, RingHom.comp_assoc])
    δ _ v hv
  have hspan : Submodule.span B (Set.range fun x =>
      (I • (⊤ : Submodule B M)).mkQ (u x)) = ⊤ := by
    simp only [fun x => (hu x).1, hs]
  let e := LinearEquiv.ofBijective _ (invariant_lift_bijective P hr I hI u hspan)
  refine ⟨(PullbackModule.compEquiv i f P.carrier).trans e,
    invariant_lift_comm i h δ _ fun x => ?_⟩
  have he : e (PullbackModule.tmul (f.comp i) 1 x) = u x := by
    exact (PullbackModule.liftSemi_tmul (f.comp i) (RingHom.id B) u 1 x).trans (one_smul B _)
  simp only [LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul, map_one, mul_one, he]
  simpa only [PullbackModule.toBase_apply] using (hu x).2

end InvariantLifts

section SuccessiveLifting

variable {B C : Type*} [CommRing B] [CommRing C] {M L : Type*}
    [AddCommGroup M] [Module B M] [AddCommGroup L] [Module C L]

-- A divided error is the difference of the two pullbacks divided by a power of h.
-- Solving for its constant term gives the next divided error. The telescope sums
-- these corrections without a choice of compatible splittings at finite levels.
private theorem lift_mod_invariant {t : B} {s : C}
    [IsAdicComplete (Ideal.span {t}) M] [IsHausdorff (Ideal.span {s}) L]
    (d : M →+ L) (hd : ∀ x, d (t • x) = s • d x)
    (step : ∀ (n : ℕ) (y : M) (z : L), d y = s ^ n • z → ∃ u w, z = d u + s • w)
    (x : M) (hx : ∃ z, d x = s • z) :
    ∃ y : M, (Ideal.span {t} • (⊤ : Submodule B M)).mkQ y =
      (Ideal.span {t} • (⊤ : Submodule B M)).mkQ x ∧ d y = 0 := by
  let E := {z : L // ∃ (n : ℕ) (y : M), d y = s ^ n • z}
  have hpow (u : M) (n : ℕ) : d (t ^ n • u) = s ^ n • d u := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
    | succ n ih => rw [pow_succ', pow_succ', mul_smul, hd, ih, mul_smul]
  have next (z : E) : ∃ (u : M) (w : E), z.val = d u + s • w.val := by
    obtain ⟨n, y, hy⟩ := z.property
    obtain ⟨u, w, hw⟩ := step n y z.val hy
    refine ⟨u, ⟨w, n + 1, y - t ^ n • u, ?_⟩, hw⟩
    rw [map_sub, hy, hpow, hw, smul_add, add_sub_cancel_left, pow_succ, mul_smul]
  obtain ⟨z, hz⟩ := hx
  have ht : Function.Bijective (TauCeti.telescope M t) :=
    TauCeti.isDerivedComplete_span_singleton_iff.mp .of_isAdicComplete
  obtain ⟨u, hu⟩ := TauCeti.mem_range_of_telescope_approx ht.2
    TauCeti.telescope_injective_of_isHausdorff d hd Subtype.val next
    ⟨z, 1, x, by rw [pow_one, hz]⟩
  refine ⟨x - t • u, ?_, ?_⟩
  · rw [map_sub, sub_eq_self, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  · rw [map_sub, hz, hd, hu, sub_self]

end SuccessiveLifting

section CechLifting

variable {B C D : Type*} [CommRing B] [CommRing C] [CommRing D]
    {M : Type*} [AddCommGroup M] [Module B M]
    {p q : B →+* C} {a b c' : C →+* D}

/-- Transport between iterated scalar extensions along equal composite ring maps. -/
@[expose] def overlapTransport {u v : C →+* D} (h : u.comp p = v.comp q)
    (N : Type*) [AddCommGroup N] [Module B N] :
    PullbackModule u (PullbackModule p N) ≃ₗ[D] PullbackModule v (PullbackModule q N) :=
  ((PullbackModule.compEquiv _ _ N).trans (PullbackModule.congr h N)).trans
    (PullbackModule.compEquiv _ _ N).symm

private theorem overlapTransport_unit {u v : C →+* D} (h : u.comp p = v.comp q) (x : M) :
    overlapTransport h M (PullbackModule.tmul u 1 (PullbackModule.tmul p 1 x)) =
      PullbackModule.tmul v 1 (PullbackModule.tmul q 1 x) := by
  simp only [overlapTransport, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, map_one, one_mul]

variable (δ : PullbackModule p M ≃ₗ[C] PullbackModule q M)
    (h₂ : a.comp q = c'.comp p) (h₃ : b.comp q = c'.comp q)

/-- Difference of the two first Čech faces, with the first transported by the descent isomorphism. -/
@[expose] def overlapDiff : M →+ PullbackModule q M :=
  (δ.toLinearMap.toAddMonoidHom.comp (PullbackModule.toBase p M).toAddMonoidHom) -
    (PullbackModule.toBase q M).toAddMonoidHom

private theorem overlapDiff_apply (x : M) :
    overlapDiff δ x = δ (PullbackModule.toBase p M x) - PullbackModule.toBase q M x := rfl

/-- Alternating sum of the three faces of a module with a descent isomorphism. -/
@[expose] def tripleDiff :
    PullbackModule q M →+ PullbackModule c' (PullbackModule q M) :=
  let u := (overlapTransport h₂ M).trans (PullbackModule.mapEquiv c' δ)
  let v := overlapTransport h₃ M
  u.toLinearMap.toAddMonoidHom.comp (PullbackModule.toBase a _).toAddMonoidHom -
    v.toLinearMap.toAddMonoidHom.comp (PullbackModule.toBase b _).toAddMonoidHom +
      (PullbackModule.toBase c' _).toAddMonoidHom

private theorem tripleDiff_apply (x : PullbackModule q M) :
    tripleDiff δ h₂ h₃ x =
      PullbackModule.mapEquiv c' δ (overlapTransport h₂ M (PullbackModule.toBase a _ x)) -
        overlapTransport h₃ M (PullbackModule.toBase b _ x) + PullbackModule.toBase c' _ x := rfl

private theorem tripleDiff_overlapDiff (h₁ : a.comp p = b.comp p)
    (hc : ((PullbackModule.mapEquiv a δ).trans (overlapTransport h₂ M)).trans
        (PullbackModule.mapEquiv c' δ) =
      ((overlapTransport h₁ M).trans (PullbackModule.mapEquiv b δ)).trans (overlapTransport h₃ M))
    (x : M) : tripleDiff δ h₂ h₃ (overlapDiff δ x) = 0 := by
  have hx := DFunLike.congr_fun hc (PullbackModule.tmul a 1 (PullbackModule.tmul p 1 x))
  simp only [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, overlapTransport_unit] at hx
  rw [overlapDiff_apply, map_sub, tripleDiff_apply, tripleDiff_apply]
  simp only [PullbackModule.toBase_apply, overlapTransport_unit, PullbackModule.mapEquiv_tmul,
    hx, sub_self, zero_add, sub_add_cancel]

private theorem tripleDiff_smul {s : C} {t : D} (ha : a s = t) (hb : b s = t) (hc : c' s = t)
    (n : ℕ) (z : PullbackModule q M) :
    tripleDiff δ h₂ h₃ (s ^ n • z) = t ^ n • tripleDiff δ h₂ h₃ z := by
  simp only [tripleDiff_apply, map_smulₛₗ, RingHom.id_apply, map_pow, ha, hb, hc, smul_add, smul_sub]

/-- Lift an invariant class modulo the parameter by solving the divided Čech error at each step. -/
theorem lift_of_cech_fibre {t : B} {s : C} {w : D}
    (hp : p t = s) (hq : q t = s) (ha : a s = w) (hb : b s = w) (hc : c' s = w)
    (h₁ : a.comp p = b.comp p)
    (cocycle : ((PullbackModule.mapEquiv a δ).trans (overlapTransport h₂ M)).trans
        (PullbackModule.mapEquiv c' δ) =
      ((overlapTransport h₁ M).trans (PullbackModule.mapEquiv b δ)).trans (overlapTransport h₃ M))
    [IsAdicComplete (Ideal.span {t}) B] [IsAdicComplete (Ideal.span {s}) C]
    [Module.Finite B M] [Module.Projective B M] (hw : IsRegular w)
    (hH1 : ∀ z, tripleDiff δ h₂ h₃ z = 0 → ∃ u v, z = overlapDiff δ u + s • v)
    (x : M) (hx : ∃ z, overlapDiff δ x = s • z) :
    ∃ y : M, (Ideal.span {t} • (⊤ : Submodule B M)).mkQ y =
      (Ideal.span {t} • (⊤ : Submodule B M)).mkQ x ∧
      δ (PullbackModule.toBase p M y) = PullbackModule.toBase q M y := by
  have : Module.Finite C (PullbackModule q M) :=
    inferInstanceAs (Module.Finite (ScalarTarget q) (ScalarTarget q ⊗[B] M))
  have : Module.Projective C (PullbackModule q M) :=
    inferInstanceAs (Module.Projective (ScalarTarget q) (ScalarTarget q ⊗[B] M))
  have : Module.Projective D (PullbackModule c' (PullbackModule q M)) :=
    inferInstanceAs (Module.Projective (ScalarTarget c') (ScalarTarget c' ⊗[C] PullbackModule q M))
  have := IsAdicComplete.of_finite_projective (Ideal.span {t}) M
  have := IsAdicComplete.of_finite_projective (Ideal.span {s}) (PullbackModule q M)
  have hd (y : M) : overlapDiff δ (t • y) = s • overlapDiff δ y := by
    simp only [overlapDiff_apply, map_smulₛₗ, RingHom.id_apply, hp, hq, smul_sub]
  have step (n : ℕ) (y : M) (z : PullbackModule q M) (hy : overlapDiff δ y = s ^ n • z) :
      ∃ u v, z = overlapDiff δ u + s • v := by
    apply hH1
    have h := tripleDiff_overlapDiff δ h₂ h₃ h₁ cocycle y
    rw [hy, tripleDiff_smul δ h₂ h₃ ha hb hc] at h
    exact Module.Flat.isSMulRegular_of_isRegular (hw.pow n) (h.trans (smul_zero _).symm)
  obtain ⟨y, e, hy⟩ := lift_mod_invariant (overlapDiff δ) hd step x hx
  exact ⟨y, e, sub_eq_zero.mp hy⟩

end CechLifting

section FibreDescent

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    {K L T : Type*} [AddCommGroup K] [Module A K] [Module B K] [IsScalarTower A B K]
    [AddCommGroup L] [Module A L] [AddCommGroup T]

-- Flatness identifies the extended kernel with the kernel after base change.
-- U identifies the latter with the image of the injective first face α.
private theorem fibre_baseChange
    (d : K →ₗ[A] L) (α : K →+ L)
    (U : B ⊗[A] K ≃+ L) (V : B ⊗[A] L →+ T) (γ : L →+ T)
    (hα : Function.Injective α) (hV : Function.Injective V)
    (hU : ∀ (b : B) (x : K), d x = 0 → U (b ⊗ₜ[A] x) = α (b • x))
    (hcmp : ∀ x, V (d.lTensor B x) = γ (U x))
    (hγ : ∀ x, γ (α x) = 0) :
    IsBaseChange B (LinearMap.ker d).subtype := by
  let i := (LinearMap.ker d).subtype
  let g := LinearMap.liftBaseChange B i
  have h (z : B ⊗[A] LinearMap.ker d) : α (g z) = U (i.lTensor B z) := by
    induction z using TensorProduct.inductionOn with
    | tmul b x =>
      simp only [g, LinearMap.liftBaseChange_tmul, LinearMap.lTensor_tmul]
      exact (hU b x x.property).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have hi : Function.Injective g := by
    intro x y e
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := B) i
      (LinearMap.ker d).injective_subtype
    apply U.injective
    rw [← h, ← h, e]
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨z, hz⟩ := U.surjective (α x)
    have he : d.lTensor B z = 0 := hV (by rw [hcmp, hz, hγ, map_zero])
    obtain ⟨y, hy⟩ := (Module.Flat.lTensor_exact B (LinearMap.exact_subtype_ker_map d) z).mp he
    exact ⟨y, hα ((h y).trans ((congrArg U hy).trans hz))⟩
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective g ⟨hi, hs⟩) fun x => ?_
  exact (LinearMap.liftBaseChange_tmul B i 1 x).trans (one_smul B _)

private theorem fibre_coboundary (d : K →ₗ[A] L)
    (U : B ⊗[A] K ≃+ L) (V : B ⊗[A] L →+ T) (γ : L →+ T)
    (hV : Function.Injective V) (hcmp : ∀ x, V (d.lTensor B x) = γ (U x))
    (z : L) (hz : γ z + V ((1 : B) ⊗ₜ[A] z) = 0) :
    ∃ x, d x = z := by
  obtain ⟨x, hx⟩ := U.surjective z
  have he : d.lTensor B (-x) = (1 : B) ⊗ₜ[A] z := by
    apply hV
    rw [hcmp, map_neg, hx, map_neg, neg_eq_iff_add_eq_zero]
    exact hz
  let q := (LinearMap.range d).mkQ
  have hq (u : B ⊗[A] K) : q.lTensor B (d.lTensor B u) = 0 := by
    induction u using TensorProduct.inductionOn with
    | tmul b k =>
      have h : q (d k) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self d k)
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, h, TensorProduct.tmul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, zero_add]
  have h := hq (-x)
  rw [he, LinearMap.lTensor_tmul] at h
  exact (Submodule.Quotient.mk_eq_zero _).mp
    ((Module.FaithfullyFlat.one_tmul_eq_zero_iff A _ (A := B) (q z)).mp h)

private theorem fibre_vect.{u,v,w} {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] {K : Type w} [AddCommGroup K] [Module A K]
    [Module B K] [IsScalarTower A B K] [Module.Finite B K] [Module.Projective B K]
    {r : ℕ} (hr : ∀ x, Module.rankAtStalk (R := B) K x = r)
    (P : Submodule A K) (h : IsBaseChange B P.subtype) :
    ∃ (Z : Vect.{u, max u w} A r) (j : Z.carrier →ₗ[A] K),
      IsBaseChange B j ∧ ∀ x, j x ∈ P := by
  let e : ULift.{u} P ≃ₗ[A] P := ULift.moduleEquiv
  let j := P.subtype.comp e.toLinearMap
  have hj : IsBaseChange B j := IsBaseChange.comp_equiv e _ h
  have : Module.Finite B (B ⊗[A] ULift.{u} P) := Module.Finite.equiv hj.equiv.symm
  have : Module.Finite A (ULift.{u} P) := .of_finite_tensorProduct_of_faithfullyFlat B
  have : Module.Projective A (ULift.{u} P) :=
    .of_finite_of_isBaseChange_of_faithfullyFlat j hj
  refine ⟨{ carrier := ULift.{u} P, rank_eq := fun x => ?_ }, j, hj, fun x => (e x).property⟩
  obtain ⟨y,rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := B) x
  exact (Module.rankAtStalk_isBaseChange hj y).symm.trans (hr y)

end FibreDescent

section ReductionMaps

variable {B B₀ : Type*} [CommRing B] [CommRing B₀] {M : Type*} [AddCommGroup M] [Module B M]

private theorem fibre_quotient {π : B →+* B₀} (hπ : Function.Surjective π)
    {t : B} (ht : RingHom.ker π = Ideal.span {t}) (M : Type*) [AddCommGroup M] [Module B M] :
    let N := Ideal.span {t} • (⊤ : Submodule B M)
    ∃ e : M ⧸ N ≃+ PullbackModule π M, ∀ m, e (N.mkQ m) = PullbackModule.toBase π M m := by
  let := π.toAlgebra
  let I := RingHom.ker π
  let q : (B ⧸ I) ≃ₐ[B] B₀ := AlgEquiv.ofCommutes (RingHom.quotientKerEquivOfSurjective hπ)
    (RingHom.quotientKerEquivOfSurjective_apply_mk hπ)
  rw [← ht]
  let e := (TensorProduct.quotTensorEquivQuotSMul M I).symm.trans (q.toLinearEquiv.rTensor M)
  refine ⟨e.toAddEquiv, fun m => ?_⟩
  rw [PullbackModule.toBase_apply]
  suffices e (Submodule.Quotient.mk m) = (1 : B₀) ⊗ₜ[B] m from this
  simp only [e, LinearEquiv.trans_apply,
    TensorProduct.quotTensorEquivQuotSMul_symm_mk,
    LinearEquiv.rTensor_tmul, AlgEquiv.toLinearEquiv_apply, map_one]

private theorem fibre_reduction {π : B →+* B₀} (hπ : Function.Surjective π)
    {t : B} (ht : RingHom.ker π = Ideal.span {t}) (M : Type*) [AddCommGroup M] [Module B M] :
    Function.Surjective (PullbackModule.toBase π M) ∧
      ∀ x, PullbackModule.toBase π M x = 0 ↔ ∃ y, x = t • y := by
  obtain ⟨e, he⟩ := fibre_quotient hπ ht M
  constructor
  · intro y
    obtain ⟨x,hx⟩ := e.surjective y
    obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨z,(he z).symm.trans hx⟩
  intro x
  rw [← he, ← map_zero e, e.injective.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y,_,h⟩ => ⟨y,h.symm⟩, fun ⟨y,h⟩ => ⟨y,Submodule.mem_top,h.symm⟩⟩

private theorem fibre_map {K L : Type*} [AddCommGroup K] [AddCommGroup L]
    {π : B →+* B₀} (hπ : Function.Surjective π)
    {t : B} (ht : RingHom.ker π = Ideal.span {t}) (g : M →+ K) (f : K →+ L)
    (h : ∀ x, f (g (t • x)) = 0) :
    ∃ u : PullbackModule π M →+ L, ∀ x, u (PullbackModule.toBase π M x) = f (g x) := by
  let ρ := (PullbackModule.toBase π M).toAddMonoidHom
  obtain ⟨hs,hk⟩ := fibre_reduction hπ ht M
  have he : ρ.ker ≤ (f.comp g).ker := by
    intro x hx
    obtain ⟨y,rfl⟩ := (hk x).mp hx
    exact h y
  exact ⟨ρ.liftOfSurjective hs ⟨f.comp g,he⟩,
    fun x => ρ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs) _ x⟩

end ReductionMaps

section FibreComparison

variable {A B C E : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra A B] [Algebra A C] [Algebra B E] [Algebra A E]
    [IsScalarTower A B E]

-- For a pushout on the special fibre, identify algebraic base change with
-- reduction after pullback on the disc, including the formula on generators.
private theorem fibre_tensor {R S : Type*} [CommRing R] [CommRing S]
    (π : R →+* C) (ρ : S →+* E) (q : R →+* S)
    (j : C →+* E) (h : j.comp π = ρ.comp q)
    (hs : letI := j.toAlgebra; IsScalarTower A C E)
    (hp : letI := j.toAlgebra; letI := hs; Algebra.IsPushout A B C E)
    (M : Type*) [AddCommGroup M] [Module R M]
    [Module A (PullbackModule π M)] [IsScalarTower A C (PullbackModule π M)] :
    ∃ U : B ⊗[A] PullbackModule π M ≃+ PullbackModule ρ (PullbackModule q M),
      ∀ b x, U (b ⊗ₜ[A] PullbackModule.toBase π M x) =
        algebraMap B E b • PullbackModule.toBase ρ _ (PullbackModule.toBase q M x) := by
  let := j.toAlgebra
  have : IsScalarTower A C E := hs
  have : Algebra.IsPushout A B C E := hp
  let e := Algebra.IsPushout.cancelBaseChange A B C E (PullbackModule π M)
  let g := ((PullbackModule.compEquiv π j M).trans
    (PullbackModule.congr h M)).trans (PullbackModule.compEquiv q ρ M).symm
  let u : B ⊗[A] PullbackModule π M ≃+ PullbackModule j (PullbackModule π M) :=
    e.symm.toAddEquiv
  refine ⟨u.trans g.toAddEquiv, fun b x => ?_⟩
  have hu (z : PullbackModule π M) : u (b ⊗ₜ[A] z) =
      PullbackModule.tmul j (algebraMap B E b) z :=
    Algebra.IsPushout.cancelBaseChange_symm_tmul A B C E _ b z
  suffices g (u (b ⊗ₜ[A] PullbackModule.toBase π M x)) =
      algebraMap B E b • PullbackModule.toBase ρ _ (PullbackModule.toBase q M x) from this
  rw [hu, PullbackModule.toBase_apply]
  simp only [g, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul, map_one, mul_one,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, PullbackModule.toBase_apply,
    PullbackModule.smul_tmul]

end FibreComparison

section FibreDifferentials
variable {A B C D B₀ C₀ D₀ : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [CommRing B₀] [CommRing C₀] [CommRing D₀] [Algebra A B₀]
    {M : Type*} [AddCommGroup M] [Module B M]
    {p q : B →+* C} {a b c' : C →+* D}
    {π : B →+* B₀} {ρ : C →+* C₀} {σ : D →+* D₀}
    {t : B} {s : C}
    (δ : PullbackModule p M ≃ₗ[C] PullbackModule q M)
    (h₂ : a.comp q = c'.comp p) (h₃ : b.comp q = c'.comp q)

/-- Difference of the first two faces of the Čech differential on the double overlap. -/
@[expose] def firstFaces : PullbackModule q M →+ PullbackModule c' (PullbackModule q M) :=
  tripleDiff δ h₂ h₃ - (PullbackModule.toBase c' _).toAddMonoidHom

private theorem firstFaces_apply (z : PullbackModule q M) :
    firstFaces δ h₂ h₃ z =
      PullbackModule.mapEquiv c' δ (overlapTransport h₂ M (PullbackModule.toBase a _ z)) -
        overlapTransport h₃ M (PullbackModule.toBase b _ z) := by
  simp only [firstFaces, AddMonoidHom.sub_apply, LinearMap.toAddMonoidHom_coe,
    tripleDiff_apply, add_sub_cancel_right]

private theorem firstFaces_unit (h₁ : a.comp p = b.comp p) (r : B) (x : M) :
    firstFaces δ h₂ h₃ (p r • PullbackModule.toBase q M x) =
      a (p r) • PullbackModule.toBase c' _ (overlapDiff δ x) := by
  have hr : a (p r) = b (p r) := RingHom.congr_fun h₁ r
  simp only [firstFaces_apply, map_smulₛₗ, RingHom.id_apply, PullbackModule.toBase_apply,
    overlapTransport_unit, PullbackModule.mapEquiv_tmul, hr, overlapDiff_apply]
  rw [← PullbackModule.toBase_apply, ← PullbackModule.toBase_apply c',
    ← PullbackModule.toBase_apply c', map_sub, smul_sub]

private theorem fibre_first_injective (hπ : Function.Surjective π)
    (ht : RingHom.ker π = Ideal.span {t}) (hρ : Function.Surjective ρ)
    (hs : RingHom.ker ρ = Ideal.span {s}) (hp : p t = s)
    (μ : C →+* B) (hμ : μ.comp p = RingHom.id B) :
    ∃ α : PullbackModule π M →+ PullbackModule ρ (PullbackModule q M),
      Function.Injective α ∧ ∀ x, α (PullbackModule.toBase π M x) =
        PullbackModule.toBase ρ _ (δ (PullbackModule.toBase p M x)) := by
  let g := δ.toLinearMap.toAddMonoidHom.comp (PullbackModule.toBase p M).toAddMonoidHom
  obtain ⟨h, hk⟩ := fibre_reduction hπ ht M
  have hk' := (fibre_reduction hρ hs (PullbackModule q M)).2
  obtain ⟨α,hα⟩ := fibre_map hπ ht g (PullbackModule.toBase ρ _).toAddMonoidHom
    (fun x => (hk' _).mpr ⟨g x, by
      simp only [g, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        LinearEquiv.coe_toLinearMap, map_smulₛₗ, RingHom.id_apply, hp]⟩)
  refine ⟨α, ?_, hα⟩
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨x,rfl⟩ := h u
  rw [hα] at hu
  obtain ⟨y,hy⟩ := (hk' _).mp hu
  have hy' : PullbackModule.toBase p M x = s • δ.symm y := by
    apply δ.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    exact hy
  let k : M →ₛₗ[μ.comp p] M := hμ.symm ▸ (LinearMap.id : M →ₗ[B] M)
  have hkid (z : M) : k z = z := by
    dsimp only [k]
    generalize μ.comp p = f at hμ ⊢
    subst f
    rfl
  refine (hk x).mpr ⟨PullbackModule.liftSemi p μ k (δ.symm y), ?_⟩
  have hh := congrArg (PullbackModule.liftSemi p μ k) hy'
  have hμt : μ s = t := hp ▸ RingHom.congr_fun hμ t
  simpa only [PullbackModule.toBase_apply, PullbackModule.liftSemi_tmul, map_one, one_smul,
    hkid, map_smulₛₗ, hμt] using hh

/-- Reduce the first Čech differential to the special fibre, as a linear map over the base. -/
theorem fibre_difference [Module A (PullbackModule π M)]
    [Module A (PullbackModule ρ (PullbackModule q M))]
    (hπ : Function.Surjective π) (ht : RingHom.ker π = Ideal.span {t})
    (hρ : Function.Surjective ρ) (hs : RingHom.ker ρ = Ideal.span {s}) (hp : p t = s) (hq : q t = s)
    (j : A →+* B) (hj : p.comp j = q.comp j)
    (hl : ∀ r x, r • PullbackModule.toBase π M x = PullbackModule.toBase π M (j r • x))
    (hr : ∀ (r : A) z, r • PullbackModule.toBase ρ (PullbackModule q M) z =
      PullbackModule.toBase ρ _ (p (j r) • z)) :
    ∃ d : PullbackModule π M →ₗ[A] PullbackModule ρ (PullbackModule q M),
      ∀ x, d (PullbackModule.toBase π M x) = PullbackModule.toBase ρ _ (overlapDiff δ x) := by
  have hk := (fibre_reduction hρ hs (PullbackModule q M)).2
  obtain ⟨d,hd⟩ := fibre_map hπ ht (overlapDiff δ) (PullbackModule.toBase ρ _).toAddMonoidHom
    (fun x => (hk _).mpr ⟨overlapDiff δ x, by
      simp only [overlapDiff_apply, map_smulₛₗ, RingHom.id_apply, hp, hq, smul_sub]⟩)
  refine ⟨⟨d, ?_⟩,hd⟩
  intro r u
  obtain ⟨x,rfl⟩ := (fibre_reduction hπ ht M).1 u
  have h : p (j r) = q (j r) := RingHom.congr_fun hj r
  have he : overlapDiff δ (j r • x) = p (j r) • overlapDiff δ x := by
    simp only [overlapDiff_apply, map_smulₛₗ, RingHom.id_apply, h, smul_sub]
  change d (r • PullbackModule.toBase π M x) = r • d (PullbackModule.toBase π M x)
  simp only [hl, hd, LinearMap.toAddMonoidHom_coe, he, hr]

/-- Reduce the difference of the first two faces of the overlap differential to the special fibre. -/
theorem fibre_faces {w : D} (hρ : Function.Surjective ρ)
    (hs : RingHom.ker ρ = Ideal.span {s}) (ha : a s = w) (hb : b s = w) (hw : σ w = 0) :
    ∃ γ : PullbackModule ρ (PullbackModule q M) →+
      PullbackModule σ (PullbackModule c' (PullbackModule q M)),
      ∀ z, γ (PullbackModule.toBase ρ _ z) =
        PullbackModule.toBase σ _ (firstFaces δ h₂ h₃ z) := by
  refine fibre_map hρ hs (firstFaces δ h₂ h₃) (PullbackModule.toBase σ _).toAddMonoidHom ?_
  intro x
  simp only [LinearMap.toAddMonoidHom_coe, firstFaces_apply, map_smulₛₗ,
    RingHom.id_apply, ha, hb, map_sub, hw, zero_smul, sub_zero]

variable [Module A (PullbackModule π M)] [IsScalarTower A B₀ (PullbackModule π M)]
    [Module A (PullbackModule ρ (PullbackModule q M))]
    (d : PullbackModule π M →ₗ[A] PullbackModule ρ (PullbackModule q M))
    (U : B₀ ⊗[A] PullbackModule π M ≃+ PullbackModule ρ (PullbackModule q M))
    (V : B₀ ⊗[A] PullbackModule ρ (PullbackModule q M) ≃+
      PullbackModule σ (PullbackModule c' (PullbackModule q M)))
    (k : B₀ →+* B)

/-- Faithfully flat descent and the correction of degree-one cocycles on the special fibre,
using the tensor-product identifications of the double and triple overlaps. -/
theorem fibre_exact [Module.FaithfullyFlat A B₀]
    (hπ : Function.Surjective π) (ht : RingHom.ker π = Ideal.span {t})
    (hρ : Function.Surjective ρ) (hs : RingHom.ker ρ = Ideal.span {s})
    (hp : p t = s) (μ : C →+* B) (hμ : μ.comp p = RingHom.id B)
    (hk : ∀ x, π (k x) = x)
    (h₁ : a.comp p = b.comp p)
    (cocycle : ((PullbackModule.mapEquiv a δ).trans (overlapTransport h₂ M)).trans
        (PullbackModule.mapEquiv c' δ) =
      ((overlapTransport h₁ M).trans (PullbackModule.mapEquiv b δ)).trans (overlapTransport h₃ M))
    (hd : ∀ x, d (PullbackModule.toBase π M x) = PullbackModule.toBase ρ _ (overlapDiff δ x))
    (hU : ∀ r x, U (r ⊗ₜ[A] PullbackModule.toBase π M x) =
      PullbackModule.toBase ρ _ (p (k r) • PullbackModule.toBase q M x))
    (hV : ∀ r z, V (r ⊗ₜ[A] PullbackModule.toBase ρ _ z) =
      PullbackModule.toBase σ _ (a (p (k r)) • PullbackModule.toBase c' _ z))
    (γ : PullbackModule ρ (PullbackModule q M) →+
      PullbackModule σ (PullbackModule c' (PullbackModule q M)))
    (hγ : ∀ z, γ (PullbackModule.toBase ρ _ z) =
        PullbackModule.toBase σ _ (firstFaces δ h₂ h₃ z)) :
    IsBaseChange B₀ (LinearMap.ker d).subtype ∧
      ∀ z, tripleDiff δ h₂ h₃ z = 0 → ∃ u v, z = overlapDiff δ u + s • v := by
  obtain ⟨α, hi, hα⟩ := fibre_first_injective δ hπ ht hρ hs hp μ hμ
  have surj := (fibre_reduction hπ ht M).1
  have hcmp (x) : V (d.lTensor B₀ x) = γ (U x) := by
    induction x using TensorProduct.inductionOn with
    | tmul r x =>
      obtain ⟨y,rfl⟩ := surj x
      rw [LinearMap.lTensor_tmul, hd, hV, hU, hγ, firstFaces_unit δ h₂ h₃ h₁]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  constructor
  · refine fibre_baseChange d α U V.toAddMonoidHom γ hi V.injective ?_ hcmp ?_
    · intro r x hx
      obtain ⟨y,rfl⟩ := surj x
      rw [hd, overlapDiff_apply, map_sub, sub_eq_zero] at hx
      have e := (PullbackModule.toBase π M).map_smulₛₗ (k r) y
      rw [hk] at e
      rw [hU, ← e, hα]
      simp only [map_smulₛₗ, RingHom.id_apply, hx]
    · intro x
      obtain ⟨y,rfl⟩ := surj x
      have he := tripleDiff_overlapDiff δ h₂ h₃ h₁ cocycle y
      rw [overlapDiff_apply, map_sub, sub_eq_zero] at he
      rw [hα, hγ, firstFaces, AddMonoidHom.sub_apply, he, tripleDiff_apply]
      simp only [PullbackModule.toBase_apply, overlapTransport_unit, PullbackModule.mapEquiv_tmul,
        LinearMap.toAddMonoidHom_coe, sub_add_cancel, sub_self, map_zero]
  · intro z hz
    have hc : γ (PullbackModule.toBase ρ _ z) + V (1 ⊗ₜ[A] PullbackModule.toBase ρ _ z) = 0 := by
      rw [hγ, hV, firstFaces, AddMonoidHom.sub_apply, hz]
      simp only [map_one, one_smul, LinearMap.toAddMonoidHom_coe, map_neg,
        zero_sub, neg_add_cancel]
    obtain ⟨x,hx⟩ := fibre_coboundary d U V.toAddMonoidHom γ V.injective hcmp _ hc
    obtain ⟨y,rfl⟩ := surj x
    rw [hd] at hx
    obtain ⟨v,hv⟩ := ((fibre_reduction hρ hs _).2 (z - overlapDiff δ y)).mp
      (by rw [map_sub, hx, sub_self])
    exact ⟨y, v, sub_eq_iff_eq_add'.mp hv⟩

end FibreDifferentials
section FibreBundle
universe uA uB uB0 uC uC0 uM
variable {A : Type uA} {B : Type uB} {B₀ : Type uB0} {C : Type uC} {C₀ : Type uC0} [CommRing A] [CommRing B] [CommRing B₀]
    [CommRing C] [CommRing C₀] [Algebra A B₀]
    {M : Type uM} [AddCommGroup M] [Module B M] [Module.Finite B M] [Module.Projective B M]
    {p q : B →+* C} {π : B →+* B₀} {ρ : C →+* C₀} {t : B} {s : C}
    [Module A (PullbackModule π M)] [IsScalarTower A B₀ (PullbackModule π M)]
    [Module A (PullbackModule ρ (PullbackModule q M))]

/-- Recover a constant-rank finite projective on the special fibre from the kernel of the reduced difference. -/
theorem fibre_bundle [Module.FaithfullyFlat A B₀] {r : ℕ}
    (hr : ∀ x, Module.rankAtStalk (R := B) M x = r)
    (j : A →+* B) (hj : π.comp j = algebraMap A B₀)
    (δ : PullbackModule p M ≃ₗ[C] PullbackModule q M)
    (hπ : Function.Surjective π) (ht : RingHom.ker π = Ideal.span {t})
    (hρ : Function.Surjective ρ) (hs : RingHom.ker ρ = Ideal.span {s})
    (d : PullbackModule π M →ₗ[A] PullbackModule ρ (PullbackModule q M))
    (hd : ∀ x, d (PullbackModule.toBase π M x) = PullbackModule.toBase ρ _ (overlapDiff δ x))
    (hb : IsBaseChange B₀ (LinearMap.ker d).subtype) :
    let N := Ideal.span {t} • (⊤ : Submodule B M)
    ∃ (P : Vect.{uA, max uA uB0 uM} A r) (v : P.carrier →ₛₗ[j] M ⧸ N), Submodule.span B (Set.range v) = ⊤ ∧
      ∀ x, ∃ y z, N.mkQ y = v x ∧ overlapDiff δ y = s • z := by
  let N := Ideal.span {t} • (⊤ : Submodule B M)
  let Y : Vect B r := ⟨M, hr⟩
  let Y₀ := (Vect.pullback π r).obj Y
  have : Module.Finite B₀ (PullbackModule π M) := Y₀.finite
  have : Module.Projective B₀ (PullbackModule π M) := Y₀.projective
  have hRank (x : PrimeSpectrum B₀) : Module.rankAtStalk (R := B₀) (PullbackModule π M) x = r := Y₀.rank_eq x
  obtain ⟨P, i, hi, hker⟩ := fibre_vect hRank (LinearMap.ker d) hb
  obtain ⟨e, he⟩ := fibre_quotient hπ ht M
  have he' (b : B) (x : M ⧸ N) : e (b • x) = π b • e x := by
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N x
    rw [← map_smul, he, he, map_smulₛₗ]
  let v : P.carrier →ₛₗ[j] M ⧸ N :=
    { toFun := fun x => e.symm (i x)
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun a x => by
        apply e.injective
        simp only [LinearMap.map_smul, AddEquiv.apply_symm_apply, he']
        rw [show π (j a) = algebraMap A B₀ a from RingHom.congr_fun hj a, algebraMap_smul] }
  refine ⟨P, v, ?_, ?_⟩
  · let L := Submodule.span B (Set.range v)
    have hgen (x : PullbackModule π M) : e.symm x ∈ L := by
      refine hi.inductionOn x ?_ ?_ ?_
      · intro x
        exact Submodule.subset_span ⟨x, rfl⟩
      · intro b x hx
        obtain ⟨b', rfl⟩ := hπ b
        have heq : e.symm (π b' • x) = b' • e.symm x := by
          apply e.injective
          simp only [he', AddEquiv.apply_symm_apply]
        rw [heq]
        exact L.smul_mem b' hx
      · intro x y hx hy
        rw [map_add]
        exact L.add_mem hx hy
    rw [eq_top_iff]
    intro x _
    simpa only [AddEquiv.symm_apply_apply] using hgen (e x)
  · intro x
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective N (v x)
    have hEq : PullbackModule.toBase π M y = i x := by
      rw [← he, hy]
      exact e.apply_symm_apply _
    have hZero : PullbackModule.toBase ρ _ (overlapDiff δ y) = 0 := by
      rw [← hd, hEq]
      exact hker x
    obtain ⟨z, hz⟩ := ((fibre_reduction hρ hs _).2 _).mp hZero
    exact ⟨y, z, hy, hz⟩
end FibreBundle

open Algebra
section Coeff
variable {A R S K : Type*} [CommRing A] [CommRing R] [CommRing S] [CommRing K]
  [Algebra A R] [Algebra A S] [Algebra A K] [Algebra R S] [IsScalarTower A R S]

/-- The map on a fixed tensor factor induced by a map of coefficient algebras. -/
@[expose] def coeffMap (f : R →ₐ[A] S) : K ⊗[A] R →+* K ⊗[A] S :=
  (Algebra.TensorProduct.map (AlgHom.id A K) f).toRingHom

private theorem coeffMap_tmul (f : R →ₐ[A] S) (k : K) (r : R) :
    coeffMap (K := K) f (k ⊗ₜ[A] r) = k ⊗ₜ[A] f r := rfl

-- Coefficients after a ring map are a pushout over the source ring.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

private theorem coeff_baseChange :
    let : Algebra (K ⊗[A] R) (K ⊗[A] S) := (coeffMap (IsScalarTower.toAlgHom A R S)).toAlgebra
    let : Algebra R (K ⊗[A] S) := ((Algebra.TensorProduct.includeRight (R := A) (A := K) (B := S)).toRingHom.comp (algebraMap R S)).toAlgebra
    ∃ (h₁ : IsScalarTower R (K ⊗[A] R) (K ⊗[A] S)) (h₂ : IsScalarTower R S (K ⊗[A] S)),
      letI := h₁; letI := h₂; Algebra.IsPushout R S (K ⊗[A] R) (K ⊗[A] S) := by
  let : Algebra (K ⊗[A] R) (K ⊗[A] S) := (coeffMap (IsScalarTower.toAlgHom A R S)).toAlgebra
  let : Algebra R (K ⊗[A] S) := ((Algebra.TensorProduct.includeRight (R := A) (A := K) (B := S)).toRingHom.comp (algebraMap R S)).toAlgebra
  have h₁ : IsScalarTower R (K ⊗[A] R) (K ⊗[A] S) := IsScalarTower.of_algebraMap_eq fun r => by
    change (1 : K) ⊗ₜ[A] (algebraMap R S r) = coeffMap (IsScalarTower.toAlgHom A R S) (1 ⊗ₜ[A] r)
    rfl
  have h₂ : IsScalarTower R S (K ⊗[A] S) := IsScalarTower.of_algebraMap_eq fun r => rfl
  refine ⟨h₁, h₂, ?_⟩
  let e₁ := Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[R] S)
    (Algebra.TensorProduct.commRight A R K).symm
  let e₂ := Algebra.TensorProduct.cancelBaseChange A R R S K
  let e₃ := Algebra.TensorProduct.comm A S K
  let e := e₁.toRingEquiv.trans (e₂.toRingEquiv.trans e₃.toRingEquiv)
  have he (s : S) : e (s ⊗ₜ[R] (1 : K ⊗[A] R)) = algebraMap S (K ⊗[A] S) s := by
    change e (s ⊗ₜ[R] ((1 : K) ⊗ₜ[A] (1 : R))) = _
    rw [show e (s ⊗ₜ[R] ((1 : K) ⊗ₜ[A] (1 : R))) = (1 : K) ⊗ₜ[A] ((1 : R) • s) from rfl, one_smul]
    rfl
  let E : S ⊗[R] (K ⊗[A] R) ≃ₐ[S] K ⊗[A] S := AlgEquiv.ofCommutes e he
  constructor
  apply IsBaseChange.of_equiv E.toLinearEquiv
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul k r =>
    change e (1 ⊗ₜ[R] (k ⊗ₜ[A] r)) = coeffMap (IsScalarTower.toAlgHom A R S) (k ⊗ₜ[A] r)
    rw [show e (1 ⊗ₜ[R] (k ⊗ₜ[A] r)) = k ⊗ₜ[A] (r • (1 : S)) from rfl,
      coeffMap_tmul, IsScalarTower.toAlgHom_apply, Algebra.algebraMap_eq_smul_one]
end Coeff

section Pushout
variable {A R S T W K : Type*} [CommRing A] [CommRing R] [CommRing S] [CommRing T]
    [CommRing W] [CommRing K] [Algebra A R] [Algebra A S] [Algebra A T] [Algebra A W]
    [Algebra A K] [Algebra R S] [Algebra R T] [Algebra R W] [Algebra S W] [Algebra T W]
    [IsScalarTower A R S] [IsScalarTower A R T] [IsScalarTower A R W]
    [IsScalarTower A S W] [IsScalarTower A T W] [IsScalarTower R S W] [IsScalarTower R T W]

attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "K[" X "]" => K ⊗[A] X

private theorem coeff_algebraMap_comp {U V : Type*} [CommRing U] [CommRing V]
    [Algebra A U] [Algebra A V] [Algebra R U] [Algebra R V] [Algebra U V]
    [IsScalarTower A U V] [IsScalarTower R U V]
    (u : R) : coeffMap (K := K) (IsScalarTower.toAlgHom A U V)
      (1 ⊗ₜ[A] (algebraMap R U u)) = 1 ⊗ₜ[A] (algebraMap R V u) := by
  rw [coeffMap_tmul, IsScalarTower.toAlgHom_apply, ← IsScalarTower.algebraMap_apply]

private theorem coeff_scalarTower {U V L : Type*} [CommRing U] [CommRing V] [CommRing L]
    [Algebra A U] [Algebra A V] [Algebra A L] [Algebra U V] [Algebra U L] [Algebra V L]
    [IsScalarTower A U V] [IsScalarTower A U L] [IsScalarTower A V L] [IsScalarTower U V L] :
    letI : Algebra K[U] K[V] := (coeffMap (IsScalarTower.toAlgHom A U V)).toAlgebra
    letI : Algebra K[U] K[L] := (coeffMap (IsScalarTower.toAlgHom A U L)).toAlgebra
    letI : Algebra K[V] K[L] := (coeffMap (IsScalarTower.toAlgHom A V L)).toAlgebra
    IsScalarTower K[U] K[V] K[L] := by
  let : Algebra K[U] K[V] := (coeffMap (IsScalarTower.toAlgHom A U V)).toAlgebra
  let : Algebra K[U] K[L] := (coeffMap (IsScalarTower.toAlgHom A U L)).toAlgebra
  let : Algebra K[V] K[L] := (coeffMap (IsScalarTower.toAlgHom A V L)).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change coeffMap (IsScalarTower.toAlgHom A U L) x = coeffMap (IsScalarTower.toAlgHom A V L)
    (coeffMap (IsScalarTower.toAlgHom A U V) x)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul k u => simp only [coeffMap_tmul, IsScalarTower.toAlgHom_apply, ← IsScalarTower.algebraMap_apply]

private theorem coeff_pushout [Algebra.IsPushout R S T W] :
    letI : Algebra K[R] K[S] := (coeffMap (IsScalarTower.toAlgHom A R S)).toAlgebra
    letI : Algebra K[R] K[T] := (coeffMap (IsScalarTower.toAlgHom A R T)).toAlgebra
    letI : Algebra K[R] K[W] := (coeffMap (IsScalarTower.toAlgHom A R W)).toAlgebra
    letI : Algebra K[S] K[W] := (coeffMap (IsScalarTower.toAlgHom A S W)).toAlgebra
    letI : Algebra K[T] K[W] := (coeffMap (IsScalarTower.toAlgHom A T W)).toAlgebra
    ∃ (h₁ : IsScalarTower K[R] K[S] K[W]) (h₂ : IsScalarTower K[R] K[T] K[W]),
      letI := h₁; letI := h₂; Algebra.IsPushout K[R] K[S] K[T] K[W] := by
  let : Algebra K[R] K[S] := (coeffMap (IsScalarTower.toAlgHom A R S)).toAlgebra
  let : Algebra K[R] K[T] := (coeffMap (IsScalarTower.toAlgHom A R T)).toAlgebra
  let : Algebra K[R] K[W] := (coeffMap (IsScalarTower.toAlgHom A R W)).toAlgebra
  let : Algebra K[S] K[W] := (coeffMap (IsScalarTower.toAlgHom A S W)).toAlgebra
  let : Algebra K[T] K[W] := (coeffMap (IsScalarTower.toAlgHom A T W)).toAlgebra
  let : Algebra R K[S] := ((Algebra.TensorProduct.includeRight (R := A) (A := K) (B := S)).toRingHom.comp (algebraMap R S)).toAlgebra
  let : Algebra R K[T] := ((Algebra.TensorProduct.includeRight (R := A) (A := K) (B := T)).toRingHom.comp (algebraMap R T)).toAlgebra
  let : Algebra R K[W] := ((Algebra.TensorProduct.includeRight (R := A) (A := K) (B := W)).toRingHom.comp (algebraMap R W)).toAlgebra
  let : Algebra T K[W] := ((Algebra.TensorProduct.includeRight (R := A) (A := K) (B := W)).toRingHom.comp (algebraMap T W)).toAlgebra
  let : Algebra S K[W] := ((Algebra.TensorProduct.includeRight (R := A) (A := K) (B := W)).toRingHom.comp (algebraMap S W)).toAlgebra
  obtain ⟨h₁, h₂, hRS⟩ := coeff_baseChange (A := A) (K := K) (R := R) (S := S)
  have : IsScalarTower R K[R] K[S] := h₁
  have : IsScalarTower R S K[S] := h₂
  have : Algebra.IsPushout R K[R] S K[S] := hRS.symm
  obtain ⟨h₁, h₂, hTW⟩ := coeff_baseChange (A := A) (K := K) (R := T) (S := W)
  have : IsScalarTower T K[T] K[W] := h₁
  have : IsScalarTower T W K[W] := h₂
  have : Algebra.IsPushout T K[T] W K[W] := hTW.symm
  have h₁ : IsScalarTower K[R] K[S] K[W] := coeff_scalarTower (K := K)
  have h₂ : IsScalarTower K[R] K[T] K[W] := coeff_scalarTower (K := K)
  refine ⟨h₁, h₂, ?_⟩
  have : IsScalarTower R T K[T] := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R W K[W] := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R T K[W] := IsScalarTower.of_algebraMap_eq fun r => by
    change (1 : K) ⊗ₜ[A] (algebraMap R W r) = 1 ⊗ₜ[A] (algebraMap T W (algebraMap R T r))
    rw [← IsScalarTower.algebraMap_apply]
  have : IsScalarTower R S K[W] := IsScalarTower.of_algebraMap_eq fun r => by
    change (1 : K) ⊗ₜ[A] (algebraMap R W r) = 1 ⊗ₜ[A] (algebraMap S W (algebraMap R S r))
    rw [← IsScalarTower.algebraMap_apply]
  have : IsScalarTower R K[T] K[W] := IsScalarTower.of_algebraMap_eq fun r =>
    (coeff_algebraMap_comp (K := K) (U := T) (V := W) r).symm
  have : IsScalarTower R K[S] K[W] := IsScalarTower.of_algebraMap_eq fun r =>
    (coeff_algebraMap_comp (K := K) (U := S) (V := W) r).symm
  have : IsScalarTower R K[R] K[W] := (coeff_baseChange (A := A) (K := K) (R := R) (S := W)).choose
  have : IsScalarTower R K[R] K[T] := (coeff_baseChange (A := A) (K := K) (R := R) (S := T)).choose
  have : IsScalarTower S W K[W] := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower S K[S] K[W] := (coeff_baseChange (A := A) (K := K) (R := S) (S := W)).choose
  have : Algebra.IsPushout R T S W := Algebra.IsPushout.symm inferInstance
  have hBig : Algebra.IsPushout R K[T] S K[W] :=
    (Algebra.IsPushout.comp_iff (R := R) (S := T) (T := K[T]) (R' := S) (S' := W)).mpr inferInstance
  exact ((Algebra.IsPushout.comp_iff (R := R) (S := K[R]) (T := K[T]) (R' := S) (S' := K[S])).mp hBig).symm

end Pushout

section TensorPair
variable (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
/-- The tensor product of two algebras over a common ring, considered with the coefficient algebra
structure induced by the first factor. The type wrapper fixes that structure for scalar extension. -/
@[expose] def TensorPair : Type _ := S ⊗[R] T
instance instCommRingTensorPair : CommRing (TensorPair R S T) :=
  inferInstanceAs (CommRing (S ⊗[R] T))
variable (A : Type*) [CommRing A] [Algebra A S]
instance instAlgebraTensorPair : Algebra A (TensorPair R S T) :=
  ((Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := S) (B := T)).toRingHom.comp
    (algebraMap A S)).toAlgebra
end TensorPair

section TensorPushout
variable {A R S T K : Type*} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing K]
    [Algebra A R] [Algebra A S] [Algebra A T] [Algebra A K] [Algebra R S] [Algebra R T]
    [IsScalarTower A R S] [IsScalarTower A R T]

local notation "K[" X "]" => K ⊗[A] X
local notation "PairRing" => TensorPair R S T

/-- The first inclusion of the tensor pair as a map of coefficient algebras. -/
@[expose] def coeffTensorLeft : S →ₐ[A] PairRing where
  toRingHom := Algebra.TensorProduct.includeLeftRingHom
  commutes' _ := rfl

/-- The second inclusion of the tensor pair as a map of coefficient algebras. -/
@[expose] def coeffTensorRight : T →ₐ[A] PairRing where
  toRingHom := Algebra.TensorProduct.includeRight.toRingHom
  commutes' a := by
    change (1 : S) ⊗ₜ[R] algebraMap A T a = algebraMap A S a ⊗ₜ[R] (1 : T)
    rw [IsScalarTower.algebraMap_apply A R T a, IsScalarTower.algebraMap_apply A R S a,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [← Algebra.algebraMap_eq_smul_one]

private theorem coeff_tensor_pushout :
    letI : Algebra K[R] K[S] := (coeffMap (IsScalarTower.toAlgHom A R S)).toAlgebra
    letI : Algebra K[R] K[T] := (coeffMap (IsScalarTower.toAlgHom A R T)).toAlgebra
    letI : Algebra K[S] K[PairRing] := (coeffMap (K := K) (coeffTensorLeft (A := A) (R := R))).toAlgebra
    letI : Algebra K[T] K[PairRing] := (coeffMap (K := K) (coeffTensorRight (A := A) (R := R))).toAlgebra
    letI : Algebra K[R] K[PairRing] := (coeffMap ((coeffTensorLeft (A := A) (R := R)).comp
      (IsScalarTower.toAlgHom A R S))).toAlgebra
    ∃ (h₁ : IsScalarTower K[R] K[S] K[PairRing]) (h₂ : IsScalarTower K[R] K[T] K[PairRing]),
      letI := h₁; letI := h₂; Algebra.IsPushout K[R] K[S] K[T] K[PairRing] := by
  let : Algebra S PairRing := (coeffTensorLeft (A := A)).toRingHom.toAlgebra
  let : Algebra T PairRing := (coeffTensorRight (A := A)).toRingHom.toAlgebra
  let : Algebra R PairRing := ((Algebra.TensorProduct.includeLeft (R := R) (S := R)
    (A := S) (B := T)).toRingHom.comp (algebraMap R S)).toAlgebra
  have : IsScalarTower A S PairRing := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A R PairRing := IsScalarTower.of_algebraMap_eq fun a => by
    change (algebraMap A S a) ⊗ₜ[R] (1 : T) = (algebraMap R S (algebraMap A R a)) ⊗ₜ[R] (1 : T)
    rw [← IsScalarTower.algebraMap_apply]
  have : IsScalarTower A T PairRing := IsScalarTower.of_algebraMap_eq fun a =>
    ((coeffTensorRight (A := A) (R := R) (S := S) (T := T)).commutes a).symm
  have : IsScalarTower R S PairRing := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R T PairRing := IsScalarTower.of_algebraMap_eq fun r => by
    change (algebraMap R S r) ⊗ₜ[R] (1 : T) = (1 : S) ⊗ₜ[R] (algebraMap R T r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have : Algebra.IsPushout R S T PairRing := by
    constructor
    let e : S ⊗[R] T ≃ₐ[S] PairRing := AlgEquiv.ofCommutes (RingEquiv.refl _) fun _ => rfl
    apply IsBaseChange.of_equiv e.toLinearEquiv
    intro t
    rfl
  exact coeff_pushout (K := K) (A := A) (R := R) (S := S) (T := T) (W := PairRing)
end TensorPushout

section ReducedTensor
variable {A R S T K : Type*} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing K]
    [Algebra A R] [Algebra A S] [Algebra A T] [Algebra A K] [Algebra R S] [Algebra R T]
    [IsScalarTower A R S] [IsScalarTower A R T]
local notation "K[" X "]" => K ⊗[A] X
local notation "PairRing" => TensorPair R S T

/-- Identify the tensor product of a reduced module with the reduction of its pullback to a tensor pair,
including the formula on pure tensors. -/
theorem reduced_tensor_comparison {B C : Type*} [CommRing B] [CommRing C]
    (π : B →+* K[T]) (ρ : C →+* K[PairRing]) (q : B →+* C)
    (h : (coeffMap (coeffTensorRight (A := A) (R := R) (S := S))).comp π = ρ.comp q)
    (M : Type*) [AddCommGroup M] [Module B M] :
    letI : Algebra K[R] K[S] := (coeffMap (IsScalarTower.toAlgHom A R S)).toAlgebra
    letI : Module K[R] (PullbackModule π M) := Module.compHom _ (coeffMap (IsScalarTower.toAlgHom A R T))
    ∃ U : K[S] ⊗[K[R]] PullbackModule π M ≃+ PullbackModule ρ (PullbackModule q M),
      ∀ b x, U (b ⊗ₜ[K[R]] PullbackModule.toBase π M x) =
        coeffMap (coeffTensorLeft (A := A) (R := R) (T := T)) b •
          PullbackModule.toBase ρ _ (PullbackModule.toBase q M x) := by
  let : Algebra K[R] K[S] := (coeffMap (IsScalarTower.toAlgHom A R S)).toAlgebra
  let : Algebra K[R] K[T] := (coeffMap (IsScalarTower.toAlgHom A R T)).toAlgebra
  let : Algebra K[S] K[PairRing] := (coeffMap (K := K) (coeffTensorLeft (A := A) (R := R))).toAlgebra
  let : Algebra K[T] K[PairRing] := (coeffMap (K := K) (coeffTensorRight (A := A) (R := R))).toAlgebra
  let : Algebra K[R] K[PairRing] := (coeffMap ((coeffTensorLeft (A := A) (R := R)).comp
      (IsScalarTower.toAlgHom A R S))).toAlgebra
  let : Module K[R] (PullbackModule π M) := Module.compHom _ (coeffMap (IsScalarTower.toAlgHom A R T))
  have : IsScalarTower K[R] K[T] (PullbackModule π M) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨h₁, h₂, hp⟩ := coeff_tensor_pushout (A := A) (K := K) (R := R) (S := S) (T := T)
  have : IsScalarTower K[R] K[S] K[PairRing] := h₁
  exact fibre_tensor π ρ q _ h h₂ hp M

end ReducedTensor

section ConstantCoeff
variable {A B : Type*} [CommRing A] [CommRing B]

/-- The kernel of the constant coefficient homomorphism is the ideal generated by the parameter. -/
theorem constantCoeff_ker : RingHom.ker (PowerSeries.constantCoeff (R := A)) =
    Ideal.span {PowerSeries.X} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

/-- Constant coefficients commute with coefficientwise scalar extension. -/
theorem constantCoeff_map (f : A →+* B) :
    (PowerSeries.constantCoeff (R := B)).comp (PowerSeries.map f) =
      f.comp (PowerSeries.constantCoeff (R := A)) := by
  ext x
  simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
end ConstantCoeff

section CoeffFlat
variable {A R S K : Type*} [CommRing A] [CommRing R] [CommRing S] [CommRing K]
  [Algebra A R] [Algebra A S] [Algebra A K] [Algebra R S] [IsScalarTower A R S]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Tensoring a faithfully flat map of algebras with a fixed coefficient algebra preserves faithful flatness. -/
theorem coeff_faithfullyFlat [Module.FaithfullyFlat R S] :
    letI : Algebra (K ⊗[A] R) (K ⊗[A] S) := (coeffMap (IsScalarTower.toAlgHom A R S)).toAlgebra
    Module.FaithfullyFlat (K ⊗[A] R) (K ⊗[A] S) := by
  let : Algebra (K ⊗[A] R) (K ⊗[A] S) := (coeffMap (IsScalarTower.toAlgHom A R S)).toAlgebra
  let : Algebra R (K ⊗[A] S) := ((Algebra.TensorProduct.includeRight (R := A) (A := K) (B := S)).toRingHom.comp (algebraMap R S)).toAlgebra
  obtain ⟨h₁, h₂, hp⟩ := coeff_baseChange (A := A) (R := R) (S := S) (K := K)
  have : IsScalarTower R (K ⊗[A] R) (K ⊗[A] S) := h₁
  have : IsScalarTower R S (K ⊗[A] S) := h₂
  have : Algebra.IsPushout R (K ⊗[A] R) S (K ⊗[A] S) := hp.symm
  exact Module.FaithfullyFlat.of_linearEquiv _ _ (Algebra.IsPushout.equiv R (K ⊗[A] R) S (K ⊗[A] S)).symm.toLinearEquiv
end CoeffFlat

end Masullo.PartIV.Shtukas.CompletedDescent
