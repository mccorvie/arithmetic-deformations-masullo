module

public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Linear
import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Adic_Imports

/-! Adic lifting on a fixed projective presentation. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory ModuleCat Opposite Masullo.Complete.Crystals

namespace Step

section
variable {R : Type} [CommRing R] {r : R} {U : Type} [AddCommGroup U] [Module R U]
local notation "I" => Ideal.span (Set.singleton r)
open scoped Pointwise

private theorem belongs (n : ℕ) (x : U) :
    x ∈ (I ^ n • (⊤ : Submodule R U)) ↔ ∃ y, r ^ n • y = x := by
  change x ∈ ((Ideal.span {r} : Ideal R) ^ n • (⊤ : Submodule R U)) ↔ _
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

private theorem zero (hc : IsAdicComplete I U) (x : U)
    (h : ∀ n : ℕ, ∃ y, r ^ (n+1) • y = x) : x = 0 := by
  apply hc.toIsHausdorff.haus
  intro n
  rw [SModEq.sub_mem, sub_zero, belongs]
  obtain ⟨y,hy⟩ := h n
  exact ⟨r • y, by rw [← mul_smul, ← pow_succ, hy]⟩

private theorem scalar_limit (hc : IsAdicComplete I U) (f : ℕ → U)
    (h : ∀ n, ∃ y, f (n+1) = f n + r ^ (n+1) • y) :
    ∃ x : U, ∀ n, ∃ y, x = f n + r ^ (n+1) • y := by
  let g := fun n => f (n-1)
  have st (n : ℕ) : ∃ y, g (n+1) = g n + r ^ n • y := by
    cases n with
    | zero => exact ⟨0, by rw [smul_zero, add_zero]⟩
    | succ n => exact h n
  have hn {m n : ℕ} (hmn : m ≤ n) : ∃ y, r ^ m • y = g n - g m := by
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨0, by rw [smul_zero, sub_self]⟩
    | succ n hmn ih =>
      obtain ⟨z,hz⟩ := ih
      obtain ⟨y,hy⟩ := st n
      obtain ⟨b,hb⟩ := pow_dvd_pow r hmn
      exact ⟨z + b • y, by rw [smul_add, hz, ← mul_smul, ← hb, hy]; abel⟩
  obtain ⟨x,hx⟩ := hc.toIsPrecomplete.prec (f := g) (fun {m n} hmn =>
    SModEq.symm (SModEq.sub_mem.mpr ((belongs _ _).mpr (hn hmn))))
  refine ⟨x, fun n => ?_⟩
  obtain ⟨y,hy⟩ := (belongs _ _).mp (SModEq.sub_mem.mp (hx (n+1)).symm)
  exact ⟨y, by rw [hy]; change x = f n + (x - f n); abel⟩

variable {P Q : ModuleCat.{0} R}

theorem separated (hc : IsAdicComplete I R) (hQ : FP Q) (f : P ⟶ Q)
    (h : ∀ n : ℕ, ∃ g : P ⟶ Q, r ^ (n+1) • g = f) : f = 0 := by
  obtain ⟨_,_⟩ := hQ
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => zero (IsAdicComplete.of_finite_projective I Q) (f x) ?_
  intro n
  obtain ⟨g,hg⟩ := h n
  exact ⟨g x, CategoryTheory.congr_fun hg x⟩

/-- Paper: Complete Lemma I.3.4.2.5, p. 96. Compatible maps on fixed
projective presentations have a limit with the prescribed reductions. -/
theorem hom_limit (hc : IsAdicComplete I R) (hP : FP P) (hQ : FP Q) (f : ℕ → (P ⟶ Q))
    (h : ∀ n, ∃ y, f (n+1) = f n + r ^ (n+1) • y) :
    ∃ x : P ⟶ Q, ∀ n, ∃ y, x = f n + r ^ (n+1) • y := by
  obtain ⟨_,_⟩ := hQ
  have ch := IsAdicComplete.of_finite_projective I Q
  have lim (x : P) : ∃ u : Q, ∀ n, ∃ y, u = f n x + r ^ (n+1) • y := by
    apply scalar_limit ch (fun n => f n x)
    intro n
    obtain ⟨y,hy⟩ := h n
    exact ⟨y x, CategoryTheory.congr_fun hy x⟩
  choose a b hab using lim
  let l : P →ₗ[R] Q := {
    toFun := a
    map_add' x y := by
      apply sub_eq_zero.mp
      apply zero ch
      intro n
      refine ⟨b (x+y) n - (b x n + b y n), ?_⟩
      rw [hab (x+y) n, hab x n, hab y n, map_add, smul_sub, smul_add]
      abel
    map_smul' c x := by
      apply sub_eq_zero.mp
      apply zero ch
      intro n
      refine ⟨b (c • x) n - c • b x n, ?_⟩
      rw [hab (c • x) n, hab x n, map_smul, smul_sub, smul_comm (r ^ (n+1)) c, smul_add]
      simp only [RingHom.id_apply, add_sub_add_left_eq_sub] }
  refine ⟨ofHom l, fun n => ?_⟩
  obtain ⟨y,hy⟩ := divides (r := r ^ (n+1)) hP (ofHom l - f n) (fun x =>
    ⟨b x n, (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (hab x n).symm))⟩)
  exact ⟨y, by rw [hy, add_comm, sub_add_cancel]⟩
end

theorem sequence {X : Type*} (P : ℕ → X → Prop) (K : ℕ → X → X → Prop)
    (init : ∃ x, P 0 x) (step : ∀ n x, P n x → ∃ y, P (n+1) y ∧ K n x y) :
    ∃ f : ℕ → X, (∀ n, P n (f n)) ∧ ∀ n, K n (f n) (f (n+1)) := by
  let F : ∀ n, {x // P n x} := Nat.rec ⟨init.choose, init.choose_spec⟩ fun n x =>
    ⟨(step n x.val x.property).choose, (step n x.val x.property).choose_spec.1⟩
  exact ⟨fun n => (F n).val, fun n => (F n).property,
    fun n => (step n _ (F n).property).choose_spec.2⟩

section Projectors
variable {R T : Type} [CommRing R] [CommRing T] {p : R →+* T} {r : R} {n : ℕ}

private theorem projector (hp : Quot p r) (hc : IsAdicComplete (Ideal.span {r}) R)
    (e : (Fin n → T) →ₗ[T] (Fin n → T)) (he : e ∘ₗ e = e) :
    ∃ E : (Fin n → R) →ₗ[R] (Fin n → R), E ∘ₗ E = E ∧
      ∀ x, p ∘ E x = e (p ∘ x) := by
  have h : IsIdempotentElem (LinearMap.toMatrix' e) := by
    rw [IsIdempotentElem, ← LinearMap.toMatrix'_comp, he]
  have := IsAdicComplete.of_finite_projective (Ideal.span {r}) (Matrix (Fin n) (Fin n) R)
  have hh (x : Matrix (Fin n) (Fin n) R) :
      p.mapMatrix x = 0 ↔ x ∈ Ideal.span {r} • (⊤ : Submodule R (Matrix (Fin n) (Fin n) R)) := by
    simp only [RingHom.mapMatrix_apply, ← Matrix.ext_iff, Matrix.map_apply, Matrix.zero_apply,
      hp.ker, Matrix.mem_ideal_smul_top_iff, Ideal.mem_span_singleton]
  have hs : LinearMap.toMatrix' e ∈ Set.range
      (p.mapMatrix : Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) T) := by
    choose a ha using fun i j => hp.onto (LinearMap.toMatrix' e i j)
    exact ⟨Matrix.of a, Matrix.ext ha⟩
  obtain ⟨A,hA,hred⟩ := IsAdicComplete.exists_isIdempotentElem_eq (Ideal.span {r})
    p.mapMatrix hh hs h
  refine ⟨A.mulVecLin, ?_, fun x => ?_⟩
  · rw [← Matrix.mulVecLin_mul, hA.eq]
  · rw [← LinearMap.toMatrix'_mulVec e, ← hred]
    exact funext (p.map_mulVec A x)

/-- Paper: Complete Lemma I.3.4.2.5, p. 96. Lift a presentation idempotent
once and use the same finite projective at all orders. -/
theorem lift_vertex (hp : Quot p r) (hc : IsAdicComplete (Ideal.span {r}) R)
    (N : ModuleCat.{0} T) (hN : FP N) :
    ∃ P : ModuleCat.{0} R, FP P ∧ Nonempty ((extendScalars p).obj P ≅ N) := by
  obtain ⟨_,_⟩ := hN
  obtain ⟨m,a,b,ha,_,hab⟩ := Module.Finite.exists_comp_eq_id_of_projective T N
  have he : (b ∘ₗ a) ∘ₗ (b ∘ₗ a) = b ∘ₗ a :=
    LinearMap.ext fun x => congrArg b (LinearMap.congr_fun hab (a x))
  obtain ⟨E,hE,hred⟩ := projector hp hc _ he
  have fix (x : E.range) : E.rangeRestrict x.val = x := by
    apply Subtype.ext
    obtain ⟨y,hy⟩ := x.property
    change E x.val = x.val
    rw [← hy]
    exact LinearMap.congr_fun hE y
  let P := ModuleCat.of R E.range
  let z : P ⟶ (restrictScalars p).obj N := ofHom (X := P) (Y := (restrictScalars p).obj N) {
    toFun x := a (p ∘ x.val)
    map_add' x y := by
      exact (congrArg a (show p ∘ (x+y).val = p ∘ x.val + p ∘ y.val from
        funext fun i => map_add p _ _)).trans (a.map_add _ _)
    map_smul' c x := by
      exact (congrArg a (show p ∘ (c • x).val = p c • (p ∘ x.val) from
        funext fun i => map_mul p _ _)).trans (a.map_smul _ _) }
  let l := ((extendRestrictScalarsAdj p).homEquiv P N).symm z
  have hl (x : E.range) : l (gen p (M := P) x) = a (p ∘ x.val) :=
    congrArg (fun g => g x) (((extendRestrictScalarsAdj p).homEquiv P N).apply_symm_apply z)
  have hi : Function.Injective l := by
    apply (injective_iff_map_eq_zero l.hom).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := gen_onto hp.onto P y
    change E.range at x
    have hz : a (p ∘ x.val) = 0 := (hl x).symm.trans hy
    have hv : p ∘ x.val = 0 := calc
      _ = p ∘ E x.val := congrArg (fun z : E.range => p ∘ z.val) (fix x).symm
      _ = b (a (p ∘ x.val)) := hred _
      _ = 0 := by rw [hz, map_zero]
    choose y hy using fun i => (hp.ker _).mp (congrFun hv i)
    have hr : r • E.rangeRestrict y = x := by
      rw [← map_smul, show r • y = x.val from funext fun i => (hy i).symm, fix]
    change gen p (M := P) x = 0
    rw [← hr]
    exact (gen_smul (P := P) p r _).trans (by rw [hp.zero, zero_smul])
  have hs : Function.Surjective l := by
    intro y
    obtain ⟨w, hw⟩ := ha y
    choose x hx using fun i => hp.onto (w i)
    refine ⟨gen p (M := P) (E.rangeRestrict x), (hl _).trans ?_⟩
    change a (p ∘ E x) = y
    rw [hred, show p ∘ x = w from funext hx, LinearMap.comp_apply]
    exact (LinearMap.congr_fun hab _).trans hw
  have := (ConcreteCategory.isIso_iff_bijective l).mpr ⟨hi,hs⟩
  exact ⟨P, ⟨Module.Finite.of_surjective _ E.surjective_rangeRestrict,
    Module.Projective.of_split E.range.subtype E.rangeRestrict (LinearMap.ext fix)⟩, ⟨asIso l⟩⟩

end Projectors
end Step
end Masullo.ADII.Site.Lifting
