module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Normal
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Generation_Imports

/-! Complete, Lemma II.3.1.2.1, pp. 173–174. Generation of the algebra of
functions on the tangent quotient by the divided equations. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison.Displacements
open CategoryTheory AlgebraicTopology ADII.Hab ADII.Hab.TangentNerve
open ADII.Hab.PowerDescent ADII.ToricPresentation KaehlerDifferential MvPolynomial
open scoped TensorProduct Simplicial ChangeOfRings

section
variable {Y B : Type} [CommRing B] {M : Type} [AddCommGroup M] [Module B M] [Module.Projective B M]
  {d i : ℕ} (v : Fin d → M) (r : Y → Fin (i+1) → Fin d → B)
local notation "T" => tangent B v
local notation "Q" => ((Fin (i+1) → Fin d → B) ⧸ diagonal (T) i)

private theorem linear_in (H : Subalgebra B (Y → B))
    (p : M →ₗ[B] ((Y → B) ⧸ H.toSubmodule))
    (hp : ∀ j k, p (v k) = H.toSubmodule.mkQ (fun y => r y j k))
    (l : Module.Dual B Q) :
    (fun y => l ((diagonal (T) i).mkQ (r y))) ∈ H := by
  obtain ⟨a,ha⟩ := Module.projective_lifting_property H.toSubmodule.mkQ p H.toSubmodule.mkQ_surjective
  let q (y : Y) : Module.Dual B M := (LinearMap.proj y).comp a
  let s (y : Y) (j : Fin (i+1)) (k : Fin d) := r y j k - q y (v k)
  have hs (j k) : (fun y => s y j k) ∈ H := by
    change ((fun y => r y j k) - a (v k)) ∈ H.toSubmodule
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, ← hp, ← ha]
    exact sub_self _
  have he (y : Y) : (diagonal (T) i).mkQ (s y) = (diagonal (T) i).mkQ (r y) := by
    have h : (diagonal (T) i).mkQ (fun _ => (T) (q y)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨q y,rfl⟩
    rw [show s y = r y - (fun _ => (T) (q y)) by
      funext j k
      rw [Pi.sub_apply, Pi.sub_apply, tangent_apply]]
    rw [map_sub, h, sub_zero]
  let m := l.comp (diagonal (T) i).mkQ
  let E (j : Fin (i+1)) (k : Fin d) : Fin (i+1) → Fin d → B :=
    Pi.single j (Pi.single k 1)
  have hsum (y : Y) : (∑ j, ∑ k, s y j k • E j k) = s y := by
    funext j k
    simp [E, Finset.sum_apply, Pi.single_apply, ite_apply]
  have hx : (fun y => l ((diagonal (T) i).mkQ (r y))) =
      ∑ j, ∑ k, m (E j k) • (fun y => s y j k) := by
    funext y
    rw [← he, ← hsum]
    change m _ = _
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hx]
  exact H.sum_mem fun j _ => H.sum_mem fun k _ => H.smul_mem (hs j k) _

private theorem polynomial_in (H : Subalgebra B (Y → B))
    (p : M →ₗ[B] ((Y → B) ⧸ H.toSubmodule))
    (hp : ∀ j k, p (v k) = H.toSubmodule.mkQ (fun y => r y j k))
    (z : SymmetricAlgebra B (Module.Dual B Q)) :
    (fun y => value ((diagonal (T) i).mkQ (r y)) z) ∈ H := by
  induction z using SymmetricAlgebra.induction with
  | algebraMap b =>
    simp only [AlgHom.commutes]
    exact H.algebraMap_mem b
  | ι l =>
    simp only [value_ι]
    exact linear_in v r H p hp l
  | mul x y hx hy =>
    simp only [map_mul]
    exact H.mul_mem hx hy
  | add x y hx hy =>
    simp only [map_add]
    exact H.add_mem hx hy
end

section

open scoped TensorProduct
variable {S R D : Type} [CommRing S] [CommRing R] [CommRing D] [Algebra S R] [Algebra S D]
  {M : Type} [AddCommGroup M] [Module (D ⊗[S] R) M]
local notation "B" => D ⊗[S] R
local notation "b[" u "]" => (1 : D) ⊗ₜ[S] u

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private theorem descend_variation (δ : R → M)
    (add : ∀ a b, δ (a+b) = δ a + δ b) (base : ∀ s, δ (algebraMap S R s) = 0)
    (mul : ∀ a c, δ (a*c) = b[a] • δ c + b[c] • δ a) :
    ∃ p : Ω[B⁄D] →ₗ[B] M, ∀ z, p (KaehlerDifferential.D D (B) b[z]) = δ z := by
  let mR : Module R (M) := Module.compHom (M) (algebraMap R (B))
  let mS : Module S (M) := Module.compHom (M) (algebraMap S (B))
  have : IsScalarTower R (B) (M) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower S (B) (M) := IsScalarTower.of_algebraMap_smul fun s x => by
    change algebraMap S (D ⊗[S] R) s • x = algebraMap S (D ⊗[S] R) s • x
    rfl
  have : IsScalarTower S R (M) := IsScalarTower.to₁₂₄ S R (B) (M)
  let f : R →ₗ[S] M :=
    { toFun := δ
      map_add' := add
      map_smul' := fun s a => by
        rw [Algebra.smul_def, mul, base, smul_zero, add_zero, RingHom.id_apply]
        change algebraMap R (B) (algebraMap S R s) • δ a = algebraMap S (B) s • δ a
        rw [← IsScalarTower.algebraMap_apply] }
  let df := Derivation.mk' f mul
  refine ⟨(df.liftKaehlerDifferential.liftBaseChange (B)).comp
    (tensorKaehlerEquiv S D R (B)).symm.toLinearMap, fun z => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorKaehlerEquiv_symm_D_tmul,
    map_one, LinearMap.liftBaseChange_one_tmul, Derivation.liftKaehlerDifferential_comp_D]
  rfl

end

section

variable {D B P R U S Y : Type} [CommRing D] [CommRing B] [CommRing P]
  [CommRing R] [CommRing U] [CommRing S] [Algebra S R]
  (H : Subalgebra B (Y → B)) (ev : Y → P →+* U) (o : Y) (t : U)
  (ρ : U →+* B) (q : P →+* R) (b : R →+* B)
local notation "M" => ((Y → B) ⧸ Subalgebra.toSubmodule H)

private theorem variation_descends (ht : IsLeftRegular t) (hz : ρ t = 0)
    (hq : Function.Surjective q) (hb : ∀ f, ρ (ev o f) = b (q f))
    (hs : ∀ s : S, ∃ f, q f = algebraMap S R s ∧ ∀ y, ev y f = ev o f)
    (ha : ∀ f y, t ∣ ev y f - ev o f)
    (hk : ∀ f, q f = 0 → ∃ w : Y → U, (∀ y, ev y f = t * w y) ∧ (fun y => ρ (w y)) ∈ H) :
    ∃ δ : R → M, (∀ a c, δ (a+c) = δ a + δ c) ∧ (∀ s, δ (algebraMap S R s) = 0) ∧
      (∀ a c, δ (a*c) = b a • δ c + b c • δ a) ∧
      ∀ f (w : Y → U), (∀ y, ev y f - ev o f = t * w y) →
        δ (q f) = H.toSubmodule.mkQ (fun y => ρ (w y)) := by
  let π := H.toSubmodule.mkQ
  choose w hw using fun f y => (ha f y : ∃ z, ev y f - ev o f = t * z)
  choose l hl using fun a => hq a
  let δ (a : R) := π (fun y => ρ (w (l a) y))
  have rule (f : P) (u : Y → U) (hu : ∀ y, ev y f - ev o f = t * u y) :
      δ (q f) = π (fun y => ρ (u y)) := by
    obtain ⟨z,hz',hm⟩ := hk (l (q f) - f) (by rw [map_sub,hl,sub_self])
    have he (y : Y) : w (l (q f)) y - u y = z y - z o := by
      apply ht
      beta_reduce
      rw [mul_sub, mul_sub, ← hw, ← hu, ← hz', ← hz', map_sub, map_sub]
      ring
    unfold δ
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    have eq : (fun y => ρ (w (l (q f)) y)) - (fun y => ρ (u y)) =
        (fun y => ρ (z y)) - algebraMap B (Y → B) (ρ (z o)) := by
      funext y
      exact ((map_sub ρ _ _).symm.trans (congrArg ρ (he y))).trans (map_sub ρ _ _)
    rw [eq]
    exact H.sub_mem hm (H.algebraMap_mem _)
  refine ⟨δ,?_,?_,?_,rule⟩
  · intro a c
    obtain ⟨f,rfl⟩ := hq a
    obtain ⟨k,rfl⟩ := hq c
    rw [← map_add, rule f _ (hw f), rule k _ (hw k), ← map_add]
    refine (rule (f+k) (fun y => w f y + w k y) ?_).trans (congrArg π (funext fun y => map_add ρ _ _))
    intro y
    rw [map_add, map_add, mul_add, ← hw, ← hw]
    ring
  · intro a
    obtain ⟨f,hf,he⟩ := hs a
    rw [← hf, rule f (fun _ => 0) (by intro y; rw [he, sub_self, mul_zero])]
    simp only [map_zero, show (fun _ : Y => (0 : B)) = 0 from rfl]
  · intro a c
    obtain ⟨f,rfl⟩ := hq a
    obtain ⟨k,rfl⟩ := hq c
    rw [← map_mul, rule f _ (hw f), rule k _ (hw k), ← map_smul, ← map_smul, ← map_add]
    refine (rule (f*k) (fun y => ev o f * w k y + ev o k * w f y + t * w f y * w k y) ?_).trans
      (congrArg π ?_)
    · intro y
      rw [map_mul, map_mul, sub_eq_iff_eq_add.mp (hw f y), sub_eq_iff_eq_add.mp (hw k y)]
      ring
    · funext y
      simp only [map_add, map_mul, hz, zero_mul, add_zero, hb, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]

end

section

variable {V K D B : Type} [CommRing V] [CommRing K] [Algebra V K]
  [CommRing D] [CommRing B] [Algebra D B] {g : V →+* D} {t : V} {d : ℕ}
  {Z : PolynomialNerve V K d} {L : ChartLift B g t} {x : Fin d → L.U}
  (F : Displacements Z L x) (v : Fin d → Ω[B⁄D]) (i : ℕ)

local notation "u" => algebraMap V (ChartLift.U L) t
local notation "T" => tangent B v
local notation "Y" => Fin (i+1) → Fin d → ChartLift.U L
local notation "W" => Fin (i+1) → Fin d → B
local notation "O" => SymmetricAlgebra B (Module.Dual B ((W) ⧸ diagonal (T) i))
local notation "pt(" y ")" => Submodule.mkQ (diagonal (T) i) (fun j k => ChartLift.reduce L (y j k))


private theorem value_range
    (a : (ModuleCat.extendScalars g).obj (Z.modules.obj ⦋i⦌) →ₗ[D] O)
    (ha : ∀ (y : Y) (z : Z.ring i), value pt(y) (a ((1 : D) ⊗ₜ[V,g] z)) = L.reduce (F.eval i y z)) :
    ∃ H : Subalgebra D (Y → B),
      (∀ z, (fun y => L.reduce (F.eval i y z)) ∈ H) ∧
      (∀ f ∈ H, ∃ z, ∀ y, value pt(y) (a z) = f y) := by
  let := g.toAlgebra
  let := ((algebraMap D B).comp g).toAlgebra
  have : IsScalarTower V D B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e : Z.ring i →ₐ[V] (Y → B) :=
    { toFun := fun z y => L.reduce (F.eval i y z)
      map_one' := funext fun y => by simp only [map_one]; rfl
      map_zero' := funext fun y => by simp only [map_zero]; rfl
      map_mul' := fun z w => funext fun y => by simp only [map_mul]; rfl
      map_add' := fun z w => funext fun y => by simp only [map_add]; rfl
      commutes' := fun c => funext fun y => by rw [AlgHom.commutes, L.scalar]; rfl }
  let b := Algebra.TensorProduct.lift (Algebra.ofId D (Y → B)) e (fun _ _ => Commute.all _ _)
  refine ⟨b.range, fun z => ⟨(1 : D) ⊗ₜ[V] z, ?_⟩, ?_⟩
  · change b ((1 : D) ⊗ₜ[V] z) = e z
    unfold b
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rintro _ ⟨z,rfl⟩
  refine ⟨z, fun y => ?_⟩
  change value pt(y) (a z) = b z y
  induction z using TensorProduct.inductionOn with
  | add x z hx hz => erw [map_add, map_add, map_add, Pi.add_apply, hx, hz]
  | tmul c z =>
    have he : b (c ⊗ₜ[V] z) = c • e z := by
      unfold b
      rw [Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
      rfl
    rw [he, Pi.smul_apply]
    change value _ (a (c ⊗ₜ[V] z)) = c • L.reduce (F.eval i y z)
    have hsm : value pt(y) (c • a ((1 : D) ⊗ₜ[V] z)) = c • value pt(y) (a ((1 : D) ⊗ₜ[V] z)) :=
      map_smul ((value pt(y)).toLinearMap.restrictScalars D) c _
    erw [← ha, ← hsm, ← map_smul]
    exact congrArg (fun z => value pt(y) (a z)) (show (c ⊗ₜ[V] z) = c • ((1 : D) ⊗ₜ[V] z) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])

end
section

variable {A S R V K D : Type} [CommRing A] [CommRing S] [CommRing R] [CommRing V]
  [CommRing K] [Algebra V K] [CommRing D] [Algebra S D] [Algebra S R]
  {g : V →+* D} {t : V} {d : ℕ}
  {Z : PolynomialNerve V K d}
  {L : ChartLift (D ⊗[S] R) g t} {x : Fin d → L.U}
  (F : Displacements Z L x) (r : Fin d → R) (i : ℕ)

local notation "B" => D ⊗[S] R
local notation "u" => algebraMap V (ChartLift.U L) t
local notation "Y" => Fin (i+1) → Fin d → ChartLift.U L
local notation "P" => MvPolynomial (Fin ((i+1)*d)) A
local notation "v" => fun j : Fin d => KaehlerDifferential.D D (B) ((1 : D) ⊗ₜ[S] r j)

private theorem constant_range (H : Subalgebra D (Y → B))
    (hi : ∀ z, (fun y => L.reduce (F.eval i y z)) ∈ H)
    (q : P →+* R) (hq : Function.Surjective q) (a : P →+* Z.ring i)
    (ha : ∀ p y, L.reduce (F.eval i y (a p)) = (1 : D) ⊗ₜ[S] q p) (b : B) :
    (fun _ : Y => b) ∈ H := by
  induction b using TensorProduct.inductionOn with
  | add x y hx hy => exact H.add_mem hx hy
  | tmul c z =>
    obtain ⟨p,rfl⟩ := hq z
    have h := hi (a p)
    have he : (fun y => L.reduce (F.eval i y (a p))) = (fun _ => (1 : D) ⊗ₜ[S] q p) :=
      funext (ha p)
    rw [he] at h
    have he' : (fun _ : Y => c ⊗ₜ[S] q p) = c • (fun _ => (1 : D) ⊗ₜ[S] q p) := by
      funext y
      rw [Pi.smul_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he']
    exact H.smul_mem h _

private theorem variation_dvd (a : P →+* Z.ring i)
    (hc : ∀ c, ∃ w, a (C c) = algebraMap V _ w)
    (hx : ∀ j, a (X j) = ⟨X j,Z.hasX i j⟩) (f : P) (y : Y) :
    (u) ∣ F.eval i y (a f) - F.eval i 0 (a f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨w,hw⟩ := hc c
    rw [hw, AlgHom.commutes, AlgHom.commutes, sub_self]
    exact dvd_zero _
  | add f k hf hk =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact dvd_add hf hk
  | mul_X f j hf =>
    rw [map_mul, map_mul, map_mul, hx, F.variable_value, F.variable_value, Pi.zero_apply,
      Pi.zero_apply, mul_zero, add_zero, mul_add, add_sub_right_comm, ← sub_mul]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

/-- Once every equation is divided, the displacement functions generate all
polynomials on the quotient by diagonal tangent vectors. -/
theorem normal_surjective [Algebra ℚ (B)] [Module.Finite (B) Ω[B⁄D]] [Module.Projective (B) Ω[B⁄D]]
    (hs : Submodule.span (B) (Set.range (v)) = ⊤)
    (q : P →+* R) (hq : Function.Surjective q)
    (hqX : ∀ j, q (X j) = r (finProdFinEquiv.symm j).2)
    (hqC : ∀ s, ∃ c, q (C c) = algebraMap S R s)
    (a : P →+* Z.ring i) (hc : ∀ c, ∃ w, a (C c) = algebraMap V _ w)
    (hx : ∀ j, a (X j) = ⟨X j,Z.hasX i j⟩)
    (ha : ∀ p y, L.reduce (F.eval i y (a p)) = (1 : D) ⊗ₜ[S] q p)
    (hk : ∀ f, q f = 0 → ∃ z, t • z = a f)
    (b : (ModuleCat.extendScalars g).obj (Z.modules.obj ⦋i⦌) →ₗ[D]
        SymmetricAlgebra (B) (Module.Dual (B) ((Fin (i+1) → Fin d → B) ⧸ diagonal (tangent (B) (v)) i)))
    (hb : ∀ (y : Y) (z : Z.ring i), value ((diagonal (tangent (B) (v)) i).mkQ
      (fun j k => L.reduce (y j k))) (b ((1 : D) ⊗ₜ[V,g] z)) = L.reduce (F.eval i y z)) :
    Function.Surjective b := by
  obtain ⟨H,hi,hh⟩ := F.value_range (v) i b hb
  let J : Subalgebra (B) (Y → B) :=
    { H.toSubsemiring with
      algebraMap_mem' := F.constant_range i H hi q hq a ha }
  let ev (y : Y) := (F.eval i y).toRingHom.comp a
  have hz : L.reduce (u) = 0 := (L.kernel _).mpr dvd_rfl
  have ht (s : S) : ∃ p, q p = algebraMap S R s ∧ ∀ y, ev y p = ev 0 p := by
    obtain ⟨c,hc'⟩ := hqC s
    obtain ⟨w,hw⟩ := hc c
    refine ⟨_,hc',fun y => ?_⟩
    change F.eval i y (a (C c)) = F.eval i 0 (a (C c))
    rw [hw,AlgHom.commutes,AlgHom.commutes]
  have he (f : P) (hf : q f = 0) : ∃ w : Y → L.U,
      (∀ y, ev y f = u * w y) ∧ (fun y => L.reduce (w y)) ∈ J := by
    obtain ⟨z,hz'⟩ := hk f hf
    refine ⟨fun y => F.eval i y z, fun y => ?_, hi z⟩
    change F.eval i y (a f) = _
    rw [← hz', Algebra.smul_def, map_mul, AlgHom.commutes]
  let ι' : R →ₐ[S] B := Algebra.TensorProduct.includeRight
  obtain ⟨δ,hadd,hbase,hmul,hδ⟩ := variation_descends J ev 0 (u) L.reduce q ι'.toRingHom
    L.regular hz hq (fun f => ha f 0) ht (F.variation_dvd i a hc hx) he
  obtain ⟨p,hp⟩ := descend_variation (S := S) (D := D) δ hadd hbase hmul
  have hpt (j : Fin (i+1)) (k : Fin d) :
      p ((v) k) = J.toSubmodule.mkQ (fun y => L.reduce (y j k)) := by
    have hv : q (X (finProdFinEquiv (j,k))) = r k := by rw [hqX, Equiv.symm_apply_apply]
    rw [hp, ← hv]
    apply hδ _ (fun y => y j k)
    intro y
    change F.eval i y (a (X _)) - F.eval i 0 (a (X _)) = _
    rw [hx, F.variable_value, F.variable_value, Equiv.symm_apply_apply, Pi.zero_apply,
      Pi.zero_apply, mul_zero, add_zero, add_sub_cancel_left]
  intro z
  obtain ⟨w,hw⟩ := hh _ (polynomial_in (v) (fun y j k => L.reduce (y j k)) J p hpt z)
  exact ⟨w,point_ext (L := L) (v) hs i hw⟩

end
end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison.Displacements
