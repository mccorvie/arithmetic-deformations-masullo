module

public import Masullo.AppendixA.AffineDiagram.MixedModule

/-! Complete, Lemma A.4.2.21, pp. 523–524.

Change of scalars for completion at a prime, balanced maps on localized
tensors and gluing of compatible residue maps.
-/

noncomputable section
namespace Masullo.ADI.AffineDiagram.MixedProof
open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ

section
variable (p : Nat.Primes) {R T B : Type} [CommRing R] [CommRing T]
  [AddCommGroup B] [Module R B] [Module T B]
local notation "I" U:arg => Ideal.span {(p.val : U)}
local notation "Q" U:arg a:arg => (I U ^ a • ⊤ : Submodule U B)
local notation "C" U:arg => AdicCompletion (I U) B

private theorem power_membership (a : ℕ) (x : B) (hx : x ∈ Q R a) : x ∈ Q T a := by
  simp only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hx ⊢
  exact hx

private def changeQuot (a : ℕ) : B ⧸ Q R a →+ B ⧸ Q T a :=
  QuotientAddGroup.map (Q R a).toAddSubgroup (Q T a).toAddSubgroup (AddMonoidHom.id B)
    (fun x hx ↦ power_membership p (R := R) (T := T) a x hx)

private theorem reduce_comm {a b : ℕ} (h : a ≤ b) (x : B ⧸ Q R b) :
    AdicCompletion.transitionMap (I T) B h (changeQuot p b x) =
      changeQuot p a (AdicCompletion.transitionMap (I R) B h x) := by
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Change the scalar ring used for the completion at a rational prime. -/
public def transfer : C R →+ C T where
  toFun x := ⟨fun a ↦ changeQuot p (R := R) (T := T) a (x.val a), fun h ↦
    (reduce_comm p h _).trans (congrArg (changeQuot p _) (x.property h))⟩
  map_zero' := AdicCompletion.ext fun a ↦ map_zero (changeQuot p a)
  map_add' x y := AdicCompletion.ext fun a ↦ map_add (changeQuot p a) (x.val a) (y.val a)

public theorem transfer_of (x : B) :
    transfer p (R := R) (AdicCompletion.of (I R) B x) = AdicCompletion.of (I T) B x := by rfl

public theorem transfer_zero (x : C R) (a : ℕ) (hx : x.val a = 0) :
    (transfer p (T := T) x).val a = 0 :=
  (congrArg (changeQuot p a) hx).trans (map_zero _)

public theorem transfer_smul [Algebra R T] [IsScalarTower R T B] (t : R) (x : C T) :
    transfer p (T := R) (t • x) = t • transfer p (T := R) x := by
  ext a
  change changeQuot p (R := T) (T := R) a (t • x.val a) = t • changeQuot p (R := T) (T := R) a (x.val a)
  obtain ⟨b,hb⟩ := Submodule.Quotient.mk_surjective _ (x.val a)
  rw [← hb]
  rfl
end
section
variable (p : Nat.Primes) (R : Type) [CommRing R]
local notation "I" => Ideal.span {(p.val : R)}
local notation "C" => AdicCompletion I R

private theorem unit_completed (n : ℤ) (hn : ¬ (p.val : ℤ) ∣ n) : IsUnit (n : C) := by
  have hcop : IsCoprime n (p.val : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact (p.property.coprime_iff_not_dvd.mpr (fun h ↦ hn (Int.natCast_dvd.mpr h))).symm
  obtain ⟨a,b,hab⟩ := hcop
  have he : (a : C) * n + (b : C) * (p.val : C) = 1 := by
    simpa only [map_add, map_mul, map_one, Int.coe_castRingHom, Int.cast_natCast] using
      congrArg (Int.castRingHom C) hab
  have : IsAdicComplete ((I).map (algebraMap R C)) C := by
    rw [IsAdicComplete.map_algebraMap_iff]
    exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have hp : (p.val : C) ∈ Ring.jacobson C := by
    apply IsAdicComplete.le_jacobson ((I).map (algebraMap R C))
    rw [← map_natCast (algebraMap R C)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  refine isUnit_of_mul_isUnit_right (x := (a : C)) (Ideal.isUnit_of_sub_one_mem_jacobson _ ?_)
  have he' : (a : C) * n - 1 = -((b : C) * (p.val : C)) :=
    by rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq, he]
  rw [he']
  exact (Ring.jacobson C).neg_mem ((Ring.jacobson C).mul_mem_left _ hp)

public theorem lift_sp [Algebra S R] : Nonempty (Sp p →ₐ[S] C) := by
  have hu (z : primeToDenoms p) : IsUnit (algebraMap S C z.val) := by
    obtain ⟨n,hn,he⟩ := (mem_primeToDenoms p z.val).mp z.property
    rw [← he, map_intCast]
    exact unit_completed p R n hn
  exact ⟨{ IsLocalization.lift hu with commutes' := fun x ↦ IsLocalization.lift_eq hu x }⟩
end
section
variable {A B R M E W : Type*} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A R] [Algebra B R] [AddCommGroup M] [Module A M]
    [AddCommGroup E] [Module B E] [AddCommGroup W] [Module R W]

-- Extend a biadditive map over each of the two base changes in turn.
private theorem liftAtoms (b : M →+ E →+ W)
    (hA : ∀ (a : A) z w, b (a • z) w = algebraMap A R a • b z w)
    (hB : ∀ (a : B) z w, b z (a • w) = algebraMap B R a • b z w) :
    ∃ L : ((R ⊗[A] M) ⊗[R] (R ⊗[B] E)) →ₗ[R] W,
      ∀ z w, L (((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w)) = b z w := by
  let : Module B W := Module.compHom W (algebraMap B R)
  let : IsScalarTower B R W := IsScalarTower.of_algebraMap_smul (fun a w ↦ rfl)
  let bL (z : M) : E →ₗ[B] W :=
    { toFun := b z
      map_add' := (b z).map_add
      map_smul' := fun c w ↦ hB c z w }
  let e : (E →ₗ[B] W) ≃ₗ[R] (R ⊗[B] E →ₗ[R] W) := LinearMap.liftBaseChangeEquiv R
  let K : M →+ (R ⊗[B] E →ₗ[R] W) :=
    { toFun := fun z ↦ e (bL z)
      map_zero' := by
        rw [← e.map_zero]
        apply congrArg e
        ext w
        exact congrArg (fun f : E →+ W ↦ f w) (b.map_zero)
      map_add' := by
        intro x y
        rw [← e.map_add]
        apply congrArg e
        ext w
        exact congrArg (fun f : E →+ W ↦ f w) (b.map_add x y) }
  let : Module A (R ⊗[B] E →ₗ[R] W) := Module.compHom _ (algebraMap A R)
  let : IsScalarTower A R (R ⊗[B] E →ₗ[R] W) := IsScalarTower.of_algebraMap_smul (fun a w ↦ rfl)
  let J : M →ₗ[A] (R ⊗[B] E →ₗ[R] W) :=
    { toFun := K
      map_add' := K.map_add
      map_smul' := by
        intro a z
        change e (bL (a • z)) = algebraMap A R a • e (bL z)
        rw [← e.map_smul]
        apply congrArg e
        ext w
        exact hA a z w }
  refine ⟨TensorProduct.lift (J.liftBaseChange R), ?_⟩
  intro z w
  rw [TensorProduct.lift.tmul, LinearMap.liftBaseChange_one_tmul]
  change (bL z).liftBaseChange R ((1 : R) ⊗ₜ[B] w) = _
  exact LinearMap.liftBaseChange_one_tmul R (bL z) w
end

section
variable {A B R M E W : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing W]
    [Algebra A R] [Algebra B R] [AddCommGroup M] [Module A M] [AddCommGroup E] [Module B E]

/-- Multiply the two coefficient evaluations over their common ambient
and extend across localization at the diagonal lift. -/
public theorem balanced (s : R) (ρ : R →+* W) (hs : ρ s = 1)
    (f : M →+ W) (g : E →+ W)
    (hf : ∀ a x, f (a • x) = ρ (algebraMap A R a) * f x)
    (hg : ∀ b x, g (b • x) = ρ (algebraMap B R b) * g x) :
    ∃ L : LocalizedModule (Submonoid.powers s) ((R ⊗[A] M) ⊗[R] (R ⊗[B] E)) →+ W,
      (∀ c x, L (c • x) = ρ c * L x) ∧
      ∀ x y, L (LocalizedModule.mk (((1 : R) ⊗ₜ[A] x) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] y)) 1) =
        f x * g y := by
  let : Module R W := Module.compHom W ρ
  let b : M →+ E →+ W :=
    { toFun := fun x ↦ (AddMonoidHom.mulLeft (f x)).comp g
      map_zero' := AddMonoidHom.ext fun y ↦ (congrArg (· * g y) (map_zero f)).trans (zero_mul _)
      map_add' := fun x z ↦ AddMonoidHom.ext fun y ↦
        (congrArg (· * g y) (map_add f x z)).trans (add_mul _ _ _) }
  have h₁ (a : A) (z : M) (w : E) : b (a • z) w = algebraMap A R a • b z w :=
    (congrArg (· * g w) (hf a z)).trans (mul_assoc _ _ _)
  have h₂ (a : B) (z : M) (w : E) : b z (a • w) = algebraMap B R a • b z w :=
    (congrArg (f z * ·) (hg a w)).trans (mul_left_comm _ _ _)
  obtain ⟨L,hL⟩ := liftAtoms b h₁ h₂
  have units (t : Submonoid.powers s) : IsUnit (algebraMap R (Module.End R W) t.val) := by
    have h : ρ t.val = 1 := by
      obtain ⟨r,hr⟩ := t.property
      rw [← hr, map_pow, hs, one_pow]
    have he : algebraMap R (Module.End R W) t.val = 1 :=
      LinearMap.ext fun x ↦ (congrArg (· * x) h).trans (one_mul _)
    rw [he]; exact isUnit_one
  let F := LocalizedModule.lift (Submonoid.powers s) L units
  exact ⟨F.toAddMonoidHom, fun c x ↦ F.map_smul c x, fun x y ↦
    (LocalizedModule.lift_mk_one (Submonoid.powers s) L units _).trans (hL x y)⟩
end

section
variable {T V : Type} [CommRing T] [AddCommGroup V] (I : Ideal T)
local notation "W" => AdicCompletion I T

/-- Glue additive residue maps when each finite segment is represented
by an element of the completed ring. -/
public theorem lift_residues (F : ∀ a : ℕ, V →+ T ⧸ I^a)
    (h : ∀ b : ℕ, ∀ x, ∃ w : W, ∀ a ≤ b, F a x = AdicCompletion.evalₐ I a w) :
    ∃ L : V →+ W, ∀ a x, AdicCompletion.evalₐ I a (L x) = F a x := by
  have hi (a : ℕ) : I^a ≤ I^a • (⊤ : Ideal T) := by rw [smul_eq_mul, Ideal.mul_top]
  let f (a : ℕ) := (Ideal.Quotient.factor (hi a)).toAddMonoidHom.comp (F a)
  have app (x : V) (w : W) (a : ℕ) (ha : F a x = AdicCompletion.evalₐ I a w) :
      f a x = w.val a :=
    (congrArg (Ideal.Quotient.factor (hi a)) ha).trans
      (AdicCompletion.factor_evalₐ_eq_eval I w (hi a))
  have compat (x : V) {a b : ℕ} (hab : a ≤ b) :
      AdicCompletion.transitionMap I T hab (f b x) = f a x := by
    obtain ⟨w,hw⟩ := h b x
    rw [app x w b (hw b le_rfl),app x w a (hw a hab)]
    exact w.property hab
  let L : V →+ W :=
    { toFun := fun x ↦ ⟨fun a ↦ f a x, fun h ↦ compat x h⟩
      map_zero' := AdicCompletion.ext fun a ↦ map_zero (f a)
      map_add' := fun x y ↦ AdicCompletion.ext fun a ↦ map_add (f a) x y }
  refine ⟨L,fun a x ↦ ?_⟩
  obtain ⟨w,hw⟩ := h a x
  have he : I ^ a • (⊤ : Ideal T) ≤ I^a := by rw [smul_eq_mul, Ideal.mul_top]
  rw [hw a le_rfl, ← AdicCompletion.factor_eval_eq_evalₐ I _ he,
    ← AdicCompletion.factor_eval_eq_evalₐ I w he]
  exact congrArg (Submodule.factor he) (app x w a (hw a le_rfl))

public theorem eval_zero (a : ℕ) (x : W) (hx : AdicCompletion.evalₐ I a x = 0) : x.val a = 0 := by
  have hi : I^a ≤ I^a • (⊤ : Ideal T) := by rw [smul_eq_mul, Ideal.mul_top]
  exact (AdicCompletion.factor_evalₐ_eq_eval I x hi).symm.trans
    ((congrArg (Ideal.Quotient.factor hi) hx).trans (map_zero _))
end
end Masullo.ADI.AffineDiagram.MixedProof
