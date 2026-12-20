module

public import Masullo.PartI.Chapter1.HFactorialFiltration
public import Masullo.PartI.Chapter1.Envelopes.PrimePowerTensor
import Masullo.PartI.Chapter1.Completion.FactorialCompletionLimit

/-! The h-factorial ideals on the uncompleted tensor product of the prime-wise
fraction algebras in Complete, Part I, Chapter 1. -/

public section
noncomputable section

namespace Masullo.ADII

open scoped Pointwise TensorProduct

local notation "S" => Polynomial ℤ

universe u v w

variable {P : Type u} [CommRing P] [Algebra S P]
variable {R : Type v} [CommRing R] [Algebra S R]

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The global relatively regular
case allows finite and countable lists. The local case uses a finite polynomial
ambient algebra and the local equations of Proposition I.1.2.4.3. -/
inductive FractionalPresentation : Presentation P R → Type (max u v)
  | regular (V : Setup P R) : FractionalPresentation V.toPresentation
  | localPolynomial (U : Presentation P R)
      (poly : ∃ m : ℕ, Nonempty (MvPolynomial (Fin m) S ≃ₐ[S] P)) :
      FractionalPresentation U

namespace FractionalPresentation

variable {U : Presentation P R}

section

private theorem sw332_27_rationalTrunc_compare
    {A B : CommAlgCat.{u} P} (f : A →ₐ[P] B) (r : ℕ)
    (hf : Function.Bijective (truncMap f r)) :
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P) (T' := A)
      (Algebra.ofId _ _) r).toRingHom) ↔
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P) (T' := B)
      (Algebra.ofId _ _) r).toRingHom) := by
  let a := truncMap (T := CommAlgCat.of P P) (T' := A) (Algebra.ofId _ _) r
  let b := truncMap (T := CommAlgCat.of P P) (T' := B) (Algebra.ofId _ _) r
  let c := truncMap f r
  have hcomp :
      b.toRingHom = c.toRingHom.comp a.toRingHom := by
    ext x : 1
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (reduction B r) (f.commutes p).symm
  have hrat : rationalMap b.toRingHom =
      (rationalMap c.toRingHom).comp (rationalMap a.toRingHom) := by
    apply Algebra.TensorProduct.ext'
    intro q x
    simp only [rationalMap, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact congrArg (fun y => q ⊗ₜ[ℤ] y) (RingHom.congr_fun hcomp x)
  let eQ := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℤ] ℚ)
    (AlgEquiv.ofBijective c hf).toRingEquiv.toIntAlgEquiv
  have hc : Function.Bijective (rationalMap c.toRingHom) := eQ.bijective
  change Function.Bijective (rationalMap a.toRingHom) ↔
    Function.Bijective (rationalMap b.toRingHom)
  rw [hrat]
  refine ⟨fun h => hc.comp h, fun h => ⟨?_, ?_⟩⟩
  · intro x y hxy
    exact h.injective (congrArg (rationalMap c.toRingHom) hxy)
  · intro y
    obtain ⟨x, hx⟩ := h.surjective (rationalMap c.toRingHom y)
    exact ⟨x, hc.injective hx⟩

end

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The named coefficient map
induces the rational comparison at every positive precision on the fractional
tensor product itself. -/
theorem rationalTrunc_bijective (V : FractionalPresentation U) (k : ℕ) :
    Function.Bijective
      (rationalMap (truncMap (T := CommAlgCat.of P P) (T' := U.toAmbient.Bf U.J)
        (Algebra.ofId _ _) (k + 1)).toRingHom) := by
  cases V with
  | regular W =>
      exact (sw332_27_rationalTrunc_compare W.fractionComparison _
        (fractional_trunc W k)).mp
        ((sw332_27_rationalTrunc_compare (toCompletion W.B) _
          (completion_trunc W k)).mpr (rational_trunc W k))
  | localPolynomial _ poly =>
      exact (sw332_27_rationalTrunc_compare (toCompletion (U.toAmbient.Bf U.J)) _
        (local_completion_trunc U poly k)).mpr (local_rational_trunc U poly k)

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Identify the quotient of the
uncompleted fractional tensor product by h with the ordinary PD envelope. -/
@[expose] def specialFiberEquiv (V : FractionalPresentation U) :
    trunc (U.toAmbient.Bf U.J) 1 ≃ₐ[P] U.C :=
  match V with
  | .regular W => (AlgEquiv.ofBijective (truncMap W.fractionComparison 1)
      (fractional_trunc W 0)).symm.trans (Classical.choice (integral_fiber W))
  | .localPolynomial W poly => Classical.choice (local_integral_fiber W poly)

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Reduction at q = 1 on B. -/
def rho (V : FractionalPresentation U) : U.toAmbient.Bf U.J →+* U.C :=
  V.specialFiberEquiv.toRingHom.comp (reduction (U.toAmbient.Bf U.J) 1)

theorem rho_def (V : FractionalPresentation U) :
    V.rho = V.specialFiberEquiv.toRingHom.comp (reduction (U.toAmbient.Bf U.J) 1) := by rfl

theorem rho_coeff (V : FractionalPresentation U) (x : P) :
    V.rho (algebraMap P (U.toAmbient.Bf U.J) x) = algebraMap P U.C x := by
  exact V.specialFiberEquiv.commutes x

/-- Paper: Complete Equation (I.1.3.1.1), p. 36. Project B to the rational neighbourhood
at precision k+1 along (h,J). -/
def tau (V : FractionalPresentation U) (k : ℕ) : U.toAmbient.Bf U.J →+* U.T (k + 1) :=
  U.orderProjection (U.toAmbient.Bf U.J) (k + 1) (V.rationalTrunc_bijective k)

theorem tau_def (V : FractionalPresentation U) (k : ℕ) :
    V.tau k = U.orderProjection (U.toAmbient.Bf U.J) (k + 1) (V.rationalTrunc_bijective k) := by rfl

theorem tau_coeff (V : FractionalPresentation U) (k : ℕ) (x : P) :
    V.tau k (algebraMap P (U.toAmbient.Bf U.J) x) = U.toT (k + 1) x := by
  let B := U.toAmbient.Bf U.J
  let r := k + 1
  let f := truncMap (T := CommAlgCat.of P P) (T' := B) (Algebra.ofId _ _) r
  let e := AlgEquiv.ofBijective (rationalMap f.toRingHom) (V.rationalTrunc_bijective k)
  let j₀ := Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := trunc (CommAlgCat.of P P) r)
  let j₁ := Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := trunc B r)
  have he : e (j₀ (reduction (CommAlgCat.of P P) r x)) =
      j₁ (reduction B r (algebraMap P B x)) :=
    Algebra.TensorProduct.map_tmul _ _ _ _
  let q : trunc (CommAlgCat.of P P) r →+* P ⧸ U.a ^ r :=
    Ideal.Quotient.factor (Ideal.pow_right_mono le_sup_right r)
  change rationalMap q (e.symm (j₁ (reduction B r (algebraMap P B x)))) = _
  rw [← he, e.symm_apply_apply]
  exact Algebra.TensorProduct.map_tmul _ _ _ _

/-- Paper: Complete Equation (I.1.3.1.1), p. 36. The rational order ideals on B. -/
def F (V : FractionalPresentation U) : ℕ → Ideal (U.toAmbient.Bf U.J)
  | 0 => ⊤
  | k + 1 => RingHom.ker (V.tau k)

theorem F_def (V : FractionalPresentation U) :
    V.F = fun
      | 0 => ⊤
      | k + 1 => RingHom.ker (V.tau k) := by rfl

/-- Paper: Complete Definition I.1.3.3.1, p. 38. Multiply the rational
order ideals on B by the q-factorial scalars. -/
def G (V : FractionalPresentation U) : ℕ → Ideal (U.toAmbient.Bf U.J)
  | 0 => ⊤
  | k + 1 => algebraMap P (U.toAmbient.Bf U.J) (algebraMap S P (d (k + 1))) • V.F (k + 1)

theorem G_def (V : FractionalPresentation U) :
    V.G = fun
      | 0 => ⊤
      | k + 1 => algebraMap P (U.toAmbient.Bf U.J) (algebraMap S P (d (k + 1))) • V.F (k + 1) := by rfl

/-- Paper: Complete Definition I.1.3.3.1, p. 38. On B the h-factorial ideal
is the intersection of G at the ceiling of n/3 with the preimage under
reduction of n! times divided order n. -/
def H (V : FractionalPresentation U) : ℕ → Ideal (U.toAmbient.Bf U.J)
  | 0 => ⊤
  | k + 1 => V.G ((k + 1) ⌈/⌉ 3) ⊓
      ((pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers).level (k + 1)).comap V.rho

theorem H_def (V : FractionalPresentation U) :
    V.H = fun
      | 0 => ⊤
      | k + 1 => V.G ((k + 1) ⌈/⌉ 3) ⊓
          ((pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers).level (k + 1)).comap V.rho := by
  rfl

section

private theorem hfs338_F_eq (V : FractionalPresentation U) (n : ℕ) :
    V.F n = U.envelopeF n := by
  cases n with
  | zero => exact U.envelopeF_zero.symm
  | succ n =>
      show RingHom.ker (V.tau n) = RingHom.ker (U.envelopeTau (n + 1))
      rw [U.envelopeTau_unique _ _ (V.tau_coeff n)]

private theorem hfs338_G_eq (V : FractionalPresentation U) (n : ℕ) :
    V.G n = U.envelopeG n := by
  cases n with
  | zero => exact U.envelopeG_zero.symm
  | succ n =>
      rw [Presentation.envelopeG, ← hfs338_F_eq V]
      rfl

end

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. The ideals Hₙ on B decrease with n. -/
theorem H_antitone (V : FractionalPresentation U) : Antitone V.H := by
  intro i j hij
  cases i with
  | zero => exact le_top
  | succ i =>
      cases j with
      | zero => exact (Nat.not_succ_le_zero i hij).elim
      | succ j =>
          have hc := (gc_smul_ceilDiv (by decide : (0 : ℕ) < 3)).monotone_l hij
          rw [V.H_def]
          exact inf_le_inf (by simpa only [hfs338_G_eq] using U.envelopeG_antitone hc)
            (Ideal.comap_mono ((pdSystem _).anti hij))

section

/-- A map from the finite h-adic quotient to a rational algebra is determined by its
values on coefficients, because the rational coefficient comparison is surjective. -/
private theorem hfs338_trunc_hom_ext {A : CommAlgCat.{u} P} {Q : Type*}
    [CommRing Q] [Algebra ℚ Q] (r : ℕ)
    (bij : Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := A) (Algebra.ofId _ _) r).toRingHom))
    (f g : trunc A r →+* Q)
    (agree : ∀ x : P, f (algebraMap P (trunc A r) x) = g (algebraMap P (trunc A r) x)) :
    f = g := by
  let c := rationalMap (truncMap (T := CommAlgCat.of P P)
    (T' := A) (Algebra.ofId _ _) r).toRingHom
  let lift (j : trunc A r →+* Q) := j.toIntAlgHom.liftEquiv ℤ ℚ (trunc A r) Q
  have hcomp : (lift f).comp c = (lift g).comp c := by
    apply Algebra.TensorProduct.ext'
    intro q x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (q • ·) (agree p)
  ext x : 1
  obtain ⟨y, hy⟩ := bij.surjective (Algebra.TensorProduct.includeRight x)
  have hxy := DFunLike.congr_fun hcomp y
  change lift f (c y) = lift g (c y) at hxy
  rw [hy] at hxy
  simp only [Algebra.TensorProduct.includeRight_apply, lift, AlgHom.liftEquiv_tmul,
    one_smul] at hxy
  exact hxy

private theorem hfs338_special_hom_ext {A : CommAlgCat.{u} P}
    (bij : Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := A) (Algebra.ofId _ _) 1).toRingHom))
    (embed : U.C →+* ℚ ⊗[ℤ] trunc (CommAlgCat.of P P) 1)
    (inj : Function.Injective embed) (f g : trunc A 1 →ₐ[P] U.C) : f = g := by
  have he := hfs338_trunc_hom_ext 1 bij (embed.comp f.toRingHom) (embed.comp g.toRingHom)
    (fun x => congrArg embed ((f.commutes x).trans (g.commutes x).symm))
  exact AlgHom.ext fun x => inj (RingHom.congr_fun he x)

private theorem hfs338_rho_respects_reduction (V : FractionalPresentation U) (k : ℕ)
    {x y : U.toAmbient.Bf U.J}
    (hxy : reduction (U.toAmbient.Bf U.J) (k + 1) x =
      reduction (U.toAmbient.Bf U.J) (k + 1) y) : V.rho x = V.rho y := by
  rw [V.rho_def]
  let q : trunc (U.toAmbient.Bf U.J) (k + 1) →+* trunc (U.toAmbient.Bf U.J) 1 :=
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le k)))
  exact congrArg (V.specialFiberEquiv ∘ q) hxy

private def hfs338_trunc_tau (V : FractionalPresentation U) (k : ℕ) :
    trunc (U.toAmbient.Bf U.J) (k + 1) →+* U.T (k + 1) :=
  let e := AlgEquiv.ofBijective _ (V.rationalTrunc_bijective k)
  let q : trunc (CommAlgCat.of P P) (k + 1) →+* P ⧸ U.a ^ (k + 1) :=
    Ideal.Quotient.factor (Ideal.pow_right_mono le_sup_right (k + 1))
  (rationalMap q).toRingHom.comp (e.symm.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)

private theorem hfs338_F_respects_reduction (V : FractionalPresentation U) (k : ℕ)
    {x y : U.toAmbient.Bf U.J}
    (hxy : reduction (U.toAmbient.Bf U.J) (k + 1) x =
      reduction (U.toAmbient.Bf U.J) (k + 1) y) : x ∈ V.F (k + 1) ↔ y ∈ V.F (k + 1) := by
  have hf : V.tau k x = V.tau k y := congrArg (hfs338_trunc_tau V k) hxy
  exact (show V.tau k x = 0 ↔ V.tau k y = 0 by rw [hf])

private theorem hfs338_regular_rho (W : Setup P R) (x : W.B) :
    (FractionalPresentation.regular W).rho (W.fractionComparison x) = (OrderRing.onB W).rho x := by
  obtain ⟨embed, hinj, _⟩ := integral_fiber_embedding W
  obtain ⟨e, he⟩ := W.rho_factors
  have bij := (sw332_27_rationalTrunc_compare (toCompletion W.B) 1
    (completion_trunc W 0)).mpr (rational_trunc W 0)
  have hc := hfs338_special_hom_ext bij embed hinj
    ((FractionalPresentation.regular W).specialFiberEquiv.toAlgHom.comp
      (truncMap W.fractionComparison 1))
    (e.toAlgHom.comp (truncMap (toCompletion W.B) 1))
  rw [show (OrderRing.onB W).rho x = W.rho (toCompletion W.B x) from rfl, he, rho_def]
  exact DFunLike.congr_fun hc (reduction W.B 1 x)

private theorem hfs338_local_rho (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (x : U.toAmbient.Bf U.J) :
    (FractionalPresentation.localPolynomial U poly).rho x = (OrderRing.localB U poly).rho x := by
  obtain ⟨embed, hinj, _⟩ := local_integral_fiber_embedding U poly
  obtain ⟨e, he⟩ := U.localRho_factors poly
  let V := FractionalPresentation.localPolynomial U poly
  have hc := hfs338_special_hom_ext (V.rationalTrunc_bijective 0) embed hinj V.specialFiberEquiv.toAlgHom
    (e.toAlgHom.comp (truncMap (toCompletion (U.toAmbient.Bf U.J)) 1))
  rw [show (OrderRing.localB U poly).rho x = U.localRho poly (toCompletion _ x) from rfl, he, rho_def]
  exact DFunLike.congr_fun hc (reduction (U.toAmbient.Bf U.J) 1 x)

/-- Representatives at precision h^(k+1) have the same rational order test and
the same reduction modulo h in the two constructions. -/
private theorem hfs338_compare_F (V : FractionalPresentation U) (k : ℕ) :
    ∃ (A : CommAlgCat.{u} P) (X : OrderRing U A),
      (∀ x : A, ∃ y : U.toAmbient.Bf U.J, (x ∈ X.F (k + 1) ↔ y ∈ V.F (k + 1)) ∧
        X.rho x = V.rho y) ∧
      (∀ y : U.toAmbient.Bf U.J, ∃ x : A, (x ∈ X.F (k + 1) ↔ y ∈ V.F (k + 1)) ∧
        X.rho x = V.rho y) ∧
      ∀ p : P, X.rho (algebraMap P A p) = V.rho (algebraMap P (U.toAmbient.Bf U.J) p) := by
  cases V with
  | regular W =>
      have hc (x : W.B) :
          (x ∈ (OrderRing.onB W).F (k + 1) ↔
            W.fractionComparison x ∈ (FractionalPresentation.regular W).F (k + 1)) ∧
          (OrderRing.onB W).rho x = (FractionalPresentation.regular W).rho (W.fractionComparison x) := by
        refine ⟨?_, (hfs338_regular_rho W x).symm⟩
        rw [W.onB_F_eq_comap, hfs338_F_eq]
        rfl
      refine ⟨W.B, .onB W, fun x => ⟨W.fractionComparison x, hc x⟩, ?_, ?_⟩
      · intro y
        obtain ⟨z, hz⟩ := (fractional_trunc W k).surjective (reduction _ (k + 1) y)
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        have hr : reduction _ (k + 1) (W.fractionComparison x) = reduction _ (k + 1) y := hz
        exact ⟨x, (hc x).1.trans (hfs338_F_respects_reduction _ k hr),
          (hc x).2.trans (hfs338_rho_respects_reduction _ k hr)⟩
      · intro p
        exact ((hc (algebraMap P W.B p)).2).trans
          (congrArg (FractionalPresentation.regular W).rho (W.fractionComparison.commutes p))
  | localPolynomial _ poly =>
      let V := FractionalPresentation.localPolynomial U poly
      have hc (x : U.toAmbient.Bf U.J) :
          (x ∈ (OrderRing.localB U poly).F (k + 1) ↔ x ∈ V.F (k + 1)) ∧
          (OrderRing.localB U poly).rho x = V.rho x := by
        refine ⟨?_, (hfs338_local_rho U poly x).symm⟩
        rw [hfs338_F_eq, U.envelopeF_eq_localB poly]
      exact ⟨_, .localB U poly, fun x => ⟨x, hc x⟩, fun x => ⟨x, hc x⟩, fun p => (hc _).2⟩

private theorem hfs338_compare_G_image (V : FractionalPresentation U) (k : ℕ) :
    ∃ (A : CommAlgCat.{u} P) (X : OrderRing U A),
      V.rho '' (V.G (k + 1) : Set (U.toAmbient.Bf U.J)) = X.rho '' (X.G (k + 1) : Set A) := by
  obtain ⟨A, X, forward, backward, coefficients⟩ := hfs338_compare_F V k
  refine ⟨A, X, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
    obtain ⟨x, hx, hr⟩ := backward y
    refine ⟨_, (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x, hx.mpr hy, rfl⟩, ?_⟩
    simp only [smul_eq_mul, map_mul, coefficients, hr]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
    obtain ⟨y, hy, hr⟩ := forward x
    refine ⟨_, (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, hy.mp hx, rfl⟩, ?_⟩
    simp only [smul_eq_mul, map_mul, coefficients, hr]

end

section

open Crystalline

variable {P' : Type u} [CommRing P'] [Algebra S P']
  {R' : Type w} [CommRing R'] [Algebra S R'] {U' : Presentation P' R'}

private theorem hfs338_map_F (V : FractionalPresentation U) (V' : FractionalPresentation U')
    (f : PresentationMap U.toAmbient U.J U'.toAmbient U'.J) (n : ℕ) :
    V.F n ≤ (V'.F n).comap f.tensorMap := by
  cases n with
  | zero => exact le_of_eq Ideal.comap_top.symm
  | succ k =>
      have ha : U.a.map f.toRingHom ≤ U'.a := Ideal.map_le_iff_le_comap.mpr f.carries
      let q : P ⧸ U.a ^ (k + 1) →+* P' ⧸ U'.a ^ (k + 1) :=
        Ideal.quotientMap _ f.toRingHom (Ideal.map_le_iff_le_comap.mp (by
          rw [Ideal.map_pow]
          exact Ideal.pow_right_mono ha _))
      let b := scalarTruncMap f.tensorMap h (f.tensorMap_scalar h) (k + 1)
      have he := hfs338_trunc_hom_ext (k + 1) (V.rationalTrunc_bijective k)
        ((hfs338_trunc_tau V' k).comp b)
        ((rationalMap q).toRingHom.comp (hfs338_trunc_tau V k)) (fun x => by
          change V'.tau k (f.tensorMap (algebraMap P (U.toAmbient.Bf U.J) x)) =
            rationalMap q (V.tau k (algebraMap P (U.toAmbient.Bf U.J) x))
          rw [f.tensorMap_algebraMap, V'.tau_coeff, V.tau_coeff]
          exact (Algebra.TensorProduct.map_tmul (AlgHom.id ℚ ℚ) q.toIntAlgHom
            (1 : ℚ) (Ideal.Quotient.mk _ x)).symm)
      intro z hz
      have hz0 : V.tau k z = 0 := hz
      show V'.tau k (f.tensorMap z) = 0
      exact (RingHom.congr_fun he (reduction (U.toAmbient.Bf U.J) (k + 1) z)).trans
        ((congrArg (rationalMap q) hz0).trans (map_zero _))

/-- After reduction modulo h, the ambient map carries the defining ideal into the target
PD ideal and therefore induces a map by the universal property of the ordinary envelope. -/
private theorem hfs338_special_map (f : PresentationMap U.toAmbient U.J U'.toAmbient U'.J) :
    ∃ g : U.C →+* U'.C,
      U.specialEnvelope.object.dividedPowers.IsDPMorphism U'.specialEnvelope.object.dividedPowers g ∧
      ∀ x : P, g (algebraMap P U.C x) = algebraMap P' U'.C (f.toRingHom x) := by
  let P₀ := trunc (CommAlgCat.of P P) 1
  let P₀' := trunc (CommAlgCat.of P' P') 1
  let q := algebraMap P P₀
  let q' := algebraMap P' P₀'
  let f₀ : P₀ →+* P₀' := scalarTruncMap f.toRingHom h (f.over h) 1
  let E := U.specialEnvelope
  let T := U'.specialEnvelope.object
  let coefficients : P₀' →+* T := U'.specialEnvelope.algebraMap.toRingHom
  let b := coefficients.comp f₀
  have hzero : q' (algebraMap S P' h) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [level, pow_one, Algebra.algebraMap_self_apply]
    exact Ideal.mem_span_singleton_self _
  have hJ : (U.J.map q).map f₀ ≤ U'.J.map q' := by
    have htarget : U'.a.map q' = U'.J.map q' := by
      rw [Presentation.a, Ideal.map_sup, Ideal.map_span, Set.image_singleton, hzero,
        Ideal.span_singleton_zero, sup_bot_eq]
    have ha : U.a.map f.toRingHom ≤ U'.a := Ideal.map_le_iff_le_comap.mpr f.carries
    rw [Ideal.map_map, show f₀.comp q = q'.comp f.toRingHom from rfl, ← Ideal.map_map, ← htarget]
    exact Ideal.map_mono ((Ideal.map_mono (le_sup_left : U.J ≤ U.a)).trans ha)
  have hb : (U.J.map q).map b ≤ T.ideal := by
    rw [← Ideal.map_map f₀ coefficients]
    exact (Ideal.map_mono (f := coefficients) hJ).trans U'.specialEnvelope.algebraMap.ideal_comp
  have hd : (botDPRing P₀).dividedPowers.IsDPMorphism T.dividedPowers b :=
    DividedPowers.IsDPMorphism.on_span _ _ (I := (botDPRing P₀).ideal)
      (show (botDPRing P₀).ideal = Ideal.span ∅ from Ideal.span_empty.symm)
      (fun _ hx => (Set.notMem_empty _ hx).elim) (fun _ hx => (Set.notMem_empty _ hx).elim)
  let baseMap := DividedPowers.DPMorphism.mk' hd
  let targetMap := IdealPair.Hom.ofRingHom b hb
  let lift := (E.homEquiv T baseMap).symm
    ⟨targetMap, IdealPair.Hom.ext_toRingHom _ _ (RingHom.comp_id b)⟩
  have hcomp := congrArg Subtype.val ((E.homEquiv T baseMap).apply_symm_apply
    ⟨targetMap, IdealPair.Hom.ext_toRingHom _ _ (RingHom.comp_id b)⟩)
  rw [E.homEquiv_apply] at hcomp
  exact ⟨lift.val.toRingHom, lift.val.isDPMorphism,
    fun x => RingHom.congr_fun (congrArg IdealPair.Hom.toRingHom hcomp) (q x)⟩

private theorem hfs338_map_special (V : FractionalPresentation U) (V' : FractionalPresentation U')
    (f : PresentationMap U.toAmbient U.J U'.toAmbient U'.J) (n : ℕ) :
    ((pdSystem U.specialEnvelope.object.dividedPowers).level n).comap V.rho ≤
      (((pdSystem U'.specialEnvelope.object.dividedPowers).level n).comap V'.rho).comap
        f.tensorMap := by
  obtain ⟨g, hdp, hg⟩ := hfs338_special_map f
  have hex : ∃ e : U'.C →+* ℚ ⊗[ℤ] trunc (CommAlgCat.of P' P') 1, Function.Injective e := by
    cases V' with
    | regular W =>
        obtain ⟨e, he, _⟩ := integral_fiber_embedding W
        exact ⟨e, he⟩
    | localPolynomial _ poly =>
        obtain ⟨e, he, _⟩ := local_integral_fiber_embedding U' poly
        exact ⟨e, he⟩
  obtain ⟨e, he⟩ := hex
  let b := scalarTruncMap f.tensorMap h (f.tensorMap_scalar h) 1
  have hcomp := hfs338_trunc_hom_ext 1 (V.rationalTrunc_bijective 0)
    (e.comp (V'.specialFiberEquiv.toRingHom.comp b))
    (e.comp (g.comp V.specialFiberEquiv.toRingHom)) (fun x => by
      change e (V'.rho (f.tensorMap (algebraMap P (U.toAmbient.Bf U.J) x))) =
        e (g (V.rho (algebraMap P (U.toAmbient.Bf U.J) x)))
      rw [f.tensorMap_algebraMap, V'.rho_coeff, V.rho_coeff, hg])
  intro z hz
  have hρ : V'.rho (f.tensorMap z) = g (V.rho z) :=
    he (RingHom.congr_fun hcomp (reduction (U.toAmbient.Bf U.J) 1 z))
  show V'.rho (f.tensorMap z) ∈ (pdSystem U'.specialEnvelope.object.dividedPowers).level n
  exact hρ.symm ▸ pd_le hdp n hz

end

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. The map on uncompleted
fractional tensor products induced by a Λ-map carrying (h,J) into (h,J′)
sends Hₙ into Hₙ. -/
theorem map_H {P' : Type u} [CommRing P'] [Algebra S P']
    {R' : Type w} [CommRing R'] [Algebra S R'] {U' : Presentation P' R'}
    (V : FractionalPresentation U) (V' : FractionalPresentation U')
    (f : PresentationMap U.toAmbient U.J U'.toAmbient U'.J) (n : ℕ) :
    V.H n ≤ (V'.H n).comap f.tensorMap := by
  have hG (i : ℕ) : V.G i ≤ (V'.G i).comap f.tensorMap := by
    cases i with
    | zero => exact le_of_eq Ideal.comap_top.symm
    | succ k =>
        intro z hz
        obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
          ⟨f.tensorMap y, hfs338_map_F V V' f (k + 1) hy,
            by simp only [smul_eq_mul, map_mul, f.tensorMap_scalar]⟩
  cases n with
  | zero => exact le_of_eq Ideal.comap_top.symm
  | succ n =>
      intro z hz
      exact ⟨hG _ hz.1, hfs338_map_special V V' f (n + 1) hz.2⟩

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. On B the q-factorial
order ideal Gₙ is contained in Hₙ. -/
theorem G_le_H (V : FractionalPresentation U) (n : ℕ) : V.G n ≤ V.H n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
      have hceil : (n + 1) ⌈/⌉ (3 : ℕ) ≤ n + 1 :=
        (ceilDiv_le_iff_le_mul (by decide : (0 : ℕ) < 3)).mpr (by omega)
      refine le_inf (by simpa only [hfs338_G_eq] using U.envelopeG_antitone hceil) ?_
      intro z hz
      obtain ⟨A, X, compare⟩ := hfs338_compare_G_image V n
      have hm : V.rho z ∈ X.rho '' (X.G (n + 1) : Set A) := compare ▸ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hr⟩ := hm
      show V.rho z ∈ (pdSystem _).level (n + 1)
      exact hr ▸ (X.G_le_H (n + 1) hx).2

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. On B the ideal Hₙ is
contained in G at the ceiling of n/3. -/
theorem H_le_G (V : FractionalPresentation U) (n : ℕ) : V.H n ≤ V.G (n ⌈/⌉ 3) := by
  cases n with
  | zero => rw [zero_ceilDiv, V.H_def, V.G_def]
  | succ n => exact inf_le_left

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. The actual image of Hₙ under
reduction on B is precisely n! times the nth divided-power ideal in C. -/
theorem rho_image_H (V : FractionalPresentation U) (n : ℕ) :
    V.rho '' (V.H n : Set (U.toAmbient.Bf U.J)) =
      (((n.factorial : U.C) • U.barOrder n : Ideal U.C) : Set U.C) := by
  cases n with
  | zero =>
      have htop : U.barOrder 0 = ⊤ := U.specialEnvelope.object.dividedPowers.pdFiltration_zero
      rw [htop, Nat.factorial_zero, Nat.cast_one, one_smul, V.H_def, V.rho_def]
      exact Set.image_univ_of_surjective
        (V.specialFiberEquiv.surjective.comp Ideal.Quotient.mk_surjective)
  | succ n =>
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact hz.2
      · intro y hy
        cases hr : (n + 1) ⌈/⌉ (3 : ℕ) with
        | zero =>
            have h := le_smul_ceilDiv (β := ℕ) (b := n + 1) (by decide : (0 : ℕ) < 3)
            rw [hr, smul_zero] at h
            omega
        | succ k =>
            obtain ⟨A, X, compare⟩ := hfs338_compare_G_image V k
            obtain ⟨x, hx, hρx⟩ := (Set.ext_iff.mp (X.rho_image_H (n + 1)) y).mpr hy
            have hxG : x ∈ X.G (k + 1) := hr ▸ hx.1
            have hm : y ∈ V.rho '' (V.G (k + 1) : Set (U.toAmbient.Bf U.J)) :=
              compare.symm ▸ ⟨x, hxG, hρx⟩
            obtain ⟨z, hz, hρz⟩ := hm
            refine ⟨z, ⟨hr.symm ▸ hz, ?_⟩, hρz⟩
            show V.rho z ∈ (pdSystem _).level (n + 1)
            exact hρz.symm ▸ hy

/-- Paper: Complete Example I.1.2.4.2, p. 34. For the equation T+1, degree
one contains a class with nonzero reduction, and the order-two projection
detects it. This applies to both presentations of the hypotheses. -/
theorem toric_witness :
    let W := toric_minus_setup.choose.toPresentation
    let x : Polynomial S := Polynomial.X + 1
    let z := algebraMap (Polynomial S) (W.toAmbient.Bf W.J) x
    let f := PresentationMap.id W.toAmbient W.J
    (∃ m : ℕ, Nonempty (MvPolynomial (Fin m) S ≃ₐ[S] Polynomial S)) ∧
    ∀ V : FractionalPresentation W,
      V.tau 0 z = 0 ∧ V.tau 1 z ≠ 0 ∧ z ∈ V.F 1 ∧ z ∈ V.G 1 ∧ z ∈ V.H 1 ∧
        V.rho z ≠ 0 ∧ (1 : W.toAmbient.Bf W.J) ∉ V.H 1 ∧ f.tensorMap z = z := by
  intro W x z f
  let A := toric_minus_setup.choose.D
  let X := OrderRing.onD toric_minus_setup.choose
  obtain ⟨poly, _, _, ht₁, ht₂, h⟩ := toric_filtration_witness
  refine ⟨poly, ?_⟩
  intro V
  have hd : d 1 = 1 := by
    rw [d_eq_prod, Finset.prod_range_one, qInt_eq_sum, Finset.sum_range_one, pow_zero]
  obtain ⟨_, _, hne, hbar, _, _, _⟩ := h A X 1
  obtain ⟨e, he⟩ := Setup.rho_factors toric_minus_setup.choose
  have hρ : X.rho (algebraMap (Polynomial S) A x) = algebraMap (Polynomial S) W.C x := by
    change toric_minus_setup.choose.rho (algebraMap (Polynomial S) A x) = _
    rw [he]
    exact e.commutes x
  have hzρ : V.rho z = X.rho (algebraMap (Polynomial S) A x) := (V.rho_coeff x).trans hρ.symm
  have ht : V.tau 0 z = 0 := (V.tau_coeff 0 x).trans ht₁
  have hF : z ∈ V.F 1 := ht
  have hG : z ∈ V.G 1 := by
    change z ∈ algebraMap (Polynomial S) (W.toAmbient.Bf W.J)
      (algebraMap S (Polynomial S) (d 1)) • V.F 1
    simpa only [hd, map_one, one_smul] using hF
  have hH : z ∈ V.H 1 := by
    change z ∈ V.G 1 ⊓
      ((pdSystem (R := W.C) W.specialEnvelope.object.dividedPowers).level 1).comap V.rho
    refine ⟨hG, ?_⟩
    change V.rho z ∈ (((Nat.factorial 1 : ℕ) : W.C) • W.barOrder 1 : Ideal W.C)
    rw [Nat.factorial_one, Nat.cast_one, one_smul, hzρ]
    simpa only [hd, pow_one, map_one, one_mul, x] using hbar
  have hf : f.toRingHom x = x := by
    change TauCeti.PreLambdaHom.id W.toAmbient.lambda x = x
    rw [TauCeti.PreLambdaHom.coe_id]
    rfl
  have hmap : f.tensorMap z = z := (f.tensorMap_algebraMap x).trans
    (congrArg (algebraMap (Polynomial S) (W.toAmbient.Bf W.J)) hf)
  refine ⟨ht, fun ht' => ht₂ ((V.tau_coeff 1 x).symm.trans ht'), hF, hG, hH, ?_, ?_, hmap⟩
  · rw [hzρ]
    simpa only [hd, pow_one, map_one, one_mul, x] using hne
  · let ev := Polynomial.evalRingHom (1 : ℤ)
    have hev : level (algebraMap S S Masullo.ADII.h) 1 ≤ RingHom.ker ev := by
      rw [level, pow_one, Ideal.span_singleton_le_iff_mem, Algebra.algebraMap_self_apply,
        RingHom.mem_ker]
      rw [Masullo.ADII.h, map_sub, map_one, show ev Polynomial.X = 1 from Polynomial.eval_X, sub_self]
    let ev₀ := Ideal.Quotient.lift _ ev fun _ hm => RingHom.mem_ker.mp (hev hm)
    intro hm
    have hm' : V.rho 1 ∈ (((Nat.factorial 1 : ℕ) : W.C) • W.barOrder 1 : Ideal W.C) := hm.2
    rw [map_one, Nat.factorial_one, Nat.cast_one, one_smul, Presentation.barOrder,
      DividedPowers.pdFiltration_one, ← W.ker_specialAug] at hm'
    have hz : ev₀ (W.specialAug 1) = 0 := by rw [RingHom.mem_ker.mp hm', map_zero]
    exact one_ne_zero ((map_one (ev₀.comp W.specialAug)).symm.trans hz)

/-- Paper: Complete Definition I.1.2.1.1, p. 30. A presentation admitted by
the fractional filtration can have a countably infinite set of equations. -/
theorem countable_witness :
    ∃ V : Setup (MvPolynomial ℕ S) S,
      V.indices = Set.univ ∧ (∀ i, V.x i = MvPolynomial.X i.val) ∧
        Nonempty (FractionalPresentation V.toPresentation) := by
  obtain ⟨V, hi, hx, _⟩ := countable_setup
  exact ⟨V, hi, hx, ⟨.regular V⟩⟩

end FractionalPresentation
end Masullo.ADII
