module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Universal
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Period
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Lift_Imports

/-!
# Étale rigidity of the comparison and of the coordinate actions

Complete I.3.2.3, pp. 85–87, and BMS §9. Work with a possibly different
ideal of definition on the target. Only the image of h has to be small.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open Masullo.ADII Masullo.ADI.Primewise
open scoped TensorProduct

section Rigidity
variable {P R T : Type} [CommRing P] [CommRing R] [CommRing T]

/-- The lifting bijection for two different ideals of definition. This is
the relative form of the formally étale adic completion Hom equivalence.
The coordinate map into the target need not be the original one. -/
theorem uniqueLift (g : P →+* R) (hg : g.Etale) (L : Ideal R) (fg : L.FG)
    (K : Ideal T) [IsAdicComplete K T] (t : P →+* T) (r : R →+* T ⧸ K)
    (ht : r.comp g = (Ideal.Quotient.mk K).comp t) (hl : L ≤ RingHom.ker r) :
    ∃! u : AdicCompletion L R →+* T,
      (∀ a, u (algebraMap R _ (g a)) = t a) ∧
      ∀ x, Ideal.Quotient.mk K (u (algebraMap R _ x)) = r x := by
  let := g.toAlgebra
  let := t.toAlgebra
  have : Algebra.Etale P R := hg
  let s : R →ₐ[P] T ⧸ K := { r with commutes' := DFunLike.congr_fun ht }
  obtain ⟨v, hv⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete s
  have hL : L.map v.toRingHom ≤ K := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change v x ∈ K
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((AlgHom.congr_fun hv x).trans (RingHom.mem_ker.mp (hl hx)))
  refine ⟨AdicCompletion.liftOfComplete v.toRingHom hL, ⟨fun a => ?_, fun x => ?_⟩,
    fun u hu => ?_⟩
  · rw [AdicCompletion.liftOfComplete_algebraMap]
    exact v.commutes a
  · rw [AdicCompletion.liftOfComplete_algebraMap]
    exact AlgHom.congr_fun hv x
  · let w : R →ₐ[P] T :=
      { u.comp (algebraMap R _) with commutes' := hu.1 }
    have hsep : (⨅ n : ℕ, K ^ n) = ⊥ := by
      simpa only [smul_eq_mul, Ideal.mul_top] using
        (IsHausdorff.iInf_pow_smul (I := K) (M := T) inferInstance)
    have eq : w = v := Algebra.FormallyUnramified.ext_of_iInf K hsep fun x =>
      (hu.2 x).trans (AlgHom.congr_fun hv x).symm
    have he : u.comp (algebraMap R _) = v.toRingHom := congrArg AlgHom.toRingHom eq
    apply AdicCompletion.liftOfComplete_unique fg _ hL _ he
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, he]
    exact hL

variable {A : Type} [CommRing A]

/-- Étale coordinates and a lift of the residue point specify the integral
coefficient map uniquely. The ideal used here can be the kernel of θ. -/
theorem integralLift (F : VerySmallFrame A) (θ : T →+* R) (surj : Function.Surjective θ)
    [IsAdicComplete (RingHom.ker θ) T] (v : A →+* R) (y : Fin F.d → T)
    (hy : ∀ i, θ (y i) = v (F.x (MvPolynomial.X i))) :
    ∃! u : A →+* T, (∀ i, u (F.x (MvPolynomial.X i)) = y i) ∧ ∀ a, θ (u a) = v a := by
  let t := MvPolynomial.eval₂Hom (Int.castRingHom T) y
  let K := RingHom.ker θ
  let e := RingHom.quotientKerEquivOfSurjective surj
  let r := e.symm.toRingHom.comp v
  have he (a : T) (b : A) : Ideal.Quotient.mk K a = r b ↔ θ a = v b :=
    (e.injective.eq_iff (a := Ideal.Quotient.mk K a) (b := r b)).symm.trans (by
      change θ a = e (e.symm (v b)) ↔ _
      rw [e.apply_symm_apply])
  have ht (i : Fin F.d) : t (MvPolynomial.X i) = y i := MvPolynomial.eval₂_X _ _ _
  have hc (w : A →+* T) (hw : ∀ i, w (F.x (MvPolynomial.X i)) = y i) :
      w.comp F.x = t := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [show MvPolynomial.C b = (b : MvPolynomial (Fin F.d) ℤ) from map_intCast
        (MvPolynomial.C : ℤ →+* MvPolynomial (Fin F.d) ℤ) b, map_intCast, map_intCast]
    · intro i
      exact (hw i).trans (ht i).symm
  let := F.x.toAlgebra
  let := t.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin F.d) ℤ) A := F.etale
  have hr : r.comp F.x = (Ideal.Quotient.mk K).comp t := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [show MvPolynomial.C b = (b : MvPolynomial (Fin F.d) ℤ) from map_intCast
        (MvPolynomial.C : ℤ →+* MvPolynomial (Fin F.d) ℤ) b, map_intCast, map_intCast]
    · intro i
      exact ((he _ _).mpr ((congrArg θ (ht i)).trans (hy i))).symm
  let s : A →ₐ[MvPolynomial (Fin F.d) ℤ] T ⧸ K :=
    { r with commutes' := DFunLike.congr_fun hr }
  obtain ⟨u,hu⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete s
  refine ⟨u.toRingHom, ⟨fun i => (u.commutes _).trans (ht i),
    fun a => (he _ _).mp (AlgHom.congr_fun hu a)⟩, fun w hw => ?_⟩
  let w' : A →ₐ[MvPolynomial (Fin F.d) ℤ] T :=
    { w with commutes' := DFunLike.congr_fun (hc w hw.1) }
  have hsep : (⨅ n : ℕ, K ^ n) = ⊥ := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      (IsHausdorff.iInf_pow_smul (I := K) (M := T) inferInstance)
  have eq : w' = u := Algebra.FormallyUnramified.ext_of_iInf K hsep fun x =>
    ((he _ _).mpr (hw.2 x)).trans (AlgHom.congr_fun hu x).symm
  exact congrArg AlgHom.toRingHom eq

/-- The universal property for the completed base change on the polynomial
chart. The residue map can land in any complete étale model of the frame. -/
theorem modelLift (F : VerySmallFrame A) {B : Type} [CommRing B] (I : Ideal B) (fg : I.FG)
    (K : Ideal T) [IsAdicComplete K T] (t : MvPolynomial (Fin F.d) B →+* T)
    (r : (B ⊗[ℤ] A) →+* T ⧸ K)
    (ht : r.comp (F.scalarX B).toRingHom = (Ideal.Quotient.mk K).comp t)
    (hl : I.map (algebraMap B (B ⊗[ℤ] A)) ≤ RingHom.ker r) :
    ∃! u : AdicCompletion (I.map (algebraMap B (B ⊗[ℤ] A))) (B ⊗[ℤ] A) →+* T,
      (∀ a, u (algebraMap (B ⊗[ℤ] A) _ (F.scalarX B a)) = t a) ∧
      ∀ x, Ideal.Quotient.mk K (u (algebraMap (B ⊗[ℤ] A) _ x)) = r x :=
  uniqueLift _ (F.scalarX_etale B) _ (fg.map _) K t r ht hl

end Rigidity

local notation "S" => Polynomial ℤ
local notation "H(" R ")" => AdicCompletion (Ideal.span {algebraMap S R h}) R

section Evaluation

variable {T R : Type} [CommRing T] [CommRing R] [Algebra S R]
  {d : ℕ} (E : EtaleFrame d R) (K : Ideal T) [IsAdicComplete K T]
  (u : H(R) →+* T)

/-- The shift agrees with any target coordinate dilation lifting the
identity on the residue algebra. Only the original algebra needs testing. -/
theorem shift_unique (small : u (algebraMap S H(R) h) ∈ K)
    (i : Fin d) (δ : T →+* T)
    (scalar : ∀ a, δ (u (algebraMap S H(R) a)) = u (algebraMap S H(R) a))
    (coord : ∀ j, δ (u (E.t j)) =
      if j = i then u (algebraMap S H(R) Polynomial.X) * u (E.t j) else u (E.t j))
    (residue : ∀ x : R, Ideal.Quotient.mk K (δ (u (algebraMap R _ x))) =
      Ideal.Quotient.mk K (u (algebraMap R _ x))) (x : H(R)) :
    u (E.shift i x) = δ (u x) := by
  let L := Ideal.span {algebraMap S R h}
  let r := (Ideal.Quotient.mk K).comp (u.comp (algebraMap R H(R)))
  let t := ((δ.comp u).comp (algebraMap R H(R))).comp E.g.toRingHom
  have hl : L ≤ RingHom.ker r := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    apply RingHom.mem_ker.mpr
    change Ideal.Quotient.mk K (u (algebraMap R H(R) (algebraMap S R h))) = 0
    rw [← IsScalarTower.algebraMap_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact small
  have ht : r.comp E.g.toRingHom = (Ideal.Quotient.mk K).comp t :=
    RingHom.ext fun a => (residue (E.g a)).symm
  have eq := uniqueLift E.g.toRingHom E.etale L (Submodule.fg_span_singleton _) K t r ht hl
  suffices u.comp (E.shift i).toRingHom = δ.comp u from DFunLike.congr_fun this x
  apply eq.unique _ ⟨fun _ => rfl, residue⟩
  constructor
  · let m := (algebraMap R H(R)).comp E.g.toRingHom
    have a : (u.comp (E.shift i).toRingHom).comp m = (δ.comp u).comp m := by
      apply MvPolynomial.ringHom_ext
      · intro b
        have hm : m (MvPolynomial.C b) = algebraMap S H(R) b :=
          (congrArg (algebraMap R H(R)) (E.g.commutes b)).trans
            (IsScalarTower.algebraMap_apply S R H(R) b).symm
        simp only [RingHom.comp_apply, hm]
        exact (congrArg u ((E.shift i).commutes b)).trans (scalar b).symm
      · intro j
        change u (E.shift i (E.t j)) = δ (u (E.t j))
        rw [E.shift_t, coord]
        split
        · exact map_mul _ _ _
        · rfl
    exact DFunLike.congr_fun a
  · intro y
    change Ideal.Quotient.mk K (u (E.shift i (algebraMap R H(R) y))) =
      Ideal.Quotient.mk K (u (algebraMap R H(R) y))
    rw [← sub_eq_zero, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
      ← E.partial_difference, map_mul, map_mul]
    exact K.mul_mem_right _ (K.mul_mem_right _ small)

variable {A : Type} [CommRing A]

/-- Extend a compatible pair on ℤ[q] and A to the h-adic constant lift. -/
theorem existsExtension (φ : S →+* T) (small : φ h ∈ K) (v : A →+* T) :
    ∃ u : H(S ⊗[ℤ] A) →+* T,
      (∀ b, u (algebraMap S _ b) = φ b) ∧
      ∀ b a, u (algebraMap (S ⊗[ℤ] A) _ (b ⊗ₜ[ℤ] a)) = φ b * v a := by
  let w := Algebra.TensorProduct.lift φ.toIntAlgHom v.toIntAlgHom (fun _ _ => mul_comm _ _)
  have he (b : S) : w (algebraMap S (S ⊗[ℤ] A) b) = φ b := by
    change w (b ⊗ₜ[ℤ] (1 : A)) = _
    rw [show w (b ⊗ₜ[ℤ] (1 : A)) = φ b * v 1 from
      Algebra.TensorProduct.lift_tmul _ _ _ _ _, map_one, mul_one]
  have hs : (Ideal.span {algebraMap S (S ⊗[ℤ] A) h}).map w.toRingHom ≤ K := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (he h).symm ▸ small
  refine ⟨AdicCompletion.liftOfComplete w.toRingHom hs, fun b => ?_, fun b a => ?_⟩
  · rw [IsScalarTower.algebraMap_apply S (S ⊗[ℤ] A) H(S ⊗[ℤ] A) b, AdicCompletion.liftOfComplete_algebraMap]
    exact he b
  · rw [AdicCompletion.liftOfComplete_algebraMap]
    exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

end Evaluation

section Evaluate
variable (p : Nat.Primes) {B : Type} [CommRing B]
  (β : AdicCompletion (phIdeal p S) S →+* B) (I : Ideal B)
  {R T : Type} [CommRing R] [Algebra S R] [CommRing T] [Algebra B T] [IsAdicComplete I T]
local notation "Ap" => AdicCompletion (phIdeal p S) S
local notation "V" => ModuleCat.of S H(R)
local notation "G" => completedExtension p β I

/-- The scalar extension of a map of the h-completed coefficient algebra,
characterized by its values on the original coefficients. -/
def evaluate (fg : I.FG) (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I)
    (u : H(R) →+* T)
    (hu : ∀ a, u (algebraMap S H(R) a) = algebraMap B T (β (algebraMap S Ap a))) :
    (G).obj V →ₗ[B] T := by
  letI := Module.compHom T (β.comp (algebraMap S Ap))
  refine (extensionHomEquiv p β I fg le T).symm
    { toFun := u, map_add' := map_add u, map_smul' := ?_ }
  intro a x
  rw [Algebra.smul_def, map_mul, hu]
  exact (Algebra.smul_def (β (algebraMap S Ap a)) (u x)).symm

theorem evaluate_apply (fg : I.FG) (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I)
    (u : H(R) →+* T)
    (hu : ∀ a, u (algebraMap S H(R) a) = algebraMap B T (β (algebraMap S Ap a))) (x : H(R)) :
    evaluate p β I fg le u hu (includeCoeff p β I x) = u x := by
  rw [← extensionHomEquiv_apply p β I fg le, evaluate, Equiv.apply_symm_apply]
  rfl

theorem evaluate_dilation (fg : I.FG) (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I)
    (u : H(R) →+* T)
    (hu : ∀ a, u (algebraMap S H(R) a) = algebraMap B T (β (algebraMap S Ap a)))
    {d : ℕ} (E : EtaleFrame d R) (i : Fin d) (δ : T →ₐ[B] T)
    (e : ∀ x, u (E.shift i x) = δ (u x)) (x : (G).obj V) :
    evaluate p β I fg le u hu (dilation p β I E i x) =
      δ (evaluate p β I fg le u hu x) := by
  let f := evaluate p β I fg le u hu
  suffices a : f.comp (dilation p β I E i) = δ.toLinearMap.comp f from
    LinearMap.congr_fun a x
  apply extension_ext p β I fg le
  intro y
  simp only [f, LinearMap.comp_apply, dilation_apply, evaluate_apply, AlgHom.toLinearMap_apply, e]

end Evaluate

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
