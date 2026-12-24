module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Models

/-!
# The divided operators on a second completed étale lift

Paper: BMS §9. To use a separately constructed model one only needs to
check the given dilations on the coordinates and on the residue point.
Regularity is needed to recognize a separately supplied division by μ.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open CategoryTheory PeriodChart Masullo.ADII Masullo.ADI.Primewise
open scoped TensorProduct

section Koszul

variable {B M N : Type} [CommRing B] [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
  {d : ℕ} {D : Fin d → Module.End B M} {E : Fin d → Module.End B N}

/-- Transport the Koszul complex by an equivariant linear equivalence. -/
def koszulEquiv (hd : ∀ i j, Function.Commute (D i) (D j))
    (he : ∀ i j, Function.Commute (E i) (E j))
    (e : M ≃ₗ[B] N) (h : ∀ i x, e (D i x) = E i (e x)) :
    koszul D hd ≅ koszul E he where
  hom := koszulMap hd he e.toLinearMap h
  inv := koszulMap he hd e.symm.toLinearMap (fun i y => by
    apply e.injective
    change e (e.symm _) = e (D i (e.symm y))
    rw [h, e.apply_symm_apply, e.apply_symm_apply])
  hom_inv_id := by
    ext n x
    funext K
    exact e.symm_apply_apply (x K)
  inv_hom_id := by
    ext n x
    funext K
    exact e.apply_symm_apply (x K)

end Koszul

section Actions

variable {A B T : Type} [CommRing A] [CommRing B] [CommRing T] [Algebra B T]
  (F : VerySmallFrame A) (p : Nat.Primes)
  (β : AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ) →+* B)
  (I : Ideal B) [IsAdicComplete I T]

local notation "S" => Polynomial ℤ
local notation "Ap" => AdicCompletion (phIdeal p S) S
local notation "R" => S ⊗[ℤ] A
local notation "H" => AdicCompletion (Ideal.span {algebraMap S R h}) R
local notation "φ" => RingHom.comp (algebraMap B T) (RingHom.comp β (algebraMap S Ap))
local notation "V" => coefficients p β I A
local notation "u₀" => β (algebraMap S Ap h)

theorem model_dilation (fg : I.FG) (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I)
    (v : A →+* T) (e : V ≃ₗ[B] T) (he : ∀ a, e (original p β I a) = v a)
    (K : Ideal T) [IsAdicComplete K T] (small : (φ) h ∈ K)
    (i : Fin F.d) (δ : T →ₐ[B] T)
    (coord : ∀ j, δ (v (F.x (MvPolynomial.X j))) =
      if j = i then (φ) Polynomial.X * v (F.x (MvPolynomial.X j)) else v (F.x (MvPolynomial.X j)))
    (residue : ∀ a, Ideal.Quotient.mk K (δ (v a)) = Ideal.Quotient.mk K (v a)) (x : V) :
    e (dilation p β I (frame F) i x) = δ (e x) := by
  obtain ⟨u, hu, hv⟩ := existsExtension K (φ) small v
  have hscalar (z : S) : δ (u (algebraMap S H z)) = u (algebraMap S H z) :=
    (congrArg δ (hu z)).trans ((δ.commutes _).trans (hu z).symm)
  have hs (y : H) : u ((frame F).shift i y) = δ (u y) := by
    apply shift_unique (frame F) K u (by rw [hu]; exact small) i δ.toRingHom hscalar
    · intro j
      rw [EtaleFrame.t, frame_X, hv, map_one, one_mul, hu]
      exact coord j
    · intro r
      induction r using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul z a =>
        have hm : δ.toRingHom ((φ) z) = (φ) z := δ.commutes _
        rw [hv, map_mul, hm, map_mul, map_mul]
        exact congrArg (_ * ·) (residue a)
  have eq : e.toLinearMap = evaluate p β I fg le u hu := by
    apply original_ext p β I fg le
    intro a
    rw [LinearEquiv.coe_toLinearMap, he, original]
    erw [evaluate_apply, hv, map_one, one_mul]
  have h' := evaluate_dilation p β I fg le u hu (frame F) i δ hs x
  rw [← eq] at h'
  exact h'

/-- The specified division on a second completed model agrees with the
canonical transported operator. The formula does not choose any inverse of μ. -/
theorem model_divided (fg : I.FG) (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I)
    (v : A →+* T) (e : V ≃ₗ[B] T) (he : ∀ a, e (original p β I a) = v a)
    (K : Ideal T) [IsAdicComplete K T] (small : (φ) h ∈ K)
    (i : Fin F.d) (δ : T →ₐ[B] T)
    (coord : ∀ j, δ (v (F.x (MvPolynomial.X j))) =
      if j = i then (φ) Polynomial.X * v (F.x (MvPolynomial.X j)) else v (F.x (MvPolynomial.X j)))
    (residue : ∀ a, Ideal.Quotient.mk K (δ (v a)) = Ideal.Quotient.mk K (v a))
    (reg : IsSMulRegular T (u₀)) (D : Module.End B T) (hD : ∀ y, (u₀) • D y = δ y - y)
    (x : V) : e (divided p β I (frame F) i x) = D (e x) := by
  apply reg
  have diff := LinearMap.congr_fun (divided_difference p β I (frame F) fg le i) x
  let y : V := dilation p β I (frame F) i x
  change (u₀) • divided p β I (frame F) i x = y - x at diff
  change (u₀) • e (divided p β I (frame F) i x) = (u₀) • D (e x)
  erw [← map_smul, diff, map_sub, hD]
  exact congrArg (· - e x) (model_dilation F p β I fg le v e he K small i δ coord residue x)

/-- Paper: Complete I.3.5.3.1, p. 102, BMS §9. Strict comparison in a
specified completed model, including the formula with its coefficient
identification. No compatibility on general Jackson cochains is assumed. -/
theorem modelIso (fg : I.FG) (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I)
    (v : A →+* T) (e : V ≃ₗ[B] T) (he : ∀ a, e (original p β I a) = v a)
    (K : Ideal T) [IsAdicComplete K T] (small : (φ) h ∈ K)
    (δ : Fin F.d → T →ₐ[B] T)
    (coord : ∀ i j, δ i (v (F.x (MvPolynomial.X j))) =
      if j = i then (φ) Polynomial.X * v (F.x (MvPolynomial.X j)) else v (F.x (MvPolynomial.X j)))
    (residue : ∀ i a, Ideal.Quotient.mk K (δ i (v a)) = Ideal.Quotient.mk K (v a))
    (reg : IsSMulRegular T (u₀)) (D : Fin F.d → Module.End B T)
    (hD : ∀ i y, (u₀) • D i y = δ i y - y)
    (hc : ∀ i j, Function.Commute (D i) (D j)) :
    ∃ w : ((completedExtension p β I).mapHomologicalComplex (.up ℕ)).obj (frame F).L ≅
        koszul D hc, ∀ (n : ℕ) (x : (Fin n ↪o Fin F.d) → H) (J : Fin n ↪o Fin F.d),
      w.hom.f n (includeCoeff p β I x) J =
        e (includeCoeff p β I ((∏ l, (frame F).t (J l)) * x J)) := by
  let f := comparison p β I (frame F) (frame_unit F)
  let z := koszulEquiv (divided_commute p β I (frame F)) hc e
    (fun i => model_divided F p β I fg le v e he K small i (δ i) (coord i) (residue i)
      reg (D i) (hD i))
  refine ⟨f ≪≫ z, fun n x J => ?_⟩
  exact congrArg e (comparison_apply p β I (frame F) (frame_unit F) n x J)

end Actions

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
