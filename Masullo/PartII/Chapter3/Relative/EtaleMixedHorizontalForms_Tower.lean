module

public import Masullo.GeneralBases.Sec5

/-! # Surjective coefficient systems on the affine presentation nerve

The precision step is conjugate to the quotient map by the frame
isomorphisms. This is the calculation of GB §5 used in
`crystal_vanishingLimOne`, separated here from cartesianness of the
coefficient on arbitrary crystalline arrows.
-/

public section
noncomputable section

namespace Masullo.AffineCris.HorizontalForms

open CategoryTheory Crystalline Opposite

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}

section

open scoped PiTensorProduct TensorProduct Pointwise

private theorem tensor_ringHom_ext {R P B : Type*} [CommRing R] [CommRing P] [CommRing B]
    [Algebra R P] (k : ℕ) {f g : (⨂[R] (_ : Fin (k+1)), P) →+* B}
    (h : ∀ i : Fin (k+1), f.comp (PiTensorProduct.singleAlgHom i).toRingHom =
      g.comp (PiTensorProduct.singleAlgHom i).toRingHom) : f = g := by
  let : Algebra R B := (f.comp (algebraMap R _)).toAlgebra
  let f' : (⨂[R] (_ : Fin (k+1)), P) →ₐ[R] B := { toRingHom := f, commutes' := fun _ ↦ rfl }
  let g' : (⨂[R] (_ : Fin (k+1)), P) →ₐ[R] B :=
    { toRingHom := g
      commutes' := fun r ↦ by
        have hh := RingHom.congr_fun (h 0) (algebraMap R P r)
        exact (congrArg g ((PiTensorProduct.singleAlgHom (0 : Fin (k+1))).commutes r).symm).trans
          (hh.symm.trans (congrArg f ((PiTensorProduct.singleAlgHom (0 : Fin (k+1))).commutes r))) }
  have he : f' = g' := PiTensorProduct.algHom_ext fun i ↦
    AlgHom.toRingHom_injective (h i)
  exact congrArg AlgHom.toRingHom he

private theorem envelope_step {B : Type u} [CommRing B]
    (a : A →+* B) (J : Ideal B) (n : ℕ)
    (g : (truncatedCompatibleEnvelope A a J ⟨(n+2).factorial, Nat.factorial_pos _⟩
        ⟨n+2, by omega⟩).object →+*
      (truncatedCompatibleEnvelope A a J ⟨(n+1).factorial, Nat.factorial_pos _⟩
        ⟨n+1, Nat.zero_lt_succ _⟩).object)
    (hg : g.comp (truncatedCompatibleEnvelope A a J ⟨(n+2).factorial, Nat.factorial_pos _⟩
        ⟨n+2, by omega⟩).map =
      (truncatedCompatibleEnvelope A a J ⟨(n+1).factorial, Nat.factorial_pos _⟩
        ⟨n+1, Nat.zero_lt_succ _⟩).map)
    (hdp : DividedPowers.IsDPMorphism
      (truncatedCompatibleEnvelope A a J ⟨(n+2).factorial, Nat.factorial_pos _⟩
        ⟨n+2, by omega⟩).object.dividedPowers
      (truncatedCompatibleEnvelope A a J ⟨(n+1).factorial, Nat.factorial_pos _⟩
        ⟨n+1, Nat.zero_lt_succ _⟩).object.dividedPowers g) :
    g = (pdSystem (compatibleEnvelope A a J).object.dividedPowers).step (n+1) := by
  let D := compatibleEnvelope A a J
  let Q (m : ℕ) := truncatedCompatibleEnvelope A a J ⟨(m+1).factorial, Nat.factorial_pos _⟩
    ⟨m+1, Nat.zero_lt_succ _⟩
  let F := pdSystem D.object.dividedPowers
  have hq (m : ℕ) := truncatedCompatibleEnvelope_isDPMorphism A a J
    ⟨(m+1).factorial, Nat.factorial_pos _⟩ ⟨m+1, Nat.zero_lt_succ _⟩
  obtain ⟨d, hd, hu⟩ := compatibleEnvelope_isCompatibleEnvelope A a J (Q n)
  have hd₀ := hu (Ideal.Quotient.mk (F.level (n+1))) ⟨rfl, hq n⟩
  have hd₁ := hu (g.comp (Ideal.Quotient.mk (F.level (n+2))))
    ⟨(RingHom.comp_assoc _ _ _).trans hg, hdp.comp _ (hq (n+1))⟩
  apply Ideal.Quotient.ringHom_ext
  exact hd₁.trans hd₀.symm

private theorem nerve_precision_step [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (q : SimplexCategory) (n : ℕ) :
    let E := compatibleEnvelope A (algebraMap A (⨂[A] (_ : Fin (q.len+1)), P))
      (RingHom.ker (tensorAugmentation S π q.len).toRingHom)
    let i := (q, op (n+1))
    let j := (q, op n)
    let f : i ⟶ j := Prod.mkHom (𝟙 q) (homOfLE (Nat.le_succ n)).op
    (nerveIsoLevel S π hπ j).hom.hom.toRingHom.comp
        ((((nerve S π hπ).map f).unop.ring.toRingHom).comp
          (nerveIsoLevel S π hπ i).inv.hom.toRingHom) =
      (pdSystem E.object.dividedPowers).step (n+1) := by
  dsimp only
  let f : (q, op (n+1)) ⟶ (q, op n) := Prod.mkHom (𝟙 q) (homOfLE (Nat.le_succ n)).op
  let e₁ := nerveIsoLevel S π hπ (q, op (n+1))
  let e₀ := nerveIsoLevel S π hπ (q, op n)
  let g := ((nerve S π hπ).map f).unop
  apply envelope_step
  · apply tensor_ringHom_ext
    intro i
    exact (exists_nerve S π hπ).choose_spec.choose_spec f i
  · exact e₀.hom.pd.comp _ (g.pd.comp _ e₁.inv.pd)

/-- Paper: GB Proposition 5.2.1, p. 28. The actual successive maps in each
precision tower of the presentation nerve are surjective. -/
theorem nerve_step_surjective [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (q : SimplexCategory) (n : ℕ) :
    let N := nerve S π hπ
    let f : (q, op (n+1)) ⟶ (q, op n) := Prod.mkHom (𝟙 q) (homOfLE (Nat.le_succ n)).op
    Function.Surjective (N.map f).unop.ring := by
  intro N f
  let e₁ := nerveIsoLevel S π hπ (q, op (n+1))
  let e₀ := nerveIsoLevel S π hπ (q, op n)
  have h := nerve_precision_step π hπ q n
  have hs : Function.Surjective (e₀.hom.hom.toRingHom.comp
      ((((N.map f).unop.ring.toRingHom).comp e₁.inv.hom.toRingHom))) := by
    rw [h]
    exact Ideal.Quotient.factor_surjective _
  intro y
  obtain ⟨x, hx⟩ := hs (e₀.hom.hom y)
  refine ⟨e₁.inv.hom x, ?_⟩
  have hinv : e₀.inv.hom.comp e₀.hom.hom = AlgHom.id _ _ :=
    congrArg Cris.Hom.hom e₀.hom_inv_id
  exact ((AlgHom.congr_fun hinv _).symm.trans (congrArg e₀.inv.hom hx)).trans
    (AlgHom.congr_fun hinv y)

end

/-- Paper: GB Proposition 5.2.1, p. 28. Surjectivity on PD quotients suffices
for vanishing of the first derived precision limit in every simplex degree. -/
theorem vanishingLimOne_of_preservesSurjections [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (F : Coeff S) (hF : PreservesSurjections F) :
    VanishingLimOne ((evaluate (nerve S π hπ)).obj F.sheaf) := by
  intro q
  dsimp only
  let N := nerve S π hπ
  let T := (Functor.curry.obj ((evaluate N).obj F.sheaf)).obj q
  have hs (n : ℕ) : Function.Surjective (T.map (homOfLE (Nat.le_succ n)).op) :=
    hF _ (nerve_step_surjective π hπ q n)
  intro y
  let x : ∀ n : ℕ, T.obj (op n) :=
    Nat.rec 0 (fun n v ↦ (hs n (v - y n)).choose)
  refine ⟨x, funext (fun n ↦ ?_)⟩
  exact congrArg (x n - ·) ((hs n (x n - y n)).choose_spec) |>.trans (sub_sub_cancel _ _)

end Masullo.AffineCris.HorizontalForms
