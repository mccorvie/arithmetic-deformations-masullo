module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedJointForms_Basic

/-!
# Changing the presentation, PD base and closed quotient

The compatibility condition on a crystalline thickening is expressed on
a sum of ideals. Under restriction of the base, restrict the common powers
to the smaller sum. No equality of the extended base ideals is required.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.JointForms

open CategoryTheory Crystalline CrystalPresentation
open scoped Classical

universe u
variable {A C : DividedPowerRing.{u}} {S : CrisBase A} {U : CrisBase C}

/-- The base PD map and its action on the closed algebras. -/
structure BaseMap (S : CrisBase A) (U : CrisBase C) where
  σ : A →+* C
  pd : A.dividedPowers.IsDPMorphism C.dividedPowers σ
  closed : S.R →+* U.R
  comm : ∀ a, closed (algebraMap A S.R a) = algebraMap C U.R (σ a)

/-- A map of presentations over the given base and quotient maps. -/
structure Change (c : BaseMap S U) (P : CrystalPresentation S) (Q : CrystalPresentation U) where
  hom : P.P →+* Q.P
  base : ∀ a, hom (algebraMap A P.P a) = algebraMap C Q.P (c.σ a)
  over : ∀ x, Q.π (hom x) = c.closed (P.π x)

section

private theorem restrictPD {R T : Type u} [CommRing R] [CommRing T]
    {I : Ideal R} {J K : Ideal T} {δ : DividedPowers I} {ε : DividedPowers K}
    {f : R →+* T} (h : δ.IsDPMorphism ε f) (s : ε.IsSubDPIdeal J)
    (hf : I.map f ≤ J) : δ.IsDPMorphism (s.dividedPowers ε) f := by
  refine ⟨hf, fun x hx ↦ ?_⟩
  exact (DividedPowers.IsSubDPIdeal.dpow_eq_of_mem _ s
    (hf (Ideal.mem_map_of_mem f hx))).trans (h.dpow_comp x hx)

private theorem compatible (c : BaseMap S U) (X : Cris U) :
    DividedPowerRing.IsCompatible A X.B ((algebraMap C X.B).comp c.σ) := by
  obtain ⟨ε, hC, hX⟩ := X.compatible
  have hA := hC.comp _ c.pd
  have hJ : ε.IsSubDPIdeal X.B.ideal := by
    simpa only [Ideal.map_id] using DividedPowers.isSubDPIdeal_map hX
  have h : ε.IsSubDPIdeal (X.B.ideal + A.ideal.map ((algebraMap C X.B).comp c.σ)) := by
    conv => arg 2; rw [Ideal.add_eq_sup]
    exact DividedPowers.isSubDPIdeal_sup hJ (DividedPowers.isSubDPIdeal_map hA)
  exact ⟨_, restrictPD hA h (by rw [Ideal.add_eq_sup]; exact le_sup_right),
    restrictPD hX h (by rw [Ideal.map_id, Ideal.add_eq_sup]; exact le_sup_left)⟩

end

namespace Change

variable {c : BaseMap S U} {P B : CrystalPresentation S} {Q D : CrystalPresentation U}
variable (p : Change c P Q) (b : Change c B D)

section

private def tensorHom : (joint P B).P →+* (joint Q D).P :=
  Algebra.TensorProduct.mapRingHom c.σ p.hom b.hom (RingHom.ext p.base) (RingHom.ext b.base)

private theorem tensorHom_left (x : P.P) :
    tensorHom p b (left P B x) = left Q D (p.hom x) :=
  RingHom.congr_fun (Algebra.TensorProduct.mapRingHom_comp_includeLeftRingHom
    c.σ p.hom b.hom (RingHom.ext p.base) (RingHom.ext b.base)) x

private theorem tensorHom_right (x : B.P) :
    tensorHom p b (right P B x) = right Q D (b.hom x) :=
  RingHom.congr_fun (Algebra.TensorProduct.mapRingHom_comp_includeRight
    c.σ p.hom b.hom (RingHom.ext p.base) (RingHom.ext b.base)) x

private theorem tensorHom_over :
    (joint Q D).π.toRingHom.comp (tensorHom p b) = c.closed.comp (joint P B).π.toRingHom := by
  apply Algebra.TensorProduct.ringHom_ext (R := A) (A := P.P) (B := B.P)
  · apply RingHom.ext
    intro x
    change (joint Q D).π (tensorHom p b (left P B x)) = c.closed ((joint P B).π (left P B x))
    rw [tensorHom_left]
    exact (AlgHom.congr_fun (left_over Q D) _).trans ((p.over x).trans
      (congrArg c.closed (AlgHom.congr_fun (left_over P B) x).symm))
  · apply RingHom.ext
    intro x
    change (joint Q D).π (tensorHom p b (right P B x)) = c.closed ((joint P B).π (right P B x))
    rw [tensorHom_right]
    exact (AlgHom.congr_fun (right_over Q D) _).trans ((b.over x).trans
      (congrArg c.closed (AlgHom.congr_fun (right_over P B) x).symm))

end

/-- Tensor two changes over the same square of base and closed algebras. -/
def tensor : Change c (joint P B) (joint Q D) where
  hom := tensorHom p b
  base a := by
    rw [← (left P B).commutes, tensorHom_left, p.base, (left Q D).commutes]
  over x := RingHom.congr_fun (tensorHom_over p b) x

/-- The underlying ring homomorphism is the tensor product over the changing base. -/
theorem tensor_def : (p.tensor b).hom =
    Algebra.TensorProduct.mapRingHom c.σ p.hom b.hom (RingHom.ext p.base) (RingHom.ext b.base) :=
  by rfl

/-- The tensor substitution acts on the first factor by the first map. -/
theorem tensor_left (x : P.P) :
    (p.tensor b).hom (left P B x) = left Q D (p.hom x) := tensorHom_left p b x

/-- The tensor substitution acts on the second factor by the second map. -/
theorem tensor_right (x : B.P) :
    (p.tensor b).hom (right P B x) = right Q D (b.hom x) := tensorHom_right p b x

variable [Algebra.FiniteType A S.R] [Algebra.FiniteType C U.R]

/-- Paper: GB Remark 2.2.2, p. 7. A change of presentation extends uniquely
to the actual factorial quotients, also when lowering the precision. -/
theorem unique {n m : ℕ} (h : m ≤ n) :
    ∃! f : (P.fiber n).B →+* (Q.fiber m).B,
      (∀ x, f (P.parameterMap n x) = Q.parameterMap m (p.hom x)) ∧
      (P.fiber n).B.dividedPowers.IsDPMorphism (Q.fiber m).B.dividedPowers f := by
  let g := (Q.parameterMap m).comp p.hom
  let T : CompatibleTarget A (algebraMap A P.P) (RingHom.ker P.π.toRingHom) := {
    object := (Q.fiber m).B
    map := g
    carries := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
      rw [← (Q.fiber m).ker_eq]
      exact RingHom.mem_ker.mpr ((AlgHom.congr_fun (Q.augmentation_parameters m) _).trans
        ((p.over x).trans ((congrArg c.closed (RingHom.mem_ker.mp hx)).trans (map_zero _))))
    compat := by
      have he : g.comp (algebraMap A P.P) = (algebraMap C (Q.fiber m).B).comp c.σ :=
        RingHom.ext fun a ↦ congrArg (Q.parameterMap m) (p.base a)
      rw [he]
      exact compatible c _ }
  obtain ⟨f, ⟨hf, hd⟩, hu⟩ := truncatedCompatibleEnvelope_existsUnique A _ _
    ⟨(n+1).factorial, Nat.factorial_pos _⟩ ⟨n+1, Nat.succ_pos _⟩ T ((Q.fiber_bound m).mono h)
  exact ⟨f, ⟨RingHom.congr_fun hf, hd⟩, fun k hk ↦ hu k ⟨RingHom.ext hk.1, hk.2⟩⟩

/-- The substitution at order n+1. -/
@[expose] def level (n : ℕ) : (P.fiber n).B →+* (Q.fiber n).B :=
  (p.unique (le_refl n)).choose

/-- Substitution on presentation parameters. -/
theorem level_parameter (n : ℕ) (x : P.P) :
    p.level n (P.parameterMap n x) = Q.parameterMap n (p.hom x) :=
  (p.unique (le_refl n)).choose_spec.1.1 x

/-- The substitution preserves the PD structure. -/
theorem level_pd (n : ℕ) :
    (P.fiber n).B.dividedPowers.IsDPMorphism (Q.fiber n).B.dividedPowers (p.level n) :=
  (p.unique (le_refl n)).choose_spec.1.2

/-- Scalar formula for the semilinear ring map. -/
theorem level_base (n : ℕ) (a : A) :
    p.level n (algebraMap A (P.fiber n).B a) = algebraMap C (Q.fiber n).B (c.σ a) :=
  (p.level_parameter n (algebraMap A P.P a)).trans (congrArg (Q.parameterMap n) (p.base a))

/-- The map of rings is semilinear over the given map of PD bases. -/
theorem level_smul (n : ℕ) (a : A) (x : (P.fiber n).B) :
    p.level n (a • x) = c.σ a • p.level n x := by
  rw [Algebra.smul_def, map_mul, level_base, Algebra.smul_def]

/-- The effect on a divided power of an element in the augmentation ideal. -/
theorem level_dpow (n k : ℕ) {x : (P.fiber n).B} (hx : x ∈ (P.fiber n).B.ideal) :
    p.level n ((P.fiber n).B.dividedPowers.dpow k x) =
      (Q.fiber n).B.dividedPowers.dpow k (p.level n x) :=
  (p.level_pd n).map_dpow hx

/-- The induced map on the closed quotient is the prescribed map, even
when the two closed algebras differ. -/
theorem level_over (n : ℕ) (x : (P.fiber n).B) :
    (Q.fiber n).augmentation (p.level n x) = c.closed ((P.fiber n).augmentation x) := by
  obtain ⟨t, ht⟩ := P.surjective ((P.fiber n).augmentation x)
  have hx : x - P.parameterMap n t ∈ (P.fiber n).B.ideal := by
    rw [← (P.fiber n).ker_eq]
    exact RingHom.mem_ker.mpr ((map_sub (P.fiber n).augmentation _ _).trans
      (sub_eq_zero.mpr ((AlgHom.congr_fun (P.augmentation_parameters n) t).trans ht).symm))
  have hy := (p.level_pd n).ideal_comp (Ideal.mem_map_of_mem (p.level n) hx)
  rw [← (Q.fiber n).ker_eq] at hy
  have hz : (Q.fiber n).augmentation (p.level n (x - P.parameterMap n t)) = 0 :=
    RingHom.mem_ker.mp hy
  rw [map_sub, map_sub, sub_eq_zero, level_parameter] at hz
  exact hz.trans ((AlgHom.congr_fun (Q.augmentation_parameters n) _).trans
    ((p.over t).trans (congrArg c.closed ht)))

/-- Substitution commutes with reduction to every smaller factorial order. -/
theorem level_reduce {n m : ℕ} (h : m ≤ n) :
    (p.level m).comp (P.reduce h).hom.toRingHom =
      (Q.reduce h).hom.toRingHom.comp (p.level n) := by
  apply (p.unique h).unique
  · exact ⟨fun x ↦ (congrArg (p.level m) (P.reduce_parameter h x)).trans (p.level_parameter m x),
      (p.level_pd m).comp _ (P.reduce h).pd⟩
  · exact ⟨fun x ↦ (congrArg (Q.reduce h).hom (p.level_parameter n x)).trans
      (Q.reduce_parameter h (p.hom x)), (Q.reduce h).pd.comp _ (p.level_pd n)⟩

end Change
end Masullo.PartII.Chapter3.EtaleMixed.JointForms
