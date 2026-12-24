module

public import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Descent
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Overlap_Imports

/-!
# Completed overlap diagrams

Paper: Ch Proposition 1.1.2 and Theorem 1.3.3, pp. 4, 6–8.
Use the ring completions for the extended ideals. The two inclusions and
three cofaces are algebra maps. Removing a factor by coefficient extraction
is only linear. Vertex numbers increase from left to right.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChRetraction

open TensorProduct

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra A B] [Algebra A C] [Algebra A D] (I : Ideal A)

local notation "hat(" I "," B ")" => AdicCompletion (Ideal.map (algebraMap A B) I) B
local notation "dbl(" B "," C ")" => hat(I,B ⊗[A] C)
local notation "trp(" B "," C "," D ")" => hat(I,B ⊗[A] (C ⊗[A] D))

section Extension

private def inj (B : Type) [CommRing B] [Algebra A B] : B →ₐ[A] hat(I,B) :=
  IsScalarTower.toAlgHom A B _

private theorem inj_apply (x : B) :
    inj I B x = AdicCompletion.of (I.map (algebraMap A B)) B x := rfl

private def face (f : B →ₐ[A] C) : hat(I,B) →ₐ[A] hat(I,C) :=
  AdicCompletion.mapₐ f (Ideal.map_le_iff_le_comap.mpr fun a ha =>
    Ideal.mem_comap.mpr (Ideal.mem_comap.mpr
      ((f.commutes a).symm ▸ Ideal.mem_map_of_mem (algebraMap A C) ha)))

private theorem face_inj (f : B →ₐ[A] C) (x : B) :
    face I f (inj I B x) = inj I C (f x) := by
  rw [face, inj_apply, AdicCompletion.mapₐ_of, inj_apply]

private def project (f : B →ₗ[A] C) : hat(I,B) →ₗ[A] hat(I,C) :=
  (AdicCompletion.mapAlgebraMapLinearEquiv I C C).toLinearMap ∘ₗ
    (AdicCompletion.map I f).restrictScalars A ∘ₗ
      (AdicCompletion.mapAlgebraMapLinearEquiv I B B).symm.toLinearMap

private theorem project_inj (f : B →ₗ[A] C) (x : B) :
    project I f (inj I B x) = inj I C (f x) := by
  simp only [project, inj_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, AdicCompletion.mapAlgebraMapLinearEquiv_symm_of,
    AdicCompletion.map_of, AdicCompletion.mapAlgebraMapLinearEquiv_of]

private theorem ext_hat {I : Ideal A} (hI : I.FG) {f g : hat(I,B) →ₗ[A] hat(I,C)}
    (h : ∀ x, f (inj I B x) = g (inj I B x)) : f = g := by
  have : IsAdicComplete I hat(I,C) := (IsAdicComplete.map_algebraMap_iff (S := C) I _).mp
    (AdicCompletion.isAdicComplete (Ideal.FG.map hI _))
  let e := AdicCompletion.mapAlgebraMapLinearEquiv I B B
  have he : f ∘ₗ e.toLinearMap = g ∘ₗ e.toLinearMap := by
    apply completion_ext hI
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e,
      AdicCompletion.mapAlgebraMapLinearEquiv_of]
    exact h x
  exact LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    exact DFunLike.congr_fun he x

end Extension

/-- The pure tensor in the completed double overlap. -/
def pair (b : B) (c : C) : dbl(B,C) := inj I _ (b ⊗ₜ[A] c)

/-- The pure tensor in the completed triple overlap. -/
def triple (b : B) (c : C) (d : D) : trp(B,C,D) := inj I _ (b ⊗ₜ[A] (c ⊗ₜ[A] d))

theorem pair_eq (b : B) (c : C) :
    pair I b c = AdicCompletion.of (I.map (algebraMap A (B ⊗[A] C))) _ (b ⊗ₜ[A] c) := by rfl

theorem triple_eq (b : B) (c : C) (d : D) :
    triple I b c d = AdicCompletion.of (I.map (algebraMap A (B ⊗[A] (C ⊗[A] D)))) _
      (b ⊗ₜ[A] (c ⊗ₜ[A] d)) := by rfl

section Precision

variable {I}

/-- At every precision a completed tensor ring reduces to the corresponding
quotient of the ordinary tensor ring. Here B may be the twofold or threefold
tensor algebra with its structural map from A. -/
def overlapLevel (B : Type) [CommRing B] [Algebra A B] (hI : I.FG) (n : ℕ) :
    (hat(I,B) ⧸ ((I.map (algebraMap A B)) ^ n).map (algebraMap B hat(I,B))) ≃ₐ[B]
      B ⧸ (I.map (algebraMap A B)) ^ n :=
  AdicCompletion.quotientMapPowAlgEquiv (Ideal.FG.map hI _) n

theorem overlapLevel_pair (hI : I.FG) (n : ℕ) (b : B) (c : C) :
    overlapLevel (B ⊗[A] C) hI n (Ideal.Quotient.mk _ (pair I b c)) =
      Ideal.Quotient.mk _ (b ⊗ₜ[A] c) := by
  rw [overlapLevel, AdicCompletion.quotientMapPowAlgEquiv_mk, pair_eq, AdicCompletion.evalₐ_of]

theorem overlapLevel_triple (hI : I.FG) (n : ℕ) (b : B) (c : C) (d : D) :
    overlapLevel (B ⊗[A] (C ⊗[A] D)) hI n (Ideal.Quotient.mk _ (triple I b c d)) =
      Ideal.Quotient.mk _ (b ⊗ₜ[A] (c ⊗ₜ[A] d)) := by
  rw [overlapLevel, AdicCompletion.quotientMapPowAlgEquiv_mk, triple_eq, AdicCompletion.evalₐ_of]

end Precision

/-- The zeroth vertex of the double overlap (Ch's face omitting one). -/
def left (C : Type) [CommRing C] [Algebra A C] : B →ₐ[A] dbl(B,C) :=
  (inj I _).comp Algebra.TensorProduct.includeLeft

/-- The first vertex of the double overlap (Ch's face omitting zero). -/
def right (B : Type) [CommRing B] [Algebra A B] : C →ₐ[A] dbl(B,C) :=
  (inj I _).comp Algebra.TensorProduct.includeRight

theorem left_apply (b : B) : left I C b = pair I b (1 : C) := by rfl
theorem right_apply (c : C) : right I B c = pair I (1 : B) c := by rfl

/-- The two vertices agree on every scalar. -/
theorem over_base (a : A) :
    left I C (algebraMap A B a) = right I B (algebraMap A C a) :=
  ((left I C).commutes a).trans ((right I B).commutes a).symm

/-- Omit the last vertex. -/
def edge01 (D : Type) [CommRing D] [Algebra A D] : dbl(B,C) →ₐ[A] trp(B,C,D) :=
  face I (Algebra.TensorProduct.map (AlgHom.id A B) Algebra.TensorProduct.includeLeft)

/-- Omit the middle vertex. -/
def edge02 (C : Type) [CommRing C] [Algebra A C] : dbl(B,D) →ₐ[A] trp(B,C,D) :=
  face I (Algebra.TensorProduct.map (AlgHom.id A B) Algebra.TensorProduct.includeRight)

/-- Omit the first vertex. -/
def edge12 (B : Type) [CommRing B] [Algebra A B] : dbl(C,D) →ₐ[A] trp(B,C,D) :=
  face I Algebra.TensorProduct.includeRight

theorem edge01_pair (b : B) (c : C) :
    edge01 I D (pair I b c) = triple I b c (1 : D) := by
  rw [edge01, pair, face_inj, Algebra.TensorProduct.map_tmul]
  rfl

theorem edge02_pair (b : B) (d : D) :
    edge02 I C (pair I b d) = triple I b (1 : C) d := by
  rw [edge02, pair, face_inj, Algebra.TensorProduct.map_tmul]
  rfl

theorem edge12_pair (c : C) (d : D) :
    edge12 I B (pair I c d) = triple I (1 : B) c d := by
  rw [edge12, pair, face_inj]
  rfl

/-- The three ways of comparing the repeated vertices commute. -/
theorem vertices :
    (edge01 I D).comp (left (B := B) I C) = (edge02 I C).comp (left I D) ∧
    (edge01 I D).comp (right (C := C) I B) = (edge12 I B).comp (left I D) ∧
    (edge02 I C).comp (right (C := D) I B) = (edge12 I B).comp (right I C) := by
  refine ⟨AlgHom.ext fun b => ?_, AlgHom.ext fun c => ?_, AlgHom.ext fun d => ?_⟩ <;>
    simp only [AlgHom.comp_apply, left_apply, right_apply, edge01_pair, edge02_pair, edge12_pair]

/-- Paper: Ch (1.3.5), p. 6. Right endpoint minus left endpoint. -/
def difference (b : B) : dbl(B,B) := right I B b - left I B b

theorem difference_eq (b : B) :
    difference I b = pair I (1 : B) b - pair I b (1 : B) := by
  rw [difference, right_apply, left_apply]

theorem difference_sub_base (b : B) (a : A) :
    difference I (b - algebraMap A B a) = difference I b := by
  rw [difference, map_sub, map_sub, over_base, sub_sub_sub_cancel_right, difference]

/-- Successive coordinate differences on the triple add to the outer one. -/
theorem difference_cocycle (b : B) :
    edge12 I B (difference I b) + edge01 I B (difference I b) =
      edge02 I B (difference I b) := by
  rw [difference_eq, map_sub, map_sub, map_sub, edge12_pair, edge12_pair,
    edge01_pair, edge01_pair, edge02_pair, edge02_pair, sub_add_sub_cancel]

/-- Apply a retraction to the first factor of the completed pair. -/
def dropLeft [IsAdicComplete I C] (r : B →ₗ[A] A) : dbl(B,C) →ₗ[A] C :=
  extend I (contract r C) ∘ₗ
    (AdicCompletion.mapAlgebraMapLinearEquiv I (B ⊗[A] C) (B ⊗[A] C)).symm.toLinearMap

/-- Apply a retraction to the second factor of the completed pair. -/
def dropRight [IsAdicComplete I B] (r : C →ₗ[A] A) : dbl(B,C) →ₗ[A] B :=
  extend I (contract r B ∘ₗ (TensorProduct.comm A B C).toLinearMap) ∘ₗ
    (AdicCompletion.mapAlgebraMapLinearEquiv I (B ⊗[A] C) (B ⊗[A] C)).symm.toLinearMap

theorem dropLeft_pair [IsAdicComplete I C] (r : B →ₗ[A] A) (b : B) (c : C) :
    dropLeft (C := C) I r (pair I b c) = r b • c := by
  simp only [dropLeft, pair, inj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    AdicCompletion.mapAlgebraMapLinearEquiv_symm_of, extend_of, contract_tmul]

theorem dropRight_pair [IsAdicComplete I B] (r : C →ₗ[A] A) (b : B) (c : C) :
    dropRight (B := B) I r (pair I b c) = r c • b := by
  simp only [dropRight, pair, inj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    AdicCompletion.mapAlgebraMapLinearEquiv_symm_of, extend_of, comm_tmul, contract_tmul]

/-- The base is the equalizer of the two completed scalar extensions. -/
theorem scalar_descent [IsAdicComplete I B] (r : B →ₗ[A] A) (hr : r 1 = 1) (b : B) :
    left I B b = right I B b ↔ ∃! a : A, algebraMap A B a = b := by
  have he (a : A) : r (algebraMap A B a) = a := by
    rw [← mul_one (algebraMap A B a), ← Algebra.smul_def, map_smul, hr, smul_eq_mul, mul_one]
  constructor
  · intro hb
    have h := congrArg (dropLeft (C := B) I r) hb
    rw [left_apply, right_apply, dropLeft_pair, dropLeft_pair, hr, one_smul,
      Algebra.smul_def, mul_one] at h
    exact ⟨r b, h, fun a ha => (he a).symm.trans (congrArg r ha)⟩
  · rintro ⟨a, rfl, _⟩
    exact over_base I a

/-- Apply a retraction to vertex zero on the completed triple. -/
def dropFirst (r : B →ₗ[A] A) : trp(B,C,D) →ₗ[A] dbl(C,D) :=
  project I (contract r (C ⊗[A] D))

theorem dropFirst_triple (r : B →ₗ[A] A) (b : B) (c : C) (d : D) :
    dropFirst (C := C) (D := D) I r (triple I b c d) = r b • pair I c d := by
  rw [dropFirst, triple, project_inj, contract_tmul, map_smul, pair]

section Identities

variable {I}

private theorem pair_ext (hI : I.FG) {X Y : Type} [CommRing X] [CommRing Y]
    [Algebra A X] [Algebra A Y] {f g : dbl(B,C) →ₗ[A] dbl(X,Y)}
    (h : ∀ b c, f (pair I b c) = g (pair I b c)) : f = g := by
  apply ext_hat hI
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b c => exact h b c
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The split Čech identities on completed overlaps, with the 01 and 02
edges projecting to the left and right copies of the surviving vertex. -/
theorem contraction (hI : I.FG) [IsAdicComplete I C] [IsAdicComplete I D]
    (r : B →ₗ[A] A) (hr : r 1 = 1) :
    dropFirst (C := C) (D := D) I r ∘ₗ (edge12 (C := C) (D := D) I B).toLinearMap = LinearMap.id ∧
    dropFirst (C := C) (D := D) I r ∘ₗ (edge01 (B := B) (C := C) I D).toLinearMap =
      (left (B := C) I D).toLinearMap ∘ₗ dropLeft (C := C) I r ∧
    dropFirst (C := C) (D := D) I r ∘ₗ (edge02 (B := B) (D := D) I C).toLinearMap =
      (right (C := D) I C).toLinearMap ∘ₗ dropLeft (C := D) I r := by
  refine ⟨pair_ext hI fun c d => ?_, pair_ext hI fun b c => ?_, pair_ext hI fun b d => ?_⟩ <;>
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, edge12_pair, edge01_pair,
      edge02_pair, dropFirst_triple, dropLeft_pair, map_smul, left_apply, right_apply,
      LinearMap.id_apply, hr, one_smul]

end Identities
end Masullo.ADII.Scholze.PComplete.ChRetraction
