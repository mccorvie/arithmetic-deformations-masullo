module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Coordinates
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.Dual.Basis
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Labels
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler

/-! # Coordinate frames for a line and a line with a normal direction

Complete Proposition I.2.3.3.2, pp. 66–67. The quotient of vertex
velocities has the indicated independent edge and normal coordinates. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve
open MvPolynomial

section Frame
variable {K E T : Type} [CommRing K] [AddCommGroup E] [Module K E] [AddCommGroup T] [Module K T]
variable (i : T →ₗ[K] E) (n : ℕ)
local notation "Q" => ((Fin (n+1) → E) ⧸ diagonal i n)

private theorem constant_of_diff {y : Fin (n+1) → E} (h : ∀ a : Fin n, diff y a = 0) : ∀ a, y a = y 0 := by
  intro a
  induction a using Fin.induction with
  | zero => rfl
  | succ a ih => exact (sub_eq_zero.mp (h a)).trans ih

private theorem quotient_zero_of_const (y : Fin (n+1) → E) (h : ∀ a, y a = y 0)
    (hy : y 0 ∈ LinearMap.range i) : (diagonal i n).mkQ y = 0 := by
  obtain ⟨v, hv⟩ := hy
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨v, funext fun a => hv.trans (h a).symm⟩

/-- When the label tangent fills the ambient line, the quotient of a tuple
has only its successive increments as coordinates. -/
def lineFrame (x : E ≃ₗ[K] K) (hi : Function.Surjective i) : Q ≃ₗ[K] (Fin n → K) :=
  LinearEquiv.ofBijective (LinearMap.pi fun a => x.toLinearMap.comp (difference i a)) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro q hq
      obtain ⟨y, rfl⟩ := (diagonal i n).mkQ_surjective q
      apply quotient_zero_of_const i n y _ (hi (y 0))
      apply constant_of_diff n
      intro a
      apply x.injective
      rw [← difference_mk (i := i) a y]
      exact (congrFun hq a).trans (map_zero x).symm
    · intro z
      let y := x.symm ∘ path 0 z
      refine ⟨(diagonal i n).mkQ y, ?_⟩
      funext a
      change x (difference i a ((diagonal i n).mkQ y)) = z a
      rw [difference_mk, diff, map_sub]
      simp only [y, Function.comp_apply, LinearEquiv.apply_symm_apply]
      exact congrFun (diff_path (0 : K) z) a)

-- Both the tangent and the extra normal component are measured in the
-- same coefficient ring. The condition on the image is exactly the graph
-- of the tangent inclusion under the chosen linear coordinates.
variable (e : E ≃ₗ[K] K × K)

private def normalCoordinate (he : ∀ v : E, v ∈ LinearMap.range i ↔ (e v).2 = 0) (a : Fin (n+1)) : Q →ₗ[K] K :=
  (diagonal i n).liftQ ((LinearMap.snd K K K).comp (e.toLinearMap.comp (LinearMap.proj a))) (by
    rintro _ ⟨t, rfl⟩
    exact LinearMap.mem_ker.mpr ((he (i t)).mp ⟨t, rfl⟩))

private theorem normalCoordinate_mk (he : ∀ v : E, v ∈ LinearMap.range i ↔ (e v).2 = 0) (a : Fin (n+1)) (y : Fin (n+1) → E) :
    normalCoordinate i n e he a ((diagonal i n).mkQ y) = (e (y a)).2 := rfl

private def frameMap (he : ∀ v : E, v ∈ LinearMap.range i ↔ (e v).2 = 0) : Q →ₗ[K] ((Fin (n+1) ⊕ Fin n) → K) :=
  LinearMap.pi (Sum.elim (normalCoordinate i n e he)
    (fun a => (LinearMap.fst K K K).comp (e.toLinearMap.comp (difference i a))))

private theorem frameMap_normal (he : ∀ v : E, v ∈ LinearMap.range i ↔ (e v).2 = 0) (a : Fin (n+1)) (y : Fin (n+1) → E) :
    frameMap i n e he ((diagonal i n).mkQ y) (Sum.inl a) = (e (y a)).2 := rfl

private theorem frameMap_edge (he : ∀ v : E, v ∈ LinearMap.range i ↔ (e v).2 = 0) (a : Fin n) (y : Fin (n+1) → E) :
    frameMap i n e he ((diagonal i n).mkQ y) (Sum.inr a) = (e (y a.succ)).1 - (e (y a.castSucc)).1 := by
  change (e (difference i a ((diagonal i n).mkQ y))).1 = _
  rw [difference_mk, diff, map_sub, Prod.fst_sub]

/-- The quotient coordinates are one normal vertex per slot and one
successive tangent difference per edge. -/
def lineNormalFrame (he : ∀ v : E, v ∈ LinearMap.range i ↔ (e v).2 = 0) : Q ≃ₗ[K] ((Fin (n+1) ⊕ Fin n) → K) :=
  LinearEquiv.ofBijective (frameMap i n e he) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro q hq
      obtain ⟨y, rfl⟩ := (diagonal i n).mkQ_surjective q
      have hN (a : Fin (n+1)) : (e (y a)).2 = 0 :=
        (frameMap_normal i n e he a y).symm.trans (congrFun hq (Sum.inl a))
      have hX (a : Fin n) : (e (y a.succ)).1 = (e (y a.castSucc)).1 :=
        sub_eq_zero.mp ((frameMap_edge i n e he a y).symm.trans (congrFun hq (Sum.inr a)))
      refine quotient_zero_of_const i n y ?_ ((he _).mpr (hN 0))
      intro a
      apply e.injective
      apply Prod.ext
      · induction a using Fin.induction with
        | zero => rfl
        | succ a ih => exact (hX a).trans ih
      · rw [hN, hN]
    · intro z
      let y : Fin (n+1) → E := fun a => e.symm (path 0 (z ∘ Sum.inr) a, z (Sum.inl a))
      refine ⟨(diagonal i n).mkQ y, ?_⟩
      funext a
      cases a with
      | inl a => rw [frameMap_normal, show e (y a) = _ from e.apply_symm_apply _, Prod.snd]
      | inr a =>
        rw [frameMap_edge, show e (y a.succ) = _ from e.apply_symm_apply _,
          show e (y a.castSucc) = _ from e.apply_symm_apply _]
        exact congrFun (diff_path (0 : K) (z ∘ Sum.inr)) a)

theorem lineFrame_edge (x : E ≃ₗ[K] K) (hi : Function.Surjective i) (a : Fin n) (y : Fin (n+1) → E) :
    lineFrame i n x hi ((diagonal i n).mkQ y) a = x (y a.succ) - x (y a.castSucc) := by
  change x (difference i a ((diagonal i n).mkQ y)) = _
  rw [difference_mk, diff, map_sub]

theorem lineNormalFrame_normal (he : ∀ v : E, v ∈ LinearMap.range i ↔ (e v).2 = 0) (a : Fin (n+1)) (y : Fin (n+1) → E) :
    lineNormalFrame i n e he ((diagonal i n).mkQ y) (Sum.inl a) = (e (y a)).2 :=
  frameMap_normal i n e he a y

theorem lineNormalFrame_edge (he : ∀ v : E, v ∈ LinearMap.range i ↔ (e v).2 = 0) (a : Fin n) (y : Fin (n+1) → E) :
    lineNormalFrame i n e he ((diagonal i n).mkQ y) (Sum.inr a) = (e (y a.succ)).1 - (e (y a.castSucc)).1 :=
  frameMap_edge i n e he a y

end Frame

section Symmetric
variable {K Q : Type} [CommRing K] [AddCommGroup Q] [Module K Q] {ι : Type} [Fintype ι] [DecidableEq ι]
variable (e : Q ≃ₗ[K] (ι → K))
/-- The coordinate basis in the dual of a free module with a specified frame. -/
private def frameBasis : Module.Basis ι K (Module.Dual K Q) :=
  ((Pi.basisFun K ι).map e.symm).dualBasis

private theorem frameBasis_apply (a : ι) (z : Q) : frameBasis e a z = e z a := by
  rw [frameBasis, Module.Basis.dualBasis_apply, Module.Basis.map_repr]
  rfl

/-- A coordinate frame gives an actual polynomial algebra over the same base. -/
def polynomialFrame : SymmetricAlgebra K (Module.Dual K Q) ≃ₐ[K] MvPolynomial ι K :=
  SymmetricAlgebra.equivMvPolynomial (frameBasis e)

theorem polynomialFrame_symm_X (a : ι) :
    (polynomialFrame e).symm (MvPolynomial.X a) = SymmetricAlgebra.ι K _ ((LinearMap.proj a).comp e.toLinearMap) := by
  rw [polynomialFrame, SymmetricAlgebra.equivMvPolynomial_symm_X]
  congr 1
  exact LinearMap.ext (frameBasis_apply e a)

end Symmetric
open CategoryTheory MvPolynomial LaurentPolynomial
open _root_.Masullo.ADII.Affine
open scoped TensorProduct

section Derivations
variable {L K B : Type} [CommRing L] [CommRing K] [CommRing B] [Algebra L K] [Algebra L B]

/-- Transport a derivation along an algebra isomorphism. -/
private def transportDerivation (e : K ≃ₐ[L] B) (D : Derivation L B B) : Derivation L K K :=
  Derivation.mk' (e.symm.toLinearMap.comp (D.toLinearMap.comp e.toLinearMap)) (by
    intro a b
    change e.symm (D (e (a * b))) = a • e.symm (D (e b)) + b • e.symm (D (e a))
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      e.symm_apply_apply, e.symm_apply_apply, smul_eq_mul, smul_eq_mul])

private theorem transportDerivation_apply (e : K ≃ₐ[L] B) (D : Derivation L B B) (a : K) :
    transportDerivation e D a = e.symm (D (e a)) := rfl

private theorem laurentTower (R : Type) [CommRing R] :
    IsScalarTower R (_root_.Polynomial R) (LaurentPolynomial R) := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  rw [Polynomial.algebraMap_eq, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C,
    LaurentPolynomial.C_eq_algebraMap]

attribute [local instance] laurentTower

variable (L) in
/-- The ordinary derivative extends to the Laurent polynomial algebra. -/
private def laurentDerivation : Derivation L (LaurentPolynomial L) (LaurentPolynomial L) := by
  let D := Polynomial.mkDerivation L (1 : LaurentPolynomial L)
  letI : Algebra.FormallyEtale (_root_.Polynomial L) (LaurentPolynomial L) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (Polynomial.X : _root_.Polynomial L))
  let F : KaehlerDifferential L (LaurentPolynomial L) →ₗ[LaurentPolynomial L] LaurentPolynomial L :=
    D.liftKaehlerDifferential.liftBaseChange (LaurentPolynomial L) ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L (_root_.Polynomial L) (LaurentPolynomial L)).symm.toLinearMap
  exact Derivation.llcomp F (KaehlerDifferential.D L (LaurentPolynomial L))

private theorem laurentDerivation_T : laurentDerivation L (T 1) = 1 := by
  let : Algebra.FormallyEtale (_root_.Polynomial L) (LaurentPolynomial L) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (Polynomial.X : _root_.Polynomial L))
  let D := Polynomial.mkDerivation L (1 : LaurentPolynomial L)
  rw [← Polynomial.toLaurent_X]
  change D.liftKaehlerDifferential.liftBaseChange (LaurentPolynomial L)
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L (_root_.Polynomial L) (LaurentPolynomial L)).symm
      (KaehlerDifferential.D L (LaurentPolynomial L) (algebraMap (_root_.Polynomial L) (LaurentPolynomial L) Polynomial.X))) = 1
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D, Polynomial.mkDerivation_X]

end Derivations

section LabelFrames
variable (L : Type) [CommRing L] (A : smoothRings.FullSubcategory) (W : generatingSets A.obj)
local notation "K" => (L ⊗[ℤ] A.obj)
local notation "E" => (Fin W.val.card → K)
local notation "Tg" => labelTangent L A W
variable (x : Fin W.val.card)

/-- The first label determines the entire ambient velocity in a singleton presentation. -/
def singleLabelFrame (hx : ∀ a : Fin W.val.card, a = x) : E ≃ₗ[K] K :=
  LinearEquiv.ofBijective (LinearMap.proj x) (by
    constructor
    · intro a b h
      funext j
      rw [hx j]
      exact h
    · intro r
      exact ⟨fun _ => r, rfl⟩)

theorem singleLabelFrame_apply (hx : ∀ a : Fin W.val.card, a = x) (v : E) :
    singleLabelFrame L A W x hx v = v x := by
  rw [singleLabelFrame]
  rfl

private theorem tangent_eval (D : Derivation L K K) (j : Fin W.val.card) :
    Tg D.liftKaehlerDifferential j = D (label L A W j) := by
  rw [labelTangent, tangent_apply, cotangentLabel, Derivation.liftKaehlerDifferential_comp_D]

/-- For a singleton polynomial label, the tangent map is surjective. -/
theorem polynomialLabel_surjective (hx : ∀ a : Fin W.val.card, a = x)
    (e : K ≃ₐ[L] _root_.Polynomial L) (hX : e (label L A W x) = Polynomial.X) : Function.Surjective Tg := by
  let D := transportDerivation e (Polynomial.mkDerivation L (1 : _root_.Polynomial L))
  have hD : D (label L A W x) = 1 := by
    rw [transportDerivation_apply, hX, Polynomial.mkDerivation_X, map_one]
  intro v
  refine ⟨v x • D.liftKaehlerDifferential, ?_⟩
  funext j
  rw [hx j, map_smul, Pi.smul_apply, tangent_eval, hD, smul_eq_mul, mul_one]

variable (y : Fin W.val.card)

/-- The second ambient coordinate is adjusted by the derivative of inversion. -/
def inverseLabelFrame (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y) : E ≃ₗ[K] K × K :=
  LinearEquiv.ofBijective ((LinearMap.proj x).prod ((LinearMap.proj y) + (label L A W y)^2 • LinearMap.proj x)) (by
    constructor
    · intro a b h
      have h₁ : a x = b x := congrArg Prod.fst h
      have h₂ : a y + (label L A W y)^2 * a x = b y + (label L A W y)^2 * b x := congrArg Prod.snd h
      rw [h₁, add_left_inj] at h₂
      funext j
      rcases hcover j with rfl | rfl
      · exact h₁
      · exact h₂
    · rintro ⟨a, b⟩
      let v : E := fun j => if j = x then a else b - (label L A W y)^2 * a
      refine ⟨v, ?_⟩
      apply Prod.ext
      · exact ite_eq_left rfl
      · change v y + (label L A W y)^2 * v x = b
        rw [show v y = _ from ite_eq_right hxy.symm, show v x = a from ite_eq_left rfl,
          sub_add_cancel])

theorem inverseLabelFrame_fst (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y) (v : E) :
    (inverseLabelFrame L A W x y hxy hcover v).1 = v x := by
  rw [inverseLabelFrame]
  rfl

theorem inverseLabelFrame_snd (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y) (v : E) :
    (inverseLabelFrame L A W x y hxy hcover v).2 = v y + (label L A W y)^2 * v x := by
  rw [inverseLabelFrame]
  rfl

/-- The image of the tangent inclusion is the graph of the derivative of
inversion. The second coordinate of the chosen frame therefore vanishes
on precisely this image. -/
theorem inverseLabel_tangent (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y) (e : K ≃ₐ[L] LaurentPolynomial L)
    (hX : e (label L A W x) = LaurentPolynomial.T 1)
    (hY : e (label L A W y) = LaurentPolynomial.T (-1)) (v : E) :
    v ∈ LinearMap.range Tg ↔ (inverseLabelFrame L A W x y hxy hcover v).2 = 0 := by
  have hxy1 : label L A W x * label L A W y = 1 := by
    apply e.injective
    rw [map_mul, hX, hY, ← T_add, show (1 : ℤ) + -1 = 0 by decide, T_zero, map_one]
  have hgraph (u : Module.Dual K (KaehlerDifferential L K)) :
      (Tg u) y + (label L A W y)^2 * (Tg u) x = 0 := by
    let D := Derivation.llcomp u (KaehlerDifferential.D L K)
    have heq := D.leibniz_of_mul_eq_one (show label L A W y * label L A W x = 1 from
      (mul_comm _ _).trans hxy1)
    rw [labelTangent, tangent_apply, tangent_apply, cotangentLabel, cotangentLabel]
    change D (label L A W y) + (label L A W y)^2 * D (label L A W x) = 0
    rw [heq, smul_eq_mul, neg_mul, neg_add_cancel]
  constructor
  · rintro ⟨u, rfl⟩
    exact (inverseLabelFrame_snd L A W x y hxy hcover _).trans (hgraph u)
  · intro hv
    let D := transportDerivation e (laurentDerivation L)
    have hD : D (label L A W x) = 1 := by
      rw [transportDerivation_apply, hX, laurentDerivation_T, map_one]
    let u := v x • D.liftKaehlerDifferential
    have hu : (Tg u) x = v x := by
      rw [show u = _ from rfl, map_smul, Pi.smul_apply, tangent_eval, hD, smul_eq_mul, mul_one]
    have h₁ := hgraph u
    rw [hu] at h₁
    have hv' : v y + (label L A W y)^2 * v x = 0 := (inverseLabelFrame_snd L A W x y hxy hcover v).symm.trans hv
    have hvy := add_right_cancel (h₁.trans hv'.symm)
    refine ⟨u, funext fun j => ?_⟩
    rcases hcover j with rfl | rfl
    · exact hu
    · exact hvy

end LabelFrames
end Masullo.ADII.Hab.TangentNerve
