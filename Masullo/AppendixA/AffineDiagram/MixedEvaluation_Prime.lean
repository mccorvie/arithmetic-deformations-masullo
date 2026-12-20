module

public import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Coefficients
public import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Density

/-! Complete, Lemma A.4.2.21, pp. 523–524.

Apply the inverse Taylor construction to the mixed module at one prime.
The kernels of its rectangular projections provide the filtration.
-/

noncomputable section
namespace Masullo.ADI.AffineDiagram.MixedProof
open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section
variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y) (aF : Situation Y) (p : Nat.Primes) (m : ℕ)
variable (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f aF.nonempty p U)
local notation "R" => Pmix Ch f aF.nonempty p U
local notation "A" => P[U.vars]
local notation "B" => MvPolynomial (Fin (vars Ch (ofHom f) aF.nonempty)) (Sp p)
local notation "Q" a => (rectIdeal p A a m) • (⊤ : Submodule A U.data.completedModule)
local notation "V" => nLim Ch f aF.nonempty p m U s
local notation "H" => envelopeHPrec p (idealAt Ch p (ofHom f) aF.nonempty) m
local notation "π" => nLimProj Ch f aF.nonempty p m U s
local notation "nn" => vars Ch (ofHom f) aF.nonempty + U.data.arity

/-- Polynomial evaluation on the two blocks. -/
@[expose] public def mixedAugment : P[nn] →ₐ[S] Y.ring := MvPolynomial.aeval
  (Fin.append (fun j ↦ aug Ch (ofHom f) aF.nonempty (MvPolynomial.X j))
    (fun i ↦ U.data.ε (MvPolynomial.X (U.auxiliary i).val)))

/-- The projection kernel as an S-submodule. -/
@[expose] public def kernel (a : ℕ) : Submodule S V where
  carrier := {v | π a v = 0}
  zero_mem' := map_zero _
  add_mem' := fun {x y} hx hy ↦ (map_add (π a) x y).trans ((congrArg₂ (· + ·) hx hy).trans (add_zero _))
  smul_mem' := fun c _ hx ↦ (map_smul (π a) (algebraMap S R c) _).trans
    ((congrArg ((algebraMap S R c) • ·) hx).trans (smul_zero _))

/-- The polynomial orbit of the unit symbol. -/
@[expose] public def orbit (u : V) : P[nn] →ₗ[S] V where
  toFun b := (show R from toSp p nn b) • u
  map_add' x y := (congrArg (fun c : R ↦ c • u) (map_add (toSp p nn) x y)).trans (add_smul _ _ _)
  map_smul' c x := by
    let ρ : P[nn] →ₐ[S] R := toSp p nn
    rw [Algebra.smul_def]
    change ρ _ • u = algebraMap S R c • ρ x • u
    rw [map_mul, AlgHom.commutes, mul_smul]

private theorem scalar (z : R) : ∃ F : V →ₗ[S] V,
    (∀ a, ∀ x ∈ kernel Ch f aF p m U s a, F x ∈ kernel Ch f aF p m U s a) ∧
    ∀ x, F x = z • x := by
  refine ⟨{ toFun := fun x ↦ z • x
            map_add' := smul_add z
            map_smul' := fun c x ↦ smul_comm z (algebraMap S R c) x }, ?_, fun _ ↦ rfl⟩
  intro a x hx
  change π a x = 0 at hx
  exact (map_smul (π a) z x).trans ((congrArg (z • ·) hx).trans (smul_zero _))

private theorem prime_unit (l : ℕ) (hl : ¬ p.val ∣ l) : IsUnit (l : R) := by
  have hl' : ¬ (p.val : ℤ) ∣ (l : ℤ) := by simpa only [Int.natCast_dvd_natCast] using hl
  have hm : (l : S) ∈ primeToDenoms p :=
    (mem_primeToDenoms p _).mpr ⟨l,hl',Int.cast_natCast l⟩
  have hu : IsUnit (algebraMap S (Sp p) (l : S)) :=
    IsLocalization.map_units (Sp p) (⟨l,hm⟩ : primeToDenoms p)
  simpa only [map_natCast] using hu.map (algebraMap (Sp p) R)

local notation "D" => dComplex m Y.ring
local notation "Dp" => Functor.obj (dpFunctor m p) Y
local notation "pI" => Ideal.span {(p.val : Sm m)}
local notation "ε" => mixedAugment Ch f aF U
local notation "K" => kernel Ch f aF p m U s

/-- The rectangular hypotheses needed for inverse Taylor on the mixed module. -/
public theorem prime_evaluation (hm : 1 ≤ m) (hs : IsDiagonalLift Ch f aF.nonempty p U s)
    (pair : U.data.completedModule → H → V)
    (hp : ∀ z w a, π a (pair z w) = LocalizedModule.mk
      (((1 : R) ⊗ₜ[A] ((Q a).mkQ z)) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w.val a)) 1)
    (u : V) (hu : u = pair (U.coeff 1) 1)
    (δ : Fin nn → V →ₗ[S] V) (c : ∀ i j, Function.Commute (δ i) (δ j))
    (hδ : ∀ i a x, π a x = 0 → π a (δ i x) = 0)
    (hγ : ∀ i (b : P[nn]), δ i ((show R from toSp p nn b) • u) =
      (show R from toSp p nn (ADII.jacksonPolynomial i b)) • u)
    (hA : HasAugmentation m p Y ε K (orbit Ch f aF p m U s u)) :
    ∃ (e : (toSmC m).obj (ADII.jacksonComplex δ c) ⟶ (ratCC m).obj Dp)
      (n : ℕ) (u₀ : (toSmC m).obj (ADII.jacksonComplex δ c) ⟶ Dp),
      (m < p.val → n = 0) ∧ (((p.val ^ n : ℕ) : ℤ) • e = u₀ ≫ ratUnitC m _) ∧
      (∀ r a (x : (Fin r ↪o Fin nn) → V), (∀ I, π a (x I) = 0) →
        (u₀.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (x : (ADII.jacksonComplex δ c).X r)) :
          AdicCompletion pI ((D).X r)).val a = 0) ∧
      ∀ r I b, e.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
        (single I ((show R from toSp p nn b) • u) : (ADII.jacksonComplex δ c).X r)) = polyValue m p Y ε I b := by
  refine from_augmentation m p Y ε K (orbit Ch f aF p m U s u)
    hm ?_ δ hδ hγ ?_ hA c ?_
  · intro t
    let ρ : P[nn] →ₐ[S] R := toSp p nn
    obtain ⟨F,hF,hx⟩ := scalar Ch f aF p m U s (ρ t)
    refine ⟨F,hF,fun b ↦ (hx _).trans ?_⟩
    change ρ t • ρ b • u = ρ (t*b) • u
    rw [map_mul,mul_smul]
  · intro l hl
    obtain ⟨z,hz⟩ := prime_unit Ch f aF p U l hl
    obtain ⟨F,hF,hx⟩ := scalar Ch f aF p m U s (↑z⁻¹ : R)
    refine ⟨F,hF,fun x ↦ ?_⟩
    rw [hx, ← Nat.cast_smul_eq_nsmul R, ← hz, ← mul_smul, Units.mul_inv, one_smul]
  · intro a v
    obtain ⟨x,l,b,hl,hb,hx⟩ := mixed_dense Ch f aF p m U s hs pair hp a v
    refine ⟨x,l,b,hl,by rw [hu]; exact hb,?_⟩
    exact (map_sub (π a) v x).trans (sub_eq_zero.mpr hx.symm)
end
end Masullo.ADI.AffineDiagram.MixedProof
