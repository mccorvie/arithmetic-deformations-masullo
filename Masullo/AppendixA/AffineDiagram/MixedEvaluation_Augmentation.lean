module

public import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Prime
import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Augmentation_Imports

/-! Complete, Lemma A.4.2.21, pp. 523–524.

Multiply the degree-zero evaluations at each rectangular level.
Their common value on the diagonal lift allows localization. Density of pairs then
gives compatibility of the residue maps and hence evaluation on the limit.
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
local notation "E" => envelopeAlg p (idealAt Ch p (ofHom f) aF.nonempty)
local notation "Q" a => (rectIdeal p A a m) • (⊤ : Submodule A U.data.completedModule)
local notation "V" => nLim Ch f aF.nonempty p m U s
local notation "H" => envelopeHPrec p (idealAt Ch p (ofHom f) aF.nonempty) m
local notation "π" => nLimProj Ch f aF.nonempty p m U s
local notation "nn" => vars Ch (ofHom f) aF.nonempty + U.data.arity

local notation "ε" => mixedAugment Ch f aF U
local notation "n" => vars Ch (ofHom f) aF.nonempty
local notation "T" => Rm Y.ring m
local notation "J" => Ideal.span {(p.val : T)}
local notation "W" => AdicCompletion J T
local notation "ev" a:arg => AdicCompletion.evalₐ J a

local notation "j" => System.of (rectSystem p E m)
local notation "q" a:arg => Ideal.Quotient.mk (rectIdeal p E a m)
local notation "Z" => U.data.completedModule
local notation "D" => dComplex m Y.ring
local notation "M" => Functor.obj (toSmC m) U.complex
local notation "N" a:arg => mixLevel Ch f aF.nonempty p m U s a

private theorem level
    (pair : Z → H → V)
    (hp : ∀ z w a, π a (pair z w) = LocalizedModule.mk
      (((1 : R) ⊗ₜ[A] ((Q a).mkQ z)) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w.val a)) 1)
    (ρ : R →+* W) (hr : ∀ b : P[nn], ρ (toSp p nn b) = algebraMap T W (rmMk _ m (ε b))) (hs : ρ s = 1)
    (F : Z →ₛₗ[algebraMap S (Sm m)] T) (G : H →+ W)
    (k l : ℕ) (hF : ∀ b, F (U.coeff b) = k • rmMk _ m (U.data.ε b))
    (hG : ∀ b : P[n], G (j (algebraMap B E (toSp p _ b))) =
      l • algebraMap T W (rmMk _ m (aug Ch (ofHom f) aF.nonempty b))) (a : ℕ) :
    ∃ L : N a →+ T ⧸ J ^ a, (∀ c x, L (c • x) = (ev a) (ρ c) * L x) ∧
      ∀ x y, L (π a (pair x (j y))) = (ev a) (algebraMap T W (F x) * G (j y)) := by
  have := rm_free Y m
  have : Module.IsTorsionFree ℤ W := completion_torsionFree («R» := T) («M» := T) p
  let : Module B (E ⧸ rectIdeal p E a m) := Submodule.Quotient.module' («S» := B) (rectIdeal p E a m)
  obtain ⟨f₁,h₁,hf⟩ := chosen_level Ch f aF p m U ρ hr F k hF a
  obtain ⟨g₁,h₂,hg⟩ := graph_level Ch f aF p m U ρ hr G l hG a
  let χ := (ev a).toRingHom.comp ρ
  have hχ : χ s = 1 := (congrArg (ev a) hs).trans (map_one _)
  obtain ⟨L,hL,hv⟩ := balanced («A» := A) («B» := B) s χ hχ f₁ g₁ hf hg
  refine ⟨L,hL,fun x y ↦ ?_⟩
  refine (congrArg L (hp x (j y) a)).trans ((hv ((Q a).mkQ x) ((q a) y)).trans ?_)
  rw [h₁,h₂,map_mul]
  exact congrArg (· * _) (AdicCompletion.evalₐ_of J a (F x)).symm

private theorem proj_eq {a b : ℕ} (hab : a ≤ b) {v w : V} (he : π b v = π b w) :
    π a v = π a w := by
  have step (x : V) (t : ℕ) : π t x = mixStep Ch f aF.nonempty p m U s t (π (t+1) x) :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp x.property t))
  induction b,hab using Nat.le_induction with
  | base => exact he
  | succ i _ ih => exact ih ((step v i).trans ((congrArg _ he).trans (step w i).symm))

private theorem limit (hs : IsDiagonalLift Ch f aF.nonempty p U s)
    (pair : Z → H → V)
    (hp : ∀ z w a, π a (pair z w) = LocalizedModule.mk
      (((1 : R) ⊗ₜ[A] ((Q a).mkQ z)) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w.val a)) 1)
    (ρ : R →+* W) (hr : ∀ b : P[nn], ρ (toSp p nn b) = algebraMap T W (rmMk _ m (ε b))) (hs' : ρ s = 1)
    (F : Z →ₛₗ[algebraMap S (Sm m)] T) (G : H →+ W)
    (k l : ℕ) (hF : ∀ b, F (U.coeff b) = k • rmMk _ m (U.data.ε b))
    (hG : ∀ b : P[n], G (j (algebraMap B E (toSp p _ b))) =
      l • algebraMap T W (rmMk _ m (aug Ch (ofHom f) aF.nonempty b))) :
    ∃ Φ : V →+ W, (∀ c x, Φ (c • x) = ρ c * Φ x) ∧
      (∀ a x, π a x = 0 → (Φ x).val a = 0) ∧
      ∀ x y, Φ (pair x (j y)) = algebraMap T W (F x) * G (j y) := by
  choose L hL hval using level Ch f aF p m U s pair hp ρ hr hs' F G k l hF hG
  let g (a) := (L a).comp (π a).toAddMonoidHom
  have hg (a) (c : R) (x : V) : g a (c • x) = (ev a) (ρ c) * g a x :=
    (congrArg (L a) ((π a).map_smul c x)).trans (hL a c _)
  let B₀ : Submodule R V :=
    { carrier := {x | ∃ w : W, ∀ a, g a x = (ev a) w}
      zero_mem' := ⟨0,fun a ↦ (map_zero _).trans (map_zero _).symm⟩
      add_mem' := by
        rintro x y ⟨w,hw⟩ ⟨v,hv⟩
        exact ⟨w+v,fun a ↦ by rw [map_add,hw,hv,map_add]⟩
      smul_mem' := by
        rintro c x ⟨w,hw⟩
        exact ⟨ρ c*w,fun a ↦ by rw [hg,hw,map_mul]⟩ }
  have hB (x : U.data.mixedSpan) (y : E) : pair (U.data.toCompleted x) (j y) ∈ B₀ :=
    ⟨_,fun a ↦ hval a _ y⟩
  have hrep (b : ℕ) (x : V) : ∃ w : W, ∀ a ≤ b, g a x = (ev a) w := by
    obtain ⟨v,⟨w,hw⟩,hv⟩ := pair_dense Ch f aF p m U s hs pair hp B₀ hB b x
    exact ⟨w,fun a hab ↦ (congrArg (L a)
      (proj_eq Ch f aF p m U s hab hv).symm).trans (hw a)⟩
  obtain ⟨Φ,hΦ⟩ := lift_residues J g hrep
  refine ⟨Φ,fun c x ↦ AdicCompletion.ext_evalₐ fun a ↦ ?_,?_,
    fun x y ↦ AdicCompletion.ext_evalₐ fun a ↦ ?_⟩
  · rw [hΦ,hg,map_mul,hΦ]
  · intro a x hx
    apply eval_zero J
    exact (hΦ a _).trans ((congrArg (L a) hx).trans (map_zero _))
  · exact (hΦ a _).trans (hval a x y)

private theorem ambient_scalar
    (ρ : R →+* W) (hr : ∀ b : P[nn], ρ (toSp p nn b) = algebraMap T W (rmMk _ m (ε b))) (c : S) (x : W) :
    ρ (algebraMap S R c) * x = algebraMap S (Sm m) c • x := by
  let ι : P[nn] →ₐ[S] R := toSp p nn
  have hc : ρ (algebraMap S R c) = algebraMap T W (algebraMap (Sm m) T (algebraMap S (Sm m) c)) := by
    rw [← ι.commutes]
    exact (hr _).trans (congrArg (algebraMap T W) ((congrArg (rmMk _ m)
      ((ε).commutes c)).trans ((rmMk Y.ring m).commutes c)))
  rw [hc, ← Algebra.smul_def, algebraMap_smul]

private theorem unit_value
    (F : Z →ₛₗ[algebraMap S (Sm m)] T) (G : H →+ W)
    (k l : ℕ) (hF : ∀ b, F (U.coeff b) = k • rmMk _ m (U.data.ε b))
    (hG : ∀ b : P[n], G (j (algebraMap B E (toSp p _ b))) =
      l • algebraMap T W (rmMk _ m (aug Ch (ofHom f) aF.nonempty b))) :
    algebraMap T W (F (U.coeff 1)) * G 1 = ((k*l : ℕ) : W) := by
  have h₁ : F (U.coeff 1) = (k : T) := by rw [hF,map_one,map_one,nsmul_eq_mul,mul_one]
  have h₂ : G 1 = (l : W) := by
    have ht := hG 1
    rw [map_one,map_one,map_one,map_one] at ht
    refine ht.trans ?_
    change l • algebraMap T W (rmMk Y.ring m 1) = (l : W)
    rw [map_one,map_one,nsmul_eq_mul,mul_one]
  rw [h₁,h₂,map_natCast,Nat.cast_mul]

/-- Paper: Complete Lemma A.4.2.21, p. 523, proof of (A.4.2.38). Evaluate
the two coefficient factors, balance over the common parameters, then invert
the diagonal lift (which evaluates to one). This is the coefficient map,
before inverse Taylor or passage to exterior powers. -/
public theorem augmentation (hs : IsDiagonalLift Ch f aF.nonempty p U s)
    (pair : Z → H → V)
    (hp : ∀ z w a, π a (pair z w) = LocalizedModule.mk
      (((1 : R) ⊗ₜ[A] ((Q a).mkQ z)) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w.val a)) 1)
    (u : V) (hu : u = pair (U.coeff 1) 1)
    (k : ℕ) (eM : M ⟶ D)
    (he : ∀ (I : Fin 0 ↪o Fin U.vars) (b : A),
      eM.f 0 ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (single I (U.coeff b) : U.complex.X 0)) =
        (m.factorial^k) • ((rmMk _ m (U.data.ε b) • omegaForm m Y U.data.ε I) : (D).X 0)) :
    HasAugmentation m p Y (mixedAugment Ch f aF U) (kernel Ch f aF p m U s) (orbit Ch f aF p m U s u) := by
  obtain ⟨ρ,hρ,hr⟩ := ambient_map Ch f aF p m U s hs
  obtain ⟨F,hF⟩ := chosen_zero Ch Y m U k eM he
  obtain ⟨l,G,hl,hG⟩ := graph_zero Ch p m (ofHom f) aF.nonempty
  obtain ⟨Φ,hΦ,hc,hpair⟩ := limit Ch f aF p m U s hs pair hp ρ hr hρ
    F G (m.factorial^k) (p.val^l) hF hG
  have hsm (c : S) (v : V) : Φ (c • v) = algebraMap S (Sm m) c • Φ v :=
    (hΦ (algebraMap S R c) v).trans (ambient_scalar Ch f aF p m U ρ hr c _)
  let L : V →ₛₗ[algebraMap S (Sm m)] AdicCompletion (Ideal.span {(p.val : Sm m)}) T :=
    { toFun := fun v ↦ transfer p («T» := Sm m) (Φ v)
      map_add' := fun v w ↦ (congrArg (transfer p) (map_add Φ v w)).trans (map_add _ _ _)
      map_smul' := fun c v ↦ (congrArg (transfer p) (hsm c v)).trans (transfer_smul p _ _) }
  refine ⟨k,l,L,hl,fun a v hv ↦ transfer_zero p (Φ v) a (hc a v hv),?_⟩
  have hunit : Φ u = ((m.factorial^k * p.val^l : ℕ) : W) := by
    have hj : (j (1 : E) : H) = 1 := map_one _
    refine (congrArg Φ (hu.trans (congrArg (pair (U.coeff 1)) hj.symm))).trans
      ((hpair (U.coeff 1) 1).trans ?_)
    exact (congrArg (fun t ↦ algebraMap T W (F (U.coeff 1)) * (show W from G t)) hj).trans
      (unit_value Ch f aF p m U F G _ _ hF hG)
  intro b
  let t := m.factorial^k * p.val^l
  have hv : Φ (orbit Ch f aF p m U s u b) = t • algebraMap T W (rmMk _ m (ε b)) := by
    refine (hΦ (toSp p nn b) u).trans ?_
    rw [hr,hunit,mul_comm,nsmul_eq_mul]
  exact (congrArg (transfer p («T» := Sm m)) hv).trans
    ((map_nsmul _ _ _).trans (congrArg (t • ·) (transfer_of p («R» := T) («T» := Sm m) _)))
end
end Masullo.ADI.AffineDiagram.MixedProof
