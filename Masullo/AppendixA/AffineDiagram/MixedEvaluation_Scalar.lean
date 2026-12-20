module

public import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Prime
import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Scalar_Imports

/-! Complete, Lemma A.4.2.21, pp. 523–524.

Evaluate both coefficient modules on rectangular quotients. Clearing
denominators on polynomial representatives proves compatibility with multiplication
by the two polynomial rings.
-/

noncomputable section
namespace Masullo.ADI.AffineDiagram.MixedProof
open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "Pₚ[" p "," n "]" => MvPolynomial (Fin n) (Sp p)

section
variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y) (aF : Situation Y) (p : Nat.Primes) (m : ℕ)
variable (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f aF.nonempty p U)
local notation "R" => Pmix Ch f aF.nonempty p U
local notation "A" => P[U.vars]
local notation "B" => MvPolynomial (Fin (vars Ch (ofHom f) aF.nonempty)) (Sp p)
local notation "nn" => vars Ch (ofHom f) aF.nonempty + U.data.arity

local notation "ε" => mixedAugment Ch f aF U
local notation "n" => vars Ch (ofHom f) aF.nonempty
local notation "T" => Rm Y.ring m
local notation "J" => Ideal.span {(p.val : T)}
local notation "W" => AdicCompletion J T

private theorem mixed_poly (b : P[nn]) :
    mixAug Ch f aF.nonempty p U (toSp p nn b) = (1 : Sp p) ⊗ₜ[S] ε b := by
  let ρ : Pₚ[p,nn] →ₐ[Sp p] Sp p ⊗[S] Y.ring := mixAug Ch f aF.nonempty p U
  have he : (ρ.restrictScalars S).comp (toSp p nn) =
      (Algebra.TensorProduct.includeRight («R» := S) («A» := Sp p)
        («B» := Y.ring)).comp ε := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, toSp, MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_X,AlgHom.comp_apply,mixedAugment,MvPolynomial.aeval_X]
    change MvPolynomial.aeval (Fin.append (fun j ↦ augAt Ch p (ofHom f) aF.nonempty (MvPolynomial.X j))
      (fun i ↦ (1 : Sp p) ⊗ₜ[S] U.data.ε (MvPolynomial.X (U.auxiliary i).val))) (MvPolynomial.X j) =
        (1 : Sp p) ⊗ₜ[S] _
    erw [MvPolynomial.aeval_X]
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · erw [Fin.append_left,Fin.append_left]
      exact MvPolynomial.aeval_X _ _
    · erw [Fin.append_right,Fin.append_right]
  exact AlgHom.congr_fun he b

public theorem ambient_map (hs : IsDiagonalLift Ch f aF.nonempty p U s) :
    ∃ ρ : R →+* W, ρ s = 1 ∧ ∀ b : P[nn],
      ρ (toSp p nn b) = algebraMap T W (rmMk _ m (ε b)) := by
  obtain ⟨F⟩ := lift_sp p T
  let G := (IsScalarTower.toAlgHom S T W).comp (rmMk Y.ring m)
  let L := Algebra.TensorProduct.lift F G (fun _ _ ↦ Commute.all _ _)
  refine ⟨L.toRingHom.comp (mixAug Ch f aF.nonempty p U).toRingHom, ?_, ?_⟩
  · change L (mixAug Ch f aF.nonempty p U s) = 1
    rw [hs.1, map_one]
  · intro b
    change L (mixAug Ch f aF.nonempty p U (toSp p nn b)) = _
    rw [mixed_poly, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl

private theorem ambient_graph (ρ : R →+* W) (hr : ∀ b : P[nn],
      ρ (toSp p nn b) = algebraMap T W (rmMk _ m (ε b))) (b : P[n]) :
    ρ (algebraMap B R (toSp p n b)) = algebraMap T W (rmMk _ m (aug Ch (ofHom f) aF.nonempty b)) := by
  let v : Fin n → Fin nn := Fin.castAdd U.data.arity
  have he : (ε).comp (MvPolynomial.rename v) = aug Ch (ofHom f) aF.nonempty := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, mixedAugment, MvPolynomial.aeval_X]
    exact Fin.append_left _ _ j
  have h : algebraMap B R (toSp p n b) = toSp p nn (MvPolynomial.rename v b) :=
    (MvPolynomial.map_rename _ _ _).symm
  rw [h,hr, ← AlgHom.comp_apply ε, he]
  rfl
end
section
variable {W H B P : Type} [CommRing W] [CommRing H] [CommRing B] [CommRing P]
  [Module.IsTorsionFree ℤ W]

private theorem quotient_kills {E H T : Type} [CommRing E] [Algebra S E] [CommRing H]
    [CommRing T] (p : Nat.Primes) (m a : ℕ) (inc : E →+* H)
    (hh : inc (algebraMap S E (h^m)) = 0) (L : H →+ T) (hz : (p.val : T)^a = 0)
    (x : E) (hx : x ∈ rectIdeal p E a m) : L (inc x) = 0 := by
  have ht : x ∈ rectIdeal p E a m • (⊤ : Ideal E) := by
    rw [smul_eq_mul, Ideal.mul_top]
    exact hx
  obtain ⟨y,z,rfl⟩ := rect_split m p a x ht
  rw [map_add,smul_eq_mul,map_mul,hh,zero_mul,add_zero,map_nsmul,map_nsmul,
    nsmul_eq_mul,Nat.cast_pow,hz,zero_mul]

private theorem mul_clear (ρ : B →+* W) (j : B →+* H) (i : P →+* B) (L : H →+ W) (k : ℕ)
    (hl : ∀ b : P, L (j (i b)) = k • ρ (i b))
    (c : B) (x : H) (hc : ∃ (l : ℤ) (b : P), l ≠ 0 ∧ l • c = i b)
    (hx : ∃ (l : ℤ) (b : P), l ≠ 0 ∧ l • x = j (i b)) :
    L (j c * x) = ρ c * L x := by
  obtain ⟨l,b,h₁,hb⟩ := hc
  obtain ⟨u,d,h₂,hd⟩ := hx
  have hj : l • j c = j (i b) := (map_zsmul j _ _).symm.trans (congrArg j hb)
  have hr : l • ρ c = ρ (i b) := (map_zsmul ρ _ _).symm.trans (congrArg ρ hb)
  apply smul_right_injective W (mul_ne_zero h₁ h₂)
  dsimp only
  have h (a b : W) : (l*u) • (a*b) = (l • a) * (u • b) := by
    rw [mul_smul,smul_mul_assoc, mul_smul_comm]
  rw [h,hr,← map_zsmul L u x,hd,hl, mul_smul,← map_zsmul, ← map_zsmul,
    ← mul_smul_comm u, ← smul_mul_assoc l, hj,hd,← map_mul,← map_mul,hl,map_mul,map_mul,
    mul_smul_comm]
end

section
variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y) (aF : Situation Y) (p : Nat.Primes) (m : ℕ)
variable (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f aF.nonempty p U)
local notation "R" => Pmix Ch f aF.nonempty p U
local notation "A" => P[U.vars]
local notation "Q" a => (rectIdeal p A a m) • (⊤ : Submodule A U.data.completedModule)
local notation "nn" => vars Ch (ofHom f) aF.nonempty + U.data.arity

local notation "ε" => mixedAugment Ch f aF U
local notation "T" => Rm Y.ring m
local notation "J" => Ideal.span {(p.val : T)}
local notation "W" => AdicCompletion J T
local notation "ev" a:arg => AdicCompletion.evalₐ J a

local notation "Z" => U.data.completedModule
local notation "j" => AlgHom.comp (rmMk Y.ring m) U.data.ε

private theorem chosen_mul [Module.IsTorsionFree ℤ T]
    (L : Z →ₛₗ[algebraMap S (Sm m)] T) (k : ℕ)
    (hL : ∀ b, L (U.coeff b) = k • j b)
    (b : A) (x : U.data.mixedSpan) :
    L (b • U.data.toCompleted x) = j b * L (U.data.toCompleted x) := by
  have hh (z : Z) : L (algebraMap S A h ^ m • z) = 0 := by
    rw [← map_pow, algebraMap_smul, map_smulₛₗ,vanish_h]
  obtain ⟨l,c,hl,y,he⟩ := chosen_clear U.data x m
  have hx : l • U.data.toCompleted x = U.coeff c + algebraMap S A h ^ m • U.data.toCompleted y := by
    rw [← map_zsmul,he,map_add, map_smul _ (_ ^ m)]
    rfl
  have hb : b • U.coeff c = U.coeff (b*c) := by
    rw [PolynomialPresentation.coeff,PolynomialPresentation.coeff,← map_smul,mul_smul]
  apply smul_right_injective T hl
  dsimp only
  rw [← map_zsmul,smul_comm l, hx,smul_add,hb,smul_comm b (_ ^ m),map_add,hh,add_zero,
    ← mul_smul_comm l,← map_zsmul,hx,map_add,hh,add_zero,hL,hL,map_mul,mul_smul_comm]

public theorem chosen_level [Module.IsTorsionFree ℤ T] (ρ : R →+* W) (hr : ∀ b : P[nn],
      ρ (toSp p nn b) = algebraMap T W (rmMk _ m (ε b)))
    (L : Z →ₛₗ[algebraMap S (Sm m)] T) (k : ℕ)
    (hL : ∀ b, L (U.coeff b) = k • j b) (a : ℕ) :
    ∃ F : Z ⧸ (Q a) →+ T ⧸ J ^ a,
      (∀ x, F ((Q a).mkQ x) = Ideal.Quotient.mk _ (L x)) ∧
      ∀ c x, F (c • x) = (ev a) (ρ (algebraMap A R c)) * F x := by
  let q := Ideal.Quotient.mk (J^a)
  let G := q.toAddMonoidHom.comp L.toAddMonoidHom
  have hz : (p.val : T ⧸ J^a)^a = 0 := by
    rw [← map_natCast q,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.subset_span rfl) _)
  have hk : (Q a).toAddSubgroup ≤ G.ker := by
    intro x hx
    obtain ⟨y,z,rfl⟩ := rect_split m p a x hx
    change q (L (_ + _)) = 0
    rw [map_add,map_nsmul,algebraMap_smul,map_smulₛₗ,vanish_h,add_zero,
      map_nsmul,nsmul_eq_mul,Nat.cast_pow,hz,zero_mul]
  let F : Z ⧸ (Q a) →+ T ⧸ J ^ a := QuotientAddGroup.lift _ G hk
  have hF (x : Z) : F ((Q a).mkQ x) = q (L x) := rfl
  refine ⟨F,hF,fun c x ↦ ?_⟩
  obtain ⟨v,rfl⟩ := (Q a).mkQ_surjective x
  obtain ⟨u,hu⟩ := chosen_dense U.data p m a v
  have hv : (Q a).mkQ v = (Q a).mkQ (U.data.toCompleted u) :=
    sub_eq_zero.mp ((map_sub (Q a).mkQ _ _).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hu))
  have he : (ε).comp (MvPolynomial.rename (mixDir Ch f aF.nonempty U)) = U.data.ε := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.rename_X]
    exact mix_aug_dir Ch f aF.nonempty U i
  have hc : (ev a) (ρ (algebraMap A R c)) = q (j c) := by
    rw [first_block Ch f aF p U,hr,← AlgHom.comp_apply ε, he]
    exact AdicCompletion.evalₐ_of _ _ _
  rw [hv,← map_smul,hF,hF,hc,chosen_mul Ch m U L k hL,map_mul]
end
section
variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y) (aF : Situation Y) (p : Nat.Primes) (m : ℕ)
variable (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f aF.nonempty p U)
local notation "R" => Pmix Ch f aF.nonempty p U
local notation "B" => MvPolynomial (Fin (vars Ch (ofHom f) aF.nonempty)) (Sp p)
local notation "E" => envelopeAlg p (idealAt Ch p (ofHom f) aF.nonempty)
local notation "H" => envelopeHPrec p (idealAt Ch p (ofHom f) aF.nonempty) m
local notation "nn" => vars Ch (ofHom f) aF.nonempty + U.data.arity

local notation "ε" => mixedAugment Ch f aF U
local notation "n" => vars Ch (ofHom f) aF.nonempty
local notation "T" => Rm Y.ring m
local notation "J" => Ideal.span {(p.val : T)}
local notation "W" => AdicCompletion J T
local notation "ev" a:arg => AdicCompletion.evalₐ J a

local notation "j" => System.of (rectSystem p E m)
local notation "q" a:arg => Ideal.Quotient.mk (rectIdeal p E a m)

public theorem graph_level [Module.IsTorsionFree ℤ W] (ρ : R →+* W) (hr : ∀ b : P[nn],
      ρ (toSp p nn b) = algebraMap T W (rmMk _ m (ε b)))
    (L : H →+ W) (k : ℕ) (hL : ∀ b : P[n], L (j (algebraMap B E (toSp p _ b))) =
        k • algebraMap T W (rmMk _ m (aug Ch (ofHom f) aF.nonempty b))) (a : ℕ) :
    ∃ F : E ⧸ rectIdeal p E a m →+ T ⧸ J ^ a,
      (∀ x, F ((q a) x) = (ev a) (L (j x))) ∧
      ∀ (c : B) (x : E ⧸ rectIdeal p E a m), F (c • x) = (ev a) (ρ (algebraMap B R c)) * F x := by
  let inc : E →+* H := j
  let g := (ev a).toRingHom.toAddMonoidHom.comp (L.comp inc.toAddMonoidHom)
  have hh : inc (algebraMap S E (h^m)) = 0 := by
    refine Subtype.ext (funext fun t ↦ ?_)
    change Ideal.Quotient.mk (rectIdeal p E t m) (algebraMap S E (h ^ m)) = 0
    rw [map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hk : (rectIdeal p E a m).toAddSubgroup ≤ g.ker := by
    intro x hx
    have hz : (p.val : T ⧸ J^a)^a = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (J^a)),← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.subset_span rfl) _)
    exact quotient_kills p m a inc hh ((ev a).toRingHom.toAddMonoidHom.comp L) hz x hx
  let F : E ⧸ rectIdeal p E a m →+ T ⧸ J ^ a :=
    QuotientAddGroup.lift _ g hk
  have hF (x : E) : F ((q a) x) = (ev a) (L (inc x)) := rfl
  refine ⟨F,hF,fun c x ↦ ?_⟩
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hc : L (inc (c • w)) = ρ (algebraMap B R c) * L (inc w) := by
    rw [Algebra.smul_def,inc.map_mul]
    refine mul_clear (ρ.comp (algebraMap B R)) (inc.comp (algebraMap B E))
      (toSp p n).toRingHom L k (fun b ↦ ?_) c (inc w) (clear_base p c)
      (clear_envelope p m (idealAt Ch p (ofHom f) aF.nonempty) w)
    exact (hL b).trans (congrArg (k • ·) (ambient_graph Ch f aF p m U ρ hr b).symm)
  have he : c • (q a) w = (q a) (c • w) := (Submodule.Quotient.mk_smul (rectIdeal p E a m) c w).symm
  rw [he,hF,hF,hc,map_mul]
end
end Masullo.ADI.AffineDiagram.MixedProof
