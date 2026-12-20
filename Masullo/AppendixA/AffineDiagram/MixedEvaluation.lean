module

public import Masullo.AppendixA.AffineDiagram.MixedModule
import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Imports

/-! Complete, Appendix A.

ADI v1, §4.1.2, pp. 43–44 (proof of Proposition 4.1.10, displays (4.1.21)–(4.1.26)) and
§4.2.2, p. 53 (Lemma 4.2.19, `lem:affcomp-mixed`, displays (4.2.38)–(4.2.40), TeX lines
3413–3493), continued from `Sec4o`: the Jackson operators on the mixed module (twisted product rule
on the localized balanced tensor), the complex `J^N_{p,m} = J^•(N/hᵐN)`, the maps of complexes
induced by `a : M → N` and `b : E → N`, the divided Newton coefficients (4.1.25), the Newton
homotopy of (4.1.26), and Lemma 4.2.19 (`mixed`).

See the header of `Sec4o` for the two whole-file deviations (rectangular levels; the Newton
homotopy exposed through its structural property `IsNewton`). -/

noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

public section

/-! ### The complex `J^N_{p,m}` and the maps `a`, `b` of (4.1.21) -/

section Complex

variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y)

section LimitOperators

private theorem sw341_00_localized_tensor_annihilated
    {A R M E : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module A M] [AddCommGroup E] [Module R E]
    (c : A) (s : R) (hc : ∀ x : M, c • x = 0)
    (x : LocalizedModule (Submonoid.powers s) ((R ⊗[A] M) ⊗[R] E)) :
    algebraMap A R c • x = 0 := by
  let r := algebraMap A R c
  have hM (z : R ⊗[A] M) : r • z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul b z =>
      rw [TensorProduct.smul_tmul', algebraMap_smul R, TensorProduct.smul_tmul, hc,
        TensorProduct.tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, zero_add]
  have hT (z : (R ⊗[A] M) ⊗[R] E) : r • z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul u v => rw [TensorProduct.smul_tmul', hM, TensorProduct.zero_tmul]
    | add x y hx hy => rw [smul_add, hx, hy, zero_add]
  refine LocalizedModule.induction_on (fun z t ↦ ?_) x
  rw [LocalizedModule.smul'_mk, hT, LocalizedModule.zero_mk]

private theorem sw341_00_level_annihilated (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (a : ℕ) (c : S)
    (hc : algebraMap S P[U.vars] c ∈ rectIdeal p P[U.vars] a m)
    (x : mixLevel Ch f hy p m U s a) :
    algebraMap S (Pmix Ch f hy p U) c • x = 0 := by
  let R := Pmix Ch f hy p U
  let Q := (rectIdeal p P[U.vars] a m) • (⊤ : Submodule P[U.vars] U.data.completedModule)
  have hQ (z : U.data.completedModule ⧸ Q) : algebraMap S P[U.vars] c • z = 0 := by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective Q z
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hc Submodule.mem_top
  have hmap : algebraMap P[U.vars] R (algebraMap S P[U.vars] c) = algebraMap S R c :=
    (MvPolynomial.aeval (R := S) fun j ↦
      (MvPolynomial.X (mixDir Ch f hy U j) : R)).commutes c
  have hann := sw341_00_localized_tensor_annihilated
    (E := mixE Ch f hy p m U a) (algebraMap S P[U.vars] c) s hQ x
  exact hmap ▸ hann

private theorem sw341_00_addHom_ext_tmul {R M N W : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup W]
    (f g : M ⊗[R] N →+ W) (hfg : ∀ x y, f (x ⊗ₜ[R] y) = g (x ⊗ₜ[R] y)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul x y => exact hfg x y
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem sw341_00_localized_tensor_ext {A B R M E W : Type*}
    [CommRing A] [CommRing B] [CommRing R] [Algebra A R] [Algebra B R]
    [AddCommGroup M] [Module A M] [AddCommGroup E] [Module B E] [AddCommGroup W]
    (s : R)
    (f g : LocalizedModule (Submonoid.powers s) ((R ⊗[A] M) ⊗[R] (R ⊗[B] E)) →+ W)
    (hfg : ∀ (c : R) (z : M) (w : E) (j : ℕ),
      let t := ((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w)
      f (LocalizedModule.mk (c • t) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s)) =
        g (LocalizedModule.mk (c • t) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s))) : f = g := by
  apply AddMonoidHom.ext
  refine LocalizedModule.induction_on (fun x u ↦ ?_)
  obtain ⟨j, hj⟩ := u.property
  have hu : u = (⟨s ^ j, j, rfl⟩ : Submonoid.powers s) := Subtype.ext hj.symm
  subst u
  let inc : ((R ⊗[A] M) ⊗[R] (R ⊗[B] E)) →+ _ :=
    { toFun := fun x ↦ LocalizedModule.mk x (⟨s ^ j, j, rfl⟩ : Submonoid.powers s)
      map_zero' := LocalizedModule.zero_mk _
      map_add' := fun x y ↦ by
        rw [LocalizedModule.mk_add_mk, ← smul_add, LocalizedModule.mk_cancel_common_left] }
  suffices f.comp inc = g.comp inc from DFunLike.congr_fun this x
  apply sw341_00_addHom_ext_tmul
  intro v w
  suffices (f.comp inc).comp (((TensorProduct.mk R _ _).flip w).toAddMonoidHom) =
      (g.comp inc).comp (((TensorProduct.mk R _ _).flip w).toAddMonoidHom) from
    DFunLike.congr_fun this v
  apply sw341_00_addHom_ext_tmul
  intro b z
  suffices (f.comp inc).comp ((TensorProduct.mk R _ _ (b ⊗ₜ[A] z)).toAddMonoidHom) =
      (g.comp inc).comp ((TensorProduct.mk R _ _ (b ⊗ₜ[A] z)).toAddMonoidHom) from
    DFunLike.congr_fun this w
  apply sw341_00_addHom_ext_tmul
  intro c y
  have hmul : (b ⊗ₜ[A] z) ⊗ₜ[R] (c ⊗ₜ[B] y) =
      (b * c) • (((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] y)) := by
    rw [← TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  exact (congrArg (f.comp inc) hmul).trans ((hfg (b * c) z y j).trans (congrArg (g.comp inc) hmul).symm)

private theorem sw341_00_cleared_smul {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
    (s sc xi r c : R) (j : ℕ) (δ : R → R) (t dt : T)
    (hδ : δ (r * c) = r * δ c)
    (F : LocalizedModule (Submonoid.powers s) T →+ LocalizedModule (Submonoid.powers s) T)
    (hcancel : Function.Injective fun x : LocalizedModule (Submonoid.powers s) T ↦ (sc ^ j * s ^ j) • x)
    (hF : ∀ b, (sc ^ j * s ^ j) •
        F (LocalizedModule.mk (b • t) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s)) =
      LocalizedModule.mk (s ^ j • (δ b • (t + xi • dt) + b • dt) -
        δ (s ^ j) • b • t) 1) :
    F (r • LocalizedModule.mk (c • t) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s)) =
      r • F (LocalizedModule.mk (c • t) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s)) := by
  apply hcancel
  dsimp only
  rw [LocalizedModule.smul'_mk, ← mul_smul, hF, smul_comm (sc ^ j * s ^ j), hF,
    LocalizedModule.smul'_mk, hδ]
  congr 1
  simp only [smul_add, smul_sub, ← mul_smul, mul_assoc, mul_comm, mul_left_comm]

private theorem sw341_00_cleared_map {R T U : Type*} [CommRing R] [AddCommGroup T] [Module R T]
    [AddCommGroup U] [Module R U] (s sc xi c : R) (j : ℕ) (δ : R → R) (L : T →ₗ[R] U)
    (t dt : T)
    (F : LocalizedModule (Submonoid.powers s) T →+ LocalizedModule (Submonoid.powers s) T)
    (G : LocalizedModule (Submonoid.powers s) U →+ LocalizedModule (Submonoid.powers s) U)
    (hcancel : Function.Injective fun x : LocalizedModule (Submonoid.powers s) U ↦ (sc ^ j * s ^ j) • x)
    (hF : (sc ^ j * s ^ j) • F (LocalizedModule.mk (c • t) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s)) =
      LocalizedModule.mk (s ^ j • (δ c • (t + xi • dt) + c • dt) - δ (s ^ j) • c • t) 1)
    (hG : (sc ^ j * s ^ j) • G (LocalizedModule.mk (c • L t) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s)) =
      LocalizedModule.mk (s ^ j • (δ c • (L t + xi • L dt) + c • L dt) - δ (s ^ j) • c • L t) 1) :
    (LocalizedModule.map (Submonoid.powers s) L) (F (LocalizedModule.mk (c • t) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s))) =
      G ((LocalizedModule.map (Submonoid.powers s) L) (LocalizedModule.mk (c • t) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s))) := by
  let ℓ := (LocalizedModule.map (Submonoid.powers s) L).restrictScalars R
  apply hcancel
  change _ • ℓ _ = _ • G (ℓ _)
  rw [← ℓ.map_smul, hF]
  change LocalizedModule.map _ L (LocalizedModule.mk _ 1) = _ • G (LocalizedModule.map _ L _)
  rw [LocalizedModule.map_mk, LocalizedModule.map_mk, map_smul, hG]
  simp only [map_sub, map_add, map_smul]

private theorem sw341_00_scaled_denominator_injective {R T : Type*} [CommRing R]
    [AddCommGroup T] [Module R T] (s q r d : R) (m j : ℕ)
    (hd : d = s + q * r) (hq : ∀ x : LocalizedModule (Submonoid.powers s) T, q ^ m • x = 0) :
    Function.Injective fun x : LocalizedModule (Submonoid.powers s) T ↦ (d ^ j * s ^ j) • x := by
  let V := LocalizedModule (Submonoid.powers s) T
  let ρ := algebraMap R (Module.End R V)
  have hs : IsUnit (ρ s) :=
    IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (Submonoid.powers s) T)
      (⟨s, 1, pow_one s⟩ : Submonoid.powers s)
  have hn : IsNilpotent (ρ (q * r)) := by
    refine ⟨m, ?_⟩
    rw [← map_pow, mul_pow]
    exact LinearMap.ext fun x ↦ (mul_smul (q ^ m) (r ^ m) x).trans (hq _)
  have hd' : IsUnit (ρ d) := by
    rw [hd, map_add]
    exact hn.isUnit_add_left_of_commute hs ((Commute.all (q * r) s).map ρ)
  have hunit : IsUnit (ρ (d ^ j * s ^ j)) := by
    rw [map_mul, map_pow, map_pow]
    exact (hd'.pow j).mul (hs.pow j)
  exact ((Module.End.isUnit_iff _).mp hunit).injective

end LimitOperators

section
variable {A B R M E W : Type*} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A R] [Algebra B R] [AddCommGroup M] [Module A M]
    [AddCommGroup E] [Module B E] [AddCommGroup W] [Module R W]

-- Extend a biadditive map over each of the two base changes in turn.
private theorem liftAtoms (b : M →+ E →+ W)
    (hA : ∀ (a : A) z w, b (a • z) w = algebraMap A R a • b z w)
    (hB : ∀ (a : B) z w, b z (a • w) = algebraMap B R a • b z w) :
    ∃ L : ((R ⊗[A] M) ⊗[R] (R ⊗[B] E)) →ₗ[R] W,
      ∀ z w, L (((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w)) = b z w := by
  let : Module B W := Module.compHom W (algebraMap B R)
  let : IsScalarTower B R W := IsScalarTower.of_algebraMap_smul (fun a w ↦ rfl)
  let bL (z : M) : E →ₗ[B] W :=
    { toFun := b z
      map_add' := (b z).map_add
      map_smul' := fun c w ↦ hB c z w }
  let e : (E →ₗ[B] W) ≃ₗ[R] (R ⊗[B] E →ₗ[R] W) := LinearMap.liftBaseChangeEquiv R
  let K : M →+ (R ⊗[B] E →ₗ[R] W) :=
    { toFun := fun z ↦ e (bL z)
      map_zero' := by
        rw [← e.map_zero]
        apply congrArg e
        ext w
        exact congrArg (fun f : E →+ W ↦ f w) (b.map_zero)
      map_add' := by
        intro x y
        rw [← e.map_add]
        apply congrArg e
        ext w
        exact congrArg (fun f : E →+ W ↦ f w) (b.map_add x y) }
  let : Module A (R ⊗[B] E →ₗ[R] W) := Module.compHom _ (algebraMap A R)
  let : IsScalarTower A R (R ⊗[B] E →ₗ[R] W) := IsScalarTower.of_algebraMap_smul (fun a w ↦ rfl)
  let J : M →ₗ[A] (R ⊗[B] E →ₗ[R] W) :=
    { toFun := K
      map_add' := K.map_add
      map_smul' := by
        intro a z
        change e (bL (a • z)) = algebraMap A R a • e (bL z)
        rw [← e.map_smul]
        apply congrArg e
        ext w
        exact hA a z w }
  refine ⟨TensorProduct.lift (J.liftBaseChange R), ?_⟩
  intro z w
  rw [TensorProduct.lift.tmul, LinearMap.liftBaseChange_one_tmul]
  change (bL z).liftBaseChange R ((1 : R) ⊗ₜ[B] w) = _
  exact LinearMap.liftBaseChange_one_tmul R (bL z) w
end

section
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
-- A twisted derivation becomes linear when paired with the identity. The second
-- component of the scalar action records the two terms of the product rule.
private def TwistedPair (V : Type*) := V × V
private instance instTwistedPairAdd : AddCommGroup (TwistedPair V) := inferInstanceAs (AddCommGroup (V × V))
@[instance_reducible] private def twistModule (α : R →+* R) (δ : R →+ R)
    (hδ : ∀ c d, δ (c*d) = δ c * d + α c * δ d) : Module R (TwistedPair V) := by
  letI : SMul R (TwistedPair V) := ⟨fun c v ↦ (c • v.1, δ c • v.1 + α c • v.2)⟩
  exact Module.ofMinimalAxioms
    (fun c v w ↦ by
      apply Prod.ext
      · exact smul_add c v.1 w.1
      · change δ c • (v.1+w.1) + α c • (v.2+w.2) =
          (δ c • v.1 + α c • v.2) + (δ c • w.1 + α c • w.2)
        simp only [smul_add]; abel)
    (fun c d v ↦ by
      apply Prod.ext
      · exact add_smul c d v.1
      · change δ (c+d) • v.1 + α (c+d) • v.2 =
          (δ c • v.1 + α c • v.2) + (δ d • v.1 + α d • v.2)
        simp only [map_add, add_smul]; abel)
    (fun c d v ↦ by
      apply Prod.ext
      · exact mul_smul c d v.1
      · change δ (c*d) • v.1 + α (c*d) • v.2 =
          δ c • (d • v.1) + α c • (δ d • v.1 + α d • v.2)
        rw [hδ, map_mul, add_smul, smul_add]; simp only [mul_smul]; abel)
    (fun v ↦ by
      apply Prod.ext
      · exact one_smul R v.1
      · change δ 1 • v.1 + α 1 • v.2 = v.2
        have h := hδ 1 1
        simp only [mul_one, map_one, one_mul] at h
        have hz : δ 1 = 0 := (add_eq_left.mp h.symm)
        rw [hz, map_one, zero_smul, one_smul, zero_add])

private theorem twistUnits (s : R) (α : R →+* R) (δ : R →+ R)
    (hδ : ∀ c d, δ (c*d) = δ c * d + α c * δ d)
    (hs : IsUnit (algebraMap R (Module.End R V) s))
    (hunit : IsUnit (algebraMap R (Module.End R V) (α s))) :
    letI : Module R (TwistedPair V) := twistModule α δ hδ
    ∀ r : Submonoid.powers s, IsUnit (algebraMap R (Module.End R (TwistedPair V)) r) := by
  let : Module R (TwistedPair V) := twistModule α δ hδ
  have hbij : Function.Bijective (fun x : TwistedPair V ↦ s • x) := by
    obtain ⟨hsI, hsS⟩ := (Module.End.isUnit_iff _).mp hs
    obtain ⟨haI, haS⟩ := (Module.End.isUnit_iff _).mp hunit
    constructor
    · intro v w he
      have eq1 : s • v.1 = s • w.1 := congrArg Prod.fst he
      have eq2 : δ s • v.1 + α s • v.2 = δ s • w.1 + α s • w.2 := congrArg Prod.snd he
      have hv := hsI eq1
      have h := congrArg (fun u : V ↦ δ s • u + α s • w.2) hv
      exact Prod.ext hv (haI (add_left_cancel (eq2.trans h.symm)))
    · intro v
      obtain ⟨a, ha⟩ := hsS v.1
      obtain ⟨b, hb⟩ := haS (v.2 - δ s • a)
      refine ⟨(a,b), Prod.ext ha ?_⟩
      change δ s • a + α s • b = v.2
      change α s • b = _ at hb
      rw [hb]; abel
  have hunits (r : Submonoid.powers s) : IsUnit (algebraMap R (Module.End R (TwistedPair V)) r) := by
    obtain ⟨j, hj⟩ := r.property
    rw [← hj, map_pow]
    exact ((Module.End.isUnit_iff (algebraMap R (Module.End R (TwistedPair V)) s)).mpr hbij).pow j

  exact hunits

-- Eliminate the first component after clearing the denominator in the pair.
private theorem twistClear (s xi c : R) (j : ℕ) (α : R →+* R) (δ : R →+ R)
    (hα : ∀ c, α c = c + xi * δ c) (t dt y dy : V)
    (h₁ : c • t = s ^ j • y)
    (h₂ : δ c • t + α c • dt = δ (s ^ j) • y + α (s ^ j) • dy) :
    (α s ^ j * s ^ j) • dy =
      s ^ j • (δ c • (t + xi • dt) + c • dt) - δ (s ^ j) • c • t := by
  have h₃ : α (s ^ j) • dy = δ c • t + α c • dt - δ (s ^ j) • y := by
    rw [h₂, add_sub_cancel_left]
  rw [← map_pow, mul_comm, mul_smul, h₃, smul_sub, ← smul_comm (δ (s ^ j)) (s ^ j), ← h₁, hα c]
  module

private theorem twistLocalize {T : Type*} [AddCommGroup T] [Module R T]
    (s xi : R) (α : R →+* R) (δ : R →+ R)
    (hα : ∀ c, α c = c + xi * δ c)
    (hδ : ∀ c d, δ (c*d) = δ c * d + α c * δ d)
    (hunit : IsUnit (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers s) T)) (α s))) :
    let V := LocalizedModule (Submonoid.powers s) T
    let inc := LocalizedModule.mkLinearMap (Submonoid.powers s) T
    letI : Module R (TwistedPair V) := twistModule α δ hδ
    ∀ L : T →ₗ[R] TwistedPair V, ∃ D : V →+ V,
      ∀ t dt : T, L t = (inc t, inc dt) → ∀ (c : R) (j : ℕ),
        (α s ^ j * s ^ j) • D (LocalizedModule.mk (c • t) ⟨s ^ j, j, rfl⟩) =
          inc (s ^ j • (δ c • (t + xi • dt) + c • dt) - δ (s ^ j) • c • t) := by
  intro V inc L
  let : Module R (TwistedPair V) := twistModule α δ hδ
  have hs : IsUnit (algebraMap R (Module.End R V) s) :=
    IsLocalizedModule.map_units inc (⟨s, 1, pow_one s⟩ : Submonoid.powers s)
  let hunits := twistUnits s α δ hδ hs hunit
  let F := LocalizedModule.lift (Submonoid.powers s) L hunits
  let proj : TwistedPair V →+ V := { toFun := fun v ↦ v.2, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let D : V →+ V := proj.comp F.toAddMonoidHom
  refine ⟨D, ?_⟩
  intro t dt hL c j
  let u : Submonoid.powers s := ⟨s ^ j, j, rfl⟩
  let v := LocalizedModule.mk (c • t) u
  have hv : s ^ j • v = inc (c • t) := by
    have h := LocalizedModule.mk_cancel_common_left u 1 (c • t)
    rw [mul_one] at h
    exact (LocalizedModule.smul'_mk (s ^ j) (c • t) u).trans h

  have hg : F (inc (c • t)) = c • L t :=
    (LocalizedModule.lift_mk_one (Submonoid.powers s) L hunits _).trans (L.map_smul _ _)
  have hf : c • (show TwistedPair V from (inc t, inc dt)) = (s ^ j) • F v :=
    (congrArg (fun y : TwistedPair V ↦ c • y) hL.symm).trans
      (hg.symm.trans ((congrArg F hv.symm).trans (F.map_smul _ _)))
  have hf1 : c • inc t = s ^ j • (F v).1 := congrArg Prod.fst hf
  have hf2 : δ c • inc t + α c • inc dt =
      δ (s ^ j) • (F v).1 + α (s ^ j) • (F v).2 := congrArg Prod.snd hf
  simp only [map_sub, map_smul, map_add]
  exact twistClear s xi c j α δ hα (inc t) (inc dt) (F v).1 (F v).2 hf1 hf2
end

section
variable {A B R M E : Type*} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A R] [Algebra B R] [AddCommGroup M] [Module A M]
    [AddCommGroup E] [Module B E]

-- Pair a pure tensor with its Jackson derivative. Additivity in each
-- factor is independent of the scalar rules used in the next step.
private def twistAtoms (s xi : R) (Dm : M →+ M) (De : E →+ E) :
    M →+ E →+ TwistedPair (LocalizedModule (Submonoid.powers s)
      ((R ⊗[A] M) ⊗[R] (R ⊗[B] E))) := by
  let T := (R ⊗[A] M) ⊗[R] (R ⊗[B] E)
  let V := LocalizedModule (Submonoid.powers s) T
  let inc := LocalizedModule.mkLinearMap (Submonoid.powers s) T
  let t (z : M) (w : E) : T := ((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w)
  let dt z w := t (Dm z) w + xi • t (Dm z) (De w) + t z (De w)
  exact
    { toFun := fun z ↦
        { toFun := fun w ↦ (inc (t z w), inc (dt z w))
          map_zero' := by
            change (inc (t z 0), inc (dt z 0)) = ((0 : V), (0 : V))
            simp only [dt, t, map_zero, TensorProduct.tmul_zero, smul_zero, add_zero]
          map_add' := fun w w' ↦ by
            apply Prod.ext
            · change inc (t z (w+w')) = inc (t z w) + inc (t z w')
              simp only [t, TensorProduct.tmul_add, map_add]
            · change inc (dt z (w+w')) = inc (dt z w) + inc (dt z w')
              simp only [dt, t, map_add, TensorProduct.tmul_add, smul_add]
              abel }
      map_zero' := by
        apply AddMonoidHom.ext
        intro w
        change (inc (t 0 w), inc (dt 0 w)) = ((0 : V), (0 : V))
        simp only [dt, t, map_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul, smul_zero, add_zero]
      map_add' := by
        intro z z'
        apply AddMonoidHom.ext; intro w
        apply Prod.ext
        · change inc (t (z+z') w) = inc (t z w) + inc (t z' w)
          simp only [t, TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]
        · change inc (dt (z+z') w) = inc (dt z w) + inc (dt z' w)
          simp only [dt, t, map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, smul_add]; abel }

-- The two scalar rules give the same triangular action over the mixed ambient.
-- This proves balancing before we apply the universal property of localization.
private theorem liftTwisted (s xi : R) (α : R →+* R) (δ : R →+ R)
    (hα : ∀ c, α c = c + xi * δ c)
    (hδ : ∀ c d, δ (c*d) = δ c * d + α c * δ d)
    (Dm : M →+ M) (De : E →+ E)
    (hA : ∀ (c : A) z, (1 : R) ⊗ₜ[A] Dm (c • z) =
      δ (algebraMap A R c) • ((1 : R) ⊗ₜ[A] z) +
      α (algebraMap A R c) • ((1 : R) ⊗ₜ[A] Dm z))
    (hB : ∀ (c : B) w, (1 : R) ⊗ₜ[B] De (c • w) =
      δ (algebraMap B R c) • ((1 : R) ⊗ₜ[B] w) +
      α (algebraMap B R c) • ((1 : R) ⊗ₜ[B] De w))
    (hunit : IsUnit (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers s)
      ((R ⊗[A] M) ⊗[R] (R ⊗[B] E)))) (α s))) :
    ∃ D : LocalizedModule (Submonoid.powers s) ((R ⊗[A] M) ⊗[R] (R ⊗[B] E)) →+
        LocalizedModule (Submonoid.powers s) ((R ⊗[A] M) ⊗[R] (R ⊗[B] E)),
      ∀ (c : R) (z : M) (w : E) (j : ℕ),
        let t := ((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w)
        let dt := ((1 : R) ⊗ₜ[A] Dm z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w) +
          xi • (((1 : R) ⊗ₜ[A] Dm z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] De w)) +
          ((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] De w)
        (α s ^ j * s ^ j) • D (LocalizedModule.mk (c • t) ⟨s ^ j, j, rfl⟩) =
          LocalizedModule.mk (s ^ j • (δ c • (t + xi • dt) + c • dt) - δ (s ^ j) • c • t) 1 := by
  let T := (R ⊗[A] M) ⊗[R] (R ⊗[B] E)
  let V := LocalizedModule (Submonoid.powers s) T
  let inc := LocalizedModule.mkLinearMap (Submonoid.powers s) T
  let t (z : M) (w : E) : T := ((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w)
  let dt z w := t (Dm z) w + xi • t (Dm z) (De w) + t z (De w)
  let : Module R (TwistedPair V) := twistModule α δ hδ
  let b := twistAtoms (A := A) (B := B) s xi Dm De
  have htl (c : A) (z : M) (w : E) : t (c • z) w = algebraMap A R c • t z w := by
    dsimp only [t]
    rw [← TensorProduct.smul_tmul, ← algebraMap_smul R, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
  have htr (c : B) (z : M) (w : E) : t z (c • w) = algebraMap B R c • t z w := by
    dsimp only [t]
    rw [← TensorProduct.smul_tmul, ← algebraMap_smul R, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  have hdl (c : A) z w : t (Dm (c • z)) w = δ (algebraMap A R c) • t z w + α (algebraMap A R c) • t (Dm z) w := by
    dsimp only [t]; rw [hA, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
  have hdr (c : B) z w : t z (De (c • w)) = δ (algebraMap B R c) • t z w + α (algebraMap B R c) • t z (De w) := by
    dsimp only [t]; rw [hB, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  have hleft (c : A) z w : b (c • z) w = algebraMap A R c • b z w := by
    apply Prod.ext
    · change inc (t (c • z) w) = algebraMap A R c • inc (t z w)
      rw [htl, map_smul]
    · change inc (dt (c • z) w) = δ (algebraMap A R c) • inc (t z w) + α (algebraMap A R c) • inc (dt z w)
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      dsimp only [dt]
      rw [hdl, hdl, htl]
      simp only [hα, add_smul, mul_smul, smul_add]; module
  have hright (c : B) z w : b z (c • w) = algebraMap B R c • b z w := by
    apply Prod.ext
    · change inc (t z (c • w)) = algebraMap B R c • inc (t z w)
      rw [htr, map_smul]
    · change inc (dt z (c • w)) = δ (algebraMap B R c) • inc (t z w) + α (algebraMap B R c) • inc (dt z w)
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      dsimp only [dt]
      rw [hdr, hdr, htr]
      simp only [hα, add_smul, mul_smul, smul_add]; module
  obtain ⟨L, hL⟩ := liftAtoms b hleft hright
  obtain ⟨D, hD⟩ := twistLocalize s xi α δ hα hδ hunit L
  exact ⟨D, fun c z w j ↦ hD (t z w) (dt z w) (hL z w) c j⟩
end

section
private theorem w353_2_mixDir_injective (hy : SpecialNonempty Y)
    (U : FramedPresentation (Ch.chart Y)) : Function.Injective (mixDir Ch f hy U) := by
  classical
  have hdisj {a b : ℕ} (i : Fin a) (j : Fin b) : Fin.castAdd b i ≠ Fin.natAdd a j := by
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  intro i j he
  dsimp only [mixDir] at he
  split at he <;> rename_i hi <;> split at he <;> rename_i hj
  · have h1 := Fin.castAdd_injective _ _ he
    have h2 := (posPres Ch (ofHom f) hy (Fin.last _)).coord.injective
      ((blockEmb Ch (ofHom f) hy (Fin.last _)).injective h1)
    exact hi.choose_spec.symm.trans ((congrArg U.coord h2).trans hj.choose_spec)
  · exact (hdisj _ _ he).elim
  · exact (hdisj _ _ he.symm).elim
  · exact congrArg Subtype.val (U.auxiliary.symm.injective (Fin.natAdd_injective _ _ he))

private theorem mix_scaled_unit {R T : Type*} [CommRing R]
    [AddCommGroup T] [Module R T] (s q r d : R) (m : ℕ)
    (hd : d = s + q * r) (hq : ∀ x : LocalizedModule (Submonoid.powers s) T, q ^ m • x = 0) :
    IsUnit (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers s) T)) d) := by
  let V := LocalizedModule (Submonoid.powers s) T
  let ρ := algebraMap R (Module.End R V)
  have hs : IsUnit (ρ s) :=
    IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (Submonoid.powers s) T)
      (⟨s, 1, pow_one s⟩ : Submonoid.powers s)
  have hn : IsNilpotent (ρ (q * r)) := by
    refine ⟨m, ?_⟩
    rw [← map_pow, mul_pow]
    exact LinearMap.ext fun x ↦ (mul_smul (q ^ m) (r ^ m) x).trans (hq _)
  have hd' : IsUnit (ρ d) := by
    rw [hd, map_add]
    exact hn.isUnit_add_left_of_commute hs ((Commute.all (q * r) s).map ρ)
  exact hd'

end

section LevelScalars

open Masullo.ADII (jacksonPolynomial jacksonShift)
variable (p : Nat.Primes) {n : ℕ}
local notation "B[" n "]" => MvPolynomial (Fin n) (Sp p)

private theorem mix_denoms_le (p : Nat.Primes) : primeToDenoms p ≤ nonZeroDivisors S := by
  intro b hb
  obtain ⟨k, hk, rfl⟩ := (mem_primeToDenoms p b).mp hb
  refine mem_nonZeroDivisors_of_ne_zero fun hzero ↦ ?_
  exact hk (Int.cast_eq_zero.mp hzero ▸ dvd_zero _)

private theorem mix_hX_ne (i : Fin n) :
    algebraMap S B[n] h * MvPolynomial.X i ≠ 0 := by
  have : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors _ (mix_denoms_le p)
  refine mul_ne_zero ?_ (MvPolynomial.X_ne_zero i)
  rw [MvPolynomial.algebraMap_apply, ne_eq, MvPolynomial.C_eq_zero,
    map_eq_zero_iff _ (IsLocalization.injective _ (mix_denoms_le p))]
  simpa only [ADII.h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)

private theorem mix_poly_mul (i : Fin n) (c d : B[n]) :
    polyJackson p i (c*d) = polyJackson p i c * d + scaling p i c * polyJackson p i d := by
  have : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors _ (mix_denoms_le p)
  apply mul_left_cancel₀ (mix_hX_ne p i)
  rw [polyJackson_spec, map_mul, mul_add, ← mul_assoc, polyJackson_spec,
    mul_left_comm, polyJackson_spec]
  ring

private theorem mix_loc_cancel {A : Type*} [CommRing A] [IsDomain A] (M : Submonoid A)
    {a : A} (ha : a ≠ 0) {x y : Localization M}
    (hxy : algebraMap A (Localization M) a * x = algebraMap A (Localization M) a * y) : x = y := by
  by_cases h0 : (0 : A) ∈ M
  · have : Unique (Localization M) := IsLocalization.uniqueOfZeroMem h0
    exact Subsingleton.elim _ _
  · have hM : M ≤ nonZeroDivisors A := fun m hm =>
      mem_nonZeroDivisors_of_ne_zero (fun h => h0 (h ▸ hm))
    have := IsLocalization.isDomain_localization hM
    have hne : algebraMap A (Localization M) a ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective _ hM)).mpr ha
    exact mul_left_cancel₀ hne hxy

private theorem mix_env_smul (I : Ideal B[n]) (i : Fin n) (c : B[n]) (w : envelopeAlg p I) :
    jackson p I i (c • w) = polyJackson p i c • w + scaling p i c • jackson p I i w := by
  have : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors _ (mix_denoms_le p)
  apply Subtype.ext
  apply mix_loc_cancel _ (mix_hX_ne p i)
  have he : locScaling p i (algebraMap B[n] (Localization ((toricAmbient p n).denoms p)) c) =
      algebraMap B[n] _ (scaling p i c) := IsLocalization.map_eq _ _
  simp only [Algebra.smul_def, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  rw [jackson_spec, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_mul, he,
    mul_add, ← mul_assoc, ← map_mul, polyJackson_spec, map_sub, mul_left_comm, jackson_spec]
  ring

private theorem mix_local_smul (i : Fin n) (c : P[n]) (w : Localization (scalarDenoms P[n])) :
    localPartial i (c • w) = jacksonPolynomial i c • w + jacksonShift i c • localPartial i w := by
  obtain ⟨⟨b,s⟩, rfl⟩ := IsLocalization.mk'_surjective (scalarDenoms P[n]) w
  rw [IsLocalization.smul_mk', localPartial_fraction, localPartial_fraction,
    ADII.jacksonPolynomial_mul, IsLocalization.smul_mk', IsLocalization.smul_mk',
    IsLocalization.mk'_eq_mul_mk'_one _ s, IsLocalization.mk'_eq_mul_mk'_one
      (jacksonPolynomial i c * b) s, IsLocalization.mk'_eq_mul_mk'_one (jacksonShift i c * _) s,
    map_add, add_mul]

-- A single approximation at max j k controls the j-th components of both
-- the input and its derivative, by continuity in partialOp_spec.
private theorem mix_partial_smul {R : Type} [CommRing R] [Algebra S R]
    (T : PolynomialPresentation R) (i : Fin T.vars) (c : P[T.vars]) (x : T.data.completedModule) :
    T.partialOp i (c • x) = jacksonPolynomial i c • x + jacksonShift i c • T.partialOp i x := by
  let D := T.partialOp i
  have hspan (d : T.data.mixedSpan) :
      D (c • T.data.toCompleted d) = jacksonPolynomial i c • T.data.toCompleted d +
        jacksonShift i c • D (T.data.toCompleted d) := by
    dsimp only [D]
    rw [← map_smul, (T.partialOp_spec i).1, (T.partialOp_spec i).1,
      ← map_smul, ← map_smul, ← map_add]
    exact congrArg T.data.toCompleted (Subtype.ext (mix_local_smul i c d.val))
  refine Subtype.ext (funext fun j ↦ ?_)
  obtain ⟨k, hk⟩ := (T.partialOp_spec i).2 j
  obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ (x.val (max j k))
  let y := T.data.toCompleted d
  have hxy (l : ℕ) (hl : l ≤ max j k) : x.val l = y.val l := by
    have haux (r : ℕ) (hr : l ≤ r) (he : x.val r = y.val r) : x.val l = y.val l := by
      induction r, hr using Nat.le_induction with
      | base => exact he
      | succ k _ ih =>
        apply ih
        exact (x.property k).symm.trans ((congrArg _ he).trans (y.property k))
    exact haux _ hl hd.symm
  have hD (v w : T.data.completedModule) (he : v.val k = w.val k) :
      (D v).val j = (D w).val j := by
    have hvw : (v - w).val k = 0 := sub_eq_zero.mpr he
    have hzero := hk _ hvw
    rw [map_sub] at hzero
    exact sub_eq_zero.mp hzero
  have he : (c • x).val k = (c • y).val k := congrArg (c • ·) (hxy k (le_max_right _ _))
  refine (hD _ _ he).trans ((congrArg (fun v : T.data.completedModule ↦ v.val j) (hspan d)).trans ?_)
  exact congrArg₂ (· + ·) (congrArg (jacksonPolynomial i c • ·) (hxy j (le_max_left _ _)).symm)
    (congrArg (jacksonShift i c • ·) (hD _ _ (hxy k (le_max_right _ _))).symm)

private theorem mix_compat {K : Type} [CommRing K] {d : ℕ}
    (i : Fin n) (ι : MvPolynomial (Fin d) K →+* B[n])
    (σ : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K)
    (hC : ∀ c, scaling p i (ι (MvPolynomial.C c)) = ι (σ (MvPolynomial.C c)))
    (hX : ∀ j, scaling p i (ι (MvPolynomial.X j)) = ι (σ (MvPolynomial.X j)))
    (c : MvPolynomial (Fin d) K) : scaling p i (ι c) = ι (σ c) := by
  induction c using MvPolynomial.induction_on with
  | C c => exact hC c
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | mul_X a j ha => rw [map_mul, map_mul, ha, hX, map_mul, map_mul]

private theorem mix_zero_rule {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (c : A) (z : M) : (0 : M →+ M) (c • z) = (0 : A) • z + c • (0 : M →+ M) z := by
  rw [zero_smul, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, smul_zero, add_zero]

-- Identify the derivative after renaming variables by cancellation in
-- the polynomial ring, before passing to either rectangular quotient.
private theorem mix_factor {A M : Type} [CommRing A] [Algebra A B[n]]
    [AddCommGroup M] [Module A M] (i : Fin n) (D : M →+ M) (c d σ : A)
    (hσ : scaling p i (algebraMap A B[n] c) = algebraMap A B[n] σ)
    (hd : algebraMap S B[n] h * MvPolynomial.X i * algebraMap A B[n] d =
      algebraMap A B[n] σ - algebraMap A B[n] c)
    (z : M) (hz : D (c • z) = d • z + σ • D z) :
    (1 : B[n]) ⊗ₜ[A] D (c • z) =
      polyJackson p i (algebraMap A B[n] c) • ((1 : B[n]) ⊗ₜ[A] z) +
      scaling p i (algebraMap A B[n] c) • ((1 : B[n]) ⊗ₜ[A] D z) := by
  have : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors _ (mix_denoms_le p)
  have hj : polyJackson p i (algebraMap A B[n] c) = algebraMap A B[n] d := by
    apply mul_left_cancel₀ (mix_hX_ne p i)
    rw [polyJackson_spec, hσ, hd]
  rw [hz, TensorProduct.tmul_add, hσ, hj, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    algebraMap_smul, algebraMap_smul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]

variable (hy : SpecialNonempty Y) (m : ℕ) (U : FramedPresentation (Ch.chart Y))
local notation "dn" => vars Ch (ofHom f) hy
local notation "nn" => vars Ch (ofHom f) hy + U.data.arity
local notation "AA" => P[U.vars]
local notation "BB" => B[dn]
local notation "EE" => envelopeAlg p (idealAt Ch p (ofHom f) hy)
local notation "QQ" a => (rectIdeal p AA a m) • (⊤ : Submodule AA U.data.completedModule)

open scoped Classical in
private theorem mix_chosen_rule (a : ℕ) (i : Fin nn) (c : AA) (z : U.data.completedModule ⧸ (QQ a)) :
    letI : Algebra AA B[nn] := (MvPolynomial.aeval (R := S)
      (fun j ↦ (MvPolynomial.X (mixDir Ch f hy U j) : B[nn]))).toRingHom.toAlgebra
    let D := if hi : ∃ j, mixDir Ch f hy U j = i then mQuotOp Ch p m U a hi.choose else 0
    (1 : B[nn]) ⊗ₜ[AA] D (c • z) =
      polyJackson p i (algebraMap AA (B[nn]) c) • ((1 : B[nn]) ⊗ₜ[AA] z) +
      scaling p i (algebraMap AA (B[nn]) c) • ((1 : B[nn]) ⊗ₜ[AA] D z) := by
  let v := mixDir Ch f hy U
  let ι := MvPolynomial.aeval (R := S) (fun j ↦ (MvPolynomial.X (v j) : B[nn]))
  let : Algebra AA B[nn] := ι.toRingHom.toAlgebra
  have hC (t : S) : scaling p i (ι (MvPolynomial.C t)) = ι (MvPolynomial.C t) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      IsScalarTower.algebraMap_apply S (Sp p) B[nn], AlgHom.commutes]
  have hX (j) : ι (MvPolynomial.X j) = MvPolynomial.X (v j) := MvPolynomial.aeval_X _ _
  dsimp only
  split
  · rename_i hi
    let j := hi.choose
    have hj : v j = i := hi.choose_spec
    refine mix_factor p i (mQuotOp Ch p m U a j) c (jacksonPolynomial j c) (jacksonShift j c) ?_ ?_ z ?_
    · refine mix_compat p i ι.toRingHom (jacksonShift j).toRingHom ?_ ?_ c
      · intro t
        change scaling p i (ι (MvPolynomial.C t)) = ι (jacksonShift j (MvPolynomial.C t))
        rw [hC, ← MvPolynomial.algebraMap_eq, (jacksonShift j).commutes]
      · intro k
        change scaling p i (ι (MvPolynomial.X k)) = ι (jacksonShift j (MvPolynomial.X k))
        have he : v k = i ↔ k = j := by rw [← hj]; exact (w353_2_mixDir_injective Ch f hy U).eq_iff
        simp only [hX, scaling, MvPolynomial.aeval_X, jacksonShift, he, apply_ite ι, map_mul,
          ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · have hdiff := congrArg ι (ADII.jacksonPolynomial_difference j c)
      rw [map_mul, map_mul, hX, hj, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_sub] at hdiff
      exact hdiff
    · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (QQ a) z
      rw [← Submodule.Quotient.mk_smul, mQuotOp_mk, mQuotOp_mk,
        mix_partial_smul, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_smul]
  · rename_i hi
    refine mix_factor p i 0 c 0 c ?_ (by rw [map_zero, mul_zero, sub_self]) z
      (mix_zero_rule c z)
    refine mix_compat p i ι.toRingHom (RingHom.id _) hC ?_ c
    intro j
    change scaling p i (ι (MvPolynomial.X j)) = ι (MvPolynomial.X j)
    rw [hX, scaling, MvPolynomial.aeval_X, ite_eq_right (fun h ↦ hi ⟨j, h⟩)]

private theorem mix_prime_rule (a : ℕ) (i : Fin nn) (c : BB) (z : EE ⧸ rectIdeal p EE a m) :
    letI : Algebra BB B[nn] :=
      (MvPolynomial.rename (R := Sp p) (Fin.castAdd U.data.arity)).toRingHom.toAlgebra
    let D := if hi : (i : ℕ) < dn then eQuotOp Ch f hy p m a ⟨i, hi⟩ else 0
    (1 : B[nn]) ⊗ₜ[BB] D (c • z) =
      polyJackson p i (algebraMap BB (B[nn]) c) • ((1 : B[nn]) ⊗ₜ[BB] z) +
      scaling p i (algebraMap BB (B[nn]) c) • ((1 : B[nn]) ⊗ₜ[BB] D z) := by
  let v : Fin dn → Fin nn := Fin.castAdd U.data.arity
  let ι := MvPolynomial.rename (R := Sp p) v
  let : Algebra BB B[nn] := ι.toRingHom.toAlgebra
  have hC (t : Sp p) : scaling p i (ι (MvPolynomial.C t)) = ι (MvPolynomial.C t) := by
    rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hS (t : S) : ι (algebraMap S BB t) = algebraMap S B[nn] t := by
    rw [IsScalarTower.algebraMap_apply S (Sp p) BB, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
  have hX (j) : ι (MvPolynomial.X j) = MvPolynomial.X (v j) := MvPolynomial.rename_X _ _
  dsimp only
  split
  · rename_i hi
    let j : Fin dn := ⟨i, hi⟩
    have hj : v j = i := Fin.ext rfl
    refine mix_factor p i (eQuotOp Ch f hy p m a j) c (polyJackson p j c) (scaling p j c) ?_ ?_ z ?_
    · refine mix_compat p i ι.toRingHom (scaling p j).toRingHom ?_ ?_ c
      · intro t
        change scaling p i (ι (MvPolynomial.C t)) = ι (scaling p j (MvPolynomial.C t))
        rw [hC, ← MvPolynomial.algebraMap_eq, (scaling p j).commutes]
      · intro k
        change scaling p i (ι (MvPolynomial.X k)) = ι (scaling p j (MvPolynomial.X k))
        have he : v k = i ↔ k = j := by rw [← hj]; exact (Fin.castAdd_injective _ _).eq_iff
        simp only [hX, scaling, MvPolynomial.aeval_X, he, apply_ite ι, map_mul, hS]
    · have hdiff := congrArg ι (polyJackson_spec p j c)
      rw [map_mul, map_mul, hX, hj, hS, map_sub] at hdiff
      exact hdiff
    · obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hq (r : BB) (w : EE) : Ideal.Quotient.mk (rectIdeal p EE a m) (r • w) =
          r • Ideal.Quotient.mk (rectIdeal p EE a m) w := rfl
      rw [← hq, eQuotOp_mk, eQuotOp_mk, mix_env_smul, map_add, hq, hq]
  · rename_i hi
    refine mix_factor p i 0 c 0 c ?_ (by rw [map_zero, mul_zero, sub_self]) z
      (mix_zero_rule c z)
    refine mix_compat p i ι.toRingHom (RingHom.id _) hC ?_ c
    intro j
    change scaling p i (ι (MvPolynomial.X j)) = ι (MvPolynomial.X j)
    have hj : v j ≠ i := fun he ↦ hi (by rw [← he]; exact j.isLt)
    rw [hX, scaling, MvPolynomial.aeval_X, ite_eq_right hj]

end LevelScalars

open scoped Classical in
/-- Paper: Complete Proposition A.4.1.11, p. 510 ("in a shared direction use `∇(v ⊗ w) = ∇v ⊗ αw + v ⊗ ∇w`;
in a private direction use the operator on that factor"), with the twisted product rule for
localized coefficients `∇(z/sʲ) = ∇z/α(s)ʲ − ∇(sʲ)z/(sʲα(s)ʲ)`. The Jackson operator `∇_i` of the
mixed ambient direction `i` on `N_a` is the unique additive map with
`α(s)ʲ sʲ ∇(c (z ⊗ w)/sʲ) = sʲ ∇(c (z ⊗ w)) − ∇(sʲ) c (z ⊗ w)`, where on algebraic tensors
`∇(c (z ⊗ w)) = ∇c · α(z ⊗ w) + c ∇(z ⊗ w)`, `α = 1 + h xᵢ ∇ᵢ` and
`∇(z ⊗ w) = ∇z ⊗ αw + z ⊗ ∇w` (the factor operator is `0` in a direction the factor lacks). -/
theorem exists_levelOp (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (a : ℕ) (i : Fin (vars Ch (ofHom f) hy + U.data.arity)) :
    ∃! D : mixLevel Ch f hy p m U s a →+ mixLevel Ch f hy p m U s a,
      ∀ (c : Pmix Ch f hy p U) (z : U.data.completedModule ⧸ (rectIdeal p P[U.vars] a m) • (⊤ : Submodule P[U.vars] U.data.completedModule)) (w : (envelopeAlg p (idealAt Ch p (ofHom f) hy)) ⧸ rectIdeal p (envelopeAlg p (idealAt Ch p (ofHom f) hy)) a m) (j : ℕ),
        let xi : Pmix Ch f hy p U := algebraMap S (Pmix Ch f hy p U) h *
          (show Pmix Ch f hy p U from MvPolynomial.X i)
        let mOp : (U.data.completedModule ⧸ (rectIdeal p P[U.vars] a m) • (⊤ : Submodule P[U.vars] U.data.completedModule)) →+ (U.data.completedModule ⧸ (rectIdeal p P[U.vars] a m) • (⊤ : Submodule P[U.vars] U.data.completedModule)) :=
          if hi : ∃ j', mixDir Ch f hy U j' = i then mQuotOp Ch p m U a hi.choose else 0
        let eOp : ((envelopeAlg p (idealAt Ch p (ofHom f) hy)) ⧸ rectIdeal p (envelopeAlg p (idealAt Ch p (ofHom f) hy)) a m) →+ ((envelopeAlg p (idealAt Ch p (ofHom f) hy)) ⧸ rectIdeal p (envelopeAlg p (idealAt Ch p (ofHom f) hy)) a m) :=
          if hi : (i : ℕ) < vars Ch (ofHom f) hy then eQuotOp Ch f hy p m a ⟨i, hi⟩ else 0
        let t : mixT Ch f hy p m U a :=
          ((1 : Pmix Ch f hy p U) ⊗ₜ[P[U.vars]] z) ⊗ₜ[Pmix Ch f hy p U]
            ((1 : Pmix Ch f hy p U) ⊗ₜ[(MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))] w)
        let dt : mixT Ch f hy p m U a :=
          ((1 : Pmix Ch f hy p U) ⊗ₜ[P[U.vars]] mOp z) ⊗ₜ[Pmix Ch f hy p U]
              ((1 : Pmix Ch f hy p U) ⊗ₜ[(MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))] w) +
            xi • (((1 : Pmix Ch f hy p U) ⊗ₜ[P[U.vars]] mOp z) ⊗ₜ[Pmix Ch f hy p U]
              ((1 : Pmix Ch f hy p U) ⊗ₜ[(MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))] eOp w)) +
            ((1 : Pmix Ch f hy p U) ⊗ₜ[P[U.vars]] z) ⊗ₜ[Pmix Ch f hy p U]
              ((1 : Pmix Ch f hy p U) ⊗ₜ[(MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))] eOp w)
        let nab : Pmix Ch f hy p U → Pmix Ch f hy p U := fun b ↦ polyJackson p i b
        let sc : Pmix Ch f hy p U := scaling p i s
        (sc ^ j * s ^ j) • D (LocalizedModule.mk (c • t) ⟨s ^ j, j, rfl⟩) =
          LocalizedModule.mk (s ^ j • (nab c • (t + xi • dt) + c • dt) - nab (s ^ j) • c • t) 1 := by
  classical
  let R := Pmix Ch f hy p U
  let A := P[U.vars]
  let B := MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p)
  let E := envelopeAlg p (idealAt Ch p (ofHom f) hy)
  let Q := (rectIdeal p A a m) • (⊤ : Submodule A U.data.completedModule)
  let M := U.data.completedModule ⧸ Q
  let V := E ⧸ rectIdeal p E a m
  let : Algebra B E := inferInstanceAs (Algebra
    (MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))
    (envelopeAlg p (idealAt Ch p (ofHom f) hy)))
  let : Module B V := Submodule.Quotient.module' («S» := B) (rectIdeal p E a m)
  let mOp : M →+ M :=
    if hi : ∃ j, mixDir Ch f hy U j = i then mQuotOp Ch p m U a hi.choose else 0
  let eOp : V →+ V :=
    if hi : (i : ℕ) < vars Ch (ofHom f) hy then eQuotOp Ch f hy p m a ⟨i, hi⟩ else 0
  let α : R →+* R := (scaling p i).toRingHom
  let δ : R →+ R := (polyJackson p i).toAddMonoidHom
  let Xᵢ : R := MvPolynomial.X i
  let ξ := algebraMap S R h * Xᵢ
  have hα (c : R) : α c = c + ξ * δ c := by
    have hdiff : ξ * δ c = α c - c := polyJackson_spec p i c
    rw [hdiff, add_comm, sub_add_cancel]
  have hσ : α s = s + algebraMap S R h * (Xᵢ * δ s) := by rw [hα, ← mul_assoc]
  have hkill (x : mixLevel Ch f hy p m U s a) : (algebraMap S R h) ^ m • x = 0 := by
    have hr : algebraMap S A (h ^ m) ∈ rectIdeal p A a m := by
      rw [map_pow]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    simpa only [map_pow] using sw341_00_level_annihilated Ch f hy p m U s a _ hr x
  have hu := mix_scaled_unit (T := mixT Ch f hy p m U a) s _ _ _ m hσ hkill
  obtain ⟨D, hD⟩ := liftTwisted (A := A) (B := B) s ξ α δ hα (mix_poly_mul p i) mOp eOp
    (mix_chosen_rule Ch f p hy m U a i) (mix_prime_rule Ch f p hy m U a i) hu
  refine ⟨D, hD, ?_⟩
  intro G hG
  apply sw341_00_localized_tensor_ext (A := A) (B := B) s
  intro c z w j
  apply sw341_00_scaled_denominator_injective (T := mixT Ch f hy p m U a) s _ _ _ m j hσ hkill
  exact (hG c z w j).trans (hD c z w j).symm

/-- Paper: Complete Proposition A.4.1.11, p. 510. The Jackson operator `∇_i` on `N_a`. -/
def levelOp (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (a : ℕ) (i : Fin (vars Ch (ofHom f) hy + U.data.arity)) :
    mixLevel Ch f hy p m U s a →+ mixLevel Ch f hy p m U s a :=
  (exists_levelOp Ch f hy p m U s a i).exists.choose

/-- Paper: Complete Proposition A.4.1.11, p. 510 ("compatible with the maps in `n`"). The operators on the
levels assemble into an `S`-linear operator `∇_i` on `N/hᵐN`. -/
theorem exists_nabla (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (i : Fin (vars Ch (ofHom f) hy + U.data.arity)) :
    ∃! D : nLim Ch f hy p m U s →ₗ[S] nLim Ch f hy p m U s,
      ∀ x a, nLimProj Ch f hy p m U s a (D x) = levelOp Ch f hy p m U s a i (nLimProj Ch f hy p m U s a x) := by
  classical
  let R := Pmix Ch f hy p U
  let A := P[U.vars]
  let B := MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p)
  let E := envelopeAlg p (idealAt Ch p (ofHom f) hy)
  let Q (a : ℕ) := (rectIdeal p A a m) • (⊤ : Submodule A U.data.completedModule)
  let M (a : ℕ) := U.data.completedModule ⧸ Q a
  let V (a : ℕ) := E ⧸ rectIdeal p E a m
  letI : Algebra B E := inferInstanceAs (Algebra
    (MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))
    (envelopeAlg p (idealAt Ch p (ofHom f) hy)))
  letI (a : ℕ) : Module B (V a) := Submodule.Quotient.module' («S» := B) (rectIdeal p E a m)
  let tensor (a : ℕ) (z : M a) (w : V a) : mixT Ch f hy p m U a :=
    ((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w)
  let σ : R := scaling p i s
  let ξ : R := algebraMap S R h * (show R from MvPolynomial.X i)
  let δ : R → R := polyJackson p i
  let mOp (a : ℕ) : M a →+ M a :=
    if hi : ∃ j, mixDir Ch f hy U j = i then mQuotOp Ch p m U a hi.choose else 0
  let eOp (a : ℕ) : V a →+ V a :=
    if hi : (i : ℕ) < vars Ch (ofHom f) hy then eQuotOp Ch f hy p m a ⟨i, hi⟩ else 0
  let dt (a : ℕ) (z : M a) (w : V a) : mixT Ch f hy p m U a :=
    tensor a (mOp a z) w + ξ • tensor a (mOp a z) (eOp a w) + tensor a z (eOp a w)
  let F := fun a ↦ levelOp Ch f hy p m U s a i
  have hF (a : ℕ) (c : R) (z : M a) (w : V a) (j : ℕ) :
      (σ ^ j * s ^ j) • F a (LocalizedModule.mk (c • tensor a z w) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s)) =
        LocalizedModule.mk (s ^ j • (δ c • (tensor a z w + ξ • dt a z w) + c • dt a z w) -
          δ (s ^ j) • c • tensor a z w) 1 :=
    (exists_levelOp Ch f hy p m U s a i).exists.choose_spec c z w j
  have hσ : σ = s + algebraMap S R h * ((show R from MvPolynomial.X i) * δ s) := by
    have hdiff : ξ * δ s = σ - s := polyJackson_spec p i s
    calc
      σ = s + (σ - s) := by rw [add_comm, sub_add_cancel]
      _ = s + algebraMap S R h * ((show R from MvPolynomial.X i) * δ s) := by
        rw [← hdiff, ← mul_assoc]
  have hkill (a : ℕ) (x : mixLevel Ch f hy p m U s a) : (algebraMap S R h) ^ m • x = 0 := by
    have hr : algebraMap S A (h ^ m) ∈ rectIdeal p A a m := by
      rw [map_pow]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    simpa only [map_pow] using sw341_00_level_annihilated Ch f hy p m U s a _ hr x
  have hcancel (a j : ℕ) : Function.Injective fun x : mixLevel Ch f hy p m U s a ↦
      (σ ^ j * s ^ j) • x :=
    sw341_00_scaled_denominator_injective s (algebraMap S R h)
      ((show R from MvPolynomial.X i) * δ s) σ m j hσ (hkill a)
  have hS (a : ℕ) (c : S) (x : mixLevel Ch f hy p m U s a) :
      F a (algebraMap S R c • x) = algebraMap S R c • F a x := by
    let r := algebraMap S R c
    let L := (LinearMap.lsmul R (mixLevel Ch f hy p m U s a) r).toAddMonoidHom
    have hEq : (F a).comp L = L.comp (F a) := by
      apply sw341_00_localized_tensor_ext (A := A) (B := B) s
      intro b z w j
      have hr (v : R) : r * v = algebraMap S (Sp p) c •
          (show MvPolynomial (Fin (vars Ch (ofHom f) hy + U.data.arity)) (Sp p) from v) :=
        (Algebra.smul_def (algebraMap S (Sp p) c)
          (show MvPolynomial (Fin (vars Ch (ofHom f) hy + U.data.arity)) (Sp p) from v)).symm
      have hδ : δ (r * b) = r * δ b :=
        (congrArg (polyJackson p i) (hr b)).trans
          (((polyJackson p i).map_smul (algebraMap S (Sp p) c) b).trans (hr (δ b)).symm)
      exact sw341_00_cleared_smul s σ ξ r b j δ (tensor a z w) (dt a z w) hδ
        (F a) (hcancel a j) (fun b' ↦ hF a b' z w j)
    exact DFunLike.congr_fun hEq x
  let reduceM (a : ℕ) : M (a + 1) →ₗ[A] M a :=
    Submodule.factor (Submodule.smul_mono_left (rectIdeal_anti p A (Nat.le_succ a) le_rfl))
  let reduceE (a : ℕ) : V (a + 1) →ₐ[B] V a :=
    Ideal.Quotient.factorₐ B (rectIdeal_anti p E (Nat.le_succ a) le_rfl)
  have hmOp (a : ℕ) (z : M (a + 1)) : reduceM a (mOp (a + 1) z) = mOp a (reduceM a z) := by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (Q (a+1)) z
    dsimp only [mOp]
    split
    · rw [mQuotOp_mk]
      change Submodule.Quotient.mk _ = mQuotOp Ch p m U a _ (Submodule.Quotient.mk u)
      exact (mQuotOp_mk Ch p m U a _ u).symm
    · rw [AddMonoidHom.zero_apply, map_zero, AddMonoidHom.zero_apply]
  have heOp (a : ℕ) (w : V (a + 1)) : reduceE a (eOp (a + 1) w) = eOp a (reduceE a w) := by
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective w
    dsimp only [eOp]
    split
    · rw [eQuotOp_mk]
      change Ideal.Quotient.mk _ _ = eQuotOp Ch f hy p m a _ (Ideal.Quotient.mk _ u)
      exact (eQuotOp_mk Ch f hy p m a _ u).symm
    · rw [AddMonoidHom.zero_apply, map_zero, AddMonoidHom.zero_apply]
  have hT (a : ℕ) (z : M (a + 1)) (w : V (a + 1)) :
      mixTStep Ch f hy p m U a (tensor (a + 1) z w) =
        tensor a (reduceM a z) (reduceE a w) := by
    let u : mixM Ch f hy p m U (a + 1) := (1 : R) ⊗ₜ[A] z
    let v : mixE Ch f hy p m U (a + 1) := (1 : R) ⊗ₜ[B] w
    have hM : mixMStep Ch f hy p m U a u =
        (1 : R) ⊗ₜ[A] reduceM a z := LinearMap.baseChange_tmul _ _ _
    have hE : mixEStep Ch f hy p m U a v =
        (1 : R) ⊗ₜ[B] reduceE a w := LinearMap.baseChange_tmul _ _ _
    refine (TensorProduct.map_tmul _ _ u v).trans ?_
    rw [hM, hE]
  have hdt (a : ℕ) (z : M (a + 1)) (w : V (a + 1)) :
      mixTStep Ch f hy p m U a (dt (a + 1) z w) =
        dt a (reduceM a z) (reduceE a w) := by
    simp only [dt, map_add, map_smul, hT, hmOp, heOp]
  have hComp (a : ℕ) (x : mixLevel Ch f hy p m U s (a + 1)) :
      mixStep Ch f hy p m U s a (F (a + 1) x) = F a (mixStep Ch f hy p m U s a x) := by
    let L := mixTStep Ch f hy p m U a
    let ℓ := (mixStep Ch f hy p m U s a).toAddMonoidHom
    have hEq : ℓ.comp (F (a + 1)) = (F a).comp ℓ := by
      apply sw341_00_localized_tensor_ext (A := A) (B := B) s
      intro c z w j
      have hc := hF a c (reduceM a z) (reduceE a w) j
      rw [← hT a z w, ← hdt a z w] at hc
      exact sw341_00_cleared_map s σ ξ c j δ L (tensor (a + 1) z w) (dt (a + 1) z w)
        (F (a + 1)) (F a) (hcancel a j) (hF (a + 1) c z w j) hc
    exact DFunLike.congr_fun hEq x
  let D : nLim Ch f hy p m U s →ₗ[S] nLim Ch f hy p m U s :=
    { toFun := fun x ↦ ⟨fun a ↦ F a (x.val a), by
        refine (Submodule.mem_iInf _).mpr fun a ↦ ?_
        have hcompat : x.val a - mixStep Ch f hy p m U s a (x.val (a + 1)) = 0 :=
          (Submodule.mem_iInf _).mp x.property a
        exact sub_eq_zero.mpr ((congrArg (F a) (sub_eq_zero.mp hcompat)).trans
          (hComp a (x.val (a + 1))).symm)⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun a ↦ (F a).map_add _ _)
      map_smul' := fun c x ↦ Subtype.ext (funext fun a ↦ hS a c (x.val a)) }
  refine ⟨D, fun _ _ ↦ rfl, fun G hG ↦ LinearMap.ext fun x ↦ ?_⟩
  exact Subtype.ext (funext fun a ↦ hG x a)

/-- Paper: Complete Proposition A.4.1.11, p. 510. `∇_i` on `N/hᵐN`. -/
def nabla (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (i : Fin (vars Ch (ofHom f) hy + U.data.arity)) :
    nLim Ch f hy p m U s →ₗ[S] nLim Ch f hy p m U s :=
  (exists_nabla Ch f hy p m U s i).exists.choose

section Commutation

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

private theorem sw341_00_fraction_product_rule
    (s sc ξ r c : R) (j : ℕ) (δ : R → R) (α : R →+* R) (t dt : T)
    (hα : ∀ b, α b = b + ξ * δ b) (hδ : δ (r * c) = δ r * c + α r * δ c)
    (hsc : sc = α s)
    (F : LocalizedModule (Submonoid.powers s) T →+ LocalizedModule (Submonoid.powers s) T)
    (hcancel : Function.Injective fun x : LocalizedModule (Submonoid.powers s) T ↦ (sc ^ j * s ^ j) • x)
    (hF : ∀ b, (sc ^ j * s ^ j) •
        F (LocalizedModule.mk (b • t) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s)) =
      LocalizedModule.mk (s ^ j • (δ b • (t + ξ • dt) + b • dt) -
        δ (s ^ j) • b • t) 1) :
    F (r • LocalizedModule.mk (c • t) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s)) =
      δ r • LocalizedModule.mk (c • t) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s) +
      α r • F (LocalizedModule.mk (c • t) (⟨s ^ j, j, rfl⟩ : Submonoid.powers s)) := by
  let den : Submonoid.powers s := ⟨s ^ j, j, rfl⟩
  let u := LocalizedModule.mk (c • t) den
  let k := sc ^ j * s ^ j
  let L := LocalizedModule.mkLinearMap (Submonoid.powers s) T
  have hs : s ^ j • u = L (c • t) := by
    exact (LocalizedModule.smul'_mk (s ^ j) (c • t) den).trans (LocalizedModule.mk_cancel den (c • t))
  have hu : k • (δ r • u) = L ((δ r * sc ^ j * c) • t) := by
    rw [smul_comm k]
    change δ r • ((sc ^ j * s ^ j) • u) = _
    rw [mul_smul, hs, ← L.map_smul, ← L.map_smul, ← mul_smul, ← mul_smul]
  have hv : k • (α r • F u) = L (α r •
      (s ^ j • (δ c • (t + ξ • dt) + c • dt) - δ (s ^ j) • c • t)) := by
    rw [smul_comm k, hF c, L.map_smul]
    rfl
  apply hcancel
  change k • F (r • u) = k • (δ r • u + α r • F u)
  rw [smul_add, hu, hv, ← L.map_add]
  have hw : r • u = LocalizedModule.mk ((r * c) • t) den := by
    rw [mul_smul]
    exact LocalizedModule.smul'_mk r (c • t) den
  rw [hw, hF (r * c)]
  apply congrArg L
  rw [hδ, hsc, ← map_pow, hα (s ^ j), hα r]
  module

private theorem sw341_00_commutator_scalar
    (α β : R →+* R) (D E : T →+ T) (δ ε : R → R)
    (hD : ∀ r x, D (r • x) = δ r • x + α r • D x)
    (hE : ∀ r x, E (r • x) = ε r • x + β r • E x)
    (hαβ : Function.Commute α β) (hδε : Function.Commute δ ε)
    (hδε' : Function.Commute δ β) (hεδ' : Function.Commute ε α)
    (r : R) (x : T) :
    D (E (r • x)) - E (D (r • x)) = α (β r) • (D (E x) - E (D x)) := by
  rw [hE, hD, map_add, map_add, hD, hD, hE, hE, hδε r, hδε' r, hεδ' r, hαβ r, smul_sub]
  abel


private theorem sw341_00_tensor_directions_commute {M V : Type*}
    (u : M → V → T) (D E : T →+ T) (ξ η : R)
    (D₁ E₁ : M → M) (D₂ E₂ : V → V)
    (hD : ∀ z w, D (u z w) = u (D₁ z) w + ξ • u (D₁ z) (D₂ w) + u z (D₂ w))
    (hE : ∀ z w, E (u z w) = u (E₁ z) w + η • u (E₁ z) (E₂ w) + u z (E₂ w))
    (hDη : ∀ x, D (η • x) = η • D x) (hEξ : ∀ x, E (ξ • x) = ξ • E x)
    (h₁ : Function.Commute D₁ E₁) (h₂ : Function.Commute D₂ E₂) (z : M) (w : V) :
    D (E (u z w)) = E (D (u z w)) := by
  simp only [hD, hE, hDη, hEξ, map_add, smul_add, h₁ z, h₂ w]
  rw [smul_comm η ξ]
  abel

private theorem sw341_00_derivative_at_denominator_one
    (s sc ξ : R) (δ : R → R) (hδ : δ 1 = 0)
    (F : LocalizedModule (Submonoid.powers s) T →+ LocalizedModule (Submonoid.powers s) T)
    (t dt : T)
    (hF : (sc ^ (0 : ℕ) * s ^ (0 : ℕ)) •
        F (LocalizedModule.mk ((1 : R) • t) (⟨s ^ (0 : ℕ), 0, rfl⟩ : Submonoid.powers s)) =
      LocalizedModule.mk (s ^ (0 : ℕ) • (δ 1 • (t + ξ • dt) + (1 : R) • dt) -
        δ (s ^ (0 : ℕ)) • (1 : R) • t) 1) :
    F (LocalizedModule.mk t 1) = LocalizedModule.mk dt 1 := by
  have hden : (⟨s ^ (0 : ℕ), 0, rfl⟩ : Submonoid.powers s) = 1 := Subtype.ext (pow_zero s)
  rw [hden] at hF
  simpa only [pow_zero, mul_one, one_smul, hδ, zero_smul, zero_add, sub_zero] using hF

end Commutation

section PolynomialDirections

private theorem sw341_00_polynomial_direction_rules (p : Nat.Primes)
    {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    let P := MvPolynomial (Fin n) (Sp p)
    let ξ (k : Fin n) : P := algebraMap S P h * MvPolynomial.X k
    let δ (k : Fin n) : P → P := polyJackson p k
    let α (k : Fin n) : P →ₐ[Sp p] P := scaling p k
    (∀ k a b, δ k (a * b) = δ k a * b + α k a * δ k b) ∧
      Function.Commute (α i) (α j) ∧ Function.Commute (δ i) (δ j) ∧
      Function.Commute (δ i) (α j) ∧ Function.Commute (δ j) (α i) ∧
      δ i (ξ j) = 0 ∧ δ j (ξ i) = 0 ∧ ∀ k, δ k 1 = 0 := by
  intro P ξ δ α
  have hden : primeToDenoms p ≤ nonZeroDivisors S := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := (mem_primeToDenoms p b).mp hb
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro hzero
    exact hk (Int.cast_eq_zero.mp hzero ▸ dvd_zero _)
  letI : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hden
  have hξ (k : Fin n) : ξ k ≠ 0 := by
    have hh : (h : S) ≠ 0 := by
      simpa only [Masullo.ADII.h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
    change algebraMap S P h * MvPolynomial.X k ≠ 0
    refine mul_ne_zero ?_ (MvPolynomial.X_ne_zero k)
    rw [MvPolynomial.algebraMap_apply, ne_eq, MvPolynomial.C_eq_zero]
    exact (map_ne_zero_iff _ (IsLocalization.injective _ hden)).mpr hh
  have hspec (k : Fin n) (b : P) : ξ k * δ k b = α k b - b := polyJackson_spec p k b
  have hc (k : Fin n) (c : S) : α k (algebraMap S P c) = algebraMap S P c := by
    rw [IsScalarTower.algebraMap_apply S (Sp p) P, AlgHom.commutes]
  have hx (k l : Fin n) : α k (MvPolynomial.X l) =
      if l = k then algebraMap S P Polynomial.X * MvPolynomial.X l else MvPolynomial.X l := by
    exact MvPolynomial.aeval_X _ _
  have hfixed (k l : Fin n) (hkl : k ≠ l) : α k (ξ l) = ξ l := by
    dsimp only [ξ]
    rw [map_mul, hc, hx, if_neg hkl.symm]
  have hcomm : (α i).comp (α j) = (α j).comp (α i) := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    simp only [AlgHom.comp_apply, hx, apply_ite (α i), apply_ite (α j), map_mul, hc]
    split_ifs <;> subst_vars <;> ring
  have hα : Function.Commute (α i) (α j) := fun b ↦ DFunLike.congr_fun hcomm b
  have hcross (k l : Fin n) (hkl : k ≠ l) (hkl' : Function.Commute (α k) (α l)) :
      Function.Commute (δ l) (α k) := by
    intro b
    apply mul_left_cancel₀ (hξ l)
    rw [hspec, ← hfixed k l hkl, ← map_mul, hspec, map_sub, hkl' b]
  have hji := hcross i j hij hα
  have hij' := hcross j i hij.symm hα.symm
  have hδ : Function.Commute (δ i) (δ j) := by
    intro b
    apply mul_left_cancel₀ (hξ i)
    apply mul_left_cancel₀ (hξ j)
    calc
      _ = α i (α j b - b) - (α j b - b) := by
        rw [hspec, mul_sub, ← hfixed i j hij, ← map_mul, hspec j b, hfixed i j hij, hspec j b]
      _ = α j (α i b - b) - (α i b - b) := by rw [map_sub, map_sub, hα]; abel
      _ = _ := by
        rw [mul_left_comm, hspec, mul_sub, ← hfixed j i hij.symm, ← map_mul, hspec i b,
          hfixed j i hij.symm, hspec i b]
  have hz (k l : Fin n) (hkl : k ≠ l) : δ k (ξ l) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (hξ k)
    rw [hspec, hfixed k l hkl, sub_self]
  refine ⟨?_, hα, hδ, hij', hji, hz i j hij, hz j i hij.symm, fun k ↦ ?_⟩
  · intro k a b
    apply mul_left_cancel₀ (hξ k)
    calc
      _ = α k a * α k b - a * b := by rw [hspec, map_mul]
      _ = (ξ k * δ k a) * b + α k a * (ξ k * δ k b) := by rw [hspec, hspec]; ring
      _ = _ := by ring
  · apply (mul_eq_zero.mp ?_).resolve_left (hξ k)
    rw [hspec, map_one, sub_self]


end PolynomialDirections

section LevelCommutation

private theorem sw341_00_levelOp_commute (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (a : ℕ)
    (i j : Fin (vars Ch (ofHom f) hy + U.data.arity)) :
    Function.Commute (levelOp Ch f hy p m U s a i) (levelOp Ch f hy p m U s a j) := by
  classical
  by_cases hij : i = j
  · subst j
    exact Function.Commute.refl _
  let R := Pmix Ch f hy p U
  let A := P[U.vars]
  let B := MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p)
  let E := envelopeAlg p (idealAt Ch p (ofHom f) hy)
  let ξ (k : Fin (vars Ch (ofHom f) hy + U.data.arity)) : R :=
    algebraMap S R h * (show R from MvPolynomial.X k)
  let δ (k : Fin (vars Ch (ofHom f) hy + U.data.arity)) : R → R := polyJackson p k
  let α (k : Fin (vars Ch (ofHom f) hy + U.data.arity)) : R →+* R := (scaling p k).toRingHom
  obtain ⟨hMul, hαα, hδδ, hδα, hαδ, hξj, hξi, hOne⟩ := sw341_00_polynomial_direction_rules p i j hij
  have hα (k) (c : R) : α k c = c + ξ k * δ k c := by
    have hs : ξ k * δ k c = α k c - c := polyJackson_spec p k c
    rw [hs, add_comm, sub_add_cancel]
  intro x
  let Q := (rectIdeal p A a m) • (⊤ : Submodule A U.data.completedModule)
  let M := U.data.completedModule ⧸ Q
  let V := E ⧸ rectIdeal p E a m
  letI : Algebra B E := inferInstanceAs (Algebra
    (MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))
    (envelopeAlg p (idealAt Ch p (ofHom f) hy)))
  letI : Module B V := Submodule.Quotient.module' («S» := B) (rectIdeal p E a m)
  let t (z : M) (w : V) : mixT Ch f hy p m U a :=
    ((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w)
  let F := levelOp Ch f hy p m U s a
  let mOp (k : Fin (vars Ch (ofHom f) hy + U.data.arity)) : M →+ M :=
    if hk : ∃ j, mixDir Ch f hy U j = k then mQuotOp Ch p m U a hk.choose else 0
  let eOp (k : Fin (vars Ch (ofHom f) hy + U.data.arity)) : V →+ V :=
    if hk : (k : ℕ) < vars Ch (ofHom f) hy then eQuotOp Ch f hy p m a ⟨k, hk⟩ else 0
  let dt k z w := t (mOp k z) w + ξ k • t (mOp k z) (eOp k w) + t z (eOp k w)
  have hF (k) (c : R) (z : M) (w : V) (l : ℕ) :
      (α k s ^ l * s ^ l) • F k (LocalizedModule.mk (c • t z w) (⟨s ^ l, l, rfl⟩ : Submonoid.powers s)) =
        LocalizedModule.mk (s ^ l • (δ k c • (t z w + ξ k • dt k z w) + c • dt k z w) -
          δ k (s ^ l) • c • t z w) 1 :=
    (exists_levelOp Ch f hy p m U s a k).exists.choose_spec c z w l
  have hkill (v : mixLevel Ch f hy p m U s a) : (algebraMap S R h) ^ m • v = 0 := by
    have hr : algebraMap S A (h ^ m) ∈ rectIdeal p A a m := by
      rw [map_pow]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    simpa only [map_pow] using sw341_00_level_annihilated Ch f hy p m U s a _ hr v
  have hcancel (k l) : Function.Injective fun v : mixLevel Ch f hy p m U s a ↦
      (α k s ^ l * s ^ l) • v :=
    sw341_00_scaled_denominator_injective s (algebraMap S R h)
      ((show R from MvPolynomial.X k) * δ k s) (α k s) m l (by rw [hα k s, mul_assoc]) hkill
  have hProd (k) (r : R) (v : mixLevel Ch f hy p m U s a) :
      F k (r • v) = δ k r • v + α k r • F k v := by
    let L := (LinearMap.lsmul R (mixLevel Ch f hy p m U s a) r).toAddMonoidHom
    let L₁ := (LinearMap.lsmul R (mixLevel Ch f hy p m U s a) (δ k r)).toAddMonoidHom
    let L₂ := (LinearMap.lsmul R (mixLevel Ch f hy p m U s a) (α k r)).toAddMonoidHom
    have hEq : (F k).comp L = L₁ + L₂.comp (F k) := by
      apply sw341_00_localized_tensor_ext (A := A) (B := B) s
      intro c z w l
      exact sw341_00_fraction_product_rule s (α k s) (ξ k) r c l (δ k) (α k) (t z w) (dt k z w)
        (hα k) (hMul k r c) rfl (F k) (hcancel k l) (fun b ↦ hF k b z w l)
    exact DFunLike.congr_fun hEq v
  let u (z : M) (w : V) := LocalizedModule.mkLinearMap (Submonoid.powers s) (mixT Ch f hy p m U a)
    (t z w)
  have hAtom (k) (z : M) (w : V) :
      F k (u z w) = u (mOp k z) w + ξ k • u (mOp k z) (eOp k w) + u z (eOp k w) := by
    have hAtom' := sw341_00_derivative_at_denominator_one s (α k s) (ξ k) (δ k) (hOne k)
      (F k) (t z w) (dt k z w) (hF k 1 z w 0)
    exact hAtom'.trans (by
      change LocalizedModule.mkLinearMap _ _ (dt k z w) = _
      simp only [dt, u, map_add, map_smul])
  have hm : Function.Commute (mOp i) (mOp j) := by
    intro z
    dsimp only [mOp]
    split <;> rename_i hi
    · split <;> rename_i hj
      · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective Q z
        rw [mQuotOp_mk, mQuotOp_mk, mQuotOp_mk, mQuotOp_mk,
          U.partial_commute hi.choose hj.choose v]
      · rw [AddMonoidHom.zero_apply, map_zero, AddMonoidHom.zero_apply]
    · rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, map_zero]
  have he : Function.Commute (eOp i) (eOp j) := by
    intro w
    dsimp only [eOp]
    split <;> rename_i hi
    · split <;> rename_i hj
      · obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective w
        rw [eQuotOp_mk, eQuotOp_mk, eQuotOp_mk, eQuotOp_mk, jackson_commute p _ ⟨i, hi⟩ ⟨j, hj⟩ v]
      · rw [AddMonoidHom.zero_apply, map_zero, AddMonoidHom.zero_apply]
    · rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, map_zero]
  have hFix (v : mixLevel Ch f hy p m U s a) : F i (ξ j • v) = ξ j • F i v := by
    have hz : δ i (ξ j) = 0 := hξj
    rw [hProd, hα, hz, mul_zero, add_zero, zero_smul, zero_add]
  have hFix' (v : mixLevel Ch f hy p m U s a) : F j (ξ i • v) = ξ i • F j v := by
    have hz : δ j (ξ i) = 0 := hξi
    rw [hProd, hα, hz, mul_zero, add_zero, zero_smul, zero_add]
  have hAtomComm (z : M) (w : V) : F i (F j (u z w)) = F j (F i (u z w)) :=
    sw341_00_tensor_directions_commute u (F i) (F j) (ξ i) (ξ j)
      (mOp i) (mOp j) (eOp i) (eOp j) (hAtom i) (hAtom j) hFix hFix' hm he z w
  have hCommScalar (r : R) (v : mixLevel Ch f hy p m U s a) :
      F i (F j (r • v)) - F j (F i (r • v)) = α i (α j r) • (F i (F j v) - F j (F i v)) :=
    sw341_00_commutator_scalar (α i) (α j) (F i) (F j) (δ i) (δ j) (hProd i) (hProd j)
      hαα hδδ hδα hαδ r v
  have hEq : (F i).comp (F j) = (F j).comp (F i) := by
    apply sw341_00_localized_tensor_ext (A := A) (B := B) s
    intro c z w l
    let d := α i (α j s)
    have hd : d = s + algebraMap S R h *
        ((show R from MvPolynomial.X j) * δ j s + (show R from MvPolynomial.X i) * δ i (α j s)) := by
      calc
        d = (s + ξ j * δ j s) + ξ i * δ i (α j s) := by
          dsimp only [d]
          rw [hα i (α j s), hα j s]
        _ = _ := by
          let hR := algebraMap S R h
          let xᵢ : R := MvPolynomial.X i
          let xⱼ : R := MvPolynomial.X j
          let dᵢ : R := δ i (α j s)
          let dⱼ : R := δ j s
          calc
            _ = s + ((hR * xⱼ) * dⱼ + (hR * xᵢ) * dᵢ) := add_assoc s _ _
            _ = s + (hR * (xⱼ * dⱼ) + hR * (xᵢ * dᵢ)) :=
              congrArg (s + ·) (congrArg₂ (· + ·) (mul_assoc hR xⱼ dⱼ) (mul_assoc hR xᵢ dᵢ))
            _ = _ := congrArg (s + ·) (mul_add hR (xⱼ * dⱼ) (xᵢ * dᵢ)).symm
    have hinj := sw341_00_scaled_denominator_injective s (algebraMap S R h) _ d m l hd hkill
    let den : Submonoid.powers s := ⟨s ^ l, l, rfl⟩
    let v : mixLevel Ch f hy p m U s a := LocalizedModule.mk (c • t z w) den
    change F i (F j v) = F j (F i v)
    have hv : s ^ l • v = c • u z w :=
      (LocalizedModule.smul'_mk (s ^ l) (c • t z w) den).trans
        ((LocalizedModule.mk_cancel den (c • t z w)).trans (LocalizedModule.smul'_mk c (t z w) 1).symm)
    let commutator (y : mixLevel Ch f hy p m U s a) := F i (F j y) - F j (F i y)
    have hw : commutator (c • u z w) = 0 :=
      (hCommScalar c (u z w)).trans (by rw [hAtomComm, sub_self, smul_zero])
    have hc : α i (α j (s ^ l)) • commutator v = 0 :=
      (hCommScalar (s ^ l) v).symm.trans ((congrArg commutator hv).trans hw)
    rw [map_pow, map_pow] at hc
    apply sub_eq_zero.mp
    apply hinj
    change (d ^ l * s ^ l) • commutator v = (d ^ l * s ^ l) • 0
    calc
      _ = s ^ l • (d ^ l • commutator v) :=
        (mul_smul (d ^ l) (s ^ l) (commutator v)).trans (smul_comm (d ^ l) (s ^ l) _)
      _ = 0 := (congrArg (fun y : mixLevel Ch f hy p m U s a ↦ s ^ l • y) hc).trans (smul_zero _)
      _ = _ := (smul_zero _).symm
  exact DFunLike.congr_fun hEq x

end LevelCommutation

/-- Paper: Complete Proposition A.4.1.11, p. 510. The operators `∇_i` on `N/hᵐN` commute. -/
theorem nabla_commute (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (i j : Fin (vars Ch (ofHom f) hy + U.data.arity)) :
    Function.Commute (nabla Ch f hy p m U s i) (nabla Ch f hy p m U s j) := by
  intro x
  apply Subtype.ext
  funext a
  let F := levelOp Ch f hy p m U s a
  change nLimProj Ch f hy p m U s a (nabla Ch f hy p m U s i (nabla Ch f hy p m U s j x)) =
    nLimProj Ch f hy p m U s a (nabla Ch f hy p m U s j (nabla Ch f hy p m U s i x))
  have proj (k) (y : nLim Ch f hy p m U s) :
      nLimProj Ch f hy p m U s a (nabla Ch f hy p m U s k y) = F k (nLimProj Ch f hy p m U s a y) :=
    (exists_nabla Ch f hy p m U s k).exists.choose_spec y a
  rw [proj, proj, proj, proj]
  exact sw341_00_levelOp_commute Ch f hy p m U s a i j _

/-- Paper: Complete Lemma A.4.2.21, p. 523, display (A.4.2.38). `J^N_{p,m} = J^•(N/hᵐN)`, the Aomoto–Jackson
complex of the mixed module in all directions of the mixed ambient, over `S`. -/
@[expose] def mixedComplex (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : CochainComplex (ModuleCat.{0} S) ℕ :=
  ADII.jacksonComplex (nabla Ch f hy p m U s) (nabla_commute Ch f hy p m U s)

/-- Paper: Complete Lemma A.4.2.21, p. 523, display (A.4.2.38). `J^N_{p,m}` as a complex of `S_m`-modules. -/
@[expose] def mixedN (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  (toSmC m).obj (mixedComplex Ch f hy p m U s)

section CoefficientPairs

private theorem w353_2_base_smul {A R M : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module A M] (c : A) (z : M) :
    (1 : R) ⊗ₜ[A] (c • z) = algebraMap A R c • ((1 : R) ⊗ₜ[A] z) := by
  rw [TensorProduct.smul_tmul', algebraMap_smul R, TensorProduct.smul_tmul]

variable (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
  (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U)

local notation "R" => Pmix Ch f hy p U
local notation "A" => P[U.vars]
local notation "B" => MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p)
local notation "E" => envelopeAlg p (idealAt Ch p (ofHom f) hy)
local notation "Q" a => (rectIdeal p A a m) • (⊤ : Submodule A U.data.completedModule)

private def w353_2_atom (a : ℕ) (z : U.data.completedModule ⧸ (Q a))
    (w : E ⧸ rectIdeal p E a m) : mixLevel Ch f hy p m U s a :=
  LocalizedModule.mkLinearMap (Submonoid.powers s) (mixT Ch f hy p m U a)
    (((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w))

private def w353_2_pair (z : U.data.completedModule)
    (w : envelopeHPrec p (idealAt Ch p (ofHom f) hy) m) : nLim Ch f hy p m U s :=
  ⟨fun a ↦ w353_2_atom Ch f hy p m U s a (Submodule.Quotient.mk z) (w.val a), by
    refine (Submodule.mem_iInf _).mpr fun a ↦ LinearMap.mem_ker.mpr ?_
    rw [LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.proj_apply]
    let u : mixM Ch f hy p m U (a+1) := (1 : R) ⊗ₜ[A] ((Q (a+1)).mkQ z)
    let v : mixE Ch f hy p m U (a+1) := (1 : R) ⊗ₜ[B] (w.val (a+1))
    have hu : mixMStep Ch f hy p m U a u = (1 : R) ⊗ₜ[A] ((Q a).mkQ z) :=
      LinearMap.baseChange_tmul _ _ _
    let L := Ideal.Quotient.factorₐ B (rectIdeal_anti p E (Nat.le_succ a) (le_refl m))
    have hl : L (w.val (a+1)) = w.val a := (rectSystem p E m).compat w (Nat.le_succ a)
    have hv : mixEStep Ch f hy p m U a v = (1 : R) ⊗ₜ[B] (w.val a) := by
      rw [← hl]
      exact LinearMap.baseChange_tmul _ _ _
    symm
    refine (LocalizedModule.map_mk (Submonoid.powers s) (mixTStep Ch f hy p m U a)
      (u ⊗ₜ[R] v) 1).trans ?_
    have ht := TensorProduct.map_tmul (mixMStep Ch f hy p m U a) (mixEStep Ch f hy p m U a) u v
    rw [hu, hv] at ht
    exact congrArg (fun t : mixT Ch f hy p m U a ↦ LocalizedModule.mk t (1 : Submonoid.powers s)) ht⟩

end CoefficientPairs

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.21). The coefficient map `a : M → N`,
`z ↦ z ⊗ 1`, at precision `hᵐ`. -/
theorem exists_aCoeff (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) :
    ∃! φ : U.data.completedModule →ₗ[S] nLim Ch f hy p m U s, ∀ z a,
      nLimProj Ch f hy p m U s a (φ z) = LocalizedModule.mk
        (((1 : Pmix Ch f hy p U) ⊗ₜ[P[U.vars]] (Submodule.Quotient.mk z : U.data.completedModule ⧸ (rectIdeal p P[U.vars] a m) • (⊤ : Submodule P[U.vars] U.data.completedModule))) ⊗ₜ[Pmix Ch f hy p U]
          ((1 : Pmix Ch f hy p U) ⊗ₜ[(MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))] (1 : (envelopeAlg p (idealAt Ch p (ofHom f) hy)) ⧸ rectIdeal p (envelopeAlg p (idealAt Ch p (ofHom f) hy)) a m))) 1 := by
  let F := fun z ↦ w353_2_pair Ch f hy p m U s z 1
  refine ⟨{ toFun := F, map_add' := ?_, map_smul' := ?_ }, fun _ _ ↦ rfl,
    fun φ hφ ↦ LinearMap.ext fun z ↦ Subtype.ext (funext fun a ↦ hφ z a)⟩
  · intro x y
    refine Subtype.ext (funext fun a ↦ ?_)
    dsimp only [F, w353_2_pair, w353_2_atom, Submodule.coe_add, Pi.add_apply]
    rw [Submodule.Quotient.mk_add, TensorProduct.tmul_add]
    erw [TensorProduct.add_tmul]
    exact (LocalizedModule.mkLinearMap (Submonoid.powers s) (mixT Ch f hy p m U a)).map_add _ _
  · intro c z
    let R := Pmix Ch f hy p U
    have hc : algebraMap P[U.vars] R (algebraMap S P[U.vars] c) = algebraMap S R c :=
      (MvPolynomial.aeval (R := S) fun j ↦ (MvPolynomial.X (mixDir Ch f hy U j) : R)).commutes c
    refine Subtype.ext (funext fun a ↦ ?_)
    rw [← algebraMap_smul P[U.vars] c z]
    dsimp only [F, w353_2_pair, w353_2_atom, RingHom.id_apply]
    rw [Submodule.Quotient.mk_smul, w353_2_base_smul, hc]
    exact (LocalizedModule.mkLinearMap (Submonoid.powers s) (mixT Ch f hy p m U a)).map_smul
      (algebraMap S R c) (((1 : R) ⊗ₜ[P[U.vars]] (Submodule.Quotient.mk z : U.data.completedModule ⧸
        (rectIdeal p P[U.vars] a m) • (⊤ : Submodule P[U.vars] U.data.completedModule))) ⊗ₜ[R]
        ((1 : R) ⊗ₜ[MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p)] (1 : envelopeAlg p
          (idealAt Ch p (ofHom f) hy) ⧸ rectIdeal p (envelopeAlg p (idealAt Ch p (ofHom f) hy)) a m)))

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.21). `a : M → N` on coefficients. -/
def aCoeff (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : U.data.completedModule →ₗ[S] nLim Ch f hy p m U s :=
  (exists_aCoeff Ch f hy p m U s).exists.choose

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.21). The coefficient map `b : E → N`,
`z' ↦ 1 ⊗ z'`, at precision `hᵐ` (`1` the constant coefficient of `M`). -/
theorem exists_bCoeff (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) :
    ∃! φ : envelopeHPrec p (idealAt Ch p (ofHom f) hy) m →ₗ[S] nLim Ch f hy p m U s, ∀ z a,
      nLimProj Ch f hy p m U s a (φ z) = LocalizedModule.mk
        (((1 : Pmix Ch f hy p U) ⊗ₜ[P[U.vars]] (Submodule.Quotient.mk (U.coeff 1) : U.data.completedModule ⧸ (rectIdeal p P[U.vars] a m) • (⊤ : Submodule P[U.vars] U.data.completedModule))) ⊗ₜ[Pmix Ch f hy p U]
          ((1 : Pmix Ch f hy p U) ⊗ₜ[(MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))] z.val a)) 1 := by
  let F := w353_2_pair Ch f hy p m U s (U.coeff 1)
  refine ⟨{ toFun := F, map_add' := ?_, map_smul' := ?_ }, fun _ _ ↦ rfl,
    fun φ hφ ↦ LinearMap.ext fun z ↦ Subtype.ext (funext fun a ↦ hφ z a)⟩
  · intro x y
    refine Subtype.ext (funext fun a ↦ ?_)
    have ha : (x + y).val a = x.val a + y.val a := rfl
    dsimp only [F, w353_2_pair, w353_2_atom]
    rw [ha, TensorProduct.tmul_add]
    erw [TensorProduct.tmul_add]
    exact (LocalizedModule.mkLinearMap (Submonoid.powers s) (mixT Ch f hy p m U a)).map_add _ _
  · intro c z
    let R := Pmix Ch f hy p U
    let B := MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p)
    let E := envelopeAlg p (idealAt Ch p (ofHom f) hy)
    have hc : algebraMap B R (algebraMap S B c) = algebraMap S R c :=
      (MvPolynomial.rename (R := Sp p) (Fin.castAdd U.data.arity :
        Fin (vars Ch (ofHom f) hy) → _)).commutes (algebraMap S (Sp p) c)
    refine Subtype.ext (funext fun a ↦ ?_)
    let alg : Algebra B E := inferInstanceAs (Algebra
      (MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))
      (envelopeAlg p (idealAt Ch p (ofHom f) hy)))
    let modB : Module B (E ⧸ rectIdeal p E a m) :=
      Submodule.Quotient.module' («S» := B) (rectIdeal p E a m)
    have hz : (c • z).val a = algebraMap S B c • z.val a := by
      obtain ⟨y, hy'⟩ := Ideal.Quotient.mk_surjective (z.val a)
      have hp : (c • z).val a = Ideal.Quotient.mk _ (algebraMap S E c * y) := by
        rw [map_mul, hy']
        rfl
      have hmul : algebraMap S E c * y = algebraMap S B c • y := by
        rw [IsScalarTower.algebraMap_apply S B E, Algebra.smul_def]
      rw [hp, ← hy', hmul]
      exact Submodule.Quotient.mk_smul (rectIdeal p E a m) (algebraMap S B c) y
    let u : mixM Ch f hy p m U a := (1 : R) ⊗ₜ[P[U.vars]] (Submodule.Quotient.mk (U.coeff 1) :
      U.data.completedModule ⧸ (rectIdeal p P[U.vars] a m) • (⊤ : Submodule P[U.vars] _))
    let v : mixE Ch f hy p m U a := (1 : R) ⊗ₜ[B] z.val a
    dsimp only [F, w353_2_pair, w353_2_atom, RingHom.id_apply]
    rw [hz, w353_2_base_smul (R := R) (algebraMap S B c) (z.val a), hc]
    erw [TensorProduct.tmul_smul (algebraMap S R c) u v]
    exact (LocalizedModule.mkLinearMap (Submonoid.powers s) (mixT Ch f hy p m U a)).map_smul
      (algebraMap S R c) (u ⊗ₜ[R] v)

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.21). `b : E → N` on coefficients. -/
def bCoeff (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : envelopeHPrec p (idealAt Ch p (ofHom f) hy) m →ₗ[S] nLim Ch f hy p m U s :=
  (exists_bCoeff Ch f hy p m U s).exists.choose

section ExteriorInclusion

open Equiv

variable {d n r : ℕ}

/-- Delete a matched row and column of a permutation matrix. The cofactor sign is
exactly the change of signs in the two Jackson differentials. -/
private theorem w353_2_delete (π : Perm (Fin (r+1))) (i : Fin (r+1)) :
    ∃ σ : Perm (Fin r), (∀ t, (π i).succAbove (σ t) = π (i.succAbove t)) ∧
      (Perm.sign π : ℤ) * (-1) ^ i.val = (-1) ^ (π i).val * (Perm.sign σ : ℤ) := by
  choose f hf using fun t ↦ Fin.exists_succAbove_eq (π.injective.ne (Fin.succAbove_ne i t))
  have hi : Function.Injective f := by
    intro a b hab
    apply Fin.succAbove_right_injective (p := i)
    apply π.injective
    rw [← hf, ← hf, hab]
  let σ : Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  have hs (t) : (π i).succAbove (σ t) = π (i.succAbove t) := hf t
  refine ⟨σ, hs, ?_⟩
  let A (k : ℕ) (τ : Perm (Fin k)) := (1 : Matrix (Fin k) (Fin k) ℤ).submatrix id τ
  have hd (k τ) : (A k τ).det = (Perm.sign τ : ℤ) := by
    simp only [A, Matrix.det_permute', Matrix.det_one, mul_one, Int.cast_id]
  have hminor : (A (r+1) π).submatrix (π i).succAbove i.succAbove = A r σ := by
    ext a b
    simp only [A, Matrix.submatrix_apply, id_eq, Matrix.one_apply, ← hs,
      Fin.succAbove_right_injective.eq_iff]
  rw [← hd _ π, Matrix.det_succ_column _ i, Finset.sum_eq_single (π i)]
  · rw [hminor, hd]
    have h1 : A (r+1) π (π i) i = 1 := Matrix.one_apply_eq _
    rw [h1, mul_one, pow_add]
    calc
      _ = (-1 : ℤ) ^ (π i).val * ((-1) ^ i.val * (-1) ^ i.val) * (Perm.sign σ : ℤ) := by ring
      _ = _ := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  · intro j _ hj
    have hz : A (r+1) π j i = 0 := Matrix.one_apply_ne hj
    rw [hz, mul_zero, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

private theorem w353_2_sort (v : Fin d ↪ Fin n) (K : Fin r ↪o Fin n)
    (h : ∀ t, K t ∈ Set.range v) :
    ∃ (I : Fin r ↪o Fin d) (π : Perm (Fin r)), ∀ t, K (π t) = v (I t) := by
  choose u hu using h
  have hinj : Function.Injective u := fun a b hab ↦ K.injective (by rw [← hu, ← hu, hab])
  let a := Finset.univ.image u
  have ha : a.card = r := by
    dsimp only [a]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let e := a.orderIsoOfFin ha
  let g := fun t ↦ e.symm ⟨u t, Finset.mem_image_of_mem u (Finset.mem_univ t)⟩
  have hg : Function.Injective g := fun _ _ ht ↦ hinj (congrArg Subtype.val (e.symm.injective ht))
  let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  refine ⟨a.orderEmbOfFin ha, σ.symm, fun t ↦ ?_⟩
  have he (b) : a.orderEmbOfFin ha (σ b) = u b := by
    simp only [σ, Equiv.ofBijective_apply, g, ← Finset.coe_orderIsoOfFin_apply, e,
      OrderIso.apply_symm_apply]
  rw [← hu, ← he (σ.symm t), σ.apply_symm_apply]

private theorem w353_2_unique (v : Fin d ↪ Fin n) (K : Fin r ↪o Fin n)
    (I J : Fin r ↪o Fin d) (π σ : Perm (Fin r))
    (hπ : ∀ t, K (π t) = v (I t)) (hσ : ∀ t, K (σ t) = v (J t)) :
    I = J ∧ π = σ := by
  have h : I = J := by
    rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨σ.symm (π t), v.injective (by rw [← hσ, σ.apply_symm_apply, hπ])⟩
    · rintro ⟨t, rfl⟩
      exact ⟨π.symm (σ t), v.injective (by rw [← hπ, π.apply_symm_apply, hσ])⟩
  subst J
  exact ⟨rfl, Equiv.ext fun t ↦ K.injective ((hπ t).trans (hσ t).symm)⟩

variable {M N : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

private theorem w353_2_component (v : Fin d ↪ Fin n) (L : M →ₗ[S] N)
    (r : ℕ) (K : Fin r ↪o Fin n) :
    ∃ F : ((Fin r ↪o Fin d) → M) →ₗ[S] N,
      (∀ x (I : Fin r ↪o Fin d) (π : Perm (Fin r)), (∀ t, K (π t) = v (I t)) →
        F x = (Perm.sign π : ℤ) • L (x I)) ∧
      ∀ x, (∃ t, K t ∉ Set.range v) → F x = 0 := by
  by_cases h : ∀ t, K t ∈ Set.range v
  · obtain ⟨I, π, hπ⟩ := w353_2_sort v K h
    refine ⟨(Perm.sign π : ℤ) • (L ∘ₗ LinearMap.proj I), ?_, ?_⟩
    · intro x J σ hσ
      obtain ⟨rfl, rfl⟩ := w353_2_unique v K I J π σ hπ hσ
      rfl
    · rintro x ⟨t, ht⟩
      exact (ht (h t)).elim
  · refine ⟨0, ?_, fun _ _ ↦ rfl⟩
    intro x I π hπ
    exact (h fun t ↦ ⟨I (π.symm t), by rw [← hπ, π.apply_symm_apply]⟩).elim

private theorem w353_2_d_apply (D : Fin d → M →ₗ[S] M)
    (x : (Fin r ↪o Fin d) → M) (I : Fin (r+1) ↪o Fin d) :
    ADII.jacksonDifferential D r x I =
      ∑ i : Fin (r+1), (-1 : ℤ) ^ i.val • D (I i) (x (i.succAboveOrderEmb.trans I)) := by
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem w353_2_d_comm (v : Fin d ↪ Fin n) (L : M →ₗ[S] N)
    (D : Fin d → M →ₗ[S] M) (D' : Fin n → N →ₗ[S] N)
    (hon : ∀ i x, D' (v i) (L x) = L (D i x))
    (hoff : ∀ i, i ∉ Set.range v → ∀ x, D' i (L x) = 0)
    (F : ∀ r, ((Fin r ↪o Fin d) → M) →ₗ[S] ((Fin r ↪o Fin n) → N))
    (hF : ∀ r x (I : Fin r ↪o Fin d) (K : Fin r ↪o Fin n) (π : Perm (Fin r)),
      (∀ t, K (π t) = v (I t)) → F r x K = (Perm.sign π : ℤ) • L (x I))
    (h0 : ∀ r x (K : Fin r ↪o Fin n), (∃ t, K t ∉ Set.range v) → F r x K = 0)
    (x : (Fin r ↪o Fin d) → M) :
    F (r+1) (ADII.jacksonDifferential D r x) = ADII.jacksonDifferential D' r (F r x) := by
  funext K
  rw [w353_2_d_apply D']
  by_cases h : ∀ t, K t ∈ Set.range v
  · obtain ⟨I, π, hπ⟩ := w353_2_sort v K h
    rw [hF _ _ I K π hπ, w353_2_d_apply, map_sum, Finset.smul_sum]
    refine Fintype.sum_equiv π _ _ fun i ↦ ?_
    obtain ⟨σ, hσ, hsign⟩ := w353_2_delete π i
    have hs (t) : ((π i).succAboveOrderEmb.trans K) (σ t) =
        v ((i.succAboveOrderEmb.trans I) t) :=
      (congrArg K (hσ t)).trans (hπ _)
    rw [hF _ _ _ _ σ hs, hπ, map_zsmul, map_zsmul, hon, smul_smul, smul_smul, hsign]
  · obtain ⟨t, ht⟩ := not_forall.mp h
    rw [h0 _ _ K ⟨t, ht⟩]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let J := i.succAboveOrderEmb.trans K
    by_cases hj : ∀ a, J a ∈ Set.range v
    · obtain ⟨I, π, hπ⟩ := w353_2_sort v J hj
      have hit : i = t := by
        by_contra hne
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
        apply ht
        rw [← ha]
        exact hj a
      rw [hF _ _ I J π hπ, map_zsmul, hoff _ (hit.symm ▸ ht), smul_zero, smul_zero]
    · rw [h0 _ _ J (not_forall.mp hj), map_zero, smul_zero]

private theorem w353_2_d (D : Fin d → M →ₗ[S] M) (c : ∀ i j, Function.Commute (D i) (D j))
    (r : ℕ) : (ADII.jacksonComplex D c).d r (r+1) = ModuleCat.ofHom (ADII.jacksonDifferential D r) :=
  CochainComplex.of_d (V := ModuleCat S) (α := ℕ)
    (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin d) → M))
    (fun b ↦ ModuleCat.ofHom (ADII.jacksonDifferential D b)) r

private theorem w353_2_inclusion (v : Fin d ↪ Fin n) (L : M →ₗ[S] N)
    (D : Fin d → M →ₗ[S] M) (D' : Fin n → N →ₗ[S] N)
    (c : ∀ i j, Function.Commute (D i) (D j)) (c' : ∀ i j, Function.Commute (D' i) (D' j))
    (hon : ∀ i x, D' (v i) (L x) = L (D i x))
    (hoff : ∀ i, i ∉ Set.range v → ∀ x, D' i (L x) = 0) :
    ∃! φ : ADII.jacksonComplex D c ⟶ ADII.jacksonComplex D' c',
      (∀ r (x : (Fin r ↪o Fin d) → M) (I : Fin r ↪o Fin d) (K : Fin r ↪o Fin n)
        (π : Perm (Fin r)), (∀ t, K (π t) = v (I t)) →
        φ.f r x K = (Perm.sign π : ℤ) • L (x I)) ∧
      ∀ r (x : (Fin r ↪o Fin d) → M) (K : Fin r ↪o Fin n),
        (∃ t, K t ∉ Set.range v) → φ.f r x K = 0 := by
  choose f hf hf0 using w353_2_component v L
  let F r := LinearMap.pi (f r)
  have hF r x I K π := hf r K x I π
  have h0 r x K := hf0 r K x
  refine ⟨CochainComplex.ofHom (fun r ↦ ModuleCat.ofHom (F r)) (fun r ↦ ?_),
    ⟨hF, h0⟩, ?_⟩
  · rw [w353_2_d, w353_2_d]
    exact ModuleCat.hom_ext (LinearMap.ext (w353_2_d_comm v L D D' hon hoff F hF h0))
  · rintro ψ ⟨hψ, hψ0⟩
    ext r : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    funext K
    by_cases h : ∀ t, K t ∈ Set.range v
    · obtain ⟨I, π, hπ⟩ := w353_2_sort v K h
      exact (hψ r x I K π hπ).trans (hF r x I K π hπ).symm
    · exact (hψ0 r x K (not_forall.mp h)).trans (h0 r x K (not_forall.mp h)).symm

end ExteriorInclusion

section FactorDirections

private theorem w353_2_poly_one (p : Nat.Primes) {n : ℕ} (i : Fin n) : polyJackson p i 1 = 0 := by
  have hden : primeToDenoms p ≤ nonZeroDivisors S := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := (mem_primeToDenoms p b).mp hb
    refine mem_nonZeroDivisors_of_ne_zero fun hzero ↦ ?_
    exact hk (Int.cast_eq_zero.mp hzero ▸ dvd_zero _)
  let dom : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hden
  have hh : (h : S) ≠ 0 := by
    simpa only [Masullo.ADII.h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hn : algebraMap S (MvPolynomial (Fin n) (Sp p)) h ≠ 0 := by
    rw [MvPolynomial.algebraMap_apply, ne_eq, MvPolynomial.C_eq_zero]
    exact (map_ne_zero_iff _ (IsLocalization.injective _ hden)).mpr hh
  apply mul_left_cancel₀ (mul_ne_zero hn (MvPolynomial.X_ne_zero i))
  rw [polyJackson_spec, map_one, sub_self, mul_zero]

variable (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
  (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U)

local notation "R" => Pmix Ch f hy p U
local notation "A" => P[U.vars]
local notation "B" => MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p)
local notation "E" => envelopeAlg p (idealAt Ch p (ofHom f) hy)
local notation "Q" a => (rectIdeal p A a m) • (⊤ : Submodule A U.data.completedModule)
local notation "dir" => Fin (vars Ch (ofHom f) hy + U.data.arity)

open scoped Classical in
private def w353_2_left (a : ℕ) (i : dir) :
    (U.data.completedModule ⧸ (Q a)) →+ (U.data.completedModule ⧸ (Q a)) :=
  if hi : ∃ j, mixDir Ch f hy U j = i then mQuotOp Ch p m U a hi.choose else 0

private def w353_2_right (a : ℕ) (i : dir) : (E ⧸ rectIdeal p E a m) →+ (E ⧸ rectIdeal p E a m) :=
  if hi : (i : ℕ) < vars Ch (ofHom f) hy then eQuotOp Ch f hy p m a ⟨i, hi⟩ else 0

private theorem w353_2_atom_right_zero (a : ℕ) (z : U.data.completedModule ⧸ (Q a)) :
    w353_2_atom Ch f hy p m U s a z 0 = 0 := by
  let L := LocalizedModule.mkLinearMap (Submonoid.powers s) (mixT Ch f hy p m U a)
  let u : mixM Ch f hy p m U a := (1 : R) ⊗ₜ[A] z
  let F := L ∘ₗ TensorProduct.mk R (mixM Ch f hy p m U a) (mixE Ch f hy p m U a) u
  have h0 : ((1 : R) ⊗ₜ[B] (0 : E ⧸ rectIdeal p E a m) : mixE Ch f hy p m U a) = 0 :=
    TensorProduct.tmul_zero _ _
  exact (congrArg F h0).trans (map_zero F)

private theorem w353_2_atom_left_zero (a : ℕ) (w : E ⧸ rectIdeal p E a m) :
    w353_2_atom Ch f hy p m U s a 0 w = 0 := by
  let L := LocalizedModule.mkLinearMap (Submonoid.powers s) (mixT Ch f hy p m U a)
  let v : mixE Ch f hy p m U a := (1 : R) ⊗ₜ[B] w
  let F := L ∘ₗ (TensorProduct.mk R (mixM Ch f hy p m U a) (mixE Ch f hy p m U a)).flip v
  have h0 : ((1 : R) ⊗ₜ[A] (0 : U.data.completedModule ⧸ (Q a)) : mixM Ch f hy p m U a) = 0 :=
    TensorProduct.tmul_zero _ _
  exact (congrArg F h0).trans (map_zero F)

private theorem w353_2_atom_op (a : ℕ) (i : dir) (z : U.data.completedModule ⧸ (Q a))
    (w : E ⧸ rectIdeal p E a m) :
    let t := w353_2_atom Ch f hy p m U s a
    let u := w353_2_left Ch f hy p m U a i z
    let v := w353_2_right Ch f hy p m U a i w
    let ξ : R := algebraMap S R h * (show R from MvPolynomial.X i)
    levelOp Ch f hy p m U s a i (t z w) = t u w + ξ • t u v + t z v := by
  intro t u v ξ
  let T (x : U.data.completedModule ⧸ (Q a)) (y : E ⧸ rectIdeal p E a m) : mixT Ch f hy p m U a :=
    ((1 : R) ⊗ₜ[A] x) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] y)
  let L := LocalizedModule.mkLinearMap (Submonoid.powers s) (mixT Ch f hy p m U a)
  have hF := sw341_00_derivative_at_denominator_one s (scaling p i s) ξ (polyJackson p i)
    (w353_2_poly_one p i) (levelOp Ch f hy p m U s a i) (T z w)
    (T u w + ξ • T u v + T z v) ((exists_levelOp Ch f hy p m U s a i).exists.choose_spec 1 z w 0)
  refine hF.trans ?_
  exact (L.map_add _ _).trans (congrArg (· + L (T z v))
    ((L.map_add _ _).trans (congrArg (L (T u w) + ·) (L.map_smul ξ (T u v)))))

private theorem w353_2_right_one (a : ℕ) (i : dir) :
    w353_2_right Ch f hy p m U a i 1 = 0 := by
  rw [w353_2_right]
  split
  · rename_i hi
    have h1 := jackson_algebraMap p (idealAt Ch p (ofHom f) hy) ⟨i, hi⟩ 1
    rw [map_one, w353_2_poly_one, map_zero] at h1
    have he := eQuotOp_mk Ch f hy p m a ⟨i, hi⟩ 1
    rw [map_one, h1, map_zero] at he
    exact he
  · rfl

private theorem w353_2_a_apply (a : ℕ) (i : dir) (x : U.data.completedModule) :
    nLimProj Ch f hy p m U s a (nabla Ch f hy p m U s i (aCoeff Ch f hy p m U s x)) =
      w353_2_atom Ch f hy p m U s a (w353_2_left Ch f hy p m U a i (Submodule.Quotient.mk x)) 1 := by
  refine ((exists_nabla Ch f hy p m U s i).exists.choose_spec _ a).trans ?_
  refine (congrArg (levelOp Ch f hy p m U s a i)
    ((exists_aCoeff Ch f hy p m U s).exists.choose_spec x a)).trans ?_
  refine (w353_2_atom_op Ch f hy p m U s a i (Submodule.Quotient.mk x) 1).trans ?_
  simp only [w353_2_right_one, w353_2_atom_right_zero, smul_zero, add_zero]

end FactorDirections

/-- Paper: Complete Proposition A.4.1.11, p. 510 ("the two resulting maps of Aomoto–Jackson complexes").
The map `J^•(a) : K^M → J^N` induced by `a`: the variable `xⱼ` of `U` goes to the direction
`mixDir j`, so the coefficient of `dx_I` lands on the increasing reordering `K` of `mixDir ∘ I`,
with the sign of the reordering. -/
theorem exists_aComplex (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) :
    ∃! φ : U.complex ⟶ mixedComplex Ch f hy p m U s,
      (∀ (r : ℕ) (x : U.complex.X r) (I : Fin r ↪o Fin U.vars)
          (K : Fin r ↪o Fin (vars Ch (ofHom f) hy + U.data.arity)) (π : Equiv.Perm (Fin r)),
          (∀ t, K (π t) = mixDir Ch f hy U (I t)) →
            φ.f r x K = (Equiv.Perm.sign π : ℤ) • aCoeff Ch f hy p m U s (x I)) ∧
      ∀ (r : ℕ) (x : U.complex.X r) (K : Fin r ↪o Fin (vars Ch (ofHom f) hy + U.data.arity)),
        (∃ t, K t ∉ Set.range (mixDir Ch f hy U)) → φ.f r x K = 0 := by
  classical
  have hinj := w353_2_mixDir_injective Ch f hy U
  let v : Fin U.vars ↪ Fin (vars Ch (ofHom f) hy + U.data.arity) := ⟨mixDir Ch f hy U, hinj⟩
  refine w353_2_inclusion v (aCoeff Ch f hy p m U s) U.partialOp (nabla Ch f hy p m U s)
    U.partial_commute (nabla_commute Ch f hy p m U s) ?_ ?_
  · intro j x
    refine Subtype.ext (funext fun a ↦ ?_)
    refine (w353_2_a_apply Ch f hy p m U s a (v j) x).trans ?_
    have hj : ∃ k, mixDir Ch f hy U k = v j := ⟨j, rfl⟩
    have he : hj.choose = j := hinj hj.choose_spec
    dsimp only [w353_2_left]
    rw [dite_eq_left hj, he, mQuotOp_mk]
    exact ((exists_aCoeff Ch f hy p m U s).exists.choose_spec (U.partialOp j x) a).symm
  · intro i hi x
    refine Subtype.ext (funext fun a ↦ ?_)
    refine (w353_2_a_apply Ch f hy p m U s a i x).trans ?_
    have hn : ¬ ∃ k, mixDir Ch f hy U k = i := hi
    dsimp only [w353_2_left]
    rw [dite_eq_right hn, AddMonoidHom.zero_apply]
    exact w353_2_atom_left_zero Ch f hy p m U s a _

/-- Paper: Complete Proposition A.4.1.11, p. 510. `J^•(a) : K^M → J^N`. -/
def aComplex (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : U.complex ⟶ mixedComplex Ch f hy p m U s :=
  (exists_aComplex Ch f hy p m U s).exists.choose

section InitialDirections

private theorem w353_2_initial {M N : Type} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] {d : ℕ} (n : ℕ) (L : M →ₗ[S] N)
    (D : Fin d → M →ₗ[S] M) (D' : Fin (d+n) → N →ₗ[S] N)
    (c : ∀ i j, Function.Commute (D i) (D j)) (c' : ∀ i j, Function.Commute (D' i) (D' j))
    (hon : ∀ i x, D' (Fin.castAdd n i) (L x) = L (D i x))
    (hoff : ∀ i : Fin (d+n), d ≤ i.val → ∀ x, D' i (L x) = 0) :
    ∃! φ : ADII.jacksonComplex D c ⟶ ADII.jacksonComplex D' c',
      (∀ r (x : (Fin r ↪o Fin d) → M) (J : Fin r ↪o Fin d),
        φ.f r x (J.trans (Fin.castAddOrderEmb n)) = L (x J)) ∧
      ∀ r (x : (Fin r ↪o Fin d) → M) (K : Fin r ↪o Fin (d+n)),
        (∃ t, d ≤ (K t).val) → φ.f r x K = 0 := by
  let v : Fin d ↪ Fin (d+n) := ⟨Fin.castAdd n, Fin.castAdd_injective d n⟩
  have ho : ∀ i, i ∉ Set.range v → ∀ x, D' i (L x) = 0 := by
    intro i hi
    exact hoff i (le_of_not_gt fun h ↦ hi ⟨⟨i.val, h⟩, Fin.ext rfl⟩)
  obtain ⟨φ, ⟨hφ, h0⟩, -⟩ := w353_2_inclusion v L D D' c c' hon ho
  have h1 r (x : (Fin r ↪o Fin d) → M) (J : Fin r ↪o Fin d) :
      φ.f r x (J.trans (Fin.castAddOrderEmb n)) = L (x J) := by
    simpa only [Equiv.Perm.sign_one, Units.val_one, one_smul] using
      hφ r x J (J.trans (Fin.castAddOrderEmb n)) 1 (fun _ ↦ rfl)
  have h2 r (x : (Fin r ↪o Fin d) → M) (K : Fin r ↪o Fin (d+n))
      (h : ∃ t, d ≤ (K t).val) : φ.f r x K = 0 := by
    obtain ⟨t, ht⟩ := h
    refine h0 r x K ⟨t, ?_⟩
    rintro ⟨j, hj⟩
    rw [← hj] at ht
    exact (not_le.mpr j.isLt) ht
  refine ⟨φ, ⟨h1, h2⟩, ?_⟩
  rintro ψ ⟨hψ, hψ0⟩
  ext r : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  funext K
  by_cases h : ∀ t, (K t).val < d
  · let J := OrderEmbedding.ofStrictMono (fun t ↦ (⟨(K t).val, h t⟩ : Fin d))
      (fun _ _ hab ↦ K.strictMono hab)
    have he : K = J.trans (Fin.castAddOrderEmb n) := by ext t; rfl
    rw [he]
    exact (hψ r x J).trans (h1 r x J).symm
  · obtain ⟨t, ht⟩ := not_forall.mp h
    exact (hψ0 r x K ⟨t, le_of_not_gt ht⟩).trans (h2 r x K ⟨t, le_of_not_gt ht⟩).symm

private theorem w353_2_partial_one {V : Type} [CommRing V] [Algebra S V]
    (T : PolynomialPresentation V) (j : Fin T.vars) : T.partialOp j (T.coeff 1) = 0 := by
  have h1 : ADII.jacksonPolynomial j (1 : P[T.vars]) = 0 := by
    have hpow := ADII.jacksonPolynomial_X_pow j 0
    rw [pow_zero] at hpow
    rw [hpow, ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty, map_zero, zero_mul]
  have hz := localPartial_fraction j (1 : P[T.vars]) 1
  dsimp only at hz
  rw [IsLocalization.mk'_one, map_one, h1, IsLocalization.mk'_zero] at hz
  have hg : (T.data.generator (fun _ ↦ 0)).val = 1 := T.data.mixed_zero
  rw [PolynomialPresentation.coeff, one_smul, (T.partialOp_spec j).1]
  refine (congrArg T.data.toCompleted (Subtype.ext ?_)).trans (map_zero _)
  exact (congrArg (localPartial j) hg).trans hz

variable (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
  (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U)

private theorem w353_2_left_one (a : ℕ) (i : Fin (vars Ch (ofHom f) hy + U.data.arity)) :
    w353_2_left Ch f hy p m U a i (Submodule.Quotient.mk (U.coeff 1)) = 0 := by
  dsimp only [w353_2_left]
  split
  · rw [mQuotOp_mk, w353_2_partial_one, Submodule.Quotient.mk_zero]
  · rfl

private theorem w353_2_b_apply (a : ℕ) (i : Fin (vars Ch (ofHom f) hy + U.data.arity))
    (x : envelopeHPrec p (idealAt Ch p (ofHom f) hy) m) :
    nLimProj Ch f hy p m U s a (nabla Ch f hy p m U s i (bCoeff Ch f hy p m U s x)) =
      w353_2_atom Ch f hy p m U s a (Submodule.Quotient.mk (U.coeff 1))
        (w353_2_right Ch f hy p m U a i (x.val a)) := by
  refine ((exists_nabla Ch f hy p m U s i).exists.choose_spec _ a).trans ?_
  refine (congrArg (levelOp Ch f hy p m U s a i)
    ((exists_bCoeff Ch f hy p m U s).exists.choose_spec x a)).trans ?_
  refine (w353_2_atom_op Ch f hy p m U s a i (Submodule.Quotient.mk (U.coeff 1)) (x.val a)).trans ?_
  simp only [w353_2_left_one, w353_2_atom_left_zero, smul_zero, zero_add]

end InitialDirections

/-- Paper: Complete Proposition A.4.1.11, p. 510. The map `J^•(b) : J_{p,m}(P_(f), I_(f)) → J^N` induced
by `b`: the variables of `P_(f)` are the first directions of the mixed ambient. -/
theorem exists_bComplex (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) :
    ∃! φ : primeComplex Ch p m (ofHom f) hy ⟶ mixedComplex Ch f hy p m U s,
      (∀ (r : ℕ) (x : (primeComplex Ch p m (ofHom f) hy).X r) (J : Fin r ↪o Fin (vars Ch (ofHom f) hy)),
          φ.f r x (J.trans (Fin.castAddOrderEmb U.data.arity)) = bCoeff Ch f hy p m U s (x J)) ∧
      ∀ (r : ℕ) (x : (primeComplex Ch p m (ofHom f) hy).X r)
        (K : Fin r ↪o Fin (vars Ch (ofHom f) hy + U.data.arity)),
        (∃ t, vars Ch (ofHom f) hy ≤ (K t : ℕ)) → φ.f r x K = 0 := by
  let I := idealAt Ch p (ofHom f) hy
  refine w353_2_initial U.data.arity (bCoeff Ch f hy p m U s) (jacksonHPrec p I m)
    (nabla Ch f hy p m U s) (jacksonHPrec_commute p I m) (nabla_commute Ch f hy p m U s) ?_ ?_
  · intro j x
    refine Subtype.ext (funext fun a ↦ ?_)
    refine (w353_2_b_apply Ch f hy p m U s a (Fin.castAdd U.data.arity j) x).trans ?_
    refine Eq.trans ?_ ((exists_bCoeff Ch f hy p m U s).exists.choose_spec
      (jacksonHPrec p I m j x) a).symm
    apply congrArg (w353_2_atom Ch f hy p m U s a (Submodule.Quotient.mk (U.coeff 1)))
    have hj : (Fin.castAdd U.data.arity j).val < vars Ch (ofHom f) hy := j.isLt
    obtain ⟨y, hy'⟩ := Ideal.Quotient.mk_surjective (x.val a)
    dsimp only [w353_2_right]
    rw [dite_eq_left hj, ← hy', eQuotOp_mk]
    exact (jacksonHPrec_spec p I m j x a y hy'.symm).symm
  · intro i hi x
    refine Subtype.ext (funext fun a ↦ ?_)
    refine (w353_2_b_apply Ch f hy p m U s a i x).trans ?_
    dsimp only [w353_2_right]
    rw [dite_eq_right (not_lt.mpr hi), AddMonoidHom.zero_apply]
    exact w353_2_atom_right_zero Ch f hy p m U s a _

/-- Paper: Complete Proposition A.4.1.11, p. 510. `J^•(b)`. -/
def bComplex (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : primeComplex Ch p m (ofHom f) hy ⟶ mixedComplex Ch f hy p m U s :=
  (exists_bComplex Ch f hy p m U s).exists.choose

section Completion

open scoped Pointwise

private theorem sw341_00_span_smul_eq_bot {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (r : R) (hr : ∀ x : M, r • x = 0) :
    (Ideal.span {r}) • (⊤ : Submodule R M) = ⊥ := by
  rw [Submodule.ideal_span_singleton_smul]
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  obtain ⟨z, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x r _).mp hx
  rw [hr]
  exact Submodule.zero_mem _

private theorem sw341_00_isAdicComplete_pi {R : Type*} [CommRing R]
    {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (r : R) (hM : ∀ i, IsAdicComplete (Ideal.span {r}) (M i)) :
    IsAdicComplete (Ideal.span {r}) (∀ i, M i) := by
  have hfg : (Ideal.span {r} : Ideal R).FG := Submodule.fg_span_singleton r
  refine (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff hfg).mpr
    ⟨TauCeti.IsDerivedComplete.pi (fun i ↦
      (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff hfg).mp (hM i) |>.1), ⟨?_⟩⟩
  intro x hx
  funext i
  refine (hM i).toIsHausdorff.haus (x i) fun n ↦ ?_
  have mem := SModEq.sub_mem.mp (hx n)
  rw [sub_zero, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at mem
  obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp mem
  rw [SModEq.sub_mem, sub_zero, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨y i, Submodule.mem_top, congrFun hy i⟩

private theorem sw341_00_nLim_complete (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) :
    IsAdicComplete (Ideal.span {((p.val : ℕ) : S)}) (nLim Ch f hy p m U s) := by
  let R := Pmix Ch f hy p U
  let N := mixLevel Ch f hy p m U s
  let r : R := p.val
  let I : Ideal R := Ideal.span {r}
  let d : (∀ a, N a) →ₗ[R] (∀ a, N a) :=
    LinearMap.pi fun a ↦ LinearMap.proj a - mixStep Ch f hy p m U s a ∘ₗ
      LinearMap.proj (φ := N) (a + 1)
  have hker : nLim Ch f hy p m U s = LinearMap.ker d := by
    ext x
    rw [nLim, Submodule.mem_iInf, LinearMap.mem_ker]
    simp only [LinearMap.mem_ker]
    exact ⟨fun hx ↦ funext hx, fun hx a ↦ congrFun hx a⟩
  have hc (a : ℕ) : IsAdicComplete I (N a) := by
    apply TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := a)
    rw [Ideal.span_singleton_pow]
    apply sw341_00_span_smul_eq_bot
    intro x
    have hp : algebraMap S P[U.vars] ((p.val : S) ^ a) ∈ rectIdeal p P[U.vars] a m := by
      rw [map_pow, map_natCast]
      exact Ideal.subset_span (Set.mem_insert _ _)
    simpa only [map_pow, map_natCast, r] using sw341_00_level_annihilated Ch f hy p m U s a _ hp x
  letI : IsAdicComplete I (∀ a, N a) := sw341_00_isAdicComplete_pi r hc
  letI : IsScalarTower S R (nLim Ch f hy p m U s) := IsScalarTower.of_compHom _ _ _
  apply (IsAdicComplete.span_natCast_iff («S» := R) p.val).mpr
  change IsAdicComplete I (nLim Ch f hy p m U s)
  rw [hker]
  have hd : TauCeti.IsDerivedComplete I (∀ a, N a) := .of_isAdicComplete
  exact (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff
    (Submodule.fg_span_singleton r)).mpr ⟨hd.ker hd d, inferInstance⟩

private theorem sw341_00_complete_extend_toSm (p : Nat.Primes) (m : ℕ) (M : ModuleCat.{0} S)
    (hm : ∀ x : M, (h ^ m) • x = 0)
    (hM : IsAdicComplete (Ideal.span {((p.val : ℕ) : S)}) M) :
    IsAdicComplete (Ideal.span {((p.val : ℕ) : Sm m)})
      ((ModuleCat.extendScalars (algebraMap S (Sm m))).obj M) := by
  let V := (ModuleCat.extendScalars (algebraMap S (Sm m))).obj M
  let J : Ideal S := Ideal.span {h ^ m}
  letI : Module S V := Module.compHom V (algebraMap S (Sm m))
  letI : IsScalarTower S (Sm m) V := IsScalarTower.of_compHom _ _ _
  have hJ : J • (⊤ : Submodule S M) = ⊥ := sw341_00_span_smul_eq_bot _ hm
  let e : V ≃ₗ[S] M := (TensorProduct.quotTensorEquivQuotSMul M J).trans
    (Submodule.quotEquivOfEqBot _ hJ)
  letI : IsAdicComplete (Ideal.span {((p.val : ℕ) : S)}) M := hM
  exact (IsAdicComplete.span_natCast_iff («S» := Sm m) p.val).mp
    (IsAdicComplete.of_linearEquiv e.symm)

end Completion

/-- Paper: Complete Lemma A.4.2.21, p. 523. `J^N_{p,m}` is `p`-adically complete (a limit over `pᵃ`), so its
`p`-completion map is an isomorphism. -/
theorem isIso_pUnitC_mixedN (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : IsIso (pUnitC m p (mixedN Ch f hy p m U s)) := by
  let K := mixedComplex Ch f hy p m U s
  have hc : IsAdicComplete (Ideal.span {((p.val : ℕ) : S)}) (nLim Ch f hy p m U s) :=
    sw341_00_nLim_complete Ch f hy p m U s
  have hh (z : nLim Ch f hy p m U s) : (h ^ m) • z = 0 := by
    apply Subtype.ext
    funext a
    have ha : algebraMap S P[U.vars] (h ^ m) ∈ rectIdeal p P[U.vars] a m := by
      rw [map_pow]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    exact sw341_00_level_annihilated Ch f hy p m U s a _ ha (nLimProj Ch f hy p m U s a z)
  have hIso (r : ℕ) : IsIso ((pUnitC m p (mixedN Ch f hy p m U s)).f r) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    apply AdicCompletion.of_bijective_iff.mpr
    exact sw341_00_complete_extend_toSm p m (K.X r) (fun x ↦ funext fun i ↦ hh (x i))
      (sw341_00_isAdicComplete_pi (p.val : S) fun _ ↦ hc)
  exact @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ hIso

/-- Paper: Complete Lemma A.4.2.21, p. 523, displays (A.4.2.38). The map `J^M_{p,m} → J^N_{p,m}` induced by
`a`, on the `p`-completion `J^M_{p,m} = lim_a K^M_m/pᵃ` of the termwise model `K^M_m`. -/
def mixA (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : ((pCompletion m p).mapHomologicalComplex (.up ℕ)).obj ((toSmC m).obj U.complex) ⟶
    mixedN Ch f hy p m U s :=
  ((pCompletion m p).mapHomologicalComplex (.up ℕ)).map ((toSmC m).map (aComplex Ch f hy p m U s)) ≫
    @inv _ _ _ _ (pUnitC m p (mixedN Ch f hy p m U s)) (isIso_pUnitC_mixedN Ch f hy p m U s)

/-- Paper: Complete Lemma A.4.2.21, p. 523, display (A.4.2.38). The map `J^E_{p,m} → J^N_{p,m}` induced by `b`. -/
@[expose] def mixB (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : (toSmC m).obj (primeComplex Ch p m (ofHom f) hy) ⟶ mixedN Ch f hy p m U s :=
  (toSmC m).map (bComplex Ch f hy p m U s)

end Complex

/-! ### Displays (4.1.25)–(4.1.26): divided Newton coefficients and the Newton homotopy -/

section Newton

variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y)

/-- Paper: Complete Proposition A.4.1.11, p. 510. The copy `xᶜ` of the `c`th source coordinate in the chosen
factor (its image under the parameter lift `l` in `U`), as a direction of the mixed ambient. -/
@[expose] def xDir (hy : SpecialNonempty Y) (T : FramedPresentation (Ch.chart X))
    (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f)) (c : Fin (Ch.dim X)) : Fin (vars Ch (ofHom f) hy + U.data.arity) :=
  mixDir Ch f hy U (l.vars (T.coord c))

/-- Paper: Complete Proposition A.4.1.11, p. 510. The copy `yᶜ` of the `c`th source coordinate in the
primewise factor, as a direction of the mixed ambient. -/
@[expose] def yDir (hy : SpecialNonempty Y) (U : FramedPresentation (Ch.chart Y)) (c : Fin (Ch.dim X)) : Fin (vars Ch (ofHom f) hy + U.data.arity) :=
  Fin.castAdd _ (srcVar Ch f hy c)

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.25). The divided coefficients
`(yⁿ − xⁿ)/[n]_q · 1_N` and `W_n = ∏_{j<n}(y − qʲx)/[n]_q · 1_N` exist in `N/hᵐN` (and are unique,
`[n]_q` acting injectively by flatness), for every source coordinate pair and `n ≥ 1`; `1_N` is the
tensor of the two constant coefficients. -/
theorem exists_newton (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hs : IsDiagonalLift Ch f hy p U s)
    (c : Fin (Ch.dim X)) (n : ℕ+) :
    let x : Pmix Ch f hy p U := show Pmix Ch f hy p U from MvPolynomial.X (xDir Ch f hy T U l c)
    let y : Pmix Ch f hy p U := show Pmix Ch f hy p U from MvPolynomial.X (yDir Ch f hy U c)
    let one := bCoeff Ch f hy p m U s 1
    (∃! u : nLim Ch f hy p m U s, qInt n • u = (y ^ (n : ℕ) - x ^ (n : ℕ)) • one) ∧
    (∃! w : nLim Ch f hy p m U s, qInt n • w =
      (∏ j ∈ Finset.range n, (y - algebraMap S (Pmix Ch f hy p U) (Polynomial.X ^ j) * x)) • one) := by
  sorry

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.25). `(yⁿ − xⁿ)/[n]_q · 1_N`. -/
def newtonU (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hs : IsDiagonalLift Ch f hy p U s)
    (c : Fin (Ch.dim X)) (n : ℕ+) : nLim Ch f hy p m U s :=
  (exists_newton Ch f hy p m T U l s hs c n).1.exists.choose

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.25). `W_n = ∏_{j<n}(y − qʲx)/[n]_q · 1_N`. -/
def newtonW (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hs : IsDiagonalLift Ch f hy p U s)
    (c : Fin (Ch.dim X)) (n : ℕ+) : nLim Ch f hy p m U s :=
  (exists_newton Ch f hy p m T U l s hs c n).2.exists.choose

/-- Paper: Complete Lemma A.4.2.21, p. 523, display (A.4.2.40). The closed submodule of `N/hᵐN` generated by the
divided Newton coefficients of the pair `c` (closure for the limit topology: membership at every
level `a`; the ordinary completion of the mixed ambient acts at each level through a polynomial). -/
@[expose] def newtonSub (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hs : IsDiagonalLift Ch f hy p U s)
    (c : Fin (Ch.dim X)) : Submodule (Pmix Ch f hy p U) (nLim Ch f hy p m U s) :=
  ⨅ a : ℕ, ((Submodule.span (Pmix Ch f hy p U)
      (Set.range (newtonU Ch f hy p m T U l s hs c) ∪ Set.range (newtonW Ch f hy p m T U l s hs c))).map
        (nLimProj Ch f hy p m U s a)).comap (nLimProj Ch f hy p m U s a)

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.26), with the proof of Lemma 4.2.19, p. 53.
A homotopy `H` between two maps `L_m(R₁, g₁) → J^N_{p,m}` has Newton form: at this precision
it is a sum over the source coordinate pairs `(x_c, y_c)` of
pieces whose outputs contain neither `dx_c` nor `dy_c` and whose coefficients lie in the closed
submodule generated by the divided Newton coefficients of that pair. -/
@[expose] def IsNewton (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hs : IsDiagonalLift Ch f hy p U s)
    {φ ψ : lComplex m (Ch.chart X) ⟶ mixedN Ch f hy p m U s} (H : Homotopy φ ψ) :
    Prop :=
  ∃ G : Fin (Ch.dim X) → ∀ i j, (Ch.chart X).complex.X i ⟶ (mixedComplex Ch f hy p m U s).X j,
    (∀ i j, H.hom i j = (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).map (∑ c, G c i j)) ∧
    ∀ c i j (x : (Ch.chart X).complex.X i) (K : Fin j ↪o Fin (vars Ch (ofHom f) hy + U.data.arity)),
      (G c i j x) K ∈ newtonSub Ch f hy p m T U l s hs c ∧
      ((∃ t, K t = xDir Ch f hy T U l c ∨ K t = yDir Ch f hy U c) → (G c i j x) K = 0)

/-- Paper: Complete Proposition A.4.2.22, p. 524. Reduce both sides of the localized tensor
modulo the next smaller power of h at fixed p-precision. -/
@[expose] def mixLevelReduce (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (a : ℕ) :
    mixLevel Ch f hy p (m+1) U s a →ₗ[Pmix Ch f hy p U] mixLevel Ch f hy p m U s a :=
  let u : mixM Ch f hy p (m+1) U a →ₗ[Pmix Ch f hy p U] mixM Ch f hy p m U a :=
    LinearMap.baseChange (Pmix Ch f hy p U) (Submodule.factor
      (Submodule.smul_mono_left (rectIdeal_anti p P[U.vars] (le_refl a) (Nat.le_succ m))))
  let v : mixE Ch f hy p (m+1) U a →ₗ[Pmix Ch f hy p U] mixE Ch f hy p m U a :=
    LinearMap.baseChange (Pmix Ch f hy p U)
      (Ideal.Quotient.factorₐ (MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))
        (rectIdeal_anti p (envelopeAlg p (idealAt Ch p (ofHom f) hy))
          (le_refl a) (Nat.le_succ m))).toLinearMap
  (LocalizedModule.map (Submonoid.powers s) (TensorProduct.map u v)).restrictScalars (Pmix Ch f hy p U)

/-- Paper: Complete Proposition A.4.1.11, p. 510, and Proposition 4.2.20, p. 54. Choose the
reductions of one Newton homotopy, compatible at every rectangular level. -/
theorem exists_newtonTower (hy : SpecialNonempty Y) (p : Nat.Primes)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hs : IsDiagonalLift Ch f hy p U s) :
    ∃ H : ∀ m : ℕ, Homotopy ((toSmC m).map (jM1 T U l) ≫ pUnitC m p ((toSmC m).obj U.complex) ≫
        mixA Ch f hy p m U s)
      (lastObjectToSource m Ch (singleton X) (specialNonempty_of_hom f hy) ≫
        biprod.snd ≫ Pi.π _ p ≫ (toSmC m).map (faceHPrecStr Ch p m (sourceFace f) hy) ≫
          mixB Ch f hy p m U s),
      (∀ m, IsNewton Ch f hy p m T U l s hs (H m)) ∧
      ∃ G : ∀ m i j, (Ch.chart X).complex.X i ⟶ (mixedComplex Ch f hy p m U s).X j,
        (∀ m i j, (H m).hom i j =
          (ModuleCat.extendScalars.{0,0,0} (algebraMap S (Sm m))).map (G m i j)) ∧
        ∀ m a i j x I, mixLevelReduce Ch f hy p m U s a
          (nLimProj Ch f hy p (m+1) U s a (G (m+1) i j x I)) =
          nLimProj Ch f hy p m U s a (G m i j x I) := by sorry

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.26) (`a j^M_1 ≃ b j^E_1`). For a lift `s` of the
diagonal idempotent and `m ≥ 1`, the two source sections into `J^N_{p,m}` (through the chosen
factor and through the arithmetic graph) are homotopic by a homotopy of Newton form (the
permutation homotopy of Proposition 3.4.14 exchanging the copies `x_c, y_c`, whose Newton
expansion converges by the estimate on `W_n`). -/
theorem exists_newtonHomotopy (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U)
    (hm : 1 ≤ m) (hs : IsDiagonalLift Ch f hy p U s) :
    ∃ H : Homotopy ((toSmC m).map (jM1 T U l) ≫ pUnitC m p ((toSmC m).obj U.complex) ≫
        mixA Ch f hy p m U s)
      (lastObjectToSource m Ch (singleton X) (specialNonempty_of_hom f hy) ≫
        biprod.snd ≫ Pi.π _ p ≫ (toSmC m).map (faceHPrecStr Ch p m (sourceFace f) hy) ≫
          mixB Ch f hy p m U s),
      IsNewton Ch f hy p m T U l s hs H := by
  obtain ⟨H, hH, _⟩ := exists_newtonTower Ch f hy p T U l s hs
  exact ⟨H m, hH m⟩

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.26). The Newton homotopy `a j^M_1 ≃ b j^E_1`. -/
@[expose] def newtonHomotopy (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U)
    (_hm : 1 ≤ m) (hs : IsDiagonalLift Ch f hy p U s) :
    Homotopy ((toSmC m).map (jM1 T U l) ≫ pUnitC m p ((toSmC m).obj U.complex) ≫
        mixA Ch f hy p m U s)
      (lastObjectToSource m Ch (singleton X) (specialNonempty_of_hom f hy) ≫
        biprod.snd ≫ Pi.π _ p ≫ (toSmC m).map (faceHPrecStr Ch p m (sourceFace f) hy) ≫
          mixB Ch f hy p m U s) :=
  (exists_newtonTower Ch f hy p T U l s hs).choose m

/-- Paper: Complete Lemma A.4.2.21, p. 523. The chosen homotopy has Newton form. -/
theorem newtonHomotopy_spec (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hm : 1 ≤ m) (hs : IsDiagonalLift Ch f hy p U s) :
    IsNewton Ch f hy p m T U l s hs (newtonHomotopy Ch f hy p m T U l s hm hs) :=
  (exists_newtonTower Ch f hy p T U l s hs).choose_spec.1 m

end Newton

/-! ### Lemma 4.2.19 -/

section Mixed

variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y)

open scoped Classical ChangeOfRings in
/-- Paper: Complete Lemma A.4.2.21, p. 523. Ordinary evaluation on the whole mixed polynomial ambient.
Apply inverse Taylor to the coefficient, then evaluate both blocks on the last algebra. -/
@[expose] def IsMixedEval (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U)
    (e : mixedN Ch f hy p m U s ⟶ (ratCC m).obj ((dpFunctor m p).obj Y)) : Prop :=
  let n := vars Ch (ofHom f) hy + U.data.arity
  let g := Graph.identityChart n
  let ε : P[n] →ₐ[S] Y.ring := MvPolynomial.aeval
    (Fin.append (fun j ↦ aug Ch (ofHom f) hy (MvPolynomial.X j))
      (fun i ↦ U.data.ε (MvPolynomial.X (U.auxiliary i).val)))
  ∀ (r : ℕ) (I : Fin r ↪o Fin n) (b : P[n]),
    let c : Pmix Ch f hy p U := toSp p n b
    let x : (mixedComplex Ch f hy p m U s).X r :=
      fun J ↦ if J = I then c • bCoeff Ch f hy p m U s 1 else 0
    let y : g.complex.X r := fun J ↦ if J = I then algebraMap P[n] _ b else 0
    e.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] x) =
      (taylorEvalQ m g ≫ (ratCC m).map
        (dMap m ε ≫ pUnitC m p (dComplex m Y.ring))).f r
          ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y)

/-- Paper: Complete Lemma A.4.2.21, p. 523, displays (A.4.2.38)–(A.4.2.40). The conclusion of Lemma 4.2.19 for
the mixed data `(N, a, b, H)` at every prime and an integral representative `eM` of `m!ᵏ e^M_m`:
there are cochain evaluations `e_p : J^N_{p,m} → D_{p,m}(R₂)[1/p]` assembling into
`e^N_m : ∏_p J^N_{p,m} → W_m(R₂)` (4.2.39), through which the ordinary evaluations of `J^M_{p,m}`
(via `a`) and of `J^E_{p,m}` (via `b`) factor, which annihilate the specified homotopy `H`, and which
have no denominator for `p > m` and a bounded power of `p` as denominator for `p ≤ m`. -/
@[expose] def MixedConclusion (hy : SpecialNonempty Y) (m : ℕ) (M : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (k : ℕ)
    (eM : M ⟶ (dFunctor m).obj Y)
    (N : Nat.Primes → CochainComplex (ModuleCat.{0} (Sm m)) ℕ)
    (ordinary : ∀ p, (N p ⟶ (ratCC m).obj ((dpFunctor m p).obj Y)) → Prop)
    (a : ∀ p, ((pCompletion m p).mapHomologicalComplex (.up ℕ)).obj M ⟶ N p)
    (b : ∀ p, (toSmC m).obj (primeComplex Ch p m (ofHom f) hy) ⟶ N p)
    (j : lComplex m (Ch.chart X) ⟶ M)
    (H : ∀ p, Homotopy (j ≫ pUnitC m p M ≫ a p)
      (lastObjectToSource m Ch (singleton X) (specialNonempty_of_hom f hy) ≫
        biprod.snd ≫ Pi.π _ p ≫ (toSmC m).map (faceHPrecStr Ch p m (sourceFace f) hy) ≫ b p)) : Prop :=
  ∃ (e : ∀ p, N p ⟶ (ratCC m).obj ((dpFunctor m p).obj Y))
    (E : ∏ᶜ N ⟶ wComplex m Y),
    (E ≫ piComparison (ratCC m) (fun p ↦ (dpFunctor m p).obj Y) = Limits.Pi.map e) ∧
    ∀ p, ordinary p (e p) ∧ ((m.factorial ^ k : ℕ) : ℤ) • (a p ≫ e p) =
          ((pCompletion m p).mapHomologicalComplex (.up ℕ)).map eM ≫ ratUnitC m _ ∧
      b p ≫ e p = evalSm m Ch p (ofHom f) hy ∧
      (∀ i j, (H p).hom i j ≫ (e p).f j = 0) ∧
      ∃ (n : ℕ) (u : N p ⟶ (dpFunctor m p).obj Y),
        (m < p.val → n = 0) ∧ (((p.val ^ n : ℕ) : ℤ) • e p = u ≫ ratUnitC m _)

end Mixed

end

-- The following helpers use the privately imported mixed evaluation lemmas.
section EvaluationProof
variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y)

open MixedProof
open scoped Classical ChangeOfRings

section
variable (aF : MixedProof.Situation Y) (p : Nat.Primes) (m : ℕ)
variable
  (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
  (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
  (s : Pmix Ch f aF.nonempty p U)
local notation "nn" => vars Ch (ofHom f) aF.nonempty + U.data.arity
local notation "R" => Pmix Ch f aF.nonempty p U
local notation "V" => nLim Ch f aF.nonempty p m U s

private def mixSp : P[nn] →ₐ[S] R := toSp p nn

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.25).
The two defining equations for the divided Newton coefficients. -/
private def NewtonEq (hs : IsDiagonalLift Ch f aF.nonempty p U s) : Prop :=
  ∀ c (r : ℕ+),
         let x : R := MvPolynomial.X (xDir Ch f aF.nonempty T U l c)
         let y : R := MvPolynomial.X (yDir Ch f aF.nonempty U c)
         qInt (r : ℕ+) • newtonU Ch f aF.nonempty p m T U l s hs c r =
          (y ^ (r:ℕ) - x ^ (r:ℕ)) • bCoeff Ch f aF.nonempty p m U s 1 ∧
         qInt (r : ℕ+) • newtonW Ch f aF.nonempty p m T U l s hs c r =
          (∏ a ∈ Finset.range r, (y - algebraMap S R (Polynomial.X ^ a) * x)) • bCoeff Ch f aF.nonempty p m U s 1

-- Away from the two exchanged directions the numerator evaluates to zero.
-- Both the scalar denominator and the q-integer act injectively on the target.
private theorem kill_divided {W : Type} [AddCommGroup W] [Module S W] [Module.IsTorsionFree ℤ W]
    (hw : ∀ w : W, h^m • w = 0) (F : V →ₗ[S] W) (r : ℕ+) (v : V)
    (b : P[nn]) (hv : qInt r • v = (mixSp Ch f aF p U b) • bCoeff Ch f aF.nonempty p m U s 1)
    (hb : ∀ d : P[nn], F ((mixSp Ch f aF p U (b*d)) • bCoeff Ch f aF.nonempty p m U s 1) = 0)
    (c : R) : F (c • v) = 0 := by
  obtain ⟨z,d,hz,hd⟩ := clear_base p c
  have hn : Function.Injective (fun w : W ↦ ((r : ℕ) : S) • w) := by
    have : HasUniqueDiv W := HasUniqueDiv.of_isTorsionFree ℤ W
    intro x y he
    simp only [Nat.cast_smul_eq_nsmul] at he
    exact nsmul_right_injective r.ne_zero he
  apply qInt_regular_of_nat_regular m r hw hn
  dsimp only
  rw [smul_zero, ← map_smul]
  have hcomm : qInt r • (c • v) = c • (qInt r • v) :=
    smul_comm (algebraMap S R (qInt r)) c v
  rw [hcomm, hv]
  apply smul_right_injective W hz
  dsimp only
  rw [smul_zero, ← map_zsmul, ← smul_assoc z c]
  have hd' : z • c = (mixSp Ch f aF p U d) := hd
  have he : (mixSp Ch f aF p U (b*d)) = (mixSp Ch f aF p U d) * (mixSp Ch f aF p U b) :=
    (map_mul (mixSp Ch f aF p U) b d).trans (mul_comm _ _)
  rw [hd', ← mul_smul, ← he, hb]

private theorem kill_generators (hs : IsDiagonalLift Ch f aF.nonempty p U s)
    (hdiv : NewtonEq Ch f aF p m T U l s hs) {W : Type} [AddCommGroup W] [Module S W] [Module.IsTorsionFree ℤ W]
    (hw : ∀ w : W, h^m • w = 0) (F : V →ₗ[S] W) (c : Fin (Ch.dim X))
    {j : ℕ} (K : Fin j ↪o Fin nn)
    (hK : ∀ t, K t ≠ xDir Ch f aF.nonempty T U l c ∧ K t ≠ yDir Ch f aF.nonempty U c)
    (ε : P[nn] →ₐ[S] Y.ring)
    (hε : ε (MvPolynomial.X (xDir Ch f aF.nonempty T U l c)) = ε (MvPolynomial.X (yDir Ch f aF.nonempty U c)))
    (hF : ∀ b : P[nn], rmLocMap ε m (taylorSetInv (Graph.identityChart nn) m K
        (rmLocOf _ m (rmMk _ m b))) = 0 → F ((mixSp Ch f aF p U b) • bCoeff Ch f aF.nonempty p m U s 1) = 0)
    (z : V) (hz : z ∈ Set.range (newtonU Ch f aF.nonempty p m T U l s hs c) ∪
      Set.range (newtonW Ch f aF.nonempty p m T U l s hs c)) (d : R) : F (d • z) = 0 := by
  let i := xDir Ch f aF.nonempty T U l c
  let k := yDir Ch f aF.nonempty U c
  let x : P[nn] := MvPolynomial.X i
  let y : P[nn] := MvPolynomial.X k
  have hX (t : Fin nn) : mixSp Ch f aF p U (MvPolynomial.X t) = (show R from MvPolynomial.X t) :=
    MvPolynomial.map_X _ _
  rcases hz with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · refine kill_divided Ch f aF p m U s hw F r _ (y^(r:ℕ) - x^(r:ℕ)) ?_
      (fun b ↦ hF _ (eval_num_zero Y m ε K i k hK hε r b).1) d
    simp only [x, y, map_sub, map_pow, hX]
    exact (hdiv c r).1
  · refine kill_divided Ch f aF p m U s hw F r _
      (∏ a ∈ Finset.range r, (y - algebraMap S P[nn] (Polynomial.X ^ a) * x)) ?_
      (fun b ↦ hF _ (eval_num_zero Y m ε K i k hK hε r b).2) d
    simp only [x, y, map_prod, map_sub, map_mul, hX, AlgHom.commutes]
    exact (hdiv c r).2

private def mix_single (j : ℕ) (K : Fin j ↪o Fin nn) :
    V →ₗ[S] (mixedComplex Ch f aF.nonempty p m U s).X j :=
  { toFun := fun v J ↦ if J = K then v else 0
    map_add' := by
      intro a b
      funext J
      change (if J = K then a + b else 0) = (if J = K then a else 0) + (if J = K then b else 0)
      split <;> simp only [add_zero]
    map_smul' := by
      intro t a
      funext J
      change (if J = K then t • a else 0) = t • (if J = K then a else 0)
      split <;> simp only [smul_zero] }

private theorem ite_decidable_eq {B : Type} (P : Prop) (x y : B) {d₁ d₂ : Decidable P} :
    @ite B P d₁ x y = @ite B P d₂ x y := by
  rw [Subsingleton.elim d₁ d₂]

-- The Newton condition places each coefficient in the closure of the span
-- of the two divided families. Use the continuous integral representative to
-- pass from the generators to this closure.
private theorem mixed_kills_piece (hs : IsDiagonalLift Ch f aF.nonempty p U s)
    (hdiv : NewtonEq Ch f aF p m T U l s hs)
    (e : mixedN Ch f aF.nonempty p m U s ⟶ (ratCC m).obj ((dpFunctor m p).obj Y))
    (he : IsMixedEval Ch f aF.nonempty p m U s e)
    (u : mixedN Ch f aF.nonempty p m U s ⟶ (dpFunctor m p).obj Y)
    (n : ℕ) (hu : ((p.val ^ n : ℕ) : ℤ) • e = u ≫ ratUnitC m _)
    (c : Fin (Ch.dim X)) (j : ℕ) (K : Fin j ↪o Fin nn)
    (hc : ∀ b, ∃ a, ∀ v : V, nLimProj Ch f aF.nonempty p m U s a v = 0 →
      (u.f j ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (mix_single Ch f aF p m U s j K v)) :
        AdicCompletion (Ideal.span {(p.val : Sm m)}) ((dComplex m Y.ring).X j)).val b = 0)
    (v : V) (hv : v ∈ newtonSub Ch f aF.nonempty p m T U l s hs c)
    (hK : ∀ t, K t ≠ xDir Ch f aF.nonempty T U l c ∧ K t ≠ yDir Ch f aF.nonempty U c) :
    e.f j ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (mix_single Ch f aF p m U s j K v)) = 0 := by
  let M := (dComplex m Y.ring).X j
  let W := ((resC m).obj ((dpFunctor m p).obj Y)).X j
  let I := Ideal.span {(p.val : Sm m)}
  have : Module.IsTorsionFree ℤ M := forms_torsionFree Y m j
  have ht : Module.IsTorsionFree ℤ W := completion_torsionFree («R» := Sm m) (M := M) p
  have hw (w : W) : h^m • w = 0 := by
    have hz : algebraMap S (Sm m) (h^m) = 0 := by
      rw [← RingHom.mem_ker, ker_algebraMap_Sm]
      exact Ideal.subset_span rfl
    let w' : AdicCompletion I M := w
    exact (congrArg (fun r : Sm m ↦ r • w') hz).trans (zero_smul _ _)
  let F : V →ₗ[S] W :=
    ((toSmUnitC m (mixedComplex Ch f aF.nonempty p m U s) ≫ (resC m).map u).f j).hom.comp
      (mix_single Ch f aF p m U s j K)
  let ε : P[nn] →ₐ[S] Y.ring := MvPolynomial.aeval
    (Fin.append (fun k ↦ aug Ch (ofHom f) aF.nonempty (MvPolynomial.X k))
      (fun i ↦ U.data.ε (MvPolynomial.X (U.auxiliary i).val)))
  let E (x : V) := e.f j ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (mix_single Ch f aF p m U s j K x))
  have hscale (x : V) : ((p.val^n : ℕ) : ℤ) • E x =
      (ratUnit m).app (((dpFunctor m p).obj Y).X j) (F x) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hu j))
      ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (mix_single Ch f aF p m U s j K x))
  have hF (b : P[nn]) (hb : rmLocMap ε m (taylorSetInv (Graph.identityChart nn) m K
      (rmLocOf _ m (rmMk _ m b))) = 0) :
      F ((mixSp Ch f aF p U b) • bCoeff Ch f aF.nonempty p m U s 1) = 0 := by
    have he0 : E ((mixSp Ch f aF p U b) • bCoeff Ch f aF.nonempty p m U s 1) = 0 :=
      by
        have he' := he j K b
        dsimp only at he'
        have hh := eval_taylor_zero Y p m ε K b hb
        dsimp only at hh
        refine Eq.trans ?_ (he'.trans hh)
        refine congrArg (fun v : (mixedComplex Ch f aF.nonempty p m U s).X j ↦
          e.f j ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] v)) ?_
        funext J
        exact ite_decidable_eq _ _ _
    have ht' : Module.IsTorsionFree ℤ (((dpFunctor m p).obj Y).X j) := ht
    have ha := hscale (mixSp Ch f aF p U b • bCoeff Ch f aF.nonempty p m U s 1)
    rw [he0, smul_zero] at ha
    exact rat_unit_injective m (((dpFunctor m p).obj Y).X j) _ ha.symm
  have hz : F v = 0 := by
    refine closure_annihilate (nLimProj Ch f aF.nonempty p m U s)
      (fun b ↦ (AdicCompletion.eval I M b).toAddMonoidHom) F.toAddMonoidHom _
      (fun w h ↦ AdicCompletion.ext fun b ↦ h b) hc ?_ v hv
    exact kill_generators Ch f aF p m T U l s hs hdiv hw F c K hK ε (mix_aug_pairs Ch f aF.nonempty T U l c) hF
  apply tensor_zsmul_injective (AdicCompletion I M) (pow_pos p.property.pos n)
  have heq := hscale v
  rw [hz] at heq
  have heq' : ((p.val^n : ℕ) : ℤ) • E v = 0 :=
    heq.trans (map_zero ((ratUnit m).app (((dpFunctor m p).obj Y).X j)).hom)
  exact heq'.trans (smul_zero ((p.val^n : ℕ) : ℤ)).symm
end

section
private theorem single_sum {J M : Type} [Fintype J] [DecidableEq J] [AddCommGroup M]
    (g : J → M) (i : J) : g i = ∑ k, if i = k then g k else 0 := by
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

-- Split the homotopy into its coordinate pieces and then into single
-- exterior components. Terms containing either exchanged direction vanish
-- by the support condition in `IsNewton`.
private theorem newton_homotopy_annihilate (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hm : 1 ≤ m) (hs : IsDiagonalLift Ch f hy p U s)
    (e : mixedN Ch f hy p m U s ⟶ (ratCC m).obj ((dpFunctor m p).obj Y))
    (hc : ∀ (c : Fin (Ch.dim X)) (j : ℕ)
      (K : Fin j ↪o Fin (vars Ch (ofHom f) hy + U.data.arity)) (v : nLim Ch f hy p m U s),
        v ∈ newtonSub Ch f hy p m T U l s hs c →
        (∀ t, K t ≠ xDir Ch f hy T U l c ∧ K t ≠ yDir Ch f hy U c) →
        e.f j ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (mix_single Ch f (MixedProof.Situation.mk hy) p m U s j K v)) = 0) :
    ∀ i j, (newtonHomotopy Ch f hy p m T U l s hm hs).hom i j ≫ e.f j = 0 := by
  obtain ⟨G, hG, hN⟩ := newtonHomotopy_spec Ch f hy p m T U l s hm hs
  intro i j
  rw [hG]
  let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))
  let φ : F.obj ((mixedComplex Ch f hy p m U s).X j) ⟶
      ((ratCC m).obj ((dpFunctor m p).obj Y)).X j := e.f j
  let L := (toSmUnitC m (mixedComplex Ch f hy p m U s) ≫ (resC m).map e).f j
  change F.map (∑ c, G c i j) ≫ φ = 0
  have hG' (c : Fin (Ch.dim X)) : F.map (G c i j) ≫ φ = 0 := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change L (G c i j x) = 0
    let J := Fin j ↪o Fin (vars Ch (ofHom f) hy + U.data.arity)
    let A := (mixedComplex Ch f hy p m U s).X j
    let g (K : J) := mix_single Ch f (MixedProof.Situation.mk hy) p m U s j K
    have hv : G c i j x = ∑ K : J, g K (G c i j x K) := by
      funext I
      have h := map_sum (LinearMap.proj (R := S) (φ := fun _ : J ↦ nLim Ch f hy p m U s) I)
        (fun K : J ↦ g K (G c i j x K)) Finset.univ
      refine Eq.trans ?_ h.symm
      change G c i j x I = ∑ K : J, if I = K then G c i j x K else 0
      exact single_sum (M := ↥(nLim Ch f hy p m U s)) (G c i j x) I
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    obtain ⟨hmem, hzero⟩ := hN c i j x K
    by_cases hbad : ∃ t, K t = xDir Ch f hy T U l c ∨ K t = yDir Ch f hy U c
    · rw [hzero hbad, map_zero, map_zero]
    · exact hc c j K _ hmem fun t ↦ ⟨fun h ↦ hbad ⟨t, Or.inl h⟩,
        fun h ↦ hbad ⟨t, Or.inr h⟩⟩
  have : F.Additive := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).left_adjoint_additive
  rw [Functor.map_sum, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun c _ ↦ hG' c
end

private theorem mixed_of_continuous_primewise
    (hy : SpecialNonempty Y) (m : ℕ) (T : FramedPresentation (Ch.chart X))
    (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : ∀ p, Pmix Ch f hy p U) (hs : ∀ p, IsDiagonalLift Ch f hy p U (s p)) (hm : 1 ≤ m)
    (k : ℕ) (eM : (toSmC m).obj U.complex ⟶ (dFunctor m).obj Y)
    (heq : ∀ p, NewtonEq Ch f (MixedProof.Situation.mk hy) p m T U l (s p) (hs p))
    (he : ∀ p, ∃ e : mixedN Ch f hy p m U (s p) ⟶ (ratCC m).obj ((dpFunctor m p).obj Y),
      IsMixedEval Ch f hy p m U (s p) e ∧
      ((m.factorial ^ k : ℕ) : ℤ) • (mixA Ch f hy p m U (s p) ≫ e) =
        ((pCompletion m p).mapHomologicalComplex (.up ℕ)).map eM ≫ ratUnitC m _ ∧
      mixB Ch f hy p m U (s p) ≫ e = evalSm m Ch p (ofHom f) hy ∧
      ∃ (n : ℕ) (u : mixedN Ch f hy p m U (s p) ⟶ (dpFunctor m p).obj Y),
        (m < p.val → n = 0) ∧ (((p.val ^ n : ℕ) : ℤ) • e = u ≫ ratUnitC m _) ∧
        ∀ j (K : Fin j ↪o Fin (vars Ch (ofHom f) hy + U.data.arity)) (b : ℕ), ∃ a,
          ∀ v : nLim Ch f hy p m U (s p), nLimProj Ch f hy p m U (s p) a v = 0 →
            (u.f j ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
              (mix_single Ch f (MixedProof.Situation.mk hy) p m U (s p) j K v)) :
              AdicCompletion (Ideal.span {(p.val : Sm m)}) ((dComplex m Y.ring).X j)).val b = 0) :
    MixedConclusion Ch f hy m ((toSmC m).obj U.complex) k eM
      (fun p ↦ mixedN Ch f hy p m U (s p)) (fun p ↦ IsMixedEval Ch f hy p m U (s p))
      (fun p ↦ mixA Ch f hy p m U (s p))
      (fun p ↦ mixB Ch f hy p m U (s p)) ((toSmC m).map (jM1 T U l))
      (fun p ↦ newtonHomotopy Ch f hy p m T U l (s p) hm (hs p)) := by
  choose e he using he
  obtain ⟨E,hE⟩ := assemble_product m Y (fun p ↦ mixedN Ch f hy p m U (s p)) e (fun p ↦ by
    obtain ⟨n,u,hn,hu,_⟩ := (he p).2.2.2
    exact ⟨n,u,hn,hu⟩)
  refine ⟨e,E,hE,fun p ↦ ?_⟩
  obtain ⟨ho,ha,hb,n,u,hn,hu,hc⟩ := he p
  refine ⟨ho,ha,hb,?_,n,u,hn,hu⟩
  apply newton_homotopy_annihilate Ch f hy p m T U l (s p) hm (hs p) (e p)
  intro c j K
  exact mixed_kills_piece Ch f (MixedProof.Situation.mk hy) p m T U l (s p) (hs p) (heq p) (e p) ho u n hu c j K (hc j K)

private theorem jackson_toSp (p : Nat.Primes) {e : ℕ} (i : Fin e) (b : P[e]) :
    polyJackson p i (toSp p e b) = toSp p e (ADII.jacksonPolynomial i b) := by
  have : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors _ (mix_denoms_le p)
  have hX (j : Fin e) : toSp p e (MvPolynomial.X j) = MvPolynomial.X j := by
    rw [toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
  have hC (s : S) : toSp p e (MvPolynomial.C s) = algebraMap S (MvPolynomial (Fin e) (Sp p)) s :=
    (toSp p e).commutes s
  have hs : ((scaling p i).restrictScalars S).comp (toSp p e) =
      (toSp p e).comp (ADII.jacksonShift i) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hX,
      scaling, ADII.jacksonShift, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    split_ifs
    · rw [map_mul, hC, hX]
    · rw [hX]
  have hb := AlgHom.congr_fun hs b
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.comp_apply] at hb
  apply mul_left_cancel₀ (mix_hX_ne p i)
  rw [polyJackson_spec, hb, ← map_sub, ← ADII.jacksonPolynomial_difference, map_mul, map_mul, hC, hX]

private theorem derivative_constant {R T : Type} [CommRing R] [AddCommGroup T] [Module R T]
    (s sc ξ c : R) (δ : R → R) (hδ : δ 1 = 0)
    (F : LocalizedModule (Submonoid.powers s) T →+ LocalizedModule (Submonoid.powers s) T)
    (t dt : T)
    (hF : (sc ^ (0 : ℕ) * s ^ (0 : ℕ)) •
        F (LocalizedModule.mk (c • t) (⟨s ^ (0 : ℕ), 0, rfl⟩ : Submonoid.powers s)) =
      LocalizedModule.mk (s ^ (0 : ℕ) • (δ c • (t + ξ • dt) + c • dt) -
        δ (s ^ (0 : ℕ)) • c • t) 1) (hdt : dt = 0) :
    F (c • LocalizedModule.mk t 1) = δ c • LocalizedModule.mk t 1 := by
  have hden : (⟨s ^ (0 : ℕ), 0, rfl⟩ : Submonoid.powers s) = 1 := Subtype.ext (pow_zero s)
  rw [hden, hdt] at hF
  let L := LocalizedModule.mkLinearMap (Submonoid.powers s) T
  change F (c • L t) = δ c • L t
  rw [← L.map_smul, ← L.map_smul]
  simp only [pow_zero, mul_one, one_smul, hδ, zero_smul, smul_zero, add_zero, sub_zero] at hF
  exact hF

section
variable (aF : MixedProof.Situation Y) (p : Nat.Primes) (m : ℕ)
variable (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f aF.nonempty p U)
local notation "R" => Pmix Ch f aF.nonempty p U
local notation "A" => P[U.vars]
local notation "B" => MvPolynomial (Fin (vars Ch (ofHom f) aF.nonempty)) (Sp p)
local notation "E" => envelopeAlg p (idealAt Ch p (ofHom f) aF.nonempty)
local notation "Q" a => (rectIdeal p A a m) • (⊤ : Submodule A U.data.completedModule)
local notation "π" => nLimProj Ch f aF.nonempty p m U s
local notation "nn" => vars Ch (ofHom f) aF.nonempty + U.data.arity
local notation "u₁" => bCoeff Ch f aF.nonempty p m U s 1
local notation "δ" => nabla Ch f aF.nonempty p m U s

private theorem unit_projection (a : ℕ) :
    π a u₁ = w353_2_atom Ch f aF.nonempty p m U s a (Submodule.Quotient.mk (U.coeff 1)) 1 :=
  (exists_bCoeff Ch f aF.nonempty p m U s).exists.choose_spec 1 a

private theorem unit_derivative_zero (i : Fin nn) (a : ℕ) :
    let z : U.data.completedModule ⧸ (Q a) := Submodule.Quotient.mk (U.coeff 1)
    let T (x : U.data.completedModule ⧸ (Q a)) (y : E ⧸ rectIdeal p E a m) : mixT Ch f aF.nonempty p m U a :=
      ((1 : R) ⊗ₜ[A] x) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] y)
    let u := w353_2_left Ch f aF.nonempty p m U a i z
    let v := w353_2_right Ch f aF.nonempty p m U a i 1
    let ξ := algebraMap S R h * (show R from MvPolynomial.X i)
    T u 1 + ξ • T u v + T z v = 0 := by
  intro z T u v ξ
  have hu : u = 0 := w353_2_left_one Ch f aF.nonempty p m U a i
  have hv : v = 0 := w353_2_right_one Ch f aF.nonempty p m U a i
  rw [hu,hv]
  have h₁ (x) : T 0 x = 0 := by
    let v : mixE Ch f aF.nonempty p m U a := (1 : R) ⊗ₜ[B] x
    let F := (TensorProduct.mk R (mixM Ch f aF.nonempty p m U a) (mixE Ch f aF.nonempty p m U a)).flip v
    exact (congrArg F (TensorProduct.tmul_zero _ (1 : R))).trans (map_zero F)
  have h₂ : T z 0 = 0 := by
    let v : mixM Ch f aF.nonempty p m U a := (1 : R) ⊗ₜ[A] z
    let F := TensorProduct.mk R (mixM Ch f aF.nonempty p m U a) (mixE Ch f aF.nonempty p m U a) v
    exact (congrArg F (TensorProduct.tmul_zero _ (1 : R))).trans (map_zero F)
  rw [h₁, h₁, h₂, smul_zero, add_zero, add_zero]
private theorem nabla_unit (i : Fin nn) (a : ℕ) (c : R) :
    levelOp Ch f aF.nonempty p m U s a i (c • π a u₁) =
      (show R from polyJackson p i c) • π a u₁ := by
  let z : U.data.completedModule ⧸ (Q a) := Submodule.Quotient.mk (U.coeff 1)
  let T (x : U.data.completedModule ⧸ (Q a)) (y : E ⧸ rectIdeal p E a m) : mixT Ch f aF.nonempty p m U a :=
    ((1 : R) ⊗ₜ[A] x) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] y)
  let u := w353_2_left Ch f aF.nonempty p m U a i z
  let v := w353_2_right Ch f aF.nonempty p m U a i 1
  let ξ := algebraMap S R h * (show R from MvPolynomial.X i)
  rw [unit_projection Ch f aF p m U s a]
  refine derivative_constant s (scaling p i s) ξ c (polyJackson p i)
    (w353_2_poly_one p i) (levelOp Ch f aF.nonempty p m U s a i) (T z 1)
    (T u 1 + ξ • T u v + T z v) ((exists_levelOp Ch f aF.nonempty p m U s a i).exists.choose_spec c z 1 0)
    (unit_derivative_zero Ch f aF p m U i a)

private theorem nabla_poly (i : Fin nn) (b : P[nn]) :
    δ i ((show R from toSp p nn b) • u₁) = (show R from toSp p nn (ADII.jacksonPolynomial i b)) • u₁ := by
  refine Subtype.ext (funext fun a ↦ ?_)
  refine ((exists_nabla Ch f aF.nonempty p m U s i).exists.choose_spec _ a).trans ?_
  change levelOp Ch f aF.nonempty p m U s a i ((show R from toSp p nn b) • π a u₁) =
    (show R from toSp p nn (ADII.jacksonPolynomial i b)) • π a u₁
  exact (nabla_unit Ch f aF p m U s i a _).trans
    (congrArg (fun c : R ↦ c • π a u₁) (jackson_toSp p i b))
end

section
variable (aF : MixedProof.Situation Y) (p : Nat.Primes) (m : ℕ)
variable (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f aF.nonempty p U)
local notation "R" => Pmix Ch f aF.nonempty p U
local notation "A" => P[U.vars]
local notation "B" => MvPolynomial (Fin (vars Ch (ofHom f) aF.nonempty)) (Sp p)
local notation "E" => envelopeAlg p (idealAt Ch p (ofHom f) aF.nonempty)
local notation "V" => nLim Ch f aF.nonempty p m U s
local notation "H" => envelopeHPrec p (idealAt Ch p (ofHom f) aF.nonempty) m
local notation "π" => nLimProj Ch f aF.nonempty p m U s
local notation "nn" => vars Ch (ofHom f) aF.nonempty + U.data.arity
local notation "u₁" => bCoeff Ch f aF.nonempty p m U s 1
local notation "ε" => mixedAugment Ch f aF U
local notation "J" => mixedComplex Ch f aF.nonempty p m U s
local notation "N" => mixedN Ch f aF.nonempty p m U s
local notation "Dp" => Functor.obj (dpFunctor m p) Y
local notation "D" => dComplex m Y.ring
local notation "pI" => Ideal.span {(p.val : Sm m)}

private theorem a_eval
    (e : N ⟶ (ratCC m).obj Dp)
    (hv : ∀ r I b, e.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
      (single I ((show R from toSp p nn b) • u₁) : (J).X r)) = polyValue m p Y ε I b)
    (r : ℕ) (I : Fin r ↪o Fin U.vars) (b : A) :
    (((toSmC m).map (aComplex Ch f aF.nonempty p m U s)) ≫ e).f r
      ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (single I (U.coeff b) : U.complex.X r)) =
          polyValue m p Y U.data.ε I b := by
  let v : Fin U.vars ↪ Fin nn := ⟨mixDir Ch f aF.nonempty U, w353_2_mixDir_injective Ch f aF.nonempty U⟩
  let x : U.complex.X r := single I (U.coeff b)
  let y := (aComplex Ch f aF.nonempty p m U s).f r x
  let L := aCoeff Ch f aF.nonempty p m U s
  have hs := (exists_aComplex Ch f aF.nonempty p m U s).exists.choose_spec
  have hh : ∃ (K : Fin r ↪o Fin nn) (σ : Equiv.Perm (Fin r)),
      (∀ t, K (σ t) = v (I t)) ∧ y = (Equiv.Perm.sign σ : ℤ) • single K (L (U.coeff b)) := by
    apply push_single v I
    · intro K σ hσ
      have hi : x I = U.coeff b := (single_apply I _ I).trans (ite_eq_left rfl)
      exact (hs.1 r x I K σ hσ).trans (congrArg (fun z ↦ (Equiv.Perm.sign σ : ℤ) • L z) hi)
    · intro K hn
      by_cases h : ∀ t, K t ∈ Set.range v
      · obtain ⟨I',σ,hσ⟩ := w353_2_sort v K h
        have hi : I' ≠ I := fun he ↦ hn ⟨σ, he ▸ hσ⟩
        have hz : x I' = 0 := (single_apply I _ I').trans (ite_eq_right hi)
        refine (hs.1 r x I' K σ hσ).trans ?_
        rw [hz,map_zero,smul_zero]
      · exact hs.2 r x K (not_forall.mp h)
  obtain ⟨K,σ,hσ,hy'⟩ := hh
  have hL : L (U.coeff b) = (show R from toSp p nn (MvPolynomial.rename v b)) • u₁ :=
    a_coeff Ch f aF p m U s u₁ (unit_projection Ch f aF p m U s) _ b
      ((exists_aCoeff Ch f aF.nonempty p m U s).exists.choose_spec _)
  let F := ((toSmUnitC m J ≫ (resC m).map e).f r).hom
  change F y = _
  rw [hy']
  refine (map_zsmul F _ _).trans ?_
  exact (congrArg ((Equiv.Perm.sign σ : ℤ) • ·)
    ((congrArg (fun z ↦ F (single K z)) hL).trans (hv r K (MvPolynomial.rename v b)))).trans
    (polyValue_rename m p Y U.data.ε I v ε (mix_aug_dir Ch f aF.nonempty U) K σ hσ b)

private theorem b_eval
    (e : N ⟶ (ratCC m).obj Dp)
    (hv : ∀ r I b, e.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
      (single I ((show R from toSp p nn b) • u₁) : (J).X r)) = polyValue m p Y ε I b)
    (r : ℕ) (I : Fin r ↪o Fin (vars Ch (ofHom f) aF.nonempty)) (b : P[vars Ch (ofHom f) aF.nonempty]) :
    (mixB Ch f aF.nonempty p m U s ≫ e).f r
      ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (polyForm Ch p m (ofHom f) aF.nonempty b I)) =
      polyValue m p Y (aug Ch (ofHom f) aF.nonempty) I b := by
  let v : Fin (vars Ch (ofHom f) aF.nonempty) ↪o Fin nn := Fin.castAddOrderEmb U.data.arity
  let x := polyForm Ch p m (ofHom f) aF.nonempty b I
  let z : H := (rectSystem p E m).of (algebraMap B E (toSp p _ b))
  let L := bCoeff Ch f aF.nonempty p m U s
  have hs := (exists_bComplex Ch f aF.nonempty p m U s).exists.choose_spec
  have hL : L z = (show R from toSp p nn (MvPolynomial.rename v b)) • u₁ :=
    b_coeff Ch f aF p m U s u₁ (unit_projection Ch f aF p m U s) _ b
      ((exists_bCoeff Ch f aF.nonempty p m U s).exists.choose_spec z)
  have he : (bComplex Ch f aF.nonempty p m U s).f r x = single (I.trans v) (L z) := by
    funext K
    rw [single_apply]
    rcases MixedProof.initial (d := vars Ch (ofHom f) aF.nonempty) (k := U.data.arity) K with ⟨I',rfl⟩ | h
    · refine (hs.1 r x I').trans ?_
      by_cases hi : I' = I
      · subst I'
        rw [ite_eq_left rfl]
        exact congrArg L ((single_apply I z I).trans (ite_eq_left rfl))
      · have hn : I'.trans v ≠ I.trans v := fun he ↦ hi (RelEmbedding.ext
          fun t ↦ v.injective (congrArg (fun k : Fin r ↪o Fin nn ↦ k t) he))
        rw [ite_eq_right hn]
        exact (congrArg L ((single_apply I z I').trans (ite_eq_right hi))).trans (map_zero L)
    · obtain ⟨t,ht⟩ := h
      have hn : K ≠ I.trans v := by
        intro he
        rw [he] at ht
        exact (not_le.mpr (I t).isLt) ht
      exact (hs.2 r x K ⟨t,ht⟩).trans (ite_eq_right hn).symm
  let F := ((toSmUnitC m J ≫ (resC m).map e).f r).hom
  change F ((bComplex Ch f aF.nonempty p m U s).f r x) = _
  rw [he,hL]
  refine (hv _ _ _).trans ?_
  have hε (j) : ε (MvPolynomial.X (v j)) = aug Ch (ofHom f) aF.nonempty (MvPolynomial.X j) := by
    rw [mixedAugment, MvPolynomial.aeval_X]
    exact Fin.append_left _ _ j
  have hv' := polyValue_rename m p Y _ I v.toEmbedding ε hε (I.trans v) 1 (fun _ ↦ rfl) b
  simp only [Equiv.Perm.sign_one,Units.val_one,one_smul] at hv'
  exact hv'

private theorem b_continuous
    (u : N ⟶ Dp)
    (hc : ∀ r a (x : (Fin r ↪o Fin nn) → V), (∀ I, π a (x I) = 0) →
      (u.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (x : (J).X r)) :
        AdicCompletion pI ((D).X r)).val a = 0) :
    IsContinuousEval Ch p m (ofHom f) aF.nonempty (toSmUnitC m _ ≫ (resC m).map (mixB Ch f aF.nonempty p m U s ≫ u)) := by
  intro a
  refine ⟨a,fun r x hx ↦ hc r a ((bComplex Ch f aF.nonempty p m U s).f r x) ?_⟩
  intro K
  have hs := (exists_bComplex Ch f aF.nonempty p m U s).exists.choose_spec
  rcases MixedProof.initial (d := vars Ch (ofHom f) aF.nonempty) (k := U.data.arity) K with ⟨I,rfl⟩ | h
  · refine (congrArg (π a) (hs.1 r x I)).trans ?_
    refine ((exists_bCoeff Ch f aF.nonempty p m U s).exists.choose_spec (x I) a).trans ?_
    have hz : (x I).val a = 0 := hx I
    rw [hz]
    exact w353_2_atom_right_zero Ch f aF.nonempty p m U s a _
  · exact (congrArg (π a) (hs.2 r x K h)).trans (map_zero _)
end

section
variable (aF : MixedProof.Situation Y) (p : Nat.Primes) (m : ℕ)
variable (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f aF.nonempty p U)
local notation "R" => Pmix Ch f aF.nonempty p U
local notation "V" => nLim Ch f aF.nonempty p m U s
local notation "π" => nLimProj Ch f aF.nonempty p m U s
local notation "nn" => vars Ch (ofHom f) aF.nonempty + U.data.arity
local notation "u₁" => bCoeff Ch f aF.nonempty p m U s 1
local notation "δ" => nabla Ch f aF.nonempty p m U s
local notation "ε" => mixedAugment Ch f aF U
local notation "J" => mixedComplex Ch f aF.nonempty p m U s
local notation "N" => mixedN Ch f aF.nonempty p m U s
local notation "Dp" => Functor.obj (dpFunctor m p) Y
local notation "D" => dComplex m Y.ring
local notation "pI" => Ideal.span {(p.val : Sm m)}

private theorem a_unit :
    pUnitC m p ((toSmC m).obj U.complex) ≫ mixA Ch f aF.nonempty p m U s =
      (toSmC m).map (aComplex Ch f aF.nonempty p m U s) := by
  let α := (toSmC m).map (aComplex Ch f aF.nonempty p m U s)
  have : IsIso (pUnitC m p N) := isIso_pUnitC_mixedN Ch f aF.nonempty p m U s
  have h : pUnitC m p ((toSmC m).obj U.complex) ≫
      ((pCompletion m p).mapHomologicalComplex (.up ℕ)).map α = α ≫ pUnitC m p N :=
    HomologicalComplex.hom_ext _ _ fun _ ↦ rfl
  rw [mixA, ← Category.assoc, h]
  exact (Category.assoc _ _ _).trans ((congrArg (α ≫ ·) (IsIso.hom_inv_id (pUnitC m p N))).trans (Category.comp_id _))

private theorem a_restriction
    (C : MarkedCoeffComparison (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U)
    (e : (locCC m).obj ((toSmC m).obj U.complex) ⟶ (locCC m).obj D)
    (he : isEvaluation (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U C e)
    (k : ℕ) (eM : (toSmC m).obj U.complex ⟶ D) (hk : (locCC m).map eM = ((m.factorial ^ k : ℕ) : ℤ) • e)
    (g : N ⟶ (ratCC m).obj Dp)
    (hv : ∀ r I b, g.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
      (single I ((show R from toSp p nn b) • u₁) : (J).X r)) = polyValue m p Y ε I b)
    (n : ℕ) (u : N ⟶ Dp) (hu : ((p.val ^ n : ℕ) : ℤ) • g = u ≫ ratUnitC m _) :
    ((m.factorial ^ k : ℕ) : ℤ) • (mixA Ch f aF.nonempty p m U s ≫ g) =
      ((pCompletion m p).mapHomologicalComplex (.up ℕ)).map eM ≫ ratUnitC m _ := by
  refine restrict_chosen Ch Y m U p C e he k eM hk _ n (mixA Ch f aF.nonempty p m U s ≫ u) ?_ ?_
  · rw [Category.assoc, ← hu, Preadditive.comp_zsmul]
  · rw [← Category.assoc, a_unit Ch f aF p m U s]
    exact a_eval Ch f aF p m U s g hv

-- Construct the mixed evaluation prime by prime. The two polynomial
-- restriction formulas determine its composites with the inclusion maps.
private theorem prime_conclusion (hm : 1 ≤ m) (hs : IsDiagonalLift Ch f aF.nonempty p U s)
    (C : MarkedCoeffComparison (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U)
    (e : (locCC m).obj ((toSmC m).obj U.complex) ⟶ (locCC m).obj D)
    (he : isEvaluation (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U C e)
    (k : ℕ) (eM : (toSmC m).obj U.complex ⟶ D) (hk : (locCC m).map eM = ((m.factorial ^ k : ℕ) : ℤ) • e) :
    ∃ g : N ⟶ (ratCC m).obj Dp,
      IsMixedEval Ch f aF.nonempty p m U s g ∧
      ((m.factorial ^ k : ℕ) : ℤ) • (mixA Ch f aF.nonempty p m U s ≫ g) =
        ((pCompletion m p).mapHomologicalComplex (.up ℕ)).map eM ≫ ratUnitC m _ ∧
      mixB Ch f aF.nonempty p m U s ≫ g = evalSm m Ch p (ofHom f) aF.nonempty ∧
      ∃ (n : ℕ) (u : N ⟶ Dp), (m < p.val → n = 0) ∧
        (((p.val ^ n : ℕ) : ℤ) • g = u ≫ ratUnitC m _) ∧
        ∀ j (K : Fin j ↪o Fin nn) (b : ℕ), ∃ a,
          ∀ v : V, π a v = 0 →
            (u.f j ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (mix_single Ch f aF p m U s j K v)) :
              AdicCompletion pI ((D).X j)).val b = 0 := by
  have h₁ : u₁ = w353_2_pair Ch f aF.nonempty p m U s (U.coeff 1) 1 :=
    Subtype.ext (funext (unit_projection Ch f aF p m U s))
  have hA := augmentation Ch f aF p m U s hs
    (w353_2_pair Ch f aF.nonempty p m U s) (fun _ _ _ ↦ rfl) u₁ h₁ k eM
    (marked_empty Ch Y m U C e he k eM hk)
  have hδ (i a x) (hx : π a x = 0) : π a (δ i x) = 0 :=
    ((exists_nabla Ch f aF.nonempty p m U s i).exists.choose_spec x a).trans
      ((congrArg (levelOp Ch f aF.nonempty p m U s a i) hx).trans (map_zero _))
  obtain ⟨g,n,u,hn,hu,hc,hv⟩ := prime_evaluation Ch f aF p m U s hm hs
    (w353_2_pair Ch f aF.nonempty p m U s) (fun _ _ _ ↦ rfl) u₁ h₁ δ (nabla_commute Ch f aF.nonempty p m U s)
    hδ (nabla_poly Ch f aF p m U s) hA
  refine ⟨g, ?_, a_restriction Ch f aF p m U s C e he k eM hk g hv n u hu, ?_, n,u,hn,hu,?_⟩
  · exact hv
  · refine restrict_graph Ch p m (ofHom f) aF.nonempty _ n (mixB Ch f aF.nonempty p m U s ≫ u) hn ?_
      (b_continuous Ch f aF p m U s u hc) (b_eval Ch f aF p m U s g hv)
    erw [Category.assoc, ← hu, Preadditive.comp_zsmul]
    rfl
  · intro j K b
    refine ⟨b, fun v h ↦ hc j b (mix_single Ch f aF p m U s j K v) ?_⟩
    intro I
    change π b (if I = K then v else 0) = 0
    split
    · exact h
    · exact map_zero _
end

end EvaluationProof

public section Mixed

variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y)

/-- Paper: Complete Lemma A.4.2.21, p. 523, `lem:affcomp-mixed`, displays (A.4.2.38)–(A.4.2.40). For `m ≥ 1`,
framed presentations `T`, `U` of the chosen charts with a parameter lift `l` of `f`, diagonal
lifts `s_p` at every prime, a comparison of coefficient modules `C` with the evaluation `e^M_m` of
Lemma 4.2.18 prescribed by it (`isEvaluation`), and an integral representative `eM` of `m!ᵏ e^M_m`,
the mixed data of Proposition 4.1.10 — `N_p = J^N_{p,m}`, the maps induced by `a` and `b`, and the Newton homotopy — satisfy the conclusion of Lemma 4.2.19. -/
theorem mixed (hy : SpecialNonempty Y) (m : ℕ) (hm : 1 ≤ m) (T : FramedPresentation (Ch.chart X))
    (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : ∀ p, Pmix Ch f hy p U) (hs : ∀ p, IsDiagonalLift Ch f hy p U (s p))
    (C : MarkedCoeffComparison (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U)
    (e : (locCC m).obj ((toSmC m).obj U.complex) ⟶ (locCC m).obj (dComplex m Y.ring))
    (he : isEvaluation (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U C e)
    (he₁ : (locCC m).map ((toSmC m).map (jM1 T U l)) ≫ e =
      taylorEvalLoc m (Ch.chart X) ≫ (locCC m).map (dMap m (toAlg f)))
    (he₂ : (locCC m).map ((toSmC m).map U.j) ≫ e = taylorEvalLoc m (Ch.chart Y))
    (k : ℕ) (eM : (toSmC m).obj U.complex ⟶ (dFunctor m).obj Y)
    (hk : (locCC m).map eM = ((m.factorial ^ k : ℕ) : ℤ) • e) :
    MixedConclusion Ch f hy m ((toSmC m).obj U.complex) k eM
      (fun p ↦ mixedN Ch f hy p m U (s p)) (fun p ↦ IsMixedEval Ch f hy p m U (s p))
      (fun p ↦ mixA Ch f hy p m U (s p))
      (fun p ↦ mixB Ch f hy p m U (s p)) ((toSmC m).map (jM1 T U l))
      (fun p ↦ newtonHomotopy Ch f hy p m T U l (s p) hm (hs p)) := by
  refine mixed_of_continuous_primewise Ch f hy m T U l s hs hm k eM ?_
    (fun p ↦ prime_conclusion Ch f (MixedProof.Situation.mk hy) p m U (s p) hm (hs p) C e he k eM hk)
  intro p c r
  exact ⟨(exists_newton Ch f hy p m T U l (s p) (hs p) c r).1.exists.choose_spec,
    (exists_newton Ch f hy p m T U l (s p) (hs p) c r).2.exists.choose_spec⟩

/-- Paper: Complete Lemma A.4.2.21, p. 523, and Proposition 4.1.10, pp. 43–44. Joint non-vacuity of the mixed
data on a graph with a genuine chosen equation, at `p = m = 2` (where the denominator `[2]_q = 2 + h`
of (4.2.40) is not a unit): choices, a map `f` with nonempty target special fibre, presentations
with a parameter lift and at least one chosen equation in `U`, and diagonal lifts at every prime
exist, and the maps `a`, `b` at `p = 2`, the complex `J^N_{2,2}` and the divided coefficient
`(y² − x²)/[2]_q · 1_N` of some source coordinate pair are nonzero. -/
theorem mixed_witness :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    ∃ (Ch : Choices) (X Y : AffObj) (f : X ⟶ Y) (hy : SpecialNonempty Y)
      (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
      (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
      (s : ∀ p, Pmix Ch f hy p U) (hs : ∀ p, IsDiagonalLift Ch f hy p U (s p)) (c : Fin (Ch.dim X)),
      0 < U.data.arity ∧ ¬ IsZero (mixedN Ch f hy p 2 U (s p)) ∧
      mixA Ch f hy p 2 U (s p) ≠ 0 ∧ mixB Ch f hy p 2 U (s p) ≠ 0 ∧
      newtonU Ch f hy p 2 T U l (s p) (hs p) c 2 ≠ 0 ∧
      newtonW Ch f hy p 2 T U l (s p) (hs p) c 1 ≠ 0 ∧
      (newtonHomotopy Ch f hy p 2 T U l (s p) (by decide) (hs p)).hom 1 0 ≠ 0 ∧
      ∃ (C : MarkedCoeffComparison (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) 2 U)
        (e : (locCC 2).obj ((toSmC 2).obj U.complex) ⟶ (locCC 2).obj (dComplex 2 Y.ring))
        (k : ℕ) (eM : (toSmC 2).obj U.complex ⟶ (dFunctor 2).obj Y),
        e ≠ 0 ∧ isEvaluation (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) 2 U C e ∧
        (locCC 2).map ((toSmC 2).map (jM1 T U l)) ≫ e =
          taylorEvalLoc 2 (Ch.chart X) ≫ (locCC 2).map (dMap 2 (toAlg f)) ∧
        (locCC 2).map ((toSmC 2).map U.j) ≫ e = taylorEvalLoc 2 (Ch.chart Y) ∧
        (locCC 2).map eM = ((Nat.factorial 2 ^ k : ℕ) : ℤ) • e ∧
        (∀ r, IsNewton Ch f hy r 2 T U l (s r) (hs r)
          (newtonHomotopy Ch f hy r 2 T U l (s r) (by decide) (hs r))) ∧
        MixedConclusion Ch f hy 2 ((toSmC 2).obj U.complex) k eM
          (fun r ↦ mixedN Ch f hy r 2 U (s r)) (fun r ↦ IsMixedEval Ch f hy r 2 U (s r))
          (fun r ↦ mixA Ch f hy r 2 U (s r)) (fun r ↦ mixB Ch f hy r 2 U (s r))
          ((toSmC 2).map (jM1 T U l))
          (fun r ↦ newtonHomotopy Ch f hy r 2 T U l (s r) (by decide) (hs r)) := by
  sorry

end Mixed

end Masullo.ADI.AffineDiagram
