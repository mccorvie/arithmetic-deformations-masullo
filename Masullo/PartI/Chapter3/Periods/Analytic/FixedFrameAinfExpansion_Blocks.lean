module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Series

/-!
# Equivariant splitting of a restricted sum into finitely many blocks
-/
public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open Ideal TauCeti EtaleKummerTower KummerTorus
open scoped TensorProduct NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic


namespace FrameLift
open Filter AdicCompletion

variable {k M N J : Type} [CommRing k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] {I : Ideal k}
local notation "S" α:max => adicRestrictedSum I α M
local notation "C" => AdicCompletion I (J →₀ M)

section

private def restrict (P : J → Prop) : (S J) →ₗ[k] (S (Subtype P)) where
  toFun x := ⟨fun z => x.val z.val,fun n =>
    Subtype.val_injective.tendsto_cofinite.eventually (x.property n)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
private def insert (P : J → Prop) [DecidablePred P] : (S (Subtype P)) →ₗ[k] (S J) where
  toFun x := ⟨fun z => if h : P z then x.val ⟨z,h⟩ else 0,by
    intro n
    apply eventually_cofinite.mpr
    apply ((eventually_cofinite.mp (x.property n)).image Subtype.val).subset
    intro z hz
    by_cases h : P z
    · exact ⟨⟨z,h⟩,fun hy => hz (by dsimp only; rw [dite_eq_left h]; exact hy),rfl⟩
    · exact (hz (by dsimp only; rw [dite_eq_right h]; exact Submodule.zero_mem _)).elim⟩
  map_add' x y := by
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_add,Pi.add_apply]
    split <;> simp
  map_smul' a x := by
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

end

variable [IsAdicComplete I M]

private def coeff (E : C ≃ₗ[k] N) (z : J) : N →ₗ[k] M :=
  (prolong I (Finsupp.lapply z)).comp E.symm.toLinearMap

private theorem coeff_single [DecidableEq J] (E : C ≃ₗ[k] N) (z y : J) (x : M) :
    coeff E z (E (of I _ (Finsupp.single y x))) = if y = z then x else 0 := by
  rw [coeff,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,
    prolong_of,Finsupp.lapply_apply,Finsupp.single_apply]

private theorem coeff_action (fg : I.FG) (E : C ≃ₗ[k] N) (D : Module.End k N)
    (G : J → Module.End k M)
    (h : ∀ z x, D (E (of I _ (Finsupp.single z x))) =
      E (of I _ (Finsupp.single z (G z x)))) (z : J) (y : N) :
    coeff E z (D y) = G z (coeff E z y) := by
  classical
  obtain ⟨y,rfl⟩ := E.surjective y
  suffices ((coeff E z).comp D).comp E.toLinearMap =
      ((G z).comp (coeff E z)).comp E.toLinearMap from DFunLike.congr_fun this y
  apply prolong_ext fg
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single t x =>
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,h,coeff_single]
    split
    · subst t; rfl
    · rw [_root_.map_zero]

/-- Split off the origin and group all other exponents according to a chosen slot.
Equivariance on the dense direct sum suffices. -/
theorem splitSeries (fg : I.FG) (E : C ≃ₗ[k] N)
    {d : ℕ} (D : Fin d → Module.End k N) (hc : ∀ i j, Function.Commute (D i) (D j))
    (G : Fin d → J → Module.End k M)
    (h : ∀ i z x, D i (E (of I _ (Finsupp.single z x))) =
      E (of I _ (Finsupp.single z (G i z x))))
    (o : J) (s : J → Option (Fin d)) (hs : ∀ z, s z = none ↔ z = o)
    (f : M →ₗ[k] N) (hf : ∀ x, f x = E (of I _ (Finsupp.single o x))) :
    let B := fun t => adicRestrictedSum I {z // s z = some t} M
    ∃ (A : ∀ t, Fin d → Module.End k (B t)) (P : N →ₗ[k] M)
      (u : ∀ t, N →ₗ[k] (B t)) (v : ∀ t, (B t) →ₗ[k] N),
      (∀ t i j, Function.Commute (A t i) (A t j)) ∧
      (∀ t i x z, (A t i x).val z = G i z.val (x.val z)) ∧
      (∀ i x, P (D i x) = G i o (P x)) ∧
      (∀ t i x, u t (D i x) = A t i (u t x)) ∧
      (∀ t i x, v t (A t i x) = D i (v t x)) ∧
      (∀ x, P (f x) = x) ∧ ∀ x, f (P x) + ∑ t, v t (u t x) = x := by
  classical
  intro B
  let r : N ≃ₗ[k] S J := E.symm.trans (series fg)
  let c := coeff E
  have cr (x : N) (z : J) : (r x).val z = c z x := series_apply fg _ _
  have ext {x y : N} (he : ∀ z, c z x = c z y) : x = y :=
    r.injective (Subtype.ext (funext fun z => (cr x z).trans ((he z).trans (cr y z).symm)))
  have cd (i : Fin d) (z : J) (x : N) : c z (D i x) = G i z (c z x) :=
    coeff_action fg E (D i) (G i) (h i) z x
  let u : ∀ t, N →ₗ[k] (B t) := fun t =>
    (restrict (fun z => s z = some t)).comp r.toLinearMap
  let v : ∀ t, (B t) →ₗ[k] N := fun t =>
    r.symm.toLinearMap.comp (insert (fun z => s z = some t))
  let A : ∀ t, Fin d → Module.End k (B t) := fun t i => (u t).comp ((D i).comp (v t))
  have hu (t) (x : N) (z : {z // s z = some t}) : (u t x).val z = c z.val x := cr x z.val
  have hv (t) (x : B t) (z : J) :
      c z (v t x) = if hz : s z = some t then x.val ⟨z,hz⟩ else 0 := by
    rw [← cr]
    change (r (r.symm _)).val z = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have ha (t i) (x : B t) (z : {z // s z = some t}) :
      (A t i x).val z = G i z.val (x.val z) := by
    change (u t (D i (v t x))).val z = _
    rw [hu,cd,hv,dite_eq_left z.property]
  have ud (t i) (x : N) : u t (D i x) = A t i (u t x) := by
    apply Subtype.ext
    funext z
    rw [hu,ha,cd,hu]
  have vd (t i) (x : B t) : v t (A t i x) = D i (v t x) := by
    apply ext
    intro z
    rw [hv,cd,hv]
    split
    · rw [ha]
    · rw [_root_.map_zero]
  have cf (x : M) (z : J) : c z (f x) = if o = z then x else 0 := by
    rw [hf]; exact coeff_single E z o x
  refine ⟨A,c o,u,v,?_,ha,fun i => cd i o,ud,vd,fun x => by rw [cf,ite_eq_left rfl],?_⟩
  · intro t i j x
    change u t (D i (v t (A t j x))) = u t (D j (v t (A t i x)))
    rw [vd,vd,hc i j (v t x)]
  intro x
  apply ext
  intro z
  rw [map_add,cf,map_sum]
  cases hsz : s z with
  | none =>
    have hz := (hs z).mp hsz
    rw [ite_eq_left hz.symm, Finset.sum_eq_zero,add_zero,hz]
    intro i _
    rw [hv,dite_eq_right (by rw [hsz]; simp)]
  | some t =>
    have hz : o ≠ z := by
      intro he
      rw [(hs z).mpr he.symm] at hsz
      contradiction
    rw [ite_eq_right hz,zero_add,Finset.sum_eq_single t]
    · rw [hv,dite_eq_left hsz,hu]
    · intro i _ hi
      rw [hv,dite_eq_right (by rw [hsz]; exact mt Option.some.inj hi.symm)]
    · simp

end FrameLift

end Masullo.Foundations.PrismaticSite.AOmega
