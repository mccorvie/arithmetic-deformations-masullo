module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Lift
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Models_Imports

/-!
# Identification with any completed étale model of the coordinates

Paper: Complete I.3.5.3.1, p. 102 and BMS §9. Apply the formally étale
lifting property in both directions, keeping track of the specified
residue isomorphism and of the entire coordinate algebra.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open AdicCompletion
open scoped TensorProduct

section Lift

variable {P R T : Type} [CommRing P] [CommRing R] [CommRing T]
  (g : P →+* R) (t : P →+* T) (L : Ideal R) (K : Ideal T)

private theorem liftOver (hg : g.Etale) (fg : L.FG) (fk : K.FG)
    (r : (R ⧸ L) →+* T ⧸ K)
    (ht : ∀ a, r (Ideal.Quotient.mk L (g a)) = Ideal.Quotient.mk K (t a)) :
    ∃! u : AdicCompletion L R →+* AdicCompletion K T,
      (∀ a, u (algebraMap R _ (g a)) = algebraMap T _ (t a)) ∧
      ∀ x, evalOneₐ K (u x) = r (evalOneₐ L x) := by
  let J := RingHom.ker (evalOneₐ K).toRingHom
  have : IsAdicComplete J (AdicCompletion K T) := by
    rw [show J = _ from ker_evalOneₐ_eq_map K fk]
    exact isAdicComplete_self K fk
  let e := RingHom.quotientKerEquivOfSurjective
    (show Function.Surjective (evalOneₐ K).toRingHom from evalOneₐ_surjective K)
  let s := e.symm.toRingHom.comp (r.comp (Ideal.Quotient.mk L))
  let w := (algebraMap T (AdicCompletion K T)).comp t
  have hs (x : R) (y : AdicCompletion K T) :
      Ideal.Quotient.mk J y = s x ↔ evalOneₐ K y = r (Ideal.Quotient.mk L x) := by
    rw [← e.injective.eq_iff]
    change evalOneₐ K y = e (e.symm _) ↔ _
    rw [e.apply_symm_apply, RingHom.comp_apply]
  have hc : s.comp g = (Ideal.Quotient.mk J).comp w :=
    RingHom.ext fun a => ((hs _ _).mpr (ht a).symm).symm
  have hl : L ≤ RingHom.ker s := by
    intro x hx
    apply RingHom.mem_ker.mpr
    simp only [s, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, _root_.map_zero]
  obtain ⟨u, hu, huniq⟩ := uniqueLift g hg L fg J w s hc hl
  refine ⟨u, ⟨hu.1, ?_⟩, fun v hv => huniq v ⟨hv.1, fun x => (hs x _).mpr (hv.2 _)⟩⟩
  intro x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalOneₐ L x)
  have hle : L.map (algebraMap R (AdicCompletion L R)) ≤ J.comap u := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    change u (algebraMap R _ z) ∈ J
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((hu.2 z).trans (RingHom.mem_ker.mp (hl hz)))
  have hsub : x - algebraMap R _ y ∈ L.map (algebraMap R (AdicCompletion L R)) := by
    rw [← ker_evalOneₐ_eq_map L fg, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hy.symm
  have hzero : evalOneₐ K (u (x - algebraMap R _ y)) = 0 := RingHom.mem_ker.mp (hle hsub)
  rw [map_sub, map_sub, sub_eq_zero] at hzero
  exact hzero.trans (((hs y _).mp (hu.2 y)).trans (congrArg r hy))

/-- A specified isomorphism of reductions over the coordinate algebra
induces a unique isomorphism of completed étale models. -/
theorem completedModels (hg : g.Etale) (ht : t.Etale) (fg : L.FG) (fk : K.FG)
    (e : (R ⧸ L) ≃+* T ⧸ K)
    (he : ∀ a, e (Ideal.Quotient.mk L (g a)) = Ideal.Quotient.mk K (t a)) :
    ∃! u : AdicCompletion L R ≃+* AdicCompletion K T,
      (∀ a, u (algebraMap R _ (g a)) = algebraMap T _ (t a)) ∧
      ∀ x, evalOneₐ K (u x) = e (evalOneₐ L x) := by
  obtain ⟨u, ⟨hu, hr⟩, huniq⟩ := liftOver g t L K hg fg fk e.toRingHom he
  obtain ⟨v, ⟨hv, hs⟩, _⟩ := liftOver t g K L ht fk fg e.symm.toRingHom
    (fun a => e.symm_apply_eq.mpr (he a).symm)
  have left : v.comp u = RingHom.id _ := by
    apply (liftOver g g L L hg fg fg (RingHom.id _) (fun _ => rfl)).unique _
      ⟨fun _ => rfl, fun _ => rfl⟩
    exact ⟨fun a => (congrArg v (hu a)).trans (hv a), fun x =>
      (hs _).trans ((congrArg e.symm (hr x)).trans (e.symm_apply_apply _))⟩
  have right : u.comp v = RingHom.id _ := by
    apply (liftOver t t K K ht fk fk (RingHom.id _) (fun _ => rfl)).unique _
      ⟨fun _ => rfl, fun _ => rfl⟩
    exact ⟨fun a => (congrArg u (hv a)).trans (hu a), fun x =>
      (hr _).trans ((congrArg e (hs x)).trans (e.apply_symm_apply _))⟩
  let w := RingEquiv.ofRingHom u v right left
  exact ⟨w, ⟨hu,hr⟩, fun z hz => RingEquiv.ext fun x => DFunLike.congr_fun (huniq z.toRingHom hz) x⟩

end Lift

section Compare

open Masullo.ADII Masullo.ADI.Primewise
variable {A B T : Type} [CommRing A] [CommRing B] [CommRing T] [Algebra B T]
  (F : VerySmallFrame A) (p : Nat.Primes)
  (β : AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ) →+* B)
  (I : Ideal B)

local notation "S" => Polynomial ℤ
local notation "Ap" => AdicCompletion (phIdeal p S) S
local notation "U" => B ⊗[ℤ] A
local notation "L" => Ideal.map (algebraMap B U) I
local notation "K" => Ideal.map (algebraMap B T) I

/-- Identification of the Jackson coefficients with any completed étale
lift over the same polynomial chart and the specified special fibre.
The equivalence on modules agrees on A with the unique chart isomorphism. -/
theorem identifyModel (fg : I.FG) (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I)
    (t : MvPolynomial (Fin F.d) B →ₐ[B] T) (ht : t.toRingHom.Etale)
    (e : (U ⧸ L) ≃+* T ⧸ K)
    (he : ∀ a, e (Ideal.Quotient.mk L (F.scalarX B a)) = Ideal.Quotient.mk K (t a)) :
    ∃ (w : AdicCompletion L U ≃ₐ[B] AdicCompletion K T)
        (v : coefficients p β I A ≃ₗ[B] AdicCompletion K T),
      (∀ a, w (algebraMap U _ (F.scalarX B a)) = algebraMap T _ (t a)) ∧
      (∀ x, evalOneₐ K (w x) = e (evalOneₐ L x)) ∧
      (∀ x, v x = w (coefficientEquiv A p β I fg le x)) ∧
      (∀ a, v (original p β I a) = w (algebraMap U _ (1 ⊗ₜ[ℤ] a))) := by
  obtain ⟨u, ⟨hu,hr⟩, _⟩ := completedModels _ _ L K (F.scalarX_etale B) ht
    (fg.map _) (fg.map _) e he
  have hc (z : B) : u (algebraMap B _ z) = algebraMap B _ z := by
    have hz : u (algebraMap U _ (F.scalarX B (algebraMap B _ z))) =
        algebraMap T _ (t (algebraMap B _ z)) := hu _
    rw [AlgHom.commutes, AlgHom.commutes] at hz
    exact hz
  let w : AdicCompletion L U ≃ₐ[B] AdicCompletion K T :=
    { u with
      map_smul' := fun z x => by
        change u (z • x) = z • u x
        rw [Algebra.smul_def, Algebra.smul_def, _root_.map_mul, hc] }
  refine ⟨w, (coefficientEquiv A p β I fg le).trans w.toLinearEquiv,
    hu, hr, fun _ => rfl, fun a => ?_⟩
  exact congrArg w (coefficientEquiv_original p β I fg le a)

end Compare

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
