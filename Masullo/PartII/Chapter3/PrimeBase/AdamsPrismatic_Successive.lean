module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsCompletion_Ordinary
public import Masullo.PartII.Chapter3.PrimeBase.AdamsPrismatic_Principals
public import Masullo.PartII.Chapter3.PrimeBase.AdamsPrismatic_Telescopes
public import Masullo.PartII.Chapter3.PrimeBase.AdamsPrismatic_AdicMaps
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Successive completions of the fraction ring

Paper: Complete Theorem II.3.6.4.1, p. 197. Flatness after I-completion and an ordinary principal model for the second completion.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits

universe u t

variable {A : Type u} [CommRing A] {G : Prism A}
variable {P : Type u} [CommRing P] [Algebra A P]
variable {R : Type*} [CommRing R] [Algebra A R]
variable (Q : DivisionsExact.Presentation G P R) (N : Normalized G) (p : Nat.Primes)

local notation "F" => Q.fractions N
local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I
local notation "HP" => Ideal.map (algebraMap A P) H
local notation "HF" => Ideal.map (ground Q N) H
local notation "Ap" => AdicCompletion H A
local notation "Pp" => AdicCompletion HP P
local notation "D" => AdicCompletion HF F

local notation "JF" => G.I.map (ground Q N)
local notation "E" => AdicCompletion JF F
local notation "HE" => Ideal.map (algebraMap F E) HF
local notation "D₂" => AdicCompletion HE E

/-- The I-completion of the prime-power fractions is flat over the original base. -/
theorem first_flat : ((algebraMap F E).comp (ground Q N)).Flat := by
  have := N.noetherian
  apply flat_principal_completion _ G.I G.locallyPrincipal.fg
  · rcases N.principal with h | ⟨r,hr,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨r,ground_regular Q N r hr,h⟩
  · intro z hz
    exact (flat_localRingHom_iff (ground Q N) z.asIdeal).mp (Q.fractions_flatAt N z hz)

include N in
private theorem model_flat {B : Type u} [CommRing B] (c : A →+* B) (hf : c.Flat)
    (hB : IsAdicComplete (G.I.map c) B) (K : Ideal B) (hK : K = (H).map c) :
    let J := Ideal.span {(p.val : B)}
    IsLeftRegular (p.val : B) ∧ ∃ e : AdicCompletion J B ≃ₗ[B] AdicCompletion K B,
      ∀ x, e (AdicCompletion.of J B x) = AdicCompletion.of K B x := by
  let := c.toAlgebra
  have : Module.Flat A B := hf
  have tfA := N.torsionFree
  have hpA : IsSMulRegular A (p.val : A) := by
    apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
    intro x hx
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp
      (by simpa only [Nat.cast_smul_eq_nsmul] using hx)
  have hp : IsSMulRegular B (p.val : B) := by
    simpa only [map_natCast] using (hpA.of_flat (S := B))
  let J := G.I.map c
  have : IsAddTorsionFree (A ⧸ G.I) := by
    have := N.flat
    have : HasUniqueDiv (A ⧸ G.I) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
    exact inferInstanceAs (IsAddTorsionFree (A ⧸ G.I))
  have he : K = Ideal.span {(p.val : B)} ⊔ J := by
    simp only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, hK, J]
  refine ⟨hp, ?_⟩
  rw [he]
  exact principal_sup_equiv J _ (regular_on_ideal_powers G.I p hp N.principal)

/-- The remaining completion can be taken at the regular element p. -/
theorem second_model :
    let J := Ideal.span {(p.val : E)}
    IsLeftRegular (p.val : E) ∧ ∃ e : AdicCompletion J E ≃ₗ[E] D₂,
      ∀ x, e (AdicCompletion.of J E x) = AdicCompletion.of HE E x := by
  let c := (algebraMap F E).comp (ground Q N)
  apply model_flat N p c (first_flat Q N)
  · dsimp only [c]
    rw [← Ideal.map_map]
    exact (IsAdicComplete.map_algebraMap_iff (S := E) JF E).mpr
      (AdicCompletion.isAdicComplete (G.locallyPrincipal.fg.map _))
  · exact Ideal.map_map _ _

include N in
private theorem flat_aux {B : Type u} [CommRing B] (f : A →+* B) (h : f.Flat)
    (K : Ideal B) (hp : IsLeftRegular (p.val : B))
    (e : AdicCompletion (Ideal.span {(p.val : B)}) B ≃ₗ[B] AdicCompletion K B) :
    ((algebraMap B (AdicCompletion K B)).comp f).Flat := by
  let := f.toAlgebra
  have : IsNoetherianRing A := N.noetherian
  let I := Ideal.span {(p.val : A)}
  let J := Ideal.span {(p.val : B)}
  have hp' : IsLeftRegular (f (p.val : A)) := by simpa only [map_natCast] using hp
  have hf := flat_principal_completion f I (Submodule.fg_span_singleton _) (Or.inr ⟨_, hp', rfl⟩)
    (fun q _ => h.comp (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (Localization.AtPrime q.asIdeal) q.asIdeal.primeCompl)))
  have he : I.map f = J := by simp only [I, J, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [he] at hf
  have : Module.Flat A (AdicCompletion J B) := hf
  exact Module.Flat.of_linearEquiv (e.symm.restrictScalars A)

/-- The second completion remains flat over A. -/
theorem second_flat :
    ((algebraMap E D₂).comp ((algebraMap F E).comp (ground Q N))).Flat := by
  obtain ⟨hp,e,-⟩ := second_model Q N p
  exact flat_aux N p _ (first_flat Q N) _ hp e

end Masullo.ADIV.AllOrders.AdamsCompletion
