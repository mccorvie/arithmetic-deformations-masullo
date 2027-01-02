module

public import Masullo.PartI.Chapter3.QDeRham.EtaleCoordinates

/-!
# Specializing the formally étale Taylor section

Paper: Complete, I.3.2.3.1, p. 86, and I.3.5.3.1, p. 102.
The section preserves the distinguished generators. After reducing the
target along a map at q = 1, it also preserves the full residue, including
the generators outside the chart coordinates.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open Masullo.ADII MvPolynomial

local notation "S" => Polynomial ℤ
variable {d m : ℕ} {R : Type} [CommRing R] [Algebra S R] (F : FramedPresentation d m R)
local notation "U" => F.presentation
local notation "P" => MvPolynomial (Fin (d+m)) S
local notation "H" => AdicCompletion F.presentation.a P
local notation "A" => AdicCompletion (Ideal.span {algebraMap S R h}) R

theorem section_on_base (x : R) :
    F.sectionQ (algebraMap R A x) = F.fromAdic (F.sectionMap x) :=
  F.exists_sectionQ.exists.choose_spec x

theorem section_on_coordinate (i : Fin d) :
    F.sectionQ (F.t i) = (U).polynomial (X (Fin.castAdd m i)) := by
  rw [EtaleFrame.t, section_on_base, FramedPresentation.sectionMap,
    F.exists_section.exists.choose_spec.1]
  exact F.exists_fromAdic.exists.choose_spec.1 _

theorem section_reduce {T : Type} [CommRing T]
    (v : (U).coeff →+* T) (r : R →+* T)
    (hr : r (algebraMap S R h) = 0)
    (e : ∀ f : P, v ((U).polynomial f) = r ((U).ε f)) (x : R) :
    v (F.sectionQ (algebraMap R A x)) = r x := by
  let f := v.comp F.fromAdic.toRingHom
  have hpoly (u : P) : f (algebraMap P H u) = r ((U).ε u) :=
    (congrArg v (F.exists_fromAdic.exists.choose_spec.1 u)).trans (e u)
  have hker : (U).a ≤ (RingHom.ker f).comap (algebraMap P H) := by
    change (U).J ⊔ Ideal.span {algebraMap S P h} ≤ _
    apply sup_le
    · intro u hu
      change (U).ε u = 0 at hu
      exact RingHom.mem_ker.mpr ((hpoly u).trans (by rw [hu, map_zero]))
    · apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      exact RingHom.mem_ker.mpr ((hpoly _).trans (by rw [AlgHom.commutes, hr]))
  obtain ⟨u, rfl⟩ := (U).onto x
  have hm : F.sectionMap ((U).ε u) - algebraMap P H u ∈
      RingHom.ker (AdicCompletion.evalOneₐ (U).a).toRingHom := by
    apply RingHom.mem_ker.mpr
    rw [map_sub]
    exact sub_eq_zero.mpr ((F.exists_section.exists.choose_spec.2 u).trans
      (AdicCompletion.evalOneₐ_of _ _).symm)
  rw [AdicCompletion.ker_evalOneₐ_eq_map (U).a (U).a.fg_of_isNoetherianRing] at hm
  have hv := RingHom.mem_ker.mp ((Ideal.map_le_iff_le_comap.mpr hker) hm)
  rw [map_sub] at hv
  rw [section_on_base]
  exact (sub_eq_zero.mp hv).trans (hpoly u)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
