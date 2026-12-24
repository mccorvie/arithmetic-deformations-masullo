module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Basic
import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Flat_Imports

/-! # Flat base change of a factorial level at the initial vertex -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.PDFrame

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Affine ClassicalCech
open scoped TensorProduct Pointwise

section
variable {A R T : Type} [CommRing A] [CommRing R] [CommRing T]

/-- The initial copy is an étale extension of the ring of coordinates.
After forming the quotient of the ordinary PD ring D, extend its PD ideal
by flat base change. The resulting map into an arbitrary test ring T
can be tested for PD compatibility on D alone. -/
theorem flatLift (D : DividedPowerRing.{0}) (n : ℕ)
    (c : A →+* R) (hc : c.Etale) (p : A →+* D) (b : D →+* T)
    (hb : (pdSystem D.dividedPowers).level n ≤ RingHom.ker b)
    (k : R →+* T) (w : b.comp p = k.comp c) :
    ∃ (B : DividedPowerRing.{0}) (f : D ⟶ B) (g : R →+* B) (l : B →+* T),
      (pdSystem B.dividedPowers).level n = ⊥ ∧ f.toRingHom.comp p = g.comp c ∧
      (∀ x, l (f x) = b x) ∧ (∀ x, l (g x) = k x) ∧
      ∀ (Z : DividedPowerRing.{0}) (e : T →+* Z),
        D.dividedPowers.IsDPMorphism Z.dividedPowers (e.comp b) →
          B.dividedPowers.IsDPMorphism Z.dividedPowers (e.comp l) := by
  algebraize [c]
  let I := (pdSystem D.dividedPowers).level n
  let Q := D ⧸ I
  let q : D →+* Q := Ideal.Quotient.mk I
  let _ : Algebra A Q := (q.comp p).toAlgebra
  let H := Q ⊗[A] R
  let a := algebraMap Q H
  let g : R →+* H := Algebra.TensorProduct.includeRight.toRingHom
  let y : Q →+* T := Ideal.Quotient.lift I b hb
  have u := CommRingCat.isPushout_tensorProduct A Q R
  have eq : CommRingCat.ofHom (algebraMap A Q) ≫ CommRingCat.ofHom y =
      CommRingCat.ofHom (algebraMap A R) ≫ CommRingCat.ofHom k :=
    CommRingCat.hom_ext (show y.comp (q.comp p) = k.comp c by
      rw [← RingHom.comp_assoc, show y.comp q = b from Ideal.Quotient.lift_comp_mk _ _ _, w])
  let l := (u.desc (CommRingCat.ofHom y) (CommRingCat.ofHom k) eq).hom
  have ha : l.comp a = y := RingHom.ext fun x => CategoryTheory.congr_fun (u.inl_desc _ _ eq) x
  obtain ⟨δ, hq, _, hz⟩ := pdProjection_dividedPowers D n
  let γ := δ.mapOfFlat H
  have hf : δ.IsDPMorphism γ a := DividedPowers.isDPMorphism_mapOfFlat δ
  let B := DividedPowerRing.of H _ γ
  let f : D ⟶ B := DividedPowers.DPMorphism.mk' (hf.comp γ hq)
  refine ⟨B, f, g, l, ?_, RingHom.ext (fun x => CategoryTheory.congr_fun u.w x),
    fun x => (RingHom.congr_fun ha (q x)).trans (Ideal.Quotient.lift_mk _ _ _),
    fun x => CategoryTheory.congr_fun (u.inr_desc _ _ eq) x, ?_⟩
  · have h : ((n.factorial : Q) • δ.pdFiltration n).map a = ⊥ := by
      exact (congrArg (Ideal.map a) hz).trans Ideal.map_bot
    rw [Ideal.map_pointwise_smul, map_natCast, hf.map_pdFiltration_eq rfl] at h
    exact h
  · intro Z e he
    apply (DividedPowers.isDPMorphism_comp_iff_of_map δ hf Z.dividedPowers (e.comp l)).mpr
    apply (DividedPowers.isDPMorphism_comp_iff_of_map D.dividedPowers hq Z.dividedPowers _).mpr
    have heq : ((e.comp l).comp a).comp q = e.comp b := RingHom.ext fun x =>
      congrArg e ((RingHom.congr_fun ha (q x)).trans (Ideal.Quotient.lift_mk _ _ _))
    erw [heq]
    exact he

/-- Factorial nilpotence at a fixed order. -/
theorem nil {D : DividedPowerRing.{0}} {n : ℕ}
    (h : (pdSystem D.dividedPowers).level n = ⊥) (x : D) (hx : x ∈ D.ideal) :
    IsNilpotent x := by
  refine ⟨n, Ideal.mem_bot.mp ?_⟩
  rw [← h]
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨_, D.dividedPowers.dpow_mem_pdFiltration hx, D.dividedPowers.factorial_mul_dpow_eq_pow hx⟩

/-- Lift each remaining position through the same locally nilpotent ideal,
with its own prescribed coordinates. -/
theorem liftEtale (c : A →+* R) (hc : c.Etale) (D : DividedPowerRing.{0})
    (hn : ∀ x, x ∈ D.ideal → IsNilpotent x) (g : R →+* D) (p : A →+* D)
    (hp : ∀ x, Ideal.Quotient.mk D.ideal (g (c x)) = Ideal.Quotient.mk _ (p x)) :
    ∃ r : R →+* D, r.comp c = p ∧ ∀ x,
      Ideal.Quotient.mk D.ideal (r x) = Ideal.Quotient.mk _ (g x) := by
  algebraize [c]
  let _ : Algebra A D := p.toAlgebra
  let a : R →ₐ[A] D ⧸ D.ideal := {
    (Ideal.Quotient.mk D.ideal).comp g with commutes' := hp }
  obtain ⟨b,hb⟩ := main_theorem07K4 A R D D.ideal hn a
  exact ⟨b.toRingHom, RingHom.ext (fun x => b.commutes x), fun x => AlgHom.congr_fun hb x⟩

end

theorem polyExt {ι D : Type} [CommRing D] {f g : MvPolynomial ι ℤ →+* D}
    (hx : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g :=
  MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun
    (RingHom.ext_int (f.comp MvPolynomial.C) (g.comp MvPolynomial.C)) n) hx

-- Finitely many differences of generators suffice for formal unramifiedness.
theorem etaleExt {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (c : A →+* B) (hc : c.Etale) (f g : B →+* D) (he : f.comp c = g.comp c)
    (hn : ∀ b, IsNilpotent (f b - g b)) : f = g := by
  algebraize [c]
  let _ : Algebra A D := (f.comp c).toAlgebra
  let φ : B →ₐ[A] D := { f with commutes' := fun _ => rfl }
  let ψ : B →ₐ[A] D := { g with commutes' := fun a => (RingHom.congr_fun he a).symm }
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  let I := Ideal.span ((fun b => f b - g b) '' (s : Set B))
  have hi : IsNilpotent I := by
    refine isNilpotent_of_fg (I := nilradical D) (fun _ h => mem_nilradical.mp h)
      (Ideal.span_le.mpr ?_) (Submodule.fg_span (s.finite_toSet.image _))
    rintro _ ⟨b, _, rfl⟩
    exact mem_nilradical.mpr (hn b)
  have eq : φ = ψ := by
    refine Algebra.FormallyUnramified.lift_unique I hi φ ψ
      (AlgHom.ext_of_adjoin_eq_top hs fun b hb => ?_)
    exact Ideal.Quotient.eq.mpr (show f b - g b ∈ I from
      Ideal.subset_span (Set.mem_image_of_mem _ hb))
  exact RingHom.ext fun b => AlgHom.congr_fun eq b

end Masullo.Complete.Crystals.PDFrame
