module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Models

/-!
# Vanishing on the zero formal model

Complete I.3.5.3.1, p. 102. Test the actual completed formal model.
No Witt vectors of the zero tower are needed.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open CategoryTheory Masullo.ADII Masullo.ADI.Primewise
open scoped TensorProduct NormedField Valued

section Zero

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

private theorem reduction_top (p : ℕ) (θ : B →+* C) (hs : Function.Surjective θ)
    (I : Ideal B) (hp : (p : B) ∈ I) (hk : RingHom.ker θ ≤ I)
    (h0 : Subsingleton (AdicCompletion (Ideal.span {(p : C ⊗[ℤ] A)}) (C ⊗[ℤ] A))) :
    I.map (algebraMap B (B ⊗[ℤ] A)) = ⊤ := by
  let U := B ⊗[ℤ] A
  let J := I.map (algebraMap B U)
  let f := (Ideal.Quotient.mk J).comp (algebraMap B U)
  have hf (a : B) (ha : a ∈ I) : f a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  let c := (Ideal.Quotient.lift (RingHom.ker θ) f (fun x hx => hf x (hk hx))).comp
    (RingHom.quotientKerEquivOfSurjective hs).symm.toRingHom
  let a := (Ideal.Quotient.mk J).comp
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := B)).toRingHom
  let g := (Algebra.TensorProduct.lift c.toIntAlgHom a.toIntAlgHom
    (fun _ _ => mul_comm _ _)).toRingHom
  let L := Ideal.span {(p : C ⊗[ℤ] A)}
  have hl : ∀ x ∈ L, g x = 0 := by
    change L ≤ RingHom.ker g
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, ← map_natCast f]
    exact hf _ hp
  let v := (Ideal.Quotient.lift L g hl).comp (AdicCompletion.evalOneₐ L).toRingHom
  have hz : (1 : U ⧸ J) = 0 :=
    (map_one v).symm.trans ((congrArg v (Subsingleton.elim _ _)).trans (map_zero v))
  apply (Ideal.eq_top_iff_one _).mpr
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_one (Ideal.Quotient.mk J)).trans hz)

end Zero

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : smoothZ.FullSubcategory} (F : VerySmallFrame R.obj)
local notation "W" => WittVector p.val (PreTilt 𝒪[Cyclo.C c] p.val)
local notation "Z" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) R)

/-- On the zero formal model all the period coefficients vanish. -/
theorem zeroCoefficients (h0 : Subsingleton Z) :
    Subsingleton (coefficients p (periodScalars c) (periodIdeal c) R.obj) := by
  let U := W ⊗[ℤ] R.obj
  have htop : (periodIdeal c).map (algebraMap W U) = ⊤ := by
    apply reduction_top p.val (WittVector.fontaineTheta 𝒪[c.C] p.val) PeriodPair.onto
      (periodIdeal c) (Ideal.subset_span (Set.mem_insert _ _)) _ h0
    rw [PeriodPair.kernel (c := c)]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
  have : Subsingleton (AdicCompletion ((periodIdeal c).map (algebraMap W U)) U) := by
    rw [htop]
    exact IsAdicComplete.subsingleton _ (AdicCompletion.isAdicComplete (Ideal.fg_top U))
  exact (coefficientEquiv R.obj p _ _ (periodIdeal_fg c) (periodScalars_le c)).injective.subsingleton

/-- The strict isomorphism works term by term on this branch as well. -/
theorem zeroTerms (h0 : Subsingleton Z) (n : ℕ) :
    Subsingleton ((periodJackson c F).X n) := by
  have := zeroCoefficients c h0
  apply Subsingleton.intro
  intro x y
  apply (ConcreteCategory.bijective_of_isIso ((jacksonIso c F).hom.f n)).injective
  funext K
  exact @Subsingleton.elim (coefficients p (periodScalars c) (periodIdeal c) R.obj) this _ _

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
