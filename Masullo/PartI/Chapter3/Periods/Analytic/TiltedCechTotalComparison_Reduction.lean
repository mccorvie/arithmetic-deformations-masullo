module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_ModP
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Reduction_Imports

/-!
# Termwise reductions of complexes with regular prime
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open DerivedCategory Pretriangulated

attribute [local instance] HasDerivedCategory.standard

/-- A surjective quotient map with kernel the multiples of the prime. -/
@[expose] def Reduction (p : ℕ) {A B : AddCommGrpCat.{1}} (g : A ⟶ B) : Prop :=
  Function.Injective (fun x : A => p • x) ∧ Function.Surjective g ∧
    ∀ x : A, g x = 0 ↔ ∃ y : A, p • y = x

/-- Reduction to an isomorphic copy of the residue ring. -/
theorem reduction_of_equiv {R : Type} [CommRing R] {S : Type 1} [CommRing S] (p : ℕ)
    (h : Function.Injective (fun x : R => p • x))
    (e : R ⧸ Ideal.span {(p : R)} ≃+* S)
    (g : AddCommGrpCat.of (ULift.{1} R) ⟶ AddCommGrpCat.of S)
    (hg : ∀ x : R, g (ULift.up x) = e (Ideal.Quotient.mk _ x)) :
    Reduction p g := by
  refine ⟨fun x y hxy => ULift.ext (h (congrArg ULift.down hxy)), ?_, ?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨ULift.up x,hg x⟩
  · rintro ⟨x⟩
    rw [hg, map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    exact ⟨fun ⟨y,hy⟩ => ⟨ULift.up y, ULift.ext ((nsmul_eq_mul p y).trans hy.symm)⟩,
      fun ⟨y,hy⟩ => ⟨y.down, (congrArg ULift.down hy.symm).trans (nsmul_eq_mul p y.down)⟩⟩

section

variable (p : ℕ) {K L : CochainComplex AddCommGrpCat.{1} ℕ} (g : K ⟶ L)

private theorem degree_mul (n : ℕ) (x : K.X n) : ((p • 𝟙 K).f n) x = p • x := by
  change ((eval _ _ n).map (p • 𝟙 K)).hom x = _
  rw [Functor.map_nsmul, (eval _ _ n).map_id, AddCommGrpCat.hom_nsmul]
  rfl

/-- The literal quotient complex computes derived reduction if the prime
is regular on each term. -/
theorem reduction_modPrime (h : ∀ n, Reduction p (g.f n)) :
    ModPrime p (Q.obj (K.extend embeddingUpNat)) (Q.obj (L.extend embeddingUpNat)) := by
  have hz : (p • 𝟙 K) ≫ g = 0 := by
    ext n x
    exact ((h n).2.2 _).mpr ⟨x,(degree_mul p n x).symm⟩
  have hs : (ShortComplex.mk _ _ hz).ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro n
    refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr ?_)
      ((AddCommGrpCat.mono_iff_injective _).mpr ?_)
      ((AddCommGrpCat.epi_iff_surjective _).mpr (h n).2.1)
    · intro x hx
      obtain ⟨y,hy⟩ := ((h n).2.2 x).mp hx
      exact ⟨y,(degree_mul p n y).trans hy⟩
    · intro x y hxy
      exact (h n).1 ((degree_mul p n x).symm.trans (hxy.trans (degree_mul p n y)))
  let E := embeddingUpNat.extendFunctor AddCommGrpCat.{1}
  have he := embeddingUpNat.shortExact_map_extendFunctor hs
  refine ⟨Q.map (E.map g), triangleOfSESδ he, ?_⟩
  have ht := triangleOfSES_distinguished he
  change Triangle.mk (Q.map (E.map (p • 𝟙 K))) (Q.map (E.map g)) (triangleOfSESδ he) ∈
    distTriang _ at ht
  rw [Functor.map_nsmul, E.map_id, Functor.map_nsmul, Q.map_id] at ht
  exact ht

end

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
