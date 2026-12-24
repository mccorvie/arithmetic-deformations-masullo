module

public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Model
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Lifting the integral frame

We use associativity of base change in the form
(Ainf ⊗ Laurent) ⊗[Laurent] R = Ainf ⊗ R.
The universal property is proved on the two factors. For the scaling,
the ideal of the target of the étale lifting problem is (μ), which
need not come from the integral torus.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open Ideal TauCeti EtaleKummerTower KummerTorus
open scoped TensorProduct NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

namespace FrameLift

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]

/-- Completeness descends to a finitely generated subideal. -/
theorem smaller {I J : Ideal k} [IsAdicComplete I k] (h : J ≤ I) (fg : J.FG) :
    IsAdicComplete J k := by
  have hd : IsDerivedComplete I k := .of_isAdicComplete
  have ht : IsHausdorff J k := IsHausdorff.of_map (S := k) (J := I) (by simpa using h)
  exact { toIsHausdorff := ht, toIsPrecomplete := (hd.of_le h).isPrecomplete fg }

section

variable {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- A linear map to a derived complete module vanishes if it vanishes on
a set of generators modulo the ideal of completion. -/
theorem dense_zero {I : Ideal k} (fg : I.FG) (hM : IsDerivedComplete I M)
    (hN : IsDerivedComplete I N) (f : M →ₗ[k] N)
    (h : ∀ x, ∃ y, x - y ∈ I • (⊤ : Submodule k M) ∧ f y = 0) (x : M) : f x = 0 := by
  have hr : IsDerivedComplete I (LinearMap.range f) :=
    (hM.ker hN f |>.quotient_range hM (LinearMap.ker f).subtype |>.of_linearEquiv
      (by rw [Submodule.range_subtype]; exact LinearMap.quotKerEquivRange f))
  have ht : I • (⊤ : Submodule k (LinearMap.range f)) = ⊤ := by
    apply top_unique
    rintro ⟨_, z, rfl⟩ _
    obtain ⟨y, hy, ey⟩ := h z
    have hmem := Submodule.mem_map_of_mem (f := f.rangeRestrict) hy
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr
      (show Function.Surjective f.rangeRestrict from fun ⟨_,z,hz⟩ => ⟨z,Subtype.ext hz⟩)] at hmem
    exact (show f.rangeRestrict (z-y) = ⟨_, z, rfl⟩ from
      Subtype.ext (show f (z-y) = f z by rw [map_sub, ey, sub_zero])) ▸ hmem
  have := hr.subsingleton_of_smul_top_eq_top fg ht
  exact congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict x) 0)

end

/-- The étale lift with prescribed values on coordinates and prescribed
reduction. The base of the lifting problem can be twisted. -/
theorem lift (F : VerySmallFrame R) (J : Ideal S) [IsAdicComplete J S]
    (g : R →+* S ⧸ J) (u : Fin F.d → S)
    (e : ∀ i, Ideal.Quotient.mk J (u i) = g (F.x (MvPolynomial.X i))) :
    ∃ f : R →+* S, (∀ i, f (F.x (MvPolynomial.X i)) = u i) ∧
      ∀ x, Ideal.Quotient.mk J (f x) = g x := by
  let P := MvPolynomial (Fin F.d) ℤ
  let a : P →+* S := (MvPolynomial.aeval u).toRingHom
  let := F.x.toAlgebra
  let := a.toAlgebra
  have : Algebra.Etale P R := F.etale
  have ha : g.comp F.x = (Ideal.Quotient.mk J).comp a := by
    apply MvPolynomial.ringHom_ext
    · intro z
      exact DFunLike.congr_fun (Subsingleton.elim ((g.comp F.x).comp MvPolynomial.C)
        (((Ideal.Quotient.mk J).comp a).comp MvPolynomial.C)) z
    · intro i
      simp only [RingHom.comp_apply, a, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, e]
  let g' : R →ₐ[P] S ⧸ J := { g with commutes' := DFunLike.congr_fun ha }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete g'
  refine ⟨f.toRingHom, fun i => (f.commutes (MvPolynomial.X i)).trans ?_, AlgHom.congr_fun hf⟩
  exact MvPolynomial.aeval_X u i

theorem unique (F : VerySmallFrame R) (J : Ideal S) [IsHausdorff J S]
    {f g : R →+* S} (e : ∀ i, f (F.x (MvPolynomial.X i)) = g (F.x (MvPolynomial.X i)))
    (h : ∀ x, Ideal.Quotient.mk J (f x) = Ideal.Quotient.mk J (g x)) : f = g := by
  let P := MvPolynomial (Fin F.d) ℤ
  let := F.x.toAlgebra
  let := (g.comp F.x).toAlgebra
  have : Algebra.Etale P R := F.etale
  have ha : f.comp F.x = g.comp F.x := by
    apply MvPolynomial.ringHom_ext
    · intro z
      exact DFunLike.congr_fun (Subsingleton.elim ((f.comp F.x).comp MvPolynomial.C)
        ((g.comp F.x).comp MvPolynomial.C)) z
    · exact e
  let f' : R →ₐ[P] S := { f with commutes' := DFunLike.congr_fun ha }
  let g' : R →ₐ[P] S := { g with commutes' := fun _ => rfl }
  have hi : ⨅ n : ℕ, J ^ n = ⊥ := by
    simpa using IsHausdorff.iInf_pow_smul (inferInstance : IsHausdorff J S)
  exact congrArg AlgHom.toRingHom
    (Algebra.FormallyUnramified.ext_of_iInf J hi (g₁ := f') (g₂ := g') h)

section Base

variable (I : Ideal k) (R : Type) [CommRing R]
local notation "B" => k ⊗[ℤ] R
local notation "K" => Ideal.map (algebraMap k B) I
local notation "A" => AdicCompletion K B
local notation "r" => (Algebra.TensorProduct.includeRight.toRingHom : R →+* B)

/-- The integral functions in the completed base change. -/
def functionsIn : R →+* A := (algebraMap B A).comp r

theorem complete (fg : I.FG) : IsAdicComplete I A := by
  apply (IsAdicComplete.map_algebraMap_iff (S := B) I A).mp
  exact AdicCompletion.isAdicComplete (fg.map _)

theorem dense (fg : I.FG) (x : A) : ∃ y : B, x - algebraMap B A y ∈
    I • (⊤ : Submodule k A) := by
  obtain ⟨y,hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow (fg.map (algebraMap k B)) 1 x
  rw [pow_one, Ideal.map_map, ← IsScalarTower.algebraMap_eq] at hy
  rw [Ideal.smul_top_eq_map]
  exact ⟨y,hy⟩

variable {R} [Algebra k S] [IsAdicComplete I S]

theorem extend (f : R →+* S) : ∃ g : A →ₐ[k] S, ∀ x, g (functionsIn I R x) = f x := by
  have := zero_complete S
  obtain ⟨w, hw, hw'⟩ := (Square.tensor 0 ℤ k R).lift (algebraMap k S) f
    (by intro z; simp)
  have he : w.comp (algebraMap k B) = algebraMap k S := RingHom.ext hw
  have hc : IsAdicComplete (I.map (algebraMap k S)) S := (IsAdicComplete.map_algebraMap_iff I S).mpr ‹IsAdicComplete I S›
  have h : (K).map w ≤ I.map (algebraMap k S) := by rw [Ideal.map_map, he]
  let g := AdicCompletion.liftOfComplete w h
  have hg (x : B) : g (algebraMap B A x) = w x := AdicCompletion.liftOfComplete_algebraMap _ h _
  refine ⟨{ g with commutes' := fun a => ?_ }, fun x => (hg (r x)).trans (hw' x)⟩
  change g (algebraMap k A a) = _
  rw [IsScalarTower.algebraMap_apply k B A, hg]
  exact hw a

theorem ext (fg : I.FG) {f g : A →ₐ[k] S} (h : ∀ x, f (functionsIn I R x) = g (functionsIn I R x)) :
    f = g := by
  have := zero_complete S
  have ht : f.toRingHom.comp (algebraMap B A) = g.toRingHom.comp (algebraMap B A) := by
    apply (Square.tensor 0 ℤ k R).ext _ h
    intro x
    change f (algebraMap B A (algebraMap k B x)) = g (algebraMap B A (algebraMap k B x))
    rw [← IsScalarTower.algebraMap_apply, f.commutes, g.commutes]
  have hc : IsAdicComplete (I.map (algebraMap k S)) S := (IsAdicComplete.map_algebraMap_iff I S).mpr ‹IsAdicComplete I S›
  apply AlgHom.toRingHom_injective
  refine AdicCompletion.ringHom_ext (J := I.map (algebraMap k S)) (fg.map _) ?_ ?_ ht
  all_goals rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_map,
    RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, AlgHom.comp_algebraMap]


/-- Induction on the tensors inside the completion. -/
theorem tensor_ind {P : A → Prop}
    (ha : ∀ x y, P x → P y → P (x+y))
    (h : ∀ a x, P (algebraMap k A a * functionsIn I R x))
    (y : B) : P (algebraMap B A y) := by
  induction y using TensorProduct.inductionOn with
  | add _ _ ih jh => rw [map_add]; exact ha _ _ ih jh
  | tmul a x =>
    have he : a ⊗ₜ[ℤ] x = algebraMap k B a * r x := by
      change a ⊗ₜ[ℤ] x = (a ⊗ₜ[ℤ] (1 : R)) * ((1 : k) ⊗ₜ[ℤ] x)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [he, map_mul, ← IsScalarTower.algebraMap_apply]
    exact h _ _

variable (fg : I.FG) (F : VerySmallFrame R) (u : k)
local notation "j" => functionsIn I R
local notation "X" i:max => functionsIn I R (F.x (MvPolynomial.X i))

private theorem scaleRing (F : VerySmallFrame R)
    (t : R →+* S) (u : k) (hu : u - 1 ∈ I) (i : Fin F.d) :
    ∃ f : R →+* S, (∀ a, f (F.x (MvPolynomial.X a)) =
      if a = i then algebraMap k S u * t (F.x (MvPolynomial.X a)) else t (F.x (MvPolynomial.X a))) ∧
      ∀ b, ∃ v, f b - t b = (u-1) • v := by
  have hc := (IsAdicComplete.map_algebraMap_iff (S := S) I S).mpr ‹IsAdicComplete I S›
  let J := span {algebraMap k S (u-1)}
  have hJ : IsAdicComplete J S := smaller ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_map_of_mem (algebraMap k S) hu)) (Submodule.fg_span_singleton _)
  let π := Ideal.Quotient.mk J
  have e : π (algebraMap k S u) = 1 := by
    have h : π (algebraMap k S (u-1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [map_sub, map_one, map_sub, map_one, sub_eq_zero] at h
    exact h
  obtain ⟨f,hf,he⟩ := lift F J (π.comp t) (fun a => if a = i then
      algebraMap k S u * t (F.x (MvPolynomial.X a)) else t (F.x (MvPolynomial.X a))) (by
      intro a
      change π _ = π (t _)
      split
      · rw [map_mul, e, one_mul]
      · rfl)
  refine ⟨f,hf,fun b => ?_⟩
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (he b))
  exact ⟨v, hv.trans (Algebra.smul_def _ _).symm⟩

private theorem divisible (fg : I.FG) (f : R →+* S) (g : S →ₐ[k] S)
    (u : k) (he : ∀ b, ∃ v, g (f b) - f b = (u-1) • v)
    (hdense : ∀ P : S → Prop, (∀ x y, P x → P y → P (x+y)) →
      (∀ a b, P (algebraMap k S a * f b)) → ∀ x, ∃ y, x-y ∈ I • (⊤ : Submodule k S) ∧ P y)
    (x : S) : ∃ y, g x - x = (u-1) • y := by
  let m : Module.End k S := (u - 1) • LinearMap.id
  let d := (LinearMap.range m).mkQ.comp (g.toLinearMap - LinearMap.id)
  have hz (z : S) : d z = 0 ↔ ∃ y, g z - z = (u-1) • y := by
    change (LinearMap.range m).mkQ (g z - z) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    exact exists_congr fun _ => eq_comm
  have hd : IsDerivedComplete I S := .of_isAdicComplete
  apply (hz x).mp
  refine dense_zero fg hd (hd.quotient_range hd m) d (hdense (fun z => d z = 0)
    (fun a b ea eb => by rw [map_add, ea, eb, add_zero]) ?_) x
  intro a b
  apply (hz _).mpr
  obtain ⟨v,hv⟩ := he b
  refine ⟨algebraMap k S a * v, ?_⟩
  rw [map_mul, g.commutes, ← mul_sub, hv, mul_smul_comm]

include fg in
/-- Scale the specified coordinate by u, fixing the others. -/
theorem scaling (hu : u - 1 ∈ I) (i : Fin F.d) :
    ∃ g : A →ₐ[k] A,
      (∀ t, g (X t) = if t = i then algebraMap k A u * X t else X t) ∧
      ∀ x, ∃ y, g x - x = (u - 1) • y := by
  have hA := complete I R fg
  obtain ⟨f,hf,he⟩ := scaleRing I F j u hu i
  obtain ⟨g,hg⟩ := extend I f
  refine ⟨g, fun t => (hg _).trans (hf t), ?_⟩
  refine divisible I fg j g u (fun x => by rw [hg]; exact he x) ?_
  intro P ha h x
  obtain ⟨y,hy⟩ := dense I R fg x
  exact ⟨_,hy,tensor_ind I ha h y⟩

end Base

end FrameLift
end Masullo.Foundations.PrismaticSite.AOmega
