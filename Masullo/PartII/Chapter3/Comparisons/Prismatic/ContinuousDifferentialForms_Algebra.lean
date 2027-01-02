module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Pullback
public import StacksFrontier.RingTheory.DeRham.Basic
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.RingHom.Etale
import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Algebra_Imports

/-!
# Étale descent for exterior powers of Kähler differentials

Complete, Theorem II.3.8.3.1, pp. 211–212 (TeX 17346–17385), left side of (2:eq:p-ht-forms).

For a finite jointly surjective family of étale maps `T → T' i` of algebras over `k`, the forms
`⋀^j Ω_{T/k}` are the compatible families of forms on the `T' i`. No finiteness or smoothness of
`T` over `k` is used. We pass to the product of the `T' i` and apply exactness of the Amitsur
complex to the module `⋀^j Ω_{T/k}`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open Masullo.ADIV.PrimeComparison.HodgeTateCup
open scoped TensorProduct

universe u

section BaseChange

variable {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra k R] [Algebra k T] (n : ℕ)

local notation "F" X:arg => ⋀[X]^n (KaehlerDifferential k X)

/-- Additive maps out of the forms agree when they agree on multiples of wedges of exact forms. -/
theorem forms_ext {H : Type*} [AddCommGroup H] {f g : F R →+ H}
    (h : ∀ (t : R) (v : Fin n → R),
      f (t • exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D k R (v i))) =
        g (t • exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D k R (v i)))) : f = g := by
  have hx (x : F R) : ∀ t : R, f (t • x) = g (t • x) := by
    have hx : x ∈ Submodule.span R (exteriorPower.ιMulti R n ''
        {a | Set.range a ⊆ Set.range (KaehlerDifferential.D k R)}) := by
      rw [exteriorPower.ιMulti_span_of_span _ _ _ (KaehlerDifferential.span_range_derivation _ _)]
      trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      choose w hw using fun i => hv (Set.mem_range_self i)
      rw [show v = (fun i => KaehlerDifferential.D k R (w i)) from (funext hw).symm]
      exact fun t => h t w
    | zero => intro t; rw [smul_zero, map_zero, map_zero]
    | add a b _ _ ha hb => intro t; rw [smul_add, map_add, map_add, ha, hb]
    | smul c a _ ha => intro t; rw [smul_smul, ha]
  ext x
  have := hx x 1
  rwa [one_smul] at this

/-- Linear maps out of the forms agree when they agree on wedges of exact forms. -/
theorem linear_ext {H : Type*} [AddCommGroup H] [Module R H] {f g : F R →ₗ[R] H}
    (h : ∀ v : Fin n → R,
      f (exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D k R (v i))) =
        g (exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D k R (v i)))) : f = g :=
  LinearMap.toAddMonoidHom_injective (forms_ext n fun t v =>
    (f.map_smul t _).trans ((congrArg (t • ·) (h v)).trans (g.map_smul t _).symm))

variable [Algebra R T]

/-- Pullback of forms along an algebra map, linear over the source algebra. -/
private def pullLinear [IsScalarTower k R T] : F R →ₗ[R] F T :=
  { pullForms (IsScalarTower.toAlgHom k R T) n with
    map_smul' := fun t x => (pullForms_smul _ n t x).trans (IsScalarTower.algebraMap_smul T t _) }

private theorem pullLinear_apply [IsScalarTower k R T] (x : F R) :
    pullLinear (k := k) (R := R) (T := T) n x = pullForms (IsScalarTower.toAlgHom k R T) n x := rfl

private theorem pullLinear_ιMulti [IsScalarTower k R T] (v : Fin n → KaehlerDifferential k R) :
    pullLinear (k := k) (R := R) (T := T) n (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti T n (fun i => KaehlerDifferential.map k k R T (v i)) := by
  refine (LinearMap.congr_fun (linear_ext n (f := pullLinear (k := k) (R := R) (T := T) n)
    (g := IsLocalization.exteriorPowerMap T (KaehlerDifferential.map k k R T) n) fun v => ?_)
      _).trans (IsLocalization.exteriorPowerMap_ιMulti _ _ _ v)
  rw [IsLocalization.exteriorPowerMap_ιMulti, pullLinear_apply, pullForms_apply]
  simp only [KaehlerDifferential.map_D]
  rfl

private theorem pullLinear_isBaseChange [IsScalarTower k R T] [Algebra.FormallyEtale R T] :
    IsBaseChange T (pullLinear (k := k) (R := R) (T := T) n) :=
  DeRhamBaseChange.isBaseChange_exteriorPower
    (KaehlerDifferential.isBaseChange_of_formallyEtale k R T) _ (pullLinear_ιMulti n)

end BaseChange

section Differential

variable {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]

/-- Pullback of forms commutes with the exterior differential. -/
theorem pullForms_differential (ρ : R →ₐ[k] T) (n : ℕ)
    (x : ⋀[R]^n (KaehlerDifferential k R)) :
    pullForms ρ (n + 1) (KaehlerDifferential.deRhamDifferential n x) =
      KaehlerDifferential.deRhamDifferential n (pullForms ρ n x) := by
  have h : ((pullForms ρ (n + 1)).comp
        (KaehlerDifferential.deRhamDifferential (A := k) (B := R) n)).toAddMonoidHom =
      ((KaehlerDifferential.deRhamDifferential (A := k) (B := T) n).comp
        (pullForms ρ n)).toAddMonoidHom := by
    apply forms_ext
    intro t v
    have a := KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := k) n (Fin.cons t v)
    have b := KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := k) n
      (fun i => ρ ((Fin.cons t v : Fin (n + 1) → R) i))
    simp only [Fin.cons_zero, Fin.cons_succ] at a b
    change pullForms ρ (n + 1) (KaehlerDifferential.deRhamDifferential n _) =
      KaehlerDifferential.deRhamDifferential n (pullForms ρ n _)
    rw [a, pullForms_smul, pullForms_apply, pullForms_apply, b]
  exact DFunLike.congr_fun h x

end Differential

section Idempotents

variable {k E : Type u} [CommRing k] [CommRing E] [Algebra k E] (n : ℕ)

local notation "F" X:arg => ⋀[X]^n (KaehlerDifferential k X)

private theorem kills {E' : Type u} [CommRing E'] [Algebra k E'] (g : E →ₐ[k] E')
    (hg : Function.Surjective g) (e : E) (he : IsIdempotentElem e)
    (hk : RingHom.ker g = Ideal.span {1 - e}) (x : F E) (hx : pullForms g n x = 0) :
    e • x = 0 := by
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k E E' := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  have : IsLocalization.Away e E' := IsLocalization.away_of_isIdempotentElem he hk hg
  have : Algebra.FormallyEtale E E' := Algebra.FormallyEtale.of_isLocalization (.powers e)
  have h := (isLocalizedModule_iff_isBaseChange (.powers e) E' _).mpr
    (pullLinear_isBaseChange (k := k) (R := E) (T := E') n)
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalizedModule.eq_zero_iff (.powers e)
    (pullLinear (k := k) (R := E) (T := E') n)).mp hx
  replace hm : e ^ m • x = 0 := hm
  rcases Nat.eq_zero_or_pos m with rfl | hm'
  · rw [pow_zero, one_smul] at hm
    rw [hm, smul_zero]
  · rwa [he.pow_eq hm'.ne'] at hm

private theorem idempotents_separate {ι : Type*} [Finite ι] {E' : ι → Type u}
    [∀ i, CommRing (E' i)] [∀ i, Algebra k (E' i)] (g : ∀ i, E →ₐ[k] E' i)
    (hg : ∀ i, Function.Surjective (g i)) (e : ι → E) (he : ∀ i, IsIdempotentElem (e i))
    (hk : ∀ i, RingHom.ker (g i) = Ideal.span {1 - e i}) (hs : Ideal.span (Set.range e) = ⊤)
    (x : F E) (hx : ∀ i, pullForms (g i) n x = 0) : x = 0 := by
  have h : (1 : E) ∈ Ideal.span (Set.range e) := hs ▸ trivial
  have ha : Ideal.span (Set.range e) ≤ Ideal.torsionOf E _ x := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact kills n (g i) (hg i) (e i) (he i) (hk i) x (hx i)
  have := ha h
  rwa [Ideal.mem_torsionOf_iff, one_smul] at this

end Idempotents

section Product

variable {k ι : Type u} [CommRing k] [DecidableEq ι] {T : ι → Type u}
  [∀ i, CommRing (T i)] [∀ i, Algebra k (T i)] (n : ℕ)

local notation "F" X:arg => ⋀[X]^n (KaehlerDifferential k X)

private theorem eval_ker (i : ι) : RingHom.ker (Pi.evalAlgHom k T i) =
    Ideal.span {1 - Pi.single i (1 : T i)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro h
    refine ⟨x, ?_⟩
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simpa using h
    · simp [hj]
  · rintro ⟨y, rfl⟩
    simp

private theorem single_idempotent (i : ι) : IsIdempotentElem (Pi.single i (1 : T i)) := by
  rw [IsIdempotentElem, ← Pi.single_mul, one_mul]

private theorem single_span [Finite ι] :
    Ideal.span (Set.range fun i => (Pi.single i 1 : ∀ i, T i)) = ⊤ := by
  cases nonempty_fintype ι
  rw [Ideal.eq_top_iff_one, ← Finset.univ_sum_single (1 : ∀ i, T i)]
  exact Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨i, rfl⟩

/-- Forms on a finite product of algebras are families of forms on the factors. -/
private theorem product_surjective [Finite ι] (x : ∀ i, F (T i)) :
    ∃ y : F (∀ i, T i), ∀ i, pullForms (Pi.evalAlgHom k T i) n y = x i := by
  cases nonempty_fintype ι
  have hs (i : ι) : ∃ y : F (∀ i, T i), pullForms (Pi.evalAlgHom k T i) n y = x i := by
    let ev := Pi.evalAlgHom k T i
    let := ev.toRingHom.toAlgebra
    have hsur : Function.Surjective ev := Function.surjective_eval i
    have : IsScalarTower k (∀ i, T i) (T i) :=
      IsScalarTower.of_algebraMap_eq fun a => (ev.commutes a).symm
    have : IsLocalization.Away (Pi.single i 1 : ∀ i, T i) (T i) :=
      IsLocalization.away_of_isIdempotentElem (single_idempotent i) (eval_ker (k := k) i) hsur
    have : Algebra.FormallyEtale (∀ i, T i) (T i) :=
      Algebra.FormallyEtale.of_isLocalization (.powers (Pi.single i 1 : ∀ i, T i))
    have hb := pullLinear_isBaseChange (k := k) (R := ∀ i, T i) (T := T i) n
    obtain ⟨z, hz⟩ := hb.equiv.surjective (x i)
    obtain ⟨y, hy⟩ := TensorProduct.mk_surjective (∀ i, T i) (F (∀ i, T i)) (T i) hsur z
    refine ⟨y, ?_⟩
    rw [← hz, ← hy]
    exact ((hb.equiv_tmul 1 y).trans (one_smul _ _)).symm
  choose y hy using hs
  refine ⟨∑ i, (Pi.single i 1 : ∀ i, T i) • y i, fun j => ?_⟩
  rw [map_sum, Finset.sum_eq_single j]
  · rw [pullForms_smul, hy]
    simp
  · intro i _ h
    rw [pullForms_smul]
    simp [h.symm]
  · simp

end Product

section Single

variable {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]
  [Algebra R T] (n : ℕ)

local notation "F" X:arg => ⋀[X]^n (KaehlerDifferential k X)
local notation "ρ" => IsScalarTower.toAlgHom k R T

private theorem comparison_injective [IsScalarTower k R T] [Algebra.Etale R (T ⊗[R] T)] :
    ∃ Φ : T ⊗[R] (T ⊗[R] F R) →ₗ[R] F (T ⊗[R] T), Function.Injective Φ ∧
      ∀ a b x, Φ (a ⊗ₜ (b ⊗ₜ x)) =
        (a ⊗ₜ[R] b) • pullForms (IsScalarTower.toAlgHom k R (T ⊗[R] T)) n x := by
  have h := pullLinear_isBaseChange (k := k) (R := R) (T := T ⊗[R] T) n
  refine ⟨(h.equiv.toLinearMap.restrictScalars R).comp
    (TensorProduct.assoc R T T (F R)).symm.toLinearMap, ?_, fun a b x => ?_⟩
  · exact h.equiv.injective.comp (TensorProduct.assoc R T T (F R)).symm.injective
  · exact h.equiv_tmul (a ⊗ₜ[R] b) x

private theorem single_descent [IsScalarTower k R T] [Algebra.Etale R T]
    [Module.FaithfullyFlat R T] (x : F T)
    (hx : pullForms (Algebra.TensorProduct.includeLeft : T →ₐ[k] T ⊗[R] T) n x =
      pullForms ((Algebra.TensorProduct.includeRight : T →ₐ[R] T ⊗[R] T).restrictScalars k) n x) :
    ∃ y : F R, pullForms ρ n y = x := by
  have h := pullLinear_isBaseChange (k := k) (R := R) (T := T) n
  have : Algebra.Etale R (T ⊗[R] T) := Algebra.Etale.comp R T _
  obtain ⟨Φ, hΦ, hf⟩ := comparison_injective (k := k) (R := R) (T := T) n
  obtain ⟨z, rfl⟩ := h.equiv.surjective x
  have left (z : T ⊗[R] F R) : Φ ((TensorProduct.mk R T (F R) 1).lTensor T z) =
      pullForms (Algebra.TensorProduct.includeLeft : T →ₐ[k] T ⊗[R] T) n (h.equiv z) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul a y =>
      rw [LinearMap.lTensor_tmul, TensorProduct.mk_apply, hf, h.equiv_tmul, pullForms_smul]
      refine congrArg (_ • ·) ?_
      exact (LinearMap.congr_fun (pullForms_comp n ρ
        (Algebra.TensorProduct.includeLeft : T →ₐ[k] T ⊗[R] T)) y)
  have right (z : T ⊗[R] F R) : Φ (1 ⊗ₜ z) =
      pullForms ((Algebra.TensorProduct.includeRight : T →ₐ[R] T ⊗[R] T).restrictScalars k) n
        (h.equiv z) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, map_add, ha, hb]
    | tmul a y =>
      rw [hf, h.equiv_tmul, pullForms_smul]
      refine congrArg (_ • ·) ?_
      have e : IsScalarTower.toAlgHom k R (T ⊗[R] T) =
          ((Algebra.TensorProduct.includeRight : T →ₐ[R] T ⊗[R] T).restrictScalars k).comp ρ :=
        AlgHom.ext fun r =>
          ((Algebra.TensorProduct.includeRight : T →ₐ[R] T ⊗[R] T).commutes r).symm
      rw [e, pullForms_comp]
      rfl
  have hz : TauCeti.Amitsur.d₀ T (F R) z = 0 := by
    apply hΦ
    rw [TauCeti.Amitsur.d₀_def, LinearMap.sub_apply, map_sub, map_zero, left,
      TensorProduct.mk_apply, right, hx, sub_self]
  obtain ⟨y, rfl⟩ := (Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one T (F R) z).mp hz
  exact ⟨y, ((h.equiv_tmul 1 y).trans (one_smul _ _)).symm⟩

private theorem single_injective [IsScalarTower k R T] [Algebra.Etale R T]
    [Module.FaithfullyFlat R T] :
    Function.Injective (pullForms ρ n) := by
  have h := pullLinear_isBaseChange (k := k) (R := R) (T := T) n
  intro x y e
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := T) (F R)
  apply h.equiv.injective
  exact ((h.equiv_tmul 1 x).trans (one_smul _ _)).trans
    (e.trans ((h.equiv_tmul 1 y).trans (one_smul _ _)).symm)

end Single

section Family

variable {k ι : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra k (T i)] (n : ℕ)

local notation "F" X:arg => ⋀[X]^n (KaehlerDifferential k X)

/-- A finite family of étale maps, jointly surjective on spectra. -/
@[expose] def JointlyEtale (φ : ∀ i, R →ₐ[k] T i) : Prop :=
  (∀ i, (φ i).toRingHom.Etale) ∧
    ∀ x : PrimeSpectrum R, ∃ i y, PrimeSpectrum.comap (φ i).toRingHom y = x

private theorem product_cover [Finite ι] (φ : ∀ i, R →ₐ[k] T i) (h : JointlyEtale φ) :
    letI (i : ι) := (φ i).toRingHom.toAlgebra
    Algebra.Etale R (∀ i, T i) ∧ Module.FaithfullyFlat R (∀ i, T i) := by
  let (i : ι) := (φ i).toRingHom.toAlgebra
  have he : Algebra.Etale R (∀ i, T i) := by
    have (i : ι) : Algebra.Etale R (T i) := h.1 i
    infer_instance
  have hf : Module.FaithfullyFlat R (∀ i, T i) := by
    apply Module.FaithfullyFlat.of_comap_surjective
    intro x
    obtain ⟨i, y, hy⟩ := h.2 x
    exact ⟨PrimeSpectrum.comap (Pi.evalRingHom T i) y, hy⟩
  exact ⟨he, hf⟩

/-- A form is determined by its pullbacks along a jointly surjective étale family. -/
theorem forms_separated [Finite ι] (φ : ∀ i, R →ₐ[k] T i) (h : JointlyEtale φ) (x y : F R)
    (e : ∀ i, pullForms (φ i) n x = pullForms (φ i) n y) : x = y := by
  classical
  let (i : ι) := (φ i).toRingHom.toAlgebra
  have : IsScalarTower k R (∀ i, T i) :=
    IsScalarTower.of_algebraMap_eq fun a => ((AlgHom.pi φ).commutes a).symm
  obtain ⟨_, _⟩ := product_cover φ h
  apply single_injective (k := k) (R := R) (T := ∀ i, T i) n
  rw [← sub_eq_zero, ← map_sub]
  apply idempotents_separate n (fun i => Pi.evalAlgHom k T i) (fun i => Function.surjective_eval i)
    (fun i => Pi.single i 1) single_idempotent eval_ker single_span
  intro i
  refine (LinearMap.congr_fun (pullForms_comp n (AlgHom.pi φ) (Pi.evalAlgHom k T i)) (x - y)).symm.trans
    ?_
  change pullForms (φ i) n (x - y) = 0
  rw [map_sub, e, sub_self]

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. Étale descent for relative differential
forms of degree `n`: compatible forms on a finite jointly surjective étale family come from a
form on the base. The compatibility is tested on algebras under two members of the family. -/
theorem forms_glue [Finite ι] (φ : ∀ i, R →ₐ[k] T i) (h : JointlyEtale φ) (x : ∀ i, F (T i))
    (hx : ∀ i j (E : Type u) [CommRing E] [Algebra k E] (a : T i →ₐ[k] E) (b : T j →ₐ[k] E),
      a.comp (φ i) = b.comp (φ j) → pullForms a n (x i) = pullForms b n (x j)) :
    ∃ y : F R, ∀ i, pullForms (φ i) n y = x i := by
  classical
  let (i : ι) := (φ i).toRingHom.toAlgebra
  have (i : ι) : IsScalarTower k R (T i) :=
    IsScalarTower.of_algebraMap_eq fun a => ((φ i).commutes a).symm
  have : IsScalarTower k R (∀ i, T i) :=
    IsScalarTower.of_algebraMap_eq fun a => ((AlgHom.pi φ).commutes a).symm
  obtain ⟨_, _⟩ := product_cover φ h
  obtain ⟨z, hz⟩ := product_surjective n x
  let ev (i : ι) : (∀ i, T i) →ₐ[R] T i := Pi.evalAlgHom R T i
  let g (a : ι × ι) : (∀ i, T i) ⊗[R] (∀ i, T i) →ₐ[R] T a.1 ⊗[R] T a.2 :=
    Algebra.TensorProduct.map (ev a.1) (ev a.2)
  let e (a : ι × ι) : (∀ i, T i) ⊗[R] (∀ i, T i) := (Pi.single a.1 1) ⊗ₜ[R] (Pi.single a.2 1)
  have hev (i : ι) : Function.Surjective (ev i) := Function.surjective_eval i
  have key : pullForms (Algebra.TensorProduct.includeLeft :
        (∀ i, T i) →ₐ[k] (∀ i, T i) ⊗[R] (∀ i, T i)) n z =
      pullForms ((Algebra.TensorProduct.includeRight :
        (∀ i, T i) →ₐ[R] (∀ i, T i) ⊗[R] (∀ i, T i)).restrictScalars k) n z := by
    rw [← sub_eq_zero]
    apply idempotents_separate n (fun a => (g a).restrictScalars k) (e := e)
    · exact fun a => TensorProduct.map_surjective (hev a.1) (hev a.2)
    · intro a
      rw [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul, single_idempotent,
        single_idempotent]
    · intro a
      apply le_antisymm
      · intro w hw
        replace hw : w ∈ RingHom.ker (g a) := hw
        rw [Algebra.TensorProduct.map_ker _ _ (hev a.1) (hev a.2)] at hw
        have hk : w * e a = 0 := by
          have hle : (RingHom.ker (ev a.1)).map (Algebra.TensorProduct.includeLeft :
              (∀ i, T i) →ₐ[R] (∀ i, T i) ⊗[R] (∀ i, T i)) ⊔ (RingHom.ker (ev a.2)).map
              (Algebra.TensorProduct.includeRight : (∀ i, T i) →ₐ[R] (∀ i, T i) ⊗[R] (∀ i, T i)) ≤
              Ideal.torsionOf ((∀ i, T i) ⊗[R] (∀ i, T i)) ((∀ i, T i) ⊗[R] (∀ i, T i)) (e a) := by
            have hz (i : ι) (c : (∀ i, T i)) (hc : ev i c = 0) : c * Pi.single i 1 = 0 := by
              funext j
              rcases eq_or_ne j i with rfl | hj
              · simpa [ev] using hc
              · simp [hj]
            refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_le_iff_le_comap.mpr ?_)
            · intro c hc
              change (c ⊗ₜ[R] (1 : (∀ i, T i))) * e a = 0
              rw [Algebra.TensorProduct.tmul_mul_tmul, hz _ c hc, TensorProduct.zero_tmul]
            · intro c hc
              change ((1 : (∀ i, T i)) ⊗ₜ[R] c) * e a = 0
              rw [Algebra.TensorProduct.tmul_mul_tmul, hz _ c hc, TensorProduct.tmul_zero]
          exact hle hw
        exact Ideal.mem_span_singleton.mpr ⟨w, by rw [sub_mul, one_mul, mul_comm (e a), hk, sub_zero]⟩
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        change g a (1 - e a) = 0
        rw [map_sub, map_one, Algebra.TensorProduct.map_tmul]
        change 1 - (Pi.single a.1 (1 : T a.1) a.1) ⊗ₜ[R] (Pi.single a.2 (1 : T a.2) a.2) = 0
        rw [Pi.single_eq_same, Pi.single_eq_same]
        exact sub_self _
    · cases nonempty_fintype ι
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : (∀ i, T i) ⊗[R] (∀ i, T i)) = ∑ a : ι × ι, e a := by
        rw [Fintype.sum_prod_type]
        change (1 : (∀ i, T i)) ⊗ₜ[R] (1 : (∀ i, T i)) = _
        conv_lhs => rw [← Finset.univ_sum_single (1 : (∀ i, T i)), TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun i _ => TensorProduct.tmul_sum _ _ _
      rw [h1]
      exact Ideal.sum_mem _ fun a _ => Ideal.subset_span ⟨a, rfl⟩
    · rintro ⟨i, j⟩
      rw [map_sub, sub_eq_zero]
      have c := hx i j (T i ⊗[R] T j) Algebra.TensorProduct.includeLeft
        ((Algebra.TensorProduct.includeRight : T j →ₐ[R] T i ⊗[R] T j).restrictScalars k)
        (AlgHom.ext fun r => (Algebra.TensorProduct.includeRight :
          T j →ₐ[R] T i ⊗[R] T j).commutes r |>.symm)
      rw [← hz i, ← hz j, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← pullForms_comp,
        ← pullForms_comp] at c
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← pullForms_comp, ← pullForms_comp]
      convert c using 3
      · apply AlgHom.ext
        intro w
        change (ev i w) ⊗ₜ[R] (ev j 1) = _
        rw [map_one]
        rfl
      · apply AlgHom.ext
        intro w
        change (ev i 1) ⊗ₜ[R] (ev j w) = _
        rw [map_one]
        rfl
  obtain ⟨y, hy⟩ := single_descent (k := k) (R := R) (T := (∀ i, T i)) n z key
  refine ⟨y, fun i => ?_⟩
  rw [← hz i, ← hy]
  exact LinearMap.congr_fun (pullForms_comp n (AlgHom.pi φ) (Pi.evalAlgHom k T i)) y

end Family

end Masullo.Foundations.PrismaticSite.ContinuousForms
