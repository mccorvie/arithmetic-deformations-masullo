module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Twist
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Transition
import Mathlib.RingTheory.PicardGroup

/-!
# The conormal sequence of modules

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17346–17385), the sequence `0 → J/J² → B/J² → C → 0`.

Let `I` be an ideal of `R` whose module is invertible. For an `R`-module `M` we consider the maps of
`R/I²`-modules `(R/I ⊗ M) ⊗ I/I² → R/I² ⊗ M → R/I ⊗ M`. The first map uses the inclusion
`I/I² → R/I²`; no generator of `I` enters its definition. If `I = (d)` and `d` is regular on `M`,
the sequence is short exact (`ConormalData.Generated.shortExact`). It is not exact for every `M`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.Foundations.PrismaticSite.HodgeTate
open scoped TensorProduct

universe u

section Algebra

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  {L M M' : Type*} [AddCommGroup L] [Module T L] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] (j : L →+ S)

private def innerMap (t : T) (m : M) : L →+ S ⊗[R] M where
  toFun l := j (t • l) ⊗ₜ m
  map_zero' := by rw [smul_zero, map_zero, TensorProduct.zero_tmul]
  map_add' l l' := by rw [smul_add, map_add, TensorProduct.add_tmul]

private def firstMap (hj : ∀ (r : R) (l : L), j (algebraMap R T r • l) = algebraMap R S r * j l) :
    T ⊗[R] M →+ L →+ S ⊗[R] M :=
  TensorProduct.liftAddHom
    { toFun := fun t =>
        { toFun := fun m => innerMap j t m
          map_zero' := by ext l; exact TensorProduct.tmul_zero _ _
          map_add' := fun m m' => by ext l; exact TensorProduct.tmul_add _ _ _ }
      map_zero' := by
        ext m l
        change j ((0 : T) • l) ⊗ₜ[R] m = 0
        rw [zero_smul, map_zero, TensorProduct.zero_tmul]
      map_add' := fun t t' => by
        ext m l
        change j ((t + t') • l) ⊗ₜ[R] m = j (t • l) ⊗ₜ m + j (t' • l) ⊗ₜ m
        rw [add_smul, map_add, TensorProduct.add_tmul] }
    (fun r t m => by
      ext l
      change j ((r • t) • l) ⊗ₜ[R] m = j (t • l) ⊗ₜ (r • m)
      rw [Algebra.smul_def, mul_smul, hj, ← TensorProduct.smul_tmul, Algebra.smul_def])

private def inclAdd (hj : ∀ (r : R) (l : L), j (algebraMap R T r • l) = algebraMap R S r * j l) :
    (T ⊗[R] M) ⊗[T] L →+ S ⊗[R] M :=
  TensorProduct.liftAddHom (firstMap j hj) (fun t x l => by
    induction x with
    | add a b ha hb =>
      rw [smul_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, ha, hb]
    | tmul t' m =>
      change j ((t * t') • l) ⊗ₜ[R] m = j (t' • t • l) ⊗ₜ m
      rw [mul_comm, mul_smul])

private theorem inclAdd_tmul
    (hj : ∀ (r : R) (l : L), j (algebraMap R T r • l) = algebraMap R S r * j l)
    (t : T) (m : M) (l : L) :
    inclAdd j hj ((t ⊗ₜ[R] m) ⊗ₜ[T] l) = j (t • l) ⊗ₜ m := rfl

private theorem hom_ext {N : Type*} [AddCommGroup N] {f g : (T ⊗[R] M) ⊗[T] L →+ N}
    (h : ∀ (t : T) (m : M) (l : L), f ((t ⊗ₜ m) ⊗ₜ l) = g ((t ⊗ₜ m) ⊗ₜ l)) : f = g := by
  ext x
  induction x with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul y l =>
    induction y with
    | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]
    | tmul t m => exact h t m l

private theorem unit_surjective (h : Function.Surjective (algebraMap R S)) (x : S ⊗[R] M) :
    ∃ m : M, x = 1 ⊗ₜ m := by
  induction x with
  | add a b ha hb =>
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨m', rfl⟩ := hb
    exact ⟨m + m', (TensorProduct.tmul_add _ _ _).symm⟩
  | tmul s m =>
    obtain ⟨r, rfl⟩ := h s
    exact ⟨r • m, by rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]⟩

private theorem unit_zero (h : Function.Surjective (algebraMap R S)) {d : R}
    (hk : ∀ r, algebraMap R S r = 0 ↔ ∃ a, r = a * d) (m : M)
    (hm : (1 : S) ⊗ₜ[R] m = 0) : ∃ n : M, m = d • n := by
  have ex : Function.Exact (LinearMap.lsmul R R d) (Algebra.linearMap R S) := fun r =>
    (hk r).trans (exists_congr fun a => by
      rw [LinearMap.lsmul_apply, smul_eq_mul, mul_comm d a]
      exact eq_comm)
  obtain ⟨y, hy⟩ := (rTensor_exact M ex h (1 ⊗ₜ m)).mp (by
    rw [LinearMap.rTensor_tmul]
    exact (congrArg (· ⊗ₜ[R] m) (map_one (algebraMap R S))).trans hm)
  have key : ∀ z : R ⊗[R] M, TensorProduct.lid R M (LinearMap.rTensor M (LinearMap.lsmul R R d) z) =
      d • TensorProduct.lid R M z := fun z => by
    induction z with
    | tmul a b => simp only [LinearMap.rTensor_tmul, LinearMap.lsmul_apply, smul_eq_mul,
        TensorProduct.lid_tmul, mul_smul]
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  exact ⟨TensorProduct.lid R M y, by rw [← key, hy, TensorProduct.lid_tmul, one_smul]⟩

private theorem unit_smul_zero {d : R} (hd : algebraMap R S d = 0) (m : M) :
    (1 : S) ⊗ₜ[R] (d • m) = 0 := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, hd, zero_mul, TensorProduct.zero_tmul]

private theorem source_form (hT : Function.Surjective (algebraMap R T)) {e : L}
    (he : ∀ l : L, ∃ r : R, l = algebraMap R T r • e) (x : (T ⊗[R] M) ⊗[T] L) :
    ∃ m : M, x = (1 ⊗ₜ[R] m) ⊗ₜ[T] e := by
  induction x with
  | add a b ha hb =>
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨m', rfl⟩ := hb
    exact ⟨m + m', by rw [TensorProduct.tmul_add, TensorProduct.add_tmul]⟩
  | tmul y l =>
    obtain ⟨r, rfl⟩ := he l
    obtain ⟨m, hm⟩ := unit_surjective hT (algebraMap R T r • y)
    exact ⟨m, by rw [← TensorProduct.smul_tmul, hm]⟩

private theorem incl_injective
    (hj : ∀ (r : R) (l : L), j (algebraMap R T r • l) = algebraMap R S r * j l)
    (hT : Function.Surjective (algebraMap R T)) (hS : Function.Surjective (algebraMap R S)) {d : R}
    (hdT : algebraMap R T d = 0) (hk : ∀ r, algebraMap R S r = 0 ↔ ∃ a, r = a * (d * d)) {e : L}
    (he : ∀ l : L, ∃ r : R, l = algebraMap R T r • e) (hje : j e = algebraMap R S d)
    (hM : Function.Injective fun m : M => d • m) :
    Function.Injective (inclAdd (M := M) j hj) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨m, rfl⟩ := source_form hT he x
  rw [inclAdd_tmul, one_smul, hje, ← mul_one (algebraMap R S d), ← Algebra.smul_def,
    TensorProduct.smul_tmul] at hx
  obtain ⟨n, hn⟩ := unit_zero hS hk _ hx
  have : m = d • n := hM (hn.trans (mul_smul _ _ _))
  rw [this, unit_smul_zero hdT, TensorProduct.zero_tmul]

private theorem incl_exact
    (hj : ∀ (r : R) (l : L), j (algebraMap R T r • l) = algebraMap R S r * j l)
    (hT : Function.Surjective (algebraMap R T)) {d : R}
    (hk : ∀ r, algebraMap R T r = 0 ↔ ∃ a, r = a * d) {e : L} (hje : j e = algebraMap R S d)
    (m : M) (hm : (1 : T) ⊗ₜ[R] m = 0) :
    ∃ x, inclAdd j hj x = (1 : S) ⊗ₜ[R] m := by
  obtain ⟨n, rfl⟩ := unit_zero hT hk m hm
  refine ⟨(1 ⊗ₜ n) ⊗ₜ e, ?_⟩
  rw [inclAdd_tmul, one_smul, hje, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

end Algebra

section Twist

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (σ : R →+* S) (ρ : R →+* T)
  (τ : S →+* T) (L : ModuleCat.{u} T)

/-- Tensor product with a module over `T`, followed by restriction of scalars along `S → T`. -/
@[expose] def twistRestrict : ModuleCat.{u + 1} T ⥤ ModuleCat.{u + 1} S :=
  tensorFunctor L ⋙ ModuleCat.restrictScalars.{u + 1} τ

theorem twistRestrict_isRightAdjoint [Module.Invertible T L] :
    (twistRestrict τ L).IsRightAdjoint := by
  have := tensorFunctor_isEquivalence L
  have := (ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} τ).isRightAdjoint
  exact inferInstanceAs (tensorFunctor L ⋙ ModuleCat.restrictScalars.{u + 1} τ).IsRightAdjoint

theorem twistRestrict_isLeftAdjoint [Module.Invertible T L] :
    (twistRestrict τ L).IsLeftAdjoint := by
  have := tensorFunctor_isEquivalence L
  have := (ModuleCat.restrictCoextendScalarsAdj.{u + 1, u, u} τ).isLeftAdjoint
  exact inferInstanceAs (tensorFunctor L ⋙ ModuleCat.restrictScalars.{u + 1} τ).IsLeftAdjoint

instance tensorFunctor_additive : (tensorFunctor.{u} L).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.rTensor_add L f.hom g.hom)

instance twistRestrict_additive : (twistRestrict.{u} τ L).Additive :=
  inferInstanceAs (tensorFunctor L ⋙ ModuleCat.restrictScalars.{u + 1} τ).Additive

variable (j : L →+ S)

private def twistInclApp (h : ρ = τ.comp σ) (hj : ∀ (r : R) (l : L), j (ρ r • l) = σ r * j l)
    (hσ : Function.Surjective σ) (M : ModuleCat.{u + 1} R) :
    (twistRestrict τ L).obj ((ModuleCat.extendScalars.{u, u, u + 1} ρ).obj M) ⟶
      (ModuleCat.extendScalars.{u, u, u + 1} σ).obj M :=
  letI := ρ.toAlgebra
  letI := σ.toAlgebra
  ModuleCat.ofHom (X := (twistRestrict τ L).obj ((ModuleCat.extendScalars.{u, u, u + 1} ρ).obj M))
    (Y := (ModuleCat.extendScalars.{u, u, u + 1} σ).obj M)
    { toFun := inclAdd (R := R) (S := S) (T := T) (L := L) (M := M) j hj
      map_add' := map_add _
      map_smul' := fun s x => by
        obtain ⟨r, rfl⟩ := hσ s
        subst h
        have key : (inclAdd (R := R) (S := S) (T := T) (L := L) (M := M) j hj).comp
            (DistribSMul.toAddMonoidHom ((T ⊗[R] M) ⊗[T] L) (τ (σ r))) =
            (DistribSMul.toAddMonoidHom (S ⊗[R] M) (σ r)).comp
              (inclAdd (R := R) (S := S) (T := T) (L := L) (M := M) j hj) := by
          refine hom_ext fun t m l => ?_
          change j ((τ (σ r) * t) • l) ⊗ₜ[R] m = (σ r * j (t • l)) ⊗ₜ[R] m
          rw [mul_smul]
          exact congrArg (· ⊗ₜ[R] m) (hj r (t • l))
        exact DFunLike.congr_fun key x }

/-- The map `(T ⊗ M) ⊗ L → S ⊗ M` of `S`-modules given by a semilinear map `j : L → S`. -/
def twistIncl (h : ρ = τ.comp σ) (hj : ∀ (r : R) (l : L), j (ρ r • l) = σ r * j l)
    (hσ : Function.Surjective σ) :
    ModuleCat.extendScalars.{u, u, u + 1} ρ ⋙ twistRestrict τ L ⟶
      ModuleCat.extendScalars.{u, u, u + 1} σ where
  app M := twistInclApp σ ρ τ L j h hj hσ M
  naturality M N f := by
    let := ρ.toAlgebra
    let := σ.toAlgebra
    refine ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective ?_)
    exact hom_ext (R := R) (T := T) (L := L) (M := M) fun t m l => rfl

theorem twistIncl_tmul (h : ρ = τ.comp σ) (hj : ∀ (r : R) (l : L), j (ρ r • l) = σ r * j l)
    (hσ : Function.Surjective σ) (M : ModuleCat.{u + 1} R) (t : T) (m : M) (l : L) :
    letI := ρ.toAlgebra
    letI := σ.toAlgebra
    ((twistIncl σ ρ τ L j h hj hσ).app M).hom
      (show (twistRestrict τ L).obj ((ModuleCat.extendScalars.{u, u, u + 1} ρ).obj M) from
        ((t ⊗ₜ[R] m : T ⊗[R] M) ⊗ₜ[T] l : (T ⊗[R] M) ⊗[T] L)) =
      (show (ModuleCat.extendScalars.{u, u, u + 1} σ).obj M from
        (j (t • l) ⊗ₜ[R] m : S ⊗[R] M)) := by rfl

/-- The projection `S ⊗ M → T ⊗ M`. It is the transpose of the unit for the composite. -/
@[expose] def twistProj (h : ρ = τ.comp σ) : ModuleCat.extendScalars.{u, u, u + 1} σ ⟶
    ModuleCat.extendScalars.{u, u, u + 1} ρ ⋙ ModuleCat.restrictScalars.{u + 1} τ where
  app M := formalTransition (ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} σ)
    (ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} ρ)
    (ModuleCat.restrictScalarsComp' σ τ ρ h).symm M
  naturality _ _ f := formalTransition_natural _ _ _ f

theorem twistProj_tmul (h : ρ = τ.comp σ) (M : ModuleCat.{u + 1} R) (s : S) (m : M) :
    letI := ρ.toAlgebra
    letI := σ.toAlgebra
    ((twistProj σ ρ τ h).app M).hom
      (show (ModuleCat.extendScalars.{u, u, u + 1} σ).obj M from (s ⊗ₜ[R] m : S ⊗[R] M)) =
      (show (ModuleCat.restrictScalars.{u + 1} τ).obj
        ((ModuleCat.extendScalars.{u, u, u + 1} ρ).obj M) from (τ s ⊗ₜ[R] m : T ⊗[R] M)) := by
  let := ρ.toAlgebra
  let := σ.toAlgebra
  change (τ s • (1 ⊗ₜ[R] m) : T ⊗[R] M) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Twist

section Data

variable (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]

/-- Rings `R → S → T` with an invertible `T`-module `L` and a map `L → S`, as for `S = R/I²`,
`T = R/I` and `L = I/I²`. -/
structure ConormalData where
  /-- The map to the thickening. -/
  σ : R →+* S
  /-- The map to the quotient. -/
  ρ : R →+* T
  /-- The projection. -/
  τ : S →+* T
  comp : ρ = τ.comp σ
  /-- The conormal module. -/
  L : ModuleCat.{u} T
  /-- The inclusion of the conormal module in the thickening. -/
  j : L →+ S
  smul : ∀ (r : R) (l : L), j (ρ r • l) = σ r * j l
  proj_zero : ∀ l, τ (j l) = 0
  surjective : Function.Surjective σ
  surjective_quot : Function.Surjective ρ
  invertible : Module.Invertible T L

attribute [instance] ConormalData.invertible

variable {R S T}

/-- The kernels of `R → S` and `R → T` are generated by `d²` and `d`, and `L` by the class `e`
of `d`. -/
structure ConormalData.Generated (c : ConormalData R S T) (d : R) (e : c.L) : Prop where
  regular : d ∈ nonZeroDivisors R
  ker_thick : ∀ r, c.σ r = 0 ↔ ∃ a, r = a * (d * d)
  ker : ∀ r, c.ρ r = 0 ↔ ∃ a, r = a * d
  incl : c.j e = c.σ d
  spans : ∀ l : c.L, ∃ r : R, l = c.ρ r • e

/-- The rings `R → R/I² → R/I` with the conormal module `I/I²` and its canonical inclusion. -/
@[expose] def ConormalData.ofIdeal (I : Ideal R) [Module.Invertible R I] :
    ConormalData R (R ⧸ I ^ 2) (R ⧸ I) where
  σ := Ideal.Quotient.mk (I ^ 2)
  ρ := Ideal.Quotient.mk I
  τ := Ideal.Quotient.factor (Ideal.pow_le_self (I := I) two_ne_zero)
  comp := (Ideal.Quotient.factor_comp_mk _).symm
  L := ModuleCat.of (R ⧸ I) I.Cotangent
  j := I.cotangentToQuotientSquare.toAddMonoidHom
  smul r l := (I.cotangentToQuotientSquare.map_smul r l).trans (Algebra.smul_def r _)
  proj_zero l := by
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective l
    exact Ideal.Quotient.eq_zero_iff_mem.mpr x.property
  surjective := Ideal.Quotient.mk_surjective
  surjective_quot := Ideal.Quotient.mk_surjective
  invertible := by
    let e : (R ⧸ I) ⊗[R] I ≃ₗ[R] I.Cotangent := TensorProduct.quotTensorEquivQuotSMul I I
    have h : Module.Invertible (R ⧸ I) I.Cotangent :=
      .congr (e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective)
    exact h

/-- A regular generator of the ideal, with its class in the conormal module. -/
theorem ConormalData.ofIdeal_generated (I : Ideal R) [Module.Invertible R I] (d : R)
    (hI : I = Ideal.span {d}) (hd : d ∈ nonZeroDivisors R) (hm : d ∈ I) :
    (ConormalData.ofIdeal I).Generated d (I.toCotangent ⟨d, hm⟩) where
  regular := hd
  ker_thick r := by
    refine Ideal.Quotient.eq_zero_iff_mem.trans ?_
    rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton', pow_two]
    exact exists_congr fun a => eq_comm
  ker r := by
    refine Ideal.Quotient.eq_zero_iff_mem.trans ?_
    rw [hI, Ideal.mem_span_singleton']
    exact exists_congr fun a => eq_comm
  incl := by rfl
  spans l := by
    obtain ⟨⟨x, hx⟩, rfl⟩ := I.toCotangent_surjective l
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hI.le hx)
    exact ⟨a, I.toCotangent.map_smul a ⟨d, hm⟩⟩

end Data

section Exact

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (c : ConormalData R S T)

namespace ConormalData

/-- The restriction to `S` of the tensor product with the conormal module. -/
@[expose] def twist : ModuleCat.{u + 1} T ⥤ ModuleCat.{u + 1} S := twistRestrict c.τ c.L

instance twist_additive : c.twist.Additive := twistRestrict_additive c.τ c.L

instance twist_isRightAdjoint : c.twist.IsRightAdjoint := twistRestrict_isRightAdjoint c.τ c.L

instance twist_isLeftAdjoint : c.twist.IsLeftAdjoint := twistRestrict_isLeftAdjoint c.τ c.L

/-- The map `(T ⊗ M) ⊗ L → S ⊗ M`. -/
def incl : ModuleCat.extendScalars.{u, u, u + 1} c.ρ ⋙ c.twist ⟶
    ModuleCat.extendScalars.{u, u, u + 1} c.σ :=
  twistIncl c.σ c.ρ c.τ c.L c.j c.comp c.smul c.surjective

theorem incl_tmul (M : ModuleCat.{u + 1} R) (t : T) (m : M) (l : c.L) :
    letI := c.ρ.toAlgebra
    letI := c.σ.toAlgebra
    (c.incl.app M).hom
      (show c.twist.obj ((ModuleCat.extendScalars.{u, u, u + 1} c.ρ).obj M) from
        ((t ⊗ₜ[R] m : T ⊗[R] M) ⊗ₜ[T] l : (T ⊗[R] M) ⊗[T] c.L)) =
      (show (ModuleCat.extendScalars.{u, u, u + 1} c.σ).obj M from
        (c.j (t • l) ⊗ₜ[R] m : S ⊗[R] M)) := by rfl

/-- The map `S ⊗ M → T ⊗ M`. -/
@[expose] def proj : ModuleCat.extendScalars.{u, u, u + 1} c.σ ⟶
    ModuleCat.extendScalars.{u, u, u + 1} c.ρ ⋙ ModuleCat.restrictScalars.{u + 1} c.τ :=
  twistProj c.σ c.ρ c.τ c.comp

theorem incl_proj (M : ModuleCat.{u + 1} R) : c.incl.app M ≫ c.proj.app M = 0 := by
  let := c.ρ.toAlgebra
  let := c.σ.toAlgebra
  refine ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective ?_)
  refine hom_ext (R := R) (T := T) (L := c.L) (M := M) fun t m l => ?_
  refine (twistProj_tmul c.σ c.ρ c.τ c.comp M (c.j (t • l)) m).trans ?_
  change (c.τ (c.j (t • l)) ⊗ₜ[R] m : T ⊗[R] M) = 0
  rw [c.proj_zero, TensorProduct.zero_tmul]

variable {c} {d : R} {e : c.L}

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. If multiplication by the generator is injective
on `M`, the conormal sequence of `M` is short exact. -/
theorem Generated.shortExact (g : c.Generated d e) (M : ModuleCat.{u + 1} R)
    (hM : Mono (d • 𝟙 M)) : (ShortComplex.mk _ _ (c.incl_proj M)).ShortExact := by
  let := c.ρ.toAlgebra
  let := c.σ.toAlgebra
  have hr : Function.Injective fun m : M => d • m := (ModuleCat.mono_iff_injective _).mp hM
  have h₁ : Mono (c.incl.app M) := (ModuleCat.mono_iff_injective _).mpr
    (incl_injective (R := R) (S := S) (T := T) (L := c.L) (M := M) c.j c.smul c.surjective_quot
      c.surjective ((g.ker d).mpr ⟨1, (one_mul d).symm⟩) g.ker_thick g.spans g.incl hr)
  have h₂ : Epi (c.proj.app M) := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    obtain ⟨m, hm⟩ := unit_surjective (R := R) (S := T) (M := M) c.surjective_quot y
    refine ⟨((1 : S) ⊗ₜ[R] m : S ⊗[R] M), ?_⟩
    refine (twistProj_tmul c.σ c.ρ c.τ c.comp M 1 m).trans ?_
    refine Eq.trans ?_ hm.symm
    exact congrArg (· ⊗ₜ[R] m) (map_one c.τ)
  refine { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr fun x =>
    ⟨fun hx => ?_, ?_⟩ }
  · obtain ⟨m, rfl⟩ := unit_surjective (R := R) (S := S) (M := M) c.surjective x
    refine incl_exact (R := R) (S := S) (T := T) (L := c.L) (M := M) c.j c.smul c.surjective_quot
      g.ker g.incl m (Eq.trans ?_ hx)
    refine Eq.trans ?_ (twistProj_tmul c.σ c.ρ c.τ c.comp M 1 m).symm
    exact congrArg (· ⊗ₜ[R] m) (map_one c.τ).symm
  · rintro ⟨y, rfl⟩
    exact ConcreteCategory.congr_hom (c.incl_proj M) y

end ConormalData

end Exact

section Elements

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)

/-- The element `1 ⊗ m` of the extension of scalars. -/
@[expose] def reduceTerm (M : ModuleCat.{u + 1} R) (m : M) :
    (ModuleCat.extendScalars.{u, u, u + 1} σ).obj M :=
  letI := σ.toAlgebra
  ((1 : S) ⊗ₜ[R] m : S ⊗[R] M)

theorem reduceTerm_map {M N : ModuleCat.{u + 1} R} (f : M ⟶ N) (m : M) :
    (ModuleCat.extendScalars.{u, u, u + 1} σ).map f (reduceTerm σ M m) =
      reduceTerm σ N (f m) := by rfl

theorem reduceTerm_zero (M : ModuleCat.{u + 1} R) : reduceTerm σ M 0 = 0 :=
  letI := σ.toAlgebra
  TensorProduct.tmul_zero M (1 : S)

theorem reduceTerm_surjective (hσ : Function.Surjective σ) (M : ModuleCat.{u + 1} R)
    (x : (ModuleCat.extendScalars.{u, u, u + 1} σ).obj M) : ∃ m : M, x = reduceTerm σ M m := by
  let := σ.toAlgebra
  exact unit_surjective (R := R) (S := S) (M := M) hσ x

/-- An element vanishes in `S ⊗ M` exactly if it is divisible by a generator of the kernel. -/
theorem reduceTerm_eq_zero (hσ : Function.Surjective σ) {d : R}
    (hk : ∀ r, σ r = 0 ↔ ∃ a, r = a * d) (M : ModuleCat.{u + 1} R) (m : M)
    (hm : reduceTerm σ M m = 0) : ∃ n : M, m = d • n := by
  let := σ.toAlgebra
  exact unit_zero (R := R) (S := S) (M := M) hσ hk m hm

variable {T : Type u} [CommRing T] (c : ConormalData R S T)

theorem ConormalData.proj_reduceTerm (M : ModuleCat.{u + 1} R) (m : M) :
    c.proj.app M (reduceTerm c.σ M m) = reduceTerm c.ρ M m := by
  let := c.ρ.toAlgebra
  refine (twistProj_tmul c.σ c.ρ c.τ c.comp M 1 m).trans ?_
  exact congrArg (· ⊗ₜ[R] m) (map_one c.τ)

/-- The element `n ⊗ e` of the conormal twist of a module. -/
@[expose] def ConormalData.twistTerm (e : c.L) (N : ModuleCat.{u + 1} T) (n : N) : c.twist.obj N :=
  (n ⊗ₜ[T] e : N ⊗[T] c.L)

theorem ConormalData.twistTerm_map (e : c.L) {N N' : ModuleCat.{u + 1} T} (f : N ⟶ N') (n : N) :
    c.twist.map f (c.twistTerm e N n) = c.twistTerm e N' (f n) := by rfl

variable {c} in
/-- The inclusion of the conormal sequence sends `(1 ⊗ m) ⊗ [d]` to `1 ⊗ d m`. -/
theorem ConormalData.Generated.incl_twistTerm {d : R} {e : c.L} (g : c.Generated d e)
    (M : ModuleCat.{u + 1} R) (m : M) :
    c.incl.app M (c.twistTerm e _ (reduceTerm c.ρ M m)) = reduceTerm c.σ M (d • m) := by
  let := c.ρ.toAlgebra
  let := c.σ.toAlgebra
  refine (c.incl_tmul M 1 m e).trans ?_
  change (c.j ((1 : T) • e) ⊗ₜ[R] m : S ⊗[R] M) = (1 : S) ⊗ₜ[R] (d • m)
  rw [one_smul, g.incl, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rfl

variable {c} in
/-- The conormal twist is free on the class of a generator: `n ↦ n ⊗ e` is bijective. -/
theorem ConormalData.Generated.twistTerm_bijective {d : R} {e : c.L} (g : c.Generated d e)
    (N : ModuleCat.{u + 1} T) : Function.Bijective (c.twistTerm e N) := by
  have hs : Function.Surjective (LinearMap.toSpanSingleton T c.L e) := fun l => by
    obtain ⟨r, hr⟩ := g.spans l
    exact ⟨c.ρ r, hr.symm⟩
  have hi : Function.Injective (LinearMap.toSpanSingleton T c.L e) := by
    refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
    have : FaithfulSMul T c.L := inferInstance
    refine eq_of_smul_eq_smul (α := c.L) fun l => ?_
    obtain ⟨s, rfl⟩ := hs l
    rw [LinearMap.toSpanSingleton_apply, smul_comm, show t • e = 0 from ht, smul_zero, zero_smul]
  let E := LinearEquiv.ofBijective _ ⟨hi, hs⟩
  have h : c.twistTerm e N = (TensorProduct.rid T N).symm ≪≫ₗ E.lTensor N := by
    funext n
    change n ⊗ₜ[T] e = n ⊗ₜ[T] ((1 : T) • e)
    rw [one_smul]
  rw [h]
  exact LinearEquiv.bijective _

end Elements

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
