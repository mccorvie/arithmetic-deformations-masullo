module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.FiniteTests

/-! Complete III.4.2.3.3–III.4.2.3.4, pp. 317–319.
Passing from divided monomials at finite precision to restricted cochains. -/

public section

noncomputable section

namespace Masullo.ADIII.RestrictedBasis

open NumberField CategoryTheory Limits Opposite

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

section Sums

variable {ι L L' : Type*} [AddCommGroup L] [AddCommGroup L']

/-- The support condition is part of a finite expansion. -/
@[expose] def Total (f : ι → L) (x : L) : Prop :=
  ∃ s : Finset ι, (∀ i ∉ s, f i = 0) ∧ x = ∑ i ∈ s, f i

private theorem Total.unique {f : ι → L} {x y : L} (hx : Total f x) (hy : Total f y) : x = y := by
  classical
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  exact (Finset.sum_subset (Finset.subset_union_left (s₁ := s) (s₂ := t))
    (fun i _ hi ↦ hs i hi)).trans
    (Finset.sum_subset Finset.subset_union_right (fun i _ hi ↦ ht i hi)).symm

private theorem Total.add {f g : ι → L} {x y : L} (hx : Total f x) (hy : Total g y) :
    Total (fun i ↦ f i + g i) (x + y) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  refine ⟨s ∪ t, fun i hi ↦ ?_, ?_⟩
  · have h := not_or.mp (mt Finset.mem_union.mpr hi)
    simp only [hs i h.1, ht i h.2, add_zero]
  · rw [Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_subset Finset.subset_union_left (fun i _ hi ↦ hs i hi))
      (Finset.sum_subset Finset.subset_union_right (fun i _ hi ↦ ht i hi))

private theorem Total.map {f : ι → L} {x : L} (hx : Total f x) (p : L →+ L') :
    Total (fun i ↦ p (f i)) (p x) := by
  obtain ⟨s, hs, rfl⟩ := hx
  exact ⟨s, fun i hi ↦ by simp only [hs i hi, map_zero], map_sum p _ _⟩

end Sums

section Tower

variable {B : Type} [CommRing B] (T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} B)) ℕ)
local notation "RS" => ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := B))))

/-- Projection in a single degree, after restriction of scalars. -/
@[expose] def proj (a r : ℕ) := ((RS).map ((limit.π T (op r)).f a)).hom

/-- Transition in a single degree. -/
@[expose] def trans (a : ℕ) {r s : ℕ} (h : r ≤ s) :=
  ((RS).map ((T.map (homOfLE h).op).f a)).hom

private theorem compatible (a : ℕ) {r s : ℕ} (h : r ≤ s) (x : (RS).obj ((limit T).X a)) :
    trans T a h (proj T a s x) = proj T a r x := by
  exact ConcreteCategory.congr_hom (congrArg (fun f ↦ HomologicalComplex.Hom.f f a)
    (limit.w T (homOfLE h).op)) x

private theorem assemble (a : ℕ) (x : ∀ r : ℕ, (RS).obj ((T.obj (op r)).X a))
    (h : ∀ {r s : ℕ} (e : r ≤ s), trans T a e (x s) = x r) :
    ∃ y : (RS).obj ((limit T).X a), ∀ r, proj T a r y = x r := by
  let E := HomologicalComplex.eval (ModuleCat.{1} (ULift.{1} B)) (ComplexShape.up ℕ) a
  let L := isLimitOfPreserves (forget _) (isLimitOfPreserves E (limit.isLimit T))
  obtain ⟨y, hy, _⟩ := (Types.isLimit_iff _).mp ⟨L⟩ (fun r ↦ x r.unop)
    (fun f ↦ h (leOfHom f.unop))
  exact ⟨y, fun r ↦ hy (op r)⟩

/-- For a fixed monomial, stabilize its coefficient at each vertex precision.
The bound needed for recovery may depend on the monomial. -/
private theorem recover {Y : ℕ → ModuleCat.{1} B}
    (m : ∀ r, (RS).obj ((limit T).X 0) →ₗ[B] Y r)
    (low : ∀ r x y, proj T 0 r x = proj T 0 r y → m r x = m r y)
    (high : ∀ r, ∃ s, ∀ x y, m s x = m s y → proj T 0 r x = proj T 0 r y)
    (v : ℕ → (RS).obj ((limit T).X 0))
    (hv : ∀ r s, r ≤ s → m r (v s) = m r (v r)) :
    ∃ x, ∀ r, m r x = m r (v r) := by
  choose b hb using high
  let x (r) := proj T 0 r (v (b r))
  have hx (r k) (h : b r ≤ k) : proj T 0 r (v k) = x r := hb r _ _ (hv _ _ h)
  have hc {r s} (h : r ≤ s) : trans T 0 h (x s) = x r := by
    rw [← hx s (max (b r) (b s)) (le_max_right _ _), compatible, hx r _ (le_max_left _ _)]
  obtain ⟨y, hy⟩ := assemble T 0 x hc
  refine ⟨y, fun r ↦ ?_⟩
  let k := max (b r) r
  exact (low r y (v k) ((hy r).trans (hx r k (le_max_left _ _)).symm)).trans
    (hv _ _ (le_max_right _ _))

end Tower

section Basis

variable {l a : ℕ} (T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℕ)
local notation "RS" => ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := 𝓞 H))))
local notation "Coeffs" => (Functor.obj (RS) (HomologicalComplex.X (limit T) 0) : ModuleCat (𝓞 H))
local notation "Vals" => (Functor.obj (RS) (HomologicalComplex.X (limit T) a) : ModuleCat (𝓞 H))
local notation "ι" => Fin a → NonzeroMultiIndex l

variable {Y : ℕ → ModuleCat.{1} (𝓞 H)}
    (p : ∀ r : ℕ,
      (ModuleCat.restrictScalars.{1,0,1} (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom).obj
        ((T.obj (op r)).X a) →ₗ[𝓞 H] Y r)
    (m : ∀ r, (Fin a → NonzeroMultiIndex l) →
      (ModuleCat.restrictScalars.{1,0,1} (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom).obj
        ((limit T).X 0) →ₗ[𝓞 H] Y r)

/-- Every normalized section has a finite expansion and any two
expansions agree term by term in the target. -/
@[expose] def Spans (r : ℕ) : Prop :=
  (∀ y, ∃ v : (ι) → Coeffs, Total (fun i ↦ m r i (v i)) (p r y)) ∧
  ∀ (v w : (ι) → Coeffs) y, Total (fun i ↦ m r i (v i)) y →
    Total (fun i ↦ m r i (w i)) y → ∀ i, m r i (v i) = m r i (w i)

/-- At a single precision, the normalized subspace is the internal
direct sum of the monomial images. The coefficient maps need not be
injective at this precision. -/
@[expose] def AtLevel (r : ℕ) : Prop :=
  (∀ i x, ∃ y, p r y = m r i x) ∧ Spans T p m r

/-- Two separate tests on the kernel of multiplication by one monomial.
For a fixed exponent one recovers any prescribed vertex precision.
For a fixed factorial the divisibility test is uniform in the exponent. -/
@[expose] def Detects : Prop :=
  (∀ i r, ∃ s, ∀ x y, m s i x = m s i y → proj T 0 r x = proj T 0 r y) ∧
  ∀ r, ∃ s, ∀ i x, m s i x = 0 → ∃ y, x = scalarFactorial M r • y

/-- The two tests at finite precision, plus the correction required
between successive vertex quotients. A correction at precision `r+n+1`
may be divided by the `r`th factorial without changing precision `n`. -/
@[expose] def FiniteKernels : Prop :=
  (∀ i r, ∃ s, ∀ x y, m s i x = m s i y → proj T 0 r x = proj T 0 r y) ∧
  (∀ r i x, m r i x = 0 → ∃ y, proj T 0 r x = proj T 0 r (scalarFactorial M r • y)) ∧
  ∀ r n x, proj T 0 (r+n) x = 0 → ∃ y, proj T 0 n y = 0 ∧
    proj T 0 (r+n+1) x = proj T 0 (r+n+1) (scalarFactorial M r • y)

private theorem lower_eq {r s : ℕ} (h : r ≤ s) {x y : Coeffs}
    (e : proj T 0 s x = proj T 0 s y) : proj T 0 r x = proj T 0 r y := by
  rw [← compatible T 0 h, ← compatible T 0 h y, e]

/-- Successive corrections construct an actual quotient in the limit.
There is no cancellation of a scalar on a possibly torsion module. -/
theorem detects_of_finite (h : FiniteKernels M T m) : Detects M T m := by
  refine ⟨h.1, fun r ↦ ⟨r, fun i x hx ↦ ?_⟩⟩
  let c := scalarFactorial M r
  let S (n : ℕ) := {y : Coeffs // proj T 0 (r+n) x = proj T 0 (r+n) (c • y)}
  have step (n : ℕ) (y : S n) : ∃ z : S (n+1), proj T 0 n z.val = proj T 0 n y.val := by
    obtain ⟨b, hb, he⟩ := h.2.2 r n (x - c • y.val) (by
      rw [map_sub]
      exact sub_eq_zero.mpr y.property)
    refine ⟨⟨y.val + b, ?_⟩, by rw [map_add, hb, add_zero]⟩
    rw [map_sub, sub_eq_iff_eq_add] at he
    rw [← Nat.add_assoc, smul_add, map_add, add_comm (proj T 0 _ _)]
    exact he
  obtain ⟨z, hz⟩ := h.2.1 r i x hx
  let v : ∀ n, S n := Nat.rec (motive := S) ⟨z, hz⟩ (fun n y ↦ (step n y).choose)
  have hc (n) : proj T 0 n (v (n+1)).val = proj T 0 n (v n).val :=
    (step n (v n)).choose_spec
  have hv {n k} (e : n ≤ k) : proj T 0 n (v k).val = proj T 0 n (v n).val := by
    induction e with
    | refl => rfl
    | @step k hk ih => exact (lower_eq T hk (hc k)).trans ih
  obtain ⟨y, hy⟩ := assemble T 0 (fun n ↦ proj T 0 n (v n).val)
    (fun e ↦ (compatible T 0 e _).trans (hv e))
  refine ⟨y, tower_ext T 0 _ _ (fun n ↦ ?_)⟩
  have he := lower_eq T (Nat.le_add_left n r) (v n).property
  rw [map_smul, ← hy, ← map_smul] at he
  exact he

private def Represents (u : dividedDiffCochains M Coeffs l a) (x : Vals) : Prop :=
  ∀ r, Total (fun i ↦ m r i (dividedDiffCochainsCoeff M u i)) (p r (proj T a r x))

private theorem specialize
    (tr : ∀ {r s : ℕ}, r ≤ s → Y s →ₗ[𝓞 H] Y r)
    (hp : ∀ {r s : ℕ} (e : r ≤ s) x, tr e (p s x) = p r (trans T a e x))
    (hm : ∀ {r s : ℕ} (e : r ≤ s) i x, tr e (m s i x) = m r i x)
    {r s : ℕ} (e : r ≤ s) (x : (RS).obj ((T.obj (op s)).X a)) (v : (ι) → Coeffs)
    (h : Total (fun i ↦ m s i (v i)) (p s x)) :
    Total (fun i ↦ m r i (v i)) (p r (trans T a e x)) := by
  simpa only [LinearMap.toAddMonoidHom_coe, hp, hm] using h.map (tr e).toAddMonoidHom

/-- Constructing the forward map uses only finite support, normalization
of each term and functoriality under change of precision. -/
private theorem forward
    (inj : ∀ r, Function.Injective (p r))
    (tr : ∀ {r s : ℕ}, r ≤ s → Y s →ₗ[𝓞 H] Y r)
    (hp : ∀ {r s : ℕ} (e : r ≤ s) x, tr e (p s x) = p r (trans T a e x))
    (hm : ∀ {r s : ℕ} (e : r ≤ s) i x, tr e (m s i x) = m r i x)
    (h : ∀ r, AtLevel T p m r)
    (fin : ∀ r (u : dividedDiffCochains M Coeffs l a), ∃ s : Finset (ι),
      ∀ i ∉ s, m r i (dividedDiffCochainsCoeff M u i) = 0)
    (u : dividedDiffCochains M Coeffs l a) :
    ∃! x, Represents M T p m u x := by
  let v := dividedDiffCochainsCoeff M u
  have hh (r) : ∃ x, Total (fun i ↦ m r i (v i)) (p r x) := by
    obtain ⟨s, hs⟩ := fin r u
    choose y hy using fun i ↦ (h r).1 i (v i)
    exact ⟨∑ i ∈ s, y i, s, hs, by simp only [map_sum, hy]⟩
  choose x hx using hh
  obtain ⟨y, hy⟩ := assemble T a x (fun {r s} e ↦ inj r
    ((specialize T p m tr hp hm e _ v (hx s)).unique (hx r)))
  refine ⟨y, fun r ↦ by rw [hy]; exact hx r, fun z hz ↦ ?_⟩
  apply tower_ext T a
  exact fun r ↦ inj r (((hz r).unique (hx r)).trans (congrArg (p r) (hy r).symm))

private theorem backward
    (tr : ∀ {r s : ℕ}, r ≤ s → Y s →ₗ[𝓞 H] Y r)
    (hp : ∀ {r s : ℕ} (e : r ≤ s) x, tr e (p s x) = p r (trans T a e x))
    (hm : ∀ {r s : ℕ} (e : r ≤ s) i x, tr e (m s i x) = m r i x)
    (low : ∀ r i x y, proj T 0 r x = proj T 0 r y → m r i x = m r i y)
    (h : ∀ r, AtLevel T p m r) (hd : Detects M T m) (z : Vals) :
    ∃ u, Represents M T p m u z := by
  choose v hv using fun r ↦ (h r).2.1 (proj T a r z)
  have hc (i : ι) (r s) (e : r ≤ s) : m r i (v s i) = m r i (v r i) := by
    have he := specialize T p m tr hp hm e _ (v s) (hv s)
    rw [compatible] at he
    exact (h r).2.2 _ _ _ he (hv r) i
  choose x hx using fun i ↦ recover T (fun r ↦ m r i) (fun r ↦ low r i)
    (hd.1 i) (fun r ↦ v r i) (hc i)
  have hr : x ∈ dividedDiffSubmodule M Coeffs l a := by
    rw [mem_dividedDiffSubmodule_iff]
    intro r
    obtain ⟨s, hs⟩ := hd.2 r
    obtain ⟨t, ht, -⟩ := hv s
    refine t.finite_toSet.subset fun i hi ↦ ?_
    by_contra hn
    exact hi (hs i _ ((hx i s).trans (ht i hn)))
  obtain ⟨e, he⟩ := dividedDiffCochainsCoeff_equiv M (N := Coeffs) (l := l) (a := a)
  refine ⟨e.symm ⟨x, hr⟩, fun r ↦ ?_⟩
  simp only [← he, e.apply_symm_apply, hx]
  exact hv r

/-- Paper: Complete (III.4.2.3.5), pp. 317–319. A system of finite
decompositions with the two kernel tests identifies the inverse limit
with factorially restricted coefficient families. -/
theorem equiv
    (inj : ∀ r, Function.Injective (p r))
    (tr : ∀ {r s : ℕ}, r ≤ s → Y s →ₗ[𝓞 H] Y r)
    (hp : ∀ {r s : ℕ} (e : r ≤ s) x, tr e (p s x) = p r (trans T a e x))
    (hm : ∀ {r s : ℕ} (e : r ≤ s) i x, tr e (m s i x) = m r i x)
    (low : ∀ r i x y, proj T 0 r x = proj T 0 r y → m r i x = m r i y)
    (fin : ∀ r (u : dividedDiffCochains M Coeffs l a), ∃ s : Finset (ι),
      ∀ i ∉ s, m r i (dividedDiffCochainsCoeff M u i) = 0)
    (h : ∀ r, AtLevel T p m r) (hd : Detects M T m) :
    ∃ b : dividedDiffCochains M Coeffs l a ≃ₗ[𝓞 H] Vals, ∀ u r,
      Total (fun i ↦ m r i (dividedDiffCochainsCoeff M u i)) (p r (proj T a r (b u))) := by
  choose b hb hu using fun u ↦ forward M T p m inj tr hp hm h fin u
  obtain ⟨e, he⟩ := dividedDiffCochainsCoeff_equiv M (N := Coeffs) (l := l) (a := a)
  let f : dividedDiffCochains M Coeffs l a →ₗ[𝓞 H] Vals :=
    { toFun := b
      map_add' := by
        intro u v
        symm
        apply hu
        intro r
        rw [map_add, map_add]
        simpa only [← he, map_add, Submodule.coe_add, Pi.add_apply] using
          (hb u r).add (hb v r)
      map_smul' := by
        intro a u
        symm
        apply hu
        intro r
        simp only [RingHom.id_apply, map_smul, ← he, SetLike.val_smul, Pi.smul_apply]
        simpa only [← he, DistribSMul.toAddMonoidHom_apply] using
          (hb u r).map (DistribSMul.toAddMonoidHom _ a) }
  have hi : Function.Injective f := by
    intro u v hv
    change b u = b v at hv
    apply dividedDiffCochains_ext
    intro i
    apply tower_ext T 0
    intro r
    obtain ⟨s, hs⟩ := hd.1 i r
    have hf := hb u s
    rw [hv] at hf
    exact hs _ _ ((h s).2.2 _ _ _ hf (hb v s) i)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨u, hx⟩ := backward M T p m tr hp hm low h hd y
    exact ⟨u, (hu u y hx).symm⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi, hs⟩, hb⟩

end Basis

section Monomials
open AlgebraicGeometry
variable {l a : ℕ} {N : Type 1} [AddCommGroup N] [Module (𝓞 H) N]
    {X : Over (specB H)} (C : RamifiedCrisCrystal M X)
    (A : RamifiedCrisObj M X) (z : Fin a → Fin l → Γ(A.T.left, ⊤))
local notation "res" => ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := 𝓞 H))))
variable (P : N →ₗ[𝓞 H]
  (ModuleCat.restrictScalars.{1,0,1} (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom).obj
    (C.sheaf.obj.obj (op A)))

/-- Evaluate one divided monomial with its coefficient at the first vertex. -/
@[expose] def term (ν : Fin a → NonzeroMultiIndex l) :
    N →ₗ[𝓞 H] (res).obj (C.sheaf.obj.obj (op A)) :=
  letI := C.modStruct A
  letI : Algebra (𝓞 H) Γ(A.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let b := ∏ j, ∏ i, (A.dpow ⊤).dpow ((ν j).val i) (z j i)
  let Q : N → C.sheaf.obj.obj (op A) := fun x ↦ P x
  { toFun := fun x ↦ b • Q x
    map_add' := fun x y ↦ by unfold Q; rw [map_add]; exact smul_add b (Q x) (Q y)
    map_smul' := fun r x ↦ by
      let : Algebra (ULift.{1} (𝓞 H)) Γ(A.T.left, ⊤) :=
        ((overSpecBAlgMap ⊤).comp (ULift.ringEquiv (R := 𝓞 H)).toRingHom).toAlgebra
      have := C.scalarTower A
      unfold Q
      rw [map_smul]
      change b • (ULift.up.{1} r • Q x) =
        ULift.up.{1} r • (b • Q x)
      rw [← IsScalarTower.algebraMap_smul Γ(A.T.left, ⊤) (ULift.up.{1} r),
        ← IsScalarTower.algebraMap_smul Γ(A.T.left, ⊤) (ULift.up.{1} r), smul_comm] }

private theorem finite_smallPowers (b : ℕ) :
    {ν : Fin a → NonzeroMultiIndex l | smallPowers b ν}.Finite := by
  let p : (Fin a → Fin l → Fin (b+1)) → Fin a → Fin l → ℕ := fun v j i ↦ (v j i).val
  let q : (Fin a → NonzeroMultiIndex l) → Fin a → Fin l → ℕ := fun v j ↦ (v j).val
  have hq : Function.Injective q :=
    fun _ _ h ↦ funext fun j ↦ Subtype.ext (congrFun h j)
  exact ((Set.finite_range p).preimage hq.injOn).subset
    fun v hv ↦ ⟨fun j i ↦ ⟨(v j).val i, Nat.lt_succ_of_le ((smallPowers_iff _ _).mp hv j i)⟩, rfl⟩

private theorem monomial_bound {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {I : Ideal R} (γ : RamifiedDividedPowers M I) (n : ℕ)
    (h : γ.factorialFiltration (n+1) = ⊥) (v : Fin a → Fin l → R)
    (hv : ∀ j i, v j i ∈ I) (ν : Fin a → NonzeroMultiIndex l) (hν : ¬ smallPowers n ν) :
    (∏ j, ∏ i, γ.dpow ((ν j).val i) (v j i)) *
      algebraMap (𝓞 H) R (scalarFactorial M (n+1)) = 0 := by
  simp only [smallPowers_iff, not_forall, not_le] at hν
  obtain ⟨j, i, hν⟩ := hν
  have hm : γ.dpow ((ν j).val i) (v j i) ∈ γ.dpFiltration (n+1) := by
    apply Ideal.subset_span
    exact ⟨1, fun _ ↦ v j i, fun _ ↦ (ν j).val i, fun _ ↦ hv j i,
      by rw [Fin.sum_univ_one]; exact hν, by rw [Fin.prod_univ_one]⟩
  rw [mul_comm, ← Ideal.mem_bot, ← h]
  apply Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
  exact Ideal.prod_mem _ (Finset.mem_univ j)
    (Ideal.prod_mem _ (Finset.mem_univ i) hm)

/-- The bounding factorial kills the tail at each precision. -/
theorem finite_terms (r : ℕ)
    (hb : letI : Algebra (𝓞 H) Γ(A.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
      (A.dpow ⊤).factorialFiltration (r+1) = ⊥)
    (hz : ∀ j i, z j i ∈ RingHom.ker (A.i.app ⊤).hom)
    (u : dividedDiffCochains M N l a) :
    ∃ s : Finset (Fin a → NonzeroMultiIndex l),
      ∀ i ∉ s, term M C A z P i (dividedDiffCochainsCoeff M u i) = 0 := by
  classical
  obtain ⟨e, he⟩ := dividedDiffCochainsCoeff_equiv M (N := N) (l := l) (a := a)
  have hf := (mem_dividedDiffSubmodule_iff M _).mp (e u).property (r+1)
  rw [he] at hf
  let s := (finite_smallPowers r).union hf
  refine ⟨s.toFinset, fun i hi ↦ ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_union, not_or] at hi
  obtain ⟨y, hy⟩ := not_not.mp hi.2
  let : Algebra (𝓞 H) Γ(A.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let : Algebra (ULift.{1} (𝓞 H)) Γ(A.T.left, ⊤) :=
    ((overSpecBAlgMap ⊤).comp (ULift.ringEquiv (R := 𝓞 H)).toRingHom).toAlgebra
  let := C.modStruct A
  have := C.scalarTower A
  rw [hy]
  let b := ∏ j, ∏ k, (A.dpow ⊤).dpow ((i j).val k) (z j k)
  let Q : N → C.sheaf.obj.obj (op A) := fun x ↦ P x
  change b • Q (scalarFactorial M (r+1) • y) = 0
  unfold Q
  erw [map_smul]
  change b • (ULift.up.{1} (scalarFactorial M (r+1)) • Q y) = 0
  rw [← IsScalarTower.algebraMap_smul Γ(A.T.left, ⊤) (ULift.up.{1} (scalarFactorial M (r+1))),
    ← mul_smul]
  exact (congrArg (· • Q y)
    (monomial_bound M (A.dpow ⊤) r hb z hz i hi.1)).trans (zero_smul _ _)

private theorem pull_dpow {S T' : RamifiedCrisObj M X} (f : S ⟶ T')
    (n : ℕ) (x : Γ(T'.T.left, ⊤)) (hx : x ∈ RingHom.ker (T'.i.app ⊤).hom) :
    letI : Algebra (𝓞 H) Γ(T'.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    letI : Algebra (𝓞 H) Γ(S.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    f.t.left.appTop ((T'.dpow ⊤).dpow n x) = (S.dpow ⊤).dpow n (f.t.left.appTop x) := by
    let : Algebra (𝓞 H) Γ(T'.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    let : Algebra (𝓞 H) Γ(S.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    have h (y : Γ(T'.T.left, ⊤)) : overSpecBAlgHom f.t ⊤ y = f.t.left.appTop y :=
      DFunLike.congr_fun (overSpecBAlgHom_toRingHom f.t ⊤) y
    exact (h _).symm.trans (((f.dp_compat ⊤).2 n x hx).trans
      (congrArg ((S.dpow ⊤).dpow n) (h _)))

/-- Divided monomials commute with crystalline restriction. -/
theorem pull_term (B : RamifiedCrisObj M X) (w : Fin a → Fin l → Γ(B.T.left, ⊤))
    (Q : N →ₗ[𝓞 H] (res).obj (C.sheaf.obj.obj (op B))) (f : B ⟶ A)
    (hz : ∀ j i, z j i ∈ RingHom.ker (A.i.app ⊤).hom)
    (hw : ∀ j i, f.t.left.appTop (z j i) = w j i)
    (hp : ∀ x, C.sheaf.obj.map f.op (P x) = Q x) (ν : Fin a → NonzeroMultiIndex l) (x : N) :
    C.sheaf.obj.map f.op (term M C A z P ν x) = term M C B w Q ν x := by
  let := C.modStruct A
  let := C.modStruct B
  let : Algebra (𝓞 H) Γ(A.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let : Algebra (𝓞 H) Γ(B.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let y : C.sheaf.obj.obj (op A) := P x
  let y' : C.sheaf.obj.obj (op B) := Q x
  have h : C.sheaf.obj.map f.op y = y' := hp x
  change C.sheaf.obj.map f.op ((∏ j, ∏ i, (A.dpow ⊤).dpow ((ν j).val i) (z j i)) • y) =
    (∏ j, ∏ i, (B.dpow ⊤).dpow ((ν j).val i) (w j i)) • y'
  rw [C.map_smul, h]
  simp only [map_prod, pull_dpow M f _ _ (hz _ _), hw]


/-- Repeating a vertex annihilates a monomial with nonempty blocks. -/
theorem pull_term_zero {B : RamifiedCrisObj M X} (f : B ⟶ A)
    (hz : ∀ j i, z j i ∈ RingHom.ker (A.i.app ⊤).hom) (k : Fin a)
    (hk : ∀ i, f.t.left.appTop (z k i) = 0) (ν : Fin a → NonzeroMultiIndex l) (x : N) :
    C.sheaf.obj.map f.op (term M C A z P ν x) = 0 := by
  let := C.modStruct A
  let := C.modStruct B
  let : Algebra (𝓞 H) Γ(A.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let : Algebra (𝓞 H) Γ(B.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let y : C.sheaf.obj.obj (op A) := P x
  change C.sheaf.obj.map f.op ((∏ j, ∏ i, (A.dpow ⊤).dpow ((ν j).val i) (z j i)) • y) = 0
  rw [C.map_smul, map_prod]
  suffices f.t.left.appTop (∏ i, (A.dpow ⊤).dpow ((ν k).val i) (z k i)) = 0 by
    rw [Finset.prod_eq_zero (Finset.mem_univ k) this, zero_smul]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (ν k).property
  change (ν k).val i ≠ 0 at hi
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [pull_dpow M f _ _ (hz k i), hk]
  have he := (B.dpow ⊤).dpow_mul (n := (ν k).val i) (a := 0)
    (Ideal.zero_mem (RingHom.ker (B.i.app ⊤).hom))
  rw [mul_zero, zero_pow hi, zero_mul] at he
  exact he

end Monomials
end Masullo.ADIII.RestrictedBasis
