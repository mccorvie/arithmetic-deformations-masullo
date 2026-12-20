module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Coordinates
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! Complete III.4.2.3.3–III.4.2.3.4, pp. 317–319. Finite tests on
restricted coefficient families and their differentials. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {l a : ℕ} {N : Type*} [AddCommGroup N] [Module (𝓞 H) N]

section Approximation

/-- The coordinate box includes all tuples of multi-indices in which
every exponent is at most the given bound. -/
def smallPowers (b : ℕ) (ν : Fin a → NonzeroMultiIndex l) : Prop :=
  ∀ j i, (ν j).val i ≤ b

theorem smallPowers_iff (b : ℕ) (ν : Fin a → NonzeroMultiIndex l) :
    smallPowers b ν ↔ ∀ j i, (ν j).val i ≤ b := by rfl

private theorem finite_smallPowers (b : ℕ) :
    {ν : Fin a → NonzeroMultiIndex l | smallPowers b ν}.Finite := by
  let p : (Fin a → Fin l → Fin (b+1)) → Fin a → Fin l → ℕ := fun v j i ↦ (v j i).val
  let q : (Fin a → NonzeroMultiIndex l) → Fin a → Fin l → ℕ := fun v j ↦ (v j).val
  have hq : Function.Injective q :=
    fun _ _ h ↦ funext fun j ↦ Subtype.ext (congrFun h j)
  exact ((Set.finite_range p).preimage hq.injOn).subset
    fun v hv ↦ ⟨fun j i ↦ ⟨(v j).val i, Nat.lt_succ_of_le (hv j i)⟩, rfl⟩

/-- A restricted family with just the coefficient at ν retained. -/
private theorem exists_one_coefficient (u : dividedDiffCochains M N l a)
    (ν : Fin a → NonzeroMultiIndex l) :
    ∃ v : dividedDiffCochains M N l a,
      dividedDiffCochainsCoeff M v ν = dividedDiffCochainsCoeff M u ν ∧
      ∀ w, w ≠ ν → dividedDiffCochainsCoeff M v w = 0 := by
  classical
  obtain ⟨e, he⟩ := dividedDiffCochainsCoeff_equiv M (N := N) (l := l) (a := a)
  let p := fun w ↦ if w = ν then dividedDiffCochainsCoeff M u ν else 0
  have hp : p ∈ dividedDiffSubmodule M N l a := by
    rw [mem_dividedDiffSubmodule_iff]
    intro r
    refine (Set.finite_singleton ν).subset fun w hw ↦ ?_
    by_contra h
    exact hw ⟨0, (ite_eq_right h).trans (smul_zero _).symm⟩
  refine ⟨e.symm ⟨p, hp⟩, ?_, fun w hw ↦ ?_⟩
  · rw [← he, e.apply_symm_apply]
    exact ite_eq_left rfl
  · rw [← he, e.apply_symm_apply]
    exact ite_eq_right hw

private theorem ext_on_box {W : Type*} [AddCommGroup W] [Module (𝓞 H) W]
    (f g : dividedDiffCochains M N l a →ₗ[𝓞 H] W) (b r : ℕ)
    (hbox : ∀ u, (∀ ν, smallPowers b ν → dividedDiffCochainsCoeff M u ν = 0) →
      (∀ ν, ∃ x : N, dividedDiffCochainsCoeff M u ν = scalarFactorial M r • x) → f u = g u)
    (hone : ∀ (u : dividedDiffCochains M N l a) ν,
      (∀ w, w ≠ ν → dividedDiffCochainsCoeff M u w = 0) → f u = g u)
    (u : dividedDiffCochains M N l a) : f u = g u := by
  classical
  obtain ⟨e, he⟩ := dividedDiffCochainsCoeff_equiv M (N := N) (l := l) (a := a)
  let T := {ν | ¬ ∃ x : N, dividedDiffCochainsCoeff M u ν = scalarFactorial M r • x}
  have hT : T.Finite := by
    have h := (mem_dividedDiffSubmodule_iff M _).mp (e u).property r
    rw [he] at h
    exact h
  suffices ∀ (s : Finset (Fin a → NonzeroMultiIndex l)) (v : dividedDiffCochains M N l a),
      (∀ ν ∉ s, (smallPowers b ν → dividedDiffCochainsCoeff M v ν = 0) ∧
        ∃ x : N, dividedDiffCochainsCoeff M v ν = scalarFactorial M r • x) →
      f v = g v by
    apply this ((finite_smallPowers b).union hT).toFinset u
    intro ν hν
    rw [Set.Finite.mem_toFinset, Set.mem_union, not_or] at hν
    exact ⟨fun h ↦ (hν.1 h).elim, not_not.mp hν.2⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun v hv ↦ hbox v (fun ν ↦ (hv ν (Finset.notMem_empty _)).1)
      (fun ν ↦ (hv ν (Finset.notMem_empty _)).2)
  | @insert ν s _ ih =>
    intro v hv
    obtain ⟨w, hw, hz⟩ := exists_one_coefficient M v ν
    have hsub (i) : dividedDiffCochainsCoeff M (v - w) i =
        dividedDiffCochainsCoeff M v i - dividedDiffCochainsCoeff M w i := by
      rw [← he, ← he, ← he, map_sub]
      rfl
    have h : f (v-w) = g (v-w) := by
      apply ih
      intro i hi
      rw [hsub]
      by_cases h : i = ν
      · subst i
        rw [hw, sub_self]
        exact ⟨fun _ ↦ rfl, 0, (smul_zero _).symm⟩
      rw [hz i h, sub_zero]
      exact hv i (by simp only [Finset.mem_insert, h, hi, or_self, not_false_eq_true])
    rw [map_sub, map_sub, hone w ν hz] at h
    exact sub_left_inj.mp h

end Approximation

section Differential

variable {R : Type} [CommRing R] [Algebra (𝓞 H) R] [Module R N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}
    (d : RamifiedConnectionOperators M t N)

private theorem small_differential (b : ℕ) (u : dividedDiffCochains M N l a)
    (hu : ∀ ν, smallPowers (b+b) ν → dividedDiffCochainsCoeff M u ν = 0)
    (ν : Fin (a+1) → NonzeroMultiIndex l) (hν : smallPowers b ν) :
    dividedDiffCochainsCoeff M (dividedDiffDifferential M d a u) ν = 0 := by
  rw [dividedDiffDifferential_coeff, hu _ (fun j i ↦ (hν j.succ i).trans
    (Nat.le_add_right _ _)), map_zero, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  rw [hu, smul_zero, smul_zero]
  intro k i
  dsimp only
  split
  · exact (hν _ _).trans (Nat.le_add_right _ _)
  · by_cases h : k.val = j.val
    · erw [dite_eq_left h]
      exact Nat.add_le_add (hν j.castSucc i) (hν j.succ i)
    · erw [dite_eq_right h]
      exact (hν _ _).trans (Nat.le_add_right _ _)

private theorem divisible_sum {ι : Type} [Fintype ι] (c : 𝓞 H) (v : ι → N)
    (h : ∀ i, ∃ y, v i = c • y) : ∃ y, ∑ i, v i = c • y := by
  choose y hy using h
  exact ⟨∑ i, y i, by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hy i⟩

private theorem divisible_differential (c : 𝓞 H) (u : dividedDiffCochains M N l a)
    (hu : ∀ ν, ∃ x, dividedDiffCochainsCoeff M u ν = c • x)
    (ν : Fin (a+1) → NonzeroMultiIndex l) :
    ∃ x, dividedDiffCochainsCoeff M (dividedDiffDifferential M d a u) ν = c • x := by
  rw [dividedDiffDifferential_coeff]
  obtain ⟨y, hy⟩ := hu (fun k ↦ ν k.succ)
  rw [hy, map_smul]
  suffices ∀ (z : N), (∃ w, z = c • w) →
      ∃ w, c • (d.op (ν 0).val y) + z = c • w by
    apply this
    apply divisible_sum
    intro j
    choose v hv using hu
    rw [hv, smul_comm _ c, smul_comm _ c]
    exact ⟨_, rfl⟩
  rintro z ⟨w, rfl⟩
  exact ⟨_, (smul_add _ _ _).symm⟩

/-- Paper: Complete (III.4.2.3.6)–(III.4.2.3.7), pp. 317–318. At fixed
precision, a test on a single monomial suffices to identify two maps
related by the differential. Merging a pair of adjacent indices can at
most double the required box, and preserves common scalar divisibility. -/
theorem differential_of_singletons {W : Type*} [AddCommGroup W] [Module (𝓞 H) W]
    (b : ℕ) (φ : dividedDiffCochains M N l a →ₗ[𝓞 H] W)
    (ψ : dividedDiffCochains M N l (a+1) →ₗ[𝓞 H] W)
    (hφ : ∀ u, (∀ ν, smallPowers b ν → dividedDiffCochainsCoeff M u ν = 0) →
      (∀ ν, ∃ x, dividedDiffCochainsCoeff M u ν = scalarFactorial M (b+1) • x) → φ u = 0)
    (hψ : ∀ u, (∀ ν, smallPowers b ν → dividedDiffCochainsCoeff M u ν = 0) →
      (∀ ν, ∃ x, dividedDiffCochainsCoeff M u ν = scalarFactorial M (b+1) • x) → ψ u = 0)
    (hone : ∀ (u : dividedDiffCochains M N l a) ν,
      (∀ w, w ≠ ν → dividedDiffCochainsCoeff M u w = 0) →
        φ u = ψ (dividedDiffDifferential M d a u))
    (u : dividedDiffCochains M N l a) : φ u = ψ (dividedDiffDifferential M d a u) := by
  refine ext_on_box M φ (ψ.comp (dividedDiffDifferential M d a)) (b+b) (b+1)
    (fun v hv h ↦ ?_) hone u
  exact (hφ v (fun ν hν ↦ hv ν fun j i ↦ (hν j i).trans (Nat.le_add_right _ _)) h).trans
    (hψ _ (small_differential M d b v hv) (divisible_differential M d _ v h)).symm

end Differential

section Comparison

open CategoryTheory

variable {R : Type} [CommRing R] [Algebra (𝓞 H) R] {N : Type 1}
    [AddCommGroup N] [Module (𝓞 H) N] [Module R N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}

/-- Paper: Complete (III.4.2.3.6)–(III.4.2.3.9), pp. 317–318.
A degreewise identification is an isomorphism of complexes if its projections
at finite precision commute with the differential on single monomials.
The two continuity conditions are needed only for the projections. -/
theorem complex_iso_of_singletons (d : RamifiedConnectionOperators M t N)
    (K : CochainComplex (ModuleCat.{1} (𝓞 H)) ℕ) (V : ℕ → ℕ → ModuleCat.{1} (𝓞 H))
    (π : ∀ a r, K.X a →ₗ[𝓞 H] V a r)
    (δ : ∀ a r, V a r →ₗ[𝓞 H] V (a+1) r)
    (hinj : ∀ a x y, (∀ r, π a r x = π a r y) → x = y)
    (hd : ∀ a r x, π (a+1) r (K.d a (a+1) x) = δ a r (π a r x))
    (e : ∀ a, dividedDiffCochains M N l a ≃ₗ[𝓞 H] K.X a)
    (hπ : ∀ a r u, (∀ ν, smallPowers r ν → dividedDiffCochainsCoeff M u ν = 0) →
      (∀ ν, ∃ x, dividedDiffCochainsCoeff M u ν = scalarFactorial M (r+1) • x) →
        π a r (e a u) = 0)
    (hone : ∀ a r (u : dividedDiffCochains M N l a) ν,
      (∀ w, w ≠ ν → dividedDiffCochainsCoeff M u w = 0) →
        δ a r (π a r (e a u)) = π (a+1) r (e (a+1) (dividedDiffDifferential M d a u))) :
    Nonempty (K ≅ dividedDiffComplexWithConn M d) := by
  have hc (a : ℕ) (u : dividedDiffCochains M N l a) :
      K.d a (a+1) (e a u) = e (a+1) (dividedDiffDifferential M d a u) := by
    apply hinj
    intro r
    rw [hd]
    exact differential_of_singletons M d r
      ((δ a r).comp ((π a r).comp (e a).toLinearMap))
      ((π (a+1) r).comp (e (a+1)).toLinearMap)
      (fun v hv hv' ↦ (congrArg (δ a r) (hπ a r v hv hv')).trans (map_zero _))
      (hπ (a+1) r) (hone a r) u
  refine ⟨(HomologicalComplex.Hom.isoOfComponents
    (C₁ := dividedDiffComplexWithConn M d) (C₂ := K) (fun a ↦
      eqToIso (dividedDiffComplexWithConn_X M d a) ≪≫ (e a).toModuleIso) ?_).symm⟩
  intro a b h
  obtain rfl : a+1 = b := h
  have hh : (e a).toModuleIso.hom ≫ K.d a (a+1) =
      ModuleCat.ofHom (dividedDiffDifferential M d a) ≫ (e (a+1)).toModuleIso.hom :=
    ModuleCat.hom_ext (LinearMap.ext (hc a))
  simp only [Iso.trans_hom, eqToIso.hom, dividedDiffComplexWithConn_d, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hh]

end Comparison

section Expansion

open CategoryTheory AlgebraicGeometry Opposite

variable {X : Over (specB H)} (C : RamifiedCrisCrystal M X)
    (T : RamifiedCrisObj M X) (z : Fin a → Fin l → Γ(T.T.left, ⊤))
    (P : N → C.sheaf.obj.obj (op T))

/-- Paper: Complete (III.4.2.3.5), p. 317. A section at a single finite level
is given by its expansion in normalized divided monomials, evaluated on
the successive coordinate differences z and with coefficients pulled
back to the first vertex by P. -/
@[expose] def HasDividedExpansion (u : dividedDiffCochains M N l a) (x : C.sheaf.obj.obj (op T)) : Prop :=
  letI := C.modStruct T
  letI : Algebra (𝓞 H) Γ(T.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let term := fun ν : Fin a → NonzeroMultiIndex l ↦
    (∏ j, ∏ i, (T.dpow ⊤).dpow ((ν j).val i) (z j i)) • P (dividedDiffCochainsCoeff M u ν)
  ∃ s : Finset (Fin a → NonzeroMultiIndex l), (∀ ν ∉ s, term ν = 0) ∧ x = ∑ ν ∈ s, term ν

private theorem monomial_bound {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {I : Ideal R} (γ : RamifiedDividedPowers M I) (n : ℕ)
    (h : γ.factorialFiltration (n+1) = ⊥) (v : Fin a → Fin l → R)
    (hv : ∀ j i, v j i ∈ I) (ν : Fin a → NonzeroMultiIndex l) (hν : ¬ smallPowers n ν) :
    (∏ j, ∏ i, γ.dpow ((ν j).val i) (v j i)) * algebraMap (𝓞 H) R (scalarFactorial M (n+1)) = 0 := by
  simp only [smallPowers, not_forall, not_le] at hν
  obtain ⟨j, i, hν⟩ := hν
  have hm : γ.dpow ((ν j).val i) (v j i) ∈ γ.dpFiltration (n+1) := by
    apply Ideal.subset_span
    exact ⟨1, fun _ ↦ v j i, fun _ ↦ (ν j).val i, fun _ ↦ hv j i,
      by rw [Fin.sum_univ_one]; exact hν, by rw [Fin.prod_univ_one]⟩
  rw [mul_comm, ← Ideal.mem_bot, ← h]
  apply Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
  exact Ideal.prod_mem _ (Finset.mem_univ j)
    (Ideal.prod_mem _ (Finset.mem_univ i) hm)

/-- The factorial bound kills every monomial outside the box after its
coefficient has been multiplied by the scalar factorial at this level. -/
theorem HasDividedExpansion.eq_zero {u : dividedDiffCochains M N l a}
    {x : C.sheaf.obj.obj (op T)} (he : HasDividedExpansion M C T z P u x)
    (n : ℕ) (hb : letI : Algebra (𝓞 H) Γ(T.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
      (T.dpow ⊤).factorialFiltration (n+1) = ⊥)
    (hz : ∀ j i, z j i ∈ RingHom.ker (T.i.app ⊤).hom)
    (hP : P 0 = 0) (hS : ∀ b : 𝓞 H, ∀ y, P (b • y) = ULift.up.{1} b • P y)
    (h0 : ∀ ν, smallPowers n ν → dividedDiffCochainsCoeff M u ν = 0)
    (hd : ∀ ν, ∃ y, dividedDiffCochainsCoeff M u ν = scalarFactorial M (n+1) • y) :
    x = 0 := by
  obtain ⟨s, _, hx⟩ := he
  refine hx.trans (Finset.sum_eq_zero fun ν _ ↦ ?_)
  let : Algebra (𝓞 H) Γ(T.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let : Algebra (ULift.{1} (𝓞 H)) Γ(T.T.left, ⊤) :=
    ((overSpecBAlgMap ⊤).comp (ULift.ringEquiv (R := 𝓞 H)).toRingHom).toAlgebra
  let := C.modStruct T
  have := C.scalarTower T
  by_cases hν : smallPowers n ν
  · rw [h0 ν hν, hP, smul_zero]
  obtain ⟨y, hy⟩ := hd ν
  rw [hy, hS, ← IsScalarTower.algebraMap_smul Γ(T.T.left, ⊤) (ULift.up.{1} (scalarFactorial M (n+1))),
    ← mul_smul]
  exact (congrArg (· • P y) (monomial_bound M (T.dpow ⊤) n hb z hz ν hν)).trans (zero_smul _ _)

end Expansion

section Tower

open CategoryTheory Limits Opposite

/-- A cochain in an inverse limit is determined by the projections in its degree. -/
theorem tower_ext {B : Type 1} [CommRing B]
    (T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} B) ℕ) (a : ℕ)
    (x y : (limit T).X a) (h : ∀ r, (limit.π T (op r)).f a x = (limit.π T (op r)).f a y) :
    x = y := by
  let E := HomologicalComplex.eval (ModuleCat.{1} B) (ComplexShape.up ℕ) a
  let L := isLimitOfPreserves (forget (ModuleCat.{1} B))
    (isLimitOfPreserves E (limit.isLimit T))
  exact (Types.isLimitEquivSections L).injective (Subtype.ext (funext fun r ↦ h r.unop))

variable {R : Type} [CommRing R] [Algebra (𝓞 H) R] {N : Type 1}
    [AddCommGroup N] [Module (𝓞 H) N] [Module R N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}

/-- Paper: Complete (III.4.2.3.9), p. 318. A comparison of the degreewise
limits can be checked on monomials separately at each finite stage. -/
theorem tower_iso_of_singletons (d : RamifiedConnectionOperators M t N)
    (T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℕ) :
    let res := ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
    ∀ (e : ∀ a, dividedDiffCochains M N l a ≃ₗ[𝓞 H] res.obj ((limit T).X a)),
    let π := fun a r u ↦ (limit.π T (op r)).f a (e a u)
    (∀ a r u, (∀ ν, smallPowers r ν → dividedDiffCochainsCoeff M u ν = 0) →
      (∀ ν, ∃ x, dividedDiffCochainsCoeff M u ν = scalarFactorial M (r+1) • x) →
        π a r u = 0) →
    (∀ a r (u : dividedDiffCochains M N l a) ν,
      (∀ w, w ≠ ν → dividedDiffCochainsCoeff M u w = 0) →
        (T.obj (op r)).d a (a+1) (π a r u) =
          π (a+1) r (dividedDiffDifferential M d a u)) →
    Nonempty (((res.mapHomologicalComplex (ComplexShape.up ℕ)).obj (limit T)) ≅
      dividedDiffComplexWithConn M d) := by
  intro res e π hπ hone
  refine complex_iso_of_singletons M d _
    (fun a r ↦ res.obj ((T.obj (op r)).X a))
    (fun a r ↦ (res.map ((limit.π T (op r)).f a)).hom)
    (fun a r ↦ (res.map ((T.obj (op r)).d a (a+1))).hom)
    (tower_ext T) (fun a r x ↦ ?_) e hπ hone
  exact ConcreteCategory.congr_hom ((limit.π T (op r)).comm a (a+1)).symm x

end Tower

end Masullo.ADIII
