module

public import Masullo.PartIII.Chapter4.SplitFramedComplex.ObstructionResidue
import Masullo.PartIII.Chapter4.SplitFramedComplex.ObstructionPolynomial_Imports

/-! Polynomial de Rham calculation for the framed first fibre in Complete (III.4.6.2.3).
Modulo the parameter we can test closedness by the usual partial derivatives.
Lifting the resulting monomials to actual cycles controls torsion in degree one. -/

public section
noncomputable section
namespace Masullo.ADIII.ObstructionTransport

open CategoryTheory Limits FormalGroupDerivativeAux
open scoped Pointwise
attribute [local instance] HasDerivedCategory.standard

section Raw

variable {O ι : Type} [CommRing O] {t : O} (A : CochainComplex (ModuleCat.{0} O) ℤ)
    (a : ι → A.cycles 0)

private def representatives : (ι →₀ O) →ₗ[O] A.X 0 :=
  (A.iCycles 0).hom.comp (Finsupp.linearCombination O a)

private theorem cycleLift (x : A.X 0) (hx : A.d 0 1 x = 0) :
    ∃ y : A.cycles 0, A.iCycles 0 y = x := by
  let f : ModuleCat.of O O ⟶ A.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton O _ x)
  have hf : f ≫ A.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change A.d 0 1 (c • x) = 0
    rw [map_smul, hx, smul_zero]
  have hn : (ComplexShape.up ℤ).next 0 = 1 := ComplexShape.next_eq' _ rfl
  refine ⟨A.liftCycles f 1 hn hf 1, ?_⟩
  exact (ConcreteCategory.congr_hom (A.liftCycles_i f 1 hn hf) (1 : O)).trans (one_smul O x)

private theorem d_cycle (x : A.cycles 0) : A.d 0 1 (A.iCycles 0 x) = 0 :=
  (ConcreteCategory.congr_hom (A.iCycles_d 0 1) x)

private theorem degreeOne_regular (ht : IsSMulRegular (A.X 1) t)
    (hs : ∀ x : A.X 0, (∃ y : A.X 1, A.d 0 1 x = t • y) →
      ∃ c z, x = representatives A a c + t • z) :
    IsSMulRegular (A.homology 1) t := by
  have h (v : A.homology 1) (hv : t • v = 0) : v = 0 := by
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ 1)).mp inferInstance v
    rw [← map_smul, CochainComplex.KFlat.homologyπ_eq_zero_iff] at hv
    obtain ⟨x, hx⟩ := hv
    rw [map_smul] at hx
    change A.d 0 1 x = t • _ at hx
    obtain ⟨c, w, hw⟩ := hs x ⟨_, hx⟩
    rw [hw, map_add, map_smul, representatives, LinearMap.comp_apply, d_cycle, zero_add] at hx
    exact (CochainComplex.KFlat.homologyπ_eq_zero_iff A 1 z).mpr ⟨w, ht hx⟩
  intro x y hxy
  exact sub_eq_zero.mp (h _ (by rw [smul_sub, sub_eq_zero]; exact hxy))

private theorem raw_basis (ht : IsRegular t) (hz : IsZero (A.X (-1)))
    (hr : ∀ i, IsSMulRegular (A.X i) t)
    (hs : ∀ x : A.X 0, (∃ y : A.X 1, A.d 0 1 x = t • y) →
      ∃ c z, x = representatives A a c + t • z)
    (hi : ∀ c, (∃ z, representatives A a c = t • z) →
      c ∈ (Ideal.span {t} • ⊤ : Submodule O (ι →₀ O))) :
    let q := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) 0
    ResidueBasis t (DerivedCategory.Q.obj A) (fun i ↦ q.inv.app A (A.homologyπ 0 (a i))) := by
  intro q
  let m := Ideal.span {t}
  let f := Ideal.Quotient.mk m
  let V := DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
  let j := V.map ((fibreDerivedUnit f).app (DerivedCategory.Q.obj A))
  have hr' := degreeOne_regular A a (hr 1) hs
  let q₁ := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) 1).app A
  have hr₁ := (q₁.toLinearEquiv.isSMulRegular_congr t).mpr hr'
  obtain ⟨hex, hsur⟩ := derived_unit_exact f t Ideal.Quotient.mk_surjective Ideal.mk_ker ht
    (DerivedCategory.Q.obj A)
  let l := A.homologyπ 0 ≫ q.inv.app A
  let b := Finsupp.linearCombination O a
  let g := Finsupp.linearCombination O (fun i ↦ q.inv.app A (A.homologyπ 0 (a i)))
  have eq (x : ι →₀ O) : g x = l (b x) := by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single i c =>
      simp only [g, b, Finsupp.linearCombination_single, map_smul]
      rfl
  have hp : IsIso (A.homologyπ 0) := A.isIso_homologyπ (-1) 0
    (ComplexShape.prev_eq' _ (by show (-1 : ℤ) + 1 = 0; decide)) (hz.eq_of_src _ _)
  have hl := ConcreteCategory.bijective_of_isIso l
  refine ⟨?_, ?_, ?_⟩
  · let L := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} f
    let E := ModuleCat.extendScalars.{0,0,0} f
    let K := (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj A
    have hK : IsZero (K.homology (-1)) :=
      (K.sc (-1)).isZero_homology_of_isZero_X₂ (E.map_isZero hz)
    have hL : IsIso (L.comparison.app A) :=
      Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular m t rfl ht A hr
    exact hK.of_iso ((DerivedCategory.homologyFunctor _ (-1)).mapIso (@asIso _ _ _ _ (L.comparison.app A) hL) ≪≫
      (DerivedCategory.homologyFunctorFactors _ (-1)).app K)
  · intro y
    obtain ⟨w, rfl⟩ := hsur hr₁ y
    obtain ⟨v, rfl⟩ := hl.surjective w
    obtain ⟨c, z, hc⟩ := hs (A.iCycles 0 v) ⟨0, by rw [d_cycle, smul_zero]⟩
    have hdz := congrArg (A.d 0 1) hc
    rw [d_cycle, map_add, map_smul, representatives, LinearMap.comp_apply, d_cycle, zero_add] at hdz
    obtain ⟨u, hu⟩ := cycleLift A z (hr 1 (hdz.symm.trans (smul_zero t).symm))
    have hv : v = b c + t • u := by
      apply (ModuleCat.mono_iff_injective (A.iCycles 0)).mp inferInstance
      rw [map_add, map_smul, hu]
      exact hc
    refine ⟨c, ?_⟩
    change j (g c) = j (l v)
    have hu' : j (t • l u) = 0 := (hex _).mpr ⟨_, rfl⟩
    rw [eq, hv, map_add, map_smul, map_add, hu', add_zero]
  · intro c hc
    change j (g c) = 0 at hc
    obtain ⟨w, hw⟩ := (hex _).mp hc
    obtain ⟨u, rfl⟩ := hl.surjective w
    change t • l u = g c at hw
    rw [eq, ← map_smul] at hw
    have h : b c = t • u := hl.injective hw.symm
    refine hi c ⟨A.iCycles 0 u, ?_⟩
    change A.iCycles 0 (b c) = _
    rw [h, map_smul]

end Raw

section Polynomials

variable {O : Type} [CommRing O] {t : O} {d p : ℕ}
local notation "I" => Fin d →₀ ℕ

private theorem scale_mono (hp : 0 < p) : Function.Injective (fun ν : I ↦ p • ν) := by
  intro a b h
  ext i
  have hi := DFunLike.congr_fun h i
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at hi
  exact Nat.eq_of_mul_eq_mul_left hp hi

private theorem scale_exists (ν : I) (h : ∀ i, p ∣ ν i) : ∃ μ : I, ν = p • μ := by
  refine ⟨ν.mapRange (· / p) (Nat.zero_div _), ?_⟩
  ext i
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul, Nat.cast_id, Nat.mul_div_cancel' (h i)]

private theorem read_sum {X : ModuleCat.{0} O} (u : I → X)
    (read : (I) → X →ₗ[O] (O ⧸ Ideal.span {t}))
    (hr : ∀ ν μ, read ν (u μ) = if ν = μ then 1 else 0) (hp : 0 < p)
    (x : (I) →₀ O) (ν : I) :
    read (p • ν) (Finsupp.linearCombination O (fun j ↦ u (p • j)) x) = Ideal.Quotient.mk (Ideal.span {t}) (x ν) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.add_apply, map_add]
  | single j c =>
    rw [Finsupp.linearCombination_single, map_smul, hr]
    by_cases h : ν = j
    · subst j
      rw [ite_eq_left rfl, Finsupp.single_eq_same, Algebra.smul_def, mul_one]
      rfl
    · have hh : p • ν ≠ p • j := fun e ↦ h (scale_mono hp e)
      rw [ite_eq_right hh, Finsupp.single_eq_of_ne h, smul_zero, map_zero]

private theorem residue_smul (x : O ⧸ Ideal.span {t}) : t • x = 0 := by
  rw [Algebra.smul_def]
  change Ideal.Quotient.mk (Ideal.span {t}) t * _ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul]

private theorem read_mem {X : ModuleCat.{0} O} (u : I → X)
    (read : (I) → X →ₗ[O] (O ⧸ Ideal.span {t}))
    (hr : ∀ ν μ, read ν (u μ) = if ν = μ then 1 else 0) (hp : 0 < p)
    (x : (I) →₀ O)
    (hx : ∃ y, Finsupp.linearCombination O (fun j ↦ u (p • j)) x = t • y) :
    x ∈ (Ideal.span {t} • ⊤ : Submodule O ((I) →₀ O)) := by
  obtain ⟨y, hy⟩ := hx
  have hc (ν : I) : x ν ∈ Ideal.span {t} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← read_sum u read hr hp, hy, map_smul]
    exact residue_smul _
  rw [← Finsupp.sum_single x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have h := Submodule.smul_mem_smul (hc i)
    (show Finsupp.single i (1 : O) ∈ (⊤ : Submodule O ((I) →₀ O)) from Submodule.mem_top)
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using h

private theorem support_span {X : ModuleCat.{0} O} (u : I → X)
    (read : (I) → X →ₗ[O] (O ⧸ Ideal.span {t}))
    (hr : ∀ ν μ, read ν (u μ) = if ν = μ then 1 else 0)
    (x : X) (hx : ∃ c : (I) →₀ O, ∃ z, x = Finsupp.linearCombination O u c + t • z)
    (hz : ∀ (ν : I) (i : Fin d), ¬ p ∣ ν i → read ν x = 0) :
    ∃ c z, x = Finsupp.linearCombination O (fun j ↦ u (p • j)) c + t • z := by
  classical
  obtain ⟨c, z, rfl⟩ := hx
  let L := Finsupp.linearCombination O (fun j ↦ u (p • j))
  let N := LinearMap.range L ⊔ (Ideal.span {t} • ⊤ : Submodule O X)
  have hn (x : X) : t • x ∈ N :=
    (show (Ideal.span {t} • ⊤ : Submodule O X) ≤ N from le_sup_right)
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)
  have hm : Finsupp.linearCombination O u c ∈ N := by
    rw [Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun ν _ ↦ ?_
    by_cases h : ∀ i, p ∣ ν i
    · obtain ⟨μ, hμ⟩ := scale_exists ν h
      apply (show LinearMap.range L ≤ N from le_sup_left)
      exact ⟨Finsupp.single μ (c ν), by rw [hμ]; exact Finsupp.linearCombination_single ..⟩
    · obtain ⟨i, hi⟩ := not_forall.mp h
      have h0 := hz ν i hi
      have h1 : read ν (Finsupp.linearCombination O u c) = Ideal.Quotient.mk (Ideal.span {t}) (c ν) := by
        simpa only [one_smul] using read_sum u read hr Nat.one_pos c ν
      have h2 : t • read ν z = 0 := residue_smul _
      rw [map_add, h1, map_smul, h2, add_zero, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton] at h0
      obtain ⟨a, ha⟩ := h0
      change c ν • u ν ∈ N
      rw [ha, mul_smul]
      exact hn _
  obtain ⟨_, ⟨a, rfl⟩, b, hb, he⟩ := Submodule.mem_sup.mp (N.add_mem hm (hn z))
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hb
  obtain ⟨w, _, rfl⟩ := hb
  exact ⟨a, w, he.symm⟩

end Polynomials

section Extension
open scoped TensorProduct ChangeOfRings
variable {B O : Type} [CommRing B] [CommRing O] (f : PowerSeries B →+* O)
local notation "S" => PowerSeries B

private theorem ext_regular (t : O) (ht : IsRegular t) (V : ModuleCat.{0} S) [Module.Flat S V] :
    IsSMulRegular ((ModuleCat.extendScalars f).obj V) t := by
  let : Algebra S O := f.toAlgebra
  let E := (ModuleCat.restrictScalars f).obj (ModuleCat.of O O)
  have : IsScalarTower S O E := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let c : E ≃ₗ[O] O := LinearEquiv.refl O O
  let e : ((ModuleCat.extendScalars f).obj V) ≃ₗ[O] O ⊗[S] V :=
    TensorProduct.AlgebraTensorModule.congr c (LinearEquiv.refl S V)
  exact (e.isSMulRegular_congr t).mpr (Module.Flat.isSMulRegular_of_isRegular ht)

variable {d : ℕ}
local notation "P" => MvPolynomial (Fin d) B

private theorem series_flat [IsNoetherianRing B] : Module.Flat S (PowerSeries P) := by
  exact RingHom.flat_algebraMap_iff.mp
    (LubinTateScalar.powerSeriesMap_flat (f := algebraMap B P)
      (RingHom.flat_algebraMap_iff.mpr inferInstance))

private theorem extended_flat [IsNoetherianRing B] (C : CochainComplex (ModuleCat.{0} S) ℕ)
    (hc : ∀ i, C.X i = ModuleCat.of S ((Fin i ↪o Fin d) → PowerSeries P)) (i : ℤ) :
    Module.Flat S ((C.extend ComplexShape.embeddingUpNat).X i) := by
  let E := ComplexShape.embeddingUpNat
  by_cases h : ∃ n, E.f n = i
  · obtain ⟨n, hn⟩ := h
    have : Module.Flat S (PowerSeries P) := series_flat
    have : Module.Flat S (C.X n) := by
      rw [hc]
      exact inferInstanceAs (Module.Flat S ((Fin n ↪o Fin d) → PowerSeries P))
    exact Module.Flat.of_linearEquiv (C.extendXIso E hn).toLinearEquiv
  · have := ModuleCat.isZero_iff_subsingleton.mp (C.isZero_extend_X E i (not_exists.mp h))
    infer_instance

private theorem ext_span (V : ModuleCat.{0} S)
    (N : Submodule O ((ModuleCat.extendScalars f).obj V))
    (h : ∀ x : V, ((ModuleCat.extendRestrictScalarsAdj f).unit.app V x :
      (ModuleCat.extendScalars f).obj V) ∈ N) :
    ∀ x, x ∈ N := by
  intro x
  change ((ModuleCat.restrictScalars f).obj (ModuleCat.of O O)) ⊗[S] V at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact N.add_mem hx hy
  | tmul c x =>
    have hc := N.smul_mem (show O from c) (h x)
    let b : O := c
    have hb := ModuleCat.ExtendScalars.smul_tmul f (M := V) b 1 x
    rw [mul_one] at hb
    exact (congrArg (fun y ↦ y ∈ N) hb).mp hc

private theorem span_monomials (V : ModuleCat.{0} S)
    (e : V ≅ ModuleCat.of S ((Fin 0 ↪o Fin d) → PowerSeries P)) :
    let U := (ModuleCat.extendScalars f).obj V
    let t := f PowerSeries.X
    let η : V → U := fun x ↦ (ModuleCat.extendRestrictScalarsAdj f).unit.app V x
    let u := fun ν : Fin d →₀ ℕ ↦ η (e.inv (fun _ ↦ PowerSeries.C (MvPolynomial.monomial ν 1)))
    ∀ x : U, ∃ c : (Fin d →₀ ℕ) →₀ O, ∃ z : U, x = Finsupp.linearCombination O u c + t • z := by
  intro U t η u
  let L := Finsupp.linearCombination O u
  let N := LinearMap.range L ⊔ (Ideal.span {t} • ⊤ : Submodule O U)
  have ht (x : U) : t • x ∈ N :=
    (show (Ideal.span {t} • ⊤ : Submodule O U) ≤ N from le_sup_right)
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)
  let g : PowerSeries P → U := fun x ↦ η (e.inv (fun _ ↦ x))
  have ga (x y : PowerSeries P) : g (x+y) = g x + g y := by
    let a := (ModuleCat.extendRestrictScalarsAdj f).unit.app V
    exact (congrArg a (map_add e.inv.hom (fun _ ↦ x) (fun _ ↦ y))).trans (map_add a.hom _ _)
  have gs (s : S) (x : PowerSeries P) : g (s • x) = f s • g x := by
    let a := (ModuleCat.extendRestrictScalarsAdj f).unit.app V
    exact (congrArg a (map_smul e.inv.hom s (fun _ ↦ x))).trans (map_smul a.hom _ _)
  have hg (x : P) : g (PowerSeries.C x) ∈ N := by
    induction x using MvPolynomial.induction_on' with
    | add x y hx hy => rw [map_add, ga]; exact N.add_mem hx hy
    | monomial ν b =>
      have he : PowerSeries.C (MvPolynomial.monomial ν b) =
          (PowerSeries.C b : S) • PowerSeries.C (MvPolynomial.monomial ν (1 : B)) := by
        rw [Algebra.smul_def, PowerSeries.algebraMap_apply'', PowerSeries.map_C, ← map_mul,
          MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
      rw [he, gs]
      apply (show LinearMap.range L ≤ N from le_sup_left)
      exact ⟨Finsupp.single ν (f (PowerSeries.C b)), Finsupp.linearCombination_single ..⟩
  have hmem (x : V) : η x ∈ N := by
    let a := e.hom x (Fin.castLEOrderEmb (Nat.zero_le d))
    have hx : η x = g a := by
      have he : (fun _ : Fin 0 ↪o Fin d ↦ a) = e.hom x :=
        funext fun j ↦ congrArg (e.hom x) (DFunLike.ext _ j fun i ↦ Fin.elim0 i)
      exact congrArg η ((ConcreteCategory.congr_hom e.hom_inv_id x).symm.trans
        (congrArg e.inv he.symm))
    obtain ⟨b, hb⟩ := PowerSeries.X_dvd_iff.mpr
      (show PowerSeries.constantCoeff (a - PowerSeries.C (PowerSeries.constantCoeff a)) = 0
        by rw [map_sub, PowerSeries.constantCoeff_C, sub_self])
    have ha : a = (PowerSeries.X : S) • b + PowerSeries.C (PowerSeries.constantCoeff a) := by
      rw [Algebra.smul_def, PowerSeries.algebraMap_apply'', PowerSeries.map_X]
      exact sub_eq_iff_eq_add.mp hb
    rw [hx, ha, ga, gs]
    exact N.add_mem (ht _) (hg _)
  intro x
  obtain ⟨_, ⟨a, rfl⟩, b, hb, he⟩ := Submodule.mem_sup.mp (ext_span f V N hmem x)
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hb
  obtain ⟨w, _, rfl⟩ := hb
  exact ⟨a, w, he.symm⟩

end Extension

section Read

variable {B O : Type} [CommRing B] [CommRing O] (f : PowerSeries B →+* O)
variable {d : ℕ}
local notation "S" => PowerSeries B
local notation "P" => MvPolynomial (Fin d) B

private def scalarResidue : B →+* O ⧸ Ideal.span {f PowerSeries.X} :=
  ((Ideal.Quotient.mk _).comp f).comp PowerSeries.C

private theorem constant_residue (s : S) :
    scalarResidue f s.constantCoeff = Ideal.Quotient.mk _ (f s) := by
  obtain ⟨y, hy⟩ := PowerSeries.X_dvd_iff.mpr
    (show PowerSeries.constantCoeff (s - PowerSeries.C s.constantCoeff) = 0
      by rw [map_sub, PowerSeries.constantCoeff_C, sub_self])
  symm
  apply sub_eq_zero.mp
  change _ - Ideal.Quotient.mk _ (f (PowerSeries.C s.constantCoeff)) = _
  rw [← map_sub, ← map_sub, hy, map_mul, map_mul,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul]

private theorem make_read (V : ModuleCat.{0} S) {α : Type}
    (e : V ≅ ModuleCat.of S (α → PowerSeries P)) (j : α) (ν : Fin d →₀ ℕ) :
    let k := O ⧸ Ideal.span {f PowerSeries.X}
    ∃ read : ((ModuleCat.extendScalars f).obj V) →ₗ[O] k,
      ∀ x : V, read ((ModuleCat.extendRestrictScalarsAdj f).unit.app V x) =
        scalarResidue f ((PowerSeries.constantCoeff (e.hom x j)).coeff ν) := by
  intro k
  let Y := ModuleCat.of O k
  let R := (ModuleCat.restrictScalars f).obj Y
  let g : V →ₗ[S] R :=
    { toFun := fun x ↦ scalarResidue f ((PowerSeries.constantCoeff (e.hom x j)).coeff ν)
      map_add' := fun x y ↦ by
        change scalarResidue f ((PowerSeries.constantCoeff (e.hom (x + y) j)).coeff ν) =
          scalarResidue f _ + scalarResidue f _
        rw [map_add, Pi.add_apply, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
      map_smul' := fun s x ↦ by
        change scalarResidue f ((PowerSeries.constantCoeff (e.hom (s • x) j)).coeff ν) =
          Ideal.Quotient.mk _ (f s) * scalarResidue f _
        rw [map_smul, Pi.smul_apply, Algebra.smul_def, PowerSeries.algebraMap_apply'',
          map_mul, PowerSeries.constantCoeff_map, MvPolynomial.algebraMap_eq,
          MvPolynomial.coeff_C_mul, map_mul, constant_residue] }
  let adj := ModuleCat.extendRestrictScalarsAdj.{0,0,0} f
  obtain ⟨u, hu⟩ := (adj.homEquiv V Y).surjective ((ModuleCat.homEquiv (M := V) (N := R)).symm g)
  rw [adj.homEquiv_unit] at hu
  exact ⟨u.hom, fun x ↦ ConcreteCategory.congr_hom hu x⟩

end Read

section FramedCalculation

open NumberField IsDedekindDomain Masullo.ADII.Higher Masullo.ADII.Scholze
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {d : ℕ}
local notation "S" => PowerSeries (𝓞 H)
local notation "P" => MvPolynomial (Fin d) (𝓞 H)
local notation "τ" => polyFrameTaylor H d

private theorem poly_taylor (i : Fin d) (a : P) :
    PowerSeries.coeff 1 ((τ).lift i a) = MvPolynomial.pderiv i a := by
  let δ : Derivation (𝓞 H) P P :=
    { toFun := fun x ↦ PowerSeries.coeff 1 ((τ).lift i x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        simp only [Algebra.smul_def, map_mul, AlgHom.commutes, PowerSeries.algebraMap_apply,
          PowerSeries.coeff_C_mul, RingHom.id_apply]
      map_one_eq_zero' := by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, PowerSeries.coeff_one,
          ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      leibniz' := fun x y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, PowerSeries.coeff_one_mul,
          (τ).origin, smul_eq_mul]
        ring }
  have h : δ = MvPolynomial.pderiv i := by
    apply MvPolynomial.derivation_ext
    intro j
    change PowerSeries.coeff 1 ((τ).lift i (MvPolynomial.X j)) = _
    have hs := (τ).shift i j
    simp only [AlgHom.id_apply] at hs
    rw [hs, map_add, PowerSeries.coeff_C, ite_eq_right (by decide : (1 : ℕ) ≠ 0), zero_add]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl, PowerSeries.coeff_one_X, MvPolynomial.pderiv_X_self]
    · rw [ite_eq_right he, map_zero, MvPolynomial.pderiv_X_of_ne (Ne.symm he)]
  exact DFunLike.congr_fun h a

private def indexOne (i : Fin d) : Fin 1 ↪o Fin d :=
  OrderEmbedding.ofStrictMono (fun _ ↦ i) (fun _ _ h ↦ by omega)

private theorem read_derivative (i : Fin d) (a : (Fin 0 ↪o Fin d) → PowerSeries P) :
    PowerSeries.constantCoeff (M.framedDifferential τ 0 a (indexOne i)) =
      MvPolynomial.pderiv i (PowerSeries.constantCoeff (a (Fin.castLEOrderEmb (Nat.zero_le d)))) := by
  have hD (j : Fin d) (z : PowerSeries P) :
      PowerSeries.constantCoeff ((M.exists_framedLinear τ).choose j z) =
        PowerSeries.coeff 1 ((τ).lift j (PowerSeries.constantCoeff z)) := by
    rw [(M.exists_framedLinear τ).choose_spec, ← M.framedDirectionAt_X]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply z,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply (M.framedDirectionAt τ PowerSeries.X j z),
      ← M.framedDirectionAt_zero τ j z 0]
    simp only [IntegralModel.framedDirectionAt, PowerSeries.coeff_mk, zero_add, Finset.range_one,
      Finset.sum_singleton, pow_zero]
  simp only [IntegralModel.framedDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul, hD]
  rw [Finset.sum_eq_single (0 : Fin (0 + 1))]
  · rw [Fin.val_zero, pow_zero, one_smul, poly_taylor]
    have he : (0 : Fin (0+1)).succAboveOrderEmb.trans (indexOne i) =
        Fin.castLEOrderEmb (Nat.zero_le d) := DFunLike.ext _ _ fun j ↦ Fin.elim0 j
    rw [he]
    rfl
  · exact fun j _ hj ↦ (hj (by omega)).elim
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

variable {O : Type} [CommRing O] (f : PowerSeries (𝓞 H) →+* O)
local notation "k" => O ⧸ Ideal.span {f PowerSeries.X}

private theorem cancel_residue (p : ℕ) (hp : p.Prime) (hp0 : f (M.intQuotient (p : ℤ)) = 0)
    (n : ℕ) (hn : ¬ p ∣ n) (x : k) (hx : n • x = 0) : x = 0 := by
  rcases subsingleton_or_nontrivial k with h|h
  · exact Subsingleton.elim _ _
  have : CharP k p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    have h := constant_residue f (M.intQuotient (p : ℤ))
    rw [M.intQuotient_constantCoeff, Int.cast_natCast, map_natCast, hp0, map_zero] at h
    exact h
  have hu : IsUnit (n : k) := (CharP.isUnit_natCast_iff hp).mpr hn
  rw [nsmul_eq_mul] at hx
  exact hu.mul_left_cancel (hx.trans (mul_zero _).symm)

private theorem derivative_support (p : ℕ) (hp : p.Prime) (hp0 : f (M.intQuotient (p : ℤ)) = 0)
    (V W : ModuleCat.{0} S)
    (e : V ≅ ModuleCat.of S ((Fin 0 ↪o Fin d) → PowerSeries P))
    (e' : W ≅ ModuleCat.of S ((Fin 1 ↪o Fin d) → PowerSeries P))
    (D : V ⟶ W) (hD : ∀ x : V, e'.hom (D x) = M.framedDifferential τ 0 (e.hom x))
    (x : (ModuleCat.extendScalars f).obj V)
    (hx : ∃ y, (ModuleCat.extendScalars f).map D x = f PowerSeries.X • y)
    (ν : Fin d →₀ ℕ) (i : Fin d) (hn : ¬ p ∣ ν i)
    (read : ((ModuleCat.extendScalars f).obj V) →ₗ[O] k)
    (hr : ∀ z : V, read ((ModuleCat.extendRestrictScalarsAdj f).unit.app V z) =
      scalarResidue f ((PowerSeries.constantCoeff
        (e.hom z (Fin.castLEOrderEmb (Nat.zero_le d)))).coeff ν)) : read x = 0 := by
  apply cancel_residue M f p hp hp0 (ν i) hn
  have hn' : ν i ≠ 0 := fun h ↦ hn (by rw [h]; exact dvd_zero _)
  let μ := ν - Finsupp.single i 1
  have he : μ + Finsupp.single i 1 = ν :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  obtain ⟨test, htest⟩ := make_read f W e' (indexOne i) μ
  let η := (ModuleCat.extendRestrictScalarsAdj f).unit
  let E := ModuleCat.extendScalars.{0,0,0} f
  have hz : test (E.map D x) = 0 := by
    obtain ⟨y, hy⟩ := hx
    rw [show E.map D x = _ from hy, map_smul, residue_smul]
  refine Eq.trans (Eq.symm (sub_eq_zero.mp ?_ : test (E.map D x) = ν i • read x)) hz
  refine ext_span f V (LinearMap.ker ((test.comp (E.map D).hom) - ν i • read)) ?_ x
  intro z
  change test (E.map D (η.app V z)) - ν i • read (η.app V z) = 0
  apply sub_eq_zero.mpr
  have hη : E.map D (η.app V z) = η.app W (D z) :=
    (ConcreteCategory.congr_hom (η.naturality D) z).symm
  rw [hη, htest, hr, hD, read_derivative, MvPolynomial.coeff_pderiv, he,
    map_mul, map_add, map_natCast, map_one, nsmul_eq_mul, mul_comm]
  have hnμ : ν i = μ i + 1 := by
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using (DFunLike.congr_fun he i).symm
  rw [hnμ, Nat.cast_add, Nat.cast_one]

/-- Paper: Complete (III.4.6.2.3), p. 359, second line. In the derived
residue fibre of the uncompleted termwise complex, degree −1 vanishes
and the monomial cycles give the degree-zero basis. -/
theorem polynomial_residue_basis (ht : IsSMulRegular O (f PowerSeries.X))
    (p : ℕ) (hp : p.Prime) (hp0 : f (M.intQuotient (p : ℤ)) = 0) (d : ℕ) :
    let C := M.framedComplex (polyFrameTaylor H d)
    let D := C.extend ComplexShape.embeddingUpNat
    let E := ModuleCat.extendScalars.{0,0,0} f
    let A := (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj D
    let q := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) 0
    let j := C.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl
    let η := (ModuleCat.extendRestrictScalarsAdj f).unit
    let u : (Fin d →₀ ℕ) → A.X 0 := fun ν ↦ η.app (D.X 0)
      (j.inv (fun _ ↦ PowerSeries.C (MvPolynomial.monomial ν 1)))
    (∀ ν, A.d 0 1 (u (p • ν)) = 0) →
    ∃ a : (Fin d →₀ ℕ) → A.cycles 0,
      (∀ ν, A.iCycles 0 (a ν) = u (p • ν)) ∧
      ResidueBasis (f PowerSeries.X) (DerivedCategory.Q.obj A)
        (fun ν ↦ q.inv.app A (A.homologyπ 0 (a ν))) := by
  intro C D E A q j η u hd
  choose a ha using fun ν ↦ cycleLift A _ (hd ν)
  refine ⟨a, ha, ?_⟩
  have ht' : IsRegular (f PowerSeries.X) := isLeftRegular_iff_isRegular.mp ht
  have hz : IsZero (A.X (-1)) :=
    E.map_isZero (C.isZero_extend_X ComplexShape.embeddingUpNat (-1)
      (fun n ↦ by change (n : ℤ) ≠ -1; omega))
  have hreg (i : ℤ) : IsSMulRegular (A.X i) (f PowerSeries.X) := by
    have : Module.Flat S (D.X i) := extended_flat (d := d) C (fun _ ↦ rfl) i
    exact ext_regular f _ ht' (D.X i)
  have he : representatives A a = Finsupp.linearCombination O (fun ν ↦ u (p • ν)) := by
    apply Finsupp.lhom_ext'
    intro ν
    apply LinearMap.ext
    intro b
    change A.iCycles 0 (Finsupp.linearCombination O a (Finsupp.single ν b)) =
      Finsupp.linearCombination O (fun ν ↦ u (p • ν)) (Finsupp.single ν b)
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul, ha]
  choose read hread using fun ν ↦ make_read f (D.X 0) (d := d) j
    (Fin.castLEOrderEmb (Nat.zero_le d)) ν
  have hr (ν μ : Fin d →₀ ℕ) : read ν (u μ) = if ν = μ then 1 else 0 := by
    let z : C.X 0 := fun _ ↦ PowerSeries.C (MvPolynomial.monomial μ 1)
    have hj : j.hom (j.inv z) = z := ConcreteCategory.congr_hom j.inv_hom_id _
    dsimp only [u]
    rw [hread]
    erw [hj]
    dsimp only [z]
    rw [PowerSeries.constantCoeff_C, MvPolynomial.coeff_monomial]
    by_cases h : ν = μ
    · simp only [h, ite_true, map_one]
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]
  apply raw_basis A a ht' hz hreg
  · intro x hx
    rw [he]
    refine support_span u read hr x (span_monomials f (D.X 0) (d := d) j x) ?_
    intro ν i hn
    let j' := C.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl
    refine derivative_support M f p hp hp0 (D.X 0) (D.X 1) j j' (D.d 0 1) ?_
      x hx ν i hn (read ν) (hread ν)
    intro z
    have hd : D.d 0 1 ≫ j'.hom = j.hom ≫ C.d 0 1 := by
      rw [C.extend_d_eq ComplexShape.embeddingUpNat (i := 0) (j := 1)
        (i' := (0 : ℤ)) (j' := (1 : ℤ)) rfl rfl]
      rw [Category.assoc, Category.assoc, j'.inv_hom_id, Category.comp_id]
    exact ConcreteCategory.congr_hom hd z
  · rw [he]
    exact read_mem u read hr hp.pos

end FramedCalculation

end Masullo.ADIII.ObstructionTransport
