module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.FiniteTests
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Normalization

/-! Complete (III.4.2.3.9)–(III.4.2.3.10), pp. 318–320. Extracting the
linear transport coefficients of a crystal from degree one. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField CategoryTheory Opposite AlgebraicGeometry
open scoped Simplicial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {l : ℕ} {N : Type*} [AddCommGroup N] [Module (𝓞 H) N]

/-- Restricted families of endomorphisms before checking composition or multiplication. -/
structure TransportCoefficients (N : Type*) [AddCommGroup N] [Module (𝓞 H) N] (l : ℕ) where
  op : (Fin l → ℕ) → N →ₗ[𝓞 H] N
  op_zero : op 0 = LinearMap.id
  restricted (x : N) (r : ℕ) : {ν | ¬ ∃ y : N, op ν x = scalarFactorial M r • y}.Finite

namespace TransportCoefficients

/-- Pull a family of linear operators back along a change of coefficient module. -/
theorem pull {N' : Type*} [AddCommGroup N'] [Module (𝓞 H) N']
    (e : N ≃ₗ[𝓞 H] N') (d : TransportCoefficients M N' l) :
    ∃ d' : TransportCoefficients M N l, ∀ ν x, e (d'.op ν x) = d.op ν (e x) := by
  let op := fun ν ↦ e.symm.conj (d.op ν)
  have h ν x : e (op ν x) = d.op ν (e x) := e.apply_symm_apply _
  refine ⟨⟨op, ?_, ?_⟩, h⟩
  · ext x
    apply e.injective
    rw [h, d.op_zero, LinearMap.id_apply, LinearMap.id_apply]
  · intro x r
    refine (d.restricted (e x) r).subset fun ν hν ⟨y, hy⟩ ↦ hν ⟨e.symm y, e.injective ?_⟩
    rw [h, hy, map_smul, e.apply_symm_apply]

/-- A normalized first difference gives all the nonconstant coefficients.
The constant coefficient of transport itself is the identity. -/
theorem of_difference (d : N →ₗ[𝓞 H] dividedDiffCochains M N l 1) :
    ∃ D : TransportCoefficients M N l, ∀ x (ν : Fin 1 → NonzeroMultiIndex l),
      D.op (ν 0).1 x = dividedDiffCochainsCoeff M (d x) ν := by
  classical
  obtain ⟨b, hb⟩ := dividedDiffCochainsCoeff_equiv M (N := N) (l := l) (a := 1)
  let u := (dividedDiffSubmodule M N l 1).subtype.comp (b.toLinearMap.comp d)
  let p : (Fin l → ℕ) → N →ₗ[𝓞 H] N := fun ν ↦ if h : ν = 0 then LinearMap.id else
    (LinearMap.proj (R := 𝓞 H) (fun _ : Fin 1 ↦ (⟨ν, h⟩ : NonzeroMultiIndex l))).comp u
  have h (x : N) (ν : Fin 1 → NonzeroMultiIndex l) :
      p (ν 0).1 x = dividedDiffCochainsCoeff M (d x) ν := by
    unfold p
    erw [dite_eq_right (ν 0).2]
    change (b (d x)).val (fun _ ↦ ν 0) = _
    rw [hb, show (fun _ : Fin 1 ↦ ν 0) = ν from funext fun i ↦
      congrArg ν (Subsingleton.elim _ _)]
  refine ⟨⟨p, by unfold p; rw [dite_eq_left rfl], ?_⟩, h⟩
  intro x r
  have hf := (mem_dividedDiffSubmodule_iff M _).mp (b (d x)).property r
  rw [hb] at hf
  refine ((hf.image (fun ν ↦ (ν 0).1)).insert 0).subset fun ν hν ↦ ?_
  by_cases hn : ν = 0
  · exact Or.inl hn
  refine Or.inr ⟨fun _ ↦ ⟨ν, hn⟩, ?_, rfl⟩
  rintro ⟨y, hy⟩
  exact hν ⟨y, (h x (fun _ ↦ ⟨ν, hn⟩)).trans hy⟩

/-- The degree-zero cochains consist of the single coefficient at the empty tuple. -/
theorem constant (N : Type*) [AddCommGroup N] [Module (𝓞 H) N] (l : ℕ) :
    ∃ k : N →ₗ[𝓞 H] dividedDiffCochains M N l 0, ∀ x ν,
      dividedDiffCochainsCoeff M (k x) ν = x := by
  obtain ⟨b, hb⟩ := dividedDiffCochainsCoeff_equiv M (N := N) (l := l) (a := 0)
  let m : N →ₗ[𝓞 H] dividedDiffSubmodule M N l 0 :=
    (LinearMap.pi (fun _ ↦ LinearMap.id)).codRestrict _ fun x ↦ by
      rw [mem_dividedDiffSubmodule_iff]
      intro r
      exact Set.toFinite _
  exact ⟨b.symm.toLinearMap.comp m, fun x ν ↦ by
    rw [← hb, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, b.apply_symm_apply]; rfl⟩

section Difference

variable {W : Type} [CommRing W] [Algebra (𝓞 H) W] {I : Ideal W} (γ : RamifiedDividedPowers M I)
  {L : Type*} [AddCommGroup L] [Module W L]

/-- Restore the constant term in the expansion of the difference of the two pullbacks. -/
theorem restore (z : Fin l → W) (hz : ∀ i, z i ∈ I) (P : N → L)
    (D : TransportCoefficients M N l) (x : N) (y : L)
    (h : let g := fun ν : Fin 1 → NonzeroMultiIndex l ↦
            (∏ k, ∏ i, γ.dpow ((ν k).1 i) (z i)) • P (D.op (ν 0).1 x)
      ∃ s : Finset (Fin 1 → NonzeroMultiIndex l), (∀ ν ∉ s, g ν = 0) ∧ y - P x = ∑ ν ∈ s, g ν) :
    let term := fun ν : Fin l → ℕ ↦ (∏ i, γ.dpow (ν i) (z i)) • P (D.op ν x)
    ∃ t : Finset (Fin l → ℕ), (∀ ν ∉ t, term ν = 0) ∧ y = ∑ ν ∈ t, term ν := by
  classical
  obtain ⟨s, hs, hy⟩ := h
  intro term
  let f (ν : Fin 1 → NonzeroMultiIndex l) := (ν 0).1
  have hf : Function.Injective f := by
    intro v w h
    funext i
    rw [Subsingleton.elim i 0]
    exact Subtype.ext h
  have h0 : 0 ∉ s.image f := by
    rintro he
    obtain ⟨ν, _, hv⟩ := Finset.mem_image.mp he
    exact (ν 0).2 hv
  refine ⟨insert 0 (s.image f), ?_, ?_⟩
  · intro ν hν
    have hn : ν ≠ 0 := fun h ↦ hν (Finset.mem_insert.mpr (Or.inl h))
    let v : Fin 1 → NonzeroMultiIndex l := fun _ ↦ ⟨ν, hn⟩
    have hv : v ∉ s := fun h ↦ hν (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f h))
    simpa only [Fin.prod_univ_one] using hs v hv
  · have ht : term 0 = P x := by
      have hγ : (∏ i, γ.dpow 0 (z i)) = 1 := Finset.prod_eq_one fun i _ ↦ γ.dpow_zero (hz i)
      simp only [term, Pi.zero_apply, hγ, one_smul, D.op_zero, LinearMap.id_apply]
    rw [Finset.sum_insert h0, ht, Finset.sum_image hf.injOn, add_comm, ← sub_eq_iff_eq_add]
    simpa only [Fin.prod_univ_one] using hy

end Difference

end TransportCoefficients

section FirstDifference

variable {X : Over (specB H)} (C : RamifiedCrisCrystal M X)

theorem HasDividedExpansion.at_vertex (T : RamifiedCrisObj M X)
    (z : Fin 0 → Fin l → Γ(T.T.left, ⊤)) (P : N → C.sheaf.obj.obj (op T))
    (u : dividedDiffCochains M N l 0) (x : C.sheaf.obj.obj (op T))
    (h : HasDividedExpansion M C T z P u x) :
    x = P (dividedDiffCochainsCoeff M u Fin.elim0) := by
  obtain ⟨s, hs, hx⟩ := h
  refine hx.trans ?_
  rw [Finset.sum_eq_single Fin.elim0 (fun w _ hw ↦ False.elim (hw (Subsingleton.elim _ _)))
    (fun hw ↦ hs _ hw)]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul]

theorem HasDividedExpansion.restore {T : RamifiedCrisObj M X}
    (z : Fin 1 → Fin l → Γ(T.T.left, ⊤)) (P : N → C.sheaf.obj.obj (op T))
    (u : dividedDiffCochains M N l 1) (x : N) (y : C.sheaf.obj.obj (op T))
    (h : HasDividedExpansion M C T z P u (y - P x))
    (hz : ∀ i, z 0 i ∈ RingHom.ker (T.i.app ⊤).hom)
    (D : TransportCoefficients M N l)
    (hD : ∀ ν : Fin 1 → NonzeroMultiIndex l,
      D.op (ν 0).1 x = dividedDiffCochainsCoeff M u ν) :
    letI := C.modStruct T
    letI : Algebra (𝓞 H) Γ(T.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    let term := fun ν : Fin l → ℕ ↦ (∏ i, (T.dpow ⊤).dpow (ν i) (z 0 i)) • P (D.op ν x)
    ∃ t : Finset (Fin l → ℕ), (∀ ν ∉ t, term ν = 0) ∧ y = ∑ ν ∈ t, term ν := by
  let := C.modStruct T
  let : Algebra (𝓞 H) Γ(T.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  apply TransportCoefficients.restore M (T.dpow ⊤) (z 0) hz P D x y
  obtain ⟨s, hs, hy⟩ := h
  refine ⟨s, fun ν hv ↦ ?_, ?_⟩
  · simpa only [Fin.prod_univ_one, hD] using hs ν hv
  · simpa only [Fin.prod_univ_one, hD] using hy

theorem cosimplicialCofaceSum_zero {B : Type 1} [CommRing B] (A : CosimplicialObject (ModuleCat.{1} B))
    (x : A.obj ⦋0⦌) :
    cosimplicialCofaceSum A 0 x =
      A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) x - A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) x := by
  rw [cosimplicialCofaceSum, LinearMap.sum_apply, Fin.sum_univ_two, LinearMap.smul_apply,
    LinearMap.smul_apply, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    ← sub_eq_add_neg]
  have h₀ : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
    ext i
    rw [Subsingleton.elim (α := Fin 1) i 0]
    rfl
  have h₁ : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
    ext i
    rw [Subsingleton.elim (α := Fin 1) i 0]
    rfl
  rw [h₀, h₁]

end FirstDifference

end Masullo.ADIII
