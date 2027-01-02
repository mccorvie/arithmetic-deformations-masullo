module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.QuasiIso
public import Masullo.GeneralBases.Sec5

/-!
# Contracting an augmented alternating complex

This is the extra codegeneracy computation in
`UncompletedCoefficientComparison.Alternating`, for arbitrary split cofaces.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Sections

open AlgebraicTopology SimplexCategory CategoryTheory Limits Preadditive
open scoped Simplicial

variable {V : Type*} [Category* V] [Abelian V]

private theorem contraction_quasi {D : Type*} [Category D] [Abelian D]
    (K : CochainComplex D ℕ) (M : D)
    (ε : K.X 0 ⟶ M) (η : M ⟶ K.X 0) (s : ∀ n, K.X (n + 1) ⟶ K.X n)
    (hη : η ≫ K.d 0 1 = 0) (hsplit : η ≫ ε = 𝟙 M)
    (hz : K.d 0 1 ≫ s 0 + ε ≫ η = 𝟙 (K.X 0))
    (hs : ∀ n, K.d (n + 1) (n + 2) ≫ s (n + 1) + s n ≫ K.d n (n + 1) = 𝟙 _) :
    QuasiIso ((CochainComplex.fromSingle₀Equiv K M).symm ⟨η, hη⟩) := by
  let p := (CochainComplex.toSingle₀Equiv K M).symm ε
  let q := (CochainComplex.fromSingle₀Equiv K M).symm ⟨η, hη⟩
  have hp : p.f 0 = ε := CochainComplex.toSingle₀Equiv_symm_apply_f_zero _
  have hq : q.f 0 = η := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have hinv : q ≫ p = 𝟙 _ := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, hp, hq]
    exact hsplit
  let H : Homotopy (𝟙 K) (p ≫ q) :=
    { hom i := match i with
        | 0 => fun _ => 0
        | n + 1 => Pi.single (M := fun j => K.X (n + 1) ⟶ K.X j) n (s n)
      zero i j hij := by
        cases i with
        | zero => rfl
        | succ n =>
          exact Pi.single_eq_of_ne (fun h : j = n => hij (by subst j; rfl)) _
      comm i := by
        cases i with
        | zero =>
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, hp, hq,
            Pi.single_eq_same, add_zero] using hz.symm
        | succ n =>
          have hpn : p.f (n + 1) = 0 := CochainComplex.toSingle₀Equiv_symm_apply_f_succ _ _
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, hpn, zero_comp,
            Pi.single_eq_same, add_zero] using (hs n).symm }
  exact homotopyEquivalences_le_quasiIso _ _ _
    ⟨⟨q, p, Homotopy.ofEq hinv, H.symm⟩, rfl⟩

private theorem alternating_d (L : SimplexCategory ⥤ V) (n : ℕ) :
    ((alternatingCofaceMapComplex V).obj L).d n (n+1) = AlternatingCofaceMapComplex.objD L n := by
  exact CochainComplex.of_d (fun k => L.obj ⦋k⦌) _ n

private theorem alternating_zero (L : SimplexCategory ⥤ V) :
    ((alternatingCofaceMapComplex V).obj L).d 0 1 = L.map (δ (0 : Fin 2)) - L.map (δ (1 : Fin 2)) := by
  erw [alternating_d L 0, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    sub_eq_add_neg]
  rfl

/-- Paper: Complete II.3.5.2.3, p. 191. A collapse satisfying the face
identities contracts the augmented alternating coface complex. -/
theorem split_quasi (M : SimplexCategory ⥤ V) (X : V)
    (η : X ⟶ M.obj ⦋0⦌) (ε : M.obj ⦋0⦌ ⟶ X)
    (s : ∀ n : ℕ, M.obj ⦋n+1⦌ ⟶ M.obj ⦋n⦌)
    (he : η ≫ M.map (δ (0 : Fin 2)) = η ≫ M.map (δ (1 : Fin 2)))
    (hsplit : η ≫ ε = 𝟙 _)
    (first : ∀ n : ℕ, M.map (δ (0 : Fin (n+2))) ≫ s n = 𝟙 _)
    (last : M.map (δ (1 : Fin 2)) ≫ s 0 = ε ≫ η)
    (middle : ∀ (n : ℕ) (i : Fin (n+2)),
      M.map (δ i.succ) ≫ s (n+1) = s n ≫ M.map (δ i)) :
    ∃ t : (CochainComplex.single₀ V).obj X ⟶ (alternatingCofaceMapComplex V).obj M,
      QuasiIso t ∧ t.f 0 = η := by
  let K := (alternatingCofaceMapComplex V).obj M
  have hη : η ≫ K.d 0 1 = 0 := by
    erw [alternating_zero, comp_sub, he, sub_self]
  refine ⟨_, contraction_quasi K _ ε η s hη hsplit ?_ ?_,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _⟩
  · erw [alternating_zero, sub_comp, first 0, last, sub_add_cancel]
    rfl
  intro n
  have h₀ : CosimplicialObject.δ M (0 : Fin (n+3)) ≫ s (n+1) = 𝟙 _ := first (n+1)
  have h₁ (i : Fin (n+2)) : CosimplicialObject.δ M i.succ ≫ s (n+1) =
      s n ≫ CosimplicialObject.δ M i := middle n i
  erw [alternating_d M (n+1), alternating_d M n]
  change AlternatingCofaceMapComplex.objD M (n+1) ≫ s (n+1) +
    s n ≫ AlternatingCofaceMapComplex.objD M n = 𝟙 (M.obj ⦋n+1⦌)
  simp only [AlternatingCofaceMapComplex.objD, comp_sum, sum_comp, comp_zsmul, zsmul_comp]
  erw [Fin.sum_univ_succ fun i : Fin (n+3) =>
    (-1 : ℤ) ^ i.val • (CosimplicialObject.δ M i ≫ s (n+1))]
  simp only [Fin.val_zero, pow_zero, one_zsmul, h₀, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, h₁, Finset.sum_neg_distrib]
  abel

end Masullo.PartII.Chapter3.EtaleMixed.Sections
