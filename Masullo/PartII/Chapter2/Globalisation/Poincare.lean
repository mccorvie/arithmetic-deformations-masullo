module

public import Masullo.PartII.Chapter2.Globalisation.ChartReduction
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Masullo.PartII.Chapter2.Globalisation.AffineForms
import Masullo.GeneralBases.Sec5
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Path
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Retraction
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Residue
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Evaluation
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Primitive
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Koszul
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Alternating
import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.Quotient
import StacksFrontier.RingTheory.DeRham.Complex

/-! # The PD Poincaré comparison on affine étale charts

Adapt the first-vertex bicomplex of ADIV, Completed.DeRhamComparison,
to chart maps over the small affine étale site. The horizontal rows
contract by the first codegeneracy. Integration in the new variables
computes the columns. Evaluation in the initial column takes values
directly in algebraic forms, before sheafification.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Basis
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ADIV
open scoped Classical
universe u
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
    (N : ADIV.AllOrders.Normalized G) (ch : ADIV.AllOrders.Choice)
local notation "Pairs" => Chart f × SimplexCategory
local notation "upN" => ComplexShape.up ℕ
open HomologicalComplex AlgebraicTopology SimplexCategory
open scoped Simplicial

private def simplexObject {C : Type*} [Category* C] {R : Type u} [CommRing R]
    (D : C × SimplexCategory ⥤ ModuleCat.{u} R) := (Functor.curry.obj D).flip

/-- Adjoin a new least vertex to a simplex. -/
private def addVertex {a b : SimplexCategory} (g : a ⟶ b) : ⦋a.len+1⦌ ⟶ ⦋b.len+1⦌ :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases 0 (fun i => (g.toOrderHom i).succ), by
      intro i j h
      cases i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim (not_lt_of_ge h (Fin.succ_pos i))
        | succ j =>
          exact Fin.succ_le_succ_iff.mpr (g.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h))⟩

private def decalage : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len+1⦌
  map g := addVertex g
  map_id a := by
    ext i : 3
    cases i using Fin.cases <;> rfl
  map_comp g h := by
    ext i : 3
    cases i using Fin.cases <;> rfl

private theorem decalage_delta {n : ℕ} (i : Fin (n+2)) :
    decalage.map (δ i) = δ i.succ := by
  ext j : 3
  cases j using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero i).symm
  | succ j => exact (Fin.succ_succAbove_succ i j).symm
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
open Preadditive HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns

/-- The signs for the total differential are those of the edge criteria
in GB §5, with resolution degree first. -/
private theorem edge_d [HasCountableCoproducts V] (B : HomologicalComplex₂ V upN upN)
    (p q n : ℕ) (h : p + q = n) (h₁ : p + 1 + q = n + 1) (h₂ : p + (q + 1) = n + 1) :
    B.ιTotal upN p q n h ≫ (B.total upN).d n (n+1) =
      (B.d p (p+1)).f q ≫ B.ιTotal upN (p+1) q (n+1) h₁ +
        ComplexShape.ε₂ upN upN upN (p, q) •
          ((B.X p).d q (q+1) ≫ B.ιTotal upN p (q+1) (n+1) h₂) := by
  rw [HomologicalComplex₂.total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel p (p+1) from rfl) q (n+1) h₁,
    B.d₂_eq upN p (show (upN).Rel q (q+1) from rfl) (n+1) h₂]
  exact congrArg (fun x ↦ x + _) (one_smul ℤˣ _)

private theorem edge_map [HasCountableCoproducts V] (G : CochainComplex V ℕ)
    (B : HomologicalComplex₂ V upN upN)
    (f : ((CochainComplex.single₀ V).mapHomologicalComplex upN).obj G ⟶ B)
    (hf : ∀ p, QuasiIso (f.f p)) :
    ∃ t : G ⟶ B.total upN, QuasiIso t ∧ t.f 0 = (f.f 0).f 0 ≫ B.ιTotal upN 0 0 0 rfl := by
  let k (p : ℕ) := (f.f p).f 0
  have hh (p : ℕ) : k p ≫ (B.d p (p+1)).f 0 = G.d p (p+1) ≫ k (p+1) := by
    have h := congrArg (fun g => g.f 0) (f.comm p (p+1))
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
    erw [CochainComplex.single₀_map_f_zero] at h
    exact h
  have hv (p : ℕ) : k p ≫ (B.X p).d 0 1 = 0 := by
    have h := (f.f p).comm 0 1
    erw [HomologicalComplex.single_obj_d, zero_comp] at h
    exact h
  let t : G ⟶ B.total upN :=
    CochainComplex.ofHom (fun p => k p ≫ B.ιTotal upN p 0 p rfl) (fun p => by
      symm
      rw [Category.assoc, edge_d B p 0 p rfl rfl (by omega), comp_add, ← Category.assoc (k p),
        hh, Category.assoc, Linear.comp_units_smul, ← Category.assoc (k p), hv, zero_comp,
        smul_zero, add_zero])
  exact ⟨t, AffineCris.quasiIso_of_rowEdge G f hf t (fun p => rfl), rfl⟩
private def edgeFamily {G : CochainComplex V ℕ} {B : HomologicalComplex₂ V upN upN}
    (l : ∀ n, (CochainComplex.single₀ _).obj (G.X n) ⟶ B.X n)
    (h : ∀ p q, (l p).f 0 ≫ (B.d p q).f 0 = G.d p q ≫ (l q).f 0) :
    ((CochainComplex.single₀ V).mapHomologicalComplex upN).obj G ⟶ B where
  f := l
  comm' p q _ := by
    apply HomologicalComplex.from_single_hom_ext
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero]
    exact h p q
section Shifted

private theorem shifted_face (L : SimplexCategory ⥤ V) {n : ℕ} (i : Fin (n+2)) :
    (decalage ⋙ L).map (δ i) = L.map (δ i.succ) :=
  congrArg L.map (decalage_delta i)

/-- The augmented alternating complex with one distinguished vertex contracts
by merging the first two vertices. No injectivity hypothesis is needed. -/
private theorem shifted_quasi (L : SimplexCategory ⥤ V) :
    let K := (alternatingCofaceMapComplex V).obj (decalage ⋙ L)
    let η := L.map (δ (1 : Fin 2))
    ∃ t : (CochainComplex.single₀ V).obj (L.obj ⦋0⦌) ⟶ K, QuasiIso t ∧ t.f 0 = η := by
  intro K η
  let ε := L.map (σ (0 : Fin 1))
  let M := decalage ⋙ L
  let s (n : ℕ) : M.obj ⦋n+1⦌ ⟶ M.obj ⦋n⦌ := L.map (σ (0 : Fin (n+2)))
  have hη : η ≫ K.d 0 1 = 0 := by
    erw [alternating_zero, comp_sub, shifted_face L (0 : Fin 2), shifted_face L (1 : Fin 2),
       ← L.map_comp, ← L.map_comp, δ_comp_δ_self (i := (1 : Fin 2)), sub_self]
  refine ⟨_, contraction_quasi K _ ε η s hη ?_ ?_ ?_, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _⟩
  · erw [← L.map_comp, δ_comp_σ_succ (i := (0 : Fin 1)), L.map_id]
  · erw [alternating_zero, sub_comp, shifted_face L (0 : Fin 2), shifted_face L (1 : Fin 2),
       ← L.map_comp, ← L.map_comp, δ_comp_σ_succ,
      δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := 0) (by decide),
      L.map_comp, L.map_id, sub_add_cancel]
    rfl
  intro n
  have h₀ : CosimplicialObject.δ M (0 : Fin (n+3)) ≫ s (n+1) = 𝟙 _ := by
    erw [CosimplicialObject.δ, shifted_face L (0 : Fin (n+3)), ← L.map_comp, δ_comp_σ_succ, L.map_id]
    rfl
  have h₁ (i : Fin (n+2)) : CosimplicialObject.δ M i.succ ≫ s (n+1) =
      s n ≫ CosimplicialObject.δ M i := by
    erw [CosimplicialObject.δ, CosimplicialObject.δ, shifted_face L i.succ,
      shifted_face L i, ← L.map_comp, ← L.map_comp,
      δ_comp_σ_of_gt (i := i.succ) (j := 0) (show (0 : Fin (n+2)).castSucc < i.succ from Fin.succ_pos i)]
    rfl
  erw [alternating_d M (n+1), alternating_d M n]
  change AlternatingCofaceMapComplex.objD M (n+1) ≫ s (n+1) +
    s n ≫ AlternatingCofaceMapComplex.objD M n = 𝟙 (M.obj ⦋n+1⦌)
  simp only [AlternatingCofaceMapComplex.objD, comp_sum, sum_comp, comp_zsmul, zsmul_comp]
  erw [Fin.sum_univ_succ fun i : Fin (n+3) =>
    (-1 : ℤ) ^ i.val • (CosimplicialObject.δ M i ≫ s (n+1))]
  simp only [Fin.val_zero, pow_zero, one_zsmul, h₀, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, h₁, Finset.sum_neg_distrib]
  abel

/-- A differential in the first slot need only commute with cofaces
inserting a vertex after that slot. The first coface inserts a constant. -/
private structure SlotDifferential (L : ℕ → SimplexCategory ⥤ V) where
  d (p n : ℕ) : (L p).obj ⦋n⦌ ⟶ (L (p+1)).obj ⦋n⦌
  sq (p n : ℕ) : d p n ≫ d (p+1) n = 0
  comm (p n : ℕ) (i : Fin (n+1)) :
    (L p).map (δ i.succ) ≫ d p (n+1) = d p n ≫ (L (p+1)).map (δ i.succ)
  constant (n : ℕ) : (L 0).map (δ (0 : Fin (n+2))) ≫ d 0 (n+1) = 0

namespace SlotDifferential

variable {L : ℕ → SimplexCategory ⥤ V}

private def forms (D : SlotDifferential L) (n : ℕ) : CochainComplex V ℕ :=
  CochainComplex.of (fun p => (L p).obj ⦋n⦌) (fun p => D.d p n) (fun p => D.sq p n)

private def row (p : ℕ) : CochainComplex V ℕ :=
  (alternatingCofaceMapComplex V).obj (decalage ⋙ L p)

private theorem commute_alternating (P Q : SimplexCategory ⥤ V) (n : ℕ)
    (a : P.obj ⦋n⦌ ⟶ Q.obj ⦋n⦌) (b : P.obj ⦋n+1⦌ ⟶ Q.obj ⦋n+1⦌)
    (h : ∀ i : Fin (n+2), P.map (δ i) ≫ b = a ≫ Q.map (δ i)) :
    ((alternatingCofaceMapComplex V).obj P).d n (n+1) ≫ b =
      a ≫ ((alternatingCofaceMapComplex V).obj Q).d n (n+1) := by
  erw [alternating_d, alternating_d]
  change AlternatingCofaceMapComplex.objD P n ≫ b = a ≫ AlternatingCofaceMapComplex.objD Q n
  simp only [AlternatingCofaceMapComplex.objD, sum_comp, comp_sum, zsmul_comp, comp_zsmul,
    CosimplicialObject.δ, h]

private def step (D : SlotDifferential L) (p : ℕ) : row (L := L) p ⟶ row (L := L) (p+1) :=
  CochainComplex.ofHom (fun n => D.d p (n+1)) fun n => by
    apply commute_alternating (decalage ⋙ L p) (decalage ⋙ L (p+1)) n
    intro i
    erw [shifted_face (L p) i, shifted_face (L (p+1)) i]
    exact D.comm p (n+1) i

private def bicomplex (D : SlotDifferential L) : HomologicalComplex₂ V upN upN :=
  CochainComplex.of (row (L := L)) D.step fun p => by
    ext n : 1
    exact D.sq p (n+1)

private theorem bicomplex_d (D : SlotDifferential L) (p : ℕ) :
    D.bicomplex.d p (p+1) = D.step p := CochainComplex.of_d _ _ _

private def unit (D : SlotDifferential L) (n : ℕ) : (CochainComplex.single₀ V).obj ((L 0).obj ⦋n⦌) ⟶ D.bicomplex.flip.X n :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨(L 0).map (δ (0 : Fin (n+2))), by
    erw [flip_X_d, D.bicomplex_d 0]
    exact D.constant n⟩

private theorem forms_d (D : SlotDifferential L) (n p : ℕ) :
    (D.forms n).d p (p+1) = D.d p n :=
  CochainComplex.of_d (fun k => (L k).obj ⦋n⦌) (fun k => D.d k n) p

private theorem unit_zero (D : SlotDifferential L) (n : ℕ) :
    (D.unit n).f 0 = (L 0).map (δ (0 : Fin (n+2))) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

variable [HasCountableCoproducts V]

private theorem forms_edge (D : SlotDifferential L) :
    ∃ a : D.forms 0 ⟶ D.bicomplex.total upN, QuasiIso a ∧
      a.f 0 = (L 0).map (δ (1 : Fin 2)) ≫ D.bicomplex.ιTotal upN 0 0 0 rfl := by
  choose l hl he using fun p => shifted_quasi (L p)
  have hc (p q : ℕ) : (l p).f 0 ≫ (D.bicomplex.d p q).f 0 = (D.forms 0).d p q ≫ (l q).f 0 := by
    by_cases h : (upN).Rel p q
    · change p+1 = q at h
      subst q
      erw [he, he, D.bicomplex_d, D.forms_d]
      exact D.comm p 0 0
    · erw [D.bicomplex.shape p q h, (D.forms 0).shape p q h, zero_f, comp_zero, zero_comp]
      rfl
  obtain ⟨a, ha, ha₀⟩ := edge_map (D.forms 0) D.bicomplex (edgeFamily l hc) hl
  exact ⟨a, ha, ha₀.trans (congrArg (· ≫ _) (he 0))⟩

private theorem coface_edge (D : SlotDifferential L) (hq : ∀ n, QuasiIso (D.unit n)) :
    let G := (alternatingCofaceMapComplex V).obj (L 0)
    ∃ b : G ⟶ D.bicomplex.total upN, QuasiIso b ∧
      b.f 0 = (L 0).map (δ (0 : Fin 2)) ≫ D.bicomplex.ιTotal upN 0 0 0 rfl := by
  intro G
  let B := D.bicomplex
  have h (p q : ℕ) : (D.unit p).f 0 ≫ (B.flip.d p q).f 0 = G.d p q ≫ (D.unit q).f 0 := by
    by_cases hp : (upN).Rel p q
    · change p+1 = q at hp
      subst q
      erw [D.unit_zero, D.unit_zero]
      symm
      apply commute_alternating (L 0) (decalage ⋙ L 0) p
      intro i
      erw [shifted_face (L 0) i, ← (L 0).map_comp, ← (L 0).map_comp, δ_comp_δ (Fin.zero_le i)]
      rfl
    · erw [B.flip.shape p q hp, G.shape p q hp, zero_f, comp_zero, zero_comp]
      rfl
  let k (q : ℕ) : G.X q ⟶ (B.X 0).X q := (D.unit q).f 0
  have hv (q : ℕ) : k q ≫ (B.d 0 1).f q = 0 := by
    have e := (D.unit q).comm 0 1
    erw [single_obj_d, zero_comp] at e
    exact e
  let t : G ⟶ B.total upN :=
    CochainComplex.ofHom (fun q => k q ≫ B.ιTotal upN 0 q q (Nat.zero_add _)) (fun q => by
      symm
      have hs : ComplexShape.ε₂ upN upN upN (0, q) = 1 := pow_zero (-1 : ℤˣ)
      rw [Category.assoc, edge_d B 0 q q (Nat.zero_add _) (by omega) (Nat.zero_add _),
        hs, one_smul, comp_add, ← Category.assoc (k q), hv, zero_comp, zero_add,
        ← Category.assoc (k q)]
      exact (congrArg (· ≫ _) (h q (q+1))).trans (Category.assoc _ _ _))
  exact ⟨t, AffineCris.quasiIso_of_columnEdge G (edgeFamily (B := B.flip) D.unit h) hq t
    (fun _ => rfl), congrArg (· ≫ _) (D.unit_zero 0)⟩

end SlotDifferential
end Shifted

section SlotKoszul
open scoped TensorProduct
open exteriorPower

variable {B : Type u} [CommRing B] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module B M] [Module B N] {ι κ : Type u} [Fintype ι] [Fintype κ]

local notation "Ω" i:arg p:arg => (⋀[B]^(p) (i →₀ B))

private def slotD (D : ι → M →ₗ[B] M) (p : ℕ) :
    M ⊗[B] Ω ι p →ₗ[B] M ⊗[B] Ω ι (p+1) :=
  ∑ i, TensorProduct.map (D i) (wedgeLeft (Finsupp.single i (1 : B)) p)

private theorem slotD_apply (D : ι → M →ₗ[B] M) (p : ℕ) (x : M) (w : Ω ι p) :
    slotD D p (x ⊗ₜ w) =
      ∑ i, D i x ⊗ₜ[B] wedgeLeft (Finsupp.single i (1 : B)) p w := by
  simp only [slotD, LinearMap.sum_apply, TensorProduct.map_tmul]

private theorem slotD_sq (D : ι → M →ₗ[B] M)
    (h : ∀ i j x, D i (D j x) = D j (D i x)) (p : ℕ) (z : M ⊗[B] Ω ι p) :
    slotD D (p+1) (slotD D p z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, zero_add]
  | tmul x w =>
    simp only [slotD_apply, map_sum]
    rw [← Fintype.sum_prod_type']
    apply Finset.sum_ninvolution Prod.swap
    · rintro ⟨i,j⟩
      dsimp only [Prod.swap]
      rw [h i j, ← TensorProduct.tmul_add]
      suffices hz : wedgeLeft (Finsupp.single j 1) (p+1) (wedgeLeft (Finsupp.single i 1) p w) +
          wedgeLeft (Finsupp.single i 1) (p+1) (wedgeLeft (Finsupp.single j 1) p w) = 0 by
        rw [hz, TensorProduct.tmul_zero]
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_zero, coe_wedgeLeft, ← mul_assoc, ← add_mul,
        ExteriorAlgebra.ι_add_mul_swap, zero_mul]
    · rintro ⟨i,j⟩ hn e
      obtain rfl : j = i := congrArg Prod.fst e
      apply hn
      rw [← LinearMap.comp_apply _ _ w, wedgeLeft_comp_wedgeLeft, LinearMap.zero_apply,
        TensorProduct.tmul_zero]
    · exact fun _ => Finset.mem_univ _
    · exact Prod.swap_swap

private theorem wedge_rename (b : ι → κ) (i : ι) (p : ℕ) (w : Ω ι p) :
    exteriorPower.map (p+1) (Finsupp.lmapDomain B B b) (wedgeLeft (Finsupp.single i 1) p w) =
      wedgeLeft (Finsupp.single (b i) 1) p (exteriorPower.map p (Finsupp.lmapDomain B B b) w) := by
  apply Subtype.ext
  rw [coe_map, coe_wedgeLeft, coe_wedgeLeft, coe_map, map_mul,
    ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem slotD_natural (D : ι → M →ₗ[B] M) (E : κ → N →ₗ[B] N)
    (b : ι → κ) (g : M →ₗ[B] N)
    (h : ∀ j x, E j (g x) = ∑ i, if b i = j then g (D i x) else 0) (p : ℕ) (z : M ⊗[B] Ω ι p) :
    slotD E p (TensorProduct.map g (exteriorPower.map p (Finsupp.lmapDomain B B b)) z) =
      TensorProduct.map g (exteriorPower.map (p+1) (Finsupp.lmapDomain B B b)) (slotD D p z) := by
  induction z using TensorProduct.inductionOn with
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul x w =>
    simp only [TensorProduct.map_tmul, slotD_apply, h, TensorProduct.sum_tmul, map_sum, wedge_rename]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (b i)]
    · rw [ite_eq_left rfl]
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj), TensorProduct.zero_tmul]
    · simp

private def slotFirst (D : ι → M →ₗ[B] M) :
    M →ₗ[B] M ⊗[B] Ω ι 1 :=
  (slotD D 0).comp ((TensorProduct.mk B M (Ω ι 0)).flip (ιMulti B 0 Fin.elim0))

private theorem slotFirst_natural (D : ι → M →ₗ[B] M) (E : κ → N →ₗ[B] N)
    (b : ι → κ) (g : M →ₗ[B] N)
    (h : ∀ j x, E j (g x) = ∑ i, if b i = j then g (D i x) else 0) (x : M) :
    slotFirst E (g x) =
      TensorProduct.map g (exteriorPower.map 1 (Finsupp.lmapDomain B B b)) (slotFirst D x) := by
  have hw : (Finsupp.lmapDomain B B b) ∘ (Fin.elim0 : Fin 0 → ι →₀ B) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have ht := slotD_natural D E b g h 0 (x ⊗ₜ[B] ιMulti B 0 Fin.elim0)
  rw [TensorProduct.map_tmul, map_apply_ιMulti, hw] at ht
  exact ht

end SlotKoszul

section SlotCharts
open scoped TensorProduct
open Crystalline DividedPowers
attribute [local instance] dpMorphismRingHomClass
local notation "R₀" => A ⧸ G.I

private def restrictVars {C D : Chart f} (g : C ⟶ D) (v : C.V) : D.V :=
  ⟨g.base.left.unop v.val, g.labels _ v.property⟩

private theorem restrictVars_id (C : Chart f) : restrictVars f (𝟙 C) = id := rfl

private theorem restrictVars_comp {C D E : Chart f} (g : C ⟶ D) (h : D ⟶ E) :
    restrictVars f (g ≫ h) = restrictVars f h ∘ restrictVars f g := rfl

private def slotCoeffs (p : ℕ) (D : Pairs ⥤ ModuleCat.{u} R₀) : Pairs ⥤ ModuleCat.{u} R₀ where
  obj i := ModuleCat.of R₀ (D.obj i ⊗[R₀] (⋀[R₀]^p (i.1.V →₀ R₀)))
  map g := ModuleCat.ofHom (TensorProduct.map (D.map g).hom
    (exteriorPower.map p (Finsupp.lmapDomain R₀ R₀ (restrictVars f g.1))))
  map_id i := by
    apply ModuleCat.hom_ext
    erw [ModuleCat.hom_ofHom, D.map_id, restrictVars_id, ModuleCat.hom_id, Finsupp.lmapDomain_id,
      exteriorPower.map_id, TensorProduct.map_id]
    rfl
  map_comp g h := by
    apply ModuleCat.hom_ext
    erw [ModuleCat.hom_ofHom, D.map_comp, restrictVars_comp, ModuleCat.hom_comp,
      Finsupp.lmapDomain_comp, exteriorPower.map_comp, TensorProduct.map_comp]
    rfl

private def chartDeriv (C : Chart f) (n : ℕ) (i : C.V) :
    completedPD f C n →ₗ[R₀] completedPD f C n :=
  { PDCoordinate.deriv (A := botDPRing R₀) (ι := Fin (n+1) × C.V) ((chartPresentation f C n).pdEnvelope) (0,i) with
    map_smul' := fun r x => PDCoordinate.deriv_scalar (A := botDPRing R₀)
      (ι := Fin (n+1) × C.V) ((chartPresentation f C n).pdEnvelope) (0,i) r x }

private theorem chartDeriv_comm (C : Chart f) (n : ℕ) (i j : C.V) (x : completedPD f C n) :
    chartDeriv f C n i (chartDeriv f C n j x) = chartDeriv f C n j (chartDeriv f C n i x) :=
  PDCoordinate.deriv_comm (A := botDPRing R₀) (ι := Fin (n+1) × C.V)
    ((chartPresentation f C n).pdEnvelope) (0,i) (0,j) x

variable {C D : Chart f} {a b : SimplexCategory}

private theorem chart_subst (g : C ⟶ D) (θ : a ⟶ b) :
    let P := (chartPresentation f C a.len).pdEnvelope
    let Q := (chartPresentation f D b.len).pdEnvelope
    let φ := DPMorphism.mk' (chartSubst f g θ).pdMap_isDPMorphism
    φ.comp P.structureMap = Q.structureMap ∧
      ∀ i : Fin (a.len+1) × C.V,
        φ (P.algebraMap.toRingHom (MvPolynomial.X i)) =
          Q.algebraMap.toRingHom (MvPolynomial.X (θ.toOrderHom i.1, restrictVars f g i.2)) := by
  intro P Q φ
  have hk := (chartSubst f g θ).pdMap_comp_algebraMap
  rw [chartSubst_reduced] at hk
  let v := fun i : Fin (a.len+1) × C.V => (θ.toOrderHom i.1, restrictVars f g i.2)
  constructor
  · apply DPMorphism.ext
    funext x
    have h := RingHom.congr_fun hk (MvPolynomial.C x)
    exact (congrArg φ (RingHom.congr_fun P.algebraMap_comp x).symm).trans
      (h.trans ((congrArg Q.algebraMap.toRingHom (MvPolynomial.rename_C v x)).trans
        (RingHom.congr_fun Q.algebraMap_comp x)))
  · intro i
    exact (RingHom.congr_fun hk (MvPolynomial.X i)).trans
      (congrArg Q.algebraMap.toRingHom (MvPolynomial.rename_X v i))

private theorem chartDeriv_natural (g : C ⟶ D) (θ : a ⟶ b)
    (hθ : ∀ i, θ.toOrderHom i = 0 ↔ i = 0) (j : D.V) (x : completedPD f C a.len) :
    let t := pdSubstitution f (CategoryTheory.Prod.mkHom g θ)
    chartDeriv f D b.len j (t.hom x) =
      ∑ i, @ite _ (restrictVars f g i = j) (Classical.propDecidable _)
        (t.hom (chartDeriv f C a.len i x)) 0 :=
  PDCoordinate.deriv_first (R := botDPRing R₀) (σ := C.V) (τ := D.V)
    (n := a.len) (m := b.len) ((chartPresentation f C a.len).pdEnvelope) ((chartPresentation f D b.len).pdEnvelope)
    (DPMorphism.mk' (chartSubst f g θ).pdMap_isDPMorphism)
    θ.toOrderHom (restrictVars f g) (chart_subst f g θ).1 (chart_subst f g θ).2 hθ j x

private theorem chartDeriv_constant (n : ℕ) (C : Chart f) (j : C.V) (x : completedPD f C n) :
    chartDeriv f C (n+1) j
      (pdSubstitution f (CategoryTheory.Prod.mkHom (𝟙 C) (δ (0 : Fin (n+2)))) x) = 0 :=
  let θ := δ (0 : Fin (n+2))
  PDCoordinate.deriv_skip (R := botDPRing R₀) (σ := C.V) (τ := C.V)
    (n := n) (m := n+1) ((chartPresentation f C n).pdEnvelope) ((chartPresentation f C (n+1)).pdEnvelope)
    (DPMorphism.mk' (chartSubst f (𝟙 C) θ).pdMap_isDPMorphism)
    θ.toOrderHom (restrictVars f (𝟙 C)) (chart_subst f (𝟙 C) θ).1 (chart_subst f (𝟙 C) θ).2
    (fun i => Fin.succAbove_ne (0 : Fin (n+2)) i) j x

private def slotPairs (hc : G.IsICrystalline) (k : ℕ) : Pairs ⥤ ModuleCat.{u} R₀ :=
  Nat.casesOn k (pdDiagram f N ch hc) (fun p => slotCoeffs f (p+1) (pdDiagram f N ch hc))

private def chartStep (hc : G.IsICrystalline) (i : Pairs) (p : ℕ) :
    (slotPairs f N ch hc p).obj i ⟶ (slotPairs f N ch hc (p+1)).obj i := by
  cases p with
  | zero => exact ModuleCat.ofHom (slotFirst (chartDeriv f i.1 i.2.len))
  | succ p => exact ModuleCat.ofHom (slotD (chartDeriv f i.1 i.2.len) (p+1))

private theorem chartStep_natural (hc : G.IsICrystalline) (g : C ⟶ D) (θ : a ⟶ b)
    (hθ : ∀ i, θ.toOrderHom i = 0 ↔ i = 0) (p : ℕ) :
    (slotPairs f N ch hc p).map (CategoryTheory.Prod.mkHom g θ) ≫ chartStep f N ch hc (D,b) p =
      chartStep f N ch hc (C,a) p ≫ (slotPairs f N ch hc (p+1)).map (CategoryTheory.Prod.mkHom g θ) := by
  let t := pdSubstitution f (CategoryTheory.Prod.mkHom g θ)
  have h := chartDeriv_natural f g θ hθ
  cases p with
  | zero => exact ModuleCat.hom_ext (LinearMap.ext
      (slotFirst_natural (chartDeriv f C a.len) (chartDeriv f D b.len) (restrictVars f g) t.hom h))
  | succ p => exact ModuleCat.hom_ext (LinearMap.ext
      (slotD_natural (chartDeriv f C a.len) (chartDeriv f D b.len) (restrictVars f g) t.hom h (p+1)))

private theorem chartStep_sq (hc : G.IsICrystalline) (i : Pairs) (p : ℕ) :
    chartStep f N ch hc i p ≫ chartStep f N ch hc i (p+1) = 0 := by
  cases p with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact slotD_sq _ (chartDeriv_comm f i.1 i.2.len) 0
      (x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ 0 Fin.elim0)
  | succ p => exact ModuleCat.hom_ext (LinearMap.ext
      (slotD_sq _ (chartDeriv_comm f i.1 i.2.len) (p+1)))

private theorem chartStep_constant (hc : G.IsICrystalline) (n : ℕ) (C : Chart f) :
    let t := CategoryTheory.Prod.mkHom (𝟙 C) (δ (0 : Fin (n+2)))
    (slotPairs f N ch hc 0).map t ≫ chartStep f N ch hc (C,⦋n+1⦌) 0 = 0 := by
  intro t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change slotD (chartDeriv f C (n+1)) 0
    (pdSubstitution f t x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ 0 Fin.elim0) = 0
  rw [slotD_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [show chartDeriv f C (n+1) j (pdSubstitution f t x) = 0
    from chartDeriv_constant f n C j x, TensorProduct.zero_tmul]

private def chartSlot (hc : G.IsICrystalline) :
    SlotDifferential (fun p => simplexObject (slotPairs f N ch hc p)) where
  d p n :=
    { app := fun C => chartStep f N ch hc (C,⦋n⦌) p
      naturality := fun {_ _} g => chartStep_natural f N ch hc g (𝟙 ⦋n⦌) (fun _ => Iff.rfl) p }
  sq p n := NatTrans.ext (funext fun C => chartStep_sq f N ch hc (C,⦋n⦌) p)
  comm p _n i := NatTrans.ext (funext fun C => chartStep_natural f N ch hc (𝟙 C) (δ i.succ)
    (fun _ => Fin.succAbove_eq_zero_iff (Fin.succ_ne_zero i)) p)
  constant n := NatTrans.ext (funext fun C => chartStep_constant f N ch hc n C)

end SlotCharts
section SlotIntegration
open scoped TensorProduct
open Crystalline DividedPowers
attribute [local instance] dpMorphismRingHomClass
local notation "R₀" => A ⧸ G.I
local notation "coord" C:arg n:arg => envelopeCoord (A := botDPRing R₀)
  (ι := Fin (n+2) × Chart.V C) (ADIV.AllOrders.Presentation.pdEnvelope (chartPresentation f C (n+1)))

private theorem chart_diff_mem (C : Chart f) (n : ℕ) (k l : Fin (n+2)) (i : C.V) :
    (coord C n) (k,i) - (coord C n) (l,i) ∈ ((chartPresentation f C (n+1)).pdEnvelope).object.ideal := by
  let P := (chartPresentation f C (n+1)).pdEnvelope
  change P.algebraMap.toRingHom _ - P.algebraMap.toRingHom _ ∈ _
  erw [← map_sub]
  apply P.algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  erw [RingHom.mem_ker, map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', sub_self]

private theorem chart_primitive (C : Chart f) (n : ℕ) (i : C.V) :
    ∃ H : completedPD f C (n+1) →ₗ[R₀] completedPD f C (n+1),
      (∀ x, chartDeriv f C (n+1) i (H x) = x) ∧
      ∀ j, i ≠ j → ∀ x, chartDeriv f C (n+1) j (H x) = H (chartDeriv f C (n+1) j x) := by
  let s := (coord C n) (Fin.succ 0,i) - (coord C n) (0,i)
  have hd (j : C.V) : envelopeDelta (A := botDPRing R₀) (ι := Fin (n+2) × C.V)
      ((chartPresentation f C (n+1)).pdEnvelope) (0,j) s = -(if j = i then 1 else 0) := by
    have he := envelopeDelta_coord (A := botDPRing R₀) (ι := Fin (n+2) × C.V) ((chartPresentation f C (n+1)).pdEnvelope)
    simp only [s, map_sub, he, Prod.mk.injEq,
      Ne.symm (Fin.succ_ne_zero _), false_and, ite_false, true_and, zero_sub]
  obtain ⟨H,hL,hH,hc⟩ := PDCoordinate.primitive (A := botDPRing R₀) (ι := Fin (n+2) × C.V)
    ((chartPresentation f C (n+1)).pdEnvelope) (0,i) s (chart_diff_mem f C n _ _ i) (by rw [hd, ite_eq_left rfl])
  exact ⟨{ H with map_smul' := hL }, hH,
    fun j h => hc (0,j) (by rw [hd, ite_eq_right (Ne.symm h), neg_zero])⟩

private theorem chart_fixed (C : Chart f) (n : ℕ) (x : completedPD f C (n+1))
    (hx : ∀ i, chartDeriv f C (n+1) i x = 0) :
    pdSubstitution f (CategoryTheory.Prod.mkHom (𝟙 C)
      (σ (0 : Fin (n+1)) ≫ δ (0 : Fin (n+2)))) x = x := by
  let θ := σ (0 : Fin (n+1)) ≫ δ (0 : Fin (n+2))
  let q := DPMorphism.mk' (chartSubst f (𝟙 C) θ).pdMap_isDPMorphism
  have hv := (chart_subst f (𝟙 C) θ).2
  rw [restrictVars_id] at hv
  let S := Finset.univ.image (fun i : C.V => ((0 : Fin (n+2)),i))
  have hm (k : Fin (n+2)) (i : C.V) : (k,i) ∈ S ↔ k = 0 := by
    simp [S, eq_comm]
  apply PDCoordinate.fixed (A := botDPRing R₀) (ι := Fin (n+2) × C.V)
    ((chartPresentation f C (n+1)).pdEnvelope) S q (chart_subst f (𝟙 C) θ).1
  · rintro ⟨k,i⟩ hk
    refine (hv (k,i)).trans ?_
    exact congrArg (fun l => (coord C n) (l,i)) (Fin.succ_predAbove_zero (mt (hm k i).mpr hk))
  · rintro ⟨k,i⟩ _
    exact ⟨(_,i), (mt (hm _ i).mp (Fin.succ_ne_zero _)), hv (k,i)⟩
  · rintro ⟨k,i⟩
    exact (congrArg (fun a => a - (coord C n) (k,i)) (hv (k,i))).symm ▸
      chart_diff_mem f C n (θ.toOrderHom k) k i
  · rintro ⟨k,i⟩ hk
    obtain rfl := (hm k i).mp hk
    exact hx i

private theorem quasi_of_exact {B : Type u} [CommRing B]
    {S K : CochainComplex (ModuleCat.{u} B) ℕ} (u : S ⟶ K)
    (hS : ∀ p, IsZero (S.X (p+1))) (hi : Function.Injective (u.f 0))
    (hz : ∀ x, K.d 0 1 x = 0 → ∃ y, u.f 0 y = x)
    (hp : ∀ p x, K.d (p+1) (p+2) x = 0 → ∃ y, K.d p (p+1) y = x) : QuasiIso u := by
  constructor
  intro p
  cases p with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · exact ⟨(ShortComplex.moduleCat_exact_iff _).mpr hz, (ModuleCat.mono_iff_injective _).mpr hi⟩
    · exact S.shape 0 0 (by simp)
    · exact (hS 0).eq_of_tgt _ _
    · exact K.shape 0 0 (by simp)
  | succ p =>
    rw [quasiIsoAt_iff_exactAt _ _ (ShortComplex.exact_of_isZero_X₂ _ (hS p)),
      K.exactAt_iff' p (p+1) (p+2) (by simp) (by simp)]
    exact (ShortComplex.moduleCat_exact_iff _).mpr (hp p)

private theorem slot_exact (hc : G.IsICrystalline) (n : ℕ) (C : Chart f)
    (p : ℕ) (x : (slotPairs f N ch hc (p+1)).obj (C,⦋n+1⦌))
    (hx : chartStep f N ch hc (C,⦋n+1⦌) (p+1) x = 0) :
    ∃ y, chartStep f N ch hc (C,⦋n+1⦌) p y = x := by
  choose H hp hcomm using chart_primitive f C n
  let D := chartDeriv f C (n+1)
  have hz := SlotKoszul.positive D H (slotD D) (slotD_apply D)
    (slotD_sq D (chartDeriv_comm f C (n+1))) hp hcomm p x hx
  obtain ⟨y,hy⟩ := hz
  cases p with
  | succ p => exact ⟨y,hy⟩
  | zero =>
    let e := SlotKoszul.emptyEquiv R₀ (completedPD f C (n+1)) C.V
    refine ⟨e y, ?_⟩
    have he : e y ⊗ₜ[R₀] exteriorPower.ιMulti R₀ 0 (Fin.elim0 : Fin 0 → C.V →₀ R₀) = y :=
      e.injective (SlotKoszul.empty_apply _)
    exact (congrArg (slotD D 0) he).trans hy

private theorem slot_zero (hc : G.IsICrystalline) (n : ℕ) (C : Chart f) :
    let g := pdSubstitution f (CategoryTheory.Prod.mkHom (𝟙 C) (δ (0 : Fin (n+2))))
    Function.Injective g ∧ ∀ x, chartStep f N ch hc (C,⦋n+1⦌) 0 x = 0 → ∃ y, g y = x := by
  intro g
  let L := simplexObject (pdDiagram f N ch hc)
  let a := δ (0 : Fin (n+2))
  let b := σ (0 : Fin (n+1))
  have h : (L.map a).app C ≫ (L.map b).app C = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← L.map_comp, show a ≫ b = 𝟙 _ from δ_comp_σ_self (i := 0),
      L.map_id, NatTrans.id_app]
  refine ⟨Function.LeftInverse.injective (g := (L.map b).app C) fun x =>
    ConcreteCategory.congr_hom h x, ?_⟩
  intro x hx
  let D := chartDeriv f C (n+1)
  have h0 := SlotKoszul.closed D (slotD D) (slotD_apply D) x hx
  refine ⟨(L.map b).app C x, ?_⟩
  have he : (L.map b).app C ≫ (L.map a).app C = (L.map (b ≫ a)).app C := by
    rw [L.map_comp, NatTrans.comp_app]
  exact (ConcreteCategory.congr_hom he x).trans (chart_fixed f C n x h0)

end SlotIntegration

/-- Relative PD Poincaré lemma on a single chart. The extra slot is freely
generated over the remaining slots by the differences from the next slot.
The map includes the constants in the Koszul complex for their derivatives. -/
private theorem pd_slot_poincare (hc : G.IsICrystalline) (n : ℕ)
    (C : Chart f) :
    QuasiIso ((((evaluation _ _).obj C).mapHomologicalComplex upN).map
      ((chartSlot f N ch hc).unit n)) := by
  let D := chartSlot f N ch hc
  let E := (evaluation (Chart f) (ModuleCat.{u} (A ⧸ G.I))).obj C
  have hd (p : ℕ) : (D.bicomplex.flip.X n).d p (p+1) = D.d p (n+1) := by
    rw [flip_X_d, D.bicomplex_d]
    rfl
  apply quasi_of_exact
  · intro p
    exact E.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 _ (p+1) (Nat.succ_ne_zero _))
  · change Function.Injective (((D.unit n).f 0).app C)
    rw [D.unit_zero]
    exact (slot_zero f N ch hc n C).1
  · change ∀ x, ((D.bicomplex.flip.X n).d 0 1).app C x = 0 → ∃ y, ((D.unit n).f 0).app C y = x
    rw [D.unit_zero, hd 0]
    exact (slot_zero f N ch hc n C).2
  · intro p
    change ∀ x, ((D.bicomplex.flip.X n).d (p+1) (p+2)).app C x = 0 →
      ∃ y, ((D.bicomplex.flip.X n).d p (p+1)).app C y = x
    rw [hd, hd]
    exact slot_exact f N ch hc n C p

section ChartEvaluation
local notation "AlgC" C:arg => etaleAlgebra f (Chart.U C)
open scoped TensorProduct Pointwise
open Crystalline

local notation "R₀" => A ⧸ G.I
local notation "Pol" C:arg => MvPolynomial (Fin (0+1) × Chart.V C) R₀

/-- A polynomial representative in the first nontrivial factorial quotient. -/
private def chartRep (C : Chart f) (x : completedPD f C 0) (z : Pol C) : Prop :=
  let P := (chartPresentation f C 0).pdEnvelope
  let F := pdSystem P.object.dividedPowers
  (show F.limit from x).val 1 = Ideal.Quotient.mk _ (P.algebraMap.toRingHom z)

private theorem residue_polynomial {R : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {r : R →+* B} {J : Ideal B} {hJ : R.ideal.map r ≤ J} (P : DividedPowerEnvelope R r J hJ)
    (x : (pdSystem P.object.dividedPowers).limit) :
    ∃ z, x.val 1 = Ideal.Quotient.mk _ (P.algebraMap.toRingHom z) := by
  let F := pdSystem P.object.dividedPowers
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val 1)
  obtain ⟨-, π, hπ, -, -, hker, -⟩ := dividedPowerEnvelope_factorization _ _ _ _ P
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (π y)
  refine ⟨z, hy.symm.trans (Ideal.Quotient.eq.mpr ?_)⟩
  have h : F.level 1 = P.object.ideal := by
    change (Nat.factorial 1 : P.object) • P.object.dividedPowers.pdFiltration 1 = _
    rw [P.object.dividedPowers.pdFiltration_one, Nat.factorial_one, Nat.cast_one, one_smul]
  rw [h.trans hker.symm, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact hz.symm.trans (RingHom.congr_fun hπ z).symm

private theorem chartRep_exists (C : Chart f) (x : completedPD f C 0) :
    ∃ z, chartRep f C x z := residue_polynomial ((chartPresentation f C 0).pdEnvelope) x

private def chartPolyEval (C : Chart f) : Pol C →+* C.U.left.unop :=
  MvPolynomial.eval₂Hom (chartScalars f C.U) (fun i => i.2.val)

private def chartRename {C D : Chart f} (g : C ⟶ D) : Pol C →ₐ[R₀] Pol D :=
  MvPolynomial.rename (fun i => (i.1, restrictVars f g i.2))

private theorem chartRep_map {C D : Chart f} (g : C ⟶ D) {x : completedPD f C 0}
    {z : Pol C} (h : chartRep f C x z) :
    chartRep f D (pdSubstitution f (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)) x) (chartRename f g z) := by
  let P := (chartPresentation f C 0).pdEnvelope
  let Q := (chartPresentation f D 0).pdEnvelope
  let F := pdSystem P.object.dividedPowers
  let H := pdSystem Q.object.dividedPowers

  let s := chartSubst f g (𝟙 ⦋0⦌)
  have hk := s.pdMap_comp_algebraMap
  rw [show s.reducedHom = (MvPolynomial.rename (R := R₀)
    (Chart.substitute g (𝟙 ⦋0⦌))).toRingHom from chartSubst_reduced f g _] at hk
  change Ideal.quotientMap (H.level 1) _ (pd_le s.pdMap_isDPMorphism 1) ((show F.limit from x).val 1) =
    Ideal.Quotient.mk _ (Q.algebraMap.toRingHom _)
  unfold chartRep at h
  rw [h, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hk z)

private theorem chartPolyEval_map {C D : Chart f} (g : C ⟶ D) (z : Pol C) :
    chartPolyEval f D (chartRename f g z) = g.base.left.unop (chartPolyEval f C z) := by
  let r : C.U.left.unop →+* D.U.left.unop := g.base.left.unop.hom
  suffices h : (chartPolyEval f D).comp (chartRename f g).toRingHom = r.comp (chartPolyEval f C) from
    RingHom.congr_fun h z
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [chartPolyEval, chartRename, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]

    exact (RingHom.congr_fun (chartScalars_comp f g.base) x).symm
  · intro i
    simp only [chartPolyEval, chartRename, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
    rfl

private theorem word_linear_ext {B M T ι : Type u} [CommRing B] [AddCommGroup M] [Module B M]
    [AddCommGroup T] [Module B T] (p : ℕ)
    (a b : M ⊗[B] (⋀[B]^p (ι →₀ B)) →ₗ[B] T)
    (h : ∀ (x : M) (v : Fin p → ι),
      a (x ⊗ₜ[B] exteriorPower.ιMulti B p (fun i => Finsupp.single (v i) 1)) =
      b (x ⊗ₜ[B] exteriorPower.ιMulti B p (fun i => Finsupp.single (v i) 1))) : a = b := by
  have hs : Submodule.span B (Set.range fun i : ι => Finsupp.single i (1 : B)) = ⊤ := by
    rw [← Set.image_univ, ← Finsupp.supported_eq_span_single, Finsupp.supported_univ]
  apply TensorProduct.ext'
  intro x y
  let t := TensorProduct.mk B M (⋀[B]^p (ι →₀ B)) x
  suffices a.comp t = b.comp t from LinearMap.congr_fun this y
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (exteriorPower.ιMulti_span_of_span B p _ hs)]
  rintro ⟨_, w, hw, rfl⟩
  choose v hv using fun i => hw (Set.mem_range_self (f := w) i)
  change a (x ⊗ₜ[B] exteriorPower.ιMulti B p w) = b (x ⊗ₜ[B] exteriorPower.ιMulti B p w)
  rw [← funext hv]
  exact h x v

private def chartWord (hc : G.IsICrystalline) (C : Chart f) (x : completedPD f C 0)
    (p : ℕ) (v : Fin p → C.V) : (((chartSlot f N ch hc).forms 0).X p).obj C := by
  cases p with
  | zero => exact x
  | succ p => exact x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ (p+1) (fun i => Finsupp.single (v i) (1 : R₀))

private theorem chartWord_ext (hc : G.IsICrystalline) (C : Chart f) (p : ℕ)
    {T : ModuleCat.{u} R₀} (a b : (((chartSlot f N ch hc).forms 0).X p).obj C ⟶ T)
    (h : ∀ x v, a (chartWord f N ch hc C x p v) = b (chartWord f N ch hc C x p v)) : a = b := by
  apply ModuleCat.hom_ext
  cases p with
  | zero => exact LinearMap.ext fun x => h x Fin.elim0
  | succ p =>
    exact word_linear_ext (B := R₀) (M := completedPD f C 0) (ι := C.V) (T := T)
      (p+1) a.hom b.hom h

private theorem chartWord_map (hc : G.IsICrystalline) {C D : Chart f} (g : C ⟶ D)
    (x : completedPD f C 0) (p : ℕ) (v : Fin p → C.V) :
    (((chartSlot f N ch hc).forms 0).X p).map g (chartWord f N ch hc C x p v) =
      chartWord f N ch hc D (pdSubstitution f (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)) x) p
        (restrictVars f g ∘ v) := by
  cases p with
  | zero => rfl
  | succ p =>
    let t := pdSubstitution f (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌))
    change TensorProduct.map t.hom (exteriorPower.map (p+1) (Finsupp.lmapDomain R₀ R₀ (restrictVars f g)))
      (x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ (p+1) (fun i => Finsupp.single (v i) (1 : R₀))) = _
    rw [TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti]
    have hw : (Finsupp.lmapDomain R₀ R₀ (restrictVars f g)) ∘
        (fun i => Finsupp.single (v i) (1 : R₀)) =
        (fun i => Finsupp.single (restrictVars f g (v i)) (1 : R₀)) := by
      funext i
      rw [Function.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hw]
    rfl

open ADIV.PrimeComparison.CrystallineTower.Finite KaehlerDifferential
local notation "Ω₁" C:arg => KaehlerDifferential R₀ (AlgC C)
local notation "d₀" C:arg => KaehlerDifferential.D R₀ (AlgC C)

private def pullForms : CochainComplex (Chart f ⥤ ModuleCat.{u} R₀) ℕ :=
  (((Functor.whiskeringLeft _ _ _).obj (Chart.toAffineEtale f)).mapHomologicalComplex upN).obj
    (chartFormsNat f)

private def ordinaryWord (C : Chart f) (z : Pol C) (p : ℕ) (v : Fin p → C.V) :
    ((pullForms f).X p).obj C :=
  (show AlgC C from chartPolyEval f C z) • exteriorPower.ιMulti (AlgC C) p (fun k => (d₀ C) (v k).val)

private theorem ordinaryWord_map {C D : Chart f} (g : C ⟶ D) (z : Pol C) (p : ℕ)
    (v : Fin p → C.V) :
    ((pullForms f).X p).map g (ordinaryWord f C z p v) =
      ordinaryWord f D (chartRename f g z) p (restrictVars f g ∘ v) := by

  let x : Fin (p+1) → AlgC C := Fin.cons (chartPolyEval f C z) (fun k => (v k).val)
  have h := formsMap_wedge (etaleAlgebraMap f g.base).hom x
  simp only [wedge, Function.comp_apply, x] at h
  unfold ordinaryWord
  rw [chartPolyEval_map]
  exact h

section
private theorem chart_residue (C : Chart f) :
    ∃ ε : completedPD f C 0 →ₐ[R₀] (AlgC C),
      (∀ x z, chartRep f C x z → ε x = chartPolyEval f C z) ∧
      (∀ x, (d₀ C) (ε x) = ∑ i : C.V, ε (chartDeriv f C 0 i x) • (d₀ C) i.val) ∧
      RingHom.ker ε = completedPDIdeal ((chartPresentation f C 0).pdEnvelope).object.dividedPowers ∧
      ∃ s : (AlgC C) →ₐ[R₀] completedPD f C 0, ∀ b, ε (s b) = b := by
  let π : Pol C →ₐ[R₀] (AlgC C) := MvPolynomial.aeval fun i => i.2.val
  have hπ : Function.Surjective π := by
    intro b
    obtain ⟨z,hz⟩ := C.generates b
    exact ⟨MvPolynomial.rename (fun v : C.V => (0,v)) z,
      (MvPolynomial.eval₂Hom_rename _ _ _ _).trans hz⟩
  let d := KaehlerDifferential.D R₀ (AlgC C)
  have hr (r : R₀) : d (algebraMap R₀ (AlgC C) r) = 0 :=
    d.map_algebraMap r
  obtain ⟨ε,ha,he,hk,hd⟩ := PDCoordinate.residue π ((chartPresentation f C 0).pdEnvelope) hπ (Ω₁ C)
    d.toLinearMap.toAddMonoidHom d.leibniz hr
  let t : completedPD f C 0 →ₐ[R₀] (AlgC C) := { ε with commutes' := ha }
  refine ⟨t,he,?_,hk,?_⟩
  · intro x
    refine (hd x).trans ?_
    let : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    apply Finset.sum_congr rfl
    intro i _
    erw [show (default : Fin (0+1)) = 0 from Subsingleton.elim _ _, MvPolynomial.aeval_X]
    rfl
  · have : Algebra.Smooth R₀ (AlgC C) :=
      etaleAlgebra_smooth f C.U
    obtain ⟨s,hs,hs'⟩ := PDCoordinate.smooth_section π ((chartPresentation f C 0).pdEnvelope) hπ
    refine ⟨{ s with commutes' := hs }, fun b => ?_⟩
    obtain ⟨z,rfl⟩ := hπ b
    exact he _ z (hs' z)

private def chartToForms (C : Chart f) (p : ℕ) :
    (⋀[(AlgC C)]^p (Ω₁ C)) →+ ((pullForms f).X p).obj C :=
  AddMonoidHom.id _

private def chartOrdinary (C : Chart f) (b : (AlgC C)) (p : ℕ) (v : Fin p → C.V) :
    ((pullForms f).X p).obj C :=
  chartToForms f C p (b • exteriorPower.ιMulti (AlgC C) p ((fun i : C.V => (d₀ C) i.val) ∘ v))

private theorem chart_eval_linear (hc : G.IsICrystalline) (C : Chart f)
    (p : ℕ) :
    ∀ t : completedPD f C 0 →ₗ[R₀] (AlgC C),
    ∃ u : (((chartSlot f N ch hc).forms 0).X p).obj C ⟶ ((pullForms f).X p).obj C,
      ∀ x v, u (chartWord f N ch hc C x p v) = chartOrdinary f C (t x) p v := by
  intro t
  let b := chartToForms f C p
  have hb (r : R₀) (w) : b (algebraMap R₀ (AlgC C) r • w) = r • b w := by
    exact algebraMap_smul (AlgC C) r w
  obtain ⟨u,hu⟩ := SlotKoszul.substitution t (fun i : C.V => (d₀ C) i.val) p b hb
  cases p with
  | zero =>
    refine ⟨ModuleCat.ofHom (Y := ((pullForms f).X 0).obj C) (u.comp ((TensorProduct.mk R₀ (completedPD f C 0)
      (⋀[R₀]^0 (C.V →₀ R₀))).flip (exteriorPower.ιMulti R₀ 0 Fin.elim0))), fun x v => ?_⟩
    have he : Fin.elim0 = (fun k => Finsupp.single (v k) (1 : R₀)) := funext fun k => k.elim0
    exact (congrArg (fun w => u (x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ 0 w)) he).trans (hu x v)
  | succ p => exact ⟨ModuleCat.ofHom (Y := ((pullForms f).X (p+1)).obj C) u, hu⟩

private theorem chart_word_step (hc : G.IsICrystalline) (C : Chart f)
    (p : ℕ) (x : completedPD f C 0) (v : Fin p → C.V) :
    (((chartSlot f N ch hc).forms 0).d p (p+1)).app C (chartWord f N ch hc C x p v) =
      ∑ i : C.V, chartWord f N ch hc C (chartDeriv f C 0 i x) (p+1) (Fin.cons i v) := by
  rw [SlotDifferential.forms_d]
  have he (i : C.V) : Fin.cons (Finsupp.single i (1 : R₀))
      (fun k => Finsupp.single (v k) (1 : R₀)) =
      fun k => Finsupp.single (Fin.cons (α := fun _ => ↥C.V) i v k) (1 : R₀) := by
    funext k
    cases k using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  have h := slotD_apply (chartDeriv f C 0) p x
    (exteriorPower.ιMulti R₀ p (fun k => Finsupp.single (v k) (1 : R₀)))
  simp only [exteriorPower.wedgeLeft_ιMulti, he] at h
  cases p with
  | zero =>
    have hz : (fun k => Finsupp.single (v k) (1 : R₀)) = Fin.elim0 := funext fun k => k.elim0
    rw [hz] at h
    exact h
  | succ p => exact h

private theorem chart_ordinary_step (C : Chart f) (p : ℕ)
    (b : (AlgC C)) (v : Fin p → C.V) (c : C.V → (AlgC C))
    (h : (d₀ C) b = ∑ i, c i • (d₀ C) i.val) :
    ((pullForms f).d p (p+1)).app C (chartOrdinary f C b p v) =
      ∑ i, chartOrdinary f C (c i) (p+1) (Fin.cons i v) := by
  let t : Fin (p+1) → (AlgC C) := Fin.cons b (fun k => (v k).val)

  have he := deRhamDifferential_smul_ιMulti_D (A := R₀) (B := AlgC C) p t
  simp only [t] at he
  have hu : ((pullForms f).d p (p+1)).app C (chartOrdinary f C b p v) =
      chartToForms f C (p+1) (exteriorPower.ιMulti (AlgC C) (p+1) (fun k => (d₀ C) (t k))) := by

    change ((deRhamComplex R₀ (AlgC C)).d p (p+1)) _ = _
    rw [deRhamComplex_d]
    exact he
  refine hu.trans ?_
  unfold t
  have he' : (fun k => (d₀ C) (Fin.cons (α := fun _ => ↥(AlgC C)) b (fun j => (v j).val) k)) =
      Fin.cons ((d₀ C) b) (fun k => (d₀ C) (v k).val) := by
    funext k
    cases k using Fin.cases
    · erw [Fin.cons_zero, Fin.cons_zero]
    · erw [Fin.cons_succ, Fin.cons_succ]
  rw [he', h, SlotKoszul.differential_word (fun i : C.V => (d₀ C) i.val) c, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : Fin.cons ((d₀ C) i.val) (fun k => (d₀ C) (v k).val) =
      (fun k => (d₀ C) (Fin.cons (α := fun _ => ↥C.V) i v k).val) := by
    funext k
    cases k using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  rw [hi]
  rfl

private theorem evaluation_exists (hc : G.IsICrystalline) (C : Chart f) :
    let F := ((evaluation (Chart f) (ModuleCat.{u} R₀)).obj C).mapHomologicalComplex upN
    ∀ t : completedPD f C 0 →ₐ[R₀] (AlgC C),
    (∀ x, (d₀ C) (t x) = ∑ i : C.V, t (chartDeriv f C 0 i x) • (d₀ C) i.val) →
    ∃ a : F.obj ((chartSlot f N ch hc).forms 0) ⟶ F.obj (pullForms f),
      ∀ p x v, a.f p (chartWord f N ch hc C x p v) = chartOrdinary f C (t x) p v := by
  intro F t ht
  choose u hu using fun p => chart_eval_linear f N ch hc C p t.toLinearMap
  refine ⟨{ f := u, comm' := ?_ }, hu⟩
  intro p q hpq
  obtain rfl : p+1 = q := hpq
  apply chartWord_ext f N ch hc C p
  intro x v
  symm
  change u (p+1) ((((chartSlot f N ch hc).forms 0).d p (p+1)).app C
    (chartWord f N ch hc C x p v)) = ((pullForms f).d p (p+1)).app C (u p (chartWord f N ch hc C x p v))
  rw [chart_word_step, map_sum, hu, AlgHom.toLinearMap_apply, chart_ordinary_step f C p _ _ _ (ht x)]
  exact Finset.sum_congr rfl fun i _ => hu _ _ _

private def chartY (C : Chart f) (j : C.V) : completedPD f C 0 :=
  (pdSystem ((chartPresentation f C 0).pdEnvelope).object.dividedPowers).of (envelopeCoord (A := botDPRing R₀)
    (ι := Fin (0+1) × C.V) ((chartPresentation f C 0).pdEnvelope) (0,j))

private theorem chartY_delta (C : Chart f) (i j : C.V) :
    chartDeriv f C 0 i (chartY f C j) = if i = j then 1 else 0 := by
  let E := (chartPresentation f C 0).pdEnvelope
  let F := pdSystem E.object.dividedPowers
  let y := envelopeCoord (A := botDPRing R₀) (ι := Fin (0+1) × C.V) E (0,j)
  have h : chartDeriv f C 0 i (chartY f C j) =
      F.of (envelopeDelta (A := botDPRing R₀) (ι := Fin (0+1) × C.V) E (0,i) y) :=
    Subtype.ext (funext fun n => PDCoordinate.deriv_val (A := botDPRing R₀)
      (ι := Fin (0+1) × C.V) E (0,i) (F.of y) n y rfl)
  rw [h]
  have he := envelopeDelta_coord (A := botDPRing R₀) (ι := Fin (0+1) × C.V) E (0,i) (0,j)
  unfold y
  rw [he]
  by_cases h : i = j
  · rw [ite_eq_left (by rw [h]), ite_eq_left h, map_one]; rfl
  · rw [ite_eq_right (by simpa using h), ite_eq_right h, map_zero]; rfl

private theorem chart_paths (C : Chart f)
    (U : completedPD f C 0 →ₐ[R₀] completedPD f C 0)
    (hk : ∀ x ∈ completedPDIdeal ((chartPresentation f C 0).pdEnvelope).object.dividedPowers, U x = 0)
    (hm : ∀ x, U x - x ∈ completedPDIdeal ((chartPresentation f C 0).pdEnvelope).object.dividedPowers) :
    letI : DecidableEq C.V := fun _ _ => Classical.propDecidable _
    let D := chartDeriv f C 0
    let Y := chartY f C
    let z := fun (S : Finset C.V) j => if j ∈ S then U (Y j) else Y j
    ∃ T : Finset C.V → completedPD f C 0 → completedPD f C 0, (∀ x, T ∅ x = x) ∧
      (∀ x, T Finset.univ x = U x) ∧
      ∀ S i, i ∉ S → ∃ I : completedPD f C 0 →ₗ[R₀] completedPD f C 0,
        (∀ x, I (D i x) = T (insert i S) x - T S x) ∧
        ∀ x k, D k (I x) = (∑ j, I (D j x) * D k (z S j)) +
          T (insert i S) x * D k (z (insert i S) i - z S i) := by
  let : DecidableEq C.V := fun _ _ => Classical.propDecidable _
  let : DecidableEq (Fin (0+1) × C.V) := fun _ _ => Classical.propDecidable _
  let : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
  intro D Y z
  let j (i : C.V) : Fin (0+1) × C.V := (0,i)
  let m (S : Finset C.V) := S.image j
  have hmem (i : C.V) (S : Finset C.V) : j i ∈ m S ↔ i ∈ S := by
    simp [m,j]
  have hu : m Finset.univ = Finset.univ := by
    ext ⟨k,i⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact (hmem i _).trans (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
  obtain ⟨T,he,ha,hI⟩ := PDCoordinate.paths (A := botDPRing R₀) (ι := Fin (0+1) × C.V)
    ((chartPresentation f C 0).pdEnvelope) U.toRingHom (fun a => U.commutes a) hk hm
  refine ⟨fun S => T (m S), fun x => ?_, fun x => ?_, fun S i hi => ?_⟩
  · dsimp only; rw [show m ∅ = ∅ from Finset.image_empty j]; exact he x
  · dsimp only; rw [hu]; exact ha x
  obtain ⟨I,hl,h',hg⟩ := hI (m S) (j i) (mt (hmem _ _).mp hi)
  have hin : m (insert i S) = insert (j i) (m S) := Finset.image_insert _ _ _
  refine ⟨{ I with map_smul' := hl }, fun x => ?_, fun x k => ?_⟩
  · dsimp only; rw [hin]; exact h' x
  have h := hg x (j k)
  rw [Fintype.sum_prod_type, Fintype.sum_unique, show (default : Fin (0+1)) = 0 from
    Subsingleton.elim _ _, ← hin] at h
  have hj (i : C.V) (S) : ((0 : Fin (0+1)),i) ∈ m S ↔ i ∈ S := hmem i S
  simp only [hj, hmem] at h
  exact h

private theorem chart_equiv (hc : G.IsICrystalline) (C : Chart f) (p : ℕ) :
    ∃ t : (((chartSlot f N ch hc).forms 0).X p).obj C ≃ₗ[R₀]
        (⋀[completedPD f C 0]^p (C.V →₀ completedPD f C 0)),
      ∀ x w, t (chartWord f N ch hc C x p w) = x • exteriorPower.ιMulti (completedPD f C 0) p
        (fun k => Finsupp.single (w k) 1) := by
  obtain ⟨t,ht⟩ := SlotKoszul.forms_equiv R₀ (completedPD f C 0) C.V p
  cases p with
  | succ p => exact ⟨t,ht⟩
  | zero =>
    let c := SlotKoszul.emptyEquiv R₀ (completedPD f C 0) C.V
    refine ⟨c.symm.trans t, fun x w => ?_⟩
    refine (congrArg t (c.symm_apply_eq.mpr ?_)).trans (ht x w)
    have he : (fun k => Finsupp.single (w k) (1 : R₀)) = Fin.elim0 := funext fun k => k.elim0
    rw [he]
    exact (SlotKoszul.empty_apply x).symm

private theorem chart_leibniz (C : Chart f) (i : C.V) (x y : completedPD f C 0) :
    chartDeriv f C 0 i (x*y) = x * chartDeriv f C 0 i y + y * chartDeriv f C 0 i x :=
  PDCoordinate.deriv_mul (A := botDPRing R₀) (ι := Fin (0+1) × C.V) ((chartPresentation f C 0).pdEnvelope) (0,i) x y

private theorem chart_lift (hc : G.IsICrystalline) (C : Chart f) (p : ℕ) :
    ∀ (ε : completedPD f C 0 →ₐ[R₀] (AlgC C)) (s : (AlgC C) →ₐ[R₀] completedPD f C 0),
    (∀ b, ε (s b) = b) →
    (∀ x, (d₀ C) (ε x) = ∑ i : C.V, ε (chartDeriv f C 0 i x) • (d₀ C) i.val) →
    ∀ t : (((chartSlot f N ch hc).forms 0).X p).obj C ≃ₗ[R₀]
        (⋀[completedPD f C 0]^p (C.V →₀ completedPD f C 0)),
    (∀ x w, t (chartWord f N ch hc C x p w) = x • exteriorPower.ιMulti (completedPD f C 0) p
        (fun k => Finsupp.single (w k) 1)) →
    ∀ a : (((chartSlot f N ch hc).forms 0).X p).obj C ⟶ ((pullForms f).X p).obj C,
    (∀ x v, a (chartWord f N ch hc C x p v) = chartOrdinary f C (ε x) p v) →
    ∃ b : ((pullForms f).X p).obj C →ₗ[R₀] (⋀[completedPD f C 0]^p (C.V →₀ completedPD f C 0)),
      (∀ x, a (t.symm (b x)) = x) ∧
      ∀ x w, b (a (chartWord f N ch hc C x p w)) =
        s (ε x) • exteriorPower.ιMulti (completedPD f C 0) p
          (fun j => SlotKoszul.grad (chartDeriv f C 0) (s (w j).val)) := by
  intro ε s hs hd t ht a ha

  have he : Function.Bijective (chartToForms f C p) := Function.bijective_id
  have hr (r : R₀) w : chartToForms f C p (algebraMap R₀ (AlgC C) r • w) =
      r • chartToForms f C p w := by
    exact algebraMap_smul (AlgC C) r w
  have hS (a : R₀) : ∃ r : R₀, algebraMap R₀ (AlgC C) a =
      algebraMap R₀ (AlgC C) r :=
    ⟨a,rfl⟩
  have h (x w) : t.symm (x • exteriorPower.ιMulti (completedPD f C 0) p
      (fun k => Finsupp.single (w k) 1)) = chartWord f N ch hc C x p w := t.symm_apply_eq.mpr (ht _ _).symm
  have hword (x : completedPD f C 0) (w : Fin p → C.V) :
      (a.hom.comp t.symm.toLinearMap) (x • exteriorPower.ιMulti (completedPD f C 0) p
        (fun k => Finsupp.single (w k) 1)) =
      chartToForms f C p (ε x • exteriorPower.ιMulti (AlgC C) p
        (fun k => KaehlerDifferential.D R₀ (AlgC C) (w k).val)) := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h]
    exact ha x w
  obtain ⟨b,hb,hb'⟩ := SlotKoszul.graded_section (chartDeriv f C 0) ε s hS
    (chart_leibniz f C) (fun i : C.V => i.val) hs hd p (chartToForms f C p) he hr
    (a.hom.comp t.symm.toLinearMap) hword
  exact ⟨b,hb,fun x w => (congrArg (fun y => b (a y)) (h x w).symm).trans (hb' _ _)⟩
end

/-- On one smooth affine chart, evaluation of a PD coefficient modulo the
divided power ideal and substitution of the exact differentials of the chosen
generators induce a quasi-isomorphism onto ordinary differential forms.
There are no chart transitions, cosimplicial maps or resolutions in this assertion. -/
private theorem pd_presentation_quasi (hc : G.IsICrystalline) (C : Chart f) :
    let F := ((evaluation (Chart f) (ModuleCat.{u} R₀)).obj C).mapHomologicalComplex upN
    ∃ a : F.obj ((chartSlot f N ch hc).forms 0) ⟶ F.obj (pullForms f),
      QuasiIso a ∧ ∀ (p : ℕ) (x : completedPD f C 0) (z : Pol C), chartRep f C x z →
        ∀ v : Fin p → C.V, a.f p (chartWord f N ch hc C x p v) = ordinaryWord f C z p v := by
  intro F
  obtain ⟨ε,hε,hd,hk,s,hs⟩ := chart_residue f C
  obtain ⟨a,ha⟩ := evaluation_exists f N ch hc C ε hd
  refine ⟨a, ?_, fun p x z hx v => ?_⟩
  · choose t ht using chart_equiv f N ch hc C
    choose b hb hw using fun p => chart_lift f N ch hc C p ε s hs hd (t p) (ht p) (a.f p) (ha p)
    let U := s.comp ε
    have hy (j : C.V) : ε (chartY f C j) = j.val :=
      (hε (chartY f C j) (MvPolynomial.X (0,j)) rfl).trans
        (MvPolynomial.eval₂Hom_X' (chartScalars f C.U) (fun i : Fin (0+1) × C.V => i.2.val) (0,j))
    have h0 (x) (hx : x ∈ completedPDIdeal ((chartPresentation f C 0).pdEnvelope).object.dividedPowers) :
        U x = 0 := by
      rw [← hk] at hx
      change ε x = 0 at hx
      rw [show U x = s (ε x) from rfl, hx, map_zero]
    have h1 (x) : U x - x ∈ completedPDIdeal ((chartPresentation f C 0).pdEnvelope).object.dividedPowers := by
      rw [← hk]
      change ε (s (ε x) - x) = 0
      rw [map_sub, hs, sub_self]
    refine SlotKoszul.path_quasi a t b (chartDeriv f C 0) (chart_leibniz f C)
      (fun p x => chartWord f N ch hc C x p) ht (chart_word_step f N ch hc C)
      (chartY f C) U (fun i j => by
        rw [chartY_delta]
        by_cases h : i = j <;> simp only [h, ite_true, ite_false]) hb ?_ (chart_paths f C U h0 h1)
    intro p x w
    refine (hw p x w).trans ?_
    have he : U ∘ chartY f C = fun j : C.V => s j.val :=
      funext fun j => congrArg s (hy j)
    rw [← Function.comp_assoc U (chartY f C), he]
    rfl
  · rw [ha, hε x z hx]
    rfl

/-- The evaluation formula on pure wedges makes the chartwise comparison
natural, including for refinements identifying generators. -/
private theorem pd_chart_augmentation (hc : G.IsICrystalline) :
    ∃ a : (chartSlot f N ch hc).forms 0 ⟶ pullForms f, QuasiIso a := by
  choose a ha he using pd_presentation_quasi f N ch hc
  let K := (chartSlot f N ch hc).forms 0
  let α (p : ℕ) : K.X p ⟶ (pullForms f).X p :=
    { app := fun C => (a C).f p
      naturality := fun {C D} g => by
        apply chartWord_ext f N ch hc C p
        intro x v
        obtain ⟨z, hz⟩ := chartRep_exists f C x
        change (a D).f p ((K.X p).map g (chartWord f N ch hc C x p v)) =
          ((pullForms f).X p).map g ((a C).f p (chartWord f N ch hc C x p v))
        erw [chartWord_map, he D p _ _ (chartRep_map f g hz), he C p _ _ hz, ordinaryWord_map] }
  let t : K ⟶ pullForms f :=
    { f := α
      comm' := fun p q _ => NatTrans.ext (funext fun C => (a C).comm p q) }

  exact ⟨t, (quasiIso_iff_evaluation _).mpr ha⟩
end ChartEvaluation

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. A zigzag in complexes
of diagrams from alternating completed PD cochains to differential forms. -/
public theorem alternatingComparison (hc : G.IsICrystalline) :
    let Y := (alternatingCofaceMapComplex _).obj (Functor.curry.obj (pdDiagram f N ch hc)).flip
    let F := (((Functor.whiskeringLeft _ _ _).obj (Chart.toAffineEtale f)).mapHomologicalComplex
      upN).obj (chartFormsNat f)
    ∃ (K T : CochainComplex (Chart f ⥤ ModuleCat.{u} (A ⧸ G.I)) ℕ)
      (a : K ⟶ F) (b : K ⟶ T) (c : Y ⟶ T), QuasiIso a ∧ QuasiIso b ∧ QuasiIso c := by
  intro Y F
  let D := chartSlot f N ch hc
  have hq (n : ℕ) : QuasiIso (D.unit n) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mpr (pd_slot_poincare f N ch hc n)
  obtain ⟨a,ha⟩ := pd_chart_augmentation f N ch hc
  obtain ⟨b,hb,-⟩ := D.forms_edge
  obtain ⟨c,hc',-⟩ := D.coface_edge hq
  exact ⟨_,_,a,b,c,ha,hb,hc'⟩

end Masullo.PartII.Chapter2.Basis
