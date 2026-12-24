module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibreExact_Cuts
public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Cohomology of the integral cut complex after arbitrary extension of scalars. -/
noncomputable section
namespace Masullo.ADIII.HTCuts
open CategoryTheory Limits
open scoped ChangeOfRings TensorProduct

variable {l n : ℕ} {A B : Type} [CommRing A] [CommRing B]
local notation "W" k => Fin (k) → Letter l

private theorem cut_map {D : Type} [AddCommGroup D] (f : (W n) → A) (u : A →+ D) :
    cut (u ∘ f) = u ∘ cut f := by
  induction n with
  | zero => simp [cut_zero_degree, Function.comp_def]; rfl
  | succ n ih =>
    funext w
    induction w using Fin.consCases with
    | cons x w =>
      induction w using Fin.consCases with
      | cons y w =>
        simp only [Function.comp_apply, cut_cons, map_sub]
        have h := congrFun (ih (fun v => f (Fin.cons x v))) (Fin.cons y w)
        simp only [Function.comp_def] at h
        rw [h]

private theorem cut_add (f g : (W n) → B) : cut (f+g) = cut f + cut g := by
  induction n with
  | zero => simp [cut_zero_degree]
  | succ n ih =>
    funext w
    induction w using Fin.consCases with
    | cons x w =>
      induction w using Fin.consCases with
      | cons y w =>
        rw [cut_cons, Pi.add_apply (cut f) (cut g), cut_cons, cut_cons, Pi.add_apply]
        have h := congrFun (ih (fun v => f (Fin.cons x v)) (fun v => g (Fin.cons x v)))
          (Fin.cons y w)
        simp only [Pi.add_def] at h
        simp only [Pi.add_apply, h]
        abel

variable (j : A →+* B) (N : CochainComplex (ModuleCat.{0} A) ℕ)
local notation "K" => (HomologicalComplex.extend N ComplexShape.embeddingUpNat)
local notation "L" => (Functor.obj (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (j)) (ComplexShape.up ℤ)) K)

private def liftBasis (v : ∀ n, Module.Basis (W n) A (N.X n)) (n : ℕ) :
    Module.Basis (W n) B ((L).X (n : ℤ)) :=
  letI := j.toAlgebra
  ((v n).map (N.extendXIso ComplexShape.embeddingUpNat
    (ComplexShape.embeddingUpNat_f n)).toLinearEquiv.symm).baseChange B

private theorem liftBasis_apply (v : ∀ n, Module.Basis (W n) A (N.X n)) (n : ℕ) (w : W n) :
    liftBasis j N v n w = (1 : B) ⊗ₜ[A,j]
      (N.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv (v n w) := by
  let := j.toAlgebra
  erw [liftBasis, Module.Basis.baseChange_apply, Module.Basis.map_apply]

private theorem liftBasis_d (v : ∀ n, Module.Basis (W n) A (N.X n))
    (hv : ∀ n (x : N.X n) w, (v (n+1)).repr (N.d n (n+1) x) w = -cut ((v n).repr x) w)
    (n : ℕ) (x : (L).X (n : ℤ)) (w : W (n+1)) :
    (liftBasis j N v (n+1)).repr ((L).d (n : ℤ) ((n+1 : ℕ) : ℤ) x) w =
      -cut ((liftBasis j N v n).repr x) w := by
  let := j.toAlgebra
  let e := fun k => N.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f k)
  have he (k : ℕ) (s : B) (y : (K).X (k : ℤ)) (u : W k) :
      (liftBasis j N v k).repr (s ⊗ₜ[A,j] y) u = (v k).repr ((e k).hom y) u • s := by
    erw [liftBasis, Module.Basis.baseChange_repr_tmul, Module.Basis.map_repr]
    rfl
  induction x using TensorProduct.inductionOn with
  | tmul s y =>
    let r : A →+ B := { toFun := fun a => a • s
                        map_zero' := zero_smul _ _
                        map_add' := fun a b => add_smul a b s }
    have hx : ⇑((liftBasis j N v n).repr (s ⊗ₜ[A,j] y)) =
        r ∘ ((v n).repr ((e n).hom y)) := funext (he n s y)
    erw [ModuleCat.ExtendScalars.map_tmul, he, hx, cut_map]
    rw [HomologicalComplex.extend_d_eq _ _ (ComplexShape.embeddingUpNat_f n)
      (ComplexShape.embeddingUpNat_f (n+1))]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, Iso.inv_hom_id_apply, hv]
    exact map_neg r _
  | add x y hx hy =>
    erw [map_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.coe_add, cut_add, Pi.add_apply, neg_add]

section
variable (C : CochainComplex (ModuleCat.{0} B) ℤ)
  (b : ∀ n, Module.Basis (Fin n → Letter l) B (C.X (n : ℤ)))

private theorem boundary_ordered
    (hz : IsZero (C.X (-1)))
    (hd : ∀ n : ℕ, ∀ (x : C.X (n : ℤ)) w, (b (n+1)).repr (C.d (n : ℤ) ((n+1 : ℕ) : ℤ) x) w =
      -cut ((b n).repr x) w)
    (n : ℕ) (z : C.cycles (n : ℤ)) (he : C.homologyπ (n : ℤ) z = 0)
    (h : ∀ w, (b n).repr (C.iCycles (n : ℤ) z) w ≠ 0 → ordered w) :
    C.iCycles (n : ℤ) z = 0 := by
  have hem := (CochainComplex.KFlat.homologyπ_eq_zero_iff C _ z).mp he
  cases n with
  | zero =>
    rw [show ((0 : ℕ) : ℤ) - 1 = -1 by rfl, hz.eq_of_src (C.d _ _) 0] at hem
    obtain ⟨_,hy⟩ := hem
    exact hy.symm
  | succ n =>
    rw [show ((n+1 : ℕ) : ℤ) - 1 = n by omega] at hem
    obtain ⟨y,hy⟩ := hem
    have ha : cut ((b n).repr y) = 0 := by
      apply boundary_zero
      intro w hw
      apply h
      rw [← hy, hd]
      exact neg_ne_zero.mpr hw
    apply (b _).repr.injective
    ext w
    rw [← hy, hd, ha, Pi.zero_apply, neg_zero, map_zero, Finsupp.zero_apply]

private theorem classes_independent
    (hz : IsZero (C.X (-1)))
    (hd : ∀ n : ℕ, ∀ (x : C.X (n : ℤ)) w, (b (n+1)).repr (C.d (n : ℤ) ((n+1 : ℕ) : ℤ) x) w =
      -cut ((b n).repr x) w)
    (n : ℕ) (a : (Fin n ↪o Fin l) → C.cycles (n : ℤ))
    (ha : ∀ I, C.iCycles (n : ℤ) (a I) = b n (atom ∘ I)) :
    LinearIndependent B (fun I => C.homologyπ (n : ℤ) (a I)) := by
  classical
  have hi : LinearIndependent B (fun I : Fin n ↪o Fin l => b n (atom ∘ I)) := by
    refine (b n).linearIndependent.comp (fun I : Fin n ↪o Fin l => atom ∘ I) ?_
    intro I J h
    ext k
    exact congrArg Fin.val (atom_injective (congrFun h k))
  apply linearIndependent_iff'.mpr
  intro s g he I hI
  let z := ∑ J ∈ s, g J • a J
  have he' : C.homologyπ (n : ℤ) z = 0 := by simp only [z, map_sum, map_smul, he]
  have hi' : C.iCycles (n : ℤ) z = ∑ J ∈ s, g J • b n (atom ∘ J) := by
    simp only [z, map_sum, map_smul, ha]
  refine linearIndependent_iff'.mp hi s g (hi'.symm.trans
    (boundary_ordered C b hz hd n z he' ?_)) I hI
  intro w hw
  by_contra hn
  apply hw
  rw [hi', map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro J _
  have hne : atom ∘ (J : Fin n → Fin l) ≠ w := fun h => hn ((ordered_iff _).mpr ⟨J,h.symm⟩)
  simp [hne]

private theorem cycle_ordered
    (hd : ∀ n : ℕ, ∀ (x : C.X (n : ℤ)) w, (b (n+1)).repr (C.d (n : ℤ) ((n+1 : ℕ) : ℤ) x) w =
      -cut ((b n).repr x) w)
    (n : ℕ) (z : C.cycles (n : ℤ)) :
    ∃ y : C.cycles (n : ℤ), C.homologyπ (n : ℤ) y = C.homologyπ (n : ℤ) z ∧
      ∀ w, (b n).repr (C.iCycles (n : ℤ) y) w ≠ 0 → ordered w := by
  cases n with
  | zero =>
    refine ⟨z,rfl,fun w _ => ?_⟩
    exact (ordered_iff _).mpr ⟨OrderEmbedding.ofStrictMono Fin.elim0 (fun {i} => Fin.elim0 i), Subsingleton.elim ..⟩
  | succ n =>
    let i := ((n+1 : ℕ) : ℤ)
    let f := (b (n+1)).repr (C.iCycles i z)
    have h : cut f = 0 := by
      funext w
      have he := hd (n+1) (C.iCycles i z) w
      have h0 : C.d i ((n+2 : ℕ) : ℤ) (C.iCycles i z) = 0 :=
        ConcreteCategory.congr_hom (C.iCycles_d i _) z
      rw [h0, map_zero, Finsupp.zero_apply] at he
      exact neg_eq_zero.mp he.symm
    obtain ⟨g,hg⟩ := cycle_reduce f h
    let x := (b n).repr.symm g
    refine ⟨z + C.toCycles n i x,?_,?_⟩
    · rw [map_add, ← ModuleCat.comp_apply, C.toCycles_comp_homologyπ]
      exact add_zero _
    · intro w
      rw [map_add, ← ModuleCat.comp_apply, C.toCycles_i, map_add, Finsupp.add_apply,
        hd, ← sub_eq_add_neg, show (b n).repr x = g from LinearEquiv.apply_symm_apply _ _]
      exact hg w

private theorem classes_span
    (hd : ∀ n : ℕ, ∀ (x : C.X (n : ℤ)) w, (b (n+1)).repr (C.d (n : ℤ) ((n+1 : ℕ) : ℤ) x) w =
      -cut ((b n).repr x) w)
    (n : ℕ) (a : (Fin n ↪o Fin l) → C.cycles (n : ℤ))
    (ha : ∀ I, C.iCycles (n : ℤ) (a I) = b n (atom ∘ I)) :
    Submodule.span B (Set.range (fun I => C.homologyπ (n : ℤ) (a I))) = ⊤ := by
  classical
  apply top_unique
  intro t _
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ (n : ℤ))).mp inferInstance t
  obtain ⟨y,hy,hs⟩ := cycle_ordered C b hd n z
  let S := Submodule.span B (Set.range (fun I => C.homologyπ (n : ℤ) (a I)))
  let P := S.comap (C.homologyπ (n : ℤ)).hom
  rw [← hy]
  suffices h : C.iCycles (n : ℤ) y ∈ P.map (C.iCycles (n : ℤ)).hom by
    obtain ⟨x,hx,he⟩ := h
    have hxy := (ModuleCat.mono_iff_injective (C.iCycles (n : ℤ))).mp inferInstance he
    subst x
    exact hx
  rw [← (b n).linearCombination_repr (C.iCycles (n : ℤ) y), Finsupp.linearCombination_apply,
    Finsupp.sum]
  apply Submodule.sum_mem
  intro w hw
  obtain ⟨I,rfl⟩ := (ordered_iff _).mp (hs w (Finsupp.mem_support_iff.mp hw))
  exact Submodule.smul_mem _ _ ⟨a I, Submodule.subset_span (Set.mem_range_self I),ha I⟩
end

/-- Paper: Complete III.4.4.1.1, p. 338. The classes of increasing words
form a basis after any change of scalars on the integral cut complex. -/
public theorem classes_basis (v : ∀ n, Module.Basis (W n) A (N.X n))
    (hv : ∀ n (x : N.X n) w, (v (n+1)).repr (N.d n (n+1) x) w = -cut ((v n).repr x) w)
    (n : ℕ) (a : (Fin n ↪o Fin l) → (L).cycles (n : ℤ))
    (ha : ∀ I, (L).iCycles (n : ℤ) (a I) = (1 : B) ⊗ₜ[A,j]
      (N.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv
        (v n (atom ∘ I))) :
    LinearIndependent B (fun I => (L).homologyπ (n : ℤ) (a I)) ∧
    Submodule.span B (Set.range (fun I => (L).homologyπ (n : ℤ) (a I))) = ⊤ := by
  have hz : IsZero ((L).X (-1)) := (ModuleCat.extendScalars j).map_isZero
    (N.isZero_extend_X ComplexShape.embeddingUpNat (-1) (fun i => by
      simp only [ComplexShape.embeddingUpNat_f]
      omega))
  have h (I : Fin n ↪o Fin l) : (L).iCycles (n : ℤ) (a I) = liftBasis j N v n (atom ∘ I) :=
    (ha I).trans (liftBasis_apply j N v n _).symm
  exact ⟨classes_independent _ _ hz (liftBasis_d j N v hv) n a h,
    classes_span _ _ (liftBasis_d j N v hv) n a h⟩
end Masullo.ADIII.HTCuts
