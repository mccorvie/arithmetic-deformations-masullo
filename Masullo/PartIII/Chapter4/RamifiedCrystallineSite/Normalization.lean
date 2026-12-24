module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic

/-! Complete §III.4.2.3.4, p. 318. Normalization of cosimplicial modules and sheaves. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct Simplicial

section NormalizedComplexes

/-- Paper: Complete III.4.2.3.4, p. 318. Normalized submodule in degree `a` of a cosimplicial
`Λ`-module (all of `A⁰` in degree `0`; intersection of codegeneracy kernels in degree `a + 1`). -/
@[expose] def cosimplicialNormSubmodule.{v, u} {Λ : Type u} [CommRing Λ]
    (A : CosimplicialObject (ModuleCat.{v} Λ)) : (a : ℕ) → Submodule Λ (A.obj ⦋a⦌)
  | 0 => ⊤
  | a + 1 => ⨅ i : Fin (a + 1), LinearMap.ker (A.map (SimplexCategory.σ i)).hom

/-- Paper: Complete III.4.2.3.4, p. 318. Alternating coface sum on a cosimplicial `Λ`-module. -/
@[expose] def cosimplicialCofaceSum.{v, u} {Λ : Type u} [CommRing Λ]
    (A : CosimplicialObject (ModuleCat.{v} Λ)) (a : ℕ) : A.obj ⦋a⦌ →ₗ[Λ] A.obj ⦋a + 1⦌ :=
  ∑ i : Fin (a + 2), ((-1 : ℤ) ^ i.val) • (A.map (SimplexCategory.δ i)).hom

section NormHelpers

private theorem mem_cosimplicialNormSubmodule_succ.{v, u} {Λ : Type u} [CommRing Λ]
    (A : CosimplicialObject (ModuleCat.{v} Λ)) (a : ℕ) (x : A.obj ⦋a + 1⦌) :
    x ∈ cosimplicialNormSubmodule A (a + 1) ↔
      ∀ i : Fin (a + 1), (A.map (SimplexCategory.σ i)).hom x = 0 := by
  simp only [cosimplicialNormSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]

private theorem coface_codegeneracy_apply_eq_zero.{v, u} {Λ : Type u} [CommRing Λ]
    (A : CosimplicialObject (ModuleCat.{v} Λ)) (a : ℕ)
    (x : cosimplicialNormSubmodule A a) (i : Fin (a + 2)) (j : Fin (a + 1))
    (hself : i ≠ j.castSucc) (hsucc : i ≠ j.succ) :
    (A.map (SimplexCategory.σ j)).hom ((A.map (SimplexCategory.δ i)).hom x.val) = 0 := by
  cases a with
  | zero =>
    fin_cases j
    fin_cases i <;> contradiction
  | succ a =>
    have hx := (mem_cosimplicialNormSubmodule_succ A a x.val).1 x.property
    have hfactor : ∃ (k : Fin (a + 1)) (l : Fin (a + 2)),
        SimplexCategory.δ i ≫ SimplexCategory.σ j =
          SimplexCategory.σ k ≫ SimplexCategory.δ l := by
      by_cases h : i < j.castSucc
      · have hj : j ≠ 0 := by
          intro e
          simp only [e, Fin.lt_def, Fin.val_castSucc, Fin.val_zero] at h
          omega
        have hi : i.val < a + 2 := by
          simp only [Fin.lt_def, Fin.val_castSucc] at h
          exact h.trans j.isLt
        let k := j.pred hj
        let l := i.castLT hi
        have hle : l ≤ k.castSucc := by
          simp only [k, l, Fin.le_def, Fin.val_castLT, Fin.val_castSucc, Fin.val_pred]
          simp only [Fin.lt_def, Fin.val_castSucc] at h
          omega
        refine ⟨k, l, ?_⟩
        rw [← Fin.castSucc_castLT i hi, ← Fin.succ_pred j hj]
        exact SimplexCategory.δ_comp_σ_of_le hle
      · have hgt : j.succ < i := by
          simp only [Fin.lt_def, Fin.ne_iff_vne, Fin.val_castSucc, Fin.val_succ] at h hself hsucc ⊢
          omega
        exact ⟨_, _, SimplexCategory.δ_comp_σ_of_gt' hgt⟩
    obtain ⟨k, l, he⟩ := hfactor
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← A.map_comp, he, A.map_comp,
      ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero]

private theorem cosimplicialCofaceSum_mem.{v, u} {Λ : Type u} [CommRing Λ]
    (A : CosimplicialObject (ModuleCat.{v} Λ)) (a : ℕ)
    (x : cosimplicialNormSubmodule A a) :
    cosimplicialCofaceSum A a x.val ∈ cosimplicialNormSubmodule A (a + 1) := by
  apply (mem_cosimplicialNormSubmodule_succ A a _).2
  intro j
  simp only [cosimplicialCofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  let term (i : Fin (a + 2)) :=
    (-1 : ℤ) ^ i.val • (A.map (SimplexCategory.σ j)).hom
      ((A.map (SimplexCategory.δ i)).hom x.val)
  show (∑ i, term i) = 0
  rw [← Finset.sum_subset (s₁ := {j.castSucc, j.succ}) (Finset.subset_univ _),
    Finset.sum_pair (ne_of_lt Fin.castSucc_lt_succ)]
  · simp only [term, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← A.map_comp,
      SimplexCategory.δ_comp_σ_self, SimplexCategory.δ_comp_σ_succ, A.map_id,
      ModuleCat.hom_id, LinearMap.id_apply, Fin.val_castSucc, Fin.val_succ,
      pow_succ, Int.mul_neg, mul_one, neg_smul, add_neg_cancel]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [term, coface_codegeneracy_apply_eq_zero A a x i j hi.1 hi.2, smul_zero]

open AlgebraicTopology in
private theorem cosimplicialCofaceSum_eq_objD.{v, u} {Λ : Type u} [CommRing Λ]
    (A : CosimplicialObject (ModuleCat.{v} Λ)) (a : ℕ) :
    cosimplicialCofaceSum A a = (AlternatingCofaceMapComplex.objD A a).hom := by
  simp only [cosimplicialCofaceSum, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, CosimplicialObject.δ]

private theorem cosimplicialCofaceSum_sq.{v, u} {Λ : Type u} [CommRing Λ]
    (A : CosimplicialObject (ModuleCat.{v} Λ)) (a : ℕ)
    (x : cosimplicialNormSubmodule A a) :
    cosimplicialCofaceSum A (a + 1) (cosimplicialCofaceSum A a x.val) = 0 := by
  rw [cosimplicialCofaceSum_eq_objD, cosimplicialCofaceSum_eq_objD]
  exact ConcreteCategory.congr_hom (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared A a) x.val

private theorem cosimplicialNormMap_mem.{v, u} {Λ : Type u} [CommRing Λ]
    {A B : CosimplicialObject (ModuleCat.{v} Λ)} (f : A ⟶ B) (a : ℕ)
    (x : cosimplicialNormSubmodule A a) :
    (f.app ⦋a⦌).hom x.val ∈ cosimplicialNormSubmodule B a := by
  cases a with
  | zero => exact Submodule.mem_top
  | succ a =>
    have hx := (mem_cosimplicialNormSubmodule_succ A a x.val).1 x.property
    apply (mem_cosimplicialNormSubmodule_succ B a _).2
    intro i
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← f.naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero]

private theorem cosimplicialNormMap_comm.{v, u} {Λ : Type u} [CommRing Λ]
    {A B : CosimplicialObject (ModuleCat.{v} Λ)} (f : A ⟶ B) (a : ℕ)
    (x : cosimplicialNormSubmodule A a) :
    cosimplicialCofaceSum B a ((f.app ⦋a⦌).hom x.val) =
      (f.app ⦋a + 1⦌).hom (cosimplicialCofaceSum A a x.val) := by
  rw [cosimplicialCofaceSum_eq_objD, cosimplicialCofaceSum_eq_objD]
  have h := (AlgebraicTopology.AlternatingCofaceMapComplex.map f).comm a (a + 1)
  simp only [AlgebraicTopology.AlternatingCofaceMapComplex.obj, CochainComplex.of_d] at h
  exact ConcreteCategory.congr_hom h x.val

end NormHelpers

/-- Paper: Complete III.4.2.3.4, p. 318. Normalized cochain complex `N(A)` of a cosimplicial
`Λ`-module `A`. -/
def normalizedCosimplicialComplex.{v, u} {Λ : Type u} [CommRing Λ] :
    CosimplicialObject (ModuleCat.{v} Λ) ⥤ CochainComplex (ModuleCat.{v} Λ) ℕ where
  obj A := CochainComplex.of
    (fun a ↦ ModuleCat.of Λ (cosimplicialNormSubmodule A a))
    (fun a ↦ ModuleCat.ofHom
      (((cosimplicialCofaceSum A a).comp (cosimplicialNormSubmodule A a).subtype).codRestrict
        (cosimplicialNormSubmodule A (a + 1)) (cosimplicialCofaceSum_mem A a)))
    (fun a ↦ by ext x; exact cosimplicialCofaceSum_sq A a x)
  map {A B} f := CochainComplex.ofHom
    (fun a ↦ ModuleCat.ofHom
      ((((f.app ⦋a⦌).hom).comp (cosimplicialNormSubmodule A a).subtype).codRestrict
        (cosimplicialNormSubmodule B a) (cosimplicialNormMap_mem f a)))
    (fun a ↦ by
      ext x
      simp only [CochainComplex.of_d, ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.hom_ofHom]
      exact (cosimplicialNormMap_comm f a x).symm)
  map_id A := by ext a x; rfl
  map_comp f g := by ext a x; rfl

/-- Paper: Complete III.4.2.3.4, p. 318. The term of degree `a` of the normalized complex is the
normalized submodule in degree `a`. -/
theorem normalizedCosimplicialComplex_X.{v, u} {Λ : Type u} [CommRing Λ]
    (A : CosimplicialObject (ModuleCat.{v} Λ)) (a : ℕ) :
    (normalizedCosimplicialComplex.obj A).X a = ModuleCat.of Λ (cosimplicialNormSubmodule A a) := by
  rfl

/-- Paper: Complete III.4.2.3.4, p. 318. The normalized complex has the alternating coface
differential restricted to the normalized submodules. -/
theorem normalizedCosimplicialComplex_obj.{v, u} {Λ : Type u} [CommRing Λ]
    (M : CosimplicialObject (ModuleCat.{v} Λ))
    (hmem : ∀ (a : ℕ) (x : cosimplicialNormSubmodule M a),
      cosimplicialCofaceSum M a x.val ∈ cosimplicialNormSubmodule M (a + 1)) :
    let d (a : ℕ) := ModuleCat.ofHom
      (((cosimplicialCofaceSum M a).comp (cosimplicialNormSubmodule M a).subtype).codRestrict
        (cosimplicialNormSubmodule M (a + 1)) (hmem a))
    ∀ hsq : ∀ a : ℕ, d a ≫ d (a + 1) = 0,
      normalizedCosimplicialComplex.obj M =
        CochainComplex.of (fun a => ModuleCat.of Λ (cosimplicialNormSubmodule M a)) d hsq := by
  intro d hsq
  rfl

section NormSheafHelpers

private def cosimplicialSheafEval.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    (ℱ : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ))) (U : Cᵒᵖ) :
    CosimplicialObject (ModuleCat.{v} Λ) :=
  ℱ ⋙ sheafToPresheaf J (ModuleCat.{v} Λ) ⋙ (evaluation Cᵒᵖ (ModuleCat.{v} Λ)).obj U

private def cosimplicialSheafEvalMap.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    (ℱ : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ))) {U V : Cᵒᵖ} (g : U ⟶ V) :
    cosimplicialSheafEval ℱ U ⟶ cosimplicialSheafEval ℱ V where
  app a := (ℱ.obj a).obj.map g
  naturality _ _ θ := ((ℱ.map θ).hom.naturality g).symm

private theorem cosimplicialSheafEval_mem_of_locally.{v, u, uC, vC}
    {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
    {Λ : Type u} [CommRing Λ] (ℱ : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ)))
    (a : ℕ) {E : ModuleCat.{v} Λ} {X : C} {S : Sieve X} (hS : S ∈ J X)
    (z : E ⟶ (ℱ.obj ⦋a⦌).obj.obj (op X))
    (hz : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → ∀ x : E,
      ((ℱ.obj ⦋a⦌).obj.map f.op).hom (z.hom x) ∈
        cosimplicialNormSubmodule (cosimplicialSheafEval ℱ (op Y)) a)
    (x : E) : z.hom x ∈ cosimplicialNormSubmodule (cosimplicialSheafEval ℱ (op X)) a := by
  cases a with
  | zero =>
    exact Submodule.mem_top (x := (z.hom x : (cosimplicialSheafEval ℱ (op X)).obj ⦋0⦌))
  | succ a =>
    apply (mem_cosimplicialNormSubmodule_succ (cosimplicialSheafEval ℱ (op X)) a _).2
    intro i
    let σ := (ℱ.map (SimplexCategory.σ i)).hom
    have hσ : z ≫ σ.app (op X) = 0 := by
      apply ((ℱ.obj ⦋a⦌).property E S hS).isSeparatedFor.ext
        (t₁ := z ≫ σ.app (op X)) (t₂ := (0 : E ⟶ (ℱ.obj ⦋a⦌).obj.obj (op X)))
      intro Y f hf
      change (z ≫ σ.app (op X)) ≫ (ℱ.obj ⦋a⦌).obj.map f.op =
        0 ≫ (ℱ.obj ⦋a⦌).obj.map f.op
      rw [Category.assoc, ← σ.naturality, ← Category.assoc, zero_comp]
      apply ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      exact (mem_cosimplicialNormSubmodule_succ (cosimplicialSheafEval ℱ (op Y)) a _).1
        (hz f hf y) i
    exact ConcreteCategory.congr_hom hσ x

private theorem normalizedCosimplicialSheaf_isSheaf.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    (ℱ : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ))) (a : ℕ) :
    Presheaf.IsSheaf J
      ({ obj := fun U ↦ (normalizedCosimplicialComplex.obj (cosimplicialSheafEval ℱ U)).X a
         map := fun g ↦ (normalizedCosimplicialComplex.map (cosimplicialSheafEvalMap ℱ g)).f a
         map_id := fun U ↦ by ext x; exact Subtype.ext (by
           change ((ℱ.obj ⦋a⦌).obj.map (𝟙 U)).hom x.val = x.val
           rw [(ℱ.obj ⦋a⦌).obj.map_id]; rfl)
         map_comp := fun g h ↦ by ext x; exact Subtype.ext (by
           change ((ℱ.obj ⦋a⦌).obj.map (g ≫ h)).hom x.val =
             ((ℱ.obj ⦋a⦌).obj.map h).hom (((ℱ.obj ⦋a⦌).obj.map g).hom x.val)
           rw [(ℱ.obj ⦋a⦌).obj.map_comp]; rfl) } : Cᵒᵖ ⥤ ModuleCat.{v} Λ) := by
  intro E X S hS t ht
  let N (U : Cᵒᵖ) := (normalizedCosimplicialComplex.obj (cosimplicialSheafEval ℱ U)).X a
  let incl (U : Cᵒᵖ) : N U ⟶ (ℱ.obj ⦋a⦌).obj.obj U :=
    ModuleCat.ofHom (cosimplicialNormSubmodule (cosimplicialSheafEval ℱ U) a).subtype
  have hincl {U V : Cᵒᵖ} (g : U ⟶ V) :
      incl U ≫ (ℱ.obj ⦋a⦌).obj.map g =
        (normalizedCosimplicialComplex.map (cosimplicialSheafEvalMap ℱ g)).f a ≫ incl V := rfl
  have hinj (U : Cᵒᵖ) {p q : E ⟶ N U} (h : p ≫ incl U = q ≫ incl U) : p = q :=
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (ConcreteCategory.congr_hom h x))
  let t' : Presieve.FamilyOfElements ((ℱ.obj ⦋a⦌).obj ⋙ coyoneda.obj (op E)) S.arrows :=
    fun Y f hf => t f hf ≫ incl (op Y)
  have ht' : t'.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible] at ht ⊢
    intro Y Z f g hf
    have hh := ht f g hf
    change t (g ≫ f) (S.downward_closed hf g) =
      t f hf ≫ (normalizedCosimplicialComplex.map (cosimplicialSheafEvalMap ℱ g.op)).f a at hh
    change t (g ≫ f) (S.downward_closed hf g) ≫ incl (op Z) =
      (t f hf ≫ incl (op Y)) ≫ (ℱ.obj ⦋a⦌).obj.map g.op
    simp only [hh, Category.assoc, hincl]
  obtain ⟨z, hz, huniq⟩ := (ℱ.obj ⦋a⦌).property E S hS t' ht'
  have hz' {Y : C} (f : Y ⟶ X) (hf : S f) :
      z ≫ (ℱ.obj ⦋a⦌).obj.map f.op = t f hf ≫ incl (op Y) := hz f hf
  let lift : E ⟶ N (op X) := ModuleCat.ofHom (z.hom.codRestrict _
    (cosimplicialSheafEval_mem_of_locally ℱ a hS z (fun {_} f hf x => by
      have hh : ((ℱ.obj ⦋a⦌).obj.map f.op).hom (z.hom x) = ((t f hf).hom x).val :=
        ConcreteCategory.congr_hom (hz' f hf) x
      rw [hh]
      exact ((t f hf).hom x).property)))
  have hlift : lift ≫ incl (op X) = z := rfl
  refine ⟨lift, ?_, ?_⟩
  · intro Y f hf
    apply hinj (op Y)
    change (lift ≫ (normalizedCosimplicialComplex.map (cosimplicialSheafEvalMap ℱ f.op)).f a) ≫
      incl (op Y) = t f hf ≫ incl (op Y)
    rw [Category.assoc, ← hincl, ← Category.assoc, hlift]
    exact hz' f hf
  · intro w hw
    apply hinj (op X)
    rw [hlift]
    apply huniq
    intro Y f hf
    change (w ≫ incl (op X)) ≫ (ℱ.obj ⦋a⦌).obj.map f.op = t f hf ≫ incl (op Y)
    rw [Category.assoc, hincl, ← Category.assoc]
    exact congrArg (· ≫ incl (op Y)) (hw f hf)

private def normalizedCosimplicialSheafDeg.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    (ℱ : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ))) (a : ℕ) :
    Sheaf J (ModuleCat.{v} Λ) :=
  ⟨_, normalizedCosimplicialSheaf_isSheaf ℱ a⟩

private def normalizedCosimplicialSheafD.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    (ℱ : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ))) (a : ℕ) :
    normalizedCosimplicialSheafDeg ℱ a ⟶ normalizedCosimplicialSheafDeg ℱ (a + 1) :=
  ⟨{ app := fun U ↦ (normalizedCosimplicialComplex.obj (cosimplicialSheafEval ℱ U)).d a (a + 1)
     naturality := fun _ _ g ↦
       (normalizedCosimplicialComplex.map (cosimplicialSheafEvalMap ℱ g)).comm a (a + 1) }⟩

private theorem normalizedCosimplicialSheafD_sq.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    [HasZeroMorphisms (Sheaf J (ModuleCat.{v} Λ))]
    (ℱ : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ))) (a : ℕ) :
    normalizedCosimplicialSheafD ℱ a ≫ normalizedCosimplicialSheafD ℱ (a + 1) = 0 := by
  let P := normalizedCosimplicialSheafDeg ℱ a
  let Q := normalizedCosimplicialSheafDeg ℱ (a + 2)
  -- The given sheaf zero need not be definitionally the pointwise zero.
  let z : P ⟶ Q := ⟨0⟩
  calc
    _ = z := by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      exact HomologicalComplex.d_comp_d
        (normalizedCosimplicialComplex.obj (cosimplicialSheafEval ℱ U)) a (a + 1) (a + 2)
    _ = (0 : P ⟶ P) ≫ z := Sheaf.hom_ext (by exact comp_zero.symm)
    _ = 0 := zero_comp

private def normalizedCosimplicialSheafObj.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    (ℱ : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ)))
    [HasZeroMorphisms (Sheaf J (ModuleCat.{v} Λ))] :
    CochainComplex (Sheaf J (ModuleCat.{v} Λ)) ℕ :=
  CochainComplex.of (normalizedCosimplicialSheafDeg ℱ) (normalizedCosimplicialSheafD ℱ)
    (normalizedCosimplicialSheafD_sq ℱ)

private def cosimplicialSheafAppAt.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    {ℱ 𝒢 : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ))} (α : ℱ ⟶ 𝒢) (U : Cᵒᵖ) :
    cosimplicialSheafEval ℱ U ⟶ cosimplicialSheafEval 𝒢 U where
  app k := (α.app k).hom.app U
  naturality _ _ _ :=
    congrFun (congrArg NatTrans.app (congrArg InducedCategory.Hom.hom (α.naturality _))) U

private theorem normalizedCosimplicialSheafMap_nat.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    {ℱ 𝒢 : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ))} (α : ℱ ⟶ 𝒢) (a : ℕ)
    {U V : Cᵒᵖ} (g : U ⟶ V) :
    (normalizedCosimplicialSheafDeg ℱ a).obj.map g ≫
        (normalizedCosimplicialComplex.map (cosimplicialSheafAppAt α V)).f a =
      (normalizedCosimplicialComplex.map (cosimplicialSheafAppAt α U)).f a ≫
        (normalizedCosimplicialSheafDeg 𝒢 a).obj.map g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (ConcreteCategory.congr_hom ((α.app ⦋a⦌).hom.naturality g) x.val)

private def normalizedCosimplicialSheafMapDeg.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    {ℱ 𝒢 : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ))} (α : ℱ ⟶ 𝒢) (a : ℕ) :
    normalizedCosimplicialSheafDeg ℱ a ⟶ normalizedCosimplicialSheafDeg 𝒢 a :=
  ⟨{ app := fun U ↦ (normalizedCosimplicialComplex.map (cosimplicialSheafAppAt α U)).f a
     naturality := fun _ _ g ↦ normalizedCosimplicialSheafMap_nat α a g }⟩

private theorem normalizedCosimplicialSheafMap_comm.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    [HasZeroMorphisms (Sheaf J (ModuleCat.{v} Λ))]
    {ℱ 𝒢 : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ))} (α : ℱ ⟶ 𝒢) (a : ℕ) :
    (normalizedCosimplicialSheafObj ℱ).d a (a + 1) ≫ normalizedCosimplicialSheafMapDeg α (a + 1) =
      normalizedCosimplicialSheafMapDeg α a ≫ (normalizedCosimplicialSheafObj 𝒢).d a (a + 1) := by
  simp only [normalizedCosimplicialSheafObj, CochainComplex.of_d]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact ((normalizedCosimplicialComplex.map (cosimplicialSheafAppAt α U)).comm a (a + 1)).symm

private def normalizedCosimplicialSheafMap.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    [HasZeroMorphisms (Sheaf J (ModuleCat.{v} Λ))]
    {ℱ 𝒢 : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ))} (α : ℱ ⟶ 𝒢) :
    normalizedCosimplicialSheafObj ℱ ⟶ normalizedCosimplicialSheafObj 𝒢 :=
  CochainComplex.ofHom (normalizedCosimplicialSheafMapDeg α)
    (normalizedCosimplicialSheafMap_comm α)

private theorem normalizedCosimplicialSheafMap_id.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    [HasZeroMorphisms (Sheaf J (ModuleCat.{v} Λ))]
    (ℱ : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ))) :
    normalizedCosimplicialSheafMap (𝟙 ℱ) = 𝟙 _ := by
  ext a : 1
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext rfl)

private theorem normalizedCosimplicialSheafMap_comp.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    [HasZeroMorphisms (Sheaf J (ModuleCat.{v} Λ))]
    {ℱ 𝒢 ℋ : CosimplicialObject (Sheaf J (ModuleCat.{v} Λ))} (α : ℱ ⟶ 𝒢) (β : 𝒢 ⟶ ℋ) :
    normalizedCosimplicialSheafMap (α ≫ β) =
      normalizedCosimplicialSheafMap α ≫ normalizedCosimplicialSheafMap β := by
  ext a : 1
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext rfl)

end NormSheafHelpers

/-- Paper: Complete III.4.2.3.4, (III.4.2.3.9), p. 318. Normalized cochain complex functor
`N(-)` on cosimplicial sheaves of `Λ`-modules on a site `(C, J)`. -/
def normalizedCosimplicialSheafFunctor.{v, u, uC, vC} {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {Λ : Type u} [CommRing Λ]
    [HasZeroMorphisms (Sheaf J (ModuleCat.{v} Λ))] :
    CosimplicialObject (Sheaf J (ModuleCat.{v} Λ)) ⥤
      CochainComplex (Sheaf J (ModuleCat.{v} Λ)) ℕ where
  obj ℱ := normalizedCosimplicialSheafObj ℱ
  map α := normalizedCosimplicialSheafMap α
  map_id ℱ := normalizedCosimplicialSheafMap_id ℱ
  map_comp α β := normalizedCosimplicialSheafMap_comp α β

/-- Paper: Complete III.4.2.3.4, p. 318. Evaluation of the normalized
sheaf complex at a chart is the submodule cut out by the codegeneracies.
The identification respects maps, restrictions, and the coface differential. -/
theorem normalized_section_equiv {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {Λ : Type 1} [CommRing Λ]
    [HasZeroMorphisms (Sheaf J (ModuleCat.{1} Λ))] :
    let E := fun U ↦ sheafToPresheaf J (ModuleCat.{1} Λ) ⋙ (evaluation _ _).obj U
    let N := normalizedCosimplicialSheafFunctor.{1} (J := J) (Λ := Λ)
    ∃ e : ∀ a U (A : CosimplicialObject (Sheaf J (ModuleCat.{1} Λ))),
      (E U).obj ((N.obj A).X a) ≃ₗ[Λ] cosimplicialNormSubmodule (A ⋙ E U) a,
      (∀ a U {A B} (α : A ⟶ B) x,
        (e a U B ((E U).map ((N.map α).f a) x)).val =
          (E U).map (α.app ⦋a⦌) (e a U A x).val) ∧
      (∀ a A {U V} (g : U ⟶ V) x,
        (e a V A (((N.obj A).X a).obj.map g x)).val =
          (A.obj ⦋a⦌).obj.map g (e a U A x).val) ∧
      ∀ a U A x, (e (a+1) U A ((E U).map ((N.obj A).d a (a+1)) x)).val =
        cosimplicialCofaceSum (A ⋙ E U) a (e a U A x).val := by
  intro E N
  refine ⟨fun a U A ↦ LinearEquiv.refl Λ (cosimplicialNormSubmodule (A ⋙ E U) a),
    fun _ _ {_ _} _ _ ↦ rfl, fun _ _ {_ _} _ _ ↦ rfl, ?_⟩
  intro a U A x
  have hd : (N.obj A).d a (a+1) = normalizedCosimplicialSheafD A a :=
    CochainComplex.of_d (normalizedCosimplicialSheafDeg A) (normalizedCosimplicialSheafD A) a
  rw [hd]
  let V := A ⋙ E U
  change ((normalizedCosimplicialComplex.obj V).d a (a+1) x :
    cosimplicialNormSubmodule V (a+1)).val = _
  simp only [normalizedCosimplicialComplex, CochainComplex.of_d]
  rfl

end NormalizedComplexes

end Masullo.ADIII
