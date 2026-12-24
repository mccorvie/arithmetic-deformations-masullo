module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import StacksFrontier.Algebra.Homology.DerivedCategory.Products
import StacksFrontier.Homology.DerivedCategory.InverseSystem.MilnorShortExact
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete III.4.2.3.4. Evaluation of a resolution on a surjective tower. -/

public section

noncomputable section

namespace Masullo.ADIII

open CategoryTheory Limits Opposite HomologicalComplex

section TowerLimit

variable {B : Type*} [Category* B] [Abelian B] [HasProductsOfShape ℕ B]
    [HasExactLimitsOfShape (Discrete ℕ) B] [HasLimitsOfShape ℕᵒᵖ B]

private def diffMap (T : ℕᵒᵖ ⥤ CochainComplex B ℤ) :
    (∏ᶜ fun n : ℕ ↦ T.obj (op n)) ⟶ ∏ᶜ fun n : ℕ ↦ T.obj (op n) :=
  Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ T.obj (op n)) n -
    Pi.π (fun n : ℕ ↦ T.obj (op n)) (n+1) ≫ T.map (homOfLE (Nat.le_succ n)).op

private theorem diff_epi (T : ℕᵒᵖ ⥤ CochainComplex B ℤ)
    (d : ∀ (X : ℕ → B) (t : ∀ n, X (n+1) ⟶ X n), (∀ n, Epi (t n)) →
      Epi (Pi.lift fun n ↦ Pi.π X n - Pi.π X (n+1) ≫ t n))
    (h : ∀ i n, Epi ((T.map (homOfLE (Nat.le_succ n)).op).f i)) :
    Epi (diffMap T) := by
  apply HomologicalComplex.epi_of_epi_f
  intro i
  let E := eval B (.up ℤ) i
  let X := fun n : ℕ ↦ T.obj (op n)
  let Y := fun n ↦ E.obj (X n)
  let t := fun n ↦ E.map (T.map (homOfLE (Nat.le_succ n)).op)
  have hd := d Y t (h i)
  change Epi (E.map (diffMap T))
  apply (epi_comp_iff_of_isIso _ (piComparison E X)).mp
  have he : E.map (diffMap T) ≫ piComparison E X =
      piComparison E X ≫ Pi.lift (fun n ↦ Pi.π Y n - Pi.π Y (n+1) ≫ t n) := by
    refine Pi.hom_ext _ _ fun n ↦ ?_
    rw [Category.assoc, piComparison_comp_π, ← E.map_comp]
    simp only [diffMap, X, Y, t, Pi.lift_comp_π, E.map_sub, E.map_comp, Category.assoc,
      Preadditive.comp_sub, piComparison_comp_π_assoc, piComparison_comp_π]
  rw [he]
  infer_instance

private def diffSequence (T : ℕᵒᵖ ⥤ CochainComplex B ℤ) : ShortComplex (CochainComplex B ℤ) :=
  ShortComplex.mk _ (diffMap T) (inverseSystemLimitKernelFork T).condition

private theorem diff_exact (T : ℕᵒᵖ ⥤ CochainComplex B ℤ) (h : Epi (diffMap T)) :
    (diffSequence T).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (inverseSystemLimitKernelForkIsLimit T)
    mono_f := mono_of_isLimit_fork (inverseSystemLimitKernelForkIsLimit T)
    epi_g := h }

private theorem limit_quasiIso {T U : ℕᵒᵖ ⥤ CochainComplex B ℤ} (v : T ⟶ U)
    (ht : Epi (diffMap T)) (hu : Epi (diffMap U)) (hv : ∀ i, QuasiIso (v.app i)) :
    QuasiIso (lim.map v) := by
  let p := Limits.Pi.map (fun n : ℕ ↦ v.app (op n))
  have hp : QuasiIso p := by
    have h := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape (A := B) (I := ℕ)
    let w : Discrete.functor (fun n : ℕ ↦ T.obj (op n)) ⟶
        Discrete.functor (fun n : ℕ ↦ U.obj (op n)) :=
      Discrete.natTrans fun i ↦ v.app (op i.as)
    exact h.condition _ _ _ _ (limit.isLimit _) (limit.isLimit _) w
      (fun i ↦ hv (op i.as)) p (fun i ↦ Pi.map_π _ i.as)
  have h₁ : lim.map v ≫ (diffSequence U).f = (diffSequence T).f ≫ p := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    change (lim.map v ≫ Pi.lift (fun n : ℕ ↦ limit.π U (op n))) ≫ _ =
      (Pi.lift (fun n : ℕ ↦ limit.π T (op n)) ≫ p) ≫ _
    simp only [p, Category.assoc, Pi.lift_comp_π, limit.map_π, Pi.map_π, Pi.lift_comp_π_assoc]
  have h₂ : p ≫ diffMap U = diffMap T ≫ p := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    simp only [p, diffMap, Category.assoc, Pi.lift_comp_π, Pi.map_π, Preadditive.comp_sub,
      Pi.map_π_assoc, Pi.lift_comp_π_assoc, Preadditive.sub_comp, v.naturality]
  let w : diffSequence T ⟶ diffSequence U := ShortComplex.homMk (lim.map v) p p h₁ h₂
  let _ := HasDerivedCategory.standard B
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact Pretriangulated.isIso₁_of_isIso₂₃
    (DerivedCategory.triangleOfSES.map (diff_exact T ht) (diff_exact U hu) w)
    (DerivedCategory.triangleOfSES_distinguished _) (DerivedCategory.triangleOfSES_distinguished _)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hp)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hp)

end TowerLimit

section TowerOfFunctors

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasProductsOfShape ℕ B] [HasExactLimitsOfShape (Discrete ℕ) B] [HasLimitsOfShape ℕᵒᵖ B]
    (H : ℕᵒᵖ ⥤ A ⥤ B) [∀ i, (H.obj i).PreservesZeroMorphisms]

private def sectionTower (K : CochainComplex A ℤ) : ℕᵒᵖ ⥤ CochainComplex B ℤ where
  obj i := ((H.obj i).mapHomologicalComplex (.up ℤ)).obj K
  map g := (NatTrans.mapHomologicalComplex (H.map g) (.up ℤ)).app K
  map_id i := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact NatTrans.congr_app (H.map_id i) (K.X n)
  map_comp g h := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact NatTrans.congr_app (H.map_comp g h) (K.X n)

private def sectionTowerMap {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    sectionTower H K ⟶ sectionTower H L where
  app i := ((H.obj i).mapHomologicalComplex (.up ℤ)).map f
  naturality _ _ g := (NatTrans.mapHomologicalComplex (H.map g) (.up ℤ)).naturality f |>.symm

variable (c : Cone H) [c.pt.PreservesZeroMorphisms]

private def sectionCone (K : CochainComplex A ℤ) : Cone (sectionTower H K) where
  pt := (c.pt.mapHomologicalComplex (.up ℤ)).obj K
  π := { app := fun i ↦ (NatTrans.mapHomologicalComplex (F := c.pt) (c.π.app i) (.up ℤ)).app K
         naturality := by
           intro i j g
           erw [Functor.const_obj_map, Category.id_comp]
           apply HomologicalComplex.Hom.ext
           funext n
           exact NatTrans.congr_app (c.w g).symm (K.X n) }

private def sectionConeLimit (hc : ∀ X, IsLimit (((evaluation A B).obj X).mapCone c))
    (K : CochainComplex A ℤ) : IsLimit (sectionCone H c K) :=
  HomologicalComplex.isLimitOfEval _ _ (fun n ↦ hc (K.X n))

private theorem quasiIso_sections_of_stages
    (d : ∀ (X : ℕ → B) (t : ∀ n, X (n+1) ⟶ X n), (∀ n, Epi (t n)) →
      Epi (Pi.lift fun n ↦ Pi.π X n - Pi.π X (n+1) ≫ t n))
    (hc : ∀ X, IsLimit (((evaluation A B).obj X).mapCone c))
    {K L : CochainComplex A ℤ} (f : K ⟶ L)
    (hk : ∀ p n, Epi ((H.map (homOfLE (Nat.le_succ n)).op).app (K.X p)))
    (hl : ∀ p n, Epi ((H.map (homOfLE (Nat.le_succ n)).op).app (L.X p)))
    (hf : ∀ i, QuasiIso (((H.obj i).mapHomologicalComplex (.up ℤ)).map f)) :
    QuasiIso ((c.pt.mapHomologicalComplex (.up ℤ)).map f) := by
  let e (Z : CochainComplex A ℤ) :=
    (sectionConeLimit H c hc Z).conePointUniqueUpToIso (limit.isLimit _)
  have h := limit_quasiIso (sectionTowerMap H f)
    (diff_epi _ d hk) (diff_epi _ d hl) hf
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e K) (e L) ?_)).mpr h
  apply limit.hom_ext
  intro i
  have hπ (Z : CochainComplex A ℤ) :
      (e Z).hom ≫ limit.π (sectionTower H Z) i = (sectionCone H c Z).π.app i :=
    (sectionConeLimit H c hc Z).conePointUniqueUpToIso_hom_comp (limit.isLimit _) i
  erw [Category.assoc, Category.assoc, limit.map_π, ← Category.assoc, hπ, hπ]
  exact (NatTrans.mapHomologicalComplex (F := c.pt) (c.π.app i) (.up ℤ)).naturality f |>.symm

end TowerOfFunctors

section Evaluation

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    [HasProductsOfShape ℕ B] [HasExactLimitsOfShape (Discrete ℕ) B] [HasLimitsOfShape ℕᵒᵖ B]

private theorem extend_iff (G : A ⥤ B) [G.PreservesZeroMorphisms]
    {K L : CochainComplex A ℕ} (f : K ⟶ L) :
    QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map (extendMap f ComplexShape.embeddingUpNat)) ↔
      QuasiIso ((G.mapHomologicalComplex (.up ℕ)).map f) :=
  (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (mapHomologicalComplexExtendIso G K ComplexShape.embeddingUpNat).symm
      (mapHomologicalComplexExtendIso G L ComplexShape.embeddingUpNat).symm
      (mapHomologicalComplexExtendIso_inv_naturality G K f ComplexShape.embeddingUpNat).symm)).trans
    (quasiIso_extendMap_iff _ _)

private theorem extend_epi {F G : A ⥤ B} [G.PreservesZeroMorphisms] (u : F ⟶ G)
    (K : CochainComplex A ℕ) (h : ∀ n, Epi (u.app (K.X n))) (i : ℤ) :
    Epi (u.app ((K.extend ComplexShape.embeddingUpNat).X i)) := by
  by_cases hi : i < 0
  · exact (G.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat i
      (fun n ↦ by change (n : ℤ) ≠ i; omega))).epi _
  have he : ComplexShape.embeddingUpNat.f i.toNat = i := Int.toNat_of_nonneg (le_of_not_gt hi)
  let e := K.extendXIso ComplexShape.embeddingUpNat he
  apply (epi_comp_iff_of_isIso _ (G.map e.hom)).mp
  rw [← u.naturality]
  infer_instance

/-- A resolution can be evaluated on an inverse limit when its augmentation is
a quasi-isomorphism at every stage and the transitions on both complexes are
surjective after evaluation. The difference map condition is used in the
target category only. -/
theorem quasiIso_tower_sections
    (d : ∀ (X : ℕ → B) (t : ∀ n, X (n+1) ⟶ X n), (∀ n, Epi (t n)) →
      Epi (Pi.lift fun n ↦ Pi.π X n - Pi.π X (n+1) ≫ t n))
    (T : A ⥤ ℕᵒᵖ ⥤ C) [T.PreservesZeroMorphisms]
    (E : C ⥤ B) [E.PreservesZeroMorphisms] [PreservesLimitsOfShape ℕᵒᵖ E]
    {K L : CochainComplex A ℕ} (f : K ⟶ L)
    (hk : ∀ p n, Epi (E.map ((T.obj (K.X p)).map (homOfLE (Nat.le_succ n)).op)))
    (hl : ∀ p n, Epi (E.map ((T.obj (L.X p)).map (homOfLE (Nat.le_succ n)).op)))
    (hf : ∀ i, QuasiIso (((T ⋙ (evaluation _ _).obj i ⋙ E).mapHomologicalComplex
      (.up ℕ)).map f)) :
    QuasiIso (((T ⋙ lim ⋙ E).mapHomologicalComplex (.up ℕ)).map f) := by
  let H := (T ⋙ (Functor.whiskeringRight _ _ _).obj E).flip
  have hz : ∀ i, (H.obj i).PreservesZeroMorphisms := fun i ↦
    inferInstanceAs (T ⋙ (evaluation _ _).obj i ⋙ E).PreservesZeroMorphisms
  let c : Cone H := {
    pt := T ⋙ lim ⋙ E
    π := { app := fun i ↦ Functor.whiskerLeft T (Functor.whiskerRight (lim.π i) E)
           naturality := by
             intro i j g
             erw [Functor.const_obj_map, Category.id_comp]
             apply NatTrans.ext
             funext X
             exact ((E.map_comp _ _).symm.trans (congrArg E.map (limit.w (T.obj X) g))).symm } }
  have : c.pt.PreservesZeroMorphisms := inferInstanceAs (T ⋙ lim ⋙ E).PreservesZeroMorphisms
  apply (extend_iff _ f).mp
  refine quasiIso_sections_of_stages H c d (fun X ↦ isLimitOfPreserves E (limit.isLimit (T.obj X)))
    _ ?_ ?_ (fun i ↦ (extend_iff _ f).mpr (hf i))
  · exact fun p n ↦ extend_epi (H.map (homOfLE (Nat.le_succ n)).op) K (fun k ↦ hk k n) p
  · exact fun p n ↦ extend_epi (H.map (homOfLE (Nat.le_succ n)).op) L (fun k ↦ hl k n) p

end Evaluation

end Masullo.ADIII
