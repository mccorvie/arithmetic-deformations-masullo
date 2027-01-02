module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericDetection
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericCover

/-! Complete II.3.8.4.1. Assemble the integral comparison before sheafification,
extending each nonnegative cochain complex by zero. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
universe u

open CategoryTheory Limits HomologicalComplex
variable {C V : Type*} [Category* C] [Category* V] [Abelian V]
local notation "Z" => ComplexShape.up ℤ
local notation "N" => ComplexShape.embeddingUpNat

/-- Extend by zero at each object and collect the degreewise diagrams. -/
@[expose] public def collect (F : C ⥤ CochainComplex V ℕ) : CochainComplex (C ⥤ V) ℤ where
  X i := F ⋙ (N).extendFunctor V ⋙ eval _ Z i
  d i j :=
    { app := fun U ↦ ((F.obj U).extend N).d i j
      naturality := fun _ _ f ↦ (extendMap (F.map f) N).comm i j }
  shape i j h := NatTrans.ext (funext fun U ↦ ((F.obj U).extend N).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U ↦ ((F.obj U).extend N).d_comp_d i j k)

/-- Assemble a natural transformation in the same way. -/
@[expose] public def collectMap {F G : C ⥤ CochainComplex V ℕ} (g : F ⟶ G) :
    collect F ⟶ collect G where
  f i := Functor.whiskerRight g ((N).extendFunctor V ⋙ eval _ Z i)
  comm' i j _ := NatTrans.ext (funext fun U ↦ (extendMap (g.app U) N).comm i j)

/-- Collection does not introduce negative degrees. -/
public theorem negative (F : C ⥤ CochainComplex V ℕ) (i : ℤ) (hi : i < 0) :
    IsZero ((collect F).X i) :=
  Functor.isZero _ (fun U ↦ (F.obj U).isZero_extend_X N i
    (fun j ↦ by rw [ComplexShape.embeddingUpNat_f]; omega))

variable (F : C ⥤ V)
local notation "K" => collect (F ⋙ CochainComplex.single₀ V)

private def zeroTerm : (K).X 0 ≅ F :=
  Functor.isoWhiskerLeft (F ⋙ CochainComplex.single₀ V)
    ((N).extendFunctorCompEvalIso V (i := 0) (i' := 0) rfl) ≪≫
    Functor.isoWhiskerLeft F (singleCompEvalIsoSelf V (.up ℕ) 0)

private theorem offZero (i : ℤ) (hi : i ≠ 0) : IsZero ((K).X i) := by
  refine Functor.isZero _ (fun U ↦ ?_)
  exact (isZero_single_obj_X Z 0 (F.obj U) i hi).of_iso
    (Hom.isoApp (extendSingleIso N (F.obj U) 0 0 rfl) i)

/-- The collected source is the single complex of the original presheaf. -/
public def collectSingle : K ≅ (single _ Z 0).obj F := by
  refine Hom.isoOfComponents (fun i ↦ ?_) ?_
  · by_cases h : i = 0
    · subst i
      exact zeroTerm F ≪≫ (singleObjXSelf Z 0 F).symm
    · exact (offZero F i h).iso (isZero_single_obj_X Z 0 F i h)
  · intro i j hij
    by_cases h : i = 0
    · apply (isZero_single_obj_X Z 0 F j ?_).eq_of_tgt
      change i + 1 = j at hij
      omega
    · exact (offZero F i h).eq_of_src _ _


/-- The comparison with a single complex uses the ordinary extension
identification on the degree-zero component at each object. -/
public theorem collectSingle_zero (i : C) :
    ((collectSingle F).hom.f 0).app i ≫ (singleObjXSelf Z 0 F).hom.app i =
      (((CochainComplex.single₀ _).obj (F.obj i)).extendXIso N
        (i := 0) (i' := 0) rfl).hom := by
  have h : (collectSingle F).hom.f 0 =
      (zeroTerm F).hom ≫ (singleObjXSelf Z 0 F).inv := by
    simp only [collectSingle, Hom.isoOfComponents_hom_f, dite_eq_left, Iso.trans_hom, Iso.symm_hom]
  rw [h, ← NatTrans.comp_app, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change _ ≫ (singleObjXSelf (.up ℕ) 0 (F.obj i)).hom = _
  simp [singleObjXSelf, singleObjXIsoOfEq]
  exact Category.comp_id _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
