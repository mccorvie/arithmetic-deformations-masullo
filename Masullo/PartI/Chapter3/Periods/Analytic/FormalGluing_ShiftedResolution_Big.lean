module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_BigSmall
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperPuncturedCochains_Total
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionInjective
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# The big torsion complex and its evaluation

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The coefficients and the kernel comparison
below adapt the private calculations of `FormalGluing_Circle_BigSmall` and
`FormalGluing_Circle_Sections` to the fixed integral resolution in any scheme universe.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
open AlgebraicGeometry CategoryTheory Limits Opposite HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic TorsionTotal

universe u
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

variable (m : ℕ)

/-- The actual kernel complex on the big étale site. -/
@[expose] def big : CochainComplex (Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) ℕ :=
  (part m _).obj integers.cocomplex

/-- The chosen big constant coefficient sheaf. -/
@[expose] def coefficients : (Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) :=
  (constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).obj
    (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))

section
variable [NeZero m]

private theorem integers_mono : Mono (m • 𝟙 (AddCommGrpCat.of (ULift.{u+1} (ZMod 0)))) := by
  rw [AddCommGrpCat.mono_iff_injective]
  intro x y h
  apply ULift.down_injective
  exact nsmul_right_injective (NeZero.ne m) (show m • (x.down : ℤ) = m • (y.down : ℤ) from
    congrArg ULift.down h)

private def proj : (AddCommGrpCat.of (ULift.{u+1} (ZMod 0))) ⟶
    (AddCommGrpCat.of (ULift.{u+1} (ZMod m))) :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((ZMod.castHom (dvd_zero m) (ZMod m)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom))

private theorem proj_zero : (m • 𝟙 (AddCommGrpCat.of (ULift.{u+1} (ZMod 0)))) ≫ proj m = 0 := by
  rw [Preadditive.nsmul_comp, Category.id_comp]
  ext x
  change m • (ZMod.castHom (dvd_zero m) (ZMod m) x.down) = 0
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

private theorem proj_exact : (ShortComplex.mk _ _ (proj_zero m)).ShortExact where
  exact := by
    rw [ShortComplex.ab_exact_iff]
    rintro ⟨x⟩ h
    have h' : ((show ℤ from x) : ZMod m) = 0 := congrArg ULift.down h
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
    refine ⟨ULift.up y, ULift.down_injective ?_⟩
    exact (nsmul_eq_mul m y).trans hy.symm
  mono_f := integers_mono m
  epi_g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    rintro ⟨x⟩
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective x
    exact ⟨ULift.up y, ULift.down_injective hy⟩

private local instance bigConst_limits : PreservesFiniteLimits
    (constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) :=
  comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)

private local instance bigConst_colimits : PreservesFiniteColimits
    (constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) :=
  comp_preservesFiniteColimits (Functor.const _) (presheafToSheaf _ _)

private theorem big_divisible : TorsionTotal.Divisible m integers.{u}.cocomplex := by
  intro i
  apply (sheafToPresheaf _ _).epi_of_epi_map
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  apply (NatTrans.epi_iff_epi_app _).mpr
  intro X
  exact TorsionTotal.epi_sections.{_,_,u+1} _ m (NeZero.ne m) (integers.{u}.cocomplex.X i) X.unop

/-- Only the first cohomology can be nonzero. -/
theorem big_onlyFirst : OnlyFirst (big.{u} m) := by
  let C := constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}
  have hm := (proj_exact.{u} m).map_of_exact C
  have h : Mono (C.map (m • 𝟙 (AddCommGrpCat.of (ULift.{u+1} (ZMod 0))))) := hm.mono_f
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h
  exact torsion_onlyFirst integers (big_divisible m) h

/-- First cohomology is the constant sheaf ℤ/m via the connecting map and reduction. -/
def bigFirst : (big.{u} m).homology 1 ≅ coefficients m := by
  let C := constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}
  let Z := AddCommGrpCat.of (ULift.{u+1} (ZMod 0))
  have h := (proj_exact m).map_of_exact C
  have k : C.map (m • 𝟙 Z) = m • 𝟙 _ := by rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have z : (m • 𝟙 (C.obj Z)) ≫ C.map (proj m) = 0 :=
    (congrArg (· ≫ _) k.symm).trans ((ShortComplex.mk _ _ (proj_zero m)).map C).zero
  refine torsionFirst integers (big_divisible m) z ?_
  have hs : (ShortComplex.mk _ _ z).ShortExact :=
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk
      (S₁ := (ShortComplex.mk _ _ (proj_zero m)).map C) (S₂ := ShortComplex.mk _ _ z)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (k.symm.trans (Category.comp_id _).symm))
      ((Category.id_comp _).trans (Category.comp_id _).symm)) h
  have := hs.epi_g
  exact hs.exact.gIsCokernel

end

section Kernel
universe a b c d
variable {A : Type a} [Category.{c} A] [Abelian A] {B : Type b} [Category.{d} B] [Abelian B]
  (F G : A ⥤ B) [F.Additive] [G.Additive] (m : ℕ) (K : CochainComplex A ℕ)

/-- The complex of sections. -/
local notation F "⟪" K "⟫" => Functor.obj (Functor.mapHomologicalComplex F (ComplexShape.up ℕ)) K

/-- Sections of the torsion map to the torsion in the sections. -/
def torsionMap : F⟪(part m A).obj K⟫ ⟶ (part m B).obj (F⟪K⟫) where
  f i := kernel.lift (m • 𝟙 (F.obj (K.X i))) (F.map (kernel.ι (m • 𝟙 (K.X i)))) (by
    have h := congrArg F.map (kernel.condition (m • 𝟙 (K.X i)))
    rwa [F.map_comp, F.map_nsmul, F.map_id, F.map_zero] at h)
  comm' i j _ := by
    apply (cancel_mono (kernel.ι (m • 𝟙 (F.obj (K.X j))))).mp
    have h₁ := part_natural m (F.map (K.d i j))
    have h₂ := part_natural m (K.d i j)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (kernel.lift_ι _ _ _)).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (kernel.lift_ι _ _ _)).symm
    exact (F.map_comp _ _).symm.trans ((congrArg F.map h₂.symm).trans (F.map_comp _ _))

/-- The comparison followed by inclusion is evaluation of the original kernel arrow. -/
theorem torsionMap_ι (i : ℕ) : (torsionMap F m K).f i ≫ kernel.ι (m • 𝟙 (F.obj (K.X i))) =
    F.map (kernel.ι (m • 𝟙 (K.X i))) := kernel.lift_ι _ _ _

/-- A left exact functor commutes with this torsion subcomplex. -/
theorem torsionMap_iso [PreservesFiniteLimits F] : IsIso (torsionMap F m K) := by
  have h (i : ℕ) : IsIso ((torsionMap F m K).f i) := by
    have e := torsionMap_ι F m K i
    have hm : Mono ((torsionMap F m K).f i ≫ kernel.ι (m • 𝟙 (F.obj (K.X i)))) := by
      rw [e]; exact inferInstanceAs (Mono (F.map (kernel.ι (m • 𝟙 (K.X i)))))
    have hm' := mono_of_mono ((torsionMap F m K).f i) (kernel.ι (m • 𝟙 (F.obj (K.X i))))
    have hl := KernelFork.mapIsLimit _ (kernelIsKernel (m • 𝟙 (K.X i))) F
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hl (kernel.ι (m • 𝟙 (F.obj (K.X i)))) (by
      rw [F.map_nsmul, F.map_id]; exact kernel.condition _)
    have : IsSplitEpi ((torsionMap F m K).f i) := ⟨⟨l, by
      apply (cancel_mono (kernel.ι (m • 𝟙 (F.obj (K.X i))))).mp
      exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) e).trans
        (hl.trans (Category.id_comp _).symm))⟩⟩
    exact isIso_of_mono_of_epi _
  exact HomologicalComplex.Hom.isIso_of_components _

variable {F G} in
/-- The kernel comparison is natural in the evaluation functor. -/
theorem torsionMap_natural (t : F ⟶ G) :
    (NatTrans.mapHomologicalComplex t (ComplexShape.up ℕ)).app ((part m A).obj K) ≫
        torsionMap G m K =
      torsionMap F m K ≫ (part m B).map ((NatTrans.mapHomologicalComplex t _).app K) := by
  ext i
  apply (cancel_mono (kernel.ι (m • 𝟙 (G.obj (K.X i))))).mp
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (torsionMap_ι G m K i)).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (part_natural m (t.app (K.X i)))).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact (t.naturality _).symm.trans (congrArg (· ≫ _) (torsionMap_ι F m K i)).symm

end Kernel

section Evaluation

/-- The evaluation functor on big sheaves at an object of the opposite category. -/
@[expose] def atScheme (X : Scheme.{u}ᵒᵖ) :
    Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1} ⥤ AddCommGrpCat.{u+1} :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj X

instance atScheme_additive (X : Scheme.{u}ᵒᵖ) : (atScheme X).Additive := ⟨by intros; rfl⟩

instance atScheme_limits (X : Scheme.{u}ᵒᵖ) : PreservesFiniteLimits (atScheme X) := by
  unfold atScheme
  infer_instance

/-- Identify the value with termwise evaluation, retaining the restriction maps. -/
def valueIso (K : CochainComplex (Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) ℕ)
    (X : Scheme.{u}ᵒᵖ) :
    (Big.evaluate K).obj X ≅ ((atScheme X).mapHomologicalComplex _).obj K :=
  (eqToIso (Big.evaluate_asFunctor K)).app X

/-- Restriction of sections viewed as a natural transformation. -/
@[expose] def restriction {X Y : Scheme.{u}ᵒᵖ} (f : X ⟶ Y) : atScheme X ⟶ atScheme Y :=
  Functor.whiskerLeft (sheafToPresheaf _ _) ((evaluation _ _).map f)

/-- Evaluation on a morphism is restriction by the sheaf maps in every degree. -/
theorem valueIso_natural
    (K : CochainComplex (Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) ℕ)
    {X Y : Scheme.{u}ᵒᵖ} (f : X ⟶ Y) :
    (Big.evaluate K).map f ≫ (valueIso K Y).hom =
      (valueIso K X).hom ≫ (NatTrans.mapHomologicalComplex (restriction f) _).app K :=
  (eqToIso (Big.evaluate_asFunctor K)).hom.naturality f

/-- The complex of evaluated sheaves identifies with the torsion of evaluated
integral cochains. -/
def sectionsIso (X : Scheme.{u}ᵒᵖ) :
    ((atScheme X).mapHomologicalComplex _).obj (big m) ≅ (ProperPunctured.sections m).obj X :=
  (@asIso _ _ _ _ _ (torsionMap_iso (atScheme X) m integers.cocomplex)) ≪≫
    (part m _).mapIso (valueIso integers.cocomplex X).symm

/-- Compute the comparison by the canonical map on kernels. -/
theorem sectionsIso_hom (X : Scheme.{u}ᵒᵖ) :
    (sectionsIso m X).hom = torsionMap (atScheme X) m integers.cocomplex ≫
      (part m _).map (valueIso integers.cocomplex X).inv := by rfl

/-- The inverse comparison sends restriction to the natural transformation on sections. -/
theorem sectionsIso_natural {X Y : Scheme.{u}ᵒᵖ} (f : X ⟶ Y) :
    (NatTrans.mapHomologicalComplex (restriction f) _).app (big m) ≫ (sectionsIso m Y).hom =
      (sectionsIso m X).hom ≫ (ProperPunctured.sections m).map f := by
  have hv := valueIso_natural integers.cocomplex f
  have hvInv : (NatTrans.mapHomologicalComplex (restriction f) _).app integers.cocomplex ≫
      (valueIso integers.cocomplex Y).inv =
      (valueIso integers.cocomplex X).inv ≫ (Big.evaluate integers.cocomplex).map f := by
    rw [Iso.eq_inv_comp, ← Category.assoc]
    exact ((valueIso integers.cocomplex Y).eq_comp_inv.mpr hv).symm
  rw [sectionsIso_hom, sectionsIso_hom]
  unfold big ProperPunctured.sections
  rw [Functor.comp_map, ← Category.assoc, torsionMap_natural, Category.assoc,
    ← Functor.map_comp, hvInv, Functor.map_comp, Category.assoc]

/-- The evaluation comparison is an isomorphism of functors on all schemes. -/
def evaluationIso : Big.evaluate (big.{u} m) ≅ ProperPunctured.sections m :=
  NatIso.ofComponents (fun X ↦ valueIso (big m) X ≪≫ sectionsIso m X) (by
    intro X Y f
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, valueIso_natural,
      Category.assoc, sectionsIso_natural, Category.assoc])

/-- Components of the simultaneous evaluation isomorphism. -/
theorem evaluationIso_app (X : Scheme.{u}ᵒᵖ) :
    (evaluationIso m).app X = valueIso (big m) X ≪≫ sectionsIso m X := by rfl

/-- The evaluation change of coordinates. -/
theorem valueIso_def (K : CochainComplex (Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) ℕ)
    (X : Scheme.{u}ᵒᵖ) :
    valueIso K X = (eqToIso (Big.evaluate_asFunctor K)).app X := by rfl

/-- Reduction determines the big comparison for any witnesses of exactness. -/
theorem bigFirst_compute (m : ℕ) [NeZero m] :
  let C := constantSheaf Scheme.etaleTopology.{0} AddCommGrpCat.{1}
  let Z := AddCommGrpCat.of (ULift.{1} (ZMod 0))
  let M := AddCommGrpCat.of (ULift.{1} (ZMod m))
  let r : Z ⟶ M := AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((ZMod.castHom (dvd_zero m) (ZMod m)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom))
  ∀ (d : Divisible m integers.{0}.cocomplex)
    (z : (m • 𝟙 (C.obj Z)) ≫ C.map r = 0) (l : IsColimit (CokernelCofork.ofπ _ z)),
    bigFirst.{0} m = torsionFirst integers d z l := by
  intro C Z M r d z l
  unfold bigFirst
  dsimp only
  congr 1
  exact Subsingleton.elim _ _

end Evaluation

end Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
