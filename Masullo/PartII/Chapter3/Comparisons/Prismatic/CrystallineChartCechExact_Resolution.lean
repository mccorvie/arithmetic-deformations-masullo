module

public import StacksFrontier.CategoryTheory.Sites.Hypercovering.HomComplexAugmentation
public import StacksFrontier.CategoryTheory.Sites.Modules.ExtendScalarsAdjunction
import StacksFrontier.CategoryTheory.Sites.Cohomology.FilteredColimits.ExtTowerVanishing
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-!
# The free resolution of a Čech nerve and its maps to a sheaf

Complete, Theorem II.3.8.2.1, pp. 208–209; Stacks, Tags 01GC and 03FD.

Let `K → P` be an augmented simplicial presheaf of sets on a site. If it is isomorphic to the
augmented Čech nerve of a locally surjective map, then the free abelian sheaves on `K` resolve the
free abelian sheaf on `P` (`quasiIso_augmentation_of_cechNerve`).

Let `I` be an abelian sheaf. We ask that maps to `I` extend along every monomorphism of abelian
sheaves whose cokernel has no torsion (`ExtendsTorsionFree`). Two kinds of sheaves have this
property:

* injective abelian sheaves (`extendsTorsionFree_of_injective`);
* the abelian sheaves which underlie injective sheaves of modules
  (`extendsTorsionFree_of_injective_module`). These need not be injective as abelian sheaves.

For such `I` the maps from the free resolution to `I` form an exact augmented complex
(`quasiIso_sections_of_cechNerve`). The augmentation is the map induced by `K₀ → P`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.SiteCech

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite AlgebraicTopology
open CategoryTheory.SimplicialObject.Augmented
open Stacks.Cohomology.ColimitsOfCohomology

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{w}]

section Resolution

/-- Stacks, Tag 01GC. An augmented simplicial presheaf which is the Čech nerve of a locally
surjective map gives a resolution by free abelian sheaves. -/
theorem quasiIso_augmentation_of_cechNerve {K : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)}
    {P Q : Cᵒᵖ ⥤ Type w} (t : P ⟶ Q) (ht : Presheaf.IsLocallySurjective J t)
    (e : K ≅ (Arrow.mk t).augmentedCechNerve) :
    QuasiIso (freeAbelianSheafAugmentation J K) :=
  (quasiIso_iff_of_arrow_mk_iso _ _ (AlternatingFaceMapComplex.arrowMkεIsoOfIso
    (((SimplicialObject.Augmented.whiskering (Cᵒᵖ ⥤ Type w) (Sheaf J AddCommGrpCat.{w})).obj
      (Presheaf.freeAbelianSheaf J)).mapIso e))).2
    (Presheaf.quasiIso_cechNerveSheafAugmentation J t ht)

variable {J} {K : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)}

/-- The free complex is exact in positive degrees. -/
theorem exactAt_of_quasiIso (h : QuasiIso (freeAbelianSheafAugmentation J K)) (i : ℕ) :
    ((SimplicialObject.freeAbelianSheafComplexFunctor J).obj K.left).ExactAt (i+1) :=
  (quasiIsoAt_iff_exactAt' (freeAbelianSheafAugmentation J K) (i+1)
    (HomologicalComplex.ExactAt.of_isZero
      (HomologicalComplex.isZero_single_obj_X _ 0 _ _ i.succ_ne_zero))).1 (h.quasiIsoAt _)

/-- In degree zero the cokernel of the free complex is the free abelian sheaf on the target. -/
theorem isIso_descOpcycles (h : QuasiIso (freeAbelianSheafAugmentation J K)) :
    IsIso (((SimplicialObject.freeAbelianSheafComplexFunctor J).obj K.left).descOpcycles
      (freeAbelianSheafAugZero J K) 1 (by simp) (d_comp_freeAbelianSheafAugZero J K 1)) := by
  have h₀ : IsIso (HomologicalComplex.opcyclesMap (freeAbelianSheafAugmentation J K) 0) :=
    isIso_opcyclesMap_zero_of_isIso_homologyMap _
      ((quasiIsoAt_iff_isIso_homologyMap _ _).1 (h.quasiIsoAt 0))
  have e : HomologicalComplex.opcyclesMap (freeAbelianSheafAugmentation J K) 0 ≫
      (HomologicalComplex.singleObjOpcyclesSelfIso (ComplexShape.down ℕ) 0
        ((Presheaf.freeAbelianSheaf J).obj K.right)).inv =
      ((SimplicialObject.freeAbelianSheafComplexFunctor J).obj K.left).descOpcycles
        (freeAbelianSheafAugZero J K) 1 (by simp) (d_comp_freeAbelianSheafAugZero J K 1) := by
    rw [← cancel_epi (HomologicalComplex.pOpcycles _ 0),
      HomologicalComplex.p_opcyclesMap_assoc,
      HomologicalComplex.pOpcycles_singleObjOpcyclesSelfIso_inv,
      HomologicalComplex.p_descOpcycles]
    exact freeAbelianSheafAugmentation_f_zero_comp_singleObjXSelf_hom J K
  exact e ▸ inferInstance

/-- The augmentation in degree zero is the cokernel of the first differential. -/
def augZeroIsCokernel (h : QuasiIso (freeAbelianSheafAugmentation J K)) :
    IsColimit (CokernelCofork.ofπ (freeAbelianSheafAugZero J K)
      (d_comp_freeAbelianSheafAugZero J K 1)) :=
  have := isIso_descOpcycles h
  IsColimit.ofIsoColimit
    (((SimplicialObject.freeAbelianSheafComplexFunctor J).obj K.left).opcyclesIsCokernel
      1 0 (by simp))
    (Cofork.ext (asIso (((SimplicialObject.freeAbelianSheafComplexFunctor J).obj
      K.left).descOpcycles (freeAbelianSheafAugZero J K) 1 (ChainComplex.prev ℕ 0)
        (d_comp_freeAbelianSheafAugZero J K 1)))
      (HomologicalComplex.p_descOpcycles _ (freeAbelianSheafAugZero J K) 1
        (ChainComplex.prev ℕ 0) (d_comp_freeAbelianSheafAugZero J K 1)))

/-- The augmentation in degree zero is an epimorphism of abelian sheaves. -/
theorem augZero_epi (h : QuasiIso (freeAbelianSheafAugmentation J K)) :
    Epi (freeAbelianSheafAugZero J K) :=
  Cofork.IsColimit.epi (augZeroIsCokernel h)

end Resolution

section Extension

/-- Maps to the abelian sheaf `I` extend along monomorphisms whose cokernel has no torsion. -/
@[expose] def ExtendsTorsionFree (I : Sheaf J AddCommGrpCat.{w}) : Prop :=
  ∀ (T : ShortComplex (Sheaf J AddCommGrpCat.{w})), T.ShortExact →
    (∀ U, Module.IsTorsionFree ℤ (T.X₃.obj.obj U)) → ∀ a : T.X₁ ⟶ I, ∃ b : T.X₂ ⟶ I, T.f ≫ b = a

variable {J}

/-- Injective abelian sheaves have the extension property. -/
theorem extendsTorsionFree_of_injective (I : Sheaf J AddCommGrpCat.{w}) [Injective I] :
    ExtendsTorsionFree J I := fun T hT _ a =>
  have := hT.mono_f
  ⟨Injective.factorThru a T.f, Injective.comp_factorThru a T.f⟩

/-- The vanishing of the first extension groups gives the extension property. -/
theorem extendsTorsionFree_of_ext [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]
    (I : Sheaf J AddCommGrpCat.{w})
    (h : ∀ Z : Sheaf J AddCommGrpCat.{w}, (∀ U, Module.IsTorsionFree ℤ (Z.obj.obj U)) →
      ∀ e : Ext.{w} Z I 1, e = 0) : ExtendsTorsionFree J I := fun T hT hZ a => by
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hT I (Ext.mk₀ a) (show 1+0 = 1 from rfl)
    (h _ hZ _)
  obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective T.X₂ I).2 y
  exact ⟨b, (Ext.mk₀_bijective T.X₁ I).1 ((Ext.mk₀_comp_mk₀ _ _).symm.trans hy)⟩

end Extension

section Sections

variable {J} {K : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)} {I : Sheaf J AddCommGrpCat.{w}}

/-- Free abelian sheaves have no torsion. -/
theorem freeAbelianSheaf_isTorsionFree (P : Cᵒᵖ ⥤ Type w) (U : Cᵒᵖ) :
    Module.IsTorsionFree ℤ (((Presheaf.freeAbelianSheaf J).obj P).obj.obj U) :=
  ModuleSheafCohomology.isTorsionFree_sheafify J (P ⋙ AddCommGrpCat.free) (fun Y => by
    change Module.IsTorsionFree ℤ (FreeAddCommGroup (P.obj Y))
    exact Module.Flat.isTorsionFree) U

private theorem opcycles_isTorsionFree (h : QuasiIso (freeAbelianSheafAugmentation J K)) :
    ∀ (i : ℕ) (U : Cᵒᵖ), Module.IsTorsionFree ℤ
      ((((SimplicialObject.freeAbelianSheafComplexFunctor J).obj K.left).opcycles i).obj.obj U)
  | 0 => by
    have := isIso_descOpcycles h
    exact ModuleSheafCohomology.isTorsionFree_of_mono J
      (((SimplicialObject.freeAbelianSheafComplexFunctor J).obj K.left).descOpcycles
        (freeAbelianSheafAugZero J K) 1 (by simp) (d_comp_freeAbelianSheafAugZero J K 1))
      (freeAbelianSheaf_isTorsionFree K.right)
  | i+1 => by
    have := (shortExact_opcycles_of_exactAt _ i (exactAt_of_quasiIso h i)).mono_f
    exact ModuleSheafCohomology.isTorsionFree_of_mono J
      (((SimplicialObject.freeAbelianSheafComplexFunctor J).obj K.left).fromOpcycles (i+1) i)
      (freeAbelianSheaf_isTorsionFree (K.left.obj (op (SimplexCategory.mk i))))

/-- The complex of maps from the free resolution to `I` is exact in positive degrees. -/
theorem exactAt_sections (h : QuasiIso (freeAbelianSheafAugmentation J K))
    (hI : ExtendsTorsionFree J I) (i : ℕ) : ((freeAbelianSheafHomCx J K).obj I).ExactAt (i+1) :=
  (ChainComplex.exactAt_homComplexFunctor_obj_succ_iff _ I i).2 fun a =>
    hI _ (shortExact_opcycles_of_exactAt _ i (exactAt_of_quasiIso h i))
      (opcycles_isTorsionFree h i) a

/-- The augmented complex of maps from the free resolution to `I` is exact. The augmentation is
induced by the map from the vertices to the target. -/
theorem quasiIso_sections (h : QuasiIso (freeAbelianSheafAugmentation J K))
    (hI : ExtendsTorsionFree J I) : QuasiIso (freeAbelianSheafEpsNat J K I) :=
  CochainComplex.quasiIso_mkHomFromSingle_zero ((freeAbelianSheafHomCx J K).obj I)
    (freeAbelianSheafEpsZero J K I) (freeAbelianSheafEpsZero_comp_d J K I)
    (isIso_kernelLift_map_op_of_isColimit (preadditiveYoneda.obj I) _ _ _ (augZeroIsCokernel h))
    fun q hq => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
      exact exactAt_sections h hI i

/-- The augmented complex of sections of `I` on a Čech nerve is exact. -/
theorem quasiIso_sections_of_cechNerve {P Q : Cᵒᵖ ⥤ Type w} (t : P ⟶ Q)
    (ht : Presheaf.IsLocallySurjective J t) (e : K ≅ (Arrow.mk t).augmentedCechNerve)
    (hI : ExtendsTorsionFree J I) : QuasiIso (freeAbelianSheafEpsNat J K I) :=
  quasiIso_sections (quasiIso_augmentation_of_cechNerve J t ht e) hI

end Sections

section Modules

universe r

variable {D : Type u} [Category.{v} D] (L : GrothendieckTopology D)
  [HasSheafify L AddCommGrpCat.{max r w}]
  [L.WEqualsLocallyBijective AddCommGrpCat.{max r w}]
  [HasExt.{max r w} (Sheaf L AddCommGrpCat.{max r w})]
  [EnoughInjectives (Sheaf L AddCommGrpCat.{max r w})]

/-- Stacks, Tag 03FD. The abelian sheaf which underlies an injective sheaf of modules has the
extension property. -/
theorem extendsTorsionFree_of_injective_module (R : Sheaf L RingCat.{r})
    (M : SheafOfModules.{max r w} R) [Injective M] :
    ExtendsTorsionFree L ((SheafOfModules.toSheaf R).obj M) :=
  extendsTorsionFree_of_ext _ fun Z hZ e =>
    Stacks.SheafOfModules.ext_eq_zero_of_isTorsionFree.{max r w, w, r} L R M Z hZ 0 e

end Modules

end Masullo.ADIV.PrimeComparison.CrystallineTower.SiteCech
