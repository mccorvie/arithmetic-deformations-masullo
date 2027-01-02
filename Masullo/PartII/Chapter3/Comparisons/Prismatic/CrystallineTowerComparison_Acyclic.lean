module

public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.ModuleCohomology
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.LocalizedSiteCohomology
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.StandardCoverAcyclicity
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.ModuleCohomologyComparison
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.QuasicoherentOfCrystal

/-!
# Modules without higher cohomology on an affine thickening

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `V` be an object of a small crystalline site. We consider the sheaves of modules `N` whose
cohomology over `V` vanishes in all positive degrees.

* Injective sheaves of modules have this property (`sectionAcyclic_injective`).
* The structure sheaf has it if the thickening `V` is affine (`sectionAcyclic_unit`). This is
  Stacks, Tag 07JJ.
* In a short exact sequence whose first two terms have it, the third has it too
  (`sectionAcyclic_quotient`), and the sections over `V` map onto the sections of the quotient
  (`sectionAcyclic_surjective`).
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open Crystalline Crystalline.GlobalCrystallineSituation
open Crystalline.GlobalCrystallineSituation.SmallSite
open Stacks.Cohomology.FreeYonedaUnivLE
open Stacks.SheafOfModules (uliftUnit)

universe u

variable {S : GlobalCrystallineSituation.{u}}

attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat

/-- The sheaves of modules whose cohomology over the object `V` vanishes in positive degrees. -/
@[expose] def SectionAcyclic (V : CrystallineThickening S) : ObjectProperty (ModuleSheaf S) :=
  fun N => ∀ q : ℕ, IsZero ((overCohomologyFunctor S V (q+1)).obj
    ((restrictToOver S V).obj ((toAbelianSheaf S).obj N)))

-- The free abelian sheaf on `V`. Maps out of it are the sections over `V`.
private def freeAt (V : CrystallineThickening S) :
    Sheaf (smallTopology S) AddCommGrpCat.{u+1} :=
  (freeYoneda.{u+1} (smallTopology S)).obj V

private theorem acyclic_iff (V : CrystallineThickening S) (N : ModuleSheaf S) :
    SectionAcyclic V N ↔
      ∀ q : ℕ, Subsingleton (Ext.{u+1} (freeAt V) ((toAbelianSheaf S).obj N) (q+1)) := by
  refine forall_congr' fun q => ?_
  let e := overCohomologyIsoRightDerivedSections S V ((toAbelianSheaf S).obj N) (q+1) ≪≫
    (cohomologyPresheafObjIsoRightDerivedSectionsOfEnoughInjectives.{u+1}
      (smallTopology S) ((toAbelianSheaf S).obj N) (q+1) V).symm
  exact e.isZero_iff.trans AddCommGrpCat.isZero_iff_subsingleton

/-- Injective sheaves of modules have no higher cohomology over any object. -/
theorem sectionAcyclic_injective (V : CrystallineThickening S) (N : ModuleSheaf S)
    [Injective N] : SectionAcyclic V N := by
  refine (acyclic_iff V N).mpr fun q => ⟨fun a b => ?_⟩
  have h (e : Ext.{u+1} (freeAt V) ((toAbelianSheaf S).obj N) (q+1)) : e = 0 :=
    Stacks.SheafOfModules.ext_eq_zero_of_isTorsionFree.{u+1, u+1, u, u, u+1}
      (smallTopology S) (structureSheaf S) N _
      (ModuleSheafCohomology.isTorsionFree_sheafify (smallTopology S)
        (uliftYoneda.{u+1}.obj V ⋙ AddCommGrpCat.free) (fun A => by
          change Module.IsTorsionFree ℤ (FreeAddCommGroup (ULift.{u+1} (A.unop ⟶ V)))
          exact Module.Flat.isTorsionFree)) q e
  rw [h a, h b]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The structure sheaf has no higher cohomology over
an affine thickening. This is Stacks, Tag 07JJ. -/
theorem sectionAcyclic_unit (V : CrystallineThickening S)
    (hV : IsAffine V.obj.thickening.target.scheme) :
    SectionAcyclic V (uliftUnit.{u+1} (structureSheaf S)) := fun q =>
  isZero_overCohomology_abelianSheaf_of_isAffine (SheafOfModules.unit (structureSheaf S))
    (isLocallyQuasiCoherent_of_isQuasicoherentOnSite _
      (SheafOfModules.isQuasicoherentOnSite_unit _)) V (Or.inl hV) (q+1) q.succ_pos

private theorem underlying_shortExact {X : ShortComplex (ModuleSheaf S)} (hX : X.ShortExact) :
    (X.map (toAbelianSheaf S)).ShortExact := hX.map_of_exact (toAbelianSheaf S)

/-- The quotient of two sheaves without higher cohomology over `V` has none. -/
theorem sectionAcyclic_quotient (V : CrystallineThickening S) {X : ShortComplex (ModuleSheaf S)}
    (hX : X.ShortExact) (h₁ : SectionAcyclic V X.X₁) (h₂ : SectionAcyclic V X.X₂) :
    SectionAcyclic V X.X₃ := by
  rw [acyclic_iff] at h₁ h₂ ⊢
  refine fun q => ⟨fun a b => ?_⟩
  have h (e : Ext.{u+1} (freeAt V) ((toAbelianSheaf S).obj X.X₃) (q+1)) : e = 0 := by
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ (underlying_shortExact hX) e
      (show q+1+1 = q+2 from rfl) ((h₁ (q+1)).elim _ _)
    rw [← hy, (h₂ q).elim y 0, Ext.zero_comp]
  rw [h a, h b]

private theorem surjective_of_ext (V : CrystallineThickening S)
    {X : ShortComplex (Sheaf (smallTopology S) AddCommGrpCat.{u+1})} (hX : X.ShortExact)
    (h₁ : Subsingleton (Ext.{u+1} (freeAt V) X.X₁ 1)) :
    Function.Surjective (X.g.hom.app (op V)) := by
  intro s
  let t : freeAt V ⟶ X.X₃ := (sectionsEquiv.{u+1} V _).symm s
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hX (Ext.mk₀ t)
    (show 0+1 = 1 from rfl) (h₁.elim _ _)
  obtain ⟨k, rfl⟩ := (Ext.mk₀_bijective (freeAt V) X.X₂).2 y
  have e : k ≫ X.g = t :=
    (Ext.mk₀_bijective (freeAt V) X.X₃).1 ((Ext.mk₀_comp_mk₀ _ _).symm.trans hy)
  refine ⟨sectionsEquiv.{u+1} V _ k, ?_⟩
  refine (sectionsEquiv_naturality.{u+1} V k X.g).symm.trans ?_
  exact (congrArg (sectionsEquiv.{u+1} V _) e).trans
    ((sectionsEquiv.{u+1} V _).apply_symm_apply s)

/-- If the kernel of an epimorphism has no higher cohomology over `V`, then the map is surjective
on the sections over `V`. -/
theorem sectionAcyclic_surjective (V : CrystallineThickening S) {X : ShortComplex (ModuleSheaf S)}
    (hX : X.ShortExact) (h₁ : SectionAcyclic V X.X₁) (s : X.X₃.val.obj (op V)) :
    ∃ t : X.X₂.val.obj (op V), X.g.val.app (op V) t = s :=
  surjective_of_ext V (underlying_shortExact hX) ((acyclic_iff V X.X₁).mp h₁ 0) s

end Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation
