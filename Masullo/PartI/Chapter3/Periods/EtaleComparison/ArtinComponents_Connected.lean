module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinComponents_Images
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Cohomology
import StacksFrontier.CategoryTheory.Sites.LocallyBijectiveUniverse

/-!
# Degree zero of the Artin comparison on connected spaces

Paper: Complete I.3.5.3.2, p. 103. Compare the actual inverse image
of extensions of degree zero with the constant coefficient map.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinComponents

open CategoryTheory Limits Abelian TopologicalSpace AlgebraicGeometry
open Masullo.ADI.Scholze Masullo.Complete.EtaleToClassicalSite

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Z₁" => AddCommGrpCat.of (ULift ℤ : Type 1)
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

variable {X : Scheme.{0}} (s : X ⟶ pt) (A : Ab₁)
local notation "E" => constantSheaf X.smallEtaleTopology Ab₁
local notation "B" => constantSheaf (Opens.grothendieckTopology (complexPointSpace s)) Ab₁

/-- Constant classes pull back to the same constant via the canonical
coefficient identification. -/
theorem imageClass_constant (f : Z₁ ⟶ A) :
    imageClass s ((E).obj A) 0 (Ext.mk₀.{2} ((E).map f)) =
      Ext.mk₀.{2} ((B).map f ≫ (constantIso s).inv.app A) := by
  change (Ext.mk₀.{2} ((constantIso s).inv.app Z₁)).comp
    (Ext.mapExactFunctor.{2,2} (inverseImage s) (Ext.mk₀.{2} ((E).map f))) (zero_add 0) = _
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  exact congrArg Ext.mk₀ ((constantIso s).inv.naturality f).symm

/-- Degree-zero comparison for all constant abelian coefficients on
a connected scheme with connected complex point space. -/
theorem imageClass_zero [ConnectedSpace X] [ConnectedSpace (complexPointSpace s)] :
    Function.Bijective (imageClass s ((E).obj A) 0) := by
  let u : (Z₁ ⟶ A) → Sheaf.H.{2} ((E).obj A) 0 := fun f => Ext.mk₀ ((E).map f)
  have hu : Function.Bijective u :=
    (Ext.mk₀_bijective _ _).comp
      ((etaleImages X).fullyFaithful (etaleTerminal X) |>.map_bijective Z₁ A)
  have hv : Function.Bijective (fun f : Z₁ ⟶ A =>
      (B).map f ≫ (constantIso s).inv.app A) := by
    let e := Iso.homCongr (Iso.refl ((B).obj Z₁)) ((constantIso s).symm.app A)
    have : (Opens.grothendieckTopology (complexPointSpace s)).WEqualsLocallyBijective Ab₁ :=
      CategoryTheory.wEqualsLocallyBijective_addCommGrpCat_of_essentiallySmall.{1,0,0} _
    have hb := ((opensImages (complexPointSpace s)).fullyFaithful isTerminalTop).map_bijective Z₁ A
    convert e.bijective.comp hb using 1
    funext f
    exact (Category.id_comp _).symm
  have hw : Function.Bijective (imageClass s ((E).obj A) 0 ∘ u) := by
    have h : imageClass s ((E).obj A) 0 ∘ u =
        fun f => Ext.mk₀.{2} ((B).map f ≫ (constantIso s).inv.app A) :=
      funext (imageClass_constant s A)
    rw [h]
    exact (Ext.mk₀_bijective _ _).comp hv
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := hu.surjective x
    obtain ⟨b, rfl⟩ := hu.surjective y
    exact congrArg u (hw.injective h)
  · obtain ⟨a, ha⟩ := hw.surjective z
    exact ⟨u a, ha⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinComponents
