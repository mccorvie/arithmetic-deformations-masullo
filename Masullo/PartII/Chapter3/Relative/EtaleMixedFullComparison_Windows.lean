module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Atlas
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Maps
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Affine

/-!
# Affine crystalline windows for the given smooth morphism
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift
open StacksDraft.Perfect (IsPerfect isPerfect_of_iso)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

open DiagramRoof
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
attribute [local instance 2000] instHasLimitsModule

open PolynomialChange
open AmbientForms (polynomial)
open CrisRoof Opposite DividedPowers

attribute [local instance] CrisNerve.finiteType ModuleCat.hasLimitsOfShape
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "Dn" => truncation (baseEnvelope C (SimplexCategory.len a)) n
local notation "Faces(" ι ")" => {j : Finset ι // j.Nonempty}

variable (C a n)

/-- Paper: Complete II.3.5.2.2, p. 189. The scheme over the PD base via
the given reduction to the base chart. -/
@[expose] def crystallineBase :
    pullback f C.U.hom ⟶ Spec (CommRingCat.of Dn) :=
  pullback.snd f C.U.hom ≫ Spec.map (CommRingCat.ofHom (truncReduction C a.len n))

variable {ι : Type u} (U : ι → (pullback f C.U.hom).Opens)
  (Z : Faces(ι) ⥤ Chart (fibreStructure f C))

local notation "M(" j ")" => Functor.obj (fibreInclusion f C) (Functor.obj Z j)

/-- A labelled affine intersection as a crystalline window. -/
@[expose] def crystallineWindow (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i)))
    (j : Faces(ι)) : Window (A := Dn) (crystallineBase f C a n) U where
  base := CrisNerve.base M(j) a n
  j := (Z.obj j).U.hom
  isOpen := h j
  «over» := by
    change (Z.obj j).U.hom ≫ pullback.snd f C.U.hom ≫
      Spec.map (CommRingCat.ofHom (truncReduction C a.len n)) =
        Spec.map (CommRingCat.ofHom (truncReduction C a.len n) ≫ (M(j)).baseFunctions)
    symm
    exact (Spec.map_comp (CommRingCat.ofHom (truncReduction C a.len n))
      (M(j)).baseFunctions).trans ((congrArg
        (· ≫ Spec.map (CommRingCat.ofHom (truncReduction C a.len n)))
        (M(j)).baseFunctions_map).trans (Category.assoc _ _ _))
  sub := by
    obtain ⟨i, hi⟩ := j.property
    refine ⟨i, ?_⟩
    exact (hr j).le.trans (Set.iInter₂_subset i hi)

variable [Finite ι]

/-- The intersection atlas with its actual closed immersions into
affine crystalline thickenings. -/
@[expose] def crystallineAtlas (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) :
    Atlas (A := Dn) (crystallineBase f C a n) U Faces(ι) :=
  atlas (crystallineWindow f C a n U Z h hr) (fun j ↦ hr j)

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
