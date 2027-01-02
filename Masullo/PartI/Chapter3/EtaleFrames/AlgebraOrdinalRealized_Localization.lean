module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalRealized_Change

/-!
# Localization reads each cochain map

Paper: Complete I.3.5.5.1, pp. 107–108. The reading from the singleton fibre is compared with the actual derived-category functor on all complexes, simultaneously on objects and maps.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U


local notation "H" w:max => hm (ℒ w)

open TauCeti CAlgEndpoint CategoryOfOperators DiscreteResolution
open Masullo.ADII.Affine.DerivedPilot (intoNerve)
variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
local notation "M" φ:max τ:max => homMk (mapTransformation φ τ)

open AlgebraTotalization
attribute [local instance] HasDerivedCategory.standard
variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Q" => toSingleton R
local notation "Δ" => oneToDerived (CommRingCat.of R)
local notation "st" => CAlgEndpoint.singletonIso R (And.right (TotalLoc.endpoint R))
local notation "L" => (DerivedCategory.Q : Ch ⥤ DerivedCategory (ModuleCat R : Type 1))

/-- The comparison for the whole family of complexes. -/
@[expose] def seeChains (F : C ⥤ Ch) :
    diagram (nerveMap F ≫ Q) ⋙ (Δ) ≅ F ⋙ (L) :=
  Functor.isoWhiskerRight (readChange F (Q)) (Δ) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (st)

theorem seeChains_hom (F : C ⥤ Ch) (Z : C) :
    (seeChains R F).hom.app Z =
      (Δ).map ((readChange F (Q)).hom.app Z) ≫ (st).hom.app (F.obj Z) := by
  change _ ≫ 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  rfl

private theorem see_square {S T U : Type*} [Category* S] [Category* T] [Category* U]
    (F : S ⥤ T) (G : T ⥤ U) (L₀ : S ⥤ U) (i : F ⋙ G ≅ L₀)
    {x y : S} {m n : T} (a : x ⟶ y) {g : m ⟶ n} {f : m ⟶ F.obj x} {k : n ⟶ F.obj y}
    (h : g ≫ k = f ≫ F.map a) :
    G.map g ≫ G.map k ≫ i.hom.app y = (G.map f ≫ i.hom.app x) ≫ L₀.map a := by
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h,
    CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (G.map f ≫ ·) (i.hom.naturality a)

theorem see_natural {F G : C ⥤ Ch} (a : F ⟶ G) :
    Functor.whiskerRight (readMap (M (Q) a)) (Δ) ≫ (seeChains R G).hom =
      (seeChains R F).hom ≫ Functor.whiskerRight a (L) := by
  have := TotalLoc.quasicategory_singleton R
  apply NatTrans.ext
  funext Z
  have h := NatTrans.congr_app (read_mapTransformation (Q) a) Z
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app] at h
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerRight_app,
    seeChains_hom, seeChains_hom]
  exact see_square (diagram (Q)) (Δ) (L) (st) (a.app Z) h

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
