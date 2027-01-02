module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Augmentation

/-!
# The comparison on ordinary cochains

Paper: Complete I.3.5.3.1, pp. 102–103. The formula on the edge in complex degree zero gives the square for coefficient maps.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

open ComplexShape HomologicalComplex₂.TotalMap

variable {X Y : Type*} [Category* X] [Category* Y] [Abelian X] [Abelian Y] (F : X ⥤ Y) [F.Additive]

local notation "Ch" B:max => CochainComplex B ℤ
local notation "ac" B:max => alternatingCofaceMapComplex B
local notation "ch" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "emb" => ComplexShape.embeddingUpNat

variable [∀ x : CosimplicialObject (CochainComplex X ℤ), (cechDouble.obj x).HasTotal (up ℤ)]
    [∀ y : CosimplicialObject (CochainComplex Y ℤ), (cechDouble.obj y).HasTotal (up ℤ)]
    [∀ x : CosimplicialObject (CochainComplex X ℤ), (mapBicomplex F (cechDouble.obj x)).HasTotal (up ℤ)]


variable {Z : CosimplicialObject (CochainComplex X ℤ)} {W : CosimplicialObject X}
    (a : degreeZero.obj W ⟶ Z)

/-- The value on ordinary sections, before placing them in degree zero. -/
@[expose] def onZero (n : ℕ) : W.obj ⦋n⦌ ⟶ (Z.obj ⦋n⦌).X 0 :=
  (HomologicalComplex.singleObjXSelf (up ℤ) 0 (W.obj ⦋n⦌)).inv ≫ (a.app ⦋n⦌).f 0

/-- The map to the total complex through the degree-zero row. -/
@[expose] def edge : ((ac X).obj W).extend emb ⟶ cechTotal.obj Z :=
  (degreeZeroTotal W).hom ≫ cechTotal.map a

theorem edge_f (n : ℕ) : (edge a).f (n : ℤ) =
    (HomologicalComplex.extendXIso ((ac X).obj W) emb (i := n) (i' := (n : ℤ)) rfl).hom ≫
    onZero a n ≫ entry Z 0 n (n : ℤ) (by simp) := by
  have h := entry_map a 0 n (n : ℤ) (by simp)
  have e : (degreeZeroTotal W).hom.f (n : ℤ) =
      (HomologicalComplex.extendXIso ((ac X).obj W) emb (i := n) (i' := (n : ℤ)) rfl).hom ≫
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 (W.obj ⦋n⦌)).inv ≫
        entry (degreeZero.obj W) 0 n (n : ℤ) (by simp) := degreeZeroTotal_hom_f W n
  change (degreeZeroTotal W).hom.f (n : ℤ) ≫ (cechTotal.map a).f (n : ℤ) = _
  erw [e, Category.assoc, Category.assoc, h, onZero, Category.assoc]
  rfl

variable (a' : degreeZero.obj (W ⋙ F) ⟶ Z ⋙ ch F)

theorem edge_across (h : ∀ n, onZero a' n = F.map (onZero a n)) :
    edge a' ≫ totalAcross F Z = (mapChains F W).hom ≫ (ch F).map (edge a) := by
  refine extend_hom_ext fun n => ?_
  change (edge a').f (n : ℤ) ≫ (totalAcross F Z).f (n : ℤ) =
    (mapChains F W).hom.f (n : ℤ) ≫ F.map ((edge a).f (n : ℤ))
  erw [edge_f, edge_f, mapChains_f, Category.assoc, Category.assoc, entry_across, h,
    Category.assoc, ← F.map_comp, ← F.map_comp, Iso.inv_hom_id_assoc]
  rfl

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
