module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Change

/-!
# The comparison on the augmentation

Paper: Complete I.3.5.3.1, pp. 102–103. The total-complex comparison has the expected formula on every entry. On the edge in cosimplicial degree zero this proves compatibility with the augmentation.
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


variable (Z : CosimplicialObject (CochainComplex X ℤ))

/-- Canonical inclusion of the bidegree (p,n) term in the total complex. -/
@[expose] def entry (p : ℤ) (n : ℕ) (k : ℤ) (h : p + (n : ℤ) = k) :
    (Z.obj ⦋n⦌).X p ⟶ (cechTotal.obj Z).X k :=
  (cechDoubleTerm Z p n).inv ≫ (cechDouble.obj Z).ιTotal (up ℤ) p (n : ℤ) k h

theorem entry_across (p : ℤ) (n : ℕ) (k : ℤ) (h : p + (n : ℤ) = k) :
    entry (Z ⋙ ch F) p n k h ≫ (totalAcross F Z).f k = F.map (entry Z p n k h) :=
  (Category.assoc _ _ _).trans (totalAcross_f F Z p n k h)

variable {Z} {Z' : CosimplicialObject (CochainComplex X ℤ)}

theorem entry_map (a : Z ⟶ Z') (p : ℤ) (n : ℕ) (k : ℤ) (h : p + (n : ℤ) = k) :
    entry Z p n k h ≫ (cechTotal.map a).f k = (a.app ⦋n⦌).f p ≫ entry Z' p n k h := by
  unfold entry
  erw [Category.assoc, HomologicalComplex₂.ιTotal_map _ _ (cechDouble.map a) (up ℤ),
    ← Category.assoc, cechDoubleTerm_naturality, Category.assoc]

variable {K : CochainComplex X ℤ} (a : (Functor.const SimplexCategory).obj K ⟶ Z)
    (a' : (Functor.const SimplexCategory).obj ((ch F).obj K) ⟶ (Z ⋙ ch F))

theorem augmentation_across
    (h : ∀ p, (a'.app ⦋0⦌).f p = F.map ((a.app ⦋0⦌).f p)) :
    cechAugment a' ≫ totalAcross F Z = (ch F).map (cechAugment a) := by
  refine HomologicalComplex.hom_ext _ _ fun p => ?_
  change (cechAugment a').f p ≫ (totalAcross F Z).f p = F.map ((cechAugment a).f p)
  erw [cechAugment_f, cechAugment_f, Category.assoc, Category.assoc, totalAcross_f, h, ← F.map_comp]
  rfl

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
