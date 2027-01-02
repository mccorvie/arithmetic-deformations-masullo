module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsNerve_Comparison
public import StacksFrontier.Algebra.Homology.MapTotalComplex

/-!
# Change of coefficients for alternating cochains

Paper: Complete I.3.5.3.1, pp. 102–103. The morphism for an additive functor, written on the actual alternating cochain complexes including their extension by zero.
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

variable (Z : CosimplicialObject X)

private theorem differential (n : ℕ) : F.map (((ac X).obj Z).d n (n+1)) =
    ((ac Y).obj (Z ⋙ F)).d n (n+1) := by
  refine (congrArg F.map (CochainComplex.of_d (fun i : ℕ => Z.obj ⦋i⦌)
    (AlternatingCofaceMapComplex.objD Z) n)).trans ?_
  refine Eq.trans ?_ (CochainComplex.of_d (fun i : ℕ => (Z ⋙ F).obj ⦋i⦌)
    (AlternatingCofaceMapComplex.objD (Z ⋙ F)) n).symm
  dsimp only [AlternatingCofaceMapComplex.objD]
  rw [F.map_sum]
  exact Finset.sum_congr rfl fun _ _ => F.map_zsmul

/-- Each cochain component is the identity before extension. -/
@[expose] def mapAlt :
    (ac Y).obj (Z ⋙ F) ≅ (F.mapHomologicalComplex (.up ℕ)).obj ((ac X).obj Z) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    (fun i j hij => by
      obtain rfl : i + 1 = j := hij
      exact (Category.id_comp _).trans ((differential F Z i).trans (Category.comp_id _).symm))

/-- Extension by zero and change of coefficients on alternating cochains. -/
@[expose] def mapChains :
    ((ac Y).obj (Z ⋙ F)).extend emb ≅ (ch F).obj (((ac X).obj Z).extend emb) :=
  (embeddingUpNat.extendFunctor Y).mapIso (mapAlt F Z) ≪≫
    HomologicalComplex.mapHomologicalComplexExtendIso F ((ac X).obj Z) emb

theorem mapChains_f (n : ℕ) : (mapChains F Z).hom.f (n : ℤ) =
    (HomologicalComplex.extendXIso ((ac Y).obj (Z ⋙ F)) emb (i := n) (i' := (n : ℤ)) rfl).hom ≫
    F.map (HomologicalComplex.extendXIso ((ac X).obj Z) emb (i := n) (i' := (n : ℤ)) rfl).inv := by
  have hf : (mapAlt F Z).hom.f n = 𝟙 _ := rfl
  refine (congrArg₂ (· ≫ ·)
    (HomologicalComplex.extendMap_f (mapAlt F Z).hom emb (i := n) (i' := (n : ℤ)) rfl)
    (HomologicalComplex.mapHomologicalComplexExtendIso_hom_f F ((ac X).obj Z) emb
      (i := n) (i' := (n : ℤ)) rfl)).trans ?_
  erw [hf, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
