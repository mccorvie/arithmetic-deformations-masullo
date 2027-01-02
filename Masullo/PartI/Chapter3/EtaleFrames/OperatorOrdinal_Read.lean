module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Underlying

/-!
# Singleton marking on the constant comparison

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The augmentation followed by the specified comparison to alternating cochains takes the original coefficient to the degree-zero cochain.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorOrdinal

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Masullo.ADII.Scholze
open scoped Simplicial

attribute [local instance] FintypeCat.fintype

variable {R : Type} [CommRing R]

local notation "Δ" => SimplexCategory
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Dm" => DiscreteAlgebras.embed (RelativeAlgebra.discrete R)
local notation "W" => RelativeAlgebra.functor R
local notation "zi" => FintypeCat.of (Fin 0)
local notation "oi" => FintypeCat.of (Fin 1)
local notation "C₀" => (Functor.const SimplexCategory : Alg ⥤ SimplexCategory ⥤ Alg)
local notation "X₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _)
  (Dm ⋙ SimplexWeights.coefficients zi)

local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "U" => RelativeAlgebra.underlying R
local notation "S₀" => single (ModuleCat R) (ComplexShape.up ℤ) 0
local notation "pt" => FintypeCat.of (Fin 1)
local notation "P" => (Functor.const SimplexCategory : Ch ⥤ SimplexCategory ⥤ Ch)

local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)
local notation "ι" => ComplexShape.embeddingUpNat
local notation "mods" => RelativeAlgebra.modules R
local notation "X" A:max => Functor.obj (mods) (Functor.obj (C₀) A)
local notation "Y" A:max => Functor.obj (W) (Functor.obj (C₀) A)

/-- Agreement with the original coefficient under the singleton comparison. -/
theorem read_augmentation (A : Alg) (o : Cell.Orders)
    (e : W ⋙ ChainAlgebra.evaluation (RS) =
      (Functor.whiskeringRight Δ _ _).obj (U ⋙ S₀) ⋙ (Cell.diagram RS o).toSimplexWeights.total pt)
    (he : RelativeAlgebra.toAlternating R =
      eqToHom e ≫ Functor.whiskerLeft ((Functor.whiskeringRight Δ _ _).obj (U ⋙ S₀))
        ((Cell.diagram RS o).toSimplexTotal pt ⟨0⟩) ≫
        Functor.whiskerLeft (mods) (singletonDiscreteIso R).inv)
    (x : (((Dm).obj A).level pt).X 0) :
    let a := ((augmentation R).app A).app pt ≫
      (RelativeAlgebra.toAlternating R).app ((C₀).obj A)
    (((Alt).obj (X A)).extendXIso ι (ComplexShape.embeddingUpNat_f 0)).hom (a.f 0 x) =
      ((RelativeAlgebra.discrete R).value A pt).hom x := by
  let D := Cell.diagram RS o
  let v := Functor.congr_obj (RelativeAlgebra.discrete_level R pt) A
  have hx : ((eqToHom v).f 0) x = ((RelativeAlgebra.discrete R).value A pt).hom x := by
    have h := RelativeAlgebra.discrete_level_zero R pt A
    rw [eqToHom_app] at h
    exact ConcreteCategory.congr_hom h x
  have hZ : (P).obj ((U ⋙ S₀).obj A) = X A ⋙ S₀ := (const_comp A (U ⋙ S₀)).symm
  have hs := augmentation_simplex D _ (augmentation_point o A) v (X A ⋙ S₀) hZ
    (Functor.congr_obj e ((C₀).obj A))
  dsimp only
  erw [he, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app,
    Functor.whiskerLeft_app, Functor.whiskerLeft_app]
  erw [← Category.assoc (eqToHom _), ← Category.assoc, hs,
    Category.assoc, Category.assoc, comp_f, ModuleCat.comp_apply]
  exact (read_standard (X A) hZ (((eqToHom v).f 0) x)).trans hx

end Masullo.Complete.EInfinity.OperatorOrdinal
