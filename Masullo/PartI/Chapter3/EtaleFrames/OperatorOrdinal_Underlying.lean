module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Simultaneous

/-!
# The degree-zero coefficient of the augmentation

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The map of underlying complexes reads the original coefficient on the zero-simplex before passing to the derived category.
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

theorem read_standard (X : Δ ⥤ ModuleCat.{0} R)
    (e : (P).obj ((S₀).obj (X.obj ⦋0⦌)) = X ⋙ S₀)
    (x : ((S₀).obj (X.obj ⦋0⦌)).X 0) :
    let t := total (simplexChains R)
    let a := (constComparison (simplexChainsAugmentation R)).app ((S₀).obj (X.obj ⦋0⦌)) ≫
      eqToHom (congrArg t.obj e) ≫ (singletonDiscreteIso R).inv.app X
    (((Alt).obj X).extendXIso ι (ComplexShape.embeddingUpNat_f 0)).hom (a.f 0 x) = x := by
  dsimp only
  rw [← eqToHom_map (total (simplexChains R)) e, comp_f, comp_f,
    ModuleCat.comp_apply, ModuleCat.comp_apply]
  erw [singletonDiscreteIso_inv_f_apply X 0]
  erw [projection_total_map, ModuleCat.comp_apply]
  have h0 : (eqToHom e).app ⦋0⦌ = 𝟙 ((S₀).obj (X.obj ⦋0⦌)) := by
    rw [eqToHom_app]
    exact rfl
  erw [h0, id_f, ModuleCat.id_apply, pow_zero, one_smul]
  exact constComparison_simplexChains_gen ((S₀).obj (X.obj ⦋0⦌)) 0 x (𝟙 ⦋0⦌)

end Masullo.Complete.EInfinity.OperatorOrdinal
