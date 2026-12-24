module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Factor
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Nullary

/-! # Cohomology of the injection bar as a graded algebra -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂ Opposite
open AlgebraicTopology AlgebraicTopology.DoldKan SimplicialShuffle
open Masullo.ADII.Higher BarrattEccles InjectionBar InjectionBar.Element External Equiv
open scoped Mixed DoldKan Simplicial TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

namespace RealizationBE
variable {R : CommRingCat.{0}}
local notation "C" => CochainComplex (ModuleCat R : Type 1) ℤ

variable (A : ChainAlgebra R)
local notation "pt" => FintypeCat.of (Fin 1)
local notation "ord" n => FintypeCat.of (Fin n)
local notation "G₀" => constantFlag 0 ⦋0⦌
local notation "X" => replacement A
local notation "V" => Functor.obj (realization R) A

private theorem cancel_alignment (n : ℤ) :
    Function.Injective (homologyMap (alignment (V)).hom n) := by
  apply (ModuleCat.mono_iff_injective _).mp
  infer_instance

/-- The binary operation on the bar induces the external product internalized
by either singleton inclusion. -/
theorem singleton_product (p q : ℤ)
    (b : (A.level pt).homology p) (d : (A.level pt).homology q) :
    homologyMap (singleton A) (p+q) (singletonProduct A p q b d) =
      (realizationBEAlgebra A).product p q
        (homologyMap (singleton A) p b) (homologyMap (singleton A) q d) := by
  obtain ⟨x,hx⟩ := exists_rep b
  obtain ⟨y,hy⟩ := exists_rep d
  apply cancel_alignment A (p+q)
  erw [← ModuleCat.comp_apply, ← singleton_factor]
  apply (singletonToRealization_entry A ((word _ _).symm (fun _ ↦ 1)) p q hx hy).unique
  have h := ((realizationBEAlgebra A).product_rep p q
    (hx.map (singleton A)) (hy.map (singleton A))).map (alignment (V)).hom
  erw [singleton_binary] at h
  erw [vertices_factor, comp_f, ModuleCat.comp_apply]
  exact h

private theorem erase_alignment {Z W : C} (f g : Z ⟶ W) (a : W ≅ W)
    (h : homologyMap (f ≫ a.hom) 0 = homologyMap (g ≫ a.hom) 0) :
    homologyMap f 0 = homologyMap g 0 := by
  rw [homologyMap_comp, homologyMap_comp] at h
  exact (cancel_mono _).mp h

/-- The singleton unit agrees with the actual nullary operation after passage
to cohomology, by the edge from the empty set to a singleton. -/
theorem singleton_unit :
    homologyMap (singleton A) 0 (singletonUnit A) = (realizationBEAlgebra A).unit := by
  let v : Fin 0 ↪ Fin 1 := Function.Embedding.ofIsEmpty
  have h := vertex_rename A v 0
  have he : homologyMap (ι A G₀ ≫ includeZero X) 0 =
      homologyMap (A.rename (I := ord 0) (J := pt) v ≫ singleton A) 0 := by
    apply erase_alignment _ _ (alignment (V))
    unfold singleton
    erw [Category.assoc, Category.assoc, Category.assoc]
    erw [vertices_factor] at h
    exact h
  rw [singletonUnit, ← ModuleCat.comp_apply, ← homologyMap_comp]
  erw [← he]
  apply ((emptyClass_rep A).map _).unique
  erw [← unit_empty]
  exact (realizationBEAlgebra A).unit_rep

end RealizationBE

open RealizationBE
variable {R : CommRingCat.{0}}

/-- Paper: Complete I.1.6.4.3, p. 46. Comparison of the independently
defined products by the inclusion of the singleton summand. -/
@[expose] def singletonBEGraded (A : ChainAlgebra R) :
    GradedProduct.Equivalence (singletonGraded A) (realizationBEAlgebra A).graded where
  iso n := @asIso _ _ _ _ (homologyMap (RealizationBE.singleton A) n)
    ((quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp (singleton_quasiIso A) n))
  one := singleton_unit A
  mul := singleton_product A

open AlgebraicGeometry Masullo.ADII.Hab Masullo.Complete.CrystallineSite.Comparison

/-- The given product on global singleton cohomology is the bar product. -/
theorem globalBE_product (Y : Scheme.{0}ᵒᵖ) (p q : ℤ)
    (x : ((globalAlgebra.obj Y).level (FintypeCat.of (Fin 1))).homology p)
    (y : ((globalAlgebra.obj Y).level (FintypeCat.of (Fin 1))).homology q) :
    ((singletonBEGraded (globalAlgebra.obj Y)).iso (p+q)).hom (globalProduct Y p q x y) =
      (realizationBEAlgebra (globalAlgebra.obj Y)).product p q
        (((singletonBEGraded (globalAlgebra.obj Y)).iso p).hom x)
        (((singletonBEGraded (globalAlgebra.obj Y)).iso q).hom y) :=
  singleton_product _ p q x y

end Masullo.Complete.EInfinity
