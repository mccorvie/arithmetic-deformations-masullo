module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Normalized

/-!
# Naturality of the comparison with normalized cochains

Paper: Complete I.1.6.3.1 and I.1.6.4.3, pp. 43 and 46.
The comparison to the complex of strings commutes strictly with
every morphism of cosimplicial commutative algebras.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim

open CategoryTheory Finset Masullo.Foundations.ChartSite
open scoped Simplicial

variable {R : Type} [CommRing R]
  {A B : CosimplicialObject (CommAlgCat.{0} R)} (f : A ⟶ B)

/-- The cosimplicial module map induced by an algebra map. -/
@[expose] def moduleArrow : modules A ⟶ modules B :=
  Functor.whiskerRight f
    (forget₂ (CommAlgCat.{0} R) (AlgCat.{0} R) ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R))

/-- The same morphism as a map of strict systems concentrated in degree zero. -/
@[expose] def zeroArrow : System.Hom (zeroSystem (modules A)) (zeroSystem (modules B)) :=
  System.homOfNatTrans (Functor.whiskerRight (moduleArrow f) (inZero R))

private theorem natural_val (n : ℕ) (x : normalized A n) (κ : ComposableArrows SimplexCategory n) :
    ((modules B).map (lastVertices (n := ⦋n⦌) κ)).hom (normMap f n x).val =
      ((moduleArrow f).app (κ.obj (Fin.last n))).hom
        (((modules A).map (lastVertices (n := ⦋n⦌) κ)).hom x.val) :=
  (ConcreteCategory.congr_hom ((moduleArrow f).naturality (lastVertices (n := ⦋n⦌) κ)) x.val).symm

theorem algebraToLim_natural (f : A ⟶ B) :
    (totalization R).map f ≫ algebraToLim B =
      algebraToLim A ≫ System.limMap (zeroArrow f) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  cases i with
  | negSucc n =>
    have hn : Subsingleton (((totalization R).obj A).X (Int.negSucc n)) :=
      moduleTotalization_subsingleton (modules A) n
    rw [hn.elim z 0, map_zero, map_zero]
  | ofNat n =>
    obtain ⟨x, rfl⟩ := (cochain A n).surjective z
    change ((algebraToLim B).f n).hom (((totalization R).map f).f n (cochain A n x)) =
      ((System.limMap (zeroArrow f)).f n).hom (((algebraToLim A).f n).hom (cochain A n x))
    rw [cochain_natural]
    refine zero_ext (modules B) (m := n) fun κ ↦ ?_
    refine (normalizedToLim_apply (modules B) n (normMap f n x) κ).trans ?_
    let u := (moduleArrow f).app (κ.obj (Fin.last n))
    refine Eq.trans ?_ (congrArg (((inZero R).map u).f 0).hom
      (normalizedToLim_apply (modules A) n x κ)).symm
    rw [map_zsmul_unit, zeroAt_natural, natural_val]

end Masullo.Complete.EInfinity.Holim
