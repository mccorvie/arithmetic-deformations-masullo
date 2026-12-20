module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Koszul
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Models
public import Mathlib.Algebra.Homology.Functor

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.First
open AlgebraicGeometry CategoryTheory Limits Opposite Masullo.PartII.Chapter2
open SimplexCategory AlgebraicTopology HomologicalComplex
open scoped Classical Simplicial
attribute [local instance] HasDerivedCategory.standard
universe u
section
variable {W V : Type*} [Category* W] [Category* V] [Abelian V]

/-- A family of quasi-isomorphisms gives an isomorphism after localization. -/
public def invert {K L : W ⥤ CochainComplex V ℕ}
    (a : K ⟶ L) (ha : ∀ w, QuasiIso (a.app w)) :
    K ⋙ Extension.localize V ≅ L ⋙ Extension.localize V := by
  let m := Functor.whiskerRight a (Extension.localize V)
  have : ∀ w, IsIso (m.app w) := fun w => Extension.inverts _ (ha w)
  have : IsIso m := NatIso.isIso_of_isIso_app m
  exact asIso m

private def invertComplex {K L : CochainComplex (W ⥤ V) ℕ}
    (a : K ⟶ L) (ha : QuasiIso a) :
    K.asFunctor ⋙ Extension.localize V ≅ L.asFunctor ⋙ Extension.localize V :=
  invert (complexOfFunctorsToFunctorToComplex.map a) (fun w =>
    (HomologicalComplex.quasiIso_iff_evaluation a).mp ha w)

private theorem alternating_d {B : Type*} [Category* B] [Abelian B]
    (L : SimplexCategory ⥤ B) (n : ℕ) :
    ((alternatingCofaceMapComplex B).obj L).d n (n+1) = AlternatingCofaceMapComplex.objD L n := by
  exact CochainComplex.of_d (fun k => L.obj ⦋k⦌) _ n

private def evaluate (L : SimplexCategory ⥤ W ⥤ V) :
    L.flip ⋙ alternatingCofaceMapComplex V ≅
      ((alternatingCofaceMapComplex (W ⥤ V)).obj L).asFunctor :=
  NatIso.ofComponents (fun w =>
    HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
      intro i j h
      change i+1 = j at h
      subst j
      change 𝟙 _ ≫ (((alternatingCofaceMapComplex (W ⥤ V)).obj L).d i (i+1)).app w =
        ((alternatingCofaceMapComplex V).obj (L.flip.obj w)).d i (i+1) ≫ 𝟙 _
      erw [Category.id_comp, Category.comp_id, alternating_d, alternating_d,
        AlternatingCofaceMapComplex.objD, AlternatingCofaceMapComplex.objD,
        NatTrans.app_sum]
      simp only [NatTrans.app_zsmul]
      rfl)) (by
        intro w w' b
        apply HomologicalComplex.hom_ext
        intro i
        exact (Category.comp_id _).trans (Category.id_comp _).symm)

private theorem presented [HasCountableCoproducts (W ⥤ V)]
    {L : ℕ → SimplexCategory ⥤ W ⥤ V} (D : Alternating.SlotDifferential L)
    (h : ∀ n, QuasiIso (D.constants n)) :
    Nonempty ((L 0).flip ⋙ alternatingCofaceMapComplex V ⋙ Extension.localize V ≅
      (D.forms 0).asFunctor ⋙ Extension.localize V) := by
  obtain ⟨Z,a,b,ha,hb⟩ := D.span h
  exact ⟨Functor.isoWhiskerRight (evaluate _) (Extension.localize V) ≪≫
    invertComplex a ha ≪≫ (invertComplex b hb).symm⟩
end

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)

/-- The Čech–Alexander complex computes the first-vertex complex of a
single presentation, naturally in the chart and the stratification. -/
public theorem presentation :
    Nonempty (Adic.pdDiagram f N ⋙ Descent.alexander f ⋙ Extension.localize _ ≅
      ((differential f N).extend.forms 0).asFunctor ⋙ Extension.localize _) :=
  presented (differential f N).extend (poincare f N)

end Masullo.ADIV.UncompletedCoefficientComparison.First
