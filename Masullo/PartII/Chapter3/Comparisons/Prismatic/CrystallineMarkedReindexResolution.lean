module

public import StacksFrontier.Homology.Perfect.StupidFiltration
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
public import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
public import Mathlib.Algebra.Homology.Factorizations.CM5a

/-!
# Computing a change of indexing category on an injective replacement

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. These are the resolution
formulas of `Finite.deriveDiagram` for an equivalence of diagram categories
and the identity functor on coefficients.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.Reindex

open CategoryTheory CategoryTheory.Limits DerivedCategory HomologicalComplex
open StacksDraft.StupidFiltration
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "upZ" => ComplexShape.up ℤ

variable {D E B : Type*} [Category* D] [Category* E] [Category* B]
  [Abelian D] [Abelian E] [Abelian B] [EnoughInjectives D] [EnoughInjectives E]
  (T : D ⥤ B) [T.Additive]

/-- Compute a derived object using the given map into a complex of injectives. -/
@[expose] def compute {X P : CochainComplex.Plus D} (i : X ⟶ P) (hi : QuasiIso i.hom)
    (hp : ∀ n, Injective (P.obj.X n)) :
    derivedObj T X.obj X.property ≅ Q.obj ((T.mapHomologicalComplex upZ).obj P.obj) := by
  let a : Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj X) ≅
      Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj P) :=
    Plus.ι.preimageIso ((quotientCompQhIso D).app _ ≪≫ asIso (Q.map i.hom) ≪≫
      (quotientCompQhIso D).symm.app _)
  let Y := (HomotopyCategory.Plus.quotient _).obj P
  have := T.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic Y
    (fun n => T.rightAcyclic_of_injective (P.obj.X n))
  exact Plus.ι.mapIso (T.rightDerivedFunctorPlus.mapIso a ≪≫
    (asIso (T.rightDerivedFunctorPlusUnith.app Y)).symm) ≪≫
    T.mapHomologicalComplexQhIso P.property

variable (V : D ⥤ E) [V.Additive] [V.IsEquivalence] (L : E ⥤ B) [L.Additive]
  (t : T ⋙ 𝟭 B ≅ V ⋙ L)

/-- Apply the strict comparison between the two computations on a single
replacement, keeping the factor for the derived identity functor. -/
@[expose] def compareOn {X P : CochainComplex.Plus D} (i : X ⟶ P)
    (hi : QuasiIso i.hom) (hp : ∀ n, Injective (P.obj.X n)) :
    (𝟭 B).mapDerivedCategory.obj (derivedObj T X.obj X.property) ≅
      derivedObj L (V.mapCochainComplexPlus.obj X).obj
        (V.mapCochainComplexPlus.obj X).property := by
  let g := (NatTrans.mapHomologicalComplex t.hom upZ).app P.obj
  have (j : ℤ) : IsIso (g.f j) := inferInstanceAs (IsIso (t.hom.app (P.obj.X j)))
  have : IsIso g := HomologicalComplex.Hom.isIso_of_components g
  let b := compute L (V.mapCochainComplexPlus.map i)
    (quasiIso_map_of_preservesHomology i.hom V) (fun j => V.injective_obj_of_injective (hp j))
  exact (𝟭 B).mapDerivedCategory.mapIso (compute T i hi hp) ≪≫
    (𝟭 B).mapDerivedCategoryFactors.app _ ≪≫ Q.mapIso (asIso g) ≪≫ b.symm

/-- Use the bounded-below replacement chosen by the diagram comparison. -/
@[expose] def compareDerived (X : CochainComplex.Plus D) :
    (𝟭 B).mapDerivedCategory.obj (derivedObj T X.obj X.property) ≅
      derivedObj L (V.mapCochainComplexPlus.obj X).obj
        (V.mapCochainComplexPlus.obj X).property := by
  let n := X.property.choose
  have hn : X.obj.IsStrictlyGE n := X.property.choose_spec
  have res := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective X.obj n
  let P : CochainComplex.Plus D :=
    ⟨res.choose, n, res.choose_spec.choose_spec.choose_spec.choose_spec⟩
  let i : X ⟶ P := ObjectProperty.homMk res.choose_spec.choose
  exact compareOn T V L t i res.choose_spec.choose_spec.choose
    res.choose_spec.choose_spec.choose_spec.choose

end Masullo.ADIV.PrimeComparison.MarkedDescent.Reindex
