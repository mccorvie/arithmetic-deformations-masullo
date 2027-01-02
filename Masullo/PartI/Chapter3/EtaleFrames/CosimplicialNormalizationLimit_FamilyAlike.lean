module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Alike
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Diagrams
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Equivalences of families

Paper: Complete I.1.6.4.3, p. 46. An equivalence of functors on all parameters gives an
equivalence after currying. This applies in particular to paired diagrams.
-/

public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial SSet
open CartesianMonoidalCategory

namespace Masullo.Complete.EInfinity.SectionLimit

variable {K A D : SSet.{1}}

theorem currying_vertex (f : K ⊗ A ⟶ D) :
    (ihomCurry K A D).app _ ((ihomObj₀Equiv _ _).symm f) =
      (ihomObj₀Equiv _ _).symm (curry f) := by
  have aux (z : ((ihom (K ⊗ A)).obj D) _⦋0⦌) :
      K ◁ lift (𝟙 A) (SSet.const z) ≫ (α_ K A _).inv =
        lift (𝟙 (K ⊗ A)) (SSet.const z) := by
    apply NatTrans.ext
    funext n
    rfl
  apply (Equiv.eq_symm_apply _).2
  rw [ihomObj₀Equiv_app, uncurry_ihomCurry, ← curry_natural_left, ← Category.assoc, aux,
    ← ihomObj₀Equiv_apply, Equiv.apply_symm_apply]

theorem Alike.curried {f g : K ⊗ A ⟶ D} (h : Alike f g) : Alike (curry f) (curry g) := by
  have hi := (mapHomotopyCategory (ihomCurry K A D)).mapIso h.some
  exact ⟨(eqToIso (congrArg HomotopyCategory.mk (currying_vertex f))).symm ≪≫ hi ≪≫
    eqToIso (congrArg HomotopyCategory.mk (currying_vertex g))⟩

theorem Alike.families {S J E : Type 1} [Category.{0} S] [Category.{0} J] [Category.{0} E]
    {f g : nerve E ⟶ D} (h : Alike f g) (G : S ⥤ J ⥤ E) :
    Alike (CAlgEndpoint.families G f) (CAlgEndpoint.families G g) :=
  (h.pre (CAlgEndpoint.pairing G)).curried

end Masullo.Complete.EInfinity.SectionLimit
