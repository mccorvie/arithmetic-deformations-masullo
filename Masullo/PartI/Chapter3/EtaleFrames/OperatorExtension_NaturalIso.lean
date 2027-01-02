module

public import TauCeti.AlgebraicTopology.SimplicialSet.HoFunctorIhom

/-!
# The natural isomorphism on homotopy categories

Apply the comparison between the homotopy category of a diagram category and diagrams of homotopy categories to a given equivalence.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory SSet SSet.HomotopyCategory
open scoped Simplicial

variable {K X : SSet.{u}} {F H : K ⟶ X}

local notation "point(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)

/-- Natural isomorphism induced by a coherent equivalence of diagrams. -/
def comparisonIso {d : Edge point(F) point(H)} (h : d.IsEquivalence) :
    mapHomotopyCategory F ≅ mapHomotopyCategory H :=
  letI := h.isIso_homotopyCategoryHomMk
  (eqToIso (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm F)).symm ≪≫
    (ihomHoFunctor K X).mapIso (asIso (homMk d)) ≪≫
    eqToIso (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm H)

/-- The underlying map uses the given coherent edge, with the two
canonical identifications of the homotopy functors at its ends. -/
theorem comparisonIso_hom {d : Edge point(F) point(H)} (h : d.IsEquivalence) :
    (comparisonIso h).hom =
      eqToHom (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm F).symm ≫
        (ihomHoFunctor K X).map (homMk d) ≫
          eqToHom (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm H) := by
  rfl

theorem invert_transfer [Quasicategory X] {d : Edge point(F) point(H)} (h : d.IsEquivalence)
    {x y : K _⦋0⦌} (e : Edge x y) (he : (e.map F).IsEquivalence) :
    (e.map H).IsEquivalence :=
  (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr
    ((NatIso.isIso_map_iff (comparisonIso h) (homMk e)).mp he.isIso_homotopyCategoryHomMk)

end Masullo.Complete.EInfinity.OperatorDescent
