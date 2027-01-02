module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellTransport

/-!
# Transport respects changes of the coefficients and the finite index
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Cell

variable {R S : Type} [CommRing R] [CommRing S]
variable {I : Type} [Fintype I] (φ : R →+* S) (r : LinearOrder I)

local notation "Res" => (ModuleCat.restrictScalars φ : (ModuleCat S : Type 1) ⥤ (ModuleCat R : Type 1))
local notation "W" T:max => cellWeight T r

open CochainComplex.HomComplex

local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "UC" t:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars t) (ComplexShape.up ℤ)
variable {X : SimplexCategory ⥤ Ch R} {Y : SimplexCategory ⥤ Ch S}
variable (u : X ⟶ Y ⋙ UC φ)

theorem transport_map {X' : SimplexCategory ⥤ Ch R} {Y' : SimplexCategory ⥤ Ch S}
    (v : X' ⟶ Y' ⋙ UC φ) (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ b, f.app b ≫ v.app b = u.app b ≫ (UC φ).map (g.app b)) :
    (total (W R)).map f ≫ transport φ r v =
      transport φ r u ≫ (UC φ).map ((total (W S)).map g) := by
  apply Hom.ext
  funext p
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  change move φ r v p (((total (W R)).map f).f p x) =
    ((total (W S)).map g).f p (move φ r u p x)
  apply ext φ r
  intro i j e b z
  rw [move_apply, projection_total_map, projection_total_map]
  change (v.app b).f j ((f.app b).f j (projection (W R) X p i j e b x z)) =
    (g.app b).f j (projection (W S) Y p i j e b (move φ r u p x) ((incl φ r i).app b z))
  rw [move_apply]
  exact ConcreteCategory.congr_hom (congrArg (fun k => k.f j) (h b))
    (projection (W R) X p i j e b x z)

theorem transport_precomp {J : Type} [Fintype J] (s : LinearOrder J) (a : I ↪ J) :
    (precomp (restrictWeight R r s a)).app X ≫ transport φ s u =
      transport φ r u ≫ (UC φ).map ((precomp (restrictWeight S r s a)).app Y) := by
  apply Hom.ext
  funext p
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  change move φ s u p (((precomp (restrictWeight R r s a)).app X).f p x) =
    ((precomp (restrictWeight S r s a)).app Y).f p (move φ r u p x)
  apply ext φ s
  intro i j e b z
  rw [move_apply, projection_precomp, projection_precomp]
  change (u.app b).f j (projection (W R) X p i j e b x
    (((restrictWeight R r s a).f i).app b z)) = projection (W S) Y p i j e b (move φ r u p x)
      (((restrictWeight S r s a).f i).app b ((incl φ s i).app b z))
  rw [← incl_restrict_apply, move_apply]

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
