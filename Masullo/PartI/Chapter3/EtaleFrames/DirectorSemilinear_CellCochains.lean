module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellBoundary
public import Masullo.PartI.Chapter1.TaylorModel.Weights.WeightedPairing

/-!
# Scalar extension on cochains with cellular weights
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

private def onTerm (j : ℤ) : ((transpose R).obj X).X j ⟶ ((transpose S).obj Y).X j ⋙ Res where
  app b := (u.app b).f j
  naturality _ _ g := congrArg (fun f => f.f j) (u.naturality g)

/-- Extend a natural cochain from the generating cells, evaluating the given
semilinear transformation on its values. -/
def move (p : ℤ) (x : ((total (W R)).obj X).X p) : ((total (W S)).obj Y).X p :=
  Cochain.mk (F := W S) (G := (transpose S).obj Y) (n := p) fun i j h =>
    linearize φ r (Z := ((transpose S).obj Y).X j) (Cochain.v x i j h ≫ onTerm φ u j)

theorem move_apply (p : ℤ) (x : ((total (W R)).obj X).X p)
    (i j : ℤ) (h : i + p = j) (b : SimplexCategory) (z : ((W R).X i).obj b) :
    projection (W S) Y p i j h b (move φ r u p x) ((incl φ r i).app b z) =
      (u.app b).f j (projection (W R) X p i j h b x z) :=
  linearize_apply φ r (Z := ((transpose S).obj Y).X j)
    (Cochain.v x i j h ≫ onTerm φ u j) b z

/-- Extensionality on the original weight, before changing the ring. -/
theorem ext {p : ℤ} {x y : ((total (W S)).obj Y).X p}
    (h : ∀ (i j : ℤ) (e : i + p = j) (b : SimplexCategory) (z : ((W R).X i).obj b),
      projection (W S) Y p i j e b x ((incl φ r i).app b z) =
        projection (W S) Y p i j e b y ((incl φ r i).app b z)) :
    x = y := by
  refine Cochain.ext x y fun i j e => ?_
  apply cancel φ r
  exact NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ (h i j e b))

/-- The linear map to restricted scalars in each total degree. -/
@[expose] def term (p : ℤ) : ((total (W R)).obj X).X p ⟶ (Res).obj (((total (W S)).obj Y).X p) :=
  ModuleCat.ofHom (Y := (Res).obj (((total (W S)).obj Y).X p)) {
    toFun := fun x => move φ r u p x
    map_add' := by
      intro x y
      apply ext φ r
      intro i j e b z
      erw [move_apply, projection_add_apply, projection_add_apply, move_apply, move_apply]
      exact map_add ((u.app b).f j).hom _ _
    map_smul' := by
      intro a x
      change move φ r u p (a • x) = φ a • move φ r u p x
      apply ext φ r
      intro i j e b z
      erw [move_apply, projection_smul_apply, projection_smul_apply, move_apply]
      exact map_smul ((u.app b).f j).hom a _
  }

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
