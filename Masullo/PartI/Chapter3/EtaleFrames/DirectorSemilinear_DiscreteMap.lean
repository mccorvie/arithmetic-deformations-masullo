module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra.Discrete
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Algebra

/-!
# Semilinear maps between the discrete input algebras
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher
open Masullo.ADII.Scholze RelativeTotal RelativeAlgebra
open scoped Simplicial

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

local notation "UC" t:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars t) (ComplexShape.up ℤ)
local notation "Δ" => SimplexCategory
local notation "cf" I:max => SimplexWeights.coefficients I
local notation "ε" => FintypeCat.of (Fin 0)
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)

local notation "Res" t:max => ModuleCat.restrictScalars t
local notation "D" T:max => discrete T
local notation "da" T:max => DiscreteAlgebras.embed (discrete T)
local notation "ResA" t:max => restrictAlgebras t
local notation "ResN" t:max => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras t)
local notation "pt" => FintypeCat.of (Fin 1)

variable {A A' : CommAlgCat.{0} R} {B B' : CommAlgCat.{0} S}
variable (u : A ⟶ (ResA φ).obj B)

/-- The given semilinear map on the underlying modules. -/
@[expose] def underlyingMap : ModuleCat.of R A ⟶ (Res φ).obj (ModuleCat.of S B) :=
  ModuleCat.ofHom (Y := (Res φ).obj (ModuleCat.of S B)) {
    toFun := fun x => u.hom x
    map_add' := fun x y => map_add u.hom x y
    map_smul' := by
      intro c x
      change u.hom (c • x) = φ c • (show B from u.hom x)
      rw [Algebra.smul_def, map_mul, u.hom.commutes c, Algebra.smul_def]
      rfl
  }

variable (I : FintypeCat.{0})

/-- The chain map of discrete coefficient algebras, concentrated in degree zero. -/
def discreteMap : ((da R).obj A).level I ⟶ (UC φ).obj (((da S).obj B).level I) where
  f i := if hi : i = 0 then by
    subst i
    exact ((D R).value A I).hom ≫ underlyingMap φ u ≫ (Res φ).map ((D S).value B I).inv
    else 0
  comm' i j h := by
    by_cases hi : i = 0
    · change i + 1 = j at h
      exact ((Res φ).map_isZero ((D S).zero_off B I j (by omega))).eq_of_tgt _ _
    exact ((D R).zero_off A I i hi).eq_of_src _ _

theorem discrete_value :
    (discreteMap φ u I).f 0 ≫ (Res φ).map ((D S).value B I).hom =
      ((D R).value A I).hom ≫ underlyingMap φ u := by
  change (((D R).value A I).hom ≫ underlyingMap φ u ≫ (Res φ).map ((D S).value B I).inv) ≫
    (Res φ).map ((D S).value B I).hom = _
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, (Res φ).map_id,
    Category.comp_id]

theorem discrete_value_apply (x : (((da R).obj A).level I).X 0) :
    ((D S).value B I).hom ((discreteMap φ u I).f 0 x) =
      u.hom (((D R).value A I).hom x) :=
  ConcreteCategory.congr_hom (discrete_value φ u I) x

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
