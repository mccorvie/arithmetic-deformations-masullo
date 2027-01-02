module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.CosimplicialCup
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Algebra

/-!
# Extension of the actual algebra maps by tensor product

Paper: Complete I.3.5.3.1, p. 102. Use the adjunction on commutative
algebras, with specified values on pure tensors, on both indices of a
family of cosimplicial algebras.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze RelativeTotal
open Hab.PrimePower.CosimplicialCup
open scoped Simplicial TensorProduct ChangeOfRings

variable {R D : Type} [CommRing R] [CommRing D] (f : R →+* D)
local notation "G" => restrictAlgebras f
local notation "E" => extendAlgebras f

section

variable {X Z : CommAlgCat.{0} R} {Y T : CommAlgCat.{0} D}

/-- The usual extension of the coefficient homomorphism. -/
@[expose] def tensorMap (u : X ⟶ (G).obj Y) : (E).obj X ⟶ Y := by
  let a : Algebra R D := f.toAlgebra
  let b : Algebra R Y := ((algebraMap D Y).comp f).toAlgebra
  let t : IsScalarTower R D Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact CommAlgCat.ofHom (AlgHom.liftEquiv R D X Y u.hom)

theorem tensorMap_tmul (u : X ⟶ (G).obj Y) (s : D) (x : X) :
    (tensorMap f u).hom (s ⊗ₜ[R,f] x) = s • (show Y from u.hom x) := rfl

theorem tensorMap_one (u : X ⟶ (G).obj Y) (x : X) :
    (tensorMap f u).hom (1 ⊗ₜ[R,f] x) = (show Y from u.hom x) := by
  rw [tensorMap_tmul, one_smul]

theorem tensor_ext {u v : (E).obj X ⟶ Y}
    (h : ∀ x : X, u.hom (1 ⊗ₜ[R,f] x) = v.hom (1 ⊗ₜ[R,f] x)) : u = v := by
  let a : Algebra R D := f.toAlgebra
  let b : Algebra R Y := ((algebraMap D Y).comp f).toAlgebra
  let t : IsScalarTower R D Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact CommAlgCat.hom_ext ((AlgHom.liftEquiv R D X Y).symm.injective
    (AlgHom.ext h))

theorem tensorMap_square {v : X ⟶ (G).obj Y} {w : Z ⟶ (G).obj T}
    {i : X ⟶ Z} {j : Y ⟶ T} (h : i ≫ w = v ≫ (G).map j) :
    (E).map i ≫ tensorMap f w = tensorMap f v ≫ j := by
  refine tensor_ext f fun x => ?_
  change (tensorMap f w).hom (1 ⊗ₜ[R,f] i.hom x) =
    j.hom ((tensorMap f v).hom (1 ⊗ₜ[R,f] x))
  rw [tensorMap_one, tensorMap_one]
  exact ConcreteCategory.congr_hom h x

/-- The actual unit, valued in the restriction of the tensor product. -/
@[expose] def tensorUnit : 𝟭 (CommAlgCat.{0} R) ⟶ E ⋙ G where
  app X := by
    let a : Algebra R D := f.toAlgebra
    let u := Algebra.TensorProduct.includeRight (R := R) (A := D) (B := X)
    exact ConcreteCategory.ofHom (C := CommAlgCat R)
      (show X →ₐ[R] ((G).obj ((E).obj X)) from
        { u.toRingHom with commutes' := fun r => u.commutes r })
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

theorem tensor_fac (u : X ⟶ (G).obj Y) :
    (tensorUnit f).app X ≫ (G).map (tensorMap f u) = u :=
  CommAlgCat.hom_ext (AlgHom.ext (tensorMap_one f u))

theorem tensor_unique (u : X ⟶ (G).obj Y) (v : (E).obj X ⟶ Y)
    (h : (tensorUnit f).app X ≫ (G).map v = u) : v = tensorMap f u :=
  tensor_ext f fun x => (ConcreteCategory.congr_hom h x).trans (tensorMap_one f u x).symm

end

/-- Ordinary extension on the whole cosimplicial diagram. -/
@[expose] def tensorNerve := (Functor.whiskeringRight SimplexCategory _ _).obj (E)

variable {X Z : SimplexCategory ⥤ CommAlgCat.{0} R} {Y T : SimplexCategory ⥤ CommAlgCat.{0} D}

@[expose] def liftNerve (u : X ⟶ Y ⋙ G) : (tensorNerve f).obj X ⟶ Y where
  app i := tensorMap f (u.app i)
  naturality _ _ i := tensorMap_square f (u.naturality i)

theorem liftNerve_square {u : X ⟶ Y ⋙ G} {v : Z ⟶ T ⋙ G}
    {i : X ⟶ Z} {j : Y ⟶ T} (h : i ≫ v = u ≫ Functor.whiskerRight j (G)) :
    (tensorNerve f).map i ≫ liftNerve f v = liftNerve f u ≫ j :=
  NatTrans.ext (funext fun m => tensorMap_square f (NatTrans.congr_app h m))

theorem liftNerve_unit (u : X ⟶ Y ⋙ G) :
    Functor.whiskerLeft X (tensorUnit f) ≫ Functor.whiskerRight (liftNerve f u) (G) = u :=
  NatTrans.ext (funext fun i => tensor_fac f (u.app i))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
