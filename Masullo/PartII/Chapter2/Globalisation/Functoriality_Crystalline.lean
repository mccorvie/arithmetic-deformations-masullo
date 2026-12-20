module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Evaluation
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Products

/-! # From PD cochains to the cochains of all thickenings

The evaluation on a chain gives a cochain map preserving the front and
back face cup products. It commutes with restriction of the indexing
chains, including along a map which identifies generators.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve

open CategoryTheory AlgebraicTopology Thickening
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
local notation "B" => (A ⧸ G.I)
variable {V W : Presentation (A ⧸ G.I)} {a b : SimplexCategory}

private theorem alt_natural {S : Type u} [CommRing S]
    (X : CosimplicialObject (ModuleCat.{u} S))
    (Y : CosimplicialObject (ModuleCat.{u+1} S))
    (e : ∀ a, (ModuleCat.uliftFunctor.{u+1,u} S).obj (X.obj a) ⟶ Y.obj a)
    (he : ∀ {a b} (θ : a ⟶ b),
      (ModuleCat.uliftFunctor.{u+1,u} S).map (X.map θ) ≫ e b = e a ≫ Y.map θ)
    (n : ℕ) :
    e ⦋n⦌ ≫ (((alternatingCofaceMapComplex _).obj Y).d n (n+1)) =
      (ModuleCat.uliftFunctor.{u+1,u} S).map
        (((alternatingCofaceMapComplex _).obj X).d n (n+1)) ≫ e ⦋n+1⦌ := by
  simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlternatingCofaceMapComplex.objD, CosimplicialObject.δ, Functor.map_sum, Functor.map_zsmul,
    Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp, he]

private def chainLevel (V : Presentation B) (a : SimplexCategory) :
    (ModuleCat.uliftFunctor.{u+1,u} B).obj
      ((algebraModule B).obj (((diagram G).obj V).obj a)) ⟶
    (algebraModule B).obj ((chainAlgebras V.R.ring).obj a) :=
  ModuleCat.ofHom ((onChains V a).toLinearMap.comp
    (ULift.moduleEquiv (R := B) (M := ((diagram G).obj V).obj a)).toLinearMap)

/-- The evaluation on the category of thickenings, after totalization. -/
def crystallineMap (V : Presentation B) :
    (cochains G).obj V ⟶ algebraCochains.obj (chainAlgebras V.R.ring) :=
  CochainComplex.ofHom (fun n => chainLevel V ⦋n⦌) (fun n => (alt_natural
    (cosimplicialModule.obj ((diagram G).obj V))
    (cosimplicialModule.obj (chainAlgebras V.R.ring))
    (chainLevel V) (fun θ => ModuleCat.hom_ext
      (LinearMap.ext fun x => onChains_simplex V θ x.down)) n).symm)

/-- Evaluation of a PD cochain on one chain. -/
theorem crystallineMap_apply (V : Presentation B) (n : ℕ)
    (x : ((cochains G).obj V).X n) (σ : ComposableArrows (Thickening V.R.ring) n) :
    (crystallineMap V).f n x σ = (chainTuple V ⦋n⦌ σ).eval.hom x.down := by rfl

/-- The map carries the cup on the PD nerve to the crystalline cup. -/
theorem crystallineMap_mul (V : Presentation B) :
    Multiplicative (crystallineMap V) (alternatingProduct ((diagram G).obj V)).lift
      (alternatingProduct (chainAlgebras V.R.ring)) := by
  intro i j x y
  change onChains V ⦋i+j⦌ (frontBack ((diagram G).obj V) rfl x.down y.down) =
    frontBack (chainAlgebras V.R.ring) rfl (onChains V ⦋i⦌ x.down) (onChains V ⦋j⦌ y.down)
  erw [frontBack_apply ((diagram G).obj V), frontBack_apply, map_mul, onChains_simplex,
    onChains_simplex]

/-- Strict naturality of the evaluation map. -/
theorem crystallineMap_natural (g : V ⟶ W) :
    (cochains G).map g ≫ crystallineMap W = crystallineMap V ≫
      algebraCochains.map (chainPullback ((SmoothAlgebra.toAlgebra B).map g.base)) :=
  HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => onChains_labels g ⦋n⦌ x.down)

end Masullo.PartII.Chapter2.FactorialNerve
