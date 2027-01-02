module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEquivalence_Vertices

/-!
# Evaluation of the functor core on vertices

A natural choice of vertices in the rows of the functor core gives a map of simplicial sets.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite

variable (Q : SSet.{u}) {K L M T : SSet.{u}}

local notation "Maps(" K "," Q ")" => (SSet.core (Functor.obj (ihom K) Q) : SSet)

variable {S D : SSet.{u}} {X Y : SimplicialObject SSet.{u}}

theorem res_val (f : K ⟶ L) (x : Maps(L,Q) _⦋0⦌) :
    ((res Q f).app _ x).val = ((pre f).app Q).app _ x.val := by
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (core.map_ι ((pre f).app Q)) (op ⦋0⦌)) x

/-- The simplex of Q determined by a vertex of the functor core. -/
@[expose] def readSimplex (m : SimplexCategoryᵒᵖ) (x : ((space Q).obj m) _⦋0⦌) :
    Q.obj m :=
  yonedaEquiv (ihomObj₀Equiv (stdSimplex.obj m.unop) Q x.val)

theorem readSimplex_natural {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (x : ((space Q).obj m) _⦋0⦌) :
    readSimplex Q n (((space Q).map f).app _ x) = Q.map f (readSimplex Q m x) := by
  have e : (((space Q).map f).app _ x).val =
      ((pre (stdSimplex.map f.unop)).app Q).app _ x.val :=
    res_val Q (stdSimplex.map f.unop) x
  rw [readSimplex,e,ihom_pre,← SSet.yonedaEquiv_naturality]
  rfl

/-- Read a map of simplicial sets from a compatible choice of objects. -/
@[expose] def read (m : Marks S X) (a : X ⟶ space Q) : S ⟶ Q where
  app t := ↾fun x => readSimplex Q t ((m.post a).atSimplex t x)
  naturality t u f := by
    ext x
    change readSimplex Q u ((m.post a).atSimplex u (S.map f x)) =
      Q.map f (readSimplex Q t ((m.post a).atSimplex t x))
    rw [← (m.post a).natural,readSimplex_natural]

theorem read_apply (m : Marks S X) (a : X ⟶ space Q) (t : SimplexCategoryᵒᵖ)
    (x : S.obj t) :
    (read Q m a).app t x = readSimplex Q t ((a.app t).app _ (m.atSimplex t x)) := rfl

end Masullo.Complete.EInfinity.OperatorDescent
