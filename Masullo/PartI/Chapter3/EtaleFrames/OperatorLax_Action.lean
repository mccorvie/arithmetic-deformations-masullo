module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax_Transformation
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Operators in families

Composition of maps of lax braided functors acts componentwise on the colours.
-/

public section
noncomputable section

universe u v u' v' w w'

namespace Masullo.Complete.EInfinity.OperatorLax

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {I : Type w} {J : Type w'}

variable [SymmetricCategory C] [SymmetricCategory D]
open CategoryOfOperators

/-- The natural transformation carried by a morphism of lax braided functors. -/
@[expose] def component {F G : LaxBraidedFunctor C D} (τ : F ⟶ G) :
    F.toFunctor ⟶ G.toFunctor := τ.hom.hom

instance component_isMonoidal {F G : LaxBraidedFunctor C D} (τ : F ⟶ G) :
    NatTrans.IsMonoidal (component τ) := τ.hom.isMonoidal

/-- Functoriality in the lax braided functor itself. -/
@[expose] def action : LaxBraidedFunctor C D ⥤
    CategoryOfOperators.{w} C ⥤ CategoryOfOperators.{w} D where
  obj F := operators F.toFunctor
  map τ := transform (component τ)
  map_id F := by
    apply NatTrans.ext
    funext X
    exact (ι D X.base).map_id (fun i => F.toFunctor.obj (X.obj i))
  map_comp {F G H} τ σ := by
    apply NatTrans.ext
    funext X
    let f : (fun i => F.toFunctor.obj (X.obj i)) ⟶ (fun i => G.toFunctor.obj (X.obj i)) :=
      fun i => τ.hom.hom.app (X.obj i)
    let g : (fun i => G.toFunctor.obj (X.obj i)) ⟶ (fun i => H.toFunctor.obj (X.obj i)) :=
      fun i => σ.hom.hom.app (X.obj i)
    exact (ι D X.base).map_comp f g

variable {S : Type w'} [Category S]

/-- Simultaneous application to the parameter and the operation. -/
@[expose] def family (P : S ⥤ LaxBraidedFunctor C D) :
    S × CategoryOfOperators.{w} C ⥤ CategoryOfOperators.{w} D :=
  Functor.uncurry.obj (P ⋙ action)

theorem family_map (P : S ⥤ LaxBraidedFunctor C D) {X Y : S × CategoryOfOperators.{w} C}
    (f : X ⟶ Y) :
    (family P).map f = entry (component (P.map f.1)) X.2 ≫ send (P.obj Y.1).toFunctor f.2 := rfl

theorem family_base (P : S ⥤ LaxBraidedFunctor C D) {X Y : S × CategoryOfOperators.{w} C}
    (f : X ⟶ Y) : ((family P).map f).base = f.2.base :=
  Category.id_comp f.2.base

end Masullo.Complete.EInfinity.OperatorLax
