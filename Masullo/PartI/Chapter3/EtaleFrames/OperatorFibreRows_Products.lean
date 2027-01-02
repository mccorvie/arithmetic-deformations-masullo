module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAtlasOpens
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitProducts
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorWittRows_Continuous

/-!
# Product projections on the fibre of a diagram of atlases

Paper: Complete I.3.5.3.1, pp. 102–103. The projected complexes on all the tuples of an atlas form its full diagram of labels. We retain the maps induced by refinements.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Complete.EInfinity CechLimit CechLimit.Labelled
open Principal.Tuple hiding pull pull_id pull_comp
open scoped CategoryTheory.Prod
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
variable {S : Type} [SmallCategory S] (s : S ⥤ Atlas)

local notation "Δ" => SimplexCategory
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "Idx" A:max => (Functor.Elements (TupleSupport.labels (Cover.ι (Atlas.cover A))))ᵒᵖ
local notation "L" i:max => TupleSupport.labels (Cover.ι (Atlas.cover (Functor.obj s i)))

variable (V : (labels s).Elementsᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (Ainf c)) ℤ)
local notation "rows" => CategoryTheory.Functor.curry.obj (products (labels s) V)

/-- Restriction of the product diagram to an atlas retains exactly the factors at
the corresponding vertices of the labelled nerve. -/
@[expose] def fibrePresentation (i : S) :
    Presentation (L i) (fibre s i ⋙ V) ((rows).obj i) where
  π n x := proj (labels s) V (i, n) x
  limit n := (standard (labels s) V).limit (i, n)
  comm f y := along_proj (labels s) V (𝟙 i ×ₘ f)
    (((L i).map f.op) y) y (labels_fixed s i f y)

/-- A refinement picks a source label for each target label. -/
@[expose] def substitution {A B : Atlas} (f : A ⟶ B) :
    TupleSupport.labels B.cover.ι ⟶ TupleSupport.labels A.cover.ι where
  app _ := TypeCat.ofHom fun y => f.pick ∘ y
  naturality _ _ _ := rfl

theorem relabel_substitution {A B : Atlas} (f : A ⟶ B) :
    relabel (substitution f) = pull f := rfl

/-- The map on product rows pulls back the chosen tuple before changing
its coefficients. -/
theorem fibre_projection {i j : S} (f : i ⟶ j) (n : Δ) (y : (L j).obj (op n)) :
    ((rows).map f).app n ≫ (fibrePresentation c s V j).π n y =
      (fibrePresentation c s V i).π n ((substitution (s.map f)).app (op n) y) ≫
        V.map ((fibreChange s f).app (node (L j) n y)) :=
  along_proj (labels s) V (f ×ₘ 𝟙 n) _ y rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
