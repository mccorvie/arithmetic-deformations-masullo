module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreRows_Products

/-!
# The limit on one atlas and its refinement square

Paper: Complete I.3.5.3.1, pp. 102–103. The product over labels and the derived limit over ordinals are combined on each fibre. The square uses the entire derived category of diagrams on the receiving fibre.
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

local notation "hlim(" J ")" => coverDerivedLimit J (Ainf c)
local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ N) w

/-- The coherent complex of all tuple values over a fixed atlas. -/
@[expose] def atAtlas (i : S) : DerivedCategory (Idx (s.obj i) ⥤ N) :=
  DerivedCategory.Q.obj (collectQ.obj (fibre s i ⋙ V))

/-- Change of atlas on the coherent diagram of tuple values. -/
@[expose] def atRefinement {i j : S} (f : i ⟶ j) :
    (pre(pull (s.map f))).mapDerivedCategory.obj (atAtlas c s V i) ⟶ atAtlas c s V j :=
  (pre(pull (s.map f))).mapDerivedCategoryFactors.hom.app (collectQ.obj (fibre s i ⋙ V)) ≫
    DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (fibreChange s f) V))

/-- Evaluate the labelled product limit without separating the tuple arrows. -/
def fibreLimit (i : S) :
    (readLabelled c s V).obj i ≅ (hlim(Idx (s.obj i))).obj (atAtlas c s V i) :=
  (fibrePresentation c s V i).limitIso (fun n => labels_finite s (i, n))

/-- The change of the product limit is the derived restriction followed by the
map of coefficients on the receiving atlas. -/
theorem fibreLimit_square {i j : S} (f : i ⟶ j) :
    (readLabelled c s V).map f ≫ (fibreLimit c s V j).hom =
      (fibreLimit c s V i).hom ≫
        (coverDerivedLimitPull (Ainf c) (pull (s.map f))).app (atAtlas c s V i) ≫
        (hlim(Idx (s.obj j))).map (atRefinement c s V f) :=
  (fibrePresentation c s V i).limit_square (fibrePresentation c s V j)
    (fun n => labels_finite s (i, n)) (fun n => labels_finite s (j, n))
    (substitution (s.map f)) ((rows).map f) (Functor.whiskerRight (fibreChange s f) V)
    (fibre_projection c s V f)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
