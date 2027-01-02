module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreRows_Limit

/-!
# Descent from the diagrams on individual atlases

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison squares are equalities of derived morphisms on the whole receiving diagram. Applying the derived limit to these squares gives the natural comparison of limits.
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

local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ N) w
local notation "Iof" i:max => Idx (Functor.obj s i)
local notation "Dof" i:max => DerivedCategory (Iof i ⥤ N)
local notation "sections" i:max => coverDerivedLimit (Iof i) (Ainf c)

section General

variable {R : Type} [CommRing R] {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "ModR" => (ModuleCat R : Type 2)
local notation "preR(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ ModR) w
local notation "Dres(" w ")" => CategoryTheory.Functor.mapDerivedCategory (preR(w))

/-- Transport a comparison square through the derived limit, allowing the
indexing category to vary. -/
theorem refinement_limit (w : J ⥤ I) {A A' : DerivedCategory (I ⥤ ModR)}
    {B B' : DerivedCategory (J ⥤ ModR)}
    (a : A ⟶ A') (b : B ⟶ B') (u : (Dres(w)).obj A ⟶ B) (v : (Dres(w)).obj A' ⟶ B')
    (comm : u ≫ b = (Dres(w)).map a ≫ v) :
    (coverDerivedLimitPull R w).app A ≫ (coverDerivedLimit J R).map u ≫
      (coverDerivedLimit J R).map b =
    (coverDerivedLimit I R).map a ≫ (coverDerivedLimitPull R w).app A' ≫
      (coverDerivedLimit J R).map v := by
  rw [← Functor.map_comp, comm, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (coverDerivedLimit J R).map v)
    ((coverDerivedLimitPull R w).naturality a).symm

end General

/-- Derived precomposition with a map between fibres. -/
@[expose] def onRefinement {A B : Atlas} (f : A ⟶ B) :
    DerivedCategory (Idx A ⥤ N) ⥤ DerivedCategory (Idx B ⥤ N) :=
  (pre(pull f)).mapDerivedCategory

/-- Read the global value from one coherent comparison on every atlas and
its compatibility under changes of atlas. -/
def readByDescent (T : S ⥤ DerivedCategory N)
    (D : ∀ i : S, Dof i) (r : ∀ {i j : S} (f : i ⟶ j), (onRefinement c (s.map f)).obj (D i) ⟶ D j)
    (e : ∀ i, atAtlas c s V i ≅ D i)
    (m : ∀ i, T.obj i ≅ (sections i).obj (D i))
    (change : ∀ {i j : S} (f : i ⟶ j), atRefinement c s V f ≫ (e j).hom =
      (onRefinement c (s.map f)).map (e i).hom ≫ r f)
    (descend : ∀ {i j : S} (f : i ⟶ j),
      T.map f ≫ (m j).hom = (m i).hom ≫
        (coverDerivedLimitPull (Ainf c) (pull (s.map f))).app (D i) ≫ (sections j).map (r f)) :
    readLabelled c s V ≅ T :=
  NatIso.ofComponents
    (fun i => fibreLimit c s V i ≪≫ (sections i).mapIso (e i) ≪≫ (m i).symm)
    (fun {i j} f => by
      apply (cancel_mono (m j).hom).mp
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, descend, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, fibreLimit_square, Category.assoc, Category.assoc,
        refinement_limit (pull (s.map f)) _ _ _ _ (change f)])

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
