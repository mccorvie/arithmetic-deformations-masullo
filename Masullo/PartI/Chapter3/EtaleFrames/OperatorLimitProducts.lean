module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Change

/-!
# Derived limits of products under a change of labels

Paper: Complete I.3.5.3.1, pp. 102–103. A substitution of labels selects a source
factor for each target factor. We check its projection square on strict complexes
over the receiving category of elements, then pass to derived limits. Finiteness
is needed only to invert the comparisons.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit.Labelled

open CategoryTheory Opposite
open Masullo.Foundations.PrismaticSite

attribute [local instance] HasDerivedCategory.standard

variable {C : Type} [SmallCategory C] {P Q : Cᵒᵖ ⥤ Type}

/-- Lift a substitution of labels to the opposite categories of elements. -/
@[expose] def relabel (σ : Q ⟶ P) : Q.Elementsᵒᵖ ⥤ P.Elementsᵒᵖ :=
  (NatTrans.mapElements σ).op

theorem relabel_node (σ : Q ⟶ P) (i : C) (y : Q.obj (op i)) :
    (relabel σ).obj (node Q i y) = node P i (σ.app (op i) y) := rfl

theorem relabel_edge (σ : Q ⟶ P) {i j : C} {x : Q.obj (op i)} {y : Q.obj (op j)}
    (f : i ⟶ j) (h : Q.map f.op y = x) :
    (relabel σ).map (edge Q f h) =
      edge P f ((σ.naturality_apply f.op y).symm.trans (congrArg (σ.app (op i)) h)) := rfl

theorem relabel_projection (σ : Q ⟶ P) :
    relabel σ ⋙ projection P = projection Q := rfl

namespace Presentation

section Projections

variable {D : Type*} [Category* D] {F : P.Elementsᵒᵖ ⥤ D} {G : Q.Elementsᵒᵖ ⥤ D}
  {X Y : C ⥤ D} (a : Presentation P F X) (b : Presentation Q G Y)

/-- Naturality with the source label given by an equality. -/
theorem comm_edge {i j : C} {x : P.obj (op i)} {y : P.obj (op j)}
    (f : i ⟶ j) (h : P.map f.op y = x) :
    X.map f ≫ a.π j y = a.π i x ≫ F.map (edge P f h) := by
  subst x
  exact a.comm f y

/-- The specified projections as one map of diagrams on the labelled category. -/
def projections : projection P ⋙ X ⟶ F where
  app j := a.π j.unop.obj.unop j.unop.val
  naturality _ _ e := a.comm_edge e.unop.hom.unop e.unop.map_val

theorem projections_apply (i : C) (x : P.obj (op i)) :
    a.projections.app (node P i x) = a.π i x := by rfl

/-- The component squares give a single square on the receiving labelled diagram. -/
theorem projections_square (σ : Q ⟶ P) (f : X ⟶ Y) (k : relabel σ ⋙ F ⟶ G)
    (h : ∀ i y, f.app i ≫ b.π i y = a.π i (σ.app (op i) y) ≫ k.app (node Q i y)) :
    Functor.whiskerLeft (projection Q) f ≫ b.projections =
      Functor.whiskerLeft (relabel σ) a.projections ≫ k := by
  apply NatTrans.ext
  funext j
  exact h j.unop.obj.unop j.unop.val

end Projections

variable {R : Type} [CommRing R]
  {F : P.Elementsᵒᵖ ⥤ CochainComplex (ModuleCat.{1} R) ℤ}
  {G : Q.Elementsᵒᵖ ⥤ CochainComplex (ModuleCat.{1} R) ℤ}
  {X Y Z : C ⥤ CochainComplex (ModuleCat.{1} R) ℤ}
  (a : Presentation P F X) (b : Presentation Q G Y)

/-- Collecting the projections after a test map gives the individual chain map. -/
theorem individual_projections (f : Z ⟶ X) :
    a.individual f = collectQ.map (Functor.whiskerLeft (projection P) f ≫ a.projections) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply NatTrans.ext
  funext j
  exact a.individual_app f n j.unop.obj.unop j.unop.val

/-- The projection square as an equality of chain maps in the functor category. -/
theorem collected_square (σ : Q ⟶ P) (f : X ⟶ Y) (k : relabel σ ⋙ F ⟶ G)
    (h : ∀ i y, f.app i ≫ b.π i y = a.π i (σ.app (op i) y) ≫ k.app (node Q i y)) :
    (Restriction.along R (projection Q)).map (collectQ.map f) ≫ collectQ.map b.projections =
      (Restriction.along R (relabel σ)).map (collectQ.map a.projections) ≫ collectQ.map k :=
  congrArg (fun t => collectQ.map t) (a.projections_square b σ f k h)

/-- The chain map to the new factors is obtained by restricting the old projections
and applying the given map of labelled complexes. -/
theorem individual_relabel (σ : Q ⟶ P) (f : X ⟶ Y) (k : relabel σ ⋙ F ⟶ G)
    (h : ∀ i y, f.app i ≫ b.π i y = a.π i (σ.app (op i) y) ≫ k.app (node Q i y)) :
    b.individual f =
      (Restriction.along R (relabel σ)).map (collectQ.map a.projections) ≫ collectQ.map k := by
  rw [b.individual_projections]
  exact a.collected_square b σ f k h

open Restriction

local notation "T(" J ")" => Restriction.total R J

/-- Assemble the given products, then compare with the limit over the factors. -/
def totalComparison :
    (T(C)).obj (collectQ.obj X) ⟶ (T(P.Elementsᵒᵖ)).obj (collectQ.obj F) :=
  (T(C)).map a.assembly ≫ Labelled.compare P R (collectQ.obj F)

theorem totalComparison_def :
    a.totalComparison = (T(C)).map a.assembly ≫ Labelled.compare P R (collectQ.obj F) := by
  rfl

/-- The comparison acts on a test map by taking its components on all factors. -/
theorem map_totalComparison (f : Z ⟶ X) :
    (T(C)).map (collectQ.map f) ≫ a.totalComparison =
      Restriction.pull R (projection P) (collectQ.obj Z) ≫
        (T(P.Elementsᵒᵖ)).map (a.individual f) := by
  rw [a.totalComparison_def, ← Category.assoc, ← Functor.map_comp, a.individual_compare]

/-- The comparison itself is induced by the projections on the labelled diagram. -/
theorem totalComparison_projections :
    a.totalComparison = Restriction.pull R (projection P) (collectQ.obj X) ≫
      (T(P.Elementsᵒᵖ)).map (collectQ.map a.projections) := by
  simpa only [a.individual_projections, Functor.whiskerLeft_id', Category.id_comp,
    CategoryTheory.Functor.map_id] using a.map_totalComparison (𝟙 X)

section Composition

private theorem pull_map_comp {I J L : Type} [SmallCategory I] [SmallCategory J]
    [SmallCategory L] (u : J ⥤ I) (v : L ⥤ J)
    {K : CochainComplex (I ⥤ ModuleCat.{1} R) ℤ}
    {D : CochainComplex (J ⥤ ModuleCat.{1} R) ℤ}
    {E : CochainComplex (L ⥤ ModuleCat.{1} R) ℤ}
    (g : (Restriction.along R u).obj K ⟶ D) (t : (Restriction.along R v).obj D ⟶ E) :
    Restriction.pull R (v ⋙ u) K ≫ (T(L)).map ((Restriction.along R v).map g ≫ t) =
      (Restriction.pull R u K ≫ (T(J)).map g) ≫ Restriction.pull R v D ≫ (T(L)).map t := by
  symm
  rw [Category.assoc, ← Category.assoc _ (Restriction.pull R v D), pull_natural,
    Category.assoc, ← Functor.map_comp, ← Category.assoc, pull_comp]
  rfl

end Composition

/-- Naturality under a substitution of labels on strict representatives. -/
theorem total_square (σ : Q ⟶ P) (f : X ⟶ Y) (k : relabel σ ⋙ F ⟶ G)
    (h : ∀ i y, f.app i ≫ b.π i y = a.π i (σ.app (op i) y) ≫ k.app (node Q i y)) :
    (T(C)).map (collectQ.map f) ≫ b.totalComparison =
      a.totalComparison ≫ Restriction.pull R (relabel σ) (collectQ.obj F) ≫
        (T(Q.Elementsᵒᵖ)).map (collectQ.map k) := by
  rw [b.map_totalComparison, a.individual_relabel b σ f k h, a.totalComparison_projections]
  exact pull_map_comp (projection P) (relabel σ) (K := collectQ.obj X)
    (collectQ.map a.projections) (collectQ.map k)

local notation "hlim(" J ")" => coverDerivedLimit J R
local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w

/-- The derived limit of a diagram of finite products is the derived limit of
its individual factors over the opposite category of elements. -/
def limitIso (hp : ∀ i, Finite (P.obj (op i))) :
    (hlim(C)).obj (DerivedCategory.Q.obj (collectQ.obj X)) ≅
      (hlim(P.Elementsᵒᵖ)).obj (DerivedCategory.Q.obj (collectQ.obj F)) := by
  have : IsIso a.totalComparison := by
    rw [a.totalComparison_def]
    have := a.assembly_inv
    have := Labelled.compare_inv P R hp (collectQ.obj F)
    infer_instance
  exact (direct R (collectQ.obj X)).symm ≪≫ asIso a.totalComparison ≪≫
    direct R (collectQ.obj F)

theorem limitIso_hom_def (hp : ∀ i, Finite (P.obj (op i))) :
    (a.limitIso hp).hom =
      (direct R (collectQ.obj X)).inv ≫ a.totalComparison ≫ (direct R (collectQ.obj F)).hom := by
  rfl

theorem direct_limitIso (hp : ∀ i, Finite (P.obj (op i))) :
    (direct R (collectQ.obj X)).hom ≫ (a.limitIso hp).hom =
      a.totalComparison ≫ (direct R (collectQ.obj F)).hom := by
  rw [a.limitIso_hom_def, Iso.hom_inv_id_assoc]

/-- In the direct localization convention the comparison is restriction along the
projection followed by the map of complexes given by all the projections. -/
theorem limitIso_projections (hp : ∀ i, Finite (P.obj (op i))) :
    (a.limitIso hp).hom =
      (coverDerivedLimitPull R (projection P)).app (DerivedCategory.Q.obj (collectQ.obj X)) ≫
        (hlim(P.Elementsᵒᵖ)).map
          ((pre(projection P)).mapDerivedCategoryFactors.hom.app (collectQ.obj X) ≫
            DerivedCategory.Q.map (collectQ.map a.projections)) := by
  apply (cancel_epi (direct R (collectQ.obj X)).hom).mp
  rw [a.direct_limitIso, a.totalComparison_projections]
  exact direct_square R (projection P) (K := collectQ.obj X) (collectQ.map a.projections)

/-- A compatible map of products induces restriction along the substitution of labels
followed by the corresponding map in the derived category of the receiving diagram. -/
theorem limit_square (hp : ∀ i, Finite (P.obj (op i))) (hq : ∀ i, Finite (Q.obj (op i)))
    (σ : Q ⟶ P) (f : X ⟶ Y) (k : relabel σ ⋙ F ⟶ G)
    (h : ∀ i y, f.app i ≫ b.π i y = a.π i (σ.app (op i) y) ≫ k.app (node Q i y)) :
    (hlim(C)).map (DerivedCategory.Q.map (collectQ.map f)) ≫ (b.limitIso hq).hom =
      (a.limitIso hp).hom ≫
        (coverDerivedLimitPull R (relabel σ)).app (DerivedCategory.Q.obj (collectQ.obj F)) ≫
        (hlim(Q.Elementsᵒᵖ)).map
          ((pre(relabel σ)).mapDerivedCategoryFactors.hom.app (collectQ.obj F) ≫
            DerivedCategory.Q.map (collectQ.map k)) := by
  apply (cancel_epi (direct R (collectQ.obj X)).hom).mp
  rw [← Category.assoc, ← direct_map, Category.assoc, b.direct_limitIso,
    ← Category.assoc, a.total_square b σ f k h, Category.assoc,
    ← Category.assoc (direct R (collectQ.obj X)).hom, a.direct_limitIso,
    Category.assoc a.totalComparison]
  exact congrArg (a.totalComparison ≫ ·)
    (direct_square R (relabel σ) (K := collectQ.obj F) (collectQ.map k))

end Presentation

end Masullo.Complete.EInfinity.CechLimit.Labelled
