module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_DerivedCechSections_Exact
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_DerivedCechSections_Total
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_DerivedCechSections_Resolution

/-!
# Čech descent for a diagram of coverings

Paper: BMS §5 and Proposition 9.14. Let `T` be a diagram of objects of a site, and let `P` be a
simplicial diagram with an augmentation to `T`. At every index `d` we suppose that `P` consists of the
powers of a covering `Y d ⟶ T d`, where `T d` receives at most one map from every object. For a bounded
below complex of injective sheaves the sections over `T` map to the total complex of the cosimplicial
complex of sections over `P`. This map is a quasi-isomorphism of complexes of presheaves.

* `nerveSections`: the cosimplicial complex of sections over a simplicial diagram.
* `nerveAugmentation`: its augmentation.
* `exact_of_values`, `mono_of_values`: exactness is tested in every degree and at every index.
* `CechCovering`: the covering condition.
* `descent_quasiIso`: descent.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DerivedCech

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology
open ProperPullback

attribute [local instance 10000] directSheafify

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]

/-- Total complexes exist for cosimplicial complexes of presheaves of modules. -/
instance presheafTotals (X : CosimplicialObject (CochainComplex (Dᵒᵖ ⥤ ModuleCat.{1} A) ℤ)) :
    (cechDouble.obj X).HasTotal (ComplexShape.up ℤ) := fun _ => inferInstance

section Nerve

variable (N N' : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ) (P : SimplicialObject (D ⥤ C)) {T : D ⥤ C}

/-- Paper: BMS §5. The cosimplicial complex of sections of a complex of presheaves over a simplicial
diagram. It contains all restriction maps of the diagram and all simplicial operators. -/
@[expose] def nerveSections : CosimplicialObject (CochainComplex (Dᵒᵖ ⥤ ModuleCat.{1} A) ℤ) where
  obj n := complexSections N (P.obj (op n))
  map σ := complexRestrict N (P.map σ.op)
  map_id n := (congrArg (complexRestrict N) (P.map_id (op n))).trans (complexRestrict_id N)
  map_comp σ τ := (congrArg (complexRestrict N) (P.map_comp τ.op σ.op)).trans
    (complexRestrict_comp N _ _)

variable {N N'} in
/-- The map of cosimplicial complexes given by a map of complexes of presheaves. -/
@[expose] def nerveSectionsMap (f : N ⟶ N') : nerveSections N P ⟶ nerveSections N' P where
  app n := complexSectionsMap f (P.obj (op n))
  naturality _ _ σ := (complexRestrict_map f (P.map σ.op)).symm

variable {P}

/-- The augmentation of the cosimplicial complex of sections. -/
@[expose] def nerveAugmentation (ε : ∀ n, P.obj n ⟶ T)
    (hε : ∀ {n m : SimplexCategoryᵒᵖ} (σ : n ⟶ m), P.map σ ≫ ε m = ε n) :
    (Functor.const SimplexCategory).obj (complexSections N T) ⟶ nerveSections N P where
  app n := complexRestrict N (ε (op n))
  naturality _ _ σ := (Category.id_comp _).trans
    ((congrArg (complexRestrict N) (hε σ.op)).symm.trans (complexRestrict_comp N _ _))

/-- Paper: BMS §5. The augmentation into the total complex of the sections over a simplicial diagram. -/
@[expose] def nerveToTotal (ε : ∀ n, P.obj n ⟶ T)
    (hε : ∀ {n m : SimplexCategoryᵒᵖ} (σ : n ⟶ m), P.map σ ≫ ε m = ε n) :
    complexSections N T ⟶ cechTotal.obj (nerveSections N P) :=
  cechAugment (nerveAugmentation N ε hε)

variable {N N'} in
/-- The augmentation into the total complex is natural in the complex of presheaves. -/
theorem nerveToTotal_naturality (ε : ∀ n, P.obj n ⟶ T)
    (hε : ∀ {n m : SimplexCategoryᵒᵖ} (σ : n ⟶ m), P.map σ ≫ ε m = ε n) (f : N ⟶ N') :
    nerveToTotal N ε hε ≫ cechTotal.map (nerveSectionsMap P f) =
      complexSectionsMap f T ≫ nerveToTotal N' ε hε :=
  cechAugment_naturality _ _ _ _ (NatTrans.ext (funext fun n =>
    (complexRestrict_map f (ε (op n))).symm))

end Nerve

section Values

/-- A sequence of complexes of presheaves is exact if all its values are exact. -/
theorem exact_of_values (S : ShortComplex (CochainComplex (Dᵒᵖ ⥤ ModuleCat.{1} A) ℤ))
    (h : ∀ (i : ℤ) (d : Dᵒᵖ) (x : (S.X₂.X i).obj d), (S.g.f i).app d x = 0 →
      ∃ y : (S.X₁.X i).obj d, (S.f.f i).app d y = x) : S.Exact := by
  refine HomologicalComplex.exact_of_degreewise_exact S fun i => ?_
  rw [ShortComplex.exact_iff_isZero_homology]
  refine (Functor.isZero_iff _).mpr fun d => ?_
  let S' := S.map (HomologicalComplex.eval _ _ i)
  refine IsZero.of_iso ?_ (S'.mapHomologyIso ((evaluation _ _).obj d)).symm
  exact (ShortComplex.exact_iff_isZero_homology _).mp
    ((ShortComplex.moduleCat_exact_iff _).mpr fun x hx => h i d x hx)

/-- A map of complexes of presheaves is a monomorphism if all its values are injective. -/
theorem mono_of_values {X Y : CochainComplex (Dᵒᵖ ⥤ ModuleCat.{1} A) ℤ} (f : X ⟶ Y)
    (h : ∀ (i : ℤ) (d : Dᵒᵖ), Function.Injective ((f.f i).app d)) : Mono f := by
  have hf (i : ℤ) : Mono (f.f i) :=
    (NatTrans.mono_iff_mono_app _).mpr fun d => (ModuleCat.mono_iff_injective _).mpr (h i d)
  exact HomologicalComplex.mono_of_mono_f f hf

/-- The simplicial object at an index of a simplicial diagram. -/
@[expose] def nerveAt (P : SimplicialObject (D ⥤ C)) (d : D) : SimplicialObject C :=
  P ⋙ (evaluation D C).obj d

/-- On values the differential of the cosimplicial direction is the alternating sum of the
restrictions along the face maps. -/
theorem nerveSections_d (N : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ) (P : SimplicialObject (D ⥤ C))
    (n : ℕ) (i : ℤ) (d : Dᵒᵖ) :
    (((cechColumns.obj (nerveSections N P)).d n (n + 1)).f i).app d =
      faceSum (nerveAt P d.unop) (N.X i) n := by
  let ev : ((nerveSections N P).obj ⦋n⦌ ⟶ (nerveSections N P).obj ⦋n + 1⦌) →+
      ((((nerveSections N P).obj ⦋n⦌).X i).obj d ⟶ (((nerveSections N P).obj ⦋n + 1⦌).X i).obj d) :=
    { toFun := fun φ => (φ.f i).app d
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine (congrArg ev (cechColumns_d (nerveSections N P) n)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_zsmul ev _ _

end Values

section Descent

variable (J : GrothendieckTopology C) (T : D ⥤ C) (P : SimplicialObject (D ⥤ C))

/-- At every index the simplicial diagram consists of the powers of a covering of `T d`, and `T d`
receives at most one map from every object. -/
structure CechCovering where
  /-- The covering objects. -/
  cover : D → C
  /-- The covering maps. -/
  toBase : ∀ d, cover d ⟶ T.obj d
  /-- The covering condition of the site. -/
  covers : ∀ d, Sieve.generate (Presieve.singleton (toBase d)) ∈ J (T.obj d)
  /-- The projections of the powers. -/
  proj : ∀ (d : D) (n : ℕ), Fin (n + 1) → ((nerveAt P d).obj (op ⦋n⦌) ⟶ cover d)
  /-- The universal property of the powers and the description of the simplicial operators. -/
  nerve : ∀ d, IsPowerNerve (nerveAt P d) (proj d)
  /-- Maps to the covered objects are unique. -/
  unique : ∀ (d : D) (X : C) (a b : X ⟶ T.obj d), a = b

variable {J T P}

/-- Paper: BMS §5 and Proposition 9.14. Čech descent for complexes. For a bounded below complex `I` of
injective sheaves the augmentation from the sections over `T` into the total complex of the sections
over the Čech powers is a quasi-isomorphism of complexes of presheaves on the index category. -/
theorem descent_quasiIso (H : CechCovering J T P) (ε : ∀ n, P.obj n ⟶ T)
    (hε : ∀ {n m : SimplexCategoryᵒᵖ} (σ : n ⟶ m), P.map σ ≫ ε m = ε n)
    (I : CochainComplex (Sheaf J (ModuleCat.{1} A)) ℤ) (m : ℤ) (hm : I.IsStrictlyGE m)
    (hI : ∀ i, Injective (I.X i)) :
    QuasiIso (nerveToTotal
      (((sheafToPresheaf J (ModuleCat.{1} A)).mapHomologicalComplex (.up ℤ)).obj I) ε hε) := by
  let N := ((sheafToPresheaf J (ModuleCat.{1} A)).mapHomologicalComplex (.up ℤ)).obj I
  have hN (i : ℤ) : Injective (N.X i) :=
    have := hI i
    Sheaf.injective_obj (I.X i)
  refine cechAugment_quasiIso (nerveAugmentation N ε hε) m (fun n => ?_) ?_ ?_ fun n => ?_
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact Functor.map_isZero (sheafToPresheaf J (ModuleCat.{1} A) ⋙
      (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj (P.obj (op ⦋n⦌)).op)
        (I.isZero_of_isStrictlyGE m i hi)
  · refine mono_of_values _ fun i d => ?_
    exact cosections_separated (I.X i) (H.toBase d.unop) (H.unique d.unop) ((ε (op ⦋0⦌)).app d.unop)
      (H.nerve d.unop) (H.covers d.unop)
  · refine exact_of_values _ fun i d x hx => ?_
    exact cosections_glue (I.X i) (H.toBase d.unop) (H.unique d.unop) ((ε (op ⦋0⦌)).app d.unop)
      (H.nerve d.unop) (H.covers d.unop) x
        ((ConcreteCategory.congr_hom (nerveSections_d N P 0 i d) x).symm.trans hx)
  · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
    refine exact_of_values _ fun i d x hx => ?_
    have := hN i
    obtain ⟨y, hy⟩ := faceSum_exact (N.X i) (H.nerve d.unop) n x
      ((ConcreteCategory.congr_hom (nerveSections_d N P (n + 1) i d) x).symm.trans hx)
    exact ⟨y, (ConcreteCategory.congr_hom (nerveSections_d N P n i d) y).trans hy⟩

end Descent

end Masullo.Foundations.PrismaticSite.AOmega.DerivedCech
