module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_DerivedCechSections_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_CechComparison_Total
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Strict representatives of maps to a bounded below complex of injective objects

Paper: BMS §5 and Proposition 9.14. Let `M` be a bounded below complex of injective objects which
represents an object `K` of the derived category. Every map from a complex `N` to `K` in the derived
category is represented by a map of complexes from `N` to `M`, and two representatives are homotopic.
Over a simplicial diagram a representative gives a map of cosimplicial complexes, and two
representatives give homotopic maps of total complexes.

* `InjectiveModel.lift`, `InjectiveModel.lift_spec`, `InjectiveModel.lift_homotopy`.
* `nerveModules`, `nerveSingle`: the sections over a simplicial diagram of a presheaf in degree zero.
* `singleAugmentation`, `singleAugmentation_nerve`: augmentations in degree zero.
* `nerveSectionsHomotopy`: homotopies of total complexes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DerivedCech

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology
open ProperPullback

attribute [local instance] HasDerivedCategory.standard

section Lift

variable {V : Type 2} [Category.{1} V] [Abelian V] {K : DerivedCategory V}

/-- The complex of an injective model is K-injective. -/
theorem InjectiveModel.isKInjective (M : InjectiveModel K) : M.complex.IsKInjective := by
  have := M.bounded
  have := M.injective
  exact CochainComplex.isKInjective_of_injective M.complex M.bound

/-- Every map in the derived category to an object with an injective model is represented by a map of
complexes. -/
theorem InjectiveModel.exists_lift (M : InjectiveModel K) (N : CochainComplex V ℤ)
    (u : DerivedCategory.Q.obj N ⟶ K) :
    ∃ φ : N ⟶ M.complex, DerivedCategory.Q.map φ ≫ M.iso.hom = u := by
  have := M.isKInjective
  let α := DerivedCategory.quotientCompQhIso V
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient V (.up ℤ)).obj N) M.complex).surjective
      (α.hom.app N ≫ (u ≫ M.iso.inv) ≫ α.inv.app M.complex)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient V (.up ℤ)).map_surjective g
  refine ⟨φ, (Iso.eq_comp_inv _).mp ?_⟩
  have h := α.hom.naturality φ
  rw [← cancel_epi (α.hom.app N), ← h]
  refine (congrArg (· ≫ α.hom.app M.complex) hg).trans ?_
  simp only [Category.assoc, Iso.inv_hom_id_app]
  exact congrArg (α.hom.app N ≫ u ≫ ·) (Category.comp_id _)

/-- A map of complexes representing a map in the derived category. -/
def InjectiveModel.lift (M : InjectiveModel K) (N : CochainComplex V ℤ)
    (u : DerivedCategory.Q.obj N ⟶ K) : N ⟶ M.complex := (M.exists_lift N u).choose

theorem InjectiveModel.lift_spec (M : InjectiveModel K) (N : CochainComplex V ℤ)
    (u : DerivedCategory.Q.obj N ⟶ K) :
    DerivedCategory.Q.map (M.lift N u) ≫ M.iso.hom = u := (M.exists_lift N u).choose_spec

/-- Two maps of complexes to an injective model with the same image in the derived category are
homotopic. -/
theorem InjectiveModel.lift_homotopy (M : InjectiveModel K) {N : CochainComplex V ℤ}
    (φ ψ : N ⟶ M.complex)
    (h : DerivedCategory.Q.map φ ≫ M.iso.hom = DerivedCategory.Q.map ψ ≫ M.iso.hom) :
    Nonempty (Homotopy φ ψ) := by
  have := M.isKInjective
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ((CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient V (.up ℤ)).obj N) M.complex).injective ?_)⟩
  let α := DerivedCategory.quotientCompQhIso V
  have h' := (cancel_mono M.iso.hom).mp h
  refine (cancel_mono (α.hom.app M.complex)).mp ?_
  exact (α.hom.naturality φ).trans ((congrArg (α.hom.app N ≫ ·) h').trans (α.hom.naturality ψ).symm)

end Lift

attribute [local instance 10000] directSheafify

section Single

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]

/-- The sections of a presheaf of modules over a simplicial diagram, as a cosimplicial presheaf. -/
@[expose] def nerveModules (M : Cᵒᵖ ⥤ ModuleCat.{1} A) (P : SimplicialObject (D ⥤ C)) :
    CosimplicialObject (Dᵒᵖ ⥤ ModuleCat.{1} A) where
  obj n := (P.obj (op n)).op ⋙ M
  map σ := Functor.whiskerRight (NatTrans.op (P.map σ.op)) M
  map_id n := NatTrans.ext (funext fun b => (congrArg (fun u => M.map (Quiver.Hom.op (NatTrans.app u b.unop)))
    (P.map_id (op n))).trans (CategoryTheory.Functor.map_id _ _))
  map_comp σ τ := NatTrans.ext (funext fun b => (congrArg (fun u =>
    M.map (Quiver.Hom.op (NatTrans.app u b.unop))) (P.map_comp τ.op σ.op)).trans
      (CategoryTheory.Functor.map_comp _ _ _))

/-- A map of presheaves of modules on the sections over a simplicial diagram. -/
@[expose] def nerveModulesMap {M M' : Cᵒᵖ ⥤ ModuleCat.{1} A} (u : M ⟶ M')
    (P : SimplicialObject (D ⥤ C)) : nerveModules M P ⟶ nerveModules M' P where
  app n := Functor.whiskerLeft (P.obj (op n)).op u
  naturality _ _ _ := NatTrans.ext (funext fun _ => u.naturality _)

/-- The sections over a diagram of a presheaf placed in degree zero. -/
def singleSections (M : Cᵒᵖ ⥤ ModuleCat.{1} A) (T : D ⥤ C) :
    (HomologicalComplex.single (Dᵒᵖ ⥤ ModuleCat.{1} A) (.up ℤ) 0).obj (T.op ⋙ M) ≅
      complexSections ((HomologicalComplex.single (Cᵒᵖ ⥤ ModuleCat.{1} A) (.up ℤ) 0).obj M) T :=
  ((HomologicalComplex.singleMapHomologicalComplex
    ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T.op) (.up ℤ) 0).app M).symm

/-- In degree zero the comparison is the identity of the sections. -/
theorem singleSections_f (M : Cᵒᵖ ⥤ ModuleCat.{1} A) (T : D ⥤ C) :
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (T.op ⋙ M)).inv ≫ (singleSections M T).hom.f 0 =
      ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T.op).map
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv := by
  have h := HomologicalComplex.singleMapHomologicalComplex_inv_app_self
    ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T.op) (.up ℤ) 0 M
  exact (congrArg (_ ≫ ·) h).trans (Iso.inv_hom_id_assoc _ _)

/-- Restriction along a map of diagrams on sections in degree zero. -/
theorem singleSections_naturality (M : Cᵒᵖ ⥤ ModuleCat.{1} A) {T T' : D ⥤ C} (a : T' ⟶ T) :
    (HomologicalComplex.single (Dᵒᵖ ⥤ ModuleCat.{1} A) (.up ℤ) 0).map
        (Functor.whiskerRight (NatTrans.op a) M) ≫ (singleSections M T').hom =
      (singleSections M T).hom ≫ complexRestrict _ a := by
  refine HomologicalComplex.from_single_hom_ext ?_
  refine (cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (T.op ⋙ M)).inv).mp ?_
  have h₁ := (congrArg (· ≫ (singleSections M T').hom.f 0)
    (HomologicalComplex.single_map_f_self (.up ℤ) 0 (Functor.whiskerRight (NatTrans.op a) M)))
  have h₂ := ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map (NatTrans.op a)).naturality
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv
  refine (congrArg (_ ≫ ·) h₁).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) (singleSections_f M T)).symm.trans (Category.assoc _ _ _))
  refine Eq.trans ?_ h₂.symm
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (_ ≫ ·) (singleSections_f M T')

/-- Paper: BMS §5. The sections over a simplicial diagram of a presheaf in degree zero are the
cosimplicial complex in degree zero of its sections. -/
def nerveSingle (M : Cᵒᵖ ⥤ ModuleCat.{1} A) (P : SimplicialObject (D ⥤ C)) :
    degreeZero.obj (nerveModules M P) ≅
      nerveSections ((HomologicalComplex.single (Cᵒᵖ ⥤ ModuleCat.{1} A) (.up ℤ) 0).obj M) P :=
  NatIso.ofComponents (fun n => singleSections M (P.obj (op n)))
    fun σ => singleSections_naturality M (P.map σ.op)

theorem nerveSingle_app (M : Cᵒᵖ ⥤ ModuleCat.{1} A) (P : SimplicialObject (D ⥤ C))
    (n : SimplexCategory) :
    (nerveSingle M P).hom.app n = (singleSections M (P.obj (op n))).hom := by rfl

/-- The comparison in degree zero is natural in the presheaf. -/
theorem nerveSingle_naturality {M M' : Cᵒᵖ ⥤ ModuleCat.{1} A} (u : M ⟶ M')
    (P : SimplicialObject (D ⥤ C)) :
    degreeZero.map (nerveModulesMap u P) ≫ (nerveSingle M' P).hom = (nerveSingle M P).hom ≫
      nerveSectionsMap P ((HomologicalComplex.single (Cᵒᵖ ⥤ ModuleCat.{1} A) (.up ℤ) 0).map u) :=
  NatTrans.ext (funext fun n => ((HomologicalComplex.singleMapHomologicalComplex
    ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj (P.obj (op n)).op)
      (.up ℤ) 0).inv.naturality u))

theorem nerveSectionsMap_comp {N₁ N₂ N₃ : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ}
    (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃) (P : SimplicialObject (D ⥤ C)) :
    nerveSectionsMap P (f ≫ g) = nerveSectionsMap P f ≫ nerveSectionsMap P g :=
  NatTrans.ext (funext fun n => (((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj
    (P.obj (op n)).op).mapHomologicalComplex (.up ℤ)).map_comp f g)

section Augmentation

variable (M : Cᵒᵖ ⥤ ModuleCat.{1} A) {P : SimplicialObject (D ⥤ C)} {T : D ⥤ C}
  (ε : ∀ n, P.obj n ⟶ T)

/-- The restriction maps from the sections over the augmentation to the sections over a simplicial
diagram. -/
def modulesAugmentation (hε : ∀ {n m : SimplexCategoryᵒᵖ} (σ : n ⟶ m), P.map σ ≫ ε m = ε n) :
    (Functor.const SimplexCategory).obj (T.op ⋙ M) ⟶ nerveModules M P where
  app n := Functor.whiskerRight (NatTrans.op (ε (op n))) M
  naturality _ _ σ := NatTrans.ext (funext fun b => (Category.id_comp _).trans
    ((congrArg (fun u => M.map (Quiver.Hom.op (NatTrans.app u b.unop))) (hε σ.op)).symm.trans
      (M.map_comp _ _)))

theorem modulesAugmentation_app (hε : ∀ {n m : SimplexCategoryᵒᵖ} (σ : n ⟶ m), P.map σ ≫ ε m = ε n)
    (n : SimplexCategory) : (modulesAugmentation M ε hε).app n =
      Functor.whiskerRight (NatTrans.op (ε (op n))) M := by rfl

/-- The augmentation of the cosimplicial complex in degree zero. -/
def singleAugmentation (hε : ∀ {n m : SimplexCategoryᵒᵖ} (σ : n ⟶ m), P.map σ ≫ ε m = ε n) :
    (Functor.const SimplexCategory).obj
      ((HomologicalComplex.single (Dᵒᵖ ⥤ ModuleCat.{1} A) (.up ℤ) 0).obj (T.op ⋙ M)) ⟶
        degreeZero.obj (nerveModules M P) where
  app n := (HomologicalComplex.single _ (.up ℤ) 0).map ((modulesAugmentation M ε hε).app n)
  naturality _ _ σ := (Category.id_comp _).trans
    ((congrArg (HomologicalComplex.single _ (.up ℤ) 0).map ((Category.id_comp _).symm.trans
      ((modulesAugmentation M ε hε).naturality σ))).trans (Functor.map_comp _ _ _))

theorem singleAugmentation_app (hε : ∀ {n m : SimplexCategoryᵒᵖ} (σ : n ⟶ m), P.map σ ≫ ε m = ε n)
    (n : SimplexCategory) : (singleAugmentation M ε hε).app n =
      (HomologicalComplex.single _ (.up ℤ) 0).map ((modulesAugmentation M ε hε).app n) := by rfl

/-- The augmentation in degree zero is the augmentation of the sections of a presheaf in degree zero,
also after a map to another complex of presheaves. -/
theorem singleAugmentation_nerve
    (hε : ∀ {n m : SimplexCategoryᵒᵖ} (σ : n ⟶ m), P.map σ ≫ ε m = ε n)
    {N : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ}
    (f : (HomologicalComplex.single (Cᵒᵖ ⥤ ModuleCat.{1} A) (.up ℤ) 0).obj M ⟶ N) :
    singleAugmentation M ε hε ≫ (nerveSingle M P).hom ≫ nerveSectionsMap P f =
      (Functor.const SimplexCategory).map ((singleSections M T).hom ≫ complexSectionsMap f T) ≫
        nerveAugmentation N ε hε := by
  refine NatTrans.ext (funext fun n => ?_)
  have h₁ := singleSections_naturality M (ε (op n))
  have h₂ := complexRestrict_map f (ε (op n))
  change (singleAugmentation M ε hε).app n ≫ (nerveSingle M P).hom.app n ≫
    complexSectionsMap f (P.obj (op n)) = ((singleSections M T).hom ≫ complexSectionsMap f T) ≫
      complexRestrict N (ε (op n))
  rw [singleAugmentation_app, modulesAugmentation_app, nerveSingle_app, Category.assoc, h₂]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _))

end Augmentation

end Single

section Presheaves

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {A : Type 1} [CommRing A]

/-- The map of complexes of presheaves underlying a map from a sheaf in degree zero to a complex of
sheaves. -/
def presheafLift {M : Sheaf J (ModuleCat.{1} A)} {I : CochainComplex (Sheaf J (ModuleCat.{1} A)) ℤ}
    (φ : (HomologicalComplex.single _ (.up ℤ) 0).obj M ⟶ I) :
    (HomologicalComplex.single (Cᵒᵖ ⥤ ModuleCat.{1} A) (.up ℤ) 0).obj M.obj ⟶
      ((sheafToPresheaf J (ModuleCat.{1} A)).mapHomologicalComplex (.up ℤ)).obj I :=
  (HomologicalComplex.singleMapHomologicalComplex (sheafToPresheaf J (ModuleCat.{1} A))
    (.up ℤ) 0).inv.app M ≫ ((sheafToPresheaf J (ModuleCat.{1} A)).mapHomologicalComplex (.up ℤ)).map φ

/-- In degree zero the map of presheaves is the map of the underlying presheaves. -/
theorem presheafLift_f {M : Sheaf J (ModuleCat.{1} A)}
    {I : CochainComplex (Sheaf J (ModuleCat.{1} A)) ℤ}
    (φ : (HomologicalComplex.single _ (.up ℤ) 0).obj M ⟶ I) :
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M.obj).inv ≫ (presheafLift φ).f 0 =
      (sheafToPresheaf J (ModuleCat.{1} A)).map
        ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv ≫ φ.f 0) := by
  have h := HomologicalComplex.singleMapHomologicalComplex_inv_app_self
    (sheafToPresheaf J (ModuleCat.{1} A)) (.up ℤ) 0 M
  refine (congrArg (fun t => (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M.obj).inv ≫ t ≫
    (sheafToPresheaf J (ModuleCat.{1} A)).map (φ.f 0)) h).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Iso.inv_hom_id_assoc _ _).trans ?_)
  exact ((sheafToPresheaf J (ModuleCat.{1} A)).map_comp _ _).symm

/-- Homotopic maps of complexes of sheaves give homotopic maps of complexes of presheaves. -/
def presheafLiftHomotopy {M : Sheaf J (ModuleCat.{1} A)}
    {I : CochainComplex (Sheaf J (ModuleCat.{1} A)) ℤ}
    {φ ψ : (HomologicalComplex.single _ (.up ℤ) 0).obj M ⟶ I} (h : Homotopy φ ψ) :
    Homotopy (presheafLift φ) (presheafLift ψ) :=
  ((sheafToPresheaf J (ModuleCat.{1} A)).mapHomotopy h).compLeft _

end Presheaves

section Homotopies

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]
  {N N' : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ} {f g : N ⟶ N'}

/-- Paper: BMS §5. A homotopy of maps of complexes of presheaves gives a homotopy of the maps of total
complexes of sections over a simplicial diagram. -/
def nerveSectionsHomotopy (h : Homotopy f g) (P : SimplicialObject (D ⥤ C)) :
    Homotopy (cechTotal.map (nerveSectionsMap P f)) (cechTotal.map (nerveSectionsMap P g)) :=
  cechTotalHomotopy (fun n => ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj
    (P.obj (op n)).op).mapHomotopy h) fun σ i j =>
      (((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map (NatTrans.op (P.map σ.op))).naturality
        (h.hom i j))

end Homotopies

end Masullo.Foundations.PrismaticSite.AOmega.DerivedCech
