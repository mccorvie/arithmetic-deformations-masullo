module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Diagrams
import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.LeftTExactness

/-!
# One resolution for the derived sections over all diagrams

Paper: BMS §5 and Proposition 9.14. Let `K` be a bounded below complex of sheaves of modules on a site.
We choose one bounded below complex `I` of injective sheaves which represents `K`. For every diagram `T`
of objects of the site the complex of presheaves `d ↦ I(T d)` represents the derived sections
`sectionsOver J A T K`. The identification is compatible with every map of diagrams. In this way all
restriction maps are given by maps of complexes before passage to the derived category.

* `InjectiveModel`, `exists_injectiveModel`: the representing complex.
* `complexSections`, `complexRestrict`: the sections of a complex of presheaves over a diagram.
* `InjectiveModel.sectionsIso`, `InjectiveModel.sectionsIso_natural`: the comparison with the derived
  sections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DerivedCech

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly FormalLeg PrincipalOpens

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

section Model

variable {V : Type 2} [Category.{1} V] [Abelian V]

/-- A bounded below complex of injective objects representing an object of the derived category. -/
structure InjectiveModel (K : DerivedCategory V) : Type 2 where
  /-- The complex. -/
  complex : CochainComplex V ℤ
  /-- The terms vanish below this degree. -/
  bound : ℤ
  /-- The complex vanishes below `bound`. -/
  bounded : complex.IsStrictlyGE bound
  /-- The terms are injective. -/
  injective : ∀ i, Injective (complex.X i)
  /-- The complex represents the given object. -/
  iso : DerivedCategory.Q.obj complex ≅ K

/-- Every bounded below object is represented by a bounded below complex of injective objects. -/
theorem exists_injectiveModel [EnoughInjectives V] (K : DerivedCategory V)
    (h : TStructure.t.plus K) : Nonempty (InjectiveModel K) := by
  obtain ⟨n, hn⟩ := h
  have hK : K.IsGE n := hn
  let X := DerivedCategory.Q.objPreimage K
  let e : DerivedCategory.Q.obj X ≅ K := DerivedCategory.Q.objObjPreimageIso K
  have hX : X.IsGE n := by
    rw [← DerivedCategory.isGE_Q_obj_iff]
    exact TStructure.t.isGE_of_iso e.symm n
  obtain ⟨R, -, hR⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE n X
  have := R.quasiIso
  exact ⟨⟨R.cocomplex, n, hR, R.injective, (asIso (DerivedCategory.Q.map R.ι)).symm ≪≫ e⟩⟩

variable {W : Type 2} [Category.{1} W] [Abelian W] [IsGrothendieckAbelian.{1} V]

/-- The values of an additive functor on the terms of the model compute its derived functor. -/
def InjectiveModel.valueIso {K : DerivedCategory V} (M : InjectiveModel K) (F : V ⥤ W) [F.Additive] :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj M.complex) ≅
      (totalRightDerived F).obj K := by
  have := M.bounded
  have := M.injective
  have : M.complex.IsKInjective := CochainComplex.isKInjective_of_injective M.complex M.bound
  have := isIso_totalRightDerivedUnit_app_of_isKInjective F M.complex
  exact (DerivedCategory.quotientCompQhIso W).symm.app _ ≪≫
    DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (.up ℤ)).symm.app M.complex) ≪≫
    asIso (((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso V (.up ℤ))).app ((HomotopyCategory.quotient V (.up ℤ)).obj M.complex)) ≪≫
    (totalRightDerived F).mapIso ((DerivedCategory.quotientCompQhIso V).app M.complex ≪≫ M.iso)

end Model

section Sections

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]

/-- The sections `d ↦ N(T d)` of a complex of presheaves over a diagram `T`. -/
@[expose] def complexSections (N : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ) (T : D ⥤ C) :
    CochainComplex (Dᵒᵖ ⥤ ModuleCat.{1} A) ℤ :=
  (((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T.op).mapHomologicalComplex (.up ℤ)).obj N

variable (N N' : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ) {T T' T'' : D ⥤ C}

/-- Restriction of sections along a map of diagrams, as a map of complexes. -/
@[expose] def complexRestrict (a : T' ⟶ T) : complexSections N T ⟶ complexSections N T' :=
  (NatTrans.mapHomologicalComplex ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map
    (NatTrans.op a)) (.up ℤ)).app N

theorem complexRestrict_f (a : T' ⟶ T) (i : ℤ) (d : Dᵒᵖ) :
    ((complexRestrict N a).f i).app d = (N.X i).map (a.app d.unop).op := rfl

theorem complexRestrict_id : complexRestrict N (𝟙 T) = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun i => NatTrans.ext (funext fun _ => (N.X i).map_id _)

theorem complexRestrict_comp (a : T' ⟶ T) (b : T'' ⟶ T') :
    complexRestrict N (b ≫ a) = complexRestrict N a ≫ complexRestrict N b :=
  HomologicalComplex.hom_ext _ _ fun i => NatTrans.ext (funext fun _ => (N.X i).map_comp _ _)

variable {N N'}

/-- The map of sections over a diagram given by a map of complexes of presheaves. -/
@[expose] def complexSectionsMap (f : N ⟶ N') (T : D ⥤ C) :
    complexSections N T ⟶ complexSections N' T :=
  (((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T.op).mapHomologicalComplex (.up ℤ)).map f

theorem complexRestrict_map (f : N ⟶ N') (a : T' ⟶ T) :
    complexSectionsMap f T ≫ complexRestrict N' a = complexRestrict N a ≫ complexSectionsMap f T' :=
  (NatTrans.mapHomologicalComplex ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map
    (NatTrans.op a)) (.up ℤ)).naturality f

end Sections

section Sheaves

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {J : GrothendieckTopology C}
  {A : Type 1} [CommRing A] {K : DerivedCategory (Sheaf J (ModuleCat.{1} A))}

/-- The complex of presheaves underlying the model. -/
@[expose] def InjectiveModel.presheaves (M : InjectiveModel K) :
    CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ :=
  ((sheafToPresheaf J (ModuleCat.{1} A)).mapHomologicalComplex (.up ℤ)).obj M.complex

/-- Paper: BMS §5. The sections of the model over a diagram represent the derived sections over the
diagram. The same complex is used for all diagrams. -/
def InjectiveModel.sectionsIso (M : InjectiveModel K) (T : D ⥤ C) :
    DerivedCategory.Q.obj (complexSections M.presheaves T) ≅ sectionsOver J A T K :=
  ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T.op).mapDerivedCategoryFactors.symm.app
      M.presheaves ≪≫
    ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T.op).mapDerivedCategory.mapIso
      (M.valueIso (sheafToPresheaf J (ModuleCat.{1} A)))

/-- The comparison with derived sections carries restriction of the sections of the model to
`sectionsRestrict`, for every map of diagrams. -/
theorem InjectiveModel.sectionsIso_natural (M : InjectiveModel K) {T T' : D ⥤ C} (a : T' ⟶ T) :
    DerivedCategory.Q.map (complexRestrict M.presheaves a) ≫ (M.sectionsIso T').hom =
      (M.sectionsIso T).hom ≫ sectionsRestrict J A a K := by
  let τ := (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map (NatTrans.op a)
  have h₁ := NatTrans.mapDerivedCategory_app_Q_obj τ M.presheaves
  have h₂ := (NatTrans.mapDerivedCategory τ).naturality
    (M.valueIso (sheafToPresheaf J (ModuleCat.{1} A))).hom
  have h₃ : DerivedCategory.Q.map (complexRestrict M.presheaves a) ≫
      (((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T'.op).mapDerivedCategoryFactors.inv.app
        M.presheaves) =
      ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T.op).mapDerivedCategoryFactors.inv.app
        M.presheaves ≫ (NatTrans.mapDerivedCategory τ).app (DerivedCategory.Q.obj M.presheaves) := by
    rw [h₁, Iso.inv_hom_id_app_assoc]
    rfl
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm)))

end Sheaves

end Masullo.Foundations.PrismaticSite.AOmega.DerivedCech
