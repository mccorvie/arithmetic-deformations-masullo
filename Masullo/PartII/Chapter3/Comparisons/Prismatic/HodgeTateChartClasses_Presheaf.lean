module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf

/-!
# Cohomology of derived sections as a presheaf

Complete, Theorem II.3.8.3.1, p. 209. For a complex `K` of étale sheaves of `S`-modules on a formal
target, `sectionCohomology X S K j` is the presheaf `V ↦ Hʲ(RΓ(V, K))` on all formal étale charts,
with the restriction maps of derived sections. It is a presheaf. It is not the cohomology sheaf of
`K`, whose sections on `V` are in general different.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.HodgeTate
attribute [local instance] HasDerivedCategory.standard

universe u

section Transformations

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]

/-- The identity transformation induces the identity on derived categories. -/
theorem derived_id {F₁ : D ⥤ E} [F₁.Additive] [PreservesFiniteLimits F₁]
    [PreservesFiniteColimits F₁] : NatTrans.mapDerivedCategory (𝟙 F₁) = 𝟙 _ := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso D (ComplexShape.up ℤ)) fun X => ?_
  have h : (NatTrans.mapHomologicalComplex (𝟙 F₁) (.up ℤ)).app X = 𝟙 _ := by
    ext i
    rfl
  rw [NatTrans.mapDerivedCategory_app_Q_obj, h, CategoryTheory.Functor.map_id]
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.hom_inv_id_app _ _)

/-- Transformations induced on derived categories compose. -/
theorem derived_comp {F₁ F₂ F₃ : D ⥤ E} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
    [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃] (a : F₁ ⟶ F₂) (b : F₂ ⟶ F₃) :
    NatTrans.mapDerivedCategory (a ≫ b) =
      NatTrans.mapDerivedCategory a ≫ NatTrans.mapDerivedCategory b := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso D (ComplexShape.up ℤ)) fun X => ?_
  have h : (NatTrans.mapHomologicalComplex (a ≫ b) (.up ℤ)).app X =
      (NatTrans.mapHomologicalComplex a (.up ℤ)).app X ≫
        (NatTrans.mapHomologicalComplex b (.up ℤ)).app X := by
    ext i
    rfl
  rw [NatTrans.comp_app, NatTrans.mapDerivedCategory_app_Q_obj,
    NatTrans.mapDerivedCategory_app_Q_obj, NatTrans.mapDerivedCategory_app_Q_obj, h,
    CategoryTheory.Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

end Transformations

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)
  (S : Type u) [CommRing S]

theorem chartRestrict_id (V : FormalEt X) : chartRestrict X S (𝟙 V) = 𝟙 _ := by
  refine NatTrans.ext (funext fun K => ?_)
  exact NatTrans.congr_app ((congrArg NatTrans.mapDerivedCategory
    ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} S)).map_id (op V))).trans derived_id)
      ((sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor.obj K)

theorem chartRestrict_comp {U V W : FormalEt X} (a : U ⟶ V) (b : V ⟶ W) :
    chartRestrict X S (a ≫ b) = chartRestrict X S b ≫ chartRestrict X S a := by
  refine NatTrans.ext (funext fun K => ?_)
  exact NatTrans.congr_app ((congrArg NatTrans.mapDerivedCategory
    ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} S)).map_comp b.op a.op)).trans
      (derived_comp _ _))
        ((sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor.obj K)

variable (K : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S)))

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. The presheaf `V ↦ Hʲ(RΓ(V, K))` on the formal étale
charts. No sheafification is made. -/
@[expose] def sectionCohomology (j : ℕ) : (FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} S where
  obj V := (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (j : ℤ)).obj
    ((chartSections X S V.unop).obj K)
  map r := (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (j : ℤ)).map
    ((chartRestrict X S r.unop).app K)
  map_id V := by
    refine (congrArg (fun t => (DerivedCategory.homologyFunctor _ (j : ℤ)).map (NatTrans.app t K))
      (chartRestrict_id X S V.unop)).trans ?_
    exact CategoryTheory.Functor.map_id _ _
  map_comp r s := by
    refine (congrArg (fun t => (DerivedCategory.homologyFunctor _ (j : ℤ)).map (NatTrans.app t K))
      (chartRestrict_comp X S s.unop r.unop)).trans ?_
    exact CategoryTheory.Functor.map_comp _ _ _

theorem sectionCohomology_map (j : ℕ) {V W : FormalEt X} (r : V ⟶ W) :
    (sectionCohomology X S K j).map r.op =
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (j : ℤ)).map
        ((chartRestrict X S r).app K) := by rfl

end Masullo.ADIV.PrimeComparison.HodgeTateChart
