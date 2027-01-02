module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalMayerVietoris
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Derived

/-!
# Derived sections over a diagram of objects of a site

Paper: BMS §5 and Proposition 9.14. For a functor `T` from a category `D` to a site and a complex of
sheaves `K` we consider the complex of presheaves `d ↦ RΓ(T d, K)` on `D`. It is functorial in `T`,
and it is compatible with derived direct images along a functor of sites.

* `sectionsOver`: the complex `d ↦ RΓ(T d, K)`. The complex `principalSections` is of this form.
* `sectionsRestrict`, `sectionsChange`: functoriality in the diagram.
* `sectionsTransport`, `sectionsTransport_natural`: change of the site.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly FormalLeg

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

variable {D C B : Type 1} [Category.{0} D] [Category.{0} C] [Category.{0} B]
  (J : GrothendieckTopology C) (J' : GrothendieckTopology B) (A : Type 1) [CommRing A]

/-- The complex of presheaves `d ↦ RΓ(T d, K)` for a diagram `T` of objects of a site. -/
@[expose] def sectionsOver (T : D ⥤ C) (K : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{1} A) :=
  ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj T.op).mapDerivedCategory.obj
    ((totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A))).obj K)

/-- Restriction of derived sections along a map of diagrams. -/
@[expose] def sectionsRestrict {T T' : D ⥤ C} (a : T' ⟶ T)
    (K : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    sectionsOver J A T K ⟶ sectionsOver J A T' K :=
  (NatTrans.mapDerivedCategory
    ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map (NatTrans.op a))).app _

/-- The map of derived sections given by a map of complexes. -/
@[expose] def sectionsMapOver (T : D ⥤ C) {K L : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    (f : K ⟶ L) : sectionsOver J A T K ⟶ sectionsOver J A T L :=
  ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj T.op).mapDerivedCategory.map
    ((totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A))).map f)

theorem sectionsRestrict_id (T : D ⥤ C) (K : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    sectionsRestrict J A (𝟙 T) K = 𝟙 _ := by
  have h : (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map (NatTrans.op (𝟙 T)) = 𝟙 _ :=
    (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map_id _
  unfold sectionsRestrict
  rw [h, derivedTrans_id]
  rfl

theorem sectionsRestrict_comp {T T' T'' : D ⥤ C} (a : T' ⟶ T) (b : T'' ⟶ T')
    (K : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    sectionsRestrict J A (b ≫ a) K = sectionsRestrict J A a K ≫ sectionsRestrict J A b K := by
  have h : (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map (NatTrans.op (b ≫ a)) =
      (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map (NatTrans.op a) ≫
        (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map (NatTrans.op b) :=
    (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map_comp (NatTrans.op a) (NatTrans.op b)
  unfold sectionsRestrict
  rw [h, derivedTrans_comp]
  rfl

/-- Isomorphic diagrams have isomorphic derived sections. -/
@[expose] def sectionsChange {T T' : D ⥤ C} (i : T' ≅ T)
    (K : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    sectionsOver J A T K ≅ sectionsOver J A T' K where
  hom := sectionsRestrict J A i.hom K
  inv := sectionsRestrict J A i.inv K
  hom_inv_id := by rw [← sectionsRestrict_comp, Iso.inv_hom_id, sectionsRestrict_id]
  inv_hom_id := by rw [← sectionsRestrict_comp, Iso.hom_inv_id, sectionsRestrict_id]

/-- Restriction along a map of diagrams is natural in the complex of sheaves. -/
theorem sectionsRestrict_map {T T' : D ⥤ C} (a : T' ⟶ T)
    {K L : DerivedCategory (Sheaf J (ModuleCat.{1} A))} (f : K ⟶ L) :
    sectionsMapOver J A T f ≫ sectionsRestrict J A a L =
      sectionsRestrict J A a K ≫ sectionsMapOver J A T' f :=
  (NatTrans.mapDerivedCategory
    ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map (NatTrans.op a))).naturality _

variable (u : C ⥤ B) [u.IsContinuous J J'] [RepresentablyFlat u]

/-- Derived sections over `T` of a derived direct image are derived sections over the image of `T`. -/
@[expose] def sectionsTransport (T : D ⥤ C) {K : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {L : DerivedCategory (Sheaf J' (ModuleCat.{1} A))} (e : K ≅ (derivedPush J J' A u).obj L) :
    sectionsOver J A T K ≅ sectionsOver J' A (T ⋙ u) L :=
  ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj T.op).mapDerivedCategory.mapIso
      ((totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A))).mapIso e ≪≫
        (sectionsReindex J J' A u).app L) ≪≫
    (Functor.mapDerivedCategoryCompIso ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj u.op)
      ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj T.op)).app _

/-- The change of the site commutes with restriction along maps of diagrams. -/
theorem sectionsTransport_natural {T T' : D ⥤ C} (a : T' ⟶ T)
    {K : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {L : DerivedCategory (Sheaf J' (ModuleCat.{1} A))} (e : K ≅ (derivedPush J J' A u).obj L) :
    sectionsRestrict J A a K ≫ (sectionsTransport J J' A u T' e).hom =
      (sectionsTransport J J' A u T e).hom ≫ sectionsRestrict J' A (Functor.whiskerRight a u) L := by
  let τ := (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map (NatTrans.op a)
  have h₁ := (NatTrans.mapDerivedCategory τ).naturality
    ((totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A))).mapIso e ≪≫
      (sectionsReindex J J' A u).app L).hom
  have h₂ := NatTrans.congr_app (derivedComp_natural
    ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj u.op) τ)
      ((totalRightDerived (sheafToPresheaf J' (ModuleCat.{1} A))).obj L)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens
