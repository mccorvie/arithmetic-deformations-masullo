module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparisonGlobal

/-!
# Pullback on the completed étale chart complexes

Complete, Theorem I.3.2.1.4, pp. 84–85, clauses c2 and c4. We work over ℋ.
For a morphism of smooth schemes, restrict to pairs of charts, apply the
completed substitution on each pair and glue on the source. The comparison
with completion of sections already commutes with this map on complexes.
-/

public section
noncomputable section

namespace Masullo.Complete.CrystallineSite

open CategoryTheory Limits AlgebraicGeometry Masullo.ADII Masullo.ADII.Hab
  Masullo.ADII.Hab.TaylorNatural Masullo.Complete.Globalisation

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "Tay" => (taylorCompletionComplex : Cx ⥤ Cx)

namespace PairedSite

/-- Restriction to pairs computes sections of any complex of sheaves on the
affine étale basis of the source. The sheaf condition can be checked in each degree. -/
theorem pairSections_isIso_of_termwise {X Y : SmSch} (f : X ⟶ Y)
    (A : X.obj.AffineEtaleᵒᵖ ⥤ Cx)
    (hA : ∀ n, Presheaf.IsSheaf (Scheme.AffineEtale.topology X.obj) (termPresheaf A n)) :
    IsIso (limit.pre A (pairSource f)) := by
  apply pairSource_limit_isIso f A
  refine (Presheaf.isSheaf_iff_isLimit _ _).mpr fun _ S hS => ?_
  refine ⟨HomologicalComplex.isLimitOfEval _ _ fun n => ?_⟩
  exact ((Presheaf.isSheaf_iff_isLimit _ _).mp (hA n) S hS).some

end PairedSite

namespace TaylorGlobal

open PairedSite

/-- Paper: Complete Theorem I.3.2.1.4, p. 85, clause c2. The first comparison
in (I.3.2.1.5) is an isomorphism in the derived category of ℋ-modules. -/
theorem siteOmega (N : PairedSite.NaturalComparison) (M : HabiroModel) (Y : SmSch) :
    IsIso (siteToOmega N M Y) :=
  siteToOmega_isIso N M Y

section Pullback

variable (M : HabiroModel) {X Y : SmSch} (f : X ⟶ Y)

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. Pull back completed sections
by the Taylor completion of the substitution on each pair of charts.
Only the restriction to pairs on the source scheme is inverted. -/
@[expose] def omegaPairMap : limit (etaleOmega M Y).val ⟶ limit (etaleOmega M X).val :=
  limit.pre (etaleOmega M Y).val (pairTarget f) ≫
    limMap (Functor.whiskerRight (M.pull f) Tay) ≫
    @inv _ _ _ _ (limit.pre (etaleOmega M X).val (pairSource f))
      (pairSections_isIso_of_termwise f _ (etaleOmega M X).isSheaf)

/-- On every pair, the restriction of the pulled back section is the completed
chart map applied to the restriction of the original section. -/
theorem omegaPairMap_π (p : ChartPairs f) :
    omegaPairMap M f ≫ limit.π (etaleOmega M X).val ((pairSource f).obj p) =
      limit.π (etaleOmega M Y).val ((pairTarget f).obj p) ≫ (Tay).map ((M.pull f).app p) := by
  have := pairSections_isIso_of_termwise f _ (etaleOmega M X).isSheaf
  erw [← limit.pre_π (etaleOmega M X).val (pairSource f) p, omegaPairMap,
    Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, limMap_π, limit.pre_π_assoc]
  rfl

/-- The substitution used in `omegaPairMap` extends the completed affine rule
along the two units, as an equality of maps of diagrams on chart pairs. -/
theorem omegaPairMap_unit :
    Functor.whiskerLeft (pairTarget f) (etaleOmega M Y).unit ≫
        Functor.whiskerRight (M.pull f) Tay =
      Functor.whiskerRight (pairRule f) Tay ≫
        Functor.whiskerLeft (pairSource f) (etaleOmega M X).unit :=
  NatTrans.ext (funext fun p => omegaPullback_unit M f p)

/-- Completion of the pullback over ℋ agrees with pullback on the completed
complexes under the canonical maps from completion of sections. -/
theorem omegaPairMap_post :
    limit.post (M.model Y).val Tay ≫ omegaPairMap M f =
      (Tay).map (M.pullbackComplex f) ≫ limit.post (M.model X).val Tay := by
  have := pairSections_isIso_of_termwise f _ (etaleOmega M X).isSheaf
  apply (cancel_mono (limit.pre (etaleOmega M X).val (pairSource f))).mp
  apply limit.hom_ext
  intro p
  erw [Category.assoc, limit.pre_π, Category.assoc, omegaPairMap_π, ← Category.assoc, limit.post_π,
    Category.assoc, limit.pre_π, Category.assoc, limit.post_π,
    ← Functor.map_comp, ← Functor.map_comp, HabiroModel.pullbackComplex_π]

/-- Paper: Complete Theorem I.3.2.1.4, p. 85, clause c4. The map constructed
on completed chart pairs represents the pullback coming from ℋ. -/
theorem omegaPairMap_eq : DerivedCategory.Q.map (omegaPairMap M f) = omegaPullback M f := by
  have : IsIso (limit.post (M.model Y).val Tay) := completion_post (M.model Y).val
  unfold omegaPullback
  apply congrArg DerivedCategory.Q.map
  exact (IsIso.eq_inv_comp (limit.post (M.model Y).val Tay)).mpr (omegaPairMap_post M f)

end Pullback

section Naturality

variable (N : PairedSite.NaturalComparison) (M : HabiroModel) {X Y : SmSch} (f : X ⟶ Y)

/-- Paper: Complete Theorem I.3.2.1.4, p. 85, clause c4. Both arrows of
(I.3.2.1.5) commute with the pullback on completed chart pairs. The other
vertical maps are the pullback on the completed site and the completion
of the étale pullback over ℋ, respectively. -/
theorem omegaPairMap_natural :
    DerivedCategory.Plus.ι.map (PairedSite.completedPullback f) ≫ siteToOmega N M X =
      siteToOmega N M Y ≫ DerivedCategory.Q.map (omegaPairMap M f) ∧
    taylorCompletionFunctor.map (M.pullback f) ≫ etaleCompletion M X =
      etaleCompletion M Y ≫ DerivedCategory.Q.map (omegaPairMap M f) := by
  rw [omegaPairMap_eq]
  exact comparison_natural N M f

/-- Restricting from the joint site to the source gives the same completed
sections as restricting to the target and pulling back on chart pairs. -/
theorem omegaPairMap_restriction :
    DerivedCategory.Plus.ι.map (sourceRestriction f) ≫ siteToOmega N M X =
      DerivedCategory.Plus.ι.map (targetRestriction f) ≫ siteToOmega N M Y ≫
        DerivedCategory.Q.map (omegaPairMap M f) := by
  erw [← targetRestriction_completedPullback f, Functor.map_comp, Category.assoc,
    (omegaPairMap_natural N M f).1]
  rfl

/-- The derived map induced by the chart pairs of an identity is the identity. -/
theorem omegaPairMap_id (X : SmSch) :
    DerivedCategory.Q.map (omegaPairMap M (𝟙 X)) = 𝟙 _ :=
  (omegaPairMap_eq M (𝟙 X)).trans (omegaPullback_id M X)

/-- The maps induced by chart pairs compose contravariantly in the derived category. -/
theorem omegaPairMap_comp {Z : SmSch} (g : Y ⟶ Z) :
    DerivedCategory.Q.map (omegaPairMap M (f ≫ g)) =
      DerivedCategory.Q.map (omegaPairMap M g) ≫ DerivedCategory.Q.map (omegaPairMap M f) := by
  rw [omegaPairMap_eq, omegaPairMap_eq, omegaPairMap_eq]
  exact omegaPullback_comp M f g

end Naturality

/-- Paper: Complete Theorem I.3.2.1.4, p. 85, clause c2. The first comparison
with one natural site comparison and one étale model fixed for all schemes. -/
@[expose] def chosenSiteOmega (Y : SmSch) :
    DerivedCategory.Plus.ι.obj (completedSiteCohomology Y) ≅
      (etaleOmega (Classical.choice nonempty_habiroModel) Y).sections :=
  @asIso _ _ _ _ _ (siteOmega (Classical.choice PairedSite.nonempty_naturalComparison)
    (Classical.choice nonempty_habiroModel) Y)

/-- The chosen comparison intertwines site pullback and the map on chart pairs. -/
theorem chosenSiteOmega_natural {X Y : SmSch} (f : X ⟶ Y) :
    DerivedCategory.Plus.ι.map (PairedSite.completedPullback f) ≫ (chosenSiteOmega X).hom =
      (chosenSiteOmega Y).hom ≫
        DerivedCategory.Q.map (omegaPairMap (Classical.choice nonempty_habiroModel) f) :=
  (omegaPairMap_natural (Classical.choice PairedSite.nonempty_naturalComparison)
    (Classical.choice nonempty_habiroModel) f).1

end TaylorGlobal
end Masullo.Complete.CrystallineSite
