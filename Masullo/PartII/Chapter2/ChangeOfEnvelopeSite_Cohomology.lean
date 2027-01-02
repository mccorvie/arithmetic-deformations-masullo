module

public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Charts
public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Sheaves and cohomology under an isomorphism of diagrams of rings

Complete, Part II, Corollary II.1.4.1.3, p. 147: "In either case the identifications are compatible
with substitutions and give the same site, crystals and comparison maps."

For an isomorphism `e : D ≅ D'` of diagrams of `A`-algebras the change of charts `chartsMap e`
gives an equivalence of the categories of sheaves (`sheafEquivalence`) and an isomorphism of the
cohomologies of the structure sheaves (`cohomologyIso`). The latter is the one which extends
restriction of ordinary global sections along the unit `Γ → RΓ` (`unit_cohomologyIso`), and it
commutes with the comparison with the derived limit over all the rings of the diagram
(`precisionComparison_change`, Lemma II.2.1.2.1, p. 159).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open Masullo.ADIV.PrimewiseComparisonUncompleted
open DerivedCategory.Plus (Q)

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A]

/-! ### Derived sections along an equivalence of sites -/

section Equivalence

variable {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
  (v : T ⥤ S) (J : GrothendieckTopology S) (K : GrothendieckTopology T)

/-- A map of bounded below complexes which is an isomorphism in every degree is an isomorphism. -/
theorem plus_isIso_of_degrees {B : Type*} [Category* B] [Abelian B] {X Y : CochainComplex.Plus B}
    (g : X ⟶ Y) (h : ∀ n, IsIso (g.hom.f n)) : IsIso g := by
  have : IsIso ((CochainComplex.Plus.ι B).map g) :=
    HomologicalComplex.Hom.isIso_of_components g.hom
  exact isIso_of_reflects_iso g (CochainComplex.Plus.ι B)

/-- An equivalence of categories carries injective objects to injective objects. -/
theorem injective_of_isEquivalence {B E : Type*} [Category* B] [Category* E] (F : B ⥤ E)
    [F.IsEquivalence] (Y : B) (hY : Injective Y) : Injective (F.obj Y) :=
  Injective.injective_of_adjoint F.asEquivalence.symm.toAdjunction Y

/-- Restriction of global sections along an equivalence of categories is an isomorphism. -/
theorem sectionsRestriction_isIso [v.IsEquivalence] [v.IsContinuous K J]
    (F : Sheaf J (ModuleCat.{u} A)) : IsIso ((sectionsRestriction A v J K).app F) :=
  inferInstanceAs (IsIso (limit.pre F.obj v.op))

/-- If `v` is an equivalence of categories and restriction of sheaves along `v` is an equivalence,
then restriction of derived global sections along `v`, followed by an isomorphism of coefficients,
is an isomorphism. -/
theorem derivedRestriction_isIso [v.IsEquivalence] [v.IsContinuous K J] [v.IsCocontinuous K J]
    (hv : (sheafRestriction A v J K).IsEquivalence)
    {F : CochainComplex.Plus (Sheaf J (ModuleCat.{u} A))}
    {F' : CochainComplex.Plus (Sheaf K (ModuleCat.{u} A))}
    (φ : Q.obj ((sheafRestriction A v J K).mapCochainComplexPlus.obj F) ⟶ Q.obj F')
    (hφ : IsIso φ) : IsIso (derivedRestriction v J K φ) := by
  have h₁ : IsIso ((sectionsRestriction A v J K).mapCochainComplexPlus.app (injectiveModel F)) :=
    plus_isIso_of_degrees _ fun n => sectionsRestriction_isIso v J K _
  have h₂ : IsIso ((ChartSite.globalSections A K).rightDerivedFunctorPlusUnit.app
      ((sheafRestriction A v J K).mapCochainComplexPlus.obj (injectiveModel F))) :=
    unit_isIso_of_injective _ _ fun n =>
      injective_of_isEquivalence (sheafRestriction A v J K) _ (injectiveModel_injective F n)
  have h₃ := sheafRestriction_inverts v J K F
  have h₄ : IsIso ((derivedGlobalSections A K).map (inv (Q.map
      ((sheafRestriction A v J K).mapCochainComplexPlus.map (toInjectiveModel F))) ≫ φ)) :=
    inferInstance
  exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' (Functor.map_isIso Q _)
    (IsIso.comp_isIso' h₂ h₄))

end Equivalence

/-! ### The equivalence of sheaves -/

section Sheaves

variable {I : Type (u + 1)} [Category.{u} I] {D D' : I ⥤ CommAlgCat.{u} A}

/-- Paper: Complete Corollary II.1.4.1.3, p. 147: "the same site". The change of charts identifies
the site of `D'` with a dense subsite of that of `D`. -/
instance instIsDenseSubsiteChartsMap (e : D ≅ D') : (chartsMap e).IsDenseSubsite
    (ChartSite.EtaleChart.topology D') (ChartSite.EtaleChart.topology D) :=
  have : (chartsEquivalence e).functor.IsCocontinuous (ChartSite.EtaleChart.topology D')
      (ChartSite.EtaleChart.topology D) := instIsCocontinuousChartsMap e
  have : (chartsEquivalence e).inverse.IsCocontinuous (ChartSite.EtaleChart.topology D)
      (ChartSite.EtaleChart.topology D') := instIsCocontinuousChartsMap e.symm
  (chartsEquivalence e).isDenseSubsite_functor_of_isCocontinuous _ _

/-- Paper: Complete Corollary II.1.4.1.3, p. 147: "the same site". The equivalence of the categories
of sheaves, with values in any category, given by `F ↦ F ∘ chartsMap e`. -/
@[expose] def sheafEquivalence (e : D ≅ D') (E : Type*) [Category* E] :
    Sheaf (ChartSite.EtaleChart.topology D) E ≌ Sheaf (ChartSite.EtaleChart.topology D') E :=
  have : (chartsEquivalence e).symm.inverse.IsDenseSubsite (ChartSite.EtaleChart.topology D')
      (ChartSite.EtaleChart.topology D) := instIsDenseSubsiteChartsMap e
  (chartsEquivalence e).symm.sheafCongr _ _ E

/-- The value of the restricted sheaf at `(i, W → Spec D'_i)` is the value of the given one at
`(i, W → Spec D'_i ≅ Spec D_i)`. -/
theorem sheafEquivalence_obj (e : D ≅ D') (E : Type*) [Category* E]
    (F : Sheaf (ChartSite.EtaleChart.topology D) E) :
    ((sheafEquivalence e E).functor.obj F).obj = (chartsMap e).op ⋙ F.obj := by rfl

/-- On sheaves of `A`-modules the equivalence is the functor `sheafRestriction` along the change of
charts. -/
@[expose] def sheafEquivalenceRestriction (e : D ≅ D') :
    (sheafEquivalence e (ModuleCat.{u} A)).functor ≅ sheafRestriction A (chartsMap e)
      (ChartSite.EtaleChart.topology D) (ChartSite.EtaleChart.topology D') :=
  Iso.refl _

/-- Restriction of sheaves of `A`-modules along the change of charts is an equivalence. -/
theorem sheafRestriction_chartsMap_isEquivalence (e : D ≅ D') :
    (sheafRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
      (ChartSite.EtaleChart.topology D')).IsEquivalence :=
  Functor.isEquivalence_of_iso (sheafEquivalenceRestriction e)

end Sheaves

/-! ### Cohomology of the structure sheaf -/

section Cohomology

variable {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I] {D D' : I ⥤ CommAlgCat.{u} A}

/-- The isomorphism of structure sheaves, for the complexes `O[0]`. -/
@[expose] def structureComplexMap (e : D ≅ D') :
    (sheafRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
      (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.obj (ChartSite.structureComplex D) ⟶
        ChartSite.structureComplex D' :=
  zeroMap _ (structureSheafIso e).hom

/-- The map of complexes `O[0]` is an isomorphism. -/
theorem structureComplexMap_isIso (e : D ≅ D') : IsIso (structureComplexMap e) :=
  zeroMap_isIso _ _ (Iso.isIso_hom _)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the cohomology (II.2.1.1.1), p. 158. The map
`RΓ(O_D) → RΓ(O_{D'})` given by the change of charts and the isomorphism of structure sheaves. -/
@[expose] def cohomologyMap (e : D ≅ D') :
    ChartSite.siteCohomology D ⟶ ChartSite.siteCohomology D' :=
  derivedRestriction (chartsMap e) (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.topology D') (Q.map (structureComplexMap e))

/-- The map of cohomologies is an isomorphism. -/
theorem cohomologyMap_isIso (e : D ≅ D') : IsIso (cohomologyMap e) :=
  have := structureComplexMap_isIso e
  derivedRestriction_isIso _ _ _ (sheafRestriction_chartsMap_isEquivalence e) _
    (Functor.map_isIso Q _)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the cohomology (II.2.1.1.1), p. 158. The
cohomologies of the structure sheaves of isomorphic diagrams are isomorphic. -/
@[expose] def cohomologyIso (e : D ≅ D') :
    ChartSite.siteCohomology D ≅ ChartSite.siteCohomology D' :=
  haveI := cohomologyMap_isIso e
  asIso (cohomologyMap e)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The unit square: on ordinary global sections of
the structure sheaf the isomorphism of cohomologies is restriction along the change of charts,
followed by the isomorphism of structure sheaves. -/
theorem unit_cohomologyIso (e : D ≅ D') :
    (ChartSite.globalSections A (ChartSite.EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app
        (ChartSite.structureComplex D) ≫ (cohomologyIso e).hom =
      Q.map ((sectionsRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
          (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.app
            (ChartSite.structureComplex D) ≫
        (ChartSite.globalSections A (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.map
          (structureComplexMap e)) ≫
        (ChartSite.globalSections A
          (ChartSite.EtaleChart.topology D')).rightDerivedFunctorPlusUnit.app
            (ChartSite.structureComplex D') :=
  unit_derivedRestriction _ _ _ _

/-- The isomorphism of the diagrams of `A`-modules underlying `e`. -/
@[expose] def levelModulesIso (e : D ≅ D') :
    ChartSite.levelModules D ≅ ChartSite.levelModules D' :=
  Functor.isoWhiskerRight e
    (forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ _ (ModuleCat.{u} A))

/-- The isomorphism of diagrams of `A`-modules is `e` on elements. -/
theorem levelModulesIso_apply (e : D ≅ D') (i : I) (x : D.obj i) :
    (levelModulesIso e).hom.app i x = (e.hom.app i).hom x := by rfl

/-- A section over the whole chart `Spec D_i`, restricted to `Spec D'_i`. -/
theorem sectionsWhole_change (e : D ≅ D') (i : I) :
    (ChartSite.EtaleChart.structureSheaf D).obj.map (wholeIso e i).hom.op ≫
      (structureSheafIso e).hom.hom.app (op (ChartSite.EtaleChart.whole D' i)) ≫
        ChartSite.EtaleChart.sectionsWhole D' i =
      ChartSite.EtaleChart.sectionsWhole D i ≫ (levelModulesIso e).hom.app i :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem paste_values {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : C}
    {r₀ : X₀ ⟶ X₁} {m : X₁ ⟶ X₂} {s' : X₂ ⟶ X₃} {rs : X₁ ⟶ X₄} {f : X₄ ⟶ X₃} {s : X₀ ⟶ X₅}
    {r : X₅ ⟶ X₄} {p' : X₃ ⟶ X₆} {pr : X₄ ⟶ X₇} {φ : X₇ ⟶ X₆} {p : X₅ ⟶ X₈} {w : X₈ ⟶ X₇}
    {q : X₆ ⟶ X₉} {z : X₈ ⟶ X₁₀} {l : X₁₀ ⟶ X₉}
    (h₁ : m ≫ s' = rs ≫ f) (h₂ : r₀ ≫ rs = s ≫ r) (h₃ : f ≫ p' = pr ≫ φ) (h₄ : r ≫ pr = p ≫ w)
    (h₅ : w ≫ φ ≫ q = z ≫ l) : (r₀ ≫ m) ≫ s' ≫ p' ≫ q = (s ≫ p ≫ z) ≫ l := by
  rw [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, h₅,
    Category.assoc, Category.assoc]

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. On ordinary global sections, the value in `D'_i`
of the transported section is the image under `e` of the value in `D_i`. -/
theorem sectionAt_change (e : D ≅ D') (i : I) :
    ((sectionsRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
          (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.app
            (ChartSite.structureComplex D) ≫
        (ChartSite.globalSections A (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.map
          (structureComplexMap e)).hom.f 0 ≫ ChartSite.sectionAt D' i =
      ChartSite.sectionAt D i ≫ (levelModulesIso e).hom.app i := by
  let R := sheafRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.topology D')
  let ρ := sectionsRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.topology D')
  let Γ := ChartSite.globalSections A (ChartSite.EtaleChart.topology D)
  let Γ' := ChartSite.globalSections A (ChartSite.EtaleChart.topology D')
  let O := ChartSite.EtaleChart.structureSheaf D
  let O' := ChartSite.EtaleChart.structureSheaf D'
  let s := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 O).hom
  let s' := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 O').hom
  let m := (structureComplexMap e).hom.f 0
  let φ := (structureSheafIso e).hom
  let w := op (ChartSite.EtaleChart.whole D' i)
  let q := ChartSite.EtaleChart.sectionsWhole D' i
  have h₁ : Γ'.map m ≫ Γ'.map s' = Γ'.map (R.map s) ≫ Γ'.map φ :=
    (Γ'.map_comp _ _).symm.trans ((congrArg Γ'.map (zeroMap_zero R φ)).trans (Γ'.map_comp _ _))
  have h₂ : ρ.app _ ≫ Γ'.map (R.map s) = Γ.map s ≫ ρ.app O := (ρ.naturality s).symm
  have h₃ : Γ'.map φ ≫ limit.π O'.obj w = limit.π (R.obj O).obj w ≫ φ.hom.app w :=
    limit.map_π φ.hom w
  have h₄ : ρ.app O ≫ limit.π (R.obj O).obj w =
      limit.π O.obj (op (ChartSite.EtaleChart.whole D i)) ≫ O.obj.map (wholeIso e i).hom.op :=
    (sectionsRestriction_π _ _ _ O w).trans (limit.w O.obj (wholeIso e i).hom.op).symm
  exact paste_values h₁ h₂ h₃ h₄ (sectionsWhole_change e i)

end Cohomology

/-! ### The comparison with the derived limit over all the rings -/

section Precision

variable {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I] {D D' : I ⥤ CommAlgCat.{u} A}

/-- The pullback of derived limits along the identity of the index category is the identity. -/
theorem limitPullback_id (K : CochainComplex.Plus (I ⥤ ModuleCat.{u} A)) :
    (limitPullback A (𝟭 I)).app K = 𝟙 ((ChartSite.derivedLimit A I).obj (Q.obj K)) := by
  let t : Q ⋙ Chapter2.derivedLimit A I ⟶
      (reindex A (𝟭 I)).mapCochainComplexPlus ⋙ Q ⋙ Chapter2.derivedLimit A I :=
    { app := fun K => 𝟙 ((ChartSite.derivedLimit A I).obj (Q.obj K))
      naturality := fun _ _ g => (Category.comp_id _).trans (Category.id_comp _).symm }
  have h : t = limitPullback A (𝟭 I) := limitPullback_unique A (𝟭 I) (by
    refine NatTrans.ext (funext fun K => ?_)
    have h₀ : (limitRestriction (V := ModuleCat.{u} A) (𝟭 I)).mapCochainComplexPlus.app K =
        𝟙 ((lim : (I ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj K) := by
      apply (CochainComplex.Plus.ι _).map_injective
      refine HomologicalComplex.hom_ext _ _ fun n => ?_
      exact limit.hom_ext fun j => (limit.pre_π _ _ _).trans (Category.id_comp _).symm
    refine (Category.comp_id _).trans (Eq.trans ?_ (congrArg (fun g => Q.map g ≫
      (lim : (I ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app K) h₀).symm)
    exact ((congrArg (· ≫ _) (Q.map_id _)).trans (Category.id_comp _)).symm)
  exact (NatTrans.congr_app h K).symm

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the comparison of Lemma II.2.1.2.1, p. 159.
The comparison `RΓ(O_D) ≃ R lim_i D_i` with the derived limit over all the rings of the diagram
commutes with the change of charts and the isomorphism `D_i ≅ D'_i`. -/
theorem precisionComparison_change (e : D ≅ D') :
    (precisionComparison D).hom ≫ (ChartSite.derivedLimit A I).map
        (Q.map (zeroMap (𝟭 _) (levelModulesIso e).hom)) =
      (cohomologyIso e).hom ≫ (precisionComparison D').hom := by
  exact (congrArg ((precisionComparison D).hom ≫ ·)
    ((congrArg (· ≫ (ChartSite.derivedLimit A I).map (Q.map (zeroMap (𝟭 _)
      (levelModulesIso e).hom))) (limitPullback_id _)).trans (Category.id_comp _))).symm.trans
        (precisionComparison_reindex (𝟭 I) (overId e))

end Precision

end Masullo.PartII.Chapter2.ChangeOfEnvelope
