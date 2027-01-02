module

public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Charts
public import Masullo.PartII.Chapter2.UncompletedCrystals.SiteCrystals

/-!
# Crystals under an isomorphism of diagrams of rings

Complete, Part II, Corollary II.1.4.1.3, p. 147: "In either case the identifications are compatible
with substitutions and give the same site, crystals and comparison maps."

For a diagram `D` of `A`-algebras, `IsCrystal D` is the definition of the finite locally free
crystals of Proposition II.2.2.1.1, p. 160, on the site of étale charts of `D`; for the diagram
`levelFunctor f N k` of Chapter 2 it is `IsFacCrystal f N k` (`isCrystal_levelFunctor`). An
isomorphism `e : D ≅ D'` gives an equivalence of the tensor categories of modules over the structure
sheaves and of the tensor categories of crystals. It does not change the module of sections over a
chart `(i, W)`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open Masullo.Foundations

universe u

variable {A : Type u} [CommRing A] {I : Type (u + 1)} [Category.{u} I]
  {D D' : I ⥤ CommAlgCat.{u} A}

/-! ### Modules over the structure sheaf -/

section Modules

variable (D) in
/-- The presheaves of modules over the structure sheaf of the site of étale charts of `D`. -/
@[expose] def ChartModules : Type _ :=
  PresheafOfModules.{u} (ChartSite.EtaleChart.sections D ⋙ forget₂ CommRingCat RingCat)

/-- Morphisms of modules over the structure sheaf. -/
instance instCategoryChartModules : Category (ChartModules D) :=
  inferInstanceAs (Category (PresheafOfModules.{u}
    (ChartSite.EtaleChart.sections D ⋙ forget₂ CommRingCat RingCat)))

/-- The tensor product of modules over the structure sheaf, formed on every chart. -/
instance instMonoidalCategoryChartModules : MonoidalCategory (ChartModules D) :=
  inferInstanceAs (MonoidalCategory (PresheafOfModules.{u}
    (ChartSite.EtaleChart.sections D ⋙ forget₂ CommRingCat RingCat)))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Restriction of modules over the structure sheaf of
`D` along the change of charts. The sections over `(i, W → Spec D'_i)` are the sections over
`(i, W → Spec D'_i ≅ Spec D_i)`, a module over the same ring `Γ(W, O_W)`. -/
@[expose] def modulesMap (e : D ≅ D') : ChartModules D ⥤ ChartModules D' :=
  PresheafOfModules.pushforward₀OfCommRingCat (chartsMap e) (ChartSite.EtaleChart.sections D)

/-- Restriction along the change of charts is a tensor functor. -/
instance instMonoidalModulesMap (e : D ≅ D') : (modulesMap e).Monoidal :=
  inferInstanceAs (PresheafOfModules.pushforward₀OfCommRingCat (chartsMap e)
    (ChartSite.EtaleChart.sections D)).Monoidal

/-- The module of sections over a chart does not change. -/
theorem modulesMap_obj (e : D ≅ D') (M : ChartModules D) (Y : ChartSite.EtaleChart D') :
    (((modulesMap e).obj M).obj (op Y) : Type u) = M.obj (op ((chartsMap e).obj Y)) := by rfl

/-- The restriction maps do not change. -/
theorem modulesMap_map (e : D ≅ D') (M : ChartModules D) {Y Y' : ChartSite.EtaleChart D'}
    (g : Y ⟶ Y') (x : M.obj (op ((chartsMap e).obj Y'))) :
    ((modulesMap e).obj M).map g.op x = M.map ((chartsMap e).map g).op x := by rfl

/-- Maps of modules do not change. -/
theorem modulesMap_map_app (e : D ≅ D') {M M' : ChartModules D} (φ : M ⟶ M')
    (Y : ChartSite.EtaleChart D') (x : M.obj (op ((chartsMap e).obj Y))) :
    ((modulesMap e).map φ).app (op Y) x = φ.app (op ((chartsMap e).obj Y)) x := by rfl

section Inverse

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ RingCat.{u}} (M : PresheafOfModules.{u} R)

/-- Restriction along two arrows whose composite is the identity. -/
theorem map_map_of_comp_eq_id {Y Y' : C} {g : Y ⟶ Y'} {h : Y' ⟶ Y} (w : g ≫ h = 𝟙 Y)
    (x : M.obj (op Y)) : M.map g.op (M.map h.op x) = x :=
  (M.map_comp_apply h.op g.op x).symm.trans
    ((M.congr_map_apply (congrArg Quiver.Hom.op w) x).trans (M.map_id_apply _ x))

/-- Two linear maps which are inverse to each other on elements. -/
@[expose] def isoOfMutual {S : Type u} [Ring S] {P Q : ModuleCat.{u} S} (g : P ⟶ Q) (h : Q ⟶ P)
    (hg : ∀ x, h (g x) = x) (hh : ∀ x, g (h x) = x) : P ≅ Q where
  hom := g
  inv := h
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext hg)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext hh)

end Inverse

/-- The sections of `M` over a chart `Y`, and over the chart obtained by changing the rings along
`e` and back. -/
@[expose] def modulesUnitApp (e : D ≅ D') (M : ChartModules D) (Y : (ChartSite.EtaleChart D)ᵒᵖ) :
    M.obj Y ≅ ((modulesMap e.symm).obj ((modulesMap e).obj M)).obj Y :=
  isoOfMutual (M.map (chartsUnit e.symm Y.unop).inv.op) (M.map (chartsUnit e.symm Y.unop).hom.op)
    (map_map_of_comp_eq_id M (chartsUnit e.symm Y.unop).hom_inv_id)
    (map_map_of_comp_eq_id M (chartsUnit e.symm Y.unop).inv_hom_id)

/-- The identification of the sections is a restriction map of `M`. -/
theorem modulesUnitApp_hom (e : D ≅ D') (M : ChartModules D) (Y : (ChartSite.EtaleChart D)ᵒᵖ)
    (x : M.obj Y) : (modulesUnitApp e M Y).hom x = M.map (chartsUnit e.symm Y.unop).inv.op x := by
  rfl

/-- A module over the structure sheaf of `D` does not change, up to isomorphism, if it is restricted
along `e` and back. -/
@[expose] def modulesUnit (e : D ≅ D') (M : ChartModules D) :
    M ≅ (modulesMap e.symm).obj ((modulesMap e).obj M) :=
  PresheafOfModules.isoMk (modulesUnitApp e M) fun Y Y' g => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine (M.map_comp_apply g (chartsUnit e.symm Y'.unop).inv.op x).symm.trans ?_
    refine Eq.trans ?_ (M.map_comp_apply (chartsUnit e.symm Y.unop).inv.op
      ((chartsMap e).map ((chartsMap e.symm).map g.unop)).op x)
    exact M.congr_map_apply (congrArg Quiver.Hom.op (chartsUnit_inv_natural e.symm g.unop).symm) x

/-- The isomorphisms `modulesUnit` are natural. -/
theorem modulesUnit_natural (e : D ≅ D') {M M' : ChartModules D} (φ : M ⟶ M') :
    φ ≫ (modulesUnit e M').hom =
      (modulesUnit e M).hom ≫ (modulesMap e.symm).map ((modulesMap e).map φ) :=
  PresheafOfModules.hom_ext fun Y => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (PresheafOfModules.naturality_apply φ (chartsUnit e.symm Y.unop).inv.op x).symm)

/-- The inverses of the isomorphisms `modulesUnit` are natural. -/
theorem modulesUnit_inv_natural (e : D ≅ D') {M M' : ChartModules D} (φ : M ⟶ M') :
    (modulesMap e.symm).map ((modulesMap e).map φ) ≫ (modulesUnit e M').inv =
      (modulesUnit e M).inv ≫ φ := by
  rw [Iso.comp_inv_eq, Category.assoc, modulesUnit_natural, Iso.inv_hom_id_assoc]

/-- The triangle identity for `modulesUnit`. -/
theorem modulesUnit_triangle (e : D ≅ D') (M : ChartModules D) :
    (modulesMap e).map (modulesUnit e M).hom ≫ (modulesUnit e.symm ((modulesMap e).obj M)).inv =
      𝟙 _ := by
  refine PresheafOfModules.hom_ext fun Y => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact map_map_of_comp_eq_id M (chartsUnit_triangle e Y.unop) x

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The categories of modules over the structure
sheaves of isomorphic diagrams are equivalent. -/
@[expose] def modulesEquivalence (e : D ≅ D') : ChartModules D ≌ ChartModules D' where
  functor := modulesMap e
  inverse := modulesMap e.symm
  unitIso := NatIso.ofComponents (modulesUnit e) (modulesUnit_natural e)
  counitIso := NatIso.ofComponents (fun M => (modulesUnit e.symm M).symm)
    (modulesUnit_inv_natural e.symm)
  functor_unitIso_comp := modulesUnit_triangle e

/-- The change of charts is an equivalence on modules over the structure sheaf. -/
instance instIsEquivalenceModulesMap (e : D ≅ D') : (modulesMap e).IsEquivalence :=
  (modulesEquivalence e).isEquivalence_functor

end Modules

/-! ### Crystals -/

section Crystals

variable (D) in
/-- Paper: Complete Proposition II.2.2.1.1, p. 160, for a general diagram `D`. A finite locally free
crystal on the site of étale charts of `D`: a sheaf of modules over the structure sheaf whose value
on every chart `(i, W)` is a finite projective `Γ(W, O_W)`-module and whose restriction maps become
isomorphisms after extension of scalars. The definition is that of `IsFacCrystal`. -/
@[expose] def IsCrystal : ObjectProperty (ChartModules D) := fun M =>
  Presheaf.IsSheaf (ChartSite.EtaleChart.topology D)
      (PresheafOfModules.presheaf (R := ChartSite.EtaleChart.sections D ⋙
        forget₂ CommRingCat RingCat) M) ∧
    ADIV.FiniteCartesian (ChartSite.EtaleChart.sections D) M

/-- For the diagram `B^a_{U,V,r}` of Chapter 2 these are the crystals of Proposition II.2.2.1.1. -/
theorem isCrystal_levelFunctor {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : ADIV.AllOrders.Normalized G)
    (k : ADIV.AllOrders.Choice) : IsCrystal (levelFunctor f N k) = IsFacCrystal f N k := by rfl

/-- Crystals go to crystals. -/
theorem isCrystal_modulesMap (e : D ≅ D') {M : ChartModules D} (hM : IsCrystal D M) :
    IsCrystal D' ((modulesMap e).obj M) :=
  ⟨(chartsMap e).op_comp_isSheaf (ChartSite.EtaleChart.topology D')
      (ChartSite.EtaleChart.topology D) ⟨_, hM.1⟩,
    fun Y => hM.2.1 (op ((chartsMap e).obj Y.unop)), fun g =>
      (ADIV.chartPullback_pushforward₀ (ChartSite.EtaleChart.sections D) (chartsMap e) M g).symm ▸
        hM.2.2 ((chartsMap e).op.map g)⟩

/-- Scalar extension of restriction maps is natural in the module. -/
theorem chartPullback_natural {C : Type*} [Category* C] (R : Cᵒᵖ ⥤ CommRingCat.{u})
    {M M' : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)} (φ : M ⟶ M') {i j : Cᵒᵖ}
    (g : i ⟶ j) : ADIV.chartPullback R M g ≫ φ.app j =
      (ModuleCat.extendScalars (R.map g).hom).map (φ.app i) ≫ ADIV.chartPullback R M' g := by
  apply ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
    ADIV.chartPullback_homEquiv, ADIV.chartPullback_homEquiv]
  exact φ.naturality g

private theorem finite_projective_of_iso {S : Type u} [CommRing S] {P Q : ModuleCat.{u} S}
    (t : P ≅ Q) (h : Module.Finite S P ∧ Module.Projective S P) :
    Module.Finite S Q ∧ Module.Projective S Q := by
  have h₁ := h.1
  have h₂ := h.2
  exact ⟨Module.Finite.equiv t.toLinearEquiv, Module.Projective.of_equiv t.toLinearEquiv⟩

/-- The finite cartesian modules over a diagram of rings are closed under isomorphisms. -/
theorem finiteCartesian_of_iso {C : Type*} [Category* C] (R : Cᵒᵖ ⥤ CommRingCat.{u})
    {M M' : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)} (φ : M ≅ M')
    (hM : ADIV.FiniteCartesian R M) : ADIV.FiniteCartesian R M' := by
  let t (i : Cᵒᵖ) : M.obj i ≅ M'.obj i := (PresheafOfModules.evaluation _ i).mapIso φ
  refine ⟨fun i => ?_, fun {i j} g => ?_⟩
  · exact finite_projective_of_iso (S := R.obj i) (t i) (hM.1 i)
  · have h₁ := hM.2 g
    have h₂ : IsIso (φ.hom.app j) := (t j).isIso_hom
    have h₃ : IsIso (φ.hom.app i) := (t i).isIso_hom
    have h₄ := chartPullback_natural R φ.hom g
    have h₅ : IsIso ((ModuleCat.extendScalars (R.map g).hom).map (φ.hom.app i) ≫
        ADIV.chartPullback R M' g) := h₄ ▸ inferInstance
    exact IsIso.of_isIso_comp_left ((ModuleCat.extendScalars (R.map g).hom).map (φ.hom.app i)) _

/-- Crystals are closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsCrystal :
    (IsCrystal D).IsClosedUnderIsomorphisms where
  of_iso φ hM := ⟨(Presheaf.isSheaf_of_iso_iff
      ((PresheafOfModules.toPresheaf (ChartSite.EtaleChart.sections D ⋙
        forget₂ CommRingCat RingCat)).mapIso φ)).1 hM.1,
    finiteCartesian_of_iso (ChartSite.EtaleChart.sections D) φ hM.2⟩

variable (D) in
/-- The structure sheaf of the site of étale charts is a sheaf of sets. -/
theorem sections_isSheaf : Presieve.IsSheaf (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.sections D ⋙ forget CommRingCat) :=
  ChartSite.EtaleChart.isSheaf_of_atIndex (P := ChartSite.EtaleChart.sections D ⋙
    forget CommRingCat) fun _ => affineEtaleRings_isSheaf _

/-- A finite cartesian module over the structure sheaf is a crystal. -/
theorem isCrystal_of_finiteCartesian {M : ChartModules D}
    (hM : ADIV.FiniteCartesian (ChartSite.EtaleChart.sections D) M) : IsCrystal D M := by
  refine ⟨?_, hM⟩
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  exact fun X S hS => ADIV.projective_sheafFor _ hM S (sections_isSheaf D S hS)

/-- Paper: Complete Proposition II.2.2.1.1, p. 160, for a general diagram `D`. The crystals form a
tensor category. -/
instance instIsMonoidalIsCrystal : (IsCrystal D).IsMonoidal where
  prop_unit := isCrystal_of_finiteCartesian (ADIV.finiteCartesian_unit _)
  prop_tensor _ _ hM hM' :=
    isCrystal_of_finiteCartesian (ADIV.finiteCartesian_tensor _ hM.2 hM'.2)

/-- A module is a crystal exactly when its restriction along the change of charts is one. -/
theorem isCrystal_modulesMap_iff (e : D ≅ D') (M : ChartModules D) :
    IsCrystal D' ((modulesMap e).obj M) ↔ IsCrystal D M :=
  ⟨fun h => (IsCrystal D).prop_of_iso (modulesUnit e M).symm (isCrystal_modulesMap e.symm h),
    isCrystal_modulesMap e⟩

/-- Paper: Complete Corollary II.1.4.1.3, p. 147: "the same ... crystals". Restriction of crystals
along the change of charts: the crystal is the same module of sections `Γ(W, O_W)`-module by
`Γ(W, O_W)`-module, on the chart `(i, W)` regarded over `D`. -/
@[expose] def crystalsMap (e : D ≅ D') :
    (IsCrystal D).FullSubcategory ⥤ (IsCrystal D').FullSubcategory :=
  (IsCrystal D').lift ((IsCrystal D).ι ⋙ modulesMap e) fun M => isCrystal_modulesMap e M.property

/-- The change of crystals is a tensor functor. -/
instance instMonoidalCrystalsMap (e : D ≅ D') : (crystalsMap e).Monoidal :=
  liftMonoidal (IsCrystal D') ((IsCrystal D).ι ⋙ modulesMap e) fun M =>
    isCrystal_modulesMap e M.property

/-- The change of crystals is restriction of modules along the change of charts. -/
theorem crystalsMap_obj (e : D ≅ D') (M : (IsCrystal D).FullSubcategory) :
    ((crystalsMap e).obj M).obj = (modulesMap e).obj M.obj := by rfl

/-- Paper: Complete Corollary II.1.4.1.3, p. 147: "the same ... crystals". The categories of finite
locally free crystals of isomorphic diagrams of rings are equivalent. -/
@[expose] def crystalsEquivalence (e : D ≅ D') :
    (IsCrystal D).FullSubcategory ≌ (IsCrystal D').FullSubcategory where
  functor := crystalsMap e
  inverse := crystalsMap e.symm
  unitIso := NatIso.ofComponents (fun M => (IsCrystal D).isoMk (modulesUnit e M.obj))
    fun φ => ObjectProperty.hom_ext _ (modulesUnit_natural e φ.hom)
  counitIso := NatIso.ofComponents (fun M => (IsCrystal D').isoMk (modulesUnit e.symm M.obj).symm)
    fun φ => ObjectProperty.hom_ext _ (modulesUnit_inv_natural e.symm φ.hom)
  functor_unitIso_comp M := ObjectProperty.hom_ext _ (modulesUnit_triangle e M.obj)

/-- The change of charts is an equivalence on crystals. -/
instance instIsEquivalenceCrystalsMap (e : D ≅ D') : (crystalsMap e).IsEquivalence :=
  (crystalsEquivalence e).isEquivalence_functor

end Crystals

end Masullo.PartII.Chapter2.ChangeOfEnvelope
