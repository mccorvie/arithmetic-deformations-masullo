module

public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Cohomology
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Resolutions

/-!
# The comparison with the derived limit under an isomorphism of diagrams of rings

Complete, Part II, Corollary II.1.4.1.3, p. 147: "... and give the same site, crystals and
comparison maps." This module treats the completed coefficients `lim_r D(c, [a], r)`
(`completedLevelsIso`), the Čech–Alexander complexes `Tot(lim_r D(c, [•], r))` (`cechIso`) and the
comparison of Lemma II.2.1.2.1, p. 159, of the cohomology of the site with their derived limit
(`comparison_change`, `comparison_natural_change`).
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

/-! ### Normalized cochains -/

section Cochains

variable {C : Type (u + 1)} [Category.{u} C]

/-- The differential of normalized cochains is the alternating sum of the cofaces. -/
private theorem cochains_d (F : C ⥤ CosimplicialObject (ModuleCat.{u} A)) (a : ℕ) (c : C)
    (x : ChartSite.cosimplicialNormSubmodule (F.obj c) a) :
    ((((ChartSite.normalizedCochains F).d a (a + 1)).app c).hom x :
      ChartSite.cosimplicialNormSubmodule (F.obj c) (a + 1)).val =
      ChartSite.cosimplicialCofaceSum (F.obj c) a x.val := by
  dsimp only [ChartSite.normalizedCochains, CochainComplex.of]
  rw [CochainComplex.of_d]
  rfl

/-- The map of normalized cochains induced by a map of diagrams of cosimplicial modules. -/
@[expose] def cochainsHom {F F' : C ⥤ CosimplicialObject (ModuleCat.{u} A)} (η : F ⟶ F') :
    ChartSite.normalizedCochains F ⟶ ChartSite.normalizedCochains F' where
  f a :=
    { app := fun c => ModuleCat.ofHom (((η.app c).app (.mk a)).hom.restrict
        (ChartSite.normMap_mem (η.app c) a))
      naturality := fun c c' g => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality g) (.mk a)) x.val }
  comm' := by
    rintro a _ rfl
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext ?_))
    refine (cochains_d F' a c _).trans (Eq.trans ?_
      (congrArg ((η.app c).app (.mk (a + 1))).hom (cochains_d F a c x)).symm)
    exact (ChartSite.normMap_cofaceSum (η.app c) a x.val).symm

/-- On a normalized cochain the map is the given one. -/
theorem cochainsHom_val {F F' : C ⥤ CosimplicialObject (ModuleCat.{u} A)} (η : F ⟶ F') (a : ℕ)
    (c : C) (x : ChartSite.cosimplicialNormSubmodule (F.obj c) a) :
    (((cochainsHom η).f a).app c x : ChartSite.cosimplicialNormSubmodule (F'.obj c) a).val =
      (η.app c).app (.mk a) x.val := by rfl

/-- The map of normalized cochains of the identity. -/
theorem cochainsHom_id (F : C ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    cochainsHom (𝟙 F) = 𝟙 _ := by rfl

/-- The maps of normalized cochains compose. -/
theorem cochainsHom_comp {F F' F'' : C ⥤ CosimplicialObject (ModuleCat.{u} A)} (η : F ⟶ F')
    (θ : F' ⟶ F'') : cochainsHom (η ≫ θ) = cochainsHom η ≫ cochainsHom θ := by rfl

/-- The complex of normalized cochains of a diagram of cosimplicial modules, in nonnegative degrees,
as a bounded below complex of diagrams. For the completed levels it is `cechDiagram`. -/
@[expose] def cochainsPlus (F : C ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    CochainComplex.Plus (C ⥤ ModuleCat.{u} A) :=
  ⟨(ChartSite.normalizedCochains F).extend ComplexShape.embeddingUpNat, 0, inferInstance⟩

/-- The isomorphism of bounded below complexes of normalized cochains induced by an isomorphism of
diagrams of cosimplicial modules. -/
@[expose] def cochainsPlusIso {F F' : C ⥤ CosimplicialObject (ModuleCat.{u} A)} (η : F ≅ F') :
    cochainsPlus F ≅ cochainsPlus F' where
  hom := ObjectProperty.homMk
    (HomologicalComplex.extendMap (cochainsHom η.hom) ComplexShape.embeddingUpNat)
  inv := ObjectProperty.homMk
    (HomologicalComplex.extendMap (cochainsHom η.inv) ComplexShape.embeddingUpNat)
  hom_inv_id := ObjectProperty.hom_ext _ ((HomologicalComplex.extendMap_comp _ _ _).symm.trans
    ((congrArg (fun g => HomologicalComplex.extendMap g ComplexShape.embeddingUpNat)
      ((cochainsHom_comp _ _).symm.trans ((congrArg cochainsHom η.hom_inv_id).trans
        (cochainsHom_id F)))).trans (HomologicalComplex.extendMap_id _ _)))
  inv_hom_id := ObjectProperty.hom_ext _ ((HomologicalComplex.extendMap_comp _ _ _).symm.trans
    ((congrArg (fun g => HomologicalComplex.extendMap g ComplexShape.embeddingUpNat)
      ((cochainsHom_comp _ _).symm.trans ((congrArg cochainsHom η.inv_hom_id).trans
        (cochainsHom_id F')))).trans (HomologicalComplex.extendMap_id _ _)))

/-- The isomorphism of complexes in degree `a`. -/
theorem cochainsPlusIso_f {F F' : C ⥤ CosimplicialObject (ModuleCat.{u} A)} (η : F ≅ F') (a : ℕ) :
    (cochainsPlusIso η).hom.hom.f (a : ℤ) ≫ ((ChartSite.normalizedCochains F').extendXIso
        ComplexShape.embeddingUpNat (i := a) rfl).hom =
      ((ChartSite.normalizedCochains F).extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom ≫
        (cochainsHom η.hom).f a := by
  refine (congrArg (· ≫ _) (HomologicalComplex.extendMap_f (cochainsHom η.hom)
    ComplexShape.embeddingUpNat (i := a) rfl)).trans ?_
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Cochains

/-! ### The completed coefficients and the Čech–Alexander complexes -/

section Tower

variable {C : Type (u + 1)} [Category.{u} C]
  {D D' : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the completed coefficients
`D^a_{U,V} = lim_r B^a_{U,V,r}` of Definition II.1.6.1.1, p. 155. An isomorphism of diagrams gives
an isomorphism of the cosimplicial modules `lim_r D(c, [•], r)`. -/
@[expose] def completedLevelsIso (e : D ≅ D') :
    ChartSite.completedLevels D ≅ ChartSite.completedLevels D' :=
  Functor.curry.mapIso (Functor.isoWhiskerRight (Functor.curry.mapIso (levelModulesIso e)) lim)

/-- The isomorphism of completed coefficients is `e` at every precision `r`. -/
theorem completedLevelsIso_π (e : D ≅ D') (c : C) (a : SimplexCategory) (r : ℕ+ᵒᵈ) :
    ((completedLevelsIso e).hom.app c).app a ≫
        limit.π ((Functor.curry.obj (ChartSite.levelModules D')).obj (c, a)) r =
      limit.π ((Functor.curry.obj (ChartSite.levelModules D)).obj (c, a)) r ≫
        (levelModulesIso e).hom.app ((c, a), r) :=
  limMap_π ((Functor.curry.map (levelModulesIso e).hom).app (c, a)) r

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The isomorphism of the diagrams of complexes
`c ↦ Tot(lim_r D(c, [•], r))`. -/
@[expose] def cechIso (e : D ≅ D') : ChartSite.cechDiagram D ≅ ChartSite.cechDiagram D' :=
  cochainsPlusIso (completedLevelsIso e)

private theorem paste_projection {V : Type*} [Category* V] {X X' Y Y' Z Z' W W' : V}
    {b : X ⟶ X'} {x : X ⟶ Y} {x' : X' ⟶ Y'} {m : Y ⟶ Y'} {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {u : Z ⟶ Z'}
    {p : Z ⟶ W} {p' : Z' ⟶ W'} {l : W ⟶ W'} (h₁ : b ≫ x' = x ≫ m) (h₃ : m ≫ q' = q ≫ u)
    (h₂ : u ≫ p' = p ≫ l) : b ≫ x' ≫ q' ≫ p' = (x ≫ q ≫ p) ≫ l := by
  rw [reassoc_of% h₁, reassoc_of% h₃, h₂, Category.assoc, Category.assoc]

/-- The isomorphism of Čech–Alexander complexes is `e` at every index `(c, [a], r)`. -/
theorem cechIso_projectDegree (e : D ≅ D') (c : C) (a : ℕ) (r : ℕ+ᵒᵈ) :
    ((cechIso e).hom.hom.f (a : ℤ)).app c ≫ ChartSite.projectDegree D' c a r =
      ChartSite.projectDegree D c a r ≫ (levelModulesIso e).hom.app ((c, .mk a), r) := by
  have h₁ := NatTrans.congr_app (cochainsPlusIso_f (completedLevelsIso e) a) c
  have h₃ : ((cochainsHom (completedLevelsIso e).hom).f a).app c ≫
      ModuleCat.ofHom (Submodule.subtype (ChartSite.cosimplicialNormSubmodule
        ((ChartSite.completedLevels D').obj c) a)) =
      ModuleCat.ofHom (Submodule.subtype (ChartSite.cosimplicialNormSubmodule
        ((ChartSite.completedLevels D).obj c) a)) ≫
        ((completedLevelsIso e).hom.app c).app (.mk a) := by rfl
  exact paste_projection h₁ h₃ (completedLevelsIso_π e c (.mk a) r)

variable [EssentiallySmall.{u} C]

private theorem paste_component {V : Type*} [Category* V] {X X' Y Y' T T' Z Z' W W' : V}
    {b : X ⟶ X'} {x : X ⟶ Y} {x' : X' ⟶ Y'} {m : Y ⟶ Y'} {t : Y ⟶ T} {t' : Y' ⟶ T'} {n : T ⟶ T'}
    {q : T ⟶ Z} {q' : T' ⟶ Z'} {u : Z ⟶ Z'} {p : Z ⟶ W} {p' : Z' ⟶ W'} {l : W ⟶ W'}
    (h₁ : b ≫ x' = x ≫ m) (h₂ : m ≫ t' = t ≫ n) (h₃ : n ≫ q' = q ≫ u) (h₄ : u ≫ p' = p ≫ l) :
    b ≫ x' ≫ t' ≫ q' ≫ p' = (x ≫ t ≫ q ≫ p) ≫ l := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄, Category.assoc, Category.assoc,
    Category.assoc]

/-- On cochains in degree zero of the limit over `c`, the isomorphism is `e` at every index
`(c, [0], r)`. -/
theorem cochainAt_change (e : D ≅ D') (c : C) (r : ℕ+) :
    ((lim : (C ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.map (cechIso e).hom).hom.f 0 ≫
        ChartSite.cochainAt D' c r =
      ChartSite.cochainAt D c r ≫
        (levelModulesIso e).hom.app ((c, .mk 0), OrderDual.toDual r) := by
  let L := (lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A)
  let m := (cochainsHom (completedLevelsIso e).hom).f 0
  have h₁ := (L.map_comp _ _).symm.trans ((congrArg L.map
    (cochainsPlusIso_f (completedLevelsIso e) 0)).trans (L.map_comp _ _))
  have h₂ : L.map m ≫ limit.π _ c = limit.π _ c ≫ m.app c := limMap_π m c
  have h₃ : m.app c ≫
      ModuleCat.ofHom (Submodule.subtype (ChartSite.cosimplicialNormSubmodule
        ((ChartSite.completedLevels D').obj c) 0)) =
      ModuleCat.ofHom (Submodule.subtype (ChartSite.cosimplicialNormSubmodule
        ((ChartSite.completedLevels D).obj c) 0)) ≫
        ((completedLevelsIso e).hom.app c).app (.mk 0) := by rfl
  exact paste_component h₁ h₂ h₃ (completedLevelsIso_π e c (.mk 0) (OrderDual.toDual r))

end Tower

/-! ### The comparison with the derived limit over the charts -/

section Comparison

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u} C]
  {D D' : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}

/-- Surjectivity of the transitions in the precision `r` does not change. -/
theorem surjectivePrecision_change (e : D ≅ D') (h : ChartSite.SurjectivePrecision D) :
    ChartSite.SurjectivePrecision D' := by
  intro c a r y
  let g : ((c, a), OrderDual.toDual (r + 1)) ⟶ ((c, a), OrderDual.toDual r) :=
    ((𝟙 c, 𝟙 a), homOfLE (PNat.lt_add_right r 1).le)
  obtain ⟨x, hx⟩ := h c a r ((e.inv.app _).hom y)
  refine ⟨(e.hom.app _).hom x, ?_⟩
  exact (ConcreteCategory.congr_hom (e.hom.naturality g) x).symm.trans
    ((congrArg (e.hom.app _).hom hx).trans (ConcreteCategory.congr_hom (e.inv_hom_id_app _) y))

private theorem paste_zero {V : Type*} [Category* V] {P Q : V ⥤ ModuleCat.{u} A} {s : P ⟶ Q}
    {i j : V} {w : i ⟶ j} {Y Y' Z Z' : ModuleCat.{u} A} {m : P.obj j ⟶ Y} {t : Y ⟶ Y'}
    {φ : Q.obj j ⟶ Y'} {p : Q.obj i ⟶ Z} {l : Z ⟶ Z'} {q : Y' ⟶ Z'}
    (h₁ : m ≫ t = s.app j ≫ φ) (h₂ : Q.map w ≫ φ ≫ q = p ≫ l) :
    (s.app i ≫ p) ≫ l = P.map w ≫ m ≫ t ≫ q := by
  rw [Category.assoc, ← h₂, ← s.naturality_assoc, reassoc_of% h₁]

/-- A section in degree zero over the whole chart `Spec D_i`, restricted to `Spec D'_i`. -/
theorem zeroAt_change (e : D ≅ D') (i : (C × SimplexCategory) × ℕ+ᵒᵈ) :
    ChartSite.zeroAt D i ≫ (levelModulesIso e).hom.app i =
      ((ChartSite.structureComplex D).obj.X 0).obj.map (wholeIso e i).hom.op ≫
        ((structureComplexMap e).hom.f 0).hom.app (op (ChartSite.EtaleChart.whole D' i)) ≫
          ChartSite.zeroAt D' i :=
  paste_zero (s := (HomologicalComplex.singleObjXSelf (.up ℤ) 0
      (ChartSite.EtaleChart.structureSheaf D)).hom.hom)
    (congrArg (fun g => g.hom.app (op (ChartSite.EtaleChart.whole D' i)))
      (zeroMap_zero _ (structureSheafIso e).hom)) (sectionsWhole_change e i)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. An isomorphism of diagrams of rings is a change of
diagrams in the sense of Lemma II.2.1.2.1, p. 159 (`ChartSite.PresentationRestriction`), with the
identity on the charts `c`, the change of charts on the sites, `cohomologyIso e` on the cohomology
of the sites and the map induced by `cechIso e` on the derived limits. -/
theorem exists_presentationRestriction (e : D ≅ D') :
    ∃ t : ChartSite.PresentationRestriction D D',
      t.site.pull = (cohomologyIso e).hom ∧
      t.cech.pull = (ChartSite.derivedLimit A C).map (Q.map (cechIso e).hom) := by
  let J := ChartSite.EtaleChart.topology D
  let K := ChartSite.EtaleChart.topology D'
  let v := chartsMap e
  have hv := sheafRestriction_chartsMap_isEquivalence e
  have h₁ := structureComplexMap_isIso e
  have h₂ := sheafRestriction_inverts v J K (ChartSite.structureComplex D)
  obtain ⟨s, hs, hs'⟩ := Resolutions.restrictionLift (sheafToPresheaf J (ModuleCat.{u} A))
    (sheafToPresheaf K (ModuleCat.{u} A)) v.op (sheafRestriction A v J K) (𝟙 _)
    (sectionsRestriction A v J K)
    (fun X t => (sectionsRestriction_π v J K X t).trans (Category.comp_id _).symm)
    (structureComplexMap e) (cohomologyMap e) rfl
  let k : (reindex A (𝟭 C)).mapCochainComplexPlus.obj (ChartSite.cechDiagram D) ⟶
    ChartSite.cechDiagram D' := (cechIso e).hom
  have h₃ : IsIso k := Iso.isIso_hom (cechIso e)
  obtain ⟨t, ht, ht'⟩ := Resolutions.chartRestrictionLift (A := A) (𝟭 C) k
  refine ⟨{
    U := 𝟭 C
    V := v
    site := s
    cech := t
    w := fun i => (wholeIso e i).hom
    coherent := fun b => wholeIso_natural e b
    levels := fun i => (levelModulesIso e).hom.app i
    agrees := fun i => by
      rw [hs']
      exact (zeroAt_change e i).trans (congrArg (_ ≫ ·)
        (congrArg (· ≫ _) (Category.id_comp _).symm))
    allDegrees := fun c a r => by
      rw [ht']
      exact cechIso_projectDegree e c a r }, hs, ht.trans ?_⟩
  exact (congrArg (· ≫ _) (limitPullback_id _)).trans (Category.id_comp _)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147: "the identifications ... give the same ...
comparison maps", for the comparison of Lemma II.2.1.2.1, p. 159. Let `c` and `c'` be comparisons of
the cohomologies of the sites of `D` and `D'` with the derived limits of the complexes
`Tot(lim_r D(c, [•], r))`, which are compatible with all changes of diagrams from `D` to `D'`. Then
they agree under the isomorphisms `cohomologyIso e` and `cechIso e`. -/
theorem comparison_change (e : D ≅ D')
    (c : ChartSite.siteCohomology D ≅
      (ChartSite.derivedLimit A C).obj (Q.obj (ChartSite.cechDiagram D)))
    (c' : ChartSite.siteCohomology D' ≅
      (ChartSite.derivedLimit A C).obj (Q.obj (ChartSite.cechDiagram D')))
    (h : ∀ t : ChartSite.PresentationRestriction D D', c.hom ≫ t.cech.pull = t.site.pull ≫ c'.hom) :
    c.hom ≫ (ChartSite.derivedLimit A C).map (Q.map (cechIso e).hom) =
      (cohomologyIso e).hom ≫ c'.hom := by
  obtain ⟨t, h₁, h₂⟩ := exists_presentationRestriction e
  rw [← h₁, ← h₂]
  exact h t

variable (A) in
/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Lemma II.2.1.2.1, p. 159. The comparisons of
the cohomology of the site with the derived limit over the charts can be chosen for all diagrams
with surjective transitions in the precision at once, so that they extend the values of ordinary
global sections (`ν`) and agree under every isomorphism `e : D ≅ D'` of diagrams. -/
theorem comparison_natural_change :
    ∃ E : ∀ {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u} C]
        (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A), ChartSite.SurjectivePrecision D →
        (ChartSite.siteCohomology D ≅
          (ChartSite.derivedLimit A C).obj (Q.obj (ChartSite.cechDiagram D))),
      (∀ {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u} C]
        (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A)
        (hD : ChartSite.SurjectivePrecision D),
        ∃ ν : (ChartSite.globalSections A
              (ChartSite.EtaleChart.topology D)).mapCochainComplexPlus.obj
            (ChartSite.structureComplex D) ⟶
          (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj (ChartSite.cechDiagram D),
          (∀ (c : C) (r : ℕ+), ν.hom.f 0 ≫ ChartSite.cochainAt D c r =
            ChartSite.sectionAt D ((c, .mk 0), OrderDual.toDual r)) ∧
          (ChartSite.globalSections A
              (ChartSite.EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app _ ≫ (E D hD).hom =
            Q.map ν ≫ (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _) ∧
      ∀ {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u} C]
        {D D' : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
        (hD : ChartSite.SurjectivePrecision D) (e : D ≅ D'),
        (E D hD).hom ≫ (ChartSite.derivedLimit A C).map (Q.map (cechIso e).hom) =
          (cohomologyIso e).hom ≫ (E D' (surjectivePrecision_change e hD)).hom := by
  obtain ⟨E, h₁, h₂⟩ := ChartSite.comparison_natural.{u, u + 1} A
  exact ⟨E, h₁, fun hD e => comparison_change e _ _ fun t => h₂ _ _ hD _ t⟩

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The comparison for `D` obtained from a given one
for `D'` through the isomorphisms of cohomologies and of Čech–Alexander complexes. -/
@[expose] def comparisonAlongIso (e : D ≅ D')
    (c' : ChartSite.siteCohomology D' ≅
      (ChartSite.derivedLimit A C).obj (Q.obj (ChartSite.cechDiagram D'))) :
    ChartSite.siteCohomology D ≅
      (ChartSite.derivedLimit A C).obj (Q.obj (ChartSite.cechDiagram D)) :=
  cohomologyIso e ≪≫ c' ≪≫ ((ChartSite.derivedLimit A C).mapIso (Q.mapIso (cechIso e))).symm

/-- The square which defines `comparisonAlongIso`. -/
theorem comparisonAlongIso_square (e : D ≅ D')
    (c' : ChartSite.siteCohomology D' ≅
      (ChartSite.derivedLimit A C).obj (Q.obj (ChartSite.cechDiagram D'))) :
    (comparisonAlongIso e c').hom ≫ (ChartSite.derivedLimit A C).map (Q.map (cechIso e).hom) =
      (cohomologyIso e).hom ≫ c'.hom := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (c'.hom ≫ ·) ((ChartSite.derivedLimit A C).mapIso
    (Q.mapIso (cechIso e))).inv_hom_id).trans (Category.comp_id _)

private theorem paste_component_unit {V : Type*} [Category* V] {X X' Y Y' Z Z' : V} {g : X ⟶ X'}
    {ν : X' ⟶ Y'} {k : Y ⟶ Y'} {k' : Y' ⟶ Y} {c : Y ⟶ Z} {c' : Y' ⟶ Z'} {l : Z ⟶ Z'}
    {s : X ⟶ Z} {s' : X' ⟶ Z'} (hl : IsIso l) (hk : k' ≫ k = 𝟙 _) (h₁ : k ≫ c' = c ≫ l)
    (h₂ : ν ≫ c' = s') (h₃ : g ≫ s' = s ≫ l) : (g ≫ ν ≫ k') ≫ c = s := by
  rw [← cancel_mono l, Category.assoc, Category.assoc, Category.assoc, ← h₁, reassoc_of% hk, h₂, h₃]

private theorem paste_unit {V : Type*} [Category* V] {X X' Y Y' H H' L L' : V} {u : X ⟶ H}
    {u' : X' ⟶ H'} {g : X ⟶ X'} {i : H ⟶ H'} {c : H' ⟶ L'} {k : L' ⟶ L} {ν : X' ⟶ Y'} {w' : Y' ⟶ L'}
    {w : Y ⟶ L} {k₀ : Y' ⟶ Y} (h₁ : u ≫ i = g ≫ u') (h₂ : u' ≫ c = ν ≫ w') (h₃ : w' ≫ k = k₀ ≫ w) :
    u ≫ i ≫ c ≫ k = (g ≫ ν ≫ k₀) ≫ w := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, with Lemma II.2.1.2.1, p. 159. If the comparison
for `D'` extends the values of ordinary global sections in the rings `D'(c, [0], r)`, then the
comparison obtained for `D` extends their values in the rings `D(c, [0], r)`. This is the unit
square which characterizes the comparison in Lemma II.2.1.2.1. -/
theorem comparisonAlongIso_unit (e : D ≅ D')
    (c' : ChartSite.siteCohomology D' ≅
      (ChartSite.derivedLimit A C).obj (Q.obj (ChartSite.cechDiagram D')))
    (h : ∃ ν : (ChartSite.globalSections A
          (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.obj
            (ChartSite.structureComplex D') ⟶
          (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj (ChartSite.cechDiagram D'),
        (∀ (c : C) (r : ℕ+), ν.hom.f 0 ≫ ChartSite.cochainAt D' c r =
          ChartSite.sectionAt D' ((c, .mk 0), OrderDual.toDual r)) ∧
        (ChartSite.globalSections A
            (ChartSite.EtaleChart.topology D')).rightDerivedFunctorPlusUnit.app _ ≫ c'.hom =
          Q.map ν ≫ (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _) :
    ∃ ν : (ChartSite.globalSections A
          (ChartSite.EtaleChart.topology D)).mapCochainComplexPlus.obj
            (ChartSite.structureComplex D) ⟶
          (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj (ChartSite.cechDiagram D),
      (∀ (c : C) (r : ℕ+), ν.hom.f 0 ≫ ChartSite.cochainAt D c r =
        ChartSite.sectionAt D ((c, .mk 0), OrderDual.toDual r)) ∧
      (ChartSite.globalSections A
          (ChartSite.EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app _ ≫
            (comparisonAlongIso e c').hom =
        Q.map ν ≫ (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _ := by
  obtain ⟨ν, h₁, h₂⟩ := h
  let L := (lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A)
  let g := (sectionsRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
      (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.app (ChartSite.structureComplex D) ≫
    (ChartSite.globalSections A (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.map
      (structureComplexMap e)
  let k := L.mapCochainComplexPlus.mapIso (cechIso e)
  refine ⟨g ≫ ν ≫ k.inv, fun c r => ?_, ?_⟩
  · exact paste_component_unit (((levelModulesIso e).app _).isIso_hom)
      (congrArg (fun t => t.hom.f 0) k.inv_hom_id) (cochainAt_change e c r) (h₁ c r)
      (sectionAt_change e ((c, .mk 0), OrderDual.toDual r))
  · exact (paste_unit (unit_cohomologyIso e) h₂
      (L.rightDerivedFunctorPlusUnit.naturality (cechIso e).inv).symm).trans (congrArg (· ≫ _)
        ((congrArg (_ ≫ ·) (Q.map_comp _ _).symm).trans (Q.map_comp _ _).symm))

end Comparison

end Masullo.PartII.Chapter2.ChangeOfEnvelope
