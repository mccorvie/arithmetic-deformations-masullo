module

public import Masullo.PartI.Chapter3.QDeRham.CompletedCrisComparison
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Pullbacks of the completed `q`-crystalline cohomology (Complete Proposition I.3.2.1.3, p. 84)

Clause `c2` of Proposition I.3.2.1.3 asserts that the equivalence
`RΓ(Cris_q(Spec A), Ô_{q,Spec A}) ≃ qΩ_A` of clause `c1` is natural in the smooth `ℤ`-algebra `A`.
`CompletedCrisComparison.lean` states the transported forms of this clause: there the functoriality
is a *hypothesis* (an abstract functor `F₀` or `F` with identifications of its values with the site
cohomology, as supplied by the open `comparison_natural_mul`).

This leaf module constructs the functoriality the site itself has, with no such hypothesis, and
states the completed clause on it:

* `reindex u E`: the morphism of sites `Cris_q(u ⋙ E) → Cris_q(E)` attached to a reindexing
  `u : I' ⥤ I` of the chart diagram, with `reindex_isContinuous` and `reindex_isCocontinuous`;
* `restrictSheaf`, `sectionsRestriction`, `derivedRestriction`, `restrictCohomology`: restriction of
  sheaves of `ℋ`-modules along `reindex`, of their global sections and of their derived sections;
* `uncompletedPullback u E`: the induced map `RΓ(Cris_q(E), O) → RΓ(Cris_q(u ⋙ E), O)` on the
  cohomology of the structure sheaf, which for `E = diagram X` is a map out of `cohomology X`;
* `completedSiteCohomology_reindex`: the pullback of the *completed* cohomology
  `RΓ(Cris_q(X), Ô_{q,X})` along a reindexing, pinned by its compatibility with the completion map
  `completionMap X` and with `uncompletedPullback`;
* `uncompletedPullback_id`, `uncompletedPullback_comp`: these pullbacks are functorial in the
  reindexing.

Deviation: this is naturality for reindexings of the chart diagram of one smooth scheme, not the
printed naturality in the smooth `ℤ`-algebra `A`. A homomorphism `A → B` does not induce a
reindexing: the affine étale charts of `Spec B` are the base changes of those of `Spec A`, so the
chart rings change as well, and the comparison has to be made through the derived limit of the chart
rings (`Foundations.ChartSite.PresentationRestriction` for a pair of *different* diagrams). See
`.agent/REPORT.md`.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Hab Masullo.ADII.Site.ChartLabels Masullo.Complete.Crystals

attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

/-! ### Reindexing the chart diagram -/

section Reindex

open ChartSite ChartSite.EtaleChart

variable {A : Type} [CommRing A] {I I' : Type} [SmallCategory I] [SmallCategory I']
variable (u : I' ⥤ I) (E : I ⥤ CommAlgCat.{0} A)

/-- Paper: Complete Definition I.2.1.1.1, p. 55, and Proposition I.3.2.1.3, p. 84, clause `c2`.
A reindexing `u : I' ⥤ I` of the chart diagram induces a functor on the sites of étale charts: an
étale `W → T_{i'}` over the reindexed diagram is an étale `W → T_{u(i')}`, since the chart ring at
`i'` of `u ⋙ E` *is* the chart ring at `u(i')` of `E`. -/
@[expose] def reindex : EtaleChart (u ⋙ E) ⥤ EtaleChart E where
  obj Y := ⟨u.obj Y.index, Y.W⟩
  map g := ⟨u.map g.indices, g.pullback, g.w⟩
  map_id Y := Hom.ext (u.map_id Y.index) rfl
  map_comp g h := Hom.ext (u.map_comp h.indices g.indices) rfl

/-- `reindex` preserves the maps with a fixed index. -/
theorem reindex_vertical (Y : EtaleChart (u ⋙ E)) {W : (chartScheme (u ⋙ E) Y.index).AffineEtale}
    (v : W ⟶ Y.W) : (reindex u E).map (Y.vertical v) =
      ((reindex u E).obj Y).vertical (W := W) v :=
  Hom.ext (u.map_id Y.index) rfl

/-- Paper: Complete Definition I.2.1.1.1, p. 55. The reindexing functor is cocontinuous: a covering
of `(u(i'), W)` restricts to a covering of `(i', W)`, both being jointly surjective families of
étale maps over the same scheme `W`. -/
instance reindex_isCocontinuous :
    (reindex u E).IsCocontinuous (EtaleChart.topology (u ⋙ E)) (EtaleChart.topology E) where
  cover_lift {Y S} hS := fun x => by
    obtain ⟨W, v, hv, hx⟩ := hS x
    exact ⟨W, v, (congrArg (fun t => S.arrows t) (reindex_vertical u E Y (W := W) v)).mpr hv, hx⟩

/-- Two maps of the reindexed site into the images of charts over a common index are dominated by a
map into the image of their fibre product over that index. -/
private theorem sw325_01_lift {Y : EtaleChart (u ⋙ E)}
    {W₁ W₂ : (chartScheme (u ⋙ E) Y.index).AffineEtale} (v₁ : W₁ ⟶ Y.W) (v₂ : W₂ ⟶ Y.W)
    {Z : EtaleChart E} (a : Z ⟶ (reindex u E).obj ⟨Y.index, W₁⟩)
    (b : Z ⟶ (reindex u E).obj ⟨Y.index, W₂⟩)
    (h : a ≫ (reindex u E).map (Y.vertical v₁) = b ≫ (reindex u E).map (Y.vertical v₂)) :
    ∃ (Y' : EtaleChart (u ⋙ E)) (p : Y' ⟶ ⟨Y.index, W₁⟩) (q : Y' ⟶ ⟨Y.index, W₂⟩)
      (k : Z ⟶ (reindex u E).obj Y'), p ≫ Y.vertical v₁ = q ≫ Y.vertical v₂ ∧
        k ≫ (reindex u E).map p = a ∧ k ≫ (reindex u E).map q = b := by
  obtain ⟨W', v', g', hp, hq⟩ := exists_isPullback (Y.vertical v₂) v₁
  have hi := congrArg Hom.indices h
  have hi' : a.indices = b.indices := by
    have h1 : (a ≫ (reindex u E).map (Y.vertical v₁)).indices = a.indices := by
      rw [reindex_vertical]; exact Category.id_comp _
    have h2 : (b ≫ (reindex u E).map (Y.vertical v₂)).indices = b.indices := by
      rw [reindex_vertical]; exact Category.id_comp _
    exact h1.symm.trans (hi.trans h2)
  have hr : v₁.left.unop ≫ a.pullback = v₂.left.unop ≫ b.pullback := congrArg Hom.pullback h
  have hs : points a ≫ Spec.map v₁.left.unop = points b ≫ Spec.map v₂.left.unop :=
    (Spec.map_comp _ _).symm.trans ((congrArg Spec.map hr).trans (Spec.map_comp _ _))
  let l : Spec Z.W.left.unop ⟶ Spec W'.left.unop := hq.lift (points a) (points b) hs
  have hg : g'.indices = 𝟙 Y.index := by
    have := congrArg Hom.indices hp.w
    exact (Category.id_comp _).symm.trans (this.trans (Category.id_comp _))
  have hl1 : Spec.map (Spec.preimage l) ≫ points g' = points a := by
    rw [Spec.map_preimage]; exact hq.lift_fst _ _ _
  have hl2 : Spec.map (Spec.preimage l) ≫ Spec.map v'.left.unop = points b := by
    rw [Spec.map_preimage]; exact hq.lift_snd _ _ _
  let k : Z ⟶ (reindex u E).obj ⟨Y.index, W'⟩ := ⟨b.indices, Spec.preimage l, by
    refine (congrArg (Spec.map (Spec.preimage l) ≫ ·) (affineEtale_w v').symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W₂.hom) hl2).trans b.w)⟩
  refine ⟨⟨Y.index, W'⟩, g', (⟨Y.index, W₂⟩ : EtaleChart (u ⋙ E)).vertical v', k, hp.w, ?_, ?_⟩
  · refine Hom.ext ?_ (Spec.map_injective ((Spec.map_comp _ _).trans hl1))
    refine (congrArg (· ≫ b.indices) ((congrArg (fun t => u.map t) hg).trans (u.map_id _))).trans ?_
    exact (Category.id_comp b.indices).trans hi'.symm
  · refine Hom.ext ?_ (Spec.map_injective ((Spec.map_comp _ _).trans hl2))
    exact (congrArg (· ≫ b.indices) (u.map_id Y.index)).trans (Category.id_comp b.indices)

/-- A covering sieve pulled back along a map of the reindexed site is computed by the fibre products
of its members, which lie over the same index. -/
private theorem sw325_01_cover {Y' Y : EtaleChart (u ⋙ E)} {S : Sieve Y} (hS : Covers Y S)
    (f : Y' ⟶ Y) (x : Spec Y'.W.left.unop) :
    ∃ (W' : (chartScheme (u ⋙ E) Y'.index).AffineEtale) (v' : W' ⟶ Y'.W)
      (W : (chartScheme (u ⋙ E) Y.index).AffineEtale) (v : W ⟶ Y.W)
      (a : (⟨Y'.index, W'⟩ : EtaleChart (u ⋙ E)) ⟶ ⟨Y.index, W⟩),
      S (Y.vertical v) ∧ Y'.vertical v' ≫ f = a ≫ Y.vertical v ∧
        x ∈ Set.range (Spec.map v'.left.unop) := by
  obtain ⟨W, v, hv, y, hy⟩ := hS (points f x)
  obtain ⟨W', v', g', hp, hq⟩ := exists_isPullback f v
  obtain ⟨z, -, hz⟩ : ∃ z, points g' z = y ∧ Spec.map v'.left.unop z = x := by
    obtain ⟨z, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
    refine ⟨hq.isoPullback.inv z, ?_, ?_⟩
    · rw [← h1, ← Scheme.Hom.comp_apply, hq.isoPullback_inv_fst]
    · rw [← h2, ← Scheme.Hom.comp_apply, hq.isoPullback_inv_snd]
  exact ⟨W', v', W, v, g', hv, hp.w.symm, z, hz⟩

/-- Paper: Complete Definition I.2.1.1.1, p. 55. Restriction along the reindexing functor carries
sheaves to sheaves: a covering of `(i', W)` is the image of a covering of `(u(i'), W)` with the same
members, and the fibre products of the members agree on both sites. -/
theorem reindex_isSheaf {P : (EtaleChart E)ᵒᵖ ⥤ Type*}
    (hP : Presieve.IsSheaf (EtaleChart.topology E) P) :
    Presieve.IsSheaf (EtaleChart.topology (u ⋙ E)) ((reindex u E).op ⋙ P) := by
  intro Y S hS s hs
  have hs' := hs.to_sieveCompatible
  let J := { α : Σ W : (chartScheme (u ⋙ E) Y.index).AffineEtale, W ⟶ Y.W // S (Y.vertical α.2) }
  let X (α : J) : EtaleChart (u ⋙ E) := ⟨Y.index, α.1.1⟩
  let π (α : J) : X α ⟶ Y := Y.vertical α.1.2
  have hJ : Sieve.generate (Presieve.ofArrows (fun α => (reindex u E).obj (X α))
      (fun α => (reindex u E).map (π α))) ∈ EtaleChart.topology E ((reindex u E).obj Y) := by
    intro x
    obtain ⟨W, v, hv, hx⟩ := hS x
    refine ⟨W, v, ?_, hx⟩
    have h := Sieve.le_generate _ _ _ (Presieve.ofArrows.mk
      (Y := fun α => (reindex u E).obj (X α)) (f := fun α => (reindex u E).map (π α))
      (⟨⟨W, v⟩, hv⟩ : J))
    exact (congrArg (fun t => (Sieve.generate (Presieve.ofArrows
      (fun α => (reindex u E).obj (X α)) (fun α => (reindex u E).map (π α)))).arrows t)
        (reindex_vertical u E Y (W := W) v)).mp h
  have hF := (Presieve.isSheafFor_iff_generate _).mpr (hP _ hJ)
  obtain ⟨t, ht, hu⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp hF
    (fun α => s (π α) α.2) (by
      intro α β Z a b hab
      obtain ⟨Y', p, q, k, hpq, hk1, hk2⟩ := sw325_01_lift u E α.1.2 β.1.2 a b hab
      have h := hs p q α.2 β.2 hpq
      change P.map ((reindex u E).map p).op _ = P.map ((reindex u E).map q).op _ at h
      rw [← hk1, ← hk2, op_comp, op_comp, P.map_comp, P.map_comp]
      exact congrArg (P.map k.op) h)
  refine ⟨t, ?_, fun t' ht' => hu t' fun α => ht' (π α) α.2⟩
  intro Y' f hf
  let T : Sieve ((reindex u E).obj Y') :=
    { arrows := fun Z g => P.map g.op (P.map ((reindex u E).map f).op t) = P.map g.op (s f hf)
      downward_closed := by
        intro Z Z' g hg l
        rw [op_comp, P.map_comp]
        exact congrArg (P.map l.op) hg }
  have hT : T ∈ EtaleChart.topology E ((reindex u E).obj Y') := by
    intro x
    obtain ⟨W', v', W, v, a, hv, hc, hx⟩ := sw325_01_cover u E hS f x
    refine ⟨W', v', ?_, hx⟩
    have h1 := ht ⟨⟨W, v⟩, hv⟩
    have h2 := hs (Y'.vertical v') a hf hv hc
    have h3 : P.map ((reindex u E).map (Y'.vertical v')).op
        (P.map ((reindex u E).map f).op t) =
          P.map ((reindex u E).map (Y'.vertical v')).op (s f hf) := by
      refine Eq.trans ?_ ((congrArg (P.map ((reindex u E).map a).op) h1).trans h2.symm)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← P.map_comp,
        ← P.map_comp, ← op_comp, ← op_comp, ← (reindex u E).map_comp, ← (reindex u E).map_comp, hc]
    exact (congrArg (fun t => T.arrows t) (reindex_vertical u E Y' (W := W') v')).mp h3
  exact (hP _ hT).isSeparatedFor.ext fun Z g hg => hg

/-- Paper: Complete Definition I.2.1.1.1, p. 55. The reindexing functor is continuous. -/
instance reindex_isContinuous :
    (reindex u E).IsContinuous (EtaleChart.topology (u ⋙ E)) (EtaleChart.topology E) where
  op_comp_isSheaf_of_types G :=
    reindex_isSheaf u E ((isSheaf_iff_isSheaf_of_type _ _).mp G.property)

variable (A) in
/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2`. Restriction of sheaves of `A`-modules
along the reindexing functor. -/
@[expose] def restrictSheaf : Sheaf (EtaleChart.topology E) (ModuleCat.{0} A) ⥤
    Sheaf (EtaleChart.topology (u ⋙ E)) (ModuleCat.{0} A) :=
  (reindex u E).sheafPushforwardContinuous _ _ _

instance restrictSheaf_additive : (restrictSheaf A u E).Additive where

/-- Restriction has a right adjoint, the pushforward for the cocontinuous `reindex`. -/
instance restrictSheaf_isLeftAdjoint : (restrictSheaf A u E).IsLeftAdjoint :=
  ((reindex u E).sheafAdjunctionCocontinuous (ModuleCat.{0} A) _ _).isLeftAdjoint

/-- Restriction is computed on presheaves, so it preserves finite limits. -/
instance restrictSheaf_preservesFiniteLimits : PreservesFiniteLimits (restrictSheaf A u E) where
  preservesFiniteLimits J _ _ := by
    have h : PreservesLimitsOfShape J (sheafToPresheaf (EtaleChart.topology E) (ModuleCat.{0} A) ⋙
        (Functor.whiskeringLeft _ _ (ModuleCat.{0} A)).obj (reindex u E).op) := inferInstance
    have : PreservesLimitsOfShape J (restrictSheaf A u E ⋙
        sheafToPresheaf (EtaleChart.topology (u ⋙ E)) (ModuleCat.{0} A)) := h
    exact preservesLimitsOfShape_of_reflects_of_preserves _
      (sheafToPresheaf (EtaleChart.topology (u ⋙ E)) (ModuleCat.{0} A))

/-- The structure sheaf of the reindexed diagram is the restriction of the structure sheaf: both
assign `Γ(W, O_W)` to an étale chart `W`. -/
theorem restrictSheaf_structureSheaf :
    (restrictSheaf A u E).obj (EtaleChart.structureSheaf E) =
      EtaleChart.structureSheaf (u ⋙ E) := by rfl

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2`. Restriction of global sections along
the reindexing functor: the limit over the reindexed site of the restricted sheaf receives the limit
over the whole site. -/
@[expose] def sectionsRestriction : ChartSite.globalSections A (EtaleChart.topology E) ⟶
    restrictSheaf A u E ⋙ ChartSite.globalSections A (EtaleChart.topology (u ⋙ E)) where
  app F := limit.pre F.obj (reindex u E).op
  naturality F G t := by
    refine limit.hom_ext fun j => ?_
    change (lim.map t.hom ≫ limit.pre G.obj (reindex u E).op) ≫ limit.π _ j =
      (limit.pre F.obj (reindex u E).op ≫
        lim.map (Functor.whiskerLeft (reindex u E).op t.hom)) ≫ limit.π _ j
    rw [Category.assoc, Category.assoc, limit.pre_π, lim_map, limMap_π, lim_map, limMap_π,
      limit.pre_π_assoc, Functor.whiskerLeft_app]

local notation "Shv" E => Sheaf (EtaleChart.topology E) (ModuleCat A)

/-- Restriction preserves quasi-isomorphisms of bounded below complexes of sheaves. -/
theorem restrictSheaf_inverts : (CochainComplex.Plus.quasiIso (Shv E)).IsInvertedBy
    ((restrictSheaf A u E).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) := by
  intro K L f hf
  have hf' : QuasiIso f.hom := hf
  exact Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) _
    (show QuasiIso (((restrictSheaf A u E).mapHomologicalComplex (.up ℤ)).map f.hom) from
      inferInstance)

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2`. Restriction on the bounded below
derived categories of sheaves of `A`-modules. It is exact, so no derivation is needed. -/
@[expose] def restrictDerived :
    DerivedCategory.Plus (Shv E) ⥤ DerivedCategory.Plus (Shv (u ⋙ E)) :=
  Localization.lift _ (restrictSheaf_inverts (A := A) u E) DerivedCategory.Plus.Q

/-- Characterizing lemma for `restrictDerived`: on a complex of sheaves it is the termwise
restriction. -/
@[expose] def restrictDerivedFac : DerivedCategory.Plus.Q ⋙ restrictDerived (A := A) u E ≅
    (restrictSheaf A u E).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q :=
  Localization.fac _ _ _

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2`. Restriction of the derived global
sections along the reindexing functor, the derived form of `sectionsRestriction`. -/
@[expose] def derivedRestriction : ChartSite.derivedGlobalSections A (EtaleChart.topology E) ⟶
    restrictDerived (A := A) u E ⋙
      ChartSite.derivedGlobalSections A (EtaleChart.topology (u ⋙ E)) :=
  (ChartSite.globalSections A (EtaleChart.topology E)).rightDerivedFunctorPlus.rightDerivedDesc
    (ChartSite.globalSections A (EtaleChart.topology E)).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso _) _
    (Functor.whiskerRight (sectionsRestriction (A := A) u E).mapCochainComplexPlus
        DerivedCategory.Plus.Q ≫
      Functor.whiskerLeft (restrictSheaf A u E).mapCochainComplexPlus
        (ChartSite.globalSections A (EtaleChart.topology (u ⋙ E))).rightDerivedFunctorPlusUnit ≫
      Functor.whiskerRight (restrictDerivedFac (A := A) u E).inv
        (ChartSite.derivedGlobalSections A (EtaleChart.topology (u ⋙ E))))

/-- Characterizing equation for `derivedRestriction`: on a complex of sheaves it extends the
restriction `sectionsRestriction` of ordinary global sections. -/
theorem derivedRestriction_unit (K : CochainComplex.Plus (Shv E)) :
    (ChartSite.globalSections A (EtaleChart.topology E)).rightDerivedFunctorPlusUnit.app K ≫
        (derivedRestriction (A := A) u E).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map ((sectionsRestriction (A := A) u E).mapCochainComplexPlus.app K) ≫
        (ChartSite.globalSections A
            (EtaleChart.topology (u ⋙ E))).rightDerivedFunctorPlusUnit.app
          ((restrictSheaf A u E).mapCochainComplexPlus.obj K) ≫
        (ChartSite.derivedGlobalSections A (EtaleChart.topology (u ⋙ E))).map
          ((restrictDerivedFac (A := A) u E).inv.app K) :=
  (ChartSite.globalSections A
      (EtaleChart.topology E)).rightDerivedFunctorPlus.rightDerived_fac_app
    (ChartSite.globalSections A (EtaleChart.topology E)).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso _) _ _ K

/-- The restriction of a sheaf placed in degree zero, together with a map to a sheaf on the
reindexed site, as a map of complexes. -/
@[expose] def restrictDegreeZero {F : Shv E} {G : Shv (u ⋙ E)}
    (c : (restrictSheaf A u E).obj F ⟶ G) :
    (restrictSheaf A u E).mapCochainComplexPlus.obj (ChartSite.inDegreeZero F) ⟶
      ChartSite.inDegreeZero G :=
  ObjectProperty.homMk
    ((HomologicalComplex.singleMapHomologicalComplex (restrictSheaf A u E) (.up ℤ) 0).hom.app F ≫
      (CochainComplex.singleFunctor _ 0).map c)

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2`. The map induced on the cohomology of
the sites by restriction along the reindexing functor, followed by a map `c` of sheaves on the
reindexed site. -/
@[expose] def restrictCohomology {F : Shv E} {G : Shv (u ⋙ E)}
    (c : (restrictSheaf A u E).obj F ⟶ G) :
    (ChartSite.derivedGlobalSections A (EtaleChart.topology E)).obj
        (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero F)) ⟶
      (ChartSite.derivedGlobalSections A (EtaleChart.topology (u ⋙ E))).obj
        (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero G)) :=
  (derivedRestriction (A := A) u E).app _ ≫
    (ChartSite.derivedGlobalSections A (EtaleChart.topology (u ⋙ E))).map
      ((restrictDerivedFac (A := A) u E).hom.app (ChartSite.inDegreeZero F) ≫
        DerivedCategory.Plus.Q.map (restrictDegreeZero u E c))

end Reindex

section RestrictionLaws

open ChartSite ChartSite.EtaleChart

variable {A : Type} [CommRing A] {I I' : Type} [SmallCategory I] [SmallCategory I']
variable (u : I' ⥤ I) (E : I ⥤ CommAlgCat.{0} A)

local notation "Shv" E => Sheaf (EtaleChart.topology E) (ModuleCat A)
local notation "Γ₀" E => ChartSite.globalSections A (EtaleChart.topology E)
local notation "RΓ" E => ChartSite.derivedGlobalSections A (EtaleChart.topology E)

/-- Restriction on derived sections of complexes, using the localization comparison to
identify the restricted derived object with the localization of the restricted complex. -/
private def restrictionOnComplex :
    DerivedCategory.Plus.Q ⋙ (RΓ E) ⟶
      (restrictSheaf A u E).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙ (RΓ (u ⋙ E)) :=
  Functor.whiskerLeft DerivedCategory.Plus.Q (derivedRestriction (A := A) u E) ≫
    Functor.whiskerRight (restrictDerivedFac (A := A) u E).hom (RΓ (u ⋙ E))

private theorem restrictionOnComplex_unit (K : CochainComplex.Plus (Shv E)) :
    (Γ₀ E).rightDerivedFunctorPlusUnit.app K ≫ (restrictionOnComplex u E).app K =
      DerivedCategory.Plus.Q.map ((sectionsRestriction (A := A) u E).mapCochainComplexPlus.app K) ≫
        (Γ₀ (u ⋙ E)).rightDerivedFunctorPlusUnit.app
          ((restrictSheaf A u E).mapCochainComplexPlus.obj K) := by
  let a := (Γ₀ E).rightDerivedFunctorPlusUnit.app K
  let d := (derivedRestriction (A := A) u E).app (DerivedCategory.Plus.Q.obj K)
  let i := restrictDerivedFac (A := A) u E
  let T := RΓ (u ⋙ E)
  let s := DerivedCategory.Plus.Q.map
    ((sectionsRestriction (A := A) u E).mapCochainComplexPlus.app K)
  let b := (Γ₀ (u ⋙ E)).rightDerivedFunctorPlusUnit.app
    ((restrictSheaf A u E).mapCochainComplexPlus.obj K)
  have h : a ≫ d = s ≫ b ≫ T.map (i.inv.app K) := derivedRestriction_unit u E K
  have hi : T.map (i.inv.app K) ≫ T.map (i.hom.app K) = 𝟙 _ :=
    (T.map_comp _ _).symm.trans ((congrArg T.map (i.inv_hom_id_app K)).trans (T.map_id _))
  have h₁ : a ≫ (d ≫ T.map (i.hom.app K)) =
      (a ≫ d) ≫ T.map (i.hom.app K) := (Category.assoc _ _ _).symm
  have h₂ : (a ≫ d) ≫ T.map (i.hom.app K) =
      (s ≫ b ≫ T.map (i.inv.app K)) ≫ T.map (i.hom.app K) := congrArg (· ≫ _) h
  have h₃ : (s ≫ b ≫ T.map (i.inv.app K)) ≫ T.map (i.hom.app K) =
      s ≫ b ≫ (T.map (i.inv.app K) ≫ T.map (i.hom.app K)) :=
    (Category.assoc _ _ _).trans (congrArg (s ≫ ·) (Category.assoc _ _ _))
  have h₄ : s ≫ b ≫ (T.map (i.inv.app K) ≫ T.map (i.hom.app K)) = s ≫ b :=
    congrArg (s ≫ ·) ((congrArg (b ≫ ·) hi).trans (Category.comp_id _))
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- A natural family of maps from derived sections is determined by its composite with the
ordinary sections unit, provided its target sends quasi-isomorphisms to isomorphisms. -/
private theorem sections_unit_ext {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] (G : CochainComplex.Plus C ⥤ DerivedCategory.Plus D)
    (hG : (CochainComplex.Plus.quasiIso C).IsInvertedBy G)
    (ρ σ : DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⟶ G)
    (h : ∀ K, F.rightDerivedFunctorPlusUnit.app K ≫ ρ.app K =
      F.rightDerivedFunctorPlusUnit.app K ≫ σ.app K) : ρ = σ := by
  refine NatTrans.ext (funext fun K => ?_)
  obtain ⟨n, hn⟩ := K.property
  have : K.obj.IsStrictlyGE n := hn
  obtain ⟨J, -, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  have hJ : ρ.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj J) =
      σ.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj J) :=
    (cancel_epi (F.rightDerivedFunctorPlusUnit.app _)).mp (h _)
  have : IsIso (G.map i) := hG i hi
  apply (cancel_mono (G.map i)).mp
  rw [← ρ.naturality, ← σ.naturality, hJ]

/-- The degree-zero restriction is the restriction on complexes followed by the map of
coefficients. -/
private theorem restrictCohomology_onComplex {F : Shv E} {G : Shv (u ⋙ E)}
    (c : (restrictSheaf A u E).obj F ⟶ G) :
    restrictCohomology u E c =
      (restrictionOnComplex u E).app (ChartSite.inDegreeZero F) ≫
        (RΓ (u ⋙ E)).map (DerivedCategory.Plus.Q.map (restrictDegreeZero u E c)) := by
  let K := ChartSite.inDegreeZero F
  let f := (restrictDerivedFac (A := A) u E).hom.app K
  let g := DerivedCategory.Plus.Q.map (restrictDegreeZero u E c)
  let d := (derivedRestriction (A := A) u E).app (DerivedCategory.Plus.Q.obj K)
  let T := RΓ (u ⋙ E)
  exact (congrArg (d ≫ ·) (T.map_comp f g)).trans (Category.assoc _ _ _).symm

variable {I'' : Type} [SmallCategory I''] (v : I'' ⥤ I')

private theorem sectionsRestriction_comp_app (F : Shv E) :
    (sectionsRestriction (A := A) (v ⋙ u) E).app F =
      (sectionsRestriction (A := A) u E).app F ≫
        (sectionsRestriction (A := A) v (u ⋙ E)).app ((restrictSheaf A u E).obj F) := by
  refine limit.hom_ext fun j => ?_
  have h₁ := limit.pre_π F.obj (reindex (v ⋙ u) E).op j
  have h₂ := limit.pre_π ((reindex u E).op ⋙ F.obj) (reindex v (u ⋙ E)).op j
  have h₃ := limit.pre_π F.obj (reindex u E).op ((reindex v (u ⋙ E)).op.obj j)
  exact h₁.trans ((Category.assoc _ _ _).trans
    ((congrArg (limit.pre F.obj (reindex u E).op ≫ ·) h₂).trans h₃)).symm

private theorem sectionsRestriction_complex_comp (K : CochainComplex.Plus (Shv E)) :
    (sectionsRestriction (A := A) (v ⋙ u) E).mapCochainComplexPlus.app K =
      (sectionsRestriction (A := A) u E).mapCochainComplexPlus.app K ≫
        (sectionsRestriction (A := A) v (u ⋙ E)).mapCochainComplexPlus.app
          ((restrictSheaf A u E).mapCochainComplexPlus.obj K) := by
  apply ObjectProperty.hom_ext
  exact HomologicalComplex.Hom.ext (funext fun n =>
    sectionsRestriction_comp_app u E v (K.obj.X n))

private theorem restrictionOnComplex_comp :
    restrictionOnComplex (v ⋙ u) E =
      restrictionOnComplex u E ≫
        Functor.whiskerLeft (restrictSheaf A u E).mapCochainComplexPlus
          (restrictionOnComplex v (u ⋙ E)) := by
  apply sections_unit_ext (Γ₀ E) _
    (MorphismProperty.IsInvertedBy.of_comp _ _ (restrictSheaf_inverts (A := A) (v ⋙ u) E)
      (RΓ ((v ⋙ u) ⋙ E)))
  intro K
  symm
  let K' := (restrictSheaf A u E).mapCochainComplexPlus.obj K
  let a := (Γ₀ E).rightDerivedFunctorPlusUnit.app K
  let b := (Γ₀ (u ⋙ E)).rightDerivedFunctorPlusUnit.app K'
  let c := (Γ₀ ((v ⋙ u) ⋙ E)).rightDerivedFunctorPlusUnit.app
    ((restrictSheaf A (v ⋙ u) E).mapCochainComplexPlus.obj K)
  let f := (restrictionOnComplex u E).app K
  let g := (restrictionOnComplex v (u ⋙ E)).app K'
  let s := (sectionsRestriction (A := A) u E).mapCochainComplexPlus.app K
  let t := (sectionsRestriction (A := A) v (u ⋙ E)).mapCochainComplexPlus.app K'
  let Q := DerivedCategory.Plus.Q (C := ModuleCat A)
  have h₁ : a ≫ (f ≫ g) = (a ≫ f) ≫ g := (Category.assoc _ _ _).symm
  have h₂ : (a ≫ f) ≫ g = (Q.map s ≫ b) ≫ g :=
    congrArg (· ≫ g) (restrictionOnComplex_unit u E K)
  have h₃ : (Q.map s ≫ b) ≫ g = Q.map s ≫ (b ≫ g) := Category.assoc _ _ _
  have h₄ : Q.map s ≫ (b ≫ g) = Q.map s ≫ Q.map t ≫ c :=
    congrArg (Q.map s ≫ ·) (restrictionOnComplex_unit v (u ⋙ E) K')
  have h₅ : Q.map s ≫ Q.map t ≫ c = Q.map (s ≫ t) ≫ c :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (Q.map_comp s t).symm)
  have h₆ : Q.map (s ≫ t) ≫ c =
      Q.map ((sectionsRestriction (A := A) (v ⋙ u) E).mapCochainComplexPlus.app K) ≫ c :=
    congrArg (fun k => Q.map k ≫ c) (sectionsRestriction_complex_comp u E v K).symm
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans
    (h₆.trans (restrictionOnComplex_unit (v ⋙ u) E K).symm)))))

private theorem restrictDegreeZero_identity_hom (F : Shv E) :
    (restrictDegreeZero u E (𝟙 ((restrictSheaf A u E).obj F))).hom =
      (HomologicalComplex.singleMapHomologicalComplex (restrictSheaf A u E) (.up ℤ) 0).hom.app F :=
  (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id
    (CochainComplex.singleFunctor (Shv (u ⋙ E)) 0) ((restrictSheaf A u E).obj F))).trans
      (Category.comp_id _)

private theorem restrictDegreeZero_comp (F : Shv E) :
    restrictDegreeZero (v ⋙ u) E (𝟙 ((restrictSheaf A (v ⋙ u) E).obj F)) =
      (restrictSheaf A v (u ⋙ E)).mapCochainComplexPlus.map
        (restrictDegreeZero u E (𝟙 ((restrictSheaf A u E).obj F))) ≫
          restrictDegreeZero v (u ⋙ E) (𝟙 ((restrictSheaf A (v ⋙ u) E).obj F)) := by
  let P := restrictSheaf A u E
  let S := restrictSheaf A v (u ⋙ E)
  let e := HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0
  let e' := HomologicalComplex.singleMapHomologicalComplex S (.up ℤ) 0
  apply ObjectProperty.hom_ext
  have h₁ : (HomologicalComplex.singleMapHomologicalComplex (P ⋙ S) (.up ℤ) 0).hom.app F =
      (S.mapHomologicalComplex (.up ℤ)).map (e.hom.app F) ≫ e'.hom.app (P.obj F) :=
    (HomologicalComplex.singleMapHomologicalComplex_comp_hom_app P S (.up ℤ) 0 F).trans
      (Category.id_comp _)
  have h₂ : (S.mapHomologicalComplex (.up ℤ)).map (e.hom.app F) ≫ e'.hom.app (P.obj F) =
      (S.mapHomologicalComplex (.up ℤ)).map (restrictDegreeZero u E (𝟙 (P.obj F))).hom ≫
        (restrictDegreeZero v (u ⋙ E) (𝟙 (S.obj (P.obj F)))).hom :=
    congrArg₂ (· ≫ ·)
      (congrArg (S.mapHomologicalComplex (.up ℤ)).map (restrictDegreeZero_identity_hom u E F).symm)
      (restrictDegreeZero_identity_hom v (u ⋙ E) (P.obj F)).symm
  exact (restrictDegreeZero_identity_hom (v ⋙ u) E F).trans (h₁.trans h₂)

private theorem restrictCohomology_comp (F : Shv E) :
    restrictCohomology (v ⋙ u) E (𝟙 ((restrictSheaf A (v ⋙ u) E).obj F)) =
      restrictCohomology u E (𝟙 ((restrictSheaf A u E).obj F)) ≫
        restrictCohomology v (u ⋙ E) (𝟙 ((restrictSheaf A (v ⋙ u) E).obj F)) := by
  let P := restrictSheaf A u E
  let S := restrictSheaf A v (u ⋙ E)
  let K := ChartSite.inDegreeZero F
  let p := restrictDegreeZero u E (𝟙 (P.obj F))
  let q := restrictDegreeZero v (u ⋙ E) (𝟙 (S.obj (P.obj F)))
  let T := RΓ ((v ⋙ u) ⋙ E)
  let T' := RΓ (u ⋙ E)
  let ρ := restrictionOnComplex u E
  let σ := restrictionOnComplex v (u ⋙ E)
  have h := congrArg (fun t => t.app K) (restrictionOnComplex_comp u E v)
  have hn : T'.map (DerivedCategory.Plus.Q.map p) ≫ σ.app (ChartSite.inDegreeZero (P.obj F)) =
      σ.app (P.mapCochainComplexPlus.obj K) ≫
        T.map (DerivedCategory.Plus.Q.map (S.mapCochainComplexPlus.map p)) :=
    σ.naturality p
  calc
    _ = (restrictionOnComplex (v ⋙ u) E).app K ≫
        T.map (DerivedCategory.Plus.Q.map
          (restrictDegreeZero (v ⋙ u) E (𝟙 (S.obj (P.obj F))))) :=
      restrictCohomology_onComplex (v ⋙ u) E (𝟙 (S.obj (P.obj F)))
    _ = (ρ.app K ≫ σ.app (P.mapCochainComplexPlus.obj K)) ≫
        T.map (DerivedCategory.Plus.Q.map (S.mapCochainComplexPlus.map p ≫ q)) :=
      congrArg₂ (· ≫ ·) h (congrArg (fun f => T.map (DerivedCategory.Plus.Q.map f))
        (restrictDegreeZero_comp u E v F))
    _ = (ρ.app K ≫ T'.map (DerivedCategory.Plus.Q.map p)) ≫
        (σ.app (ChartSite.inDegreeZero (P.obj F)) ≫ T.map (DerivedCategory.Plus.Q.map q)) := by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        Category.assoc, Category.assoc,
        ← Category.assoc (σ.app (P.mapCochainComplexPlus.obj K)) _ _, ← hn, Category.assoc]
    _ = _ := congrArg₂ (· ≫ ·)
      (restrictCohomology_onComplex u E (𝟙 (P.obj F))).symm
      (restrictCohomology_onComplex v (u ⋙ E) (𝟙 (S.obj (P.obj F)))).symm

section Identity

/-- In each degree the identity reindexing leaves every limit projection unchanged. -/
private theorem sectionsRestriction_complex_id (K : CochainComplex.Plus (Shv E)) :
    (sectionsRestriction (A := A) (𝟭 I) E).mapCochainComplexPlus.app K =
      𝟙 ((Γ₀ E).mapCochainComplexPlus.obj K) := by
  apply ObjectProperty.hom_ext
  refine HomologicalComplex.Hom.ext (funext fun n => ?_)
  exact limit.hom_ext fun j =>
    (limit.pre_π (K.obj.X n).obj (reindex (𝟭 I) E).op j).trans (Category.id_comp _).symm

private theorem restrictionOnComplex_id :
    restrictionOnComplex (𝟭 I) E = 𝟙 (DerivedCategory.Plus.Q ⋙ (RΓ E)) := by
  apply sections_unit_ext (Γ₀ E) (DerivedCategory.Plus.Q ⋙ (RΓ E))
    (MorphismProperty.IsInvertedBy.of_comp _ _ (Localization.inverts _ _) (RΓ E))
  intro K
  let Q := DerivedCategory.Plus.Q (C := ModuleCat A)
  let a := (Γ₀ E).rightDerivedFunctorPlusUnit.app K
  have h : Q.map ((sectionsRestriction (A := A) (𝟭 I) E).mapCochainComplexPlus.app K) = 𝟙 _ :=
    (congrArg Q.map (sectionsRestriction_complex_id E K)).trans (Q.map_id _)
  exact (restrictionOnComplex_unit (𝟭 I) E K).trans
    ((congrArg (· ≫ a) h).trans ((Category.id_comp a).trans (Category.comp_id a).symm))

private theorem restrictDegreeZero_id (F : Shv E) :
    restrictDegreeZero (𝟭 I) E (𝟙 F) = 𝟙 (ChartSite.inDegreeZero F) := by
  apply ObjectProperty.hom_ext
  exact (restrictDegreeZero_identity_hom (𝟭 I) E F).trans
    (HomologicalComplex.singleMapHomologicalComplex_id_hom_app (.up ℤ) 0 F)

private theorem restrictCohomology_id (F : Shv E) :
    restrictCohomology (𝟭 I) E (𝟙 F) =
      𝟙 ((RΓ E).obj (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero F))) := by
  let K := ChartSite.inDegreeZero F
  let T := DerivedCategory.Plus.Q ⋙ (RΓ E)
  have hρ : (restrictionOnComplex (𝟭 I) E).app K = 𝟙 (T.obj K) :=
    congrArg (fun t => t.app K) (restrictionOnComplex_id E)
  have hp : T.map (restrictDegreeZero (𝟭 I) E (𝟙 F)) = 𝟙 (T.obj K) :=
    (congrArg T.map (restrictDegreeZero_id E F)).trans (T.map_id K)
  exact (restrictCohomology_onComplex (𝟭 I) E (F := F) (G := F) (𝟙 F)).trans
    ((congrArg₂ (· ≫ ·) hρ hp).trans (Category.id_comp _))

end Identity

end RestrictionLaws

/-! ### The pullbacks of the `q`-crystalline cohomology -/

section Pullback

open ChartSite ChartSite.EtaleChart

variable {I' : Type} [SmallCategory I']

/-- Paper: Complete Theorem I.2.1.2.1, p. 55, and Proposition I.3.2.1.3, p. 84, clause `c2`. The
pullback of the cohomology of the structure sheaf `O_{q,X}` along a reindexing `u` of the chart
diagram of `X`: it is the restriction of derived sections along the morphism of sites `reindex u`.
Its source is `cohomology X` of Theorem I.2.1.2.1. -/
@[expose] def uncompletedPullback (X : SmSch)
    (u : I' ⥤ (Label (etaleRings X) × SimplexCategory) × ℕ+ᵒᵈ) :
    cohomology X ⟶ ChartSite.siteCohomology (u ⋙ diagram X) :=
  restrictCohomology u (diagram X) (𝟙 (EtaleChart.structureSheaf (u ⋙ diagram X)))

/-- Characterizing lemma for `uncompletedPullback`: it is `restrictCohomology` at the identity of
the structure sheaf of the reindexed diagram, which is the restriction of `O_{q,X}`. -/
theorem uncompletedPullback_def (X : SmSch)
    (u : I' ⥤ (Label (etaleRings X) × SimplexCategory) × ℕ+ᵒᵈ) :
    uncompletedPullback X u =
      restrictCohomology u (diagram X) (𝟙 (EtaleChart.structureSheaf (u ⋙ diagram X))) := by rfl

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2` ("natural equivalences"), for the
functoriality the site has in Lean. The completed cohomology `RΓ(Cris_q(X), Ô_{q,X})` is the derived
`h`-adic completion of `RΓ(Cris_q(X), O_{q,X})` (`completedSiteCohomology_isCompletion`), so every
pullback of the uncompleted cohomology along a reindexing `u` of the chart diagram induces a unique
map on the completed cohomology compatible with the completion maps: a unique
`φ : RΓ(Cris_q(X), Ô_{q,X}) ⟶ (R lim_s RΓ(Cris_q(u ⋙ E), O) ⊗ᴸ ℋ/h^s)` with
`completionMap X ≫ φ = uncompletedPullback X u ≫ (completion unit)`.

Deviation: naturality is for reindexings of the chart diagram, not for the printed maps of smooth
`ℤ`-algebras; see the module docstring and `.agent/REPORT.md`. -/
theorem completedSiteCohomology_reindex (X : SmSch)
    (u : I' ⥤ (Label (etaleRings X) × SimplexCategory) × ℕ+ᵒᵈ) :
    ∃! φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology X) ⟶
        taylorCompletionFunctor.obj (DerivedCategory.Plus.ι.obj
          (ChartSite.siteCohomology (u ⋙ diagram X))),
      DerivedCategory.Plus.ι.map (completionMap X) ≫ φ =
        DerivedCategory.Plus.ι.map (uncompletedPullback X u) ≫
          taylorCompletionUnit.app (DerivedCategory.Plus.ι.obj
            (ChartSite.siteCohomology (u ⋙ diagram X))) := by
  have hc := taylorCompletion_complete
    (isTaylorCompletion_obj (DerivedCategory.Plus.ι.obj (ChartSite.siteCohomology (u ⋙ diagram X))))
    H (Ideal.mem_span_singleton_self _)
  exact (bijective_precomp_of_taylor_reduction
    (completedSiteCohomology_isCompletion X).2 hc).existsUnique _

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2`. The identity reindexing induces the
identity on the cohomology of the site. -/
theorem uncompletedPullback_id (X : SmSch) :
    uncompletedPullback X (𝟭 ((Label (etaleRings X) × SimplexCategory) × ℕ+ᵒᵈ)) =
      𝟙 (cohomology X) := by
  exact (uncompletedPullback_def X (𝟭 _)).trans
    (restrictCohomology_id (diagram X) (EtaleChart.structureSheaf (diagram X)))

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2`. A composite reindexing induces the
composite pullback: for `u : I'' ⥤ (Label × Δ) × ℕ+ᵒᵈ` and `v : I' ⥤ I''` the pullback along
`v ⋙ u` is the pullback along `u` followed by the restriction along `v` of the reindexed site. -/
theorem uncompletedPullback_comp (X : SmSch) {I'' : Type} [SmallCategory I'']
    (u : I'' ⥤ (Label (etaleRings X) × SimplexCategory) × ℕ+ᵒᵈ) (v : I' ⥤ I'') :
    uncompletedPullback X (v ⋙ u) =
      uncompletedPullback X u ≫ restrictCohomology v (u ⋙ diagram X)
        (𝟙 (EtaleChart.structureSheaf (v ⋙ u ⋙ diagram X))) := by
  exact (uncompletedPullback_def X (v ⋙ u)).trans
    ((restrictCohomology_comp u (diagram X) v (EtaleChart.structureSheaf (diagram X))).trans
      (congrArg (· ≫ _) (uncompletedPullback_def X u).symm))

/-! ### Restriction to a single chart -/

variable {X : SmSch}

/-- Paper: Complete Definition I.2.1.1.1, p. 54, and Proposition I.3.2.1.3, p. 84 (proof, "we use
Lemma I.3.4.3.1 to replace `C_ℋ(A)` by the normalized complex for this single presentation"). The
reindexing of the chart diagram of `X` by a single pair `ℓ = (U, V)`: the subdiagram
`([a], r) ↦ B^a_{U,V,r}` of the cosimplicial degrees and precisions at `ℓ`. -/
@[expose] def singleLabel (ℓ : Label (etaleRings X)) :
    SimplexCategory × ℕ+ᵒᵈ ⥤ (Label (etaleRings X) × SimplexCategory) × ℕ+ᵒᵈ :=
  Functor.prod' (Functor.prod' ((Functor.const (SimplexCategory × ℕ+ᵒᵈ)).obj ℓ)
    (CategoryTheory.Prod.fst SimplexCategory ℕ+ᵒᵈ))
    (CategoryTheory.Prod.snd SimplexCategory ℕ+ᵒᵈ)

/-- The single-chart reindexing has the chart rings of `ℓ` as its values. -/
theorem singleLabel_obj (ℓ : Label (etaleRings X)) (a : SimplexCategory) (r : ℕ+ᵒᵈ) :
    (singleLabel ℓ ⋙ diagram X).obj (a, r) = (diagram X).obj ((ℓ, a), r) := by rfl

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, clause `c2`. Non-vacuity of the pullbacks on a
non-degenerate instance: at `X = Spec(ℤ)` there is a pair `ℓ = (U, V)` whose chart rings
`B^a_{U,V,r}` are all nonzero, so the single-chart reindexing `singleLabel ℓ` is a reindexing with
nontrivial values; the pullback of the uncompleted cohomology along it is defined, and the unique
compatible map on the completed cohomology of `completedSiteCohomology_reindex` exists for it. -/
theorem uncompletedPullback_singleLabel_joint :
    ∃ ℓ : Label (etaleRings specZ),
      (∀ (a : SimplexCategory) (r : ℕ+ᵒᵈ),
        Nontrivial ((singleLabel ℓ ⋙ diagram specZ).obj (a, r))) ∧
      ∃! φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology specZ) ⟶
          taylorCompletionFunctor.obj (DerivedCategory.Plus.ι.obj
            (ChartSite.siteCohomology (singleLabel ℓ ⋙ diagram specZ))),
        DerivedCategory.Plus.ι.map (completionMap specZ) ≫ φ =
          DerivedCategory.Plus.ι.map (uncompletedPullback specZ (singleLabel ℓ)) ≫
            taylorCompletionUnit.app (DerivedCategory.Plus.ι.obj
              (ChartSite.siteCohomology (singleLabel ℓ ⋙ diagram specZ))) := by
  obtain ⟨ℓ, ⟨e⟩⟩ := exists_label (X := specZ) (ChartSite.AffineEtale.whole (CommRingCat.of ℤ))
  refine ⟨ℓ, fun a r => ?_, completedSiteCohomology_reindex specZ (singleLabel ℓ)⟩
  have : Nontrivial ((ChartSite.AffineEtale.whole (CommRingCat.of ℤ)).left.unop) :=
    inferInstanceAs (Nontrivial ℤ)
  exact ring_nontrivial (⟨⟨ℓ, OrderDual.ofDual r⟩, a⟩ : Index (etaleRings specZ))
    e.inv.left.unop.hom.domain_nontrivial

end Pullback

end Masullo.Complete.CrystallineSite
