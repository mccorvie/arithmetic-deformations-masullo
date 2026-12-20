module

public import Masullo.PartI.Chapter3.QDeRham.CompletedCrisComparison
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Joint chart diagrams, their restrictions and the comparison with the affine rule

The site restrictions for Complete I.3.4.3.1 are defined before passing to the completion
or choosing an étale model. All diagram arrows follow the direction of the ring maps.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite.PairedSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Site.ChartLabels Masullo.Complete.Crystals
  Masullo.ADII.Hab.TaylorNatural Masullo.Complete.Globalisation

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

/-! ### Derived functors and exact functors -/

section Exact

variable {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Abelian 𝒜] [Abelian ℬ]
  [Abelian 𝒞] [EnoughInjectives 𝒜] [EnoughInjectives ℬ] {Γ : 𝒜 ⥤ 𝒞} {P : 𝒜 ⥤ ℬ} {Γ' : ℬ ⥤ 𝒞}
  [Γ.Additive] [P.Additive] [Γ'.Additive]

section Derived

variable (P) [PreservesFiniteLimits P] [PreservesFiniteColimits P]

/-- An exact functor preserves quasi-isomorphisms of bounded below complexes. -/
theorem exact_inverts : (CochainComplex.Plus.quasiIso 𝒜).IsInvertedBy
    (P.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) := by
  intro K L f hf
  have hf' : QuasiIso f.hom := hf
  exact Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) _
    (show QuasiIso ((P.mapHomologicalComplex (.up ℤ)).map f.hom) from inferInstance)

/-- An exact functor on the bounded below derived categories. -/
@[expose] def exactDerived : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory.Plus ℬ :=
  Localization.lift _ (exact_inverts P) DerivedCategory.Plus.Q

/-- On a complex the functor `exactDerived P` is the termwise application of `P`. -/
@[expose] def exactDerivedFac : DerivedCategory.Plus.Q ⋙ exactDerived P ≅
    P.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q :=
  Localization.fac _ _ _

variable {P} (σ : Γ ⟶ P ⋙ Γ')

/-- The map `RΓ ⟶ P ⋙ RΓ'` derived from a map `σ : Γ ⟶ P ⋙ Γ'`, for an exact functor `P`. -/
@[expose] def derivedRestriction :
    Γ.rightDerivedFunctorPlus ⟶ exactDerived P ⋙ Γ'.rightDerivedFunctorPlus :=
  Γ.rightDerivedFunctorPlus.rightDerivedDesc Γ.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso _) _
    (Functor.whiskerRight (NatTrans.mapCochainComplexPlus σ) DerivedCategory.Plus.Q ≫
      Functor.whiskerLeft P.mapCochainComplexPlus Γ'.rightDerivedFunctorPlusUnit ≫
      Functor.whiskerRight (exactDerivedFac P).inv Γ'.rightDerivedFunctorPlus)

/-- Characterization of `derivedRestriction`: on a complex it extends the map `σ`. -/
theorem derivedRestriction_unit (K : CochainComplex.Plus 𝒜) :
    Γ.rightDerivedFunctorPlusUnit.app K ≫
        (derivedRestriction σ).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus σ).app K) ≫
        Γ'.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj K) ≫
        Γ'.rightDerivedFunctorPlus.map ((exactDerivedFac P).inv.app K) :=
  Γ.rightDerivedFunctorPlus.rightDerived_fac_app Γ.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso _) _ _ K

end Derived

variable {F F' : 𝒜} {G G' : ℬ}

/-- A map of objects as a map of complexes in degree zero. -/
@[expose] def degreeZeroMap (a : F ⟶ F') : ChartSite.inDegreeZero F ⟶ ChartSite.inDegreeZero F' :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor _ 0).map a)

/-- A map `P(F) → G` as a map of complexes in degree zero. -/
@[expose] def restrictDegreeZero (c : P.obj F ⟶ G) :
    P.mapCochainComplexPlus.obj (ChartSite.inDegreeZero F) ⟶ ChartSite.inDegreeZero G :=
  ObjectProperty.homMk
    ((HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).hom.app F ≫
      (CochainComplex.singleFunctor _ 0).map c)

private theorem sw327_39_degreeZero (a : F ⟶ F') (b : G ⟶ G') (c : P.obj F ⟶ G)
    (c' : P.obj F' ⟶ G') (hc : P.map a ≫ c' = c ≫ b) :
    P.mapCochainComplexPlus.map (degreeZeroMap a) ≫ restrictDegreeZero c' =
      restrictDegreeZero c ≫ degreeZeroMap b := by
  apply ObjectProperty.hom_ext
  have h1 := (HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).hom.naturality a
  have h2 := (Functor.map_comp (CochainComplex.singleFunctor ℬ 0) _ _).symm.trans
    ((congrArg (CochainComplex.singleFunctor ℬ 0).map hc).trans (Functor.map_comp _ _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)

variable [PreservesFiniteLimits P] [PreservesFiniteColimits P] (σ : Γ ⟶ P ⋙ Γ')

/-- The map `RΓ(F) → RΓ'(P(F)) → RΓ'(G)` of a map `c : P(F) → G`. -/
@[expose] def derivedValue (c : P.obj F ⟶ G) :
    Γ.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero F)) ⟶
      Γ'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero G)) :=
  (derivedRestriction σ).app _ ≫ Γ'.rightDerivedFunctorPlus.map
    ((exactDerivedFac P).hom.app (ChartSite.inDegreeZero F) ≫
      DerivedCategory.Plus.Q.map (restrictDegreeZero c))

/-- The maps `derivedValue` are natural in the objects `F` and `G`. -/
theorem derivedValue_natural (a : F ⟶ F') (b : G ⟶ G') (c : P.obj F ⟶ G) (c' : P.obj F' ⟶ G')
    (hc : P.map a ≫ c' = c ≫ b) :
    Γ.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (degreeZeroMap a)) ≫
        derivedValue σ c' =
      derivedValue σ c ≫
        Γ'.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (degreeZeroMap b)) := by
  have h3 := (DerivedCategory.Plus.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Plus.Q.map
    (sw327_39_degreeZero a b c c' hc)).trans (DerivedCategory.Plus.Q.map_comp _ _))
  have h2 := (exactDerivedFac P).hom.naturality (degreeZeroMap a)
  have h4 : (exactDerived P).map (DerivedCategory.Plus.Q.map (degreeZeroMap a)) ≫
      (exactDerivedFac P).hom.app _ ≫ DerivedCategory.Plus.Q.map (restrictDegreeZero c') =
      ((exactDerivedFac P).hom.app _ ≫ DerivedCategory.Plus.Q.map (restrictDegreeZero c)) ≫
        DerivedCategory.Plus.Q.map (degreeZeroMap b) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h3).trans (Category.assoc _ _ _).symm)))
  have h1 := (derivedRestriction σ).naturality (DerivedCategory.Plus.Q.map (degreeZeroMap a))
  have h5 := (Γ'.rightDerivedFunctorPlus.map_comp _ _).symm.trans
    ((congrArg Γ'.rightDerivedFunctorPlus.map h4).trans (Γ'.rightDerivedFunctorPlus.map_comp _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h5).trans (Category.assoc _ _ _).symm)

end Exact

/-! ### Restriction along a functor of indices -/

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
private theorem sw327_39_lift {Y : EtaleChart (u ⋙ E)}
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
private theorem sw327_39_cover {Y' Y : EtaleChart (u ⋙ E)} {S : Sieve Y} (hS : Covers Y S)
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
      obtain ⟨Y', p, q, k, hpq, hk1, hk2⟩ := sw327_39_lift u E α.1.2 β.1.2 a b hab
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
    obtain ⟨W', v', W, v, a, hv, hc, hx⟩ := sw327_39_cover u E hS f x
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
/-- Paper: Complete §I.3.4.3, p. 98. Restriction of sheaves of `A`-modules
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

/-- Paper: Complete §I.3.4.3, p. 98. Restriction of global sections along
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

/-- Paper: Complete §I.3.4.3, p. 98. The map induced on the cohomology of the sites by restriction
along the reindexing functor, followed by a map `c` of sheaves on the reindexed site. It is derived
from the restriction `sectionsRestriction` of global sections. -/
@[expose] def restrictCohomology {F : Sheaf (EtaleChart.topology E) (ModuleCat.{0} A)}
    {G : Sheaf (EtaleChart.topology (u ⋙ E)) (ModuleCat.{0} A)}
    (c : (restrictSheaf A u E).obj F ⟶ G) :
    (ChartSite.derivedGlobalSections A (EtaleChart.topology E)).obj
        (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero F)) ⟶
      (ChartSite.derivedGlobalSections A (EtaleChart.topology (u ⋙ E))).obj
        (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero G)) :=
  derivedValue (sectionsRestriction (A := A) u E) c

end Reindex

/-! ### The completed structure sheaf of a diagram of algebras -/

section Completed

open ChartSite

variable {I I' : Type} [SmallCategory I] [SmallCategory I'] (E : I ⥤ CommAlgCat.{0} Habiro)

local notation "ShvH" E => Sheaf (EtaleChart.topology E) (ModuleCat Habiro)
local notation "𝒪" => EtaleChart.structureSheaf

/-- Paper: Complete Equation (I.3.2.1.1), p. 83. The quotient sheaf `O/h^s` of the structure sheaf
of a diagram `E` of `ℋ`-algebras. -/
@[expose] def quotientSheaf (s : ℕ) : ShvH E := cokernel ((H ^ s) • 𝟙 (𝒪 E))

/-- The projection `O → O/h^s`. -/
@[expose] def quotientProjection (s : ℕ) : 𝒪 E ⟶ quotientSheaf E s :=
  cokernel.π ((H ^ s) • 𝟙 (𝒪 E))

private theorem sw327_39_smul_proj (s : ℕ) :
    ((H ^ (s + 1)) • 𝟙 (𝒪 E)) ≫ quotientProjection E s = 0 := by
  have h1 : ((H ^ s) • 𝟙 (𝒪 E)) ≫ quotientProjection E s = 0 := cokernel.condition _
  rw [Linear.smul_comp, Category.id_comp] at h1 ⊢
  rw [pow_succ', mul_smul, h1, smul_zero]

/-- The transition map `O/h^{s+1} → O/h^s`. -/
@[expose] def quotientMap (s : ℕ) : quotientSheaf E (s + 1) ⟶ quotientSheaf E s :=
  cokernel.desc _ (quotientProjection E s) (by exact sw327_39_smul_proj E s)

/-- Paper: Complete Equation (I.3.2.1.1), p. 83. The completed structure sheaf `Ô = lim_s O/h^s` of
a diagram `E` of `ℋ`-algebras. -/
@[expose] def hatSheaf : ShvH E :=
  limit (Functor.ofOpSequence (X := fun s => quotientSheaf E s) (quotientMap E))

/-- For the charts of a smooth scheme `X` the sheaf `hatSheaf` is the completed structure sheaf
`Ô_{q,X}` of equation (I.3.2.1.1). -/
theorem hatSheaf_diagram (X : SmSch) : hatSheaf (diagram X) = completedSheaf X := by rfl

/-- The map `O → Ô` with components the projections `O → O/h^s`. -/
@[expose] def toHat : 𝒪 E ⟶ hatSheaf E :=
  limit.lift (Functor.ofOpSequence (X := fun s => quotientSheaf E s) (quotientMap E))
    (Cone.mk (𝒪 E) (NatTrans.ofOpSequence (F := (Functor.const ℕᵒᵖ).obj (𝒪 E))
      (fun s => quotientProjection E s) (fun s => by
        rw [Functor.const_obj_map, Functor.ofOpSequence_map_homOfLE_succ]
        exact (Category.id_comp _).trans (cokernel.π_desc _ _ _).symm)))

/-- For the charts of `X` the map `toHat` is the map `O_{q,X} → Ô_{q,X}`. -/
theorem toHat_diagram (X : SmSch) : toHat (diagram X) = completionSheafMap X := by rfl

/-- The projection `Ô → O/h^s`. -/
@[expose] def hatProjection (s : ℕ) : hatSheaf E ⟶ quotientSheaf E s :=
  limit.π (Functor.ofOpSequence (X := fun s => quotientSheaf E s) (quotientMap E)) (op s)

/-- The components of `O → Ô` are the projections. -/
theorem toHat_hatProjection (s : ℕ) : toHat E ≫ hatProjection E s = quotientProjection E s :=
  limit.lift_π _ (op s)

variable (u : I' ⥤ I)

private theorem sw327_39_restrict_smul (s : ℕ) :
    (restrictSheaf Habiro u E).map ((H ^ s) • 𝟙 (𝒪 E)) ≫ quotientProjection (u ⋙ E) s = 0 := by
  have h1 : ((H ^ s) • 𝟙 (𝒪 (u ⋙ E))) ≫ quotientProjection (u ⋙ E) s = 0 := cokernel.condition _
  exact h1

/-- The restriction `O/h^s → O/h^s` of the quotient sheaves from the site of `E` to the site of
`u ⋙ E`. It is induced by the identity of the structure sheaf: restriction of sheaves preserves
cokernels. -/
@[expose] def quotientRestrict (s : ℕ) :
    (restrictSheaf Habiro u E).obj (quotientSheaf E s) ⟶ quotientSheaf (u ⋙ E) s :=
  (PreservesCokernel.iso (restrictSheaf Habiro u E) ((H ^ s) • 𝟙 (𝒪 E))).hom ≫
    cokernel.desc _ (quotientProjection (u ⋙ E) s) (by exact sw327_39_restrict_smul E u s)

/-- Characterization of `quotientRestrict`: it is the identity on sections of `O`. -/
theorem quotientProjection_restrict (s : ℕ) :
    (restrictSheaf Habiro u E).map (quotientProjection E s) ≫ quotientRestrict E u s =
      quotientProjection (u ⋙ E) s := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (PreservesCokernel.π_iso_hom _ _)).trans ?_
  exact cokernel.π_desc _ _ _

private theorem sw327_39_quotientRestrict_map (s : ℕ) :
    (restrictSheaf Habiro u E).map (quotientMap E s) ≫ quotientRestrict E u s =
      quotientRestrict E u (s + 1) ≫ quotientMap (u ⋙ E) s := by
  have h0 : Epi (quotientProjection E (s + 1)) := inferInstanceAs (Epi (cokernel.π _))
  have h1 : Epi ((restrictSheaf Habiro u E).map (quotientProjection E (s + 1))) := inferInstance
  have h2 : quotientProjection E (s + 1) ≫ quotientMap E s = quotientProjection E s :=
    cokernel.π_desc _ _ _
  have h3 : quotientProjection (u ⋙ E) (s + 1) ≫ quotientMap (u ⋙ E) s =
      quotientProjection (u ⋙ E) s := cokernel.π_desc _ _ _
  refine (cancel_epi ((restrictSheaf Habiro u E).map (quotientProjection E (s + 1)))).mp ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Functor.map_comp _ _ _).symm.trans (congrArg _ h2))).trans ?_)
  refine (quotientProjection_restrict E u s).trans (h3.symm.trans ?_)
  exact (congrArg (· ≫ _) (quotientProjection_restrict E u (s + 1)).symm).trans
    (Category.assoc _ _ _)

private theorem sw327_39_hatProjection_map (s : ℕ) :
    (restrictSheaf Habiro u E).map (hatProjection E s) ≫ quotientRestrict E u s =
      ((restrictSheaf Habiro u E).map (hatProjection E (s + 1)) ≫ quotientRestrict E u (s + 1)) ≫
        quotientMap (u ⋙ E) s := by
  have h1 : hatProjection E (s + 1) ≫ quotientMap E s = hatProjection E s := by
    have h2 := limit.w (Functor.ofOpSequence (X := fun s => quotientSheaf E s)
      (quotientMap E)) (homOfLE (s.le_add_right 1)).op
    rwa [Functor.ofOpSequence_map_homOfLE_succ] at h2
  rw [Category.assoc, ← sw327_39_quotientRestrict_map, ← Category.assoc, ← Functor.map_comp, h1]

/-- Paper: Complete §I.3.4.3, p. 98. The restriction of the completed structure sheaf from the site
of `E` to the site of `u ⋙ E`: the limit over `s` of the maps `quotientRestrict`. -/
@[expose] def hatRestrict :
    (restrictSheaf Habiro u E).obj (hatSheaf E) ⟶ hatSheaf (u ⋙ E) :=
  limit.lift (Functor.ofOpSequence (X := fun s => quotientSheaf (u ⋙ E) s) (quotientMap (u ⋙ E)))
    (Cone.mk _ (NatTrans.ofOpSequence
      (F := (Functor.const ℕᵒᵖ).obj ((restrictSheaf Habiro u E).obj (hatSheaf E)))
      (fun s => (restrictSheaf Habiro u E).map (hatProjection E s) ≫ quotientRestrict E u s)
      (fun s => by
        rw [Functor.const_obj_map, Functor.ofOpSequence_map_homOfLE_succ]
        exact (Category.id_comp _).trans (sw327_39_hatProjection_map E u s))))

/-- Characterization of `hatRestrict` by its components. -/
theorem hatRestrict_hatProjection (s : ℕ) : hatRestrict E u ≫ hatProjection (u ⋙ E) s =
    (restrictSheaf Habiro u E).map (hatProjection E s) ≫ quotientRestrict E u s :=
  limit.lift_π _ (op s)

/-- The restriction of `Ô` is compatible with the identity of the structure sheaf under `O → Ô`. -/
theorem toHat_hatRestrict :
    (restrictSheaf Habiro u E).map (toHat E) ≫ hatRestrict E u = toHat (u ⋙ E) := by
  refine limit.hom_ext fun s => ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (hatRestrict_hatProjection E u s.unop)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Functor.map_comp _ _ _).symm.trans
    (congrArg _ (toHat_hatProjection E s.unop)))).trans ?_)
  exact (quotientProjection_restrict E u s.unop).trans (toHat_hatProjection (u ⋙ E) s.unop).symm

end Completed

/-! ### The charts of `X` and of `Y` in one diagram -/

section Charts

/-- Paper: Complete §I.2.1.2, p. 56. The category of smooth affine schemes over `Y`. Its arrows are
in the direction of the ring maps. -/
@[expose] def AffineOver (Y : SmSch) : Type 1 := (CostructuredArrow smoothSpec Y)ᵒᵖ

/-- The category structure on `AffineOver Y`. -/
instance instCategoryAffineOver (Y : SmSch) : Category.{0} (AffineOver Y) :=
  inferInstanceAs (Category.{0} (CostructuredArrow smoothSpec Y)ᵒᵖ)

/-- The coordinate rings of the smooth affine schemes over `Y`. -/
@[expose] def overRings (Y : SmSch) : AffineOver Y ⥤ SmoothZ :=
  (CostructuredArrow.proj smoothSpec Y).leftOp

/-- The affine étale charts of `X`, as the small index category of `CrisQ X`. Arrows are in the
direction of the ring maps. -/
@[expose] def Chart (X : SmSch) : Type := SmallModel.{0} (X.obj.AffineEtaleᵒᵖ)

/-- The category structure on `Chart X`. -/
instance instCategoryChart (X : SmSch) : SmallCategory (Chart X) :=
  inferInstanceAs (SmallCategory (SmallModel.{0} (X.obj.AffineEtaleᵒᵖ)))

/-- The affine étale `X`-scheme of an index in `Chart X`. -/
@[expose] def chartScheme (X : SmSch) : Chart X ⥤ (X.obj.AffineEtale)ᵒᵖ :=
  (equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).inverse

variable {X Y : SmSch} (f : X ⟶ Y)

/-- An affine étale chart `U' → X` is a smooth affine scheme over `Y`, through `f : X ⟶ Y`. -/
@[expose] def chartOver : X.obj.AffineEtale ⥤ CostructuredArrow smoothSpec Y where
  obj U := CostructuredArrow.mk (Y := op ((Descent.chartRings X).obj (op U)))
    ((ObjectProperty.homMk U.hom : smoothSpec.obj (op ((Descent.chartRings X).obj (op U))) ⟶ X) ≫ f)
  map g := CostructuredArrow.homMk ((Descent.chartRings X).map g.op).op (by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) ?_)
    exact ObjectProperty.hom_ext _ (ChartSite.EtaleChart.affineEtale_w g))
  map_id U := CostructuredArrow.hom_ext _ _
    (congrArg Quiver.Hom.op ((Descent.chartRings X).map_id _))
  map_comp g h := CostructuredArrow.hom_ext _ _
    (congrArg Quiver.Hom.op ((Descent.chartRings X).map_comp _ _))

/-- The affine étale charts of `X` as smooth affine schemes over `Y`, through `f`. -/
@[expose] def chartsAlong : Chart X ⥤ AffineOver Y := chartScheme X ⋙ (chartOver f).op

/-- The coordinate rings of the charts of `X` do not depend on `f`: they are `etaleRings X`. -/
theorem chartsAlong_rings : chartsAlong f ⋙ overRings Y = etaleRings X := by rfl

/-- Paper: Complete §I.2.1.2, p. 56 ("we use pairs of affine charts `U' → X'`, `U → X` with a map
`U' → U` over `X`"), and §II.3.5.1, p. 186 ("we shall therefore enlarge the diagram of charts,
keeping the same polynomial substitutions"). The diagram of the affine étale charts of `Y` and of
`X`, for a morphism `f : X ⟶ Y`. An arrow from a chart `U → Y` to a chart `U' → X` is a map
`U' → U` over `Y`.

Deviation: the arrows are all maps over `Y`. So two charts of `X` may be related by a map which is
not over `X`, and a chart of `Y` which factors through a chart of `X` has an arrow from it. This
does not change the cohomology over the diagram, which is that of the charts of `Y`
(`targetRestriction_isIso`), and the substitutions on the generators are the printed ones. -/
@[expose] def JointChart : Type :=
  InducedCategory (AffineOver Y) (Sum.elim (chartsAlong (𝟙 Y)).obj (chartsAlong f).obj)

/-- The category structure on `JointChart f`. -/
instance instCategoryJointChart : SmallCategory (JointChart f) :=
  inferInstanceAs (SmallCategory (InducedCategory (AffineOver Y)
    (Sum.elim (chartsAlong (𝟙 Y)).obj (chartsAlong f).obj)))

/-- The coordinate rings of the charts in `JointChart f`. -/
@[expose] def jointRings : JointChart f ⥤ SmoothZ :=
  inducedFunctor (Sum.elim (chartsAlong (𝟙 Y)).obj (chartsAlong f).obj) ⋙ overRings Y

/-- The charts of `Y` in `JointChart f`. -/
@[expose] def targetCharts : Chart Y ⥤ JointChart f where
  obj c := (Sum.inl c : Chart Y ⊕ Chart X)
  map g := InducedCategory.homMk ((chartsAlong (𝟙 Y)).map g)
  map_id c := InducedCategory.hom_ext ((chartsAlong (𝟙 Y)).map_id c)
  map_comp g h := InducedCategory.hom_ext ((chartsAlong (𝟙 Y)).map_comp g h)

/-- The charts of `X` in `JointChart f`. -/
@[expose] def sourceCharts : Chart X ⥤ JointChart f where
  obj c := (Sum.inr c : Chart Y ⊕ Chart X)
  map g := InducedCategory.homMk ((chartsAlong f).map g)
  map_id c := InducedCategory.hom_ext ((chartsAlong f).map_id c)
  map_comp g h := InducedCategory.hom_ext ((chartsAlong f).map_comp g h)

/-- The rings of the charts of `Y` and of `X` in the joint diagram are those of the two sites. -/
theorem jointRings_charts : targetCharts f ⋙ jointRings f = etaleRings Y ∧
    sourceCharts f ⋙ jointRings f = etaleRings X := ⟨by rfl, by rfl⟩

variable {C C' : Type} [SmallCategory C] [SmallCategory C'] (φ : C' ⥤ C) (R : C ⥤ SmoothZ)

/-- Let `φ : C' ⥤ C` and let `R` be a diagram of smooth `ℤ`-algebras on `C`. A chart of `φ ⋙ R` with
a finite set of generators is a chart of `R` with the same generators. -/
@[expose] def labelReindex : Label (φ ⋙ R) ⥤ Label R where
  obj ℓ := ⟨φ.obj ℓ.chart, ℓ.generators⟩
  map g := ⟨φ.map g.base, g.labels⟩
  map_id _ := Arrow.ext (φ.map_id _)
  map_comp _ _ := Arrow.ext (φ.map_comp _ _)

/-- The functor of indices `((c, V), a, r) ↦ ((φ c, V), a, r)`. The algebras `B^a_{V,r}` at
corresponding indices agree. -/
@[expose] def towerReindex : (Label (φ ⋙ R) × SimplexCategory) × ℕ+ᵒᵈ ⥤
    (Label R × SimplexCategory) × ℕ+ᵒᵈ :=
  ((labelReindex φ R).prod (𝟭 _)).prod (𝟭 _)

/-- The diagrams of algebras `B^a_{V,r}` agree under `towerReindex`. -/
theorem towerReindex_chartAlgebras :
    towerReindex φ R ⋙ chartAlgebras R = chartAlgebras (φ ⋙ R) := by rfl

end Charts

/-! ### The pullback on the cohomology of the completed structure sheaf -/

section Pullback

open ChartSite

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The cohomology `RΓ(Ô)` of the completed structure
sheaf on the site of the étale charts of a diagram `E` of `ℋ`-algebras. -/
@[expose] def hatCohomology {I : Type} [SmallCategory I] (E : I ⥤ CommAlgCat.{0} Habiro) :
    DerivedCategory.Plus (ModuleCat.{0} Habiro) :=
  (derivedGlobalSections Habiro (EtaleChart.topology E)).obj
    (DerivedCategory.Plus.Q.obj (inDegreeZero (hatSheaf E)))

/-- The restriction on the cohomology of the completed structure sheaf from the site of `E` to the
site of `u ⋙ E`. -/
@[expose] def hatRestriction {I I' : Type} [SmallCategory I] [SmallCategory I'] (u : I' ⥤ I)
    (E : I ⥤ CommAlgCat.{0} Habiro) : hatCohomology E ⟶ hatCohomology (u ⋙ E) :=
  restrictCohomology u E (hatRestrict E u)

section Uncompleted

variable {I I' : Type} [SmallCategory I] [SmallCategory I'] (u : I' ⥤ I)
  (E : I ⥤ CommAlgCat.{0} Habiro)

/-- The map `RΓ(O) → RΓ(Ô)` induced by `O → Ô` on the site of the diagram `E`. -/
@[expose] def completionHat : siteCohomology E ⟶ hatCohomology E :=
  (derivedGlobalSections Habiro (EtaleChart.topology E)).map
    (DerivedCategory.Plus.Q.map (degreeZeroMap (toHat E)))

/-- The restriction on the cohomology of the structure sheaf from the site of `E` to the site of
`u ⋙ E`. -/
@[expose] def siteRestriction : siteCohomology E ⟶ siteCohomology (u ⋙ E) :=
  restrictCohomology u E (𝟙 (EtaleChart.structureSheaf (u ⋙ E)))

/-- Restriction along `u` commutes with the maps `RΓ(O) → RΓ(Ô)`. -/
theorem completionHat_restriction : completionHat E ≫ hatRestriction u E =
    siteRestriction u E ≫ completionHat (u ⋙ E) :=
  derivedValue_natural (sectionsRestriction (A := Habiro) u E) (toHat E) (toHat (u ⋙ E)) _ _
    ((toHat_hatRestrict E u).trans (Category.id_comp _).symm)

end Uncompleted

variable {X Y : SmSch} (f : X ⟶ Y)

section Labels

variable {C C' : Type} [SmallCategory C] [SmallCategory C'] (φ : C' ⥤ C) (R : C ⥤ SmoothZ)
  {R' : C' ⥤ SmoothZ} (hR : φ ⋙ R = R')

/-- The restriction on the cohomology of the completed structure sheaf from the site of the charts
`R` to the site of the charts `R' = φ ⋙ R`. -/
@[expose] def hatLabelRestriction :
    hatCohomology (chartAlgebras R) ⟶ hatCohomology (chartAlgebras R') :=
  hatRestriction (towerReindex φ R) (chartAlgebras R) ≫
    eqToHom (congrArg (fun E => hatCohomology E) (towerReindex_chartAlgebras φ R)) ≫
    eqToHom (congrArg (fun R' => hatCohomology (chartAlgebras R')) hR)

/-- The restriction on the cohomology of the structure sheaf from the site of the charts `R` to the
site of the charts `R' = φ ⋙ R`. -/
@[expose] def siteLabelRestriction :
    siteCohomology (chartAlgebras R) ⟶ siteCohomology (chartAlgebras R') :=
  siteRestriction (towerReindex φ R) (chartAlgebras R) ≫
    eqToHom (congrArg (fun E => siteCohomology E) (towerReindex_chartAlgebras φ R)) ≫
    eqToHom (congrArg (fun R' => siteCohomology (chartAlgebras R')) hR)

private theorem sw327_39_completionHat_cast {I : Type} [SmallCategory I]
    {E E' : I ⥤ CommAlgCat.{0} Habiro} (h : E = E') :
    completionHat E ≫ eqToHom (congrArg (fun E => hatCohomology E) h) =
      eqToHom (congrArg (fun E => siteCohomology E) h) ≫ completionHat E' := by
  subst h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Restriction of charts commutes with the maps `RΓ(O) → RΓ(Ô)`. -/
theorem completionHat_labelRestriction :
    completionHat (chartAlgebras R) ≫ hatLabelRestriction φ R hR =
      siteLabelRestriction φ R hR ≫ completionHat (chartAlgebras R') := by
  subst hR
  rw [hatLabelRestriction, siteLabelRestriction, eqToHom_refl, eqToHom_refl, Category.comp_id,
    Category.comp_id, ← Category.assoc, completionHat_restriction, Category.assoc,
    sw327_39_completionHat_cast (towerReindex_chartAlgebras φ R), Category.assoc]

end Labels

/-- For the charts of `X` this is `RΓ(Cris_q(X), Ô_{q,X})`. -/
theorem hatCohomology_diagram (X : SmSch) :
    hatCohomology (diagram X) = completedSiteCohomology X := by rfl

/-- For the charts of `X` the map `completionHat` is the map `completionMap X`. -/
theorem completionHat_diagram (X : SmSch) : completionHat (diagram X) = completionMap X :=
  congrArg (fun t => (derivedGlobalSections Habiro (topology X)).map
    (DerivedCategory.Plus.Q.map (degreeZeroMap (F' := completedSheaf X) t))) (toHat_diagram X)

/-- Paper: Complete §I.2.1.2, p. 56. The restriction from the site of both families of charts to
`RΓ(Cris_q(Y), Ô_{q,Y})`. -/
@[expose] def targetRestriction :
    hatCohomology (chartAlgebras (jointRings f)) ⟶ hatCohomology (diagram Y) :=
  hatLabelRestriction (targetCharts f) (jointRings f) (jointRings_charts f).1

/-- Paper: Complete §I.2.1.2, p. 56. The restriction from the site of both families of charts to
`RΓ(Cris_q(X), Ô_{q,X})`. -/
@[expose] def sourceRestriction :
    hatCohomology (chartAlgebras (jointRings f)) ⟶ hatCohomology (diagram X) :=
  hatLabelRestriction (sourceCharts f) (jointRings f) (jointRings_charts f).2

/-- The restriction from the site of both families of charts to `RΓ(Cris_q(Y), O_{q,Y})`. -/
@[expose] def targetRestrictionO :
    siteCohomology (chartAlgebras (jointRings f)) ⟶ cohomology Y :=
  siteLabelRestriction (targetCharts f) (jointRings f) (jointRings_charts f).1

/-- The restriction from the site of both families of charts to `RΓ(Cris_q(X), O_{q,X})`. -/
@[expose] def sourceRestrictionO :
    siteCohomology (chartAlgebras (jointRings f)) ⟶ cohomology X :=
  siteLabelRestriction (sourceCharts f) (jointRings f) (jointRings_charts f).2

end Pullback

/-! ### Pairs of charts and the pullback over ℋ -/

section Models

local notation "Cx" => CochainComplex (ModuleCat Habiro) ℤ
local notation "D" => DerivedCategory (ModuleCat Habiro)

variable {X Y : SmSch} (f : X ⟶ Y)

/-- Paper: Complete §I.2.1.2, p. 56. The category of pairs of affine étale charts `U' → X`, `U → Y`
with a map `u : U' → U` over `f : X ⟶ Y`. Arrows are in the direction of the ring maps. -/
@[expose] def ChartPairs : Type := Comma (chartsAlong (𝟙 Y)) (chartsAlong f)

/-- The category structure on `ChartPairs f`. -/
instance instCategoryChartPairs : SmallCategory (ChartPairs f) :=
  inferInstanceAs (SmallCategory (Comma (chartsAlong (𝟙 Y)) (chartsAlong f)))

/-- The chart `U → Y` of a pair. -/
@[expose] def pairTarget : ChartPairs f ⥤ (Y.obj.AffineEtale)ᵒᵖ :=
  Comma.fst (chartsAlong (𝟙 Y)) (chartsAlong f) ⋙ chartScheme Y

/-- The chart `U' → X` of a pair. -/
@[expose] def pairSource : ChartPairs f ⥤ (X.obj.AffineEtale)ᵒᵖ :=
  Comma.snd (chartsAlong (𝟙 Y)) (chartsAlong f) ⋙ chartScheme X

/-- The homomorphism `u^* : A_U → A_{U'}` of a pair `u : U' → U`. -/
@[expose] def pairRingMap :
    pairTarget f ⋙ Descent.chartRings Y ⟶ pairSource f ⋙ Descent.chartRings X :=
  Functor.whiskerRight (Comma.natTrans (chartsAlong (𝟙 Y)) (chartsAlong f)) (overRings Y)

/-- Paper: Complete §I.2.1.2, p. 56. The category `ChartPairs f` contains every printed pair: for
affine étale `U' → X` and `U → Y` and a map `u : U' → U` over `f` there is an object with charts
isomorphic to `U` and `U'` and with the ring map `u^*`. -/
theorem exists_chartPair (U' : X.obj.AffineEtale) (U : Y.obj.AffineEtale)
    (u : (Descent.chartRings Y).obj (op U) ⟶ (Descent.chartRings X).obj (op U'))
    (hu : Spec.map u.hom ≫ U.hom = U'.hom ≫ f.hom) :
    ∃ (p : ChartPairs f) (a : (pairTarget f).obj p ≅ op U) (b : (pairSource f).obj p ≅ op U'),
      (pairRingMap f).app p ≫ (Descent.chartRings X).map b.hom =
        (Descent.chartRings Y).map a.hom ≫ u := by
  let a := (equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).unitIso.symm.app (op U)
  let b := (equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).unitIso.symm.app (op U')
  let v : (chartOver f).obj U' ⟶ (chartOver (𝟙 Y)).obj U := CostructuredArrow.homMk u.op (by
    refine ObjectProperty.hom_ext _ ?_
    exact (congrArg (Spec.map u.hom ≫ ·) (Category.comp_id U.hom)).trans hu)
  let p : ChartPairs f :=
    { left := (equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).functor.obj (op U)
      right := (equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).functor.obj (op U')
      hom := (chartOver (𝟙 Y)).op.map a.hom ≫ v.op ≫ (chartOver f).op.map b.inv }
  refine ⟨p, a, b, ?_⟩
  have h1 : (pairRingMap f).app p = (Descent.chartRings Y).map a.hom ≫ u ≫
      (Descent.chartRings X).map b.inv := by rfl
  have h2 : (Descent.chartRings X).map b.inv ≫ (Descent.chartRings X).map b.hom = 𝟙 _ :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg _ b.inv_hom_id).trans
      (CategoryTheory.Functor.map_id _ _))
  refine (congrArg (· ≫ _) h1).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  exact (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) h2).trans (Category.comp_id u))

/-- Paper: Complete (I.1.6.1.2), p. 42, and §I.2.1.2, p. 56. The maps
`C_ℋ(u^*) : C_ℋ(A_U) → C_ℋ(A_{U'})` of the affine rule for the pairs `u : U' → U`. They are induced
by the substitutions `X_v ↦ X_{u^*v}`. -/
@[expose] def pairRule : pairTarget f ⋙ chartRule Y ⟶ pairSource f ⋙ chartRule X :=
  Functor.whiskerRight (pairRingMap f) habiroCohomologyComplex

/-- Paper: Complete §I.2.3.1, p. 63, with Theorem I.3.2.1.4 (proof), p. 85 ("the pullbacks for
arbitrary morphisms come from those over `ℋ`"). Models of the étale hypersheaves `C_ℋ^ét` associated
to the affine rules `U ↦ C_ℋ(A_U)` of all smooth schemes, with their pullbacks: for `f : X ⟶ Y` the
field `pull f` extends the maps `C_ℋ(u^*)` of the affine rule, for all pairs `u : U' → U` of charts
over `f`, to the étale models. -/
structure HabiroModel where
  model (X : SmSch) : HyperModel (Scheme.AffineEtale.topology X.obj) (chartRule X)
  pull {X Y : SmSch} (f : X ⟶ Y) : pairTarget f ⋙ (model Y).val ⟶ pairSource f ⋙ (model X).val
  unit_pull {X Y : SmSch} (f : X ⟶ Y) : Functor.whiskerLeft (pairTarget f) (model Y).unit ≫ pull f =
    pairRule f ≫ Functor.whiskerLeft (pairSource f) (model X).unit

/-- The morphism of schemes underlying a map in a pair of affine charts. -/
@[expose] def pairArrow (p : ChartPairs f) :
    Spec ((pairSource f).obj p).unop.left.unop ⟶
      Spec ((pairTarget f).obj p).unop.left.unop :=
  Spec.map ((pairRingMap f).app p).hom

/-- The arrow of a pair of charts lies over the given map of schemes. -/
theorem pairArrow_over (p : ChartPairs f) :
    pairArrow f p ≫ ((pairTarget f).obj p).unop.hom =
      ((pairSource f).obj p).unop.hom ≫ f.hom := by
  have h := CostructuredArrow.w (show
    (chartOver f).obj ((pairSource f).obj p).unop ⟶
      (chartOver (𝟙 Y)).obj ((pairTarget f).obj p).unop from
    (show Comma (chartsAlong (𝟙 Y)) (chartsAlong f) from p).hom.unop)
  have h' : pairArrow f p ≫ (((pairTarget f).obj p).unop.hom ≫ 𝟙 Y.obj) =
      ((pairSource f).obj p).unop.hom ≫ f.hom := congrArg (fun k => k.hom) h
  exact (congrArg (pairArrow f p ≫ ·) (Category.comp_id _).symm).trans h'

section

/-- Locally around a given point a map of schemes factors through affine opens. -/
theorem affine_factor {S T : Scheme.{0}} (a : S ⟶ T) (x : S) :
    ∃ (R A : CommRingCat.{0}) (b : Spec R ⟶ S) (c : Spec A ⟶ T) (d : Spec R ⟶ Spec A),
      IsOpenImmersion b ∧ IsOpenImmersion c ∧ x ∈ Set.range b ∧ d ≫ c = b ≫ a := by
  obtain ⟨A, c, hc, hcx, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show a x ∈ (⊤ : T.Opens) from trivial)
  let U : S.Opens := a ⁻¹ᵁ c.opensRange
  have hx : x ∈ U := hcx
  obtain ⟨R, b, hb, hbx, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
  have h : Set.range (b ≫ a) ⊆ Set.range c := by
    rintro _ ⟨z, rfl⟩
    exact hsub ⟨z, rfl⟩
  exact ⟨R, A, b, c, IsOpenImmersion.lift c (b ≫ a) h, hb, hc, hbx,
    IsOpenImmersion.lift_fac _ _ _⟩

private theorem psn1967_cover_of_points {S : Scheme.{0}} {U : S.AffineEtale} (s : Sieve U)
    (h : ∀ x : Spec U.left.unop, ∃ (V : S.AffineEtale) (g : V ⟶ U),
      s g ∧ x ∈ Set.range (Spec.map g.left.unop)) :
    s ∈ Scheme.AffineEtale.topology S U := by
  classical
  choose V g hg hx using h
  rw [Scheme.AffineEtale.topology, Functor.mem_inducedTopology_iff_of_isCoverDense]
  refine S.smallEtaleTopology.superset_covering (S := Sieve.ofArrows
    (fun x => (Scheme.AffineEtale.Spec S).obj (V x))
    (fun x => (Scheme.AffineEtale.Spec S).map (g x))) ?_ ?_
  · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun x => Sieve.image_mem_functorPushforward _ _ (hg x)
  · refine (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr (Set.eq_univ_of_forall fun x => ?_)
    exact Set.mem_iUnion.mpr ⟨x, hx x⟩

private def psn1967_affine_hom {S : Scheme.{0}} {U V : S.AffineEtale}
    (a : Spec U.left.unop ⟶ Spec V.left.unop) (ha : a ≫ V.hom = U.hom) : U ⟶ V :=
  MorphismProperty.CostructuredArrow.homMk (Spec.preimage a).op trivial
    ((congrArg (· ≫ V.hom) (Spec.map_preimage a)).trans ha)

private theorem psn1967_affine_hom_map {S : Scheme.{0}} {U V : S.AffineEtale}
    (a : Spec U.left.unop ⟶ Spec V.left.unop) (ha : a ≫ V.hom = U.hom) :
    Spec.map (psn1967_affine_hom a ha).left.unop = a :=
  Spec.map_preimage a

private def psn1967_pair_source : (ChartPairs f)ᵒᵖ ⥤ X.obj.AffineEtale :=
  (pairSource f).leftOp

private def psn1967_chart_preimage (S : SmSch) {i j : Chart S}
    (g : (chartScheme S).obj i ⟶ (chartScheme S).obj j) : i ⟶ j :=
  (equivSmallModel.{0} (S.obj.AffineEtaleᵒᵖ)).inverse.preimage g

private theorem psn1967_chart_preimage_map (S : SmSch) {i j : Chart S}
    (g : (chartScheme S).obj i ⟶ (chartScheme S).obj j) :
    (chartScheme S).map (psn1967_chart_preimage S g) = g :=
  (equivSmallModel.{0} (S.obj.AffineEtaleᵒᵖ)).inverse.map_preimage g

private def psn1967_pairLift {p q : ChartPairs f}
    (k : ((pairTarget f).obj q).unop ⟶ ((pairTarget f).obj p).unop)
    (g : ((pairSource f).obj q).unop ⟶ ((pairSource f).obj p).unop)
    (h : Spec.map g.left.unop ≫ pairArrow f p =
      pairArrow f q ≫ Spec.map k.left.unop) : p ⟶ q := by
  refine { left := psn1967_chart_preimage Y k.op, right := psn1967_chart_preimage X g.op, w := ?_ }
  have hk := psn1967_chart_preimage_map Y k.op
  have hg := psn1967_chart_preimage_map X g.op
  let O := overRings Y
  have h' : (Descent.chartRings Y).map k.op ≫ (pairRingMap f).app q =
      (pairRingMap f).app p ≫ (Descent.chartRings X).map g.op := by
    apply ObjectProperty.hom_ext
    apply Spec.map_injective
    exact (Spec.map_comp _ _).trans (h.symm.trans (Spec.map_comp _ _).symm)
  have hL : O.map ((chartsAlong (𝟙 Y)).map (psn1967_chart_preimage Y k.op)) =
      (Descent.chartRings Y).map k.op :=
    congrArg (Descent.chartRings Y).map hk
  have hR : O.map ((chartsAlong f).map (psn1967_chart_preimage X g.op)) =
      (Descent.chartRings X).map g.op :=
    congrArg (Descent.chartRings X).map hg
  suffices hh : O.map ((chartsAlong (𝟙 Y)).map (psn1967_chart_preimage Y k.op) ≫ q.hom) =
      O.map (p.hom ≫ (chartsAlong f).map (psn1967_chart_preimage X g.op)) by
    apply Quiver.Hom.unop_inj
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    exact hh
  rw [Functor.map_comp, Functor.map_comp, hL, hR]
  exact h'

private theorem psn1967_pairLift_map {p q : ChartPairs f}
    (k : ((pairTarget f).obj q).unop ⟶ ((pairTarget f).obj p).unop)
    (g : ((pairSource f).obj q).unop ⟶ ((pairSource f).obj p).unop)
    (h : Spec.map g.left.unop ≫ pairArrow f p =
      pairArrow f q ≫ Spec.map k.left.unop) :
    (psn1967_pair_source f).map (psn1967_pairLift f k g h).op = g :=
  congrArg Quiver.Hom.unop (psn1967_chart_preimage_map X g.op)

private theorem psn1967_lift_pair_maps {V : X.obj.AffineEtale} {W : Y.obj.AffineEtale}
    (d : Spec V.left.unop ⟶ Spec W.left.unop)
    (hd : d ≫ W.hom = V.hom ≫ f.hom) :
    ∃ (r : ChartPairs f) (eV : ((pairSource f).obj r).unop ≅ V)
      (eW : ((pairTarget f).obj r).unop ≅ W),
      pairArrow f r ≫ Spec.map eW.hom.left.unop = Spec.map eV.hom.left.unop ≫ d := by
  let u : (Descent.chartRings Y).obj (op W) ⟶ (Descent.chartRings X).obj (op V) :=
    ObjectProperty.homMk (Spec.preimage d)
  obtain ⟨r, a, b, hr⟩ := exists_chartPair f V W u
    ((congrArg (· ≫ W.hom) (Spec.map_preimage d)).trans hd)
  let eV := b.symm.unop
  let eW := a.symm.unop
  refine ⟨r, eV, eW, ?_⟩
  have he : Spec.map b.hom.unop.left.unop ≫ pairArrow f r =
      d ≫ Spec.map a.hom.unop.left.unop :=
    (Spec.map_comp _ _).symm.trans ((congrArg (fun k => Spec.map k.hom) hr).trans
      ((Spec.map_comp _ _).trans (congrArg (· ≫ _) (Spec.map_preimage d))))
  have ha : Spec.map a.hom.unop.left.unop ≫ Spec.map eW.hom.left.unop = 𝟙 _ :=
    (Spec.map_comp _ _).symm.trans
      ((congrArg (fun k => Spec.map k.unop.left.unop) a.inv_hom_id).trans (Spec.map_id _))
  have hb : Spec.map eV.hom.left.unop ≫ Spec.map b.hom.unop.left.unop = 𝟙 _ :=
    (Spec.map_comp _ _).symm.trans
      ((congrArg (fun k => Spec.map k.unop.left.unop) b.hom_inv_id).trans (Spec.map_id _))
  calc
    _ = Spec.map eV.hom.left.unop ≫
        (Spec.map b.hom.unop.left.unop ≫ pairArrow f r) ≫
          Spec.map eW.hom.left.unop := by rw [← Category.assoc, ← Category.assoc, hb, Category.id_comp]
    _ = _ := by rw [he, Category.assoc d, ha, Category.comp_id]

-- Work on schemes first, so both projections have the same base by construction.
/-- Two maps to étale charts admit a common affine refinement locally on the source. -/
theorem joint_factor {S T U U' : Scheme.{0}} (s : S ⟶ T)
    (u : U ⟶ T) (v : U' ⟶ T) [Etale u] [Etale v] (a : S ⟶ U) (a' : S ⟶ U')
    (ha : a ≫ u = s) (ha' : a' ≫ v = s) (x : S) :
    ∃ (R A : CommRingCat.{0}) (b : Spec R ⟶ S) (c : Spec A ⟶ T) (d : Spec R ⟶ Spec A)
      (k : Spec A ⟶ U) (l : Spec A ⟶ U'), IsOpenImmersion b ∧ Etale c ∧ x ∈ Set.range b ∧
      d ≫ c = b ≫ s ∧ k ≫ u = c ∧ l ≫ v = c ∧ b ≫ a = d ≫ k ∧ b ≫ a' = d ≫ l := by
  let m := pullback.lift a a' (ha.trans ha'.symm)
  obtain ⟨R, A, b, z, d, hb, hz, hx, hd⟩ := affine_factor m x
  let k := z ≫ pullback.fst u v
  let l := z ≫ pullback.snd u v
  have h₁ : b ≫ a = d ≫ k :=
    (congrArg (b ≫ ·) (pullback.lift_fst a a' (ha.trans ha'.symm)).symm).trans
      ((Category.assoc b m _).symm.trans ((congrArg (· ≫ _) hd.symm).trans (Category.assoc d z _)))
  have h₂ : b ≫ a' = d ≫ l :=
    (congrArg (b ≫ ·) (pullback.lift_snd a a' (ha.trans ha'.symm)).symm).trans
      ((Category.assoc b m _).symm.trans ((congrArg (· ≫ _) hd.symm).trans (Category.assoc d z _)))
  refine ⟨R, A, b, k ≫ u, d, k, l, hb, inferInstance, hx, ?_, rfl, ?_, h₁, h₂⟩
  · rw [← Category.assoc, ← h₁, Category.assoc, ha]
  · exact (Category.assoc z _ _).trans ((congrArg (z ≫ ·) pullback.condition.symm).trans
      (Category.assoc z _ _).symm)

private theorem psn1967_coverDense : (psn1967_pair_source f).IsCoverDense
    (Scheme.AffineEtale.topology X.obj) := by
  constructor
  intro U
  apply psn1967_cover_of_points
  intro x
  obtain ⟨R, A, b, c, d, hb, hc, hx, hd⟩ := affine_factor (U.hom ≫ f.hom) x
  have : Etale U.hom := U.prop
  let V : X.obj.AffineEtale := .mk (b ≫ U.hom)
  let W : Y.obj.AffineEtale := .mk c
  obtain ⟨r, e, -, -⟩ := psn1967_lift_pair_maps f (V := V) (W := W) d
    (hd.trans (Category.assoc b U.hom f.hom).symm)
  let g : V ⟶ U := psn1967_affine_hom b rfl
  refine ⟨V, g, ⟨⟨op r, e.inv, e.hom ≫ g, e.inv_hom_id_assoc g⟩⟩, ?_⟩
  exact (congrArg (fun t : Spec R ⟶ Spec U.left.unop => x ∈ Set.range t)
    (psn1967_affine_hom_map (U := V) (V := U) b rfl)).mpr hx

private theorem psn1967_lift_refinement {p : ChartPairs f} {V : X.obj.AffineEtale}
    {W : Y.obj.AffineEtale} {r : ChartPairs f}
    (eV : ((pairSource f).obj r).unop ≅ V) (eW : ((pairTarget f).obj r).unop ≅ W)
    (d : Spec V.left.unop ⟶ Spec W.left.unop)
    (hcomp : pairArrow f r ≫ Spec.map eW.hom.left.unop = Spec.map eV.hom.left.unop ≫ d)
    (g : V ⟶ ((pairSource f).obj p).unop) (k : W ⟶ ((pairTarget f).obj p).unop)
    (h : Spec.map g.left.unop ≫ pairArrow f p = d ≫ Spec.map k.left.unop) :
    ∃ i : p ⟶ r, (psn1967_pair_source f).map i.op = eV.hom ≫ g := by
  have he : Spec.map (eV.hom ≫ g).left.unop ≫ pairArrow f p =
      pairArrow f r ≫ Spec.map (eW.hom ≫ k).left.unop :=
    (congrArg (· ≫ pairArrow f p) (Spec.map_comp g.left.unop eV.hom.left.unop)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcomp.symm).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            (Spec.map_comp k.left.unop eW.hom.left.unop).symm))))))
  exact ⟨_, psn1967_pairLift_map f (p := p) (q := r) (eW.hom ≫ k) (eV.hom ≫ g) he⟩

private theorem psn1967_locallyFull : (psn1967_pair_source f).IsLocallyFull
    (Scheme.AffineEtale.topology X.obj) := by
  constructor
  intro p q a
  apply psn1967_cover_of_points
  intro x
  let S := ((pairSource f).obj p.unop).unop
  let U := ((pairTarget f).obj p.unop).unop
  let U' := ((pairTarget f).obj q.unop).unop
  have : Etale S.hom := S.prop
  have : Etale U.hom := U.prop
  have : Etale U'.hom := U'.prop
  have ha : (Spec.map a.left.unop ≫ pairArrow f q.unop) ≫ U'.hom = S.hom ≫ f.hom :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pairArrow_over f q.unop)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ f.hom) (ChartSite.EtaleChart.affineEtale_w a))))
  obtain ⟨R, A, b, c, d, k, l, hb, hc, hx, hd, hk, hl, h₁, h₂⟩ :=
    joint_factor (S.hom ≫ f.hom) U.hom U'.hom _ _ (pairArrow_over f p.unop) ha x
  let V : X.obj.AffineEtale := .mk (b ≫ S.hom)
  let W : Y.obj.AffineEtale := .mk c
  obtain ⟨r, eV, eW, he⟩ := psn1967_lift_pair_maps f (V := V) (W := W) d
    (hd.trans (Category.assoc b S.hom f.hom).symm)
  let g : V ⟶ S := psn1967_affine_hom b rfl
  have hg : Spec.map g.left.unop = b := psn1967_affine_hom_map (U := V) (V := S) b rfl
  obtain ⟨i, hi⟩ := psn1967_lift_refinement f (p := p.unop) (r := r) eV eW d he g
    (psn1967_affine_hom k hk) ((congrArg (· ≫ _) hg).trans (h₁.trans
      (congrArg (d ≫ ·) (psn1967_affine_hom_map (U := W) (V := U) k hk).symm)))
  obtain ⟨j, hj⟩ := psn1967_lift_refinement f (p := q.unop) (r := r) eV eW d he (g ≫ a)
    (psn1967_affine_hom l hl) ((congrArg (· ≫ _) (Spec.map_comp a.left.unop g.left.unop)).trans
      ((Category.assoc _ _ _).trans ((congrArg (· ≫ _) hg).trans (h₂.trans
        (congrArg (d ≫ ·) (psn1967_affine_hom_map (U := W) (V := U') l hl).symm)))))
  let F := psn1967_pair_source f
  have hj' : F.map j.op = F.map i.op ≫ a :=
    hj.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) hi.symm))
  refine ⟨V, g, ?_, (congrArg (fun t : Spec R ⟶ Spec S.left.unop => x ∈ Set.range t) hg).mpr hx⟩
  have hh : eV.inv ≫ F.map i.op = g := (congrArg (eV.inv ≫ ·) hi).trans (eV.inv_hom_id_assoc g)
  exact ⟨op r, i.op, eV.inv, ⟨j.op, hj'⟩, hh.symm⟩

private theorem psn1967_coverDense_limit {C B E : Type*}
    [Category* C] [Category* B] [Category* E] (J : GrothendieckTopology B)
    (u : C ⥤ B) [u.IsCoverDense J] [u.IsLocallyFull J]
    (P : Bᵒᵖ ⥤ E) (hP : Presheaf.IsSheaf J P) [HasLimit P] [HasLimit (u.op ⋙ P)] :
    IsIso (limit.pre P u.op) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := (limit.isLimit P).homEquiv (W := T)
  let d := (limit.isLimit (u.op ⋙ P)).homEquiv (W := T)
  apply (Function.Bijective.of_comp_iff' d.bijective _).mp
  have he : d ∘ (fun x : T ⟶ limit P => x ≫ limit.pre P u.op) =
      (fun t : (Functor.const _).obj T ⟶ P => Functor.whiskerLeft u.op t) ∘ e := by
    funext x
    refine NatTrans.ext (funext fun j => ?_)
    exact (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (limit.pre_π P u.op j))
  rw [he]
  exact (Functor.whiskerLeft_obj_map_bijective_of_isCoverDense J u
    ((Functor.const _).obj T) P hP).comp e.bijective

end

/-- Restriction to pairs computes the sections of any sheaf of complexes on the source. -/
theorem pairSource_limit_isIso (A : X.obj.AffineEtaleᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (hA : Presheaf.IsSheaf (Scheme.AffineEtale.topology X.obj) A) :
    IsIso (limit.pre A (pairSource f)) := by
  have := psn1967_coverDense f
  have := psn1967_locallyFull f
  let w := unopUnop (ChartPairs f)
  have hw : IsIso (limit.pre (pairSource f ⋙ A) w) := Functor.Initial.limit_pre_isIso w
  have htot : IsIso (limit.pre A (pairSource f) ≫ limit.pre (pairSource f ⋙ A) w) :=
    (congrArg IsIso (limit.pre_pre A (pairSource f) w)).mpr
      (psn1967_coverDense_limit _ (psn1967_pair_source f) A hA)
  have hpre : IsIso (limit.pre A (pairSource f)) :=
    IsIso.of_isIso_comp_right _ (limit.pre (pairSource f ⋙ A) w)
  exact hpre

/-- A sheaf on the affine étale charts of `X` has the same sections over all charts as over the
charts `U'` with a map `U' → U` over `Y` to a chart of `Y`. These charts form a covering of `X`. -/
theorem pairSections_isIso (M : HyperModel (Scheme.AffineEtale.topology X.obj) (chartRule X)) :
    IsIso (limit.pre M.val (pairSource f)) := by
  have := psn1967_coverDense f
  have := psn1967_locallyFull f
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro n
  let E := HomologicalComplex.eval (ModuleCat Habiro) (ComplexShape.up ℤ) n
  let P := M.val ⋙ E
  -- The geometric functor has opposite indexed by the double opposite of ChartPairs.
  let w := unopUnop (ChartPairs f)
  have hw : IsIso (limit.pre (pairSource f ⋙ P) w) := Functor.Initial.limit_pre_isIso w
  have htot : IsIso (limit.pre P (pairSource f) ≫ limit.pre (pairSource f ⋙ P) w) :=
    (congrArg IsIso (limit.pre_pre P (pairSource f) w)).mpr
      (psn1967_coverDense_limit _ (psn1967_pair_source f) P (M.isSheaf n))
  have hpre : IsIso (limit.pre P (pairSource f)) :=
    IsIso.of_isIso_comp_right _ (limit.pre (pairSource f ⋙ P) w)
  have h : IsIso (E.map (limit.pre M.val (pairSource f)) ≫ limit.post (pairSource f ⋙ M.val) E) :=
    (congrArg IsIso (limit.pre_post (pairSource f) M.val E)).mpr
      (IsIso.comp_isIso' (by infer_instance) hpre)
  exact IsIso.of_isIso_comp_right (E.map (limit.pre M.val (pairSource f)))
    (limit.post (pairSource f ⋙ M.val) E)

namespace HabiroModel

variable (M : HabiroModel)

/-- Paper: Complete §I.2.3.1, p. 63, equation (I.2.3.1.3). The object `C_ℋ^ét(X)` of `D(ℋ)`. -/
@[expose] def sections (X : SmSch) : D := (M.model X).sections

/-- The pullback `f^* : C_ℋ^ét(Y) → C_ℋ^ét(X)` on complexes of global sections. A section `s` over
`Y` is sent to the section with value `u^*(s|_U)` at each chart `U'` of `X` with a map `u : U' → U`
over `f` to a chart of `Y`. -/
@[expose] def pullbackComplex : limit (M.model Y).val ⟶ limit (M.model X).val :=
  limit.pre (M.model Y).val (pairTarget f) ≫ limMap (M.pull f) ≫
    @inv _ _ _ _ (limit.pre (M.model X).val (pairSource f)) (pairSections_isIso f (M.model X))

/-- Characterization of `pullbackComplex` by its values at all pairs of charts over `f`. -/
theorem pullbackComplex_π (p : ChartPairs f) :
    M.pullbackComplex f ≫ limit.π (M.model X).val ((pairSource f).obj p) =
      limit.π (M.model Y).val ((pairTarget f).obj p) ≫ (M.pull f).app p := by
  have := pairSections_isIso f (M.model X)
  have h1 : inv (limit.pre (M.model X).val (pairSource f)) ≫
      limit.π (M.model X).val ((pairSource f).obj p) = limit.π (pairSource f ⋙ (M.model X).val) p :=
    (IsIso.inv_comp_eq _).mpr (limit.pre_π _ _ _).symm
  simp only [pullbackComplex, Category.assoc, h1, limMap_π, limit.pre_π_assoc]

/-- The value of the pullback at a pair `u : U' → U` extends the map `C_ℋ(u^*)`. -/
theorem unit_pull_app (p : ChartPairs f) :
    (M.model Y).unit.app ((pairTarget f).obj p) ≫ (M.pull f).app p =
      habiroCohomologyComplex.map ((pairRingMap f).app p) ≫
        (M.model X).unit.app ((pairSource f).obj p) :=
  congrArg (fun t => t.app p) (M.unit_pull f)

/-- Paper: Complete Theorem I.3.2.1.4 (proof), p. 85, and Proposition I.3.4.3.1, p. 98. The pullback
`f^* : C_ℋ^ét(Y) → C_ℋ^ét(X)` over `ℋ` of a morphism `f : X ⟶ Y` of smooth schemes, in `D(ℋ)`. -/
@[expose] def pullback : M.sections Y ⟶ M.sections X := DerivedCategory.Q.map (M.pullbackComplex f)

end HabiroModel

end Models

/-! ### The value at a chart with chosen generators -/

section Stage

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R)

/-- The index `(V, a, r)` of the site with `r = n + 1`, for a chart with generators `ℓ`. -/
@[expose] def towerAt (a : SimplexCategory) (n : ℕ) : Index R := ⟨⟨ℓ, n.succPNat⟩, a⟩

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The cosimplicial `ℋ`-module `𝒟_ℋ(P_V(•), J_V(•))`
of the single generating set of `ℓ`. -/
@[expose] def labelNerve : CosimplicialObject (ModuleCat.{0} Habiro) :=
  (stages habiroData (R.obj ℓ.chart)).obj ℓ.generators ⋙
    forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ _ (ModuleCat.{0} Habiro)

/-- The residue map `B/G_{n+1} → B/H_n`. The first ring is the one on the site, and the second one
occurs in the factorial completion `𝒟_ℋ = lim_n B/H_n` of equation (I.1.4.2.1). -/
@[expose] def levelResidue (a : SimplexCategory) (n : ℕ) : (towerAt R ℓ a n).ring →+*
    (towerAt R ℓ a n).presentation.toAmbient.Bf (towerAt R ℓ a n).presentation.J ⧸
      (towerAt R ℓ a n).presentation.fractional.H n :=
  Ideal.Quotient.factor (((towerAt R ℓ a n).presentation.fractional.G_le_H (n + 1)).trans
    ((towerAt R ℓ a n).presentation.fractional.HSystem.anti n.le_succ))

/-- The component in `B^a_{V,n+1}` of an element of `lim_r B^a_{V,r}`. -/
@[expose] def levelCoordinate (a : SimplexCategory) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) : (towerAt R ℓ a n).ring :=
  limit.π ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a))
    (OrderDual.toDual n.succPNat) x

private theorem sw327_39_levelCoordinate_succ (a : SimplexCategory) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    (Index.ringMap (X := towerAt R ℓ a n) (Y := towerAt R ℓ a (n + 1))
      ⟨⟨𝟙 ℓ, Nat.succPNat_le_succPNat.mpr n.le_succ⟩, 𝟙 a⟩).hom (levelCoordinate R ℓ a (n + 1) x) =
      levelCoordinate R ℓ a n x := by
  let F := (Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a)
  exact ConcreteCategory.congr_hom (limit.w F
    (homOfLE (Nat.succPNat_le_succPNat.mpr n.le_succ) :
      OrderDual.toDual (n + 1).succPNat ⟶ OrderDual.toDual n.succPNat)) x

private theorem sw327_39_levelCoordinate_smul (a : SimplexCategory) (n : ℕ) (c : Habiro)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    levelCoordinate R ℓ a n (c • x) = (towerAt R ℓ a n).scalar c * levelCoordinate R ℓ a n x := by
  refine (map_smul (limit.π ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj
    (ℓ, a)) (OrderDual.toDual n.succPNat)).hom c x).trans ?_
  exact Algebra.smul_def (A := (towerAt R ℓ a n).algebra) c _

private theorem sw327_39_levelResidue_scalar (a : SimplexCategory) (n : ℕ) (c : Habiro) :
    levelResidue R ℓ a n ((towerAt R ℓ a n).scalar c) =
      (algebraMap Habiro (towerAt R ℓ a n).presentation.habiroEnvelope c).val n := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (proj (n + 1) c)
  have h1 : (towerAt R ℓ a n).scalar c = (towerAt R ℓ a n).scalarS s :=
    (towerAt R ℓ a n).scalar_of_proj hs.symm
  have h2 : c.val n = Ideal.Quotient.mk (habiroSystem.level n) s :=
    (proj_apply n c).symm.trans ((proj_compat c n.le_succ).symm.trans
      ((congrArg (Ideal.Quotient.factor (habiroSystem.anti n.le_succ)) hs.symm).trans
        (Ideal.Quotient.factor_mk _ _)))
  refine (congrArg (levelResidue R ℓ a n) h1).trans ?_
  exact (congrArg (Ideal.quotientMap _ _ _) h2).symm

/-- The map `lim_r B/G_r → lim_n B/H_n` on elements: the component in `B/H_n` is the residue of the
component in `B/G_{n+1}`. -/
@[expose] def stageValue (a : SimplexCategory)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.HSystem.limit :=
  ⟨fun n => levelResidue R ℓ a n (levelCoordinate R ℓ a n x),
    TauCeti.mem_ringTowerLimit.mpr fun n => by
      obtain ⟨y, hy⟩ := Index.res_surjective _ (levelCoordinate R ℓ a (n + 1) x)
      have h1 := (sw327_39_levelCoordinate_succ R ℓ a n x).symm.trans ((congrArg (Index.ringMap
        (X := towerAt R ℓ a n) (Y := towerAt R ℓ a (n + 1)) ⟨⟨𝟙 ℓ, _⟩, 𝟙 a⟩).hom hy.symm).trans
          (Index.ringMap_precision ℓ a (Nat.succPNat_le_succPNat.mpr n.le_succ) y))
      exact (congrArg (((stage (R.obj ℓ.chart) ℓ.generators).blocks
        a.len).fractional.HSystem.step n) (congrArg (levelResidue R ℓ a (n + 1))
        hy.symm)).trans (congrArg (levelResidue R ℓ a n) h1).symm⟩

/-- The `ℋ`-linear map `lim_r B^a_{V,r} → 𝒟_ℋ(P_V(a), J_V(a))` given by `stageValue`. -/
@[expose] def stageComponent (a : SimplexCategory) :
    ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a ⟶ (labelNerve R ℓ).obj a :=
  ModuleCat.ofHom
    { toFun := stageValue R ℓ a
      map_add' := fun x y => Subtype.ext (funext fun n =>
        (congrArg (levelResidue R ℓ a n) (map_add _ x y)).trans (map_add _ _ _))
      map_smul' := fun c x => by
        refine Eq.trans (Subtype.ext (funext fun n => ?_))
          (Algebra.smul_def (A := (towerAt R ℓ a 0).presentation.habiroEnvelope) c
            (stageValue R ℓ a x)).symm
        refine (congrArg (levelResidue R ℓ a n) (sw327_39_levelCoordinate_smul R ℓ a n c x)).trans
          ((map_mul _ _ _).trans ?_)
        exact congrArg (· * levelResidue R ℓ a n (levelCoordinate R ℓ a n x))
          (sw327_39_levelResidue_scalar R ℓ a n c) }

private theorem sw327_39_labelMap_id (c : C) (V : generatingSets (R.obj c).obj)
    (h : ∀ x ∈ V.val, (R.map (𝟙 c)).hom.hom x ∈ V.val) (i : Fin V.val.card) :
    labelMap (R.map (𝟙 c)) V V h i = i := by
  have hx : (⟨(R.map (𝟙 c)).hom.hom (V.val.equivFin.symm i).val, h _ (V.val.equivFin.symm i).2⟩ :
      V.val) = V.val.equivFin.symm i := by
    refine Subtype.ext ?_
    change (R.map (𝟙 c)).hom.hom (V.val.equivFin.symm i).val = _
    rw [R.map_id]
    rfl
  exact (congrArg V.val.equivFin hx).trans (V.val.equivFin.apply_symm_apply i)

/-- A map of toric presentations is determined by its underlying ring homomorphism. -/
theorem presentationMap_ext {n m : ℕ} {T T' : Type} [CommRing T]
    [Algebra (Polynomial ℤ) T] [CommRing T'] [Algebra (Polynomial ℤ) T'] {D : ToricPresentation n T}
    {E : ToricPresentation m T'} {g g' : PresentationMap D.toAmbient D.J E.toAmbient E.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private def sw327_39_towerDegree {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ) :
    towerAt R ℓ b n ⟶ towerAt R ℓ a n := ⟨𝟙 _, θ⟩

private theorem sw327_39_towerDegree_spec {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ)
    (y : (towerAt R ℓ a n).presentation.toAmbient.Bf (towerAt R ℓ a n).presentation.J) :
    (Index.ringMap (sw327_39_towerDegree R ℓ θ n)).hom ((towerAt R ℓ a n).res y) =
      (towerAt R ℓ b n).res (ToricPresentation.fractionalMap
        (blockPresentationMap (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) y) := by
  obtain ⟨g, hg, hr⟩ := Index.ringMap_spec (sw327_39_towerDegree R ℓ θ n)
  have hl : Index.Hom.labels (sw327_39_towerDegree R ℓ θ n) =
      ToricPresentation.blockIndex θ.toOrderHom := by
    funext t
    exact congrArg (fun i => finProdFinEquiv (θ.toOrderHom (finProdFinEquiv.symm t).1, i))
      (sw327_39_labelMap_id R ℓ.chart ℓ.generators _ _)
  have he : g = blockPresentationMap (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom :=
    presentationMap_ext ((hg.trans (congrArg (fun l =>
      (MvPolynomial.rename l (R := Polynomial ℤ)).toRingHom) hl)).trans
        (blockPresentationMap_toRingHom _ _).symm)
  exact (hr y).trans (congrArg (fun g => (towerAt R ℓ b n).res
    (ToricPresentation.fractionalMap g y)) he)

private theorem sw327_39_levelCoordinate_map {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    levelCoordinate R ℓ b n (((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).map θ x) =
      (Index.ringMap (sw327_39_towerDegree R ℓ θ n)).hom (levelCoordinate R ℓ a n x) := by
  let F := Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))
  have h1 : lim.map (F.map (X := (ℓ, a)) (Y := (ℓ, b)) (𝟙 ℓ, θ)) ≫
      limit.π (F.obj (ℓ, b)) (OrderDual.toDual n.succPNat) =
      limit.π (F.obj (ℓ, a)) (OrderDual.toDual n.succPNat) ≫
        (ChartSite.levelModules (chartAlgebras R)).map
          (Index.toTowerMap (sw327_39_towerDegree R ℓ θ n)) :=
    limMap_π _ _
  exact (ConcreteCategory.congr_hom h1 x).trans
    (chartAlgebras_map_apply (sw327_39_towerDegree R ℓ θ n) (levelCoordinate R ℓ a n x))

private theorem sw327_39_stageComponent_map {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a)
    (y : (towerAt R ℓ a n).presentation.toAmbient.Bf (towerAt R ℓ a n).presentation.J)
    (hy : (towerAt R ℓ a n).res y = levelCoordinate R ℓ a n x) :
    ((ToricPresentation.habiroEnvelopeRingHom (blockPresentationMap
      (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) (stageValue R ℓ a x)).val n) =
      levelResidue R ℓ b n ((towerAt R ℓ b n).res (ToricPresentation.fractionalMap
        (blockPresentationMap (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) y)) :=
  congrArg (Ideal.quotientMap _ _ _) (congrArg (levelResidue R ℓ a n) hy.symm)

private theorem sw327_39_stageValue_map {a b : SimplexCategory} (θ : a ⟶ b)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    stageValue R ℓ b (((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).map θ x) =
      ToricPresentation.habiroEnvelopeRingHom (blockPresentationMap
        (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) (stageValue R ℓ a x) := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨y, hy⟩ := Index.res_surjective _ (levelCoordinate R ℓ a n x)
  refine Eq.trans ?_ (sw327_39_stageComponent_map R ℓ θ n x y hy).symm
  exact congrArg (levelResidue R ℓ b n) ((sw327_39_levelCoordinate_map R ℓ θ n x).trans
    ((congrArg (Index.ringMap (sw327_39_towerDegree R ℓ θ n)).hom hy.symm).trans
      (sw327_39_towerDegree_spec R ℓ θ n y)))

/-- The maps `lim_r B^a_{V,r} → 𝒟_ℋ(P_V(a), J_V(a))` are compatible with the cosimplicial operators.
-/
@[expose] def chartStageMap :
    (ChartSite.completedLevels (chartAlgebras R)).obj ℓ ⟶ labelNerve R ℓ where
  app := stageComponent R ℓ
  naturality a b θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact sw327_39_stageValue_map R ℓ θ x

/-- The map from the cosimplicial module `a ↦ lim_r B^a_{V,r}` of a chart with generators `ℓ` to the
common nerve `E^•(A_V)` of equation (I.1.6.1.2): `stageComponent` followed by the inclusion of the
generating set into the filtered colimit. -/
@[expose] def chartNerveMap : (ChartSite.completedLevels (chartAlgebras R)).obj ℓ ⟶
    habiroNerve.obj (R.obj ℓ.chart) :=
  chartStageMap R ℓ ≫ Functor.whiskerRight
    (colimit.ι (stages habiroData (R.obj ℓ.chart)) ℓ.generators)
    (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ _ (ModuleCat.{0} Habiro))

local notation "upNat" => ComplexShape.embeddingUpNat
local notation "AltH" => AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat Habiro)

/-- The inclusion of the normalized cochains of degree `a` of a cosimplicial `ℋ`-module. -/
@[expose] def normalizedIncl (M : CosimplicialObject (ModuleCat.{0} Habiro)) (a : ℕ) :
    ModuleCat.of Habiro (ChartSite.cosimplicialNormSubmodule M a) ⟶ M.obj (.mk a) :=
  ModuleCat.ofHom (Submodule.subtype (ChartSite.cosimplicialNormSubmodule M a))

/-- The inclusion of normalized cochains commutes with the differential at each label. -/
theorem normalizedIncl_d (a : ℕ) :
    ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).d a
      (a + 1)).app ℓ ≫
      normalizedIncl _ (a + 1) =
    normalizedIncl _ a ≫
      ((AltH).obj ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ)).d a (a + 1) := by
  have h1 : ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).d a
      (a + 1)).app ℓ ≫ normalizedIncl _ (a + 1) = normalizedIncl _ a ≫
        ModuleCat.ofHom (ChartSite.cosimplicialCofaceSum
          ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ) a) := by
    unfold ChartSite.normalizedCochains
    dsimp only [CochainComplex.of]
    rw [CochainComplex.of_d]
    rfl
  have h2 : ((AltH).obj ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ)).d a (a + 1) =
      ModuleCat.ofHom (ChartSite.cosimplicialCofaceSum
          ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ) a) := by
    refine (CochainComplex.of_d _ (AlgebraicTopology.AlternatingCofaceMapComplex.objD
      ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ)) a).trans (ModuleCat.hom_ext ?_)
    simp only [ChartSite.cosimplicialCofaceSum, AlgebraicTopology.AlternatingCofaceMapComplex.objD,
      ModuleCat.hom_sum, ModuleCat.hom_zsmul, CosimplicialObject.δ, ModuleCat.hom_ofHom]
  exact h1.trans (congrArg (normalizedIncl _ a ≫ ·) h2.symm)

private theorem sw327_39_normalized_comm (a : ℕ) :
    ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).d a
      (a + 1)).app ℓ ≫
      normalizedIncl _ (a + 1) ≫ (chartNerveMap R ℓ).app (.mk (a + 1)) =
    normalizedIncl _ a ≫ (chartNerveMap R ℓ).app (.mk a) ≫
      ((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).d a (a + 1) := by
  have h1 := ((AltH).map (chartNerveMap R ℓ)).comm a (a + 1)
  refine Eq.trans ?_ (congrArg (normalizedIncl _ a ≫ ·) h1.symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (chartNerveMap R ℓ).app (.mk (a + 1)))
    (normalizedIncl_d R ℓ a)).trans (Category.assoc _ _ _))

/-- The map of cochain complexes from the normalized cochains of `a ↦ lim_r B^a_{V,r}` to the
alternating complex of `E^•(A_V)`, in nonnegative degrees. -/
@[expose] def chartRestriction :
    (((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj.restriction
      upNat) ⟶ (AltH).obj (habiroNerve.obj (R.obj ℓ.chart)) where
  f a := ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).extendXIso
    upNat (i := a) rfl).hom.app ℓ ≫ normalizedIncl _ a ≫ (chartNerveMap R ℓ).app (.mk a)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    let N := ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))
    have h1 : ((N.extend upNat).d (i : ℤ) ((i + 1 : ℕ) : ℤ)).app ℓ ≫
        (N.extendXIso upNat (i := i + 1) rfl).hom.app ℓ =
        (N.extendXIso upNat (i := i) rfl).hom.app ℓ ≫ (N.d i (i + 1)).app ℓ := by
      have h2 : (N.extend upNat).d (i : ℤ) ((i + 1 : ℕ) : ℤ) = _ :=
        N.extend_d_eq upNat (i := i) (j := i + 1) rfl rfl
      rw [h2]
      simp only [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ normalizedIncl _ (i + 1) ≫
      (chartNerveMap R ℓ).app (.mk (i + 1))) h1)).symm)
    exact (Category.assoc _ _ _).trans ((congrArg ((N.extendXIso upNat (i := i) rfl).hom.app ℓ ≫ ·)
      ((Category.assoc _ _ _).trans (sw327_39_normalized_comm R ℓ i).symm)).trans
        (Category.assoc _ _ _).symm)

private theorem sw327_39_hasLift : (upNat).HasLift (chartRestriction R ℓ) := by
  intro j hj i' hi'
  have h0 : IsZero (((ChartSite.normalizedCochains (ChartSite.completedLevels
      (chartAlgebras R))).extend upNat).X i') :=
    HomologicalComplex.isZero_extend_X _ _ i' fun i hi => hj.2 i (hi ▸ hi')
  exact (h0.obj ℓ).eq_of_src _ _

/-- The map of `chartRestriction` on the complexes extended by zero to negative degrees. Its source
is the value at `ℓ` of the diagram of complexes computing the cohomology of the site. -/
@[expose] def chartCochainMap :
    ((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj ⟶
      ((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extend upNat :=
  (upNat).liftExtend (chartRestriction R ℓ) (by exact sw327_39_hasLift R ℓ)

/-- Characterization of `chartCochainMap`: in degree `a` it is the inclusion of the normalized
cochains followed by `chartNerveMap`. -/
theorem chartCochainMap_f (a : ℕ) :
    (chartCochainMap R ℓ).f a ≫
        (((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extendXIso upNat (i := a) rfl).hom =
      ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).extendXIso
        upNat (i := a) rfl).hom.app ℓ ≫ normalizedIncl _ a ≫ (chartNerveMap R ℓ).app (.mk a) := by
  have h1 := (upNat).liftExtend_f (chartRestriction R ℓ) (sw327_39_hasLift R ℓ) (i := a) rfl
  refine (congrArg (· ≫ (((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extendXIso
    upNat (i := a) rfl).hom) h1).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))).trans ?_)
  exact Category.id_comp _

end Stage

/-! ### Naturality of the values at the charts -/

section Values

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ')

private def sw327_39_towerLabel (a : SimplexCategory) (n : ℕ) :
    towerAt R ℓ' a n ⟶ towerAt R ℓ a n := ⟨⟨g, le_refl _⟩, 𝟙 a⟩

private theorem sw327_39_levelCoordinate_label (a : SimplexCategory) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    levelCoordinate R ℓ' a n (((ChartSite.completedLevels (chartAlgebras R)).map g).app a x) =
      (Index.ringMap (sw327_39_towerLabel R g a n)).hom (levelCoordinate R ℓ a n x) := by
  let F := Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))
  have h1 : lim.map (F.map (X := (ℓ, a)) (Y := (ℓ', a)) (g, 𝟙 a)) ≫
      limit.π (F.obj (ℓ', a)) (OrderDual.toDual n.succPNat) =
      limit.π (F.obj (ℓ, a)) (OrderDual.toDual n.succPNat) ≫
        (ChartSite.levelModules (chartAlgebras R)).map
          (Index.toTowerMap (sw327_39_towerLabel R g a n)) :=
    limMap_π _ _
  exact (ConcreteCategory.congr_hom h1 x).trans
    (chartAlgebras_map_apply (sw327_39_towerLabel R g a n) (levelCoordinate R ℓ a n x))

private theorem sw327_39_stageValue_label (a : SimplexCategory)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    stageValue R ℓ' a (((ChartSite.completedLevels (chartAlgebras R)).map g).app a x) =
      ((stageMap habiroData (R.map g.base) ℓ.generators ℓ'.generators g.labels).app a).hom
        (stageValue R ℓ a x) := by
  obtain ⟨p, hp, hl, he⟩ := substitution_app habiroData (stage (R.obj ℓ.chart) ℓ.generators)
    (stage (R.obj ℓ'.chart) ℓ'.generators) _ (labelMap (R.map g.base) ℓ.generators ℓ'.generators
      g.labels) (stage_eval_labelMap (R.map g.base) ℓ.generators ℓ'.generators g.labels) a
  have he' : ((stageMap habiroData (R.map g.base) ℓ.generators ℓ'.generators g.labels).app a).hom
      (stageValue R ℓ a x) = ToricPresentation.habiroEnvelopeRingHom p (stageValue R ℓ a x) :=
    congrArg (fun t : (cech habiroData (stage (R.obj ℓ.chart) ℓ.generators)).obj a ⟶
      (cech habiroData (stage (R.obj ℓ'.chart) ℓ'.generators)).obj a =>
        t.hom (stageValue R ℓ a x)) he
  refine Eq.trans (Subtype.ext (funext fun n => ?_)) he'.symm
  obtain ⟨y, hy⟩ := Index.res_surjective _ (levelCoordinate R ℓ a n x)
  obtain ⟨q, hq, hr⟩ := Index.ringMap_spec (sw327_39_towerLabel R g a n)
  have hqp : q = p := presentationMap_ext (hq.trans hl.symm)
  have h1 : (ToricPresentation.habiroEnvelopeRingHom p (stageValue R ℓ a x)).val n =
      levelResidue R ℓ' a n ((towerAt R ℓ' a n).res (ToricPresentation.fractionalMap p y)) :=
    congrArg (Ideal.quotientMap _ _ _) (congrArg (levelResidue R ℓ a n) hy.symm)
  refine Eq.trans ?_ h1.symm
  refine congrArg (levelResidue R ℓ' a n) ((sw327_39_levelCoordinate_label R g a n x).trans ?_)
  refine (congrArg (Index.ringMap (sw327_39_towerLabel R g a n)).hom hy.symm).trans
    ((hr y).trans ?_)
  exact congrArg (fun p => (towerAt R ℓ' a n).res (ToricPresentation.fractionalMap p y)) hqp

/-- Paper: Complete Theorem I.1.6.3.1, p. 43, and (I.1.6.1.2), p. 42. The maps `chartNerveMap` are
natural: an arrow `u : U' → U` of charts with `u^*V ⊆ V'` acts by the substitution `X_v ↦ X_{u^*v}`
on both sides. -/
theorem chartNerveMap_natural :
    (ChartSite.completedLevels (chartAlgebras R)).map g ≫ chartNerveMap R ℓ' =
      chartNerveMap R ℓ ≫ habiroNerve.map (R.map g.base) := by
  let U := forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ _ (ModuleCat.{0} Habiro)
  have h1 : (ChartSite.completedLevels (chartAlgebras R)).map g ≫ chartStageMap R ℓ' =
      chartStageMap R ℓ ≫ Functor.whiskerRight
        (stageMap habiroData (R.map g.base) ℓ.generators ℓ'.generators g.labels) U := by
    ext a x
    exact sw327_39_stageValue_label R g a x
  have h2 := congrArg (fun t => Functor.whiskerRight t U)
    (ι_commonMap habiroData (R.map g.base) ℓ.generators ℓ'.generators g.labels)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (chartStageMap R ℓ ≫ ·) h2.symm

local notation "upNat" => ComplexShape.embeddingUpNat
local notation "AltH" => AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat Habiro)

private theorem sw327_39_cochain_natural_f (a : ℕ) :
    ((ChartSite.cechDiagram (chartAlgebras R)).obj.X a).map g ≫ (chartCochainMap R ℓ').f a =
      (chartCochainMap R ℓ).f a ≫ (HomologicalComplex.extendMap
        ((AltH).map (habiroNerve.map (R.map g.base))) upNat).f a := by
  let N := ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))
  let e (A : SmoothZ) := ((AltH).obj (habiroNerve.obj A)).extendXIso upNat (i := a) rfl
  have h1 := HomologicalComplex.extendMap_f ((AltH).map (habiroNerve.map (R.map g.base))) upNat
    (i := a) (i' := (a : ℤ)) rfl
  have h2 := congrArg (fun t => t.app (.mk a)) (chartNerveMap_natural R g)
  have h3 : (N.X a).map g ≫ normalizedIncl _ a = normalizedIncl _ a ≫
      ((ChartSite.completedLevels (chartAlgebras R)).map g).app (.mk a) := by rfl
  have h4 := (N.extendXIso upNat (i := a) rfl).hom.naturality g
  refine (cancel_mono (e (R.obj ℓ'.chart)).hom).mp ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chartCochainMap_f R ℓ' a)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h4).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h3).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2))))).trans ?_)
  refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t ≫ _) h1).trans ?_))
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _)))))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (chartCochainMap_f R ℓ a)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

private theorem sw327_39_cochain_natural :
    (ChartSite.cechDiagram (chartAlgebras R)).obj.asFunctor.map g ≫ chartCochainMap R ℓ' =
      chartCochainMap R ℓ ≫ HomologicalComplex.extendMap
        ((AltH).map (habiroNerve.map (R.map g.base))) upNat := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  by_cases hn : ∃ a : ℕ, (a : ℤ) = n
  · obtain ⟨a, rfl⟩ := hn
    exact sw327_39_cochain_natural_f R g a
  · have h0 : IsZero (((ChartSite.normalizedCochains (ChartSite.completedLevels
        (chartAlgebras R))).extend upNat).X n) :=
      HomologicalComplex.isZero_extend_X _ _ n fun i hi => hn ⟨i, hi⟩
    exact (h0.obj ℓ).eq_of_src _ _

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56 ("the natural map `C_V(A_U) → C_ℋ(A_U)`"). The
natural map from the complexes `C_V(A_U) = Tot(a ↦ lim_r B^a_{U,V,r})` over the pairs `(U, V)` to
the affine rule `C_ℋ(A_U)`: `chartCochainMap` followed by the completion of the cochains of
`E^•(A_U)`. -/
@[expose] def labelToRule : (ChartSite.cechDiagram (chartAlgebras R)).obj.asFunctor ⟶
    projection R ⋙ R ⋙ habiroCohomologyComplex where
  app ℓ := chartCochainMap R ℓ ≫ habiroCohomologyComplexUnit.app (R.obj ℓ.chart)
  naturality ℓ ℓ' g := by
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (sw327_39_cochain_natural R g)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (chartCochainMap R ℓ ≫ ·) (habiroCohomologyComplexUnit.naturality (R.map g.base))

end Values

/-! ### The comparison of Theorem I.3.2.1.4 -/

section Diagrams

local notation "Cx" => CochainComplex (ModuleCat Habiro) ℤ
local notation "D" => DerivedCategory (ModuleCat Habiro)

variable {C : Type} [SmallCategory C]

/-- A diagram of complexes of `ℋ`-modules as a complex of diagrams. -/
@[expose] def diagramComplex (G : C ⥤ Cx) : CochainComplex (C ⥤ ModuleCat.{0} Habiro) ℤ where
  X n := G ⋙ HomologicalComplex.eval _ _ n
  d i j := { app := fun c => (G.obj c).d i j, naturality := fun _ _ g => (G.map g).comm i j }
  shape i j hij := NatTrans.ext (funext fun c => (G.obj c).shape i j hij)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun c => (G.obj c).d_comp_d i j k)

/-- A map of diagrams of complexes as a map of complexes of diagrams. -/
@[expose] def toDiagramComplex {K : CochainComplex (C ⥤ ModuleCat.{0} Habiro) ℤ} {G : C ⥤ Cx}
    (α : K.asFunctor ⟶ G) : K ⟶ diagramComplex G where
  f n := { app := fun c => (α.app c).f n
           naturality := fun _ _ g => congrArg (fun t => t.f n) (α.naturality g) }
  comm' i j _ := NatTrans.ext (funext fun c => (α.app c).comm i j)

/-- The limit of a diagram of complexes maps to the complex of the limits in each degree. -/
@[expose] def limitToLim (G : C ⥤ Cx) : limit G ⟶
    ((lim : (C ⥤ ModuleCat.{0} Habiro) ⥤ _).mapHomologicalComplex (.up ℤ)).obj
      (diagramComplex G) where
  f n := limit.post G (HomologicalComplex.eval _ _ n)
  comm' i j _ := by
    refine limit.hom_ext fun c => ?_
    have h1 : limit.post G (HomologicalComplex.eval _ _ i) ≫ lim.map ((diagramComplex G).d i j) ≫
        limit.π (G ⋙ HomologicalComplex.eval _ _ j) c =
        (limit.π G c).f i ≫ (G.obj c).d i j :=
      (congrArg (_ ≫ ·) (limMap_π _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (G.obj c).d i j) (limit.post_π G (HomologicalComplex.eval _ _ i) c)))
    have h2 : (limit G).d i j ≫ limit.post G (HomologicalComplex.eval _ _ j) ≫
        limit.π (G ⋙ HomologicalComplex.eval _ _ j) c = (limit G).d i j ≫ (limit.π G c).f j :=
      congrArg (_ ≫ ·) (limit.post_π G (HomologicalComplex.eval _ _ j) c)
    exact (Category.assoc _ _ _).trans (h1.trans (((limit.π G c).comm i j).trans
      (h2.symm.trans (Category.assoc _ _ _).symm)))

/-- A diagram of complexes which is uniformly bounded below, as a bounded below complex of
diagrams. -/
@[expose] def diagramPlus (G : C ⥤ Cx) (hG : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n)) :
    CochainComplex.Plus (C ⥤ ModuleCat.{0} Habiro) :=
  ⟨diagramComplex G, by
    obtain ⟨m, hm⟩ := hG
    exact ⟨m, (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
      (Functor.isZero_iff _).mpr fun c => hm n hn c⟩⟩

/-- The map from the limit to the derived limit, for a uniformly bounded below diagram. -/
@[expose] def limitToDerivedLimit (G : C ⥤ Cx)
    (hG : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n)) : DerivedCategory.Q.obj (limit G) ⟶
    DerivedCategory.Plus.ι.obj ((ChartSite.derivedLimit Habiro C).obj
      (DerivedCategory.Plus.Q.obj (diagramPlus G hG))) :=
  DerivedCategory.Q.map (limitToLim G) ≫ DerivedCategory.Plus.ι.map
    ((lim : (C ⥤ ModuleCat.{0} Habiro) ⥤ _).rightDerivedFunctorPlusUnit.app (diagramPlus G hG))

end Diagrams

section Comparison

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56, and Lemma II.2.1.2.1, p. 159. A natural
comparison of the cohomology of the sites of étale charts with the derived limit of the complexes
`Tot(lim_r D(c, [•], r))` over the charts `c` with generators, over `ℋ`. The fields are the
conclusions of `ChartSite.comparison_natural`: `iso` for every diagram `D` with surjective
transitions in `r`, the values `unit` on ordinary global sections, and the compatibility `natural`
with every change of diagrams. Such a comparison exists by `nonempty_naturalComparison`. -/
structure NaturalComparison where
  iso : ∀ {C : Type} [SmallCategory C] (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro),
    ChartSite.SurjectivePrecision D → (ChartSite.siteCohomology D ≅
      (ChartSite.derivedLimit Habiro C).obj (DerivedCategory.Plus.Q.obj (ChartSite.cechDiagram D)))
  unit : ∀ {C : Type} [SmallCategory C] (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (hD : ChartSite.SurjectivePrecision D),
    ∃ ν : (ChartSite.globalSections Habiro
        (ChartSite.EtaleChart.topology D)).mapCochainComplexPlus.obj
        (ChartSite.structureComplex D) ⟶
      (lim : (C ⥤ ModuleCat.{0} Habiro) ⥤ _).mapCochainComplexPlus.obj (ChartSite.cechDiagram D),
      (∀ (c : C) (r : ℕ+), ν.hom.f 0 ≫ ChartSite.cochainAt D c r =
        ChartSite.sectionAt D ((c, .mk 0), OrderDual.toDual r)) ∧
      (ChartSite.globalSections Habiro
          (ChartSite.EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app _ ≫ (iso D hD).hom =
        DerivedCategory.Plus.Q.map ν ≫
        (lim : (C ⥤ ModuleCat.{0} Habiro) ⥤ _).rightDerivedFunctorPlusUnit.app _
  natural : ∀ {C C' : Type} [SmallCategory C] [SmallCategory C']
    (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (hD : ChartSite.SurjectivePrecision D) (hD' : ChartSite.SurjectivePrecision D')
    (t : ChartSite.PresentationRestriction D D'),
    (iso D hD).hom ≫ t.cech.pull = t.site.pull ≫ (iso D' hD').hom

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. A natural comparison exists. -/
theorem nonempty_naturalComparison : Nonempty NaturalComparison := by
  obtain ⟨e, h1, h2⟩ := ChartSite.comparison_natural.{0, 0} Habiro
  exact ⟨⟨e, h1, h2⟩⟩

local notation "Cx" => CochainComplex (ModuleCat Habiro) ℤ
local notation "D" => DerivedCategory (ModuleCat Habiro)

variable (N : NaturalComparison) (M : HabiroModel) (X : SmSch)

/-- The values of the étale model at the charts `U` of the pairs `(U, V)`. -/
@[expose] def HabiroModel.onLabels : Label (etaleRings X) ⥤ Cx :=
  forgetGenerators X ⋙ (M.model X).val

/-- The values of the étale model at the charts are uniformly bounded below. -/
theorem HabiroModel.onLabels_bounded :
    ∃ m : ℤ, ∀ n < m, ∀ ℓ, IsZero (((M.onLabels X).obj ℓ).X n) :=
  (M.model X).bounded.imp fun _ hm n hn ℓ => hm n hn ((forgetGenerators X).obj ℓ)

/-- The map `C_V(A_U) → C_ℋ(A_U) → C_ℋ^ét|_U` of complexes of diagrams on the pairs `(U, V)`:
`labelToRule` followed by the sheafification map of the étale model. -/
@[expose] def HabiroModel.labelMap : labelComplex X ⟶
    diagramPlus (M.onLabels X) (M.onLabels_bounded X) :=
  ObjectProperty.homMk (toDiagramComplex (labelToRule (etaleRings X) ≫
    Functor.whiskerLeft (forgetGenerators X) (M.model X).unit))

/-- The map from the sections `C_ℋ^ét(X)` of the étale model to the derived limit over the pairs
`(U, V)` of its values at `U`. -/
@[expose] def HabiroModel.sectionsToLabels : M.sections X ⟶
    DerivedCategory.Plus.ι.obj ((ChartSite.derivedLimit Habiro (Label (etaleRings X))).obj
      (DerivedCategory.Plus.Q.obj (diagramPlus (M.onLabels X) (M.onLabels_bounded X)))) :=
  DerivedCategory.Q.map (limit.pre (M.model X).val (forgetGenerators X)) ≫
    limitToDerivedLimit (M.onLabels X) (M.onLabels_bounded X)

section

/-- If the indexing categories for left Kan extension are filtered, it preserves monomorphisms. -/
theorem filtered_lan_mono {I J : Type} [SmallCategory I] [SmallCategory J] (b : I ⥤ J)
    (hb : ∀ j, IsFiltered (CostructuredArrow b j)) :
    (b.lan : (I ⥤ ModuleCat.{0} Habiro) ⥤ (J ⥤ ModuleCat.{0} Habiro)).PreservesMonomorphisms := by
  let L : (I ⥤ ModuleCat.{0} Habiro) ⥤ (J ⥤ ModuleCat.{0} Habiro) := b.lan
  have : PreservesFiniteLimits L := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
    intro K _ _
    apply preservesLimitsOfShape_of_evaluation L K
    intro j
    have := hb j
    exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColim (ModuleCat.{0} Habiro) b j).symm
  exact inferInstanceAs L.PreservesMonomorphisms

/-- The right derived functor unit is invertible on a bounded below complex of injectives. -/
theorem limit_unit_isIso {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [EnoughInjectives A] (T : A ⥤ B) [T.Additive] (K : CochainComplex.Plus A)
    (hK : ∀ n, Injective (K.obj.X n)) : IsIso (T.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨m, hm⟩ := K.property
  let L : CochainComplex (InjectiveObject A) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective A) K.obj hK
  have hL : L.IsStrictlyGE m :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff L (InjectiveObject.ι A) m).mp hm
  let J : CochainComplex.Plus (InjectiveObject A) := ⟨L, m, hL⟩
  exact inferInstanceAs (IsIso (T.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι A).mapCochainComplexPlus.obj J)))

/-- The limit of a diagram of complexes computes the limit in each degree. -/
theorem limitToLim_isIso {C : Type} [SmallCategory C]
    (G : C ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ) : IsIso (limitToLim G) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro n
  exact inferInstanceAs
    (IsIso (limit.post G (HomologicalComplex.eval (ModuleCat.{0} Habiro) (.up ℤ) n)))

end

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56 ("the projection forgetting `V` is initial for
limits"). The sections of the étale model are the derived limit of its values: injective sheaves are
injective presheaves, and the projection `(U, V) ↦ U` has filtered comma categories. -/
theorem HabiroModel.sectionsToLabels_isIso : IsIso (M.sectionsToLabels X) := by
  let p := projection (etaleRings X)
  let e := equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)
  have hp := filtered_lan_mono p (Masullo.ADII.Site.ChartLabels.filtered (etaleRings X))
  have hinj (n : ℤ) : Injective ((diagramPlus (M.onLabels X) (M.onLabels_bounded X)).obj.X n) :=
    (p.lanAdjunction (ModuleCat.{0} Habiro)).map_injective _
      ((e.symm.toAdjunction.whiskerLeft (ModuleCat.{0} Habiro)).map_injective _
        ((sheafificationAdjunction (Scheme.AffineEtale.topology X.obj)
          (ModuleCat.{0} Habiro)).map_injective _ ((M.model X).injective n)))
  have hunit := limit_unit_isIso (lim : (Label (etaleRings X) ⥤ ModuleCat.{0} Habiro) ⥤ _)
    (diagramPlus (M.onLabels X) (M.onLabels_bounded X)) hinj
  have hlim := limitToLim_isIso (M.onLabels X)
  have hpre : IsIso (limit.pre (M.model X).val (forgetGenerators X)) :=
    Functor.Initial.limit_pre_isIso (forgetGenerators X)
  rw [HabiroModel.sectionsToLabels, limitToDerivedLimit]
  exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Q _ hpre)
    (IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Q _ hlim)
      (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Plus.ι _ hunit))

/-- Paper: Complete §I.2.3.1, p. 63, equation (I.2.3.1.3), with Theorem I.2.1.2.1, p. 55. The map
`RΓ(Cris_q(X), O_{q,X}) → C_ℋ^ét(X)` over `ℋ`. It is the comparison `N` of the site with the derived
limit of the complexes `C_V(A_U)`, followed by the maps `C_V(A_U) → C_ℋ(A_U) → C_ℋ^ét|_U`. -/
@[expose] def siteToEtale : DerivedCategory.Plus.ι.obj (cohomology X) ⟶ M.sections X :=
  DerivedCategory.Plus.ι.map ((N.iso (diagram X)
      (chartAlgebras_surjectivePrecision (etaleRings X))).hom ≫
    (ChartSite.derivedLimit Habiro (Label (etaleRings X))).map
      (DerivedCategory.Plus.Q.map (M.labelMap X))) ≫
    @inv _ _ _ _ (M.sectionsToLabels X) (M.sectionsToLabels_isIso X)

end Comparison

end Masullo.Complete.CrystallineSite.PairedSite
