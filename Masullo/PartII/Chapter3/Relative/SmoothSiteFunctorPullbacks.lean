module

public import Masullo.PartII.Chapter2.Globalisation.GlobalMaps
public import Masullo.PartII.Chapter2.Globalisation.Restriction

/-! # Pullbacks of cohomology with completed coefficients (Complete §II.3.5.1, pp. 186–187)

Complete, Part II, Definition II.3.5.1.1 and Theorem II.3.5.1.2, clause 2: composition of the maps
`U → X` with `X → Y` gives a pullback `P_A(Y) → P_A(X)` for an arbitrary map of smooth `A₀`-schemes.

The base is a normalized global prism of all orders (`ADIV.AllOrders.Prism`,
`ADIV.AllOrders.Normalized`), which is not assumed `I`-complete, with either choice of fractions.

* `PrecisionLevel`, `completedCoefficients`: the rings `B^{m,r}_{U,V,a} = B^a_{U,V,r}/I^m` and
  `ℰ^a_{U,V} = lim_{m,r} B^{m,r}_{U,V,a}` of (II.3.3.2.3), on the presentations `(R, V)` of all
  smooth `A₀`-algebras `R` (`Chapter2.Presentation`).
* `SmoothChart f`: the index category of Definition II.3.5.1.1, the pairs `(U, V)` with an
  `A₀`-map `U → X`, where `U = Spec R` is smooth over `A₀`. `SmoothChart.exists_iso_of_isAffine` and
  `SmoothChart.hom_bijective` identify its objects and arrows with the printed ones.
* `smoothCohomology f N k`: `P_A(X) = R lim_{(U,V)} Tot(ℰ^•_{U,V})`, (II.3.5.1.1).
* `smoothPullback N k h w : P_A(Y) ⟶ P_A(X)`: the map on derived limits given by the functor
  `(U → X, V) ↦ (U → X → Y, V)`. The diagram of `Y` restricts to the diagram of `X` by `rfl`
  (`smoothDiagram_postcompose`).
* `smooth_pullback`: the clause. The pullback is the projection to the chart `(U → X → Y, V)` on
  each chart `(U → X, V)`, and it is the value of the only natural transformation of derived limits
  which extends the restriction of compatible families.
* `smooth_pullback_witness`: over `ℤ[q]` with `I = (q - 1)` the pullback along the zero section of
  the affine line, which is not étale, is nonzero.

The comparison `P_A(X) ≃ C_A(X)`, the composition law and the comparison with the étale
hypersheafification are the other clauses of the theorem and are not stated here. -/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.CompletedFunctoriality

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Maps out of a right derived functor -/

section Derived

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
  (Φ : CochainComplex.Plus C ⥤ DerivedCategory.Plus D)

/-- The map out of a right derived functor `RF` on bounded below complexes induced by a map out of
`F`, for a functor `Φ` of complexes which inverts quasi-isomorphisms. It is characterized by
`derivedDesc_fac` and `derived_ext`. -/
def derivedDesc (hΦ : (CochainComplex.Plus.quasiIso C).IsInvertedBy Φ)
    (β : F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶ Φ) :
    DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⟶ Φ :=
  Functor.whiskerLeft DerivedCategory.Plus.Q
      (F.rightDerivedFunctorPlus.rightDerivedDesc F.rightDerivedFunctorPlusUnit
        (CochainComplex.Plus.quasiIso C) (Localization.lift Φ hΦ DerivedCategory.Plus.Q)
        (β ≫ (Localization.fac Φ hΦ DerivedCategory.Plus.Q).inv)) ≫
    (Localization.fac Φ hΦ DerivedCategory.Plus.Q).hom

/-- Characterizing lemma for `derivedDesc`: it extends the given map along the unit of `RF`. -/
theorem derivedDesc_fac (hΦ : (CochainComplex.Plus.quasiIso C).IsInvertedBy Φ)
    (β : F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶ Φ) :
    F.rightDerivedFunctorPlusUnit ≫ derivedDesc F Φ hΦ β = β := by
  have h := F.rightDerivedFunctorPlus.rightDerived_fac F.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso C) (Localization.lift Φ hΦ DerivedCategory.Plus.Q)
    (β ≫ (Localization.fac Φ hΦ DerivedCategory.Plus.Q).inv)
  rw [derivedDesc, reassoc_of% h, Iso.inv_hom_id, Category.comp_id]

/-- A map out of a right derived functor is determined by its composite with the unit. -/
theorem derived_ext (hΦ : (CochainComplex.Plus.quasiIso C).IsInvertedBy Φ)
    {s t : DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⟶ Φ}
    (h : F.rightDerivedFunctorPlusUnit ≫ s = F.rightDerivedFunctorPlusUnit ≫ t) : s = t := by
  refine NatTrans.ext (funext fun K => ?_)
  have hi : IsIso (Φ.map (toInjectiveModel K)) :=
    hΦ _ (exists_injectiveModel K).choose_spec.choose_spec
  have hu := isIso_unit_injectiveModel F K
  have hJ : s.app (injectiveModel K) = t.app (injectiveModel K) := by
    have := NatTrans.congr_app h (injectiveModel K)
    rw [NatTrans.comp_app, NatTrans.comp_app] at this
    exact (cancel_epi _).mp this
  rw [← cancel_mono (Φ.map (toInjectiveModel K)), ← s.naturality, ← t.naturality, hJ]

end Derived

/-! ### Restriction and projections of derived limits -/

section Limits

variable (A : Type u) [CommRing A] {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]

/-- Restriction of diagrams of `A`-modules along a functor `v` of index categories. -/
@[expose] def reindex (v : T ⥤ S) : (S ⥤ ModuleCat.{u} A) ⥤ (T ⥤ ModuleCat.{u} A) :=
  (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj v

/-- Restriction of diagrams is additive. -/
instance instAdditiveReindex (v : T ⥤ S) : (reindex A v).Additive :=
  inferInstanceAs ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj v).Additive

/-- Restriction of diagrams preserves finite limits. -/
instance instPreservesFiniteLimitsReindex (v : T ⥤ S) : PreservesFiniteLimits (reindex A v) :=
  inferInstanceAs (PreservesFiniteLimits ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj v))

/-- Restriction of diagrams preserves finite colimits. -/
instance instPreservesFiniteColimitsReindex (v : T ⥤ S) : PreservesFiniteColimits (reindex A v) :=
  inferInstanceAs (PreservesFiniteColimits ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj v))

/-- An exact functor, applied to bounded below complexes, inverts quasi-isomorphisms. -/
theorem exact_inverts {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (R : C ⥤ D) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R] :
    (CochainComplex.Plus.quasiIso C).IsInvertedBy
      (R.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) := by
  intro K L i hi
  refine Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D) _ ?_
  have : QuasiIso i.hom := hi
  exact (inferInstance : QuasiIso ((R.mapHomologicalComplex (.up ℤ)).map i.hom))

/-- The derived limit of the restriction along `v` inverts quasi-isomorphisms. -/
theorem reindex_inverts (v : T ⥤ S) : (CochainComplex.Plus.quasiIso _).IsInvertedBy
    ((reindex A v).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙ derivedLimit A T) := by
  intro _ _ i hi
  have h : IsIso (DerivedCategory.Plus.Q.map ((reindex A v).mapCochainComplexPlus.map i)) :=
    exact_inverts (reindex A v) i hi
  exact Functor.map_isIso (derivedLimit A T) _

/-- Restriction of compatible families along `v : T ⥤ S`, with values in the derived limit: on a
complex `K` of diagrams on `S` it is `lim_S K → lim_T (K ∘ v) → R lim_T (K ∘ v)`. -/
@[expose] def familyRestriction (v : T ⥤ S) :
    (lim : (S ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      (reindex A v).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙ derivedLimit A T where
  app K := DerivedCategory.Plus.Q.map
      ((limitRestriction (V := ModuleCat.{u} A) v).mapCochainComplexPlus.app K) ≫
    (lim : (T ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app
      ((reindex A v).mapCochainComplexPlus.obj K)
  naturality K L i := by
    have h₁ := congrArg (DerivedCategory.Plus.Q.map ·)
      ((limitRestriction (V := ModuleCat.{u} A) v).mapCochainComplexPlus.naturality i)
    have h₂ := (lim : (T ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.naturality
      ((reindex A v).mapCochainComplexPlus.map i)
    rw [Functor.map_comp, Functor.map_comp] at h₁
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- The pullback of derived limits `R lim_S K → R lim_T (K ∘ v)` along a functor `v : T ⥤ S` of
index categories, naturally in the bounded below complex `K` of diagrams on `S`. It is characterized
by `limitPullback_fac` and `limitPullback_unique`. -/
def limitPullback (v : T ⥤ S) : DerivedCategory.Plus.Q ⋙ derivedLimit A S ⟶
    (reindex A v).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙ derivedLimit A T :=
  derivedDesc lim _ (reindex_inverts A v) (familyRestriction A v)

/-- Characterizing lemma for `limitPullback`: it extends the restriction of compatible families. -/
theorem limitPullback_fac (v : T ⥤ S) :
    (lim : (S ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit ≫ limitPullback A v =
      familyRestriction A v :=
  derivedDesc_fac _ _ _ _

/-- The pullback of derived limits is the only natural transformation extending the restriction of
compatible families. -/
theorem limitPullback_unique (v : T ⥤ S) {t : DerivedCategory.Plus.Q ⋙ derivedLimit A S ⟶
      (reindex A v).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙ derivedLimit A T}
    (h : (lim : (S ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit ≫ t =
      familyRestriction A v) : t = limitPullback A v :=
  derived_ext _ _ (reindex_inverts A v) (h.trans (limitPullback_fac A v).symm)

variable (S) in
/-- The value of a diagram of `A`-modules at an index. -/
@[expose] def valueAt (c : S) : (S ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A :=
  (evaluation S (ModuleCat.{u} A)).obj c

/-- The value at an index is additive. -/
instance instAdditiveValueAt (c : S) : (valueAt A S c).Additive where

/-- The value at an index preserves finite limits. -/
instance instPreservesFiniteLimitsValueAt (c : S) : PreservesFiniteLimits (valueAt A S c) :=
  inferInstanceAs (PreservesFiniteLimits ((evaluation S (ModuleCat.{u} A)).obj c))

/-- The value at an index preserves finite colimits. -/
instance instPreservesFiniteColimitsValueAt (c : S) : PreservesFiniteColimits (valueAt A S c) :=
  inferInstanceAs (PreservesFiniteColimits ((evaluation S (ModuleCat.{u} A)).obj c))

/-- The projections `lim_S K → K(c)`, naturally in the diagram `K`. -/
@[expose] def limitValue (c : S) : (lim : (S ⥤ ModuleCat.{u} A) ⥤ _) ⟶ valueAt A S c where
  app K := limit.π K c
  naturality _ _ i := limMap_π i c

/-- The projections `R lim_S K → K(c)` of the derived limit, naturally in the bounded below complex
`K` of diagrams. They are characterized by `limitProjection_fac` and `derived_ext`. -/
def limitProjection (c : S) : DerivedCategory.Plus.Q ⋙ derivedLimit A S ⟶
    (valueAt A S c).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q :=
  derivedDesc lim _ (exact_inverts (valueAt A S c))
    (Functor.whiskerRight (limitValue A c).mapCochainComplexPlus DerivedCategory.Plus.Q)

/-- Characterizing lemma for `limitProjection`: it extends the projections of the limit. -/
theorem limitProjection_fac (c : S) :
    (lim : (S ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit ≫ limitProjection A c =
      Functor.whiskerRight (limitValue A c).mapCochainComplexPlus DerivedCategory.Plus.Q :=
  derivedDesc_fac _ _ _ _

/-- The pullback of derived limits along `v`, followed by the projection to `c`, is the projection
to `v(c)`. -/
theorem limitPullback_projection (v : T ⥤ S) (c : T) :
    limitPullback A v ≫ Functor.whiskerLeft (reindex A v).mapCochainComplexPlus
      (limitProjection A c) = limitProjection A (v.obj c) := by
  refine derived_ext _ _ (exact_inverts (valueAt A S (v.obj c))) ?_
  rw [limitProjection_fac]
  refine NatTrans.ext (funext fun K => ?_)
  have h₁ := NatTrans.congr_app (limitPullback_fac A v) K
  have h₂ := NatTrans.congr_app (limitProjection_fac A c)
    ((reindex A v).mapCochainComplexPlus.obj K)
  have h₃ : (limitRestriction (V := ModuleCat.{u} A) v).mapCochainComplexPlus.app K ≫
      (limitValue A c).mapCochainComplexPlus.app ((reindex A v).mapCochainComplexPlus.obj K) =
        (limitValue A (v.obj c)).mapCochainComplexPlus.app K := by
    refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
    exact limit.pre_π (K.obj.X n) v c
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)))
  exact (DerivedCategory.Plus.Q.map_comp _ _).symm.trans (congrArg _ h₃)

end Limits

/-! ### The coefficient rings `ℰ^a_{U,V}` -/

section Coefficients

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Equation (II.3.3.2.3), p. 179. The ideal `I^m B^a_{U,V,r}`, for a presentation
`(U, V)`, `U = Spec R`, of a smooth `A₀`-algebra `R`. -/
@[expose] def precisionIdeal (V : Presentation (A ⧸ G.I)) (a : ℕ) (m r : ℕ+) :
    Ideal (V.Level N k a r) :=
  (G.I ^ (m : ℕ)).map (algebraMap A (V.Level N k a r))

/-- Paper: Complete Equation (II.3.3.2.3), p. 179. The ring
`B^{m,r}_{U,V,a} = B^a_{U,V,r}/I^m B^a_{U,V,r}`, `m, r ≥ 1`. -/
@[expose] def PrecisionLevel (V : Presentation (A ⧸ G.I)) (a : ℕ) (m r : ℕ+) : CommAlgCat.{u} A :=
  CommAlgCat.of A (V.Level N k a r ⧸ precisionIdeal N k V a m r)

variable {V W Z : Presentation (A ⧸ G.I)} {a b c : SimplexCategory}

/-- The substitutions carry `I^m` into `I^{m'}` for `m' ≤ m`. -/
theorem precisionIdeal_le_comap (g : V ⟶ W) (θ : a ⟶ b) {m m' r r' : ℕ+} (hm : m' ≤ m)
    (hr : r' ≤ r) : precisionIdeal N k V a.len m r ≤
      (precisionIdeal N k W b.len m' r').comap (Presentation.levelMap N k g θ hr).hom := by
  rw [precisionIdeal, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes]
  exact Ideal.mem_map_of_mem _ (Ideal.pow_le_pow_right hm hx)

/-- Paper: Complete Definition II.3.5.1.1, p. 186. The substitution `T_{j,v} ↦ T_{θ(j), u^*v}` on
the quotients `B^{m,r}_{U,V,a} → B^{m',r'}_{U',V',a'}`, for `m' ≤ m` and `r' ≤ r`. -/
@[expose] def precisionMap (g : V ⟶ W) (θ : a ⟶ b) {m m' r r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r) :
    PrecisionLevel N k V a.len m r ⟶ PrecisionLevel N k W b.len m' r' :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _ (Presentation.levelMap N k g θ hr).hom
    (precisionIdeal_le_comap N k g θ hm hr))

/-- Characterizing lemma for `precisionMap` on classes. -/
theorem precisionMap_mk (g : V ⟶ W) (θ : a ⟶ b) {m m' r r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r)
    (x : V.Level N k a.len r) : (precisionMap N k g θ hm hr).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ ((Presentation.levelMap N k g θ hr).hom x) := by rfl

/-- The substitutions preserve identities. -/
theorem precisionMap_id (V : Presentation (A ⧸ G.I)) (a : SimplexCategory) (m r : ℕ+) :
    precisionMap N k (𝟙 V) (𝟙 a) (le_refl m) (le_refl r) = 𝟙 _ := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [precisionMap_mk, Presentation.levelMap_id]
  rfl

/-- The substitutions compose. -/
theorem precisionMap_comp (g : V ⟶ W) (h : W ⟶ Z) (θ : a ⟶ b) (η : b ⟶ c)
    {m m' m'' r r' r'' : ℕ+} (hm : m' ≤ m) (hm' : m'' ≤ m') (hr : r' ≤ r) (hr' : r'' ≤ r') :
    precisionMap N k (g ≫ h) (θ ≫ η) (hm'.trans hm) (hr'.trans hr) =
      precisionMap N k g θ hm hr ≫ precisionMap N k h η hm' hr' := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [precisionMap_mk, Presentation.levelMap_comp N k g h θ η hr hr']
  rfl

/-- Paper: Complete Equation (II.3.3.2.3), p. 179. The diagram of rings
`((U, V), a, (m, r)) ↦ B^{m,r}_{U,V,a}`. -/
@[expose] def precisionLevels :
    (Presentation (A ⧸ G.I) × SimplexCategory) × (ℕ+ᵒᵈ × ℕ+ᵒᵈ) ⥤ CommAlgCat.{u} A where
  obj i := PrecisionLevel N k i.1.1 i.1.2.len (OrderDual.ofDual i.2.1) (OrderDual.ofDual i.2.2)
  map g := precisionMap N k g.1.1 g.1.2 (leOfHom g.2.1) (leOfHom g.2.2)
  map_id i := precisionMap_id N k i.1.1 i.1.2 _ _
  map_comp g h := precisionMap_comp N k g.1.1 h.1.1 g.1.2 h.1.2 _ _ _ _

/-- Paper: Complete Equation (II.3.3.2.3), p. 179. The cosimplicial rings
`ℰ^a_{U,V} = lim_{m,r} B^{m,r}_{U,V,a}`, functorially in the presentation `(U, V)`. -/
@[expose] def completedCoefficients :
    Presentation (A ⧸ G.I) ⥤ CosimplicialObject (CommAlgCat.{u} A) :=
  Functor.curry.obj (Functor.curry.obj (precisionLevels N k) ⋙ lim)

/-- Characterizing lemma for `completedCoefficients`: `ℰ^a_{U,V}` is the limit over `(m, r)` of the
quotients `B^{m,r}_{U,V,a}`. -/
theorem completedCoefficients_obj (V : Presentation (A ⧸ G.I)) (a : SimplexCategory) :
    ((completedCoefficients N k).obj V).obj a =
      limit ((Functor.curry.obj (precisionLevels N k)).obj (V, a)) := by rfl

/-- Paper: Complete Definition II.3.5.1.1, p. 186. The complexes `(U, V) ↦ Tot(ℰ^•_{U,V})` on the
presentations of all smooth `A₀`-algebras. As for `cechDiagram`, `Tot` is the complex of normalized
cochains, placed in nonnegative degrees. -/
@[expose] def completedCochains :
    CochainComplex.Plus (Presentation (A ⧸ G.I) ⥤ ModuleCat.{u} A) :=
  ⟨(normalizedCochains (completedCoefficients N k ⋙ cosimplicialModule)).extend
    ComplexShape.embeddingUpNat, 0, inferInstance⟩

end Coefficients

/-! ### The smooth affine schemes over `X` -/

section Charts

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}

/-- Paper: Complete Definition II.3.5.1.1, p. 186. An object `(U, V)` of the diagram of smooth
affine schemes over `X`: a smooth affine `A₀`-scheme `U = Spec R` with a finite generating set `V`
of `R = Γ(U, O_U)` over `A₀` (`presentation`), and an arbitrary `A₀`-map `U → X` (`point`). Nothing
is required of `U → X` besides compatibility with the maps to `Spec A₀` (`structural`).

Deviation: `U` is presented as the spectrum of a smooth `A₀`-algebra. By
`SmoothChart.exists_iso_of_isAffine` every smooth affine `A₀`-scheme over `X` with a finite
generating set arises in this way. -/
structure SmoothChart (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) where
  presentation : Presentation (A ⧸ G.I)
  point : Spec (CommRingCat.of presentation.R.ring) ⟶ X
  structural : point ≫ f =
    Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) presentation.R.ring))

/-- The map of affine schemes `Spec R' → Spec R` of a map `R → R'` of smooth `A₀`-algebras. -/
@[expose] def affineMap {R R' : SmoothAlgebra (A ⧸ G.I)} (g : R ⟶ R') :
    Spec (CommRingCat.of R'.ring) ⟶ Spec (CommRingCat.of R.ring) :=
  Spec.map (CommRingCat.ofHom (SmoothAlgebra.map g).toRingHom)

/-- The maps of affine schemes preserve identities. -/
theorem affineMap_id (R : SmoothAlgebra (A ⧸ G.I)) : affineMap (𝟙 R) = 𝟙 _ :=
  Spec.map_id _

/-- The maps of affine schemes compose. -/
theorem affineMap_comp {R R' R'' : SmoothAlgebra (A ⧸ G.I)} (g : R ⟶ R') (h : R' ⟶ R'') :
    affineMap (g ≫ h) = affineMap h ≫ affineMap g :=
  Spec.map_comp (CommRingCat.ofHom (SmoothAlgebra.map g).toRingHom)
    (CommRingCat.ofHom (SmoothAlgebra.map h).toRingHom)

namespace SmoothChart

variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

/-- Paper: Complete Definition II.3.5.1.1, p. 186. An arrow `(U, V) → (U', V')` is a map
`u : U' → U` over `X` with `u^*V ⊆ V'`. Arrows point in the direction of the maps on rings. By
`SmoothChart.hom_bijective` these are all such maps of schemes. -/
@[ext] structure Hom (C D : SmoothChart f) where
  labels : C.presentation ⟶ D.presentation
  point : affineMap labels.base ≫ C.point = D.point

/-- Paper: Complete Definition II.3.5.1.1, p. 186. The index category of the diagram of smooth
affine schemes over `X`, with arrows in the direction of rings. -/
instance instCategorySmoothChart : Category.{u} (SmoothChart f) where
  Hom := Hom
  id C := ⟨𝟙 _, (congrArg (· ≫ C.point) (affineMap_id C.presentation.R)).trans
    (Category.id_comp _)⟩
  comp {C D E} s t := ⟨s.labels ≫ t.labels, by
    have h := congrArg (· ≫ C.point) (affineMap_comp s.labels.base t.labels.base)
    exact h.trans ((Category.assoc _ _ _).trans ((congrArg _ s.point).trans t.point))⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

variable (f) in
/-- The presentation `(Γ(U, O_U), V)` underlying a chart `(U → X, V)`. -/
@[expose] def toPresentation : SmoothChart f ⥤ Presentation (A ⧸ G.I) where
  obj C := C.presentation
  map s := s.labels
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Composition of the maps `U → X` with `h : X → Y`:
the chart `(U → X, V)` goes to `(U → X → Y, V)`, with the same `U` and the same `V`. -/
@[expose] def postcompose (h : X ⟶ Y) (w : h ≫ g = f) : SmoothChart f ⥤ SmoothChart g where
  obj C := ⟨C.presentation, C.point ≫ h, by rw [Category.assoc, w, C.structural]⟩
  map s := ⟨s.labels, by rw [← Category.assoc, s.point]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (f) in
/-- Paper: Complete Theorem II.3.5.1.2, p. 187. For `X` smooth over `A₀`, the affine étale charts
`(U, V)` over `X` of the site `𝒫_fac(X/A)` are among the smooth affine schemes over `X`. -/
@[expose] def ofEtale [Smooth f] : Chart f ⥤ SmoothChart f where
  obj C := ⟨(Chart.toPresentation (f := f)).obj C, C.U.hom, (chartScalars_map f C.U).symm⟩
  map s := ⟨(Chart.toPresentation (f := f)).map s, EtaleChart.affineEtale_w s.base⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- On the affine étale charts the underlying presentation is the one of `Chart.toPresentation`, so
the rings `B^a_{U,V,r}` are those of the site (`level_toPresentation`). -/
theorem ofEtale_toPresentation [Smooth f] :
    ofEtale f ⋙ toPresentation f = Chart.toPresentation := by rfl

/-- Composition with `h : X → Y` does not change the underlying presentations. -/
theorem postcompose_toPresentation (h : X ⟶ Y) (w : h ≫ g = f) :
    postcompose h w ⋙ toPresentation g = toPresentation f := by rfl

private theorem sw325_07_affineMap_iso {V W : Presentation (A ⧸ G.I)} (t : V ≅ W) :
    affineMap t.inv.base ≫ affineMap t.hom.base = 𝟙 _ :=
  (affineMap_comp t.hom.base t.inv.base).symm.trans
    ((congrArg (fun z : V ⟶ V => affineMap z.base) t.hom_inv_id).trans (affineMap_id V.R))

/-- A chart can be transported along an isomorphism of presentations. -/
private theorem sw325_07_exists_transport (C : SmoothChart f) {V : Presentation (A ⧸ G.I)}
    (t : C.presentation ≅ V) :
    ∃ (p : Spec (CommRingCat.of V.R.ring) ⟶ X)
      (hp : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) V.R.ring))),
      Nonempty (C ≅ ⟨V, p, hp⟩) := by
  have hp : (affineMap t.hom.base ≫ C.point) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) V.R.ring)) := by
    rw [Category.assoc, C.structural]
    exact (Spec.map_comp _ _).symm.trans (congrArg (fun z => Spec.map (CommRingCat.ofHom z))
      (RingHom.ext fun x => (SmoothAlgebra.map t.hom.base).commutes x))
  refine ⟨_, hp, ⟨⟨⟨t.hom, rfl⟩, ⟨t.inv, ?_⟩, Hom.ext t.hom_inv_id, Hom.ext t.inv_hom_id⟩⟩⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ C.point)
    (sw325_07_affineMap_iso t)).trans (Category.id_comp _))

/-- The smooth charts over `X` form an essentially small category. -/
instance instEssentiallySmallSmoothChart : EssentiallySmall.{u} (SmoothChart f) := by
  let e := equivSmallModel.{u} (Presentation (A ⧸ G.I))
  let s (x : Σ x : SmallModel.{u} (Presentation (A ⧸ G.I)),
      {p : Spec (CommRingCat.of (e.inverse.obj x).R.ring) ⟶ X //
        p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) (e.inverse.obj x).R.ring))}) :
      SmoothChart f := ⟨e.inverse.obj x.1, x.2.val, x.2.property⟩
  rw [essentiallySmall_iff]
  refine ⟨small_of_surjective (f := fun x => toSkeleton (s x)) fun y => ?_, inferInstance⟩
  obtain ⟨p, hp, ⟨t⟩⟩ := sw325_07_exists_transport ((fromSkeleton _).obj y)
    (e.unitIso.app ((fromSkeleton _).obj y).presentation)
  exact ⟨⟨_, p, hp⟩, toSkeleton_eq_iff.mpr ⟨t.symm⟩⟩

/-- Paper: Complete Definition II.3.5.1.1, p. 186. The arrows `(U, V) → (U', V')` are exactly the
maps of schemes `u : U' → U` over `X` with `u^*V ⊆ V'`. -/
theorem hom_bijective (C D : SmoothChart f) : Function.Bijective
    (fun t : C ⟶ D => (⟨affineMap t.labels.base, t.point, fun v hv => by
      rw [affineMap, Spec.preimage_map]; exact t.labels.labels v hv⟩ :
      {p : Spec (CommRingCat.of D.presentation.R.ring) ⟶
          Spec (CommRingCat.of C.presentation.R.ring) //
        p ≫ C.point = D.point ∧
          ∀ v ∈ C.presentation.V, (Spec.preimage p).hom v ∈ D.presentation.V})) := by
  constructor
  · intro t t' e
    have h : affineMap t.labels.base = affineMap t'.labels.base := congrArg Subtype.val e
    have h₁ : (SmoothAlgebra.map t.labels.base).toRingHom =
        (SmoothAlgebra.map t'.labels.base).toRingHom :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    refine Hom.ext (Presentation.Hom.ext (ObjectProperty.hom_ext _ (CommAlgCat.hom_ext
      (AlgHom.ext fun x => ?_))))
    exact RingHom.congr_fun h₁ x
  · rintro ⟨p, hp, hV⟩
    have hs : p ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (A ⧸ G.I) C.presentation.R.ring)) =
          Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) D.presentation.R.ring)) := by
      rw [← C.structural, ← D.structural, ← hp, Category.assoc]
    have hr : (Spec.preimage p).hom.comp (algebraMap (A ⧸ G.I) C.presentation.R.ring) =
        algebraMap (A ⧸ G.I) D.presentation.R.ring := by
      refine congrArg CommRingCat.Hom.hom (Spec.map_injective ?_ :
        CommRingCat.ofHom (algebraMap (A ⧸ G.I) C.presentation.R.ring) ≫ Spec.preimage p =
          CommRingCat.ofHom (algebraMap (A ⧸ G.I) D.presentation.R.ring))
      rw [Spec.map_comp, Spec.map_preimage, hs]
    let u : C.presentation.R ⟶ D.presentation.R := ObjectProperty.homMk
      (CommAlgCat.ofHom { (Spec.preimage p).hom with commutes' := RingHom.congr_fun hr })
    have hu : affineMap u = p := Spec.map_preimage p
    exact ⟨⟨⟨u, hV⟩, (congrArg (· ≫ C.point) hu).trans hp⟩, Subtype.ext hu⟩

/-- Paper: Complete Definition II.3.5.1.1, p. 186. Every smooth affine `A₀`-scheme `U` with an
`A₀`-map `p : U → X` and a finite set `V` of generators of `Γ(U, O_U)` over `A₀` is an object of
`SmoothChart f`, up to an isomorphism over `X` which identifies the generating sets. -/
theorem exists_iso_of_isAffine (U : Scheme.{u}) [IsAffine U]
    (s : U ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth s] (p : U ⟶ X) (hp : p ≫ f = s)
    (V : Finset Γ(U, ⊤)) (hV : Function.Surjective (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv ≫ s.appTop).hom
      (Subtype.val : V → Γ(U, ⊤)))) :
    ∃ (C : SmoothChart f) (e : U ≅ Spec (CommRingCat.of C.presentation.R.ring)),
      e.hom ≫ C.point = p ∧ ∀ x : C.presentation.R.ring, x ∈ C.presentation.V ↔
        ((Scheme.ΓSpecIso (CommRingCat.of C.presentation.R.ring)).inv ≫ e.hom.appTop).hom x ∈
          V := by
  let φ : A ⧸ G.I →+* Γ(U, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv ≫ s.appTop).hom
  have hφ : U.isoSpec.inv ≫ s = Spec.map (CommRingCat.ofHom φ) := by
    have h := Scheme.isoSpec_inv_naturality s
    rw [Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
    exact h.symm
  have hsm : φ.Smooth := by
    have h : Smooth (Spec.map (CommRingCat.ofHom φ)) := hφ ▸ inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).1 h
  let _ : Algebra (A ⧸ G.I) Γ(U, ⊤) := φ.toAlgebra
  have hal : Algebra.Smooth (A ⧸ G.I) Γ(U, ⊤) := hsm
  let R : SmoothAlgebra (A ⧸ G.I) := ⟨CommAlgCat.of (A ⧸ G.I) Γ(U, ⊤), hal⟩
  refine ⟨⟨⟨R, V, hV⟩, U.isoSpec.inv ≫ p, ?_⟩, U.isoSpec, ?_, fun x => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hp).trans hφ)
  · exact U.isoSpec.hom_inv_id_assoc p
  · have h : (Scheme.ΓSpecIso Γ(U, ⊤)).inv ≫ U.isoSpec.hom.appTop = 𝟙 _ := by
      rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
    have hx : ((Scheme.ΓSpecIso Γ(U, ⊤)).inv ≫ U.isoSpec.hom.appTop).hom x = x :=
      congrArg (fun z : Γ(U, ⊤) ⟶ Γ(U, ⊤) => z.hom x) h
    exact (iff_of_eq (congrArg (· ∈ V) hx)).symm

end SmoothChart

/-! ### The complex `P_A(X)` and its pullbacks -/

section Cohomology

variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Definition II.3.5.1.1, p. 186. The diagram `(U, V) ↦ Tot(ℰ^•_{U,V})` on the
smooth affine schemes over `X`, after coefficient completion. -/
@[expose] def smoothDiagram : CochainComplex.Plus (SmoothChart f ⥤ ModuleCat.{u} A) :=
  (reindex A (SmoothChart.toPresentation f)).mapCochainComplexPlus.obj (completedCochains N k)

/-- Paper: Complete Definition II.3.5.1.1, p. 186. (II.3.5.1.1) The complex
`P_A(X) = R lim_{(U,V)} Tot(ℰ^•_{U,V})`, over all smooth affine `A₀`-schemes `U` with an `A₀`-map to
`X` and all finite generating sets `V`, as an object of `D⁺(A)`. Deviation (generality): `f` is any
morphism to `Spec (A/I)`; the paper takes `X` smooth over `A₀`, as in `smooth_pullback`. -/
@[expose] def smoothCohomology : DerivedCategory.Plus (ModuleCat.{u} A) :=
  (derivedLimit A (SmoothChart f)).obj (DerivedCategory.Plus.Q.obj (smoothDiagram f N k))

variable {f}

/-- Paper: Complete Definition II.3.5.1.1, p. 186. "Thus if `X → Y` is a morphism of smooth
`A₀`-schemes, composition gives `U → Y` with the same `V`, and we can restrict the diagram for `Y`
to the one for `X`." -/
theorem smoothDiagram_postcompose (h : X ⟶ Y) (w : h ≫ g = f) :
    (reindex A (SmoothChart.postcompose h w)).mapCochainComplexPlus.obj (smoothDiagram g N k) =
      smoothDiagram f N k := by rfl

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The pullback `P_A(Y) → P_A(X)` along an arbitrary
`A₀`-map `h : X → Y`: the map of derived limits given by the functor `(U → X, V) ↦ (U → X → Y, V)`
of index categories, along which the diagram of `Y` restricts to the diagram of `X`
(`smoothDiagram_postcompose`). It is characterized in `smooth_pullback`. -/
@[expose] def smoothPullback (h : X ⟶ Y) (w : h ≫ g = f) :
    smoothCohomology g N k ⟶ smoothCohomology f N k :=
  (limitPullback A (SmoothChart.postcompose h w)).app (smoothDiagram g N k)

/-- The pullback restricts compatible families: on the ordinary limit of the diagram of `Y` it is
restriction to the charts `(U → X → Y, V)`, followed by the map to the derived limit. -/
theorem smoothPullback_unit (h : X ⟶ Y) (w : h ≫ g = f) :
    (lim : (SmoothChart g ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app
        (smoothDiagram g N k) ≫ smoothPullback N k h w =
      DerivedCategory.Plus.Q.map ((limitRestriction (V := ModuleCat.{u} A)
          (SmoothChart.postcompose h w)).mapCochainComplexPlus.app (smoothDiagram g N k)) ≫
        (lim : (SmoothChart f ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app
          (smoothDiagram f N k) :=
  NatTrans.congr_app (limitPullback_fac A (SmoothChart.postcompose h w)) (smoothDiagram g N k)

variable (f) in
/-- Paper: Complete Definition II.3.5.1.1, p. 186. The projection `P_A(X) → Tot(ℰ^•_{U,V})` to the
chart `C = (U → X, V)`. The target depends only on `(U, V)`. -/
@[expose] def chartProjection (C : SmoothChart f) :
    smoothCohomology f N k ⟶ DerivedCategory.Plus.Q.obj
      ((valueAt A _ C.presentation).mapCochainComplexPlus.obj (completedCochains N k)) :=
  (limitProjection A C).app (smoothDiagram f N k)

/-- The pullback along `h : X → Y`, projected to the chart `(U → X, V)`, is the projection to the
chart `(U → X → Y, V)`. -/
theorem smoothPullback_chartProjection (h : X ⟶ Y) (w : h ≫ g = f) (C : SmoothChart f) :
    smoothPullback N k h w ≫ chartProjection f N k C =
      chartProjection g N k ((SmoothChart.postcompose h w).obj C) :=
  NatTrans.congr_app (limitPullback_projection A (SmoothChart.postcompose h w) C)
    (smoothDiagram g N k)

end Cohomology

/-! ### The theorem -/

section Clause

/-- The category of smooth schemes over `S`, with all maps of `S`-schemes as morphisms. -/
@[expose] def SmoothOver (S : Scheme.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun U : Over S => Smooth U.hom)

/-- Morphisms of `SmoothOver S` are arbitrary maps of `S`-schemes. -/
instance instCategorySmoothOver (S : Scheme.{u}) : Category.{u} (SmoothOver S) :=
  inferInstanceAs (Category.{u} (ObjectProperty.FullSubcategory (fun U : Over S => Smooth U.hom)))

namespace SmoothOver

variable {S : Scheme.{u}}

/-- The underlying scheme. -/
@[expose] def scheme (X : SmoothOver S) : Scheme.{u} := X.obj.left

/-- The structure map to `S`. -/
@[expose] def structureMap (X : SmoothOver S) : X.scheme ⟶ S := X.obj.hom

/-- The structure map is smooth. -/
theorem smooth (X : SmoothOver S) : Smooth X.structureMap := X.property

/-- The map of schemes underlying a morphism. -/
@[expose] def map {X Y : SmoothOver S} (h : X ⟶ Y) : X.scheme ⟶ Y.scheme := h.hom.left

/-- Morphisms commute with the structure maps. -/
theorem map_structureMap {X Y : SmoothOver S} (h : X ⟶ Y) :
    map h ≫ Y.structureMap = X.structureMap := Over.w h.hom

end SmoothOver

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Clause 2: "Composition of the maps `U → X` with
`X → Y` gives functorial pullbacks for arbitrary maps of smooth `A₀`-schemes", existence of the
pullback. For every map `h : X → Y` of smooth `A₀`-schemes the pullback
`smoothPullback : P_A(Y) ⟶ P_A(X)` is the map obtained by composing the charts with `h`:

1. for every smooth affine `U → X` with a finite generating set `V`, its component in
   `Tot(ℰ^•_{U,V})` is the component of `P_A(Y)` at `(U → X → Y, V)`;
2. it is the value at the diagram of `Y` of a natural transformation
   `R lim_{(U → Y, V)} K ⟶ R lim_{(U → X, V)} K(U → X → Y, V)` in the diagram `K`, and this
   transformation is the only one which on compatible families is restriction to the charts
   `(U → X → Y, V)`.

Here `h` is an arbitrary morphism of `SmoothOver (Spec A₀)`; it need not be étale or smooth, and `X`
and `Y` need not be affine, separated or quasi-compact. The compatibility of the pullbacks with
composition of maps is the next clause of the theorem. -/
theorem smooth_pullback {X Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))} (h : X ⟶ Y) :
    (∀ C : SmoothChart X.structureMap,
      smoothPullback N k (SmoothOver.map h) (SmoothOver.map_structureMap h) ≫
          chartProjection X.structureMap N k C =
        chartProjection Y.structureMap N k ((SmoothChart.postcompose (SmoothOver.map h)
          (SmoothOver.map_structureMap h)).obj C)) ∧
    ∃! t : DerivedCategory.Plus.Q ⋙ derivedLimit A (SmoothChart Y.structureMap) ⟶
        (reindex A (SmoothChart.postcompose (SmoothOver.map h)
          (SmoothOver.map_structureMap h))).mapCochainComplexPlus ⋙
          DerivedCategory.Plus.Q ⋙ derivedLimit A (SmoothChart X.structureMap),
      (lim : (SmoothChart Y.structureMap ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit ≫ t =
        familyRestriction A _ ∧
      t.app (smoothDiagram Y.structureMap N k) =
        smoothPullback N k (SmoothOver.map h) (SmoothOver.map_structureMap h) :=
  ⟨smoothPullback_chartProjection N k _ _, limitPullback A _,
    ⟨limitPullback_fac A _, rfl⟩, fun _ ht => limitPullback_unique A _ ht.1⟩

end Clause

/-! ### Non-vacuity -/

section Witness

/-- A map of complexes is nonzero in the derived category if it is nonzero on a cocycle of degree
zero and its target vanishes in degree `-1`. -/
private theorem sw325_07_Q_map_ne_zero {K L : CochainComplex.Plus (ModuleCat.{u} A)} (φ : K ⟶ L)
    (hL : IsZero (L.obj.X (-1))) (x : ModuleCat.of A A ⟶ K.obj.X 0)
    (hx : x ≫ K.obj.d 0 1 = 0) (hne : x ≫ φ.hom.f 0 ≠ 0) :
    DerivedCategory.Plus.Q.map φ ≠ 0 := by
  intro h
  have h₁ : DerivedCategory.Q.map φ.hom = 0 := congrArg DerivedCategory.Plus.ι.map h
  have h₂ : HomologicalComplex.homologyMap φ.hom 0 = 0 := by
    have h := DerivedCategory.homologyFunctorFactors_hom_naturality φ.hom 0
    rw [h₁, Functor.map_zero, zero_comp] at h
    exact (cancel_epi ((DerivedCategory.homologyFunctorFactors
      (ModuleCat.{u} A) 0).hom.app K.obj)).mp (h.symm.trans comp_zero.symm)
  have hx' : (x ≫ φ.hom.f 0) ≫ L.obj.d 0 1 = 0 := by
    rw [Category.assoc, φ.hom.comm, reassoc_of% hx, zero_comp]
  have h01 : (ComplexShape.up ℤ).next 0 = 1 := by simp
  have hp : (ComplexShape.up ℤ).prev 0 = -1 := by simp
  have h₃ : K.obj.liftCycles x 1 h01 hx ≫ HomologicalComplex.cyclesMap φ.hom 0 ≫
      L.obj.homologyπ 0 = 0 := by
    rw [← HomologicalComplex.homologyπ_naturality, h₂, comp_zero, comp_zero]
  have : Mono (L.obj.homologyπ 0) := by
    have := L.obj.isIso_homologyπ (-1) 0 hp (hL.eq_of_src _ _)
    infer_instance
  have h₄ : K.obj.liftCycles x 1 h01 hx ≫ HomologicalComplex.cyclesMap φ.hom 0 = 0 := by
    rw [← cancel_mono (L.obj.homologyπ 0), Category.assoc, h₃, zero_comp]
  refine hne ?_
  have h₅ := congrArg (· ≫ L.obj.iCycles 0) h₄
  simpa only [Category.assoc, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.liftCycles_i_assoc, zero_comp] using h₅

/-- The constants `A → Tot⁰`, for a diagram of cosimplicial `A`-algebras. -/
private def sw325_07_unit {D : Type*} [Category* D]
    (F : D ⥤ CosimplicialObject (CommAlgCat.{u} A)) :
    (Functor.const D).obj (ModuleCat.of A A) ⟶
      (normalizedCochains (F ⋙ cosimplicialModule)).X 0 where
  app C := ModuleCat.ofHom ((Algebra.linearMap A ((F.obj C).obj (.mk 0))).codRestrict
    (Foundations.ChartSite.cosimplicialNormSubmodule ((F ⋙ cosimplicialModule).obj C) 0)
      (fun _ => trivial))
  naturality _ _ g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => Subtype.ext ?_)
    exact (((F.map g).app (.mk 0)).hom.commutes a).symm

private theorem sw325_07_cofaceSum_zero (M : CosimplicialObject (ModuleCat.{u} A))
    (x : M.obj (.mk 0)) (y : M.obj (.mk 1))
    (h : ∀ i : Fin 2, (M.map (SimplexCategory.δ i)).hom x = y) :
    Foundations.ChartSite.cosimplicialCofaceSum M 0 x = 0 := by
  rw [Foundations.ChartSite.cosimplicialCofaceSum, LinearMap.sum_apply, Fin.sum_univ_two,
    LinearMap.smul_apply, LinearMap.smul_apply, h 0, h 1]
  simp

private theorem sw325_07_extend_d {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C]
    (P : CochainComplex C ℕ) {B : C} (x : B ⟶ P.X 0) (hx : x ≫ P.d 0 1 = 0) :
    (x ≫ (P.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).inv) ≫
      (P.extend ComplexShape.embeddingUpNat).d 0 1 = 0 := by
  rw [P.extend_d_eq ComplexShape.embeddingUpNat (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl,
    Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hx, zero_comp]

private theorem sw325_07_app_ne_zero {D : Type*} [Category* D]
    {K L L' : D ⥤ ModuleCat.{u} A} (x : K ⟶ L) (e : L' ≅ L) (c : D) (h : x.app c ≠ 0) :
    (x ≫ e.inv).app c ≠ 0 := by
  intro h₀
  refine h ?_
  rw [← cancel_mono (e.inv.app c), zero_comp]
  exact h₀

private theorem sw325_07_unit_d {D : Type*} [Category* D]
    (F : D ⥤ CosimplicialObject (CommAlgCat.{u} A)) :
    sw325_07_unit F ≫ (normalizedCochains (F ⋙ cosimplicialModule)).d 0 1 = 0 := by
  refine NatTrans.ext (funext fun C => ModuleCat.hom_ext (LinearMap.ext fun a => Subtype.ext ?_))
  exact (normalizedCochains_d (F ⋙ cosimplicialModule) C 0 _).trans
    (sw325_07_cofaceSum_zero _ _ (algebraMap A ((F.obj C).obj (.mk 1)) a)
      fun i => ((F.obj C).map (SimplexCategory.δ i)).hom.commutes a)

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- The constants in degree zero of `Tot(ℰ^•_{U,V})`, naturally in `(U, V)`. -/
private def sw325_07_constants : (Functor.const (Presentation (A ⧸ G.I))).obj (ModuleCat.of A A) ⟶
    (completedCochains N k).obj.X 0 :=
  sw325_07_unit (completedCoefficients N k) ≫
    ((normalizedCochains (completedCoefficients N k ⋙ cosimplicialModule)).extendXIso
      ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).inv

private theorem sw325_07_constants_d :
    sw325_07_constants N k ≫ (completedCochains N k).obj.d 0 1 = 0 :=
  sw325_07_extend_d _ _ (sw325_07_unit_d (completedCoefficients N k))

private theorem sw325_07_constants_app (V : Presentation (A ⧸ G.I))
    (hV : Nontrivial (((completedCoefficients N k).obj V).obj (.mk 0))) :
    (sw325_07_constants N k).app V ≠ 0 := by
  refine sw325_07_app_ne_zero (sw325_07_unit (completedCoefficients N k)) _ V fun h => ?_
  have h₃ := congrArg Subtype.val (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : A))
  exact one_ne_zero (α := ((completedCoefficients N k).obj V).obj (.mk 0))
    ((map_one (algebraMap A (((completedCoefficients N k).obj V).obj (.mk 0)))).symm.trans h₃)

/-- Non-vacuity of `smoothPullback`: the pullback is nonzero as soon as some chart `(U → X, V)` has
a nonzero ring `ℰ^0_{U,V}`, since it carries the constant family `1` to the constant family `1`. -/
theorem smoothPullback_ne_zero {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (h : X ⟶ Y) (w : h ≫ g = f) (C : SmoothChart f)
    (hC : Nontrivial (((completedCoefficients N k).obj C.presentation).obj (.mk 0))) :
    smoothPullback N k h w ≠ 0 := by
  intro h₀
  let D := (SmoothChart.postcompose h w).obj C
  have h₁ : chartProjection g N k D = 0 :=
    (smoothPullback_chartProjection N k h w C).symm.trans
      ((congrArg (· ≫ chartProjection f N k C) h₀).trans zero_comp)
  have h₂ := NatTrans.congr_app (limitProjection_fac A D) (smoothDiagram g N k)
  have h₃ : DerivedCategory.Plus.Q.map
      ((limitValue A D).mapCochainComplexPlus.app (smoothDiagram g N k)) = 0 :=
    h₂.symm.trans ((congrArg (_ ≫ ·) h₁).trans comp_zero)
  let u : (Functor.const (SmoothChart g)).obj (ModuleCat.of A A) ⟶ (smoothDiagram g N k).obj.X 0 :=
    Functor.whiskerLeft (SmoothChart.toPresentation g) (sw325_07_constants N k)
  have hu : u ≫ (smoothDiagram g N k).obj.d 0 1 = 0 :=
    congrArg (Functor.whiskerLeft (SmoothChart.toPresentation g)) (sw325_07_constants_d N k)
  let x : ModuleCat.of A A ⟶ lim.obj ((smoothDiagram g N k).obj.X 0) := limit.lift _ ⟨_, u⟩
  refine sw325_07_Q_map_ne_zero _ ?_ x ?_ ?_ h₃
  · refine (valueAt A _ C.presentation).map_isZero ?_
    exact HomologicalComplex.isZero_extend_X _ _ _ (by simp)
  · refine limit.hom_ext fun E => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (limMap_π _ E)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (limit.lift_π _ E)).trans ?_)))
    exact (NatTrans.congr_app hu E).trans zero_comp.symm
  · intro hx
    exact sw325_07_constants_app N k C.presentation hC ((limit.lift_π _ D).symm.trans hx)

private theorem sw325_07_precision_nontrivial {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
    [Smooth f] (C : Chart f) (hC : Nontrivial C.U.left.unop) :
    Nontrivial (PrecisionLevel N k ((Chart.toPresentation (f := f)).obj C) 0 1 1) := by
  obtain ⟨e, he⟩ := level_one N k C 0
  refine Ideal.Quotient.nontrivial_iff.mpr fun h => ?_
  have hle : precisionIdeal N k ((Chart.toPresentation (f := f)).obj C) 0 1 1 ≤
      RingHom.ker e.toRingHom := by
    refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
    have ha' : a ∈ G.I := (pow_one G.I).le ha
    refine (he (algebraMap A _ a)).trans ?_
    refine (MvPolynomial.eval₂_C _ _ a).trans ?_
    exact (congrArg (chartScalars f C.U) (Ideal.Quotient.eq_zero_iff_mem.mpr ha')).trans
      (map_zero _)
  have h1 := hle ((Ideal.eq_top_iff_one _).mp h)
  exact one_ne_zero ((map_one e).symm.trans h1)

/-- The ring `ℰ^0_{U,V}` of an affine étale chart of a smooth `X` is nonzero if `U` is nonempty. -/
theorem completedCoefficients_nontrivial {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
    [Smooth f] (C : Chart f) (hC : Nontrivial C.U.left.unop) :
    Nontrivial (((completedCoefficients N k).obj
      ((Chart.toPresentation (f := f)).obj C)).obj (.mk 0)) := by
  have h := sw325_07_precision_nontrivial N k C hC
  exact @RingHom.domain_nontrivial _ _ _ _ (limit.π ((Functor.curry.obj (precisionLevels N k)).obj
    ((Chart.toPresentation (f := f)).obj C, .mk 0))
      (OrderDual.toDual 1, OrderDual.toDual 1)).hom.toRingHom h

private theorem sw325_07_line_smooth (B : Type u) [CommRing B] :
    Smooth (Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B))) := by
  refine (HasRingHomProperty.Spec_iff (P := @Smooth)).2 ?_
  exact RingHom.smooth_algebraMap.2 (⟨inferInstance, inferInstance⟩ :
    Algebra.Smooth B (Polynomial B))

private theorem sw325_07_zero_not_etale (B : Type u) [CommRing B] [Nontrivial B] :
    ¬ Etale (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : B)))) := by
  intro h
  have hp : Flat (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : B)))) := inferInstance
  have hf : (Polynomial.evalRingHom (0 : B)).Flat := (HasRingHomProperty.Spec_iff (P := @Flat)).1 hp
  let _ : Algebra (Polynomial B) B := (Polynomial.evalRingHom (0 : B)).toAlgebra
  have hm : Module.Flat (Polynomial B) B := hf
  have hX : IsSMulRegular (Polynomial B) (Polynomial.X : Polynomial B) :=
    Polynomial.monic_X.isRegular.left
  have hr := hX.of_flat (S := B)
  refine one_ne_zero (α := B) (hr ?_)
  change Polynomial.eval 0 Polynomial.X • (1 : B) = Polynomial.eval 0 Polynomial.X • (0 : B)
  rw [Polynomial.eval_X, zero_smul, zero_smul]

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Non-vacuity of clause 2 on an instance outside the
étale case: for `A = ℤ[q]`, `I = (q - 1)`, the cyclotomic prism of Example II.1.2.2.1, and the zero
section `h : Spec A₀ → 𝔸¹_{A₀}`, a map of smooth `A₀`-schemes which is not étale, the pullback
`P_A(𝔸¹) → P_A(Spec A₀)` is nonzero. In particular both cohomologies are nonzero. -/
theorem smooth_pullback_witness (k : ADIV.AllOrders.Choice) :
    ∃ (G : ADIV.AllOrders.Prism (Polynomial ℤ)) (N : ADIV.AllOrders.Normalized G)
      (X Y : SmoothOver (Spec (CommRingCat.of (Polynomial ℤ ⧸ G.I)))) (h : X ⟶ Y),
      G.I = Ideal.span {(Polynomial.X - 1 : Polynomial ℤ)} ∧ ¬ Etale (SmoothOver.map h) ∧
        smoothPullback N k (SmoothOver.map h) (SmoothOver.map_structureMap h) ≠ 0 := by
  obtain ⟨G, hJ, -, ⟨N⟩⟩ := exists_cyclotomicPrism
  have hI : G.I = Ideal.span {(Polynomial.X - 1 : Polynomial ℤ)} := by
    rw [← G.J_one, hJ 1, Polynomial.cyclotomic_one]
  have hB : Nontrivial (Polynomial ℤ ⧸ G.I) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun h => ?_
    have h₁ : (1 : Polynomial ℤ) ∈ Ideal.span {(Polynomial.X - 1 : Polynomial ℤ)} :=
      hI ▸ (Ideal.eq_top_iff_one _).mp h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h₁
    simpa using congrArg (Polynomial.eval 1) hc
  let B := Polynomial ℤ ⧸ G.I
  let S := Spec (CommRingCat.of B)
  let X : SmoothOver S := ⟨Over.mk (𝟙 S), inferInstanceAs (Smooth (𝟙 S))⟩
  let Y : SmoothOver S := ⟨Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* _))),
    sw325_07_line_smooth B⟩
  let z : S ⟶ Spec (CommRingCat.of (Polynomial B)) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : B)))
  have hz : z ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* _)) = 𝟙 S := by
    rw [← Spec.map_comp]
    refine (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b => ?_))).trans (Spec.map_id _)
    exact Polynomial.eval_C
  let h : X ⟶ Y := ObjectProperty.homMk (Over.homMk z hz)
  have : Smooth X.structureMap := X.smooth
  obtain ⟨C, hC⟩ := exists_chart (f := X.structureMap) (AffineEtale.whole (CommRingCat.of B))
  have hn : Nontrivial C.U.left.unop := by
    rw [hC]
    exact hB
  exact ⟨G, N, X, Y, h, hI, sw325_07_zero_not_etale B, smoothPullback_ne_zero N k _ _
    ((SmoothChart.ofEtale X.structureMap).obj C) (completedCoefficients_nontrivial N k C hn)⟩

end Witness

end Charts

end Masullo.PartII.Chapter3.CompletedFunctoriality
