module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Fractions
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Analytic
public import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# The additive Frobenius fibre on the formal étale site

We use the injective resolution model of the derived slice sections defining
`deltaEtPre`. Both resolutions below live on the pointed flat site. In particular
there is one diagram of cochains on the entire formal étale site. Localization,
cones and the final exact sheafification act on that diagram.

The scalar twist of an injective resolution is a resolution but need not consist
of injectives. We retain its comparison with a resolution of the twist. For a
span A → C ← B → A representing φ (the middle arrow is a quasi-isomorphism),
the homotopy equalizer is the fibre of (a,b) ↦ (a − u b, v b − f a). This
keeps the comparison on the level of complexes, including coefficient changes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}

section Twists

variable {R : Type u} [CommRing R] (σ : R →+* R)

theorem twistFamilyMap {B C D : Type u} [SmallCategory B] [SmallCategory C]
    [SmallCategory D] {a : C ⥤ B} {b : D ⥤ B} (M : B ⥤ ModuleCat.{u} R)
    (f : C ⥤ D) (hf : f ⋙ b = a) :
    let T := ModuleCat.restrictScalars.{u} σ
    familyMap (M ⋙ T) f hf ≫ (preservesLimitIso T (a ⋙ M)).inv =
      (preservesLimitIso T (b ⋙ M)).inv ≫ T.map (familyMap M f hf) := by
  subst a
  dsimp only
  simp only [familyMap, eqToHom_refl, Category.comp_id]
  apply (cancel_mono (preservesLimitIso (ModuleCat.restrictScalars σ) (f ⋙ b ⋙ M)).hom).mp
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply limit.hom_ext
  intro j
  erw [limit.pre_π, Category.assoc, Category.assoc, preservesLimitIso_hom_π,
    ← Functor.map_comp, limit.pre_π, preservesLimitIso_inv_π]
  rfl

theorem twistFamilyNat {C : Type u} [SmallCategory C] {F G : C ⥤ ModuleCat.{u} R} (v : F ⟶ G) :
    let T := ModuleCat.restrictScalars.{u} σ
    lim.map (Functor.whiskerRight v T) ≫ (preservesLimitIso T G).inv =
      (preservesLimitIso T F).inv ≫ T.map (lim.map v) := by
  dsimp only
  apply (cancel_mono (preservesLimitIso (ModuleCat.restrictScalars σ) G).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply limit.hom_ext
  intro j
  erw [lim_map, limMap_π, Category.assoc, Category.assoc, preservesLimitIso_hom_π,
    ← Functor.map_comp, lim_map, limMap_π, Functor.map_comp, preservesLimitIso_inv_π_assoc]
  rfl

variable (X : PadicFormalTarget P)


theorem modelTriangle {V W : AsSmall.{u+1} (Over X)} (f : V ⟶ W) :
    (siteMap f.down.left).op ⋙ (siteMap (ULift.down W).hom).op =
      (siteMap (ULift.down V).hom).op := by
  exact (congrArg Functor.op (siteMap_comp f.down.left (ULift.down W).hom)).symm.trans
    (congrArg (fun g => (siteMap g).op) (Over.w f.down))

/-- Compatible families for arbitrary formal models over X. This provides
restriction to integral models of analytic charts before sheafification. -/
@[expose] def modelFamilies (R : Type (u+1)) [CommRing R]
    (M : Sheaf (flatTopology P X) (ModuleCat.{u+1} R)) :
    (AsSmall.{u+1} (Over X))ᵒᵖ ⥤ ModuleCat.{u+1} R where
  obj V := limit ((siteMap (ULift.down V.unop).hom).op ⋙ M.obj)
  map f := familyMap M.obj _ (modelTriangle X f.unop)
  map_id V := familyMap_id M.obj _ (modelTriangle X (𝟙 V).unop)
    (congrArg Functor.op (siteMap_id (ULift.down V.unop).left))
  map_comp f g := familyMap_comp M.obj _ _ _ (modelTriangle X g.unop) (modelTriangle X f.unop)
    (modelTriangle X (f ≫ g).unop)
    (congrArg Functor.op (siteMap_comp g.unop.down.left f.unop.down.left))

/-- Extension of the slice functor to all formal models. -/
@[expose] def modelSections (R : Type (u+1)) [CommRing R] :
    Sheaf (flatTopology P X) (ModuleCat.{u+1} R) ⥤
      (AsSmall.{u+1} (Over X))ᵒᵖ ⥤ ModuleCat.{u+1} R where
  obj := modelFamilies X R
  map v :=
    { app := fun V => lim.map (Functor.whiskerLeft (siteMap (ULift.down V.unop).hom).op v.hom)
      naturality := fun _ _ f => familyMap_naturality v.hom _ (modelTriangle X f.unop) }
  map_id M := by
    apply NatTrans.ext
    funext V
    exact lim.map_id ((siteMap (ULift.down V.unop).hom).op ⋙ M.obj)
  map_comp f g := by
    apply NatTrans.ext
    funext V
    exact lim.map_comp (Functor.whiskerLeft (siteMap (ULift.down V.unop).hom).op f.hom)
      (Functor.whiskerLeft (siteMap (ULift.down V.unop).hom).op g.hom)

instance instModelSectionsAdditive (R : Type (u+1)) [CommRing R] :
    (modelSections X R).Additive where
  map_add {M N} f g := by
    apply NatTrans.ext
    funext V
    exact lim.map_add (f := Functor.whiskerLeft (siteMap (ULift.down V.unop).hom).op f.hom)
      (g := Functor.whiskerLeft (siteMap (ULift.down V.unop).hom).op g.hom)

theorem modelSections_et (R : Type (u+1)) [CommRing R] :
    modelSections X R ⋙ (Functor.whiskeringLeft _ _ _).obj (formalModel X).op =
      sliceSections X R := by rfl

/-- Restriction of scalars commutes with the compatible families over each V. -/
@[expose] def twistFamilies (R : Type (u+1)) [CommRing R] (σ : R →+* R) :
    sheafCompose (flatTopology P X) (ModuleCat.restrictScalars.{u+1} σ) ⋙ modelSections X R ⟶
      modelSections X R ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars σ) where
  app M :=
    { app := fun V => (preservesLimitIso (ModuleCat.restrictScalars σ)
        ((siteMap (ULift.down V.unop).hom).op ⋙ M.obj)).inv
      naturality := fun _ _ f => twistFamilyMap σ M.obj _ (modelTriangle X f.unop) }
  naturality M N v := by
    apply NatTrans.ext
    funext V
    exact twistFamilyNat σ (Functor.whiskerLeft (siteMap (ULift.down V.unop).hom).op v.hom)

/-- The additive Laurent presheaf functor on prismatic coefficients. -/
@[expose] def laurentFamilies (R : Type (u+1)) [CommRing R] (S : Submonoid R) :=
  modelSections X R ⋙ (Functor.whiskeringRight _ _ _).obj (additiveLocalization S)

instance instLaurentFamiliesAdditive (R : Type (u+1)) [CommRing R] (S : Submonoid R) :
    (laurentFamilies X R S).Additive := by
  unfold laurentFamilies
  infer_instance

/-- Apply the semilinear denominator rule to every slice, naturally in V. -/
@[expose] def untwistFamilies (R : Type (u+1)) [CommRing R] (S : Submonoid R)
    (σ : R →+* R) (h : ∀ x ∈ S, σ x ∈ S) :
    sheafCompose (flatTopology P X) (ModuleCat.restrictScalars.{u+1} σ) ⋙
      laurentFamilies X R S ⟶ laurentFamilies X R S :=
  Functor.whiskerRight (twistFamilies X R σ)
    ((Functor.whiskeringRight _ _ _).obj (additiveLocalization S)) ≫
  Functor.whiskerLeft (modelSections X R)
    ((Functor.whiskeringRight _ _ _).map (untwistLocalization S σ h))

end Twists

section Resolution

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (T : C ⥤ C) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {M : C} (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M))

/-- Augmentation of the twisted resolution. -/
@[expose] def twistAugmentation :
    (CochainComplex.single₀ C).obj (T.obj M) ⟶
      (T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex :=
  (HomologicalComplex.singleMapHomologicalComplex T (.up ℕ) 0).inv.app M ≫
    (T.mapHomologicalComplex (.up ℕ)).map I.ι

instance instQuasiIsoTwistAugmentation : QuasiIso (twistAugmentation T I) := by
  unfold twistAugmentation
  infer_instance

/-- Comparison into an injective resolution of the twist, extending the identity. -/
@[expose] def twistComparison :
    (T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⟶ J.cocomplex :=
  (InjectiveResolution.exists_desc_of_quasiIso (𝟙 _) J (twistAugmentation T I)).choose

theorem twistComparison_comm :
    twistAugmentation T I ≫ twistComparison T I J = J.ι := by
  exact (InjectiveResolution.exists_desc_of_quasiIso (𝟙 _) J (twistAugmentation T I)).choose_spec.trans
    ((congrArg (· ≫ J.ι) ((CochainComplex.single₀ C).map_id _)).trans (Category.id_comp _))

/-- The relation presenting 1 − φ. The two components impose a = u b and
v b = f a, where v compares the twisted resolution to the resolved twist. -/
@[expose] def fixedDifferential (F : C ⥤ D) [F.Additive] (u : T ⋙ F ⟶ F) (φ : M ⟶ T.obj M) :
    let L := F.mapHomologicalComplex (.up ℕ)
    let A := L.obj I.cocomplex
    let B := L.obj ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)
    A ⊞ B ⟶ A ⊞ L.obj J.cocomplex :=
  let L := F.mapHomologicalComplex (.up ℕ)
  biprod.lift
    (biprod.fst - biprod.snd ≫ (u.mapHomologicalComplex (.up ℕ)).app I.cocomplex)
    (biprod.snd ≫ L.map (twistComparison T I J) -
      biprod.fst ≫ L.map (InjectiveResolution.desc φ J I))

end Resolution

section Reduction

variable {C : Type*} [Category* C] [Abelian C] {A B : CochainComplex C ℤ}

/-- Derived reduction of a chain map by the two-term resolution of ℤ/m. -/
@[expose] def reduceMap (m : ℕ) (f : A ⟶ B) :
    CochainComplex.mappingCone (m • 𝟙 A) ⟶ CochainComplex.mappingCone (m • 𝟙 B) :=
  CochainComplex.mappingCone.map _ _ f f (by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id])

/-- The reduction from mp to m has p on the source of multiplication and
the identity on its target. -/
@[expose] def coeffStep (p m : ℕ) (A : CochainComplex C ℤ) :
    CochainComplex.mappingCone ((m * p) • 𝟙 A) ⟶ CochainComplex.mappingCone (m • 𝟙 A) :=
  CochainComplex.mappingCone.map _ _ (p • 𝟙 _) (𝟙 _) (by
    rw [Category.comp_id, Preadditive.nsmul_comp, Category.id_comp, smul_smul, Nat.mul_comm])

theorem reduceMap_step (p m : ℕ) (f : A ⟶ B) :
    reduceMap (m * p) f ≫ coeffStep p m B = coeffStep p m A ≫ reduceMap m f := by
  unfold reduceMap coeffStep
  rw [← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
  simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp, Category.comp_id]

/-- The fibre after derived reduction. -/
@[expose] def finiteFibre (m : ℕ) (f : A ⟶ B) : CochainComplex C ℤ :=
  (CochainComplex.mappingCone (reduceMap m f))⟦(-1 : ℤ)⟧

/-- Coherent reduction on the Frobenius fibre itself. -/
@[expose] def finiteFibreStep (p m : ℕ) (f : A ⟶ B) :
    finiteFibre (m * p) f ⟶ finiteFibre m f :=
  (CochainComplex.mappingCone.map _ _ _ _ (reduceMap_step p m f))⟦(-1 : ℤ)⟧'

end Reduction

section Prismatic

variable (P : BP.{u} p) (X : PadicFormalTarget P)

local notation "A" => P.obj.carrier
local notation "J" => flatTopology P X

/-- Before localizing, the resolution used below represents the existing
prismatic presheaf on the entire formal étale category. -/
@[expose] def deltaEtPreResolution :
    deltaEtPre P X ≅ DerivedCategory.Q.obj
      ((((sliceSections X (ULift.{u+1} A)).mapHomologicalComplex (.up ℕ)).obj
        (InjectiveResolution.of (deltaO P X)).cocomplex).extend ComplexShape.embeddingUpNat) :=
  let I := InjectiveResolution.of (deltaO P X)
  let F := sliceSections X (ULift.{u+1} A)
  F.rightDerivedFunctorPlusInjectiveResolutionIso _ I.toCochainComplexResolution ≪≫
    DerivedCategory.Q.mapIso (F.mapExtendIso I.cocomplex ComplexShape.embeddingUpNat)

/-- Applying the two exact functors in `deltaEtA` to the resolution. -/
@[expose] def deltaEtAResolution :=
  (etChangeScalars P X).mapDerivedCategory.mapIso
    ((presheafToSheaf (JEt X) (ModuleCat.{u+1} (ULift.{u+1} A))).mapDerivedCategory.mapIso
      (deltaEtPreResolution P X))

/-- Frobenius-stable denominators at the universe of the test modules. -/
@[expose] def denominators : Submonoid (ULift.{u+1} P.obj.carrier) :=
  (finiteDenoms P.obj.prism).comap (ULift.ringEquiv (R := P.obj.carrier))

theorem frob_denominators (x : ULift.{u+1} P.obj.carrier) (hx : x ∈ denominators P) :
    (DeltaRing.frobenius p P.obj.carrier).ulift x ∈ denominators P :=
  frob_mem_finiteDenoms P.obj.prism (x := x.down) hx


section

variable {D : Type u} [SmallCategory D] (K : GrothendieckTopology D)
  {R : Type u} [CommRing R] (σ : R →+* R)

local instance instTwistNearbyAdd :
    (sheafCompose K (ModuleCat.restrictScalars.{u} σ)).Additive where
  map_add := by intros; rfl

local instance instTwistNearbyLim :
    PreservesFiniteLimits (sheafCompose K (ModuleCat.restrictScalars.{u} σ)) := by
  have := (Sheaf.adjunction K (ModuleCat.extendRestrictScalarsAdj.{u} σ)).isRightAdjoint
  infer_instance

local instance instTwistNearbyColim :
    PreservesFiniteColimits (sheafCompose K (ModuleCat.restrictScalars.{u} σ)) := by
  let U := ModuleCat.restrictScalars.{u} σ
  let e : Sheaf.composeAndSheafify K U ≅ sheafCompose K U :=
    Functor.isoWhiskerLeft (sheafCompose K U)
      (asIso (sheafificationAdjunction K (ModuleCat.{u} R)).counit)
  have := ((Sheaf.adjunction K (ModuleCat.restrictCoextendScalarsAdj.{u} σ)).ofNatIsoLeft e).isLeftAdjoint
  infer_instance

/-- Simultaneous additive model on all formal étale charts, with Frobenius
induced by the δ-ring maps of the pointed tests. -/
@[expose] def fixedPresheaf (r : ℕ+) :
    CochainComplex ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1}) ℤ :=
  let τ := (DeltaRing.frobenius p A).ulift.{u+1,u+1}
  let T := sheafCompose J (ModuleCat.restrictScalars.{u+1} τ)
  let I := InjectiveResolution.of (deltaO P X)
  let I' := InjectiveResolution.of (T.obj (deltaO P X))
  let h := untwistFamilies X _ (denominators P) τ (frob_denominators P)
  let f := fixedDifferential T I I' (laurentFamilies X _ (denominators P)) h (deltaOFrob P X)
  finiteFibre (p ^ r.val) (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)

end

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Derived reduction of the
localized prismatic complex and the additive fibre of 1 − φ, sheafified on
the full formal étale site. The multiplicative set is common to all charts
by `inverts_finiteDenoms_iff`. -/
@[expose] def fixedAt (_hs : SmoothPadic P X) (r : ℕ+) (_o : P.obj.prism.Orientation) :
    DerivedCategory (Sheaf (JEt X) AddCommGrpCat.{u+1}) :=
  (formalSheaf X).mapDerivedCategory.obj (DerivedCategory.Q.obj (fixedPresheaf P X r))

/-- The transition in common coordinates. Its effect on a representative
is `generatorChange`. -/
@[expose] def fixedTransition (hs : SmoothPadic P X) (r : ℕ+) (o o' : P.obj.prism.Orientation) :
    fixedAt P X hs r o ≅ fixedAt P X hs r o' := Iso.refl _

theorem fixedTransition_comp (hs : SmoothPadic P X) (r : ℕ+) (o o' o'' : P.obj.prism.Orientation) :
    fixedTransition P X hs r o o' ≪≫ fixedTransition P X hs r o' o'' =
      fixedTransition P X hs r o o'' := by
  apply Iso.ext
  exact Category.id_comp _

end Prismatic

end Masullo.Foundations.PrismaticSite
