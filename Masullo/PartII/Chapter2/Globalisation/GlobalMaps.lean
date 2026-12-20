module

public import Masullo.PartII.Chapter2.Globalisation.Cohomologies
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! # The two comparison maps to `C_A^et(X)` (§II.2.3.1, p. 164)

Complete, Part II, §II.2.3.1 'The complex on the étale site', p. 164.

The manuscript defines two maps before any reduction and for every normalized prism:

* `facToEt : C_A^fac(X) → C_A^et(X)`. On each chart `C_{H_A,V}(R)` is mapped to `C_{H_A}(R)` and
  then to the derived sections of `𝒞_{H_A}` over `U`. The limit of derived sections over the
  presentations is `C_A^et(X)`, since the projection `(U, V) ↦ U` is initial for limits.
* `zarToEt : C_A^Zar(X) → C_A^et(X)`, the map (II.2.3.1.2) given by the unit of étale
  sheafification.

Both are built on one fixed injective resolution of the complex of étale sheaves `𝒞_{H_A}`, whose
sections over the affine étale `U → X` are the derived sections of `𝒞_{H_A}` over `U`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Injective models of bounded below complexes -/

section InjectiveModel

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]

/-- A bounded below complex has a quasi-isomorphism to a bounded below complex of injectives. -/
theorem exists_injectiveModel (K : CochainComplex.Plus C) :
    ∃ (J : CochainComplex.Plus (InjectiveObject C))
      (i : K ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj J),
      CochainComplex.Plus.quasiIso C i := by
  obtain ⟨n, hn⟩ := K.property
  have : K.obj.IsStrictlyGE n := hn
  obtain ⟨J, -, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  exact ⟨J, i, hi⟩

/-- A fixed injective resolution of a bounded below complex. -/
@[expose] def injectiveModel (K : CochainComplex.Plus C) : CochainComplex.Plus C :=
  (InjectiveObject.ι C).mapCochainComplexPlus.obj (exists_injectiveModel K).choose

/-- The map of a bounded below complex to its fixed injective resolution. -/
@[expose] def toInjectiveModel (K : CochainComplex.Plus C) : K ⟶ injectiveModel K :=
  (exists_injectiveModel K).choose_spec.choose

/-- The terms of the fixed resolution are injective. -/
theorem injectiveModel_injective (K : CochainComplex.Plus C) (n : ℤ) :
    Injective ((injectiveModel K).obj.X n) :=
  inferInstanceAs (Injective ((InjectiveObject.ι C).obj
    ((exists_injectiveModel K).choose.obj.X n)))

/-- The map to the fixed resolution is invertible in the derived category. -/
theorem isIso_Q_toInjectiveModel (K : CochainComplex.Plus C) :
    IsIso (DerivedCategory.Plus.Q.map (toInjectiveModel K)) :=
  Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) _
    (exists_injectiveModel K).choose_spec.choose_spec

/-- A derived functor is computed by the fixed resolution. -/
theorem isIso_unit_injectiveModel (F : C ⥤ D) [F.Additive] (K : CochainComplex.Plus C) :
    IsIso (F.rightDerivedFunctorPlusUnit.app (injectiveModel K)) :=
  inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj (exists_injectiveModel K).choose)))

/-- The value of a right derived functor at `K` is `F` applied to the fixed resolution of `K`,
through the canonical maps. -/
@[expose] def derivedByModel (F : C ⥤ D) [F.Additive] (K : CochainComplex.Plus C) :
    F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj (injectiveModel K)) :=
  haveI := isIso_Q_toInjectiveModel K
  haveI := isIso_unit_injectiveModel F K
  asIso (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (toInjectiveModel K))) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app (injectiveModel K))).symm

end InjectiveModel

/-- Restriction of limits along a functor, as a natural transformation. -/
@[expose] def limitRestriction {S T V : Type*} [Category* S] [Category* T] [Category* V]
    [HasLimitsOfShape S V] [HasLimitsOfShape T V] (v : T ⥤ S) :
    (lim : (S ⥤ V) ⥤ V) ⟶ (Functor.whiskeringLeft _ _ V).obj v ⋙ lim where
  app F := limit.pre F v
  naturality F F' t := by
    have h₁ : (lim.map t ≫ limit.pre F' v) = limit.pre F v ≫ limMap (Functor.whiskerLeft v t) := by
      refine limit.hom_ext fun j => ?_
      rw [Category.assoc, Category.assoc, limit.pre_π, limMap_π, limit.pre_π_assoc, lim_map,
        limMap_π, Functor.whiskerLeft_app]
    exact h₁

variable {A : Type u} [CommRing A]
variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-! ### The map from the cohomology of the site -/

section FacToEt

/-- Restriction of diagrams on the affine étale site of `X` to the presentations `(U, V)`. -/
@[expose] def restrictToPresentations :
    (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A) ⥤ (Chart f ⥤ ModuleCat.{u} A) :=
  (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (Chart.toAffineEtale f)

/-- Restriction to the presentations is additive. -/
instance instAdditiveRestrictToPresentations :
    (restrictToPresentations (A := A) f).Additive :=
  inferInstanceAs ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj
    (Chart.toAffineEtale f)).Additive

/-- Paper: Complete §II.2.3.1, p. 164. The maps `C_{H_A,V}(R) → C_{H_A}(R)` for all the
presentations together, as a map of complexes of diagrams on `Chart f`: the unit of the left Kan
extension. At a presentation `C` it is `chartToAffineNat`, extended by zero
(`chartsToAffine_app`). -/
@[expose] def chartsToAffine (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    (⟨(normalizedCochains F).extend ComplexShape.embeddingUpNat, 0, inferInstance⟩ :
      CochainComplex.Plus (Chart f ⥤ ModuleCat.{u} A)) ⟶
      (restrictToPresentations f).mapCochainComplexPlus.obj (affineComplexOf f F) :=
  ObjectProperty.homMk
    (HomologicalComplex.extendMap
      ((NatTrans.mapHomologicalComplex
        ((Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A)).unit (ComplexShape.up ℕ)).app
          (normalizedCochains F)) ComplexShape.embeddingUpNat ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso (restrictToPresentations f)
        (((Functor.lan (Chart.toAffineEtale f) :
          (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex (ComplexShape.up ℕ)).obj
            (normalizedCochains F)) ComplexShape.embeddingUpNat).hom)

/-- Characterizing lemma for `chartsToAffine`: in degree `n` at the presentation `C = (U, V)` it is
the map `C_{H_A,V}(R) → C_{H_A}(R)` of `chartToAffineNat`. -/
theorem chartsToAffine_app (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) (C : Chart f)
    (n : ℕ) :
    ((chartsToAffine f F).hom.f (n : ℤ)).app C =
      ((normalizedCochains F).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom.app C ≫
        (chartToAffineNat F C).f n ≫
        (HomologicalComplex.extendXIso (((Functor.lan (Chart.toAffineEtale f) :
          (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex (ComplexShape.up ℕ)).obj
            (normalizedCochains F)) ComplexShape.embeddingUpNat (i := n) rfl).inv.app (op C.U) :=
  congrArg (fun t => NatTrans.app t C)
    (HomologicalComplex.extendMap_mapHomologicalComplexExtendIso_f (restrictToPresentations f)
      (((Functor.lan (Chart.toAffineEtale f) :
        (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (normalizedCochains F))
      ((NatTrans.mapHomologicalComplex
        ((Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A)).unit (ComplexShape.up ℕ)).app
          (normalizedCochains F)) ComplexShape.embeddingUpNat (i := n) rfl)

/-- Paper: Complete §II.2.3.1, p. 164. The unit of étale sheafification on the affine complex
attached to `F`. -/
@[expose] def affineToEtaleSheaf (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    affineComplexOf f F ⟶
      (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)).mapCochainComplexPlus.obj
        (etaleSheafComplexOf f F) :=
  (sheafificationAdjunction (Scheme.AffineEtale.topology X)
    (ModuleCat.{u} A)).unit.mapCochainComplexPlus.app (affineComplexOf f F)

/-- Paper: Complete §II.2.3.1, p. 164. The complexes of derived sections `U ↦ RΓ(U, 𝒞_{H_A})` on the
affine étale site of `X`: the sections of a fixed injective resolution of the complex of étale
sheaves attached to `F`. -/
@[expose] def derivedSections (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    CochainComplex.Plus (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A) :=
  (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)).mapCochainComplexPlus.obj
    (injectiveModel (etaleSheafComplexOf f F))

/-- Paper: Complete §II.2.3.1, p. 164. The map from the affine complex to the derived sections of
its étale hypersheafification, `C_{H_A}(R) → RΓ(U, 𝒞_{H_A})`, `R = Γ(U, O_U)`. -/
@[expose] def affineToDerivedSections (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    affineComplexOf f F ⟶ derivedSections f F :=
  affineToEtaleSheaf f F ≫
    (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)).mapCochainComplexPlus.map
      (toInjectiveModel (etaleSheafComplexOf f F))

/-- Paper: Complete §II.2.3.1, p. 164. On each chart, the composite
`C_{H_A,V}(R) → C_{H_A}(R) → RΓ(U, 𝒞_{H_A})`, naturally in the presentation `(U, V)`. -/
@[expose] def chartsToDerivedSections :
    cechDiagram f N k ⟶ (restrictToPresentations f).mapCochainComplexPlus.obj
      (derivedSections f (completedLevels f N k)) :=
  chartsToAffine f (completedLevels f N k) ≫
    (restrictToPresentations f).mapCochainComplexPlus.map
      (affineToDerivedSections f (completedLevels f N k))

/-- Paper: Complete §II.2.3.1, p. 164. Restriction of `C_A^et(X)` to the derived limit over the
presentations `(U, V)` of the derived sections of `𝒞_{H_A}` over `U`. -/
@[expose] def etaleToPresentations :
    etaleCohomology f N k ⟶ (derivedLimit A (Chart f)).obj
      (DerivedCategory.Plus.Q.obj ((restrictToPresentations f).mapCochainComplexPlus.obj
        (derivedSections f (completedLevels f N k)))) :=
  (derivedByModel (globalSections A (Scheme.AffineEtale.topology X))
      (etaleSheafComplex f N k)).hom ≫
    DerivedCategory.Plus.Q.map
      ((limitRestriction (V := ModuleCat.{u} A)
        (Chart.toAffineEtale f)).mapCochainComplexPlus.app
          (derivedSections f (completedLevels f N k))) ≫
    (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app
      ((restrictToPresentations f).mapCochainComplexPlus.obj
        (derivedSections f (completedLevels f N k)))

section

private theorem gm336_unit {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (K : CochainComplex.Plus C)
    (h : ∀ i, Injective (K.obj.X i)) : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n, hn⟩ := K.property
  let L : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective C) K.obj h
  have hL : L.IsStrictlyGE n :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff L (InjectiveObject.ι C) n).mp hn
  let J : CochainComplex.Plus (InjectiveObject C) := ⟨L, n, hL⟩
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj J)))

private theorem gm336_restrict {S T : Type*} [Category* S] [Category* T]
    [HasLimitsOfShape S (ModuleCat.{u} A)] [HasLimitsOfShape T (ModuleCat.{u} A)]
    (v : T ⥤ S) [(lim : (S ⥤ ModuleCat.{u} A) ⥤ _).Additive]
    [((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj v ⋙ lim).Additive]
    (K : CochainComplex.Plus (S ⥤ ModuleCat.{u} A))
    (h : ∀ i, IsIso (limit.pre (K.obj.X i) v)) :
    IsIso ((limitRestriction v).mapCochainComplexPlus.app K) := by
  apply (ObjectProperty.isIso_hom_iff _).mp
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  exact h

-- The manuscript's enlargement, applied to two objects at once.
private theorem gm336_join [Smooth f] {U : X.AffineEtale}
    (P Q : CostructuredArrow (Chart.toAffineEtale f) (op U)) :
    ∃ R : CostructuredArrow (Chart.toAffineEtale f) (op U),
      IsIso R.hom ∧ Nonempty (P ⟶ R) ∧ Nonempty (Q ⟶ R) := by
  classical
  obtain ⟨V⟩ : Nonempty (GeneratingSet f U) := (generatingSet_isFiltered U).nonempty
  let W := V.val ∪ (P.left.V.image P.hom.unop.left.unop ∪ Q.left.V.image Q.hom.unop.left.unop)
  have hW : Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : W → U.left.unop)) := by
    intro y
    obtain ⟨x, rfl⟩ := V.property y
    refine ⟨MvPolynomial.rename (fun v : V.val => (⟨v.val, Finset.mem_union_left _ v.2⟩ : W)) x, ?_⟩
    exact MvPolynomial.eval₂Hom_rename _ _ _ _
  let C : Chart f := ⟨U, W, hW⟩
  let p : P.left ⟶ C := ⟨P.hom.unop, fun x hx => Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))⟩
  let q : Q.left ⟶ C := ⟨Q.hom.unop, fun x hx => Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
  exact ⟨CostructuredArrow.mk (Y := C) (𝟙 (op U)), IsIso.id _,
    ⟨CostructuredArrow.homMk p (Category.comp_id _)⟩,
    ⟨CostructuredArrow.homMk q (Category.comp_id _)⟩⟩

private theorem gm336_filtered [Smooth f] (Y : X.AffineEtaleᵒᵖ) :
    IsFiltered (CostructuredArrow (Chart.toAffineEtale f) Y) := by
  obtain ⟨C, e⟩ := exists_chart (f := f) Y.unop
  have ne : Nonempty (CostructuredArrow (Chart.toAffineEtale f) Y) :=
    ⟨CostructuredArrow.mk (Y := C) (eqToHom (congrArg op e))⟩
  have h : IsFilteredOrEmpty (CostructuredArrow (Chart.toAffineEtale f) Y) := by
    constructor
    · intro P Q
      obtain ⟨R, _, ⟨p⟩, ⟨q⟩⟩ := gm336_join f P Q
      exact ⟨R, p, q, trivial⟩
    · intro P Q a b
      obtain ⟨R, hR, ⟨p⟩, _⟩ := gm336_join f Q Q
      refine ⟨R, p, CostructuredArrow.hom_ext _ _ (Chart.Hom.ext ?_)⟩
      have e' := (cancel_mono R.hom).mp
        ((CostructuredArrow.w (a ≫ p)).trans (CostructuredArrow.w (b ≫ p)).symm)
      exact congrArg Quiver.Hom.unop e'
  exact IsFiltered.mk

-- A pointwise filtered left Kan extension preserves monomorphisms.
private theorem gm336_lan_mono {C D : Type*} [Category* C] [Category* D] (v : C ⥤ D)
    [∀ Y, HasColimitsOfShape (CostructuredArrow v Y) (ModuleCat.{u} A)]
    [∀ F : C ⥤ ModuleCat.{u} A, v.HasLeftKanExtension F]
    [∀ Y, EssentiallySmall.{u} (CostructuredArrow v Y)]
    (hf : ∀ Y, IsFiltered (CostructuredArrow v Y)) :
    (v.lan : (C ⥤ ModuleCat.{u} A) ⥤ _).PreservesMonomorphisms where
  preserves {F G} φ _ := by
    have aux (Y : D) : Mono ((v.lan.map φ).app Y) := by
      let e := equivSmallModel.{u} (CostructuredArrow v Y)
      have := IsFiltered.of_equivalence e
      have : HasExactColimitsOfShape (CostructuredArrow v Y) (ModuleCat.{u} A) :=
        HasExactColimitsOfShape.of_domain_equivalence _ e.symm
      have : Mono (Functor.whiskerLeft (CostructuredArrow.proj v Y) φ) :=
        (NatTrans.mono_iff_mono_app _).mpr fun j => inferInstanceAs (Mono (φ.app j.left))
      refine colim.map_mono' (Functor.whiskerLeft (CostructuredArrow.proj v Y) φ)
        (v.isPointwiseLeftKanExtensionLeftKanExtensionUnit F Y)
        (v.isPointwiseLeftKanExtensionLeftKanExtensionUnit G Y) _ (fun j => ?_)
      have h : φ.app j.left ≫ (v.lanUnit.app G).app j.left =
          (v.lanUnit.app F).app j.left ≫ (v.lan.map φ).app (v.obj j.left) :=
        NatTrans.congr_app (v.lanUnit.naturality φ) j.left
      calc
        ((v.lanUnit.app F).app j.left ≫ (v.lan.obj F).map j.hom) ≫ (v.lan.map φ).app Y =
            (v.lanUnit.app F).app j.left ≫ (v.lan.map φ).app (v.obj j.left) ≫
              (v.lan.obj G).map j.hom := by rw [Category.assoc, NatTrans.naturality]
        _ = φ.app j.left ≫ (v.lanUnit.app G).app j.left ≫ (v.lan.obj G).map j.hom := by
          rw [← Category.assoc, ← h, Category.assoc]
    exact NatTrans.mono_of_mono_app _

end

/-- Paper: Complete §II.2.3.1, p. 164. The projection from the pairs `(U, V)` to the affine étale
`X`-schemes, with arrows in the direction of rings, is initial for limits: for fixed `U` the
functor `(W, V, g) ↦ (U, g^*V ∪ V₀, 1)` contracts its comma category. Hence the limit of derived
sections over the presentations is `C_A^et(X)`. The smoothness of `X` provides the finite
generating set `V₀` of `Γ(U, O_U)`. -/
theorem etaleToPresentations_isIso [Smooth f] : IsIso (etaleToPresentations f N k) := by
  have hI : (Chart.toAffineEtale f).Initial := ⟨fun Y => by
    have := gm336_filtered f Y
    exact IsFiltered.isConnected _⟩
  have hL := gm336_lan_mono (A := A) (Chart.toAffineEtale f) (gm336_filtered f)
  let K := derivedSections f (completedLevels f N k)
  have hpre := gm336_restrict (Chart.toAffineEtale f) K (fun _ => inferInstance)
  have hu := gm336_unit (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _)
    ((restrictToPresentations f).mapCochainComplexPlus.obj K) (fun i =>
      ((Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A)).map_injective _
        ((sheafificationAdjunction (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)).map_injective _
          (injectiveModel_injective (etaleSheafComplex f N k) i)))
  exact IsIso.comp_isIso'
    (derivedByModel (globalSections A (Scheme.AffineEtale.topology X))
      (etaleSheafComplex f N k)).isIso_hom
    (IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Plus.Q _ hpre) hu)

/-- Paper: Complete §II.2.3.1, p. 164. The natural map `C_A^fac(X) → C_A^et(X)`: the equivalence
of `C_A^fac(X)` with the derived limit of the complexes `C_{H_A,V}(R)` (the natural choice of
`comparison_natural`, Lemma II.2.1.2.1), the derived limit of the maps
`C_{H_A,V}(R) → C_{H_A}(R) → RΓ(U, 𝒞_{H_A})`, and the inverse of the restriction
`etaleToPresentations`. -/
@[expose] def facToEt [Smooth f] : siteCohomology f N k ⟶ etaleCohomology f N k :=
  haveI := etaleToPresentations_isIso f N k
  ((comparison_natural N k).choose f).hom ≫
    (derivedLimit A (Chart f)).map (DerivedCategory.Plus.Q.map (chartsToDerivedSections f N k)) ≫
      inv (etaleToPresentations f N k)

/-- Characterizing lemma for `facToEt`: after restriction to the presentations it is the derived
limit of the maps `C_{H_A,V}(R) → C_{H_A}(R) → RΓ(U, 𝒞_{H_A})`. -/
theorem facToEt_comp_etaleToPresentations [Smooth f] :
    facToEt f N k ≫ etaleToPresentations f N k =
      ((comparison_natural N k).choose f).hom ≫ (derivedLimit A (Chart f)).map
        (DerivedCategory.Plus.Q.map (chartsToDerivedSections f N k)) := by
  have := etaleToPresentations_isIso f N k
  simp only [facToEt, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end FacToEt

/-! ### The map from the Zariski hypercohomology -/

section ZarToEt

open Scheme

section

private theorem gm336_unique {W : X.AffineEtale} {U : X.AffineZariskiSite}
    (g h : W ⟶ (zariskiToEtale X).obj U) : g = h := by
  have : IsOpenImmersion ((zariskiToEtale X).obj U).hom := U.2.isOpenImmersion_fromSpec
  refine MorphismProperty.CostructuredArrow.Hom.ext
    (Quiver.Hom.unop_inj (Spec.map_injective
      ((cancel_mono ((zariskiToEtale X).obj U).hom).1 ?_)))
  exact (EtaleChart.affineEtale_w g).trans (EtaleChart.affineEtale_w h).symm

private theorem gm336_image (U : X.AffineZariskiSite) :
    Set.range U.2.fromSpec = (U.toOpens : Set X) := U.2.range_fromSpec

private theorem gm336_range {W : X.AffineEtale} {U : X.AffineZariskiSite}
    (g : W ⟶ (zariskiToEtale X).obj U) : Set.range W.hom ⊆ (U.toOpens : Set X) := by
  rintro _ ⟨y, rfl⟩
  exact (gm336_image U).le ⟨Spec.map g.left.unop y,
    congrArg (fun t : Spec W.left.unop ⟶ X => t y) (EtaleChart.affineEtale_w g)⟩

private theorem gm336_lift {W : X.AffineEtale} {U : X.AffineZariskiSite}
    (h : Set.range W.hom ⊆ (U.toOpens : Set X)) :
    Nonempty (W ⟶ (zariskiToEtale X).obj U) := by
  have h' : Set.range W.hom ⊆ Set.range U.2.fromSpec := h.trans (gm336_image U).ge
  let l := IsOpenImmersion.lift U.2.fromSpec W.hom h'
  exact ⟨MorphismProperty.CostructuredArrow.homMk (Spec.preimage l).op trivial
    ((congrArg (· ≫ U.2.fromSpec) (Spec.map_preimage l)).trans
      (IsOpenImmersion.lift_fac _ _ h'))⟩

private theorem gm336_inter {U V T : X.AffineZariskiSite} (i : U ⟶ T) (j : V ⟶ T) :
    ∃ P : X.AffineZariskiSite, P ≤ U ∧ P ≤ V ∧ P.toOpens = U.toOpens ⊓ V.toOpens := by
  obtain ⟨a, ha⟩ := leOfHom i
  obtain ⟨b, hb⟩ := leOfHom j
  let α := (homOfLE (AffineZariskiSite.toOpens_mono (leOfHom i))).op
  let β := (homOfLE (AffineZariskiSite.toOpens_mono (leOfHom j))).op
  have e : X.basicOpen (X.presheaf.map α b) = U.toOpens ⊓ V.toOpens :=
    (X.basicOpen_res b α).trans (congrArg (U.toOpens ⊓ ·) hb)
  exact ⟨U.basicOpen _, U.basicOpen_le _, ⟨X.presheaf.map β a, by
    rw [X.basicOpen_res, ha, inf_comm, ← e]; rfl⟩, e⟩

end

variable (X) in
/-- Paper: Complete Equation (II.2.3.1.2), p. 164. Zariski coverings of affine opens are étale
coverings: the functor from affine opens to affine étale schemes over `X` is continuous, so étale
sheaves restrict to Zariski sheaves. -/
theorem zariskiToEtale_isContinuous :
    (zariskiToEtale X).IsContinuous (AffineZariskiSite.grothendieckTopology X)
      (AffineEtale.topology X) := by
  refine Functor.isContinuous_of_coverPreserving
    ⟨fun F {T S x} hx {U V W} g h {i j} hi hj _ => ?_⟩ ⟨fun {U S} hS => ?_⟩
  · obtain ⟨P, p, q, e⟩ := gm336_inter i j
    obtain ⟨l⟩ := gm336_lift (W := W) (U := P) (by
      rw [e]
      exact fun _ hy => ⟨gm336_range g hy, gm336_range h hy⟩)
    have H := congrArg (F.obj.map l.op)
      (hx (homOfLE p) (homOfLE q) hi hj (Subsingleton.elim _ _))
    rw [gm336_unique g (l ≫ (zariskiToEtale X).map (homOfLE p)),
      gm336_unique h (l ≫ (zariskiToEtale X).map (homOfLE q)), op_comp, op_comp,
      Functor.map_comp, Functor.map_comp]
    exact H
  · rw [EtaleChart.mem_affineEtale_topology]
    intro x
    obtain ⟨V, i, hi, hx⟩ := AffineZariskiSite.mem_grothendieckTopology.mp hS
      (U.2.fromSpec x) ((gm336_image U).le ⟨x, rfl⟩)
    obtain ⟨y, hy⟩ := (gm336_image V).ge hx
    refine ⟨_, (zariskiToEtale X).map i, Sieve.image_mem_functorPushforward _ _ hi,
      y, U.2.fromSpec.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun t : Spec Γ(X, V.toOpens) ⟶ X => t y)
      (EtaleChart.affineEtale_w ((zariskiToEtale X).map i))).trans hy

attribute [local instance] zariskiToEtale_isContinuous

variable (A X) in
/-- Paper: Complete Equation (II.2.3.1.2), p. 164. Restriction of étale sheaves of `A`-modules on
`X` to Zariski sheaves. -/
@[expose] def etaleToZariski :
    Sheaf (AffineEtale.topology X) (ModuleCat.{u} A) ⥤
      Sheaf (AffineZariskiSite.grothendieckTopology X) (ModuleCat.{u} A) :=
  (zariskiToEtale X).sheafPushforwardContinuous (ModuleCat.{u} A)
    (AffineZariskiSite.grothendieckTopology X) (AffineEtale.topology X)

/-- Restriction to the Zariski site is additive. -/
instance instAdditiveEtaleToZariski : (etaleToZariski A X).Additive where

/-- Paper: Complete Equation (II.2.3.1.2), p. 164. The map from the Zariski hypersheafification of
the affine complex to the restriction of the derived sections of its étale hypersheafification:
the map of Zariski sheaves adjoint to `C_{H_A}(R) → RΓ(U, 𝒞_{H_A})` on affine opens `U`. -/
@[expose] def zariskiToDerivedSections (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    zariskiSheafComplexOf f F ⟶ (etaleToZariski A X).mapCochainComplexPlus.obj
      (injectiveModel (etaleSheafComplexOf f F)) :=
  (presheafToSheaf (AffineZariskiSite.grothendieckTopology X)
    (ModuleCat.{u} A)).mapCochainComplexPlus.map
      (((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj
        (zariskiToEtale X).op).mapCochainComplexPlus.map (affineToDerivedSections f F)) ≫
    (sheafificationAdjunction (AffineZariskiSite.grothendieckTopology X)
      (ModuleCat.{u} A)).counit.mapCochainComplexPlus.app
        ((etaleToZariski A X).mapCochainComplexPlus.obj (injectiveModel (etaleSheafComplexOf f F)))

/-- Paper: Complete Equation (II.2.3.1.2), p. 164. Restriction of `C_A^et(X) = RΓ(X_ét, 𝒞_{H_A})` to
the affine opens of `X`. -/
@[expose] def etaleToOpens :
    etaleCohomology f N k ⟶ (zariskiGlobalSections (A := A) (X := X)).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj ((etaleToZariski A X).mapCochainComplexPlus.obj
        (injectiveModel (etaleSheafComplex f N k)))) :=
  (derivedByModel (globalSections A (AffineEtale.topology X)) (etaleSheafComplex f N k)).hom ≫
    DerivedCategory.Plus.Q.map
      ((limitRestriction (V := ModuleCat.{u} A)
        (zariskiToEtale X).op).mapCochainComplexPlus.app
          (derivedSections f (completedLevels f N k))) ≫
    (zariskiGlobalSections (A := A) (X := X)).rightDerivedFunctorPlusUnit.app
      ((etaleToZariski A X).mapCochainComplexPlus.obj (injectiveModel (etaleSheafComplex f N k)))

section

-- Work on all opens and all étale schemes, where taking the open image is
-- left adjoint to the inclusion. The two affine bases are compared below.
private theorem gm336_over_ext {Y : X.Etale} {U : X.Opens}
    (g h : Y ⟶ Scheme.Etale.mk U.ι) : g = h := by
  refine MorphismProperty.Over.Hom.ext ((cancel_mono U.ι).mp ?_)
  exact (MorphismProperty.Over.w g).trans (MorphismProperty.Over.w h).symm

private def gm336_opens (X : Scheme.{u}) : X.Opens ⥤ X.Etale where
  obj U := Scheme.Etale.mk U.ι
  map i := MorphismProperty.Over.homMk (X.homOfLE i.le) (X.homOfLE_ι i.le)
  map_id _ := gm336_over_ext _ _
  map_comp _ _ := gm336_over_ext _ _

private theorem gm336_range_le {Y Z : X.Etale} (g : Y ⟶ Z) :
    Set.range Y.hom ⊆ Set.range Z.hom := by
  rintro _ ⟨x, rfl⟩
  exact ⟨g.left x, congrArg (fun t : Y.left ⟶ X => t x) (MorphismProperty.Over.w g)⟩

private def gm336_rangeFunctor (X : Scheme.{u}) : X.Etale ⥤ X.Opens where
  obj Y := ⟨Set.range Y.hom, Y.hom.isOpenMap.isOpen_range⟩
  map g := homOfLE (gm336_range_le g)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def gm336_adj (X : Scheme.{u}) : gm336_rangeFunctor X ⊣ gm336_opens X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y U =>
        { toFun := fun i => by
            have h : Set.range Y.hom ⊆ Set.range U.ι :=
              Set.Subset.trans (show Set.range Y.hom ⊆ (U : Set X) from i.le) U.range_ι.ge
            let g : Y.left ⟶ X := Y.hom
            let l := IsOpenImmersion.lift U.ι g h
            have hl : l ≫ U.ι = g := IsOpenImmersion.lift_fac U.ι g h
            exact MorphismProperty.Over.homMk l hl
          invFun := fun g => homOfLE (Set.Subset.trans (gm336_range_le g) U.range_ι.le)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => gm336_over_ext _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => gm336_over_ext _ _ }

private theorem gm336_continuous (X : Scheme.{u}) :
    (gm336_opens X).IsContinuous (Opens.grothendieckTopology X) X.smallEtaleTopology := by
  have := (gm336_adj X).isRightAdjoint
  refine Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    ⟨fun {U S} hS => ?_⟩
  have H (x : U) : ∃ (V : X.Opens) (i : V ⟶ U), S i ∧ x.val ∈ V := hS x.val x.property
  choose V i hi hx using H
  let p (x : U) := (gm336_opens X).map (i x)
  refine X.smallEtaleTopology.superset_covering (S := Sieve.ofArrows _ p) ?_
    ((ofArrows_mem_smallEtaleTopology_iff p).mpr ?_)
  · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun x => Sieve.image_mem_functorPushforward _ _ (hi x)
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, ⟨x.val, hx x⟩, ?_⟩
    exact U.ι.isOpenEmbedding.injective
      (congrArg (fun t : (V x : Scheme) ⟶ X => t ⟨x.val, hx x⟩)
        (X.homOfLE_ι (i x).le))

private def gm336_square (X : Scheme.{u}) :
    (AffineZariskiSite.toOpensFunctor X).op ⋙ (gm336_opens X).op ≅
      (zariskiToEtale X).op ⋙ (AffineEtale.Spec X).op := by
  let e : zariskiToEtale X ⋙ AffineEtale.Spec X ≅
      AffineZariskiSite.toOpensFunctor X ⋙ gm336_opens X :=
    NatIso.ofComponents (fun U =>
      MorphismProperty.Over.isoMk U.2.isoSpec.symm U.2.isoSpec_inv_ι)
      (fun _ => gm336_over_ext _ _)
  exact (Functor.opComp _ _).symm ≪≫ NatIso.op e ≪≫ Functor.opComp _ _

attribute [local instance] gm336_continuous

-- For a dense basis, restriction is bijective on cones into a sheaf.
private theorem gm336_dense {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (J : GrothendieckTopology D) (i : C ⥤ D) [i.IsCoverDense J] [i.IsLocallyFull J]
    (P : Dᵒᵖ ⥤ E) (hP : Presheaf.IsSheaf J P) [HasLimit P] [HasLimit (i.op ⋙ P)] :
    IsIso (limit.pre P i.op) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := (limit.isLimit P).homEquiv (W := T)
  let d := (limit.isLimit (i.op ⋙ P)).homEquiv (W := T)
  apply (Function.Bijective.of_comp_iff' d.bijective _).mp
  have he : d ∘ (fun x : T ⟶ limit P => x ≫ limit.pre P i.op) =
      (fun t : (Functor.const _).obj T ⟶ P => Functor.whiskerLeft i.op t) ∘ e := by
    funext x
    refine NatTrans.ext (funext fun j => ?_)
    exact (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (limit.pre_π P i.op j))
  rw [he]
  exact (Functor.whiskerLeft_obj_map_bijective_of_isCoverDense J i
    ((Functor.const _).obj T) P hP).comp e.bijective

private theorem gm336_pre_square {C D E B V : Type*}
    [Category* C] [Category* D] [Category* E] [Category* B] [Category* V]
    [HasLimitsOfShape C V] [HasLimitsOfShape D V] [HasLimitsOfShape E V] [HasLimitsOfShape B V]
    (i : C ⥤ D) (j : E ⥤ B) (v : C ⥤ E) (w : D ⥤ B) (e : i ⋙ w ≅ v ⋙ j)
    (P : B ⥤ V) (hj : IsIso (limit.pre P j)) (hw : IsIso (limit.pre P w))
    (hi : IsIso (limit.pre (w ⋙ P) i)) : IsIso (limit.pre (j ⋙ P) v) := by
  have hc : IsIso (limit.pre P (i ⋙ w)) := by
    rw [← limit.pre_pre]
    infer_instance
  have : IsIso (limit.pre P j ≫ limit.pre (j ⋙ P) v) := by
    rw [limit.pre_pre, limit.map_pre' P e.hom]
    exact IsIso.comp_isIso' hc (lim.mapIso (Functor.isoWhiskerRight e P)).isIso_hom
  exact IsIso.of_isIso_comp_left (limit.pre P j) _

private theorem gm336_pre (P : Sheaf (AffineEtale.topology X) (ModuleCat.{u} A)) :
    IsIso (limit.pre P.obj (zariskiToEtale X).op) := by
  let e := AffineEtale.sheafEquiv X (ModuleCat.{u} A)
  let Q := e.functor.obj P
  have h := Functor.initial_of_adjunction (gm336_adj X).op
  have : HasLimitsOfShape X.Etaleᵒᵖ (ModuleCat.{u} A) :=
    Functor.Initial.hasLimitsOfShape_of_initial (gm336_opens X).op
  apply ((limitRestriction (zariskiToEtale X).op).isIso_app_iff_of_iso
    ((sheafToPresheaf _ _).mapIso (e.unitIso.app P))).mpr
  exact gm336_pre_square (AffineZariskiSite.toOpensFunctor X).op (AffineEtale.Spec X).op
    (zariskiToEtale X).op (gm336_opens X).op (gm336_square X) Q.obj
    (gm336_dense _ _ _ Q.property) (Functor.Initial.limit_pre_isIso _)
    (gm336_dense (Opens.grothendieckTopology X) (AffineZariskiSite.toOpensFunctor X) _
      ((gm336_opens X).op_comp_isSheaf _ _ Q))

private theorem gm336_injective (P : Sheaf (AffineEtale.topology X) (ModuleCat.{u} A))
    (hP : Injective P) : Injective ((etaleToZariski A X).obj P) := by
  let e := AffineEtale.sheafEquiv X (ModuleCat.{u} A)
  let d := AffineZariskiSite.sheafEquiv (X := X) (A := ModuleCat.{u} A)
  let Q := e.functor.obj P
  let R : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} A) :=
    ⟨_, (gm336_opens X).op_comp_isSheaf _ _ Q⟩
  have hQ : Injective Q.obj :=
    (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} A)).map_injective Q
      ((e.map_injective_iff P).mpr hP)
  have hR : Injective R := by
    apply (sheafToPresheaf _ _).injective_of_map_injective
    exact ((gm336_adj X).op.whiskerLeft (ModuleCat.{u} A)).map_injective Q.obj hQ
  have h : Injective (d.inverse.obj R) := (d.symm.map_injective_iff R).mpr hR
  let t : d.inverse.obj R ≅ (etaleToZariski A X).obj (e.inverse.obj Q) :=
    (sheafToPresheaf _ _).preimageIso (Functor.isoWhiskerRight (gm336_square X) Q.obj)
  exact Injective.of_iso (t ≪≫ (etaleToZariski A X).mapIso (e.unitIso.app P).symm) h

end

/-- Paper: Complete Equation (II.2.3.1.2), p. 164. Global sections of an étale sheaf on `X` are
computed on the affine opens of `X`, and restriction to the Zariski site preserves injectives, so
`etaleToOpens` is an equivalence. -/
theorem etaleToOpens_isIso : IsIso (etaleToOpens f N k) := by
  let J := injectiveModel (etaleSheafComplex f N k)
  have hpre := gm336_restrict (zariskiToEtale X).op
    (derivedSections f (completedLevels f N k)) (fun i => gm336_pre (J.obj.X i))
  have hu := gm336_unit (zariskiGlobalSections (A := A) (X := X))
    ((etaleToZariski A X).mapCochainComplexPlus.obj J)
    (fun i => gm336_injective (J.obj.X i) (injectiveModel_injective _ i))
  exact IsIso.comp_isIso'
    (derivedByModel (globalSections A (AffineEtale.topology X))
      (etaleSheafComplex f N k)).isIso_hom
    (IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Plus.Q _ hpre) hu)

/-- Paper: Complete Equation (II.2.3.1.2), p. 164. The map `C_A^Zar(X) → C_A^et(X)` given by the
unit of étale sheafification: the derived Zariski sections of
`𝒞_{H_A}^Zar → (U ↦ RΓ(U, 𝒞_{H_A}))`, followed by the inverse of `etaleToOpens`. -/
@[expose] def zarToEt : zariskiCohomology f N k ⟶ etaleCohomology f N k :=
  (zariskiGlobalSections (A := A) (X := X)).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (zariskiToDerivedSections f (completedLevels f N k))) ≫
    @inv _ _ _ _ (etaleToOpens f N k) (etaleToOpens_isIso f N k)

/-- Characterizing lemma for `zarToEt`: after restriction to the affine opens it is the map on
derived Zariski sections induced by `C_{H_A}(R) → RΓ(U, 𝒞_{H_A})`. -/
theorem zarToEt_comp_etaleToOpens :
    zarToEt f N k ≫ etaleToOpens f N k =
      (zariskiGlobalSections (A := A) (X := X)).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (zariskiToDerivedSections f (completedLevels f N k))) := by
  have h := @IsIso.inv_hom_id _ _ _ _ (etaleToOpens f N k) (etaleToOpens_isIso f N k)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.comp_id _))

end ZarToEt

end Masullo.PartII.Chapter2
