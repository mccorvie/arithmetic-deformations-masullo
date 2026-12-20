module

public import Masullo.AppendixA.SmallEtale.AugmentedRoofs
import Masullo.AppendixA.SmallEtale.RoofRestriction_Imports

/-! Complete, Appendix A.

ADI v1, §3.6. Restriction of the augmented comparison roofs between affine charts. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory AlgebraicGeometry Opposite
open Masullo.ADII (h)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-- Paper: Complete Proposition A.3.6.9, p. 503. Étale morphisms of schemes are closed under composition. -/
theorem etale_stable : MorphismProperty.IsStableUnderComposition (@AlgebraicGeometry.Etale.{0}) := by
  have : MorphismProperty.IsMultiplicative (@AlgebraicGeometry.Etale.{0}) := inferInstance
  exact this.toIsStableUnderComposition

/-- Paper: Complete Proposition A.3.6.9, p. 503. An étale object over V is viewed over U by
composing its structure map with the given étale arrow. -/
@[expose] def composeEtale {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) : V.Etale ⥤ U.Etale :=
  letI := etale_stable
  MorphismProperty.Over.map (P := @AlgebraicGeometry.Etale.{0}) ⊤ ha

section ComposeHelpers

/-- Membership in the small étale topology: every point of the target is hit by an
arrow of the sieve. -/
private theorem mem_smallEtale_iff {X : Scheme.{0}} (W : X.Etale) (R : Sieve W) :
    R ∈ X.smallEtaleTopology W ↔
      ∀ x : W.left, ∃ (Y : X.Etale) (f : Y ⟶ W) (y : Y.left), R f ∧ f.left y = x := by
  have := etale_stable
  have e : X.smallEtaleTopology =
      Pretopology.toGrothendieck (C := X.Etale) X.smallEtalePretopology :=
    Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X le_rfl
  have m := Scheme.mem_toGrothendieck_smallPretopology (P := @Etale) (Q := @Etale) W R
  rw [e]
  refine m.trans ⟨fun H x ↦ ?_, fun H x ↦ ?_⟩
  · obtain ⟨Y, f, y, h1, -, h3⟩ := H x
    exact ⟨Y, f, y, h1, h3⟩
  · obtain ⟨Y, f, y, h1, h3⟩ := H x
    exact ⟨Y, f, y, h1, inferInstance, h3⟩

private theorem composeEtale_obj_hom {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) (Y : V.Etale) :
    ((composeEtale a ha).obj Y).hom = Y.hom ≫ a := rfl

private theorem etale_hom_ext {X : Scheme.{0}} {Y Y' : X.Etale} {f g : Y ⟶ Y'}
    (h : f.left = g.left) : f = g :=
  MorphismProperty.Over.Hom.ext h

private theorem composeEtale_coverPreserving {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    CoverPreserving V.smallEtaleTopology U.smallEtaleTopology (composeEtale a ha) := by
  constructor
  intro W R hR
  rw [mem_smallEtale_iff] at hR ⊢
  intro x
  obtain ⟨Y, f, y, h1, h3⟩ := hR x
  exact ⟨(composeEtale a ha).obj Y, (composeEtale a ha).map f, y,
    Sieve.image_mem_functorPushforward _ _ h1, h3⟩

private theorem composeEtale_compatiblePreserving {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    CompatiblePreserving.{1} U.smallEtaleTopology (composeEtale a ha) := by
  have := etale_stable
  constructor
  intro F Z T x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h
  have h' : f₁.left ≫ g₁.left = f₂.left ≫ g₂.left := congrArg (fun k => k.left) h
  have hw : f₁.left ≫ Y₁.hom ≫ a = W.hom := MorphismProperty.Over.w f₁
  have e1 : Etale f₁.left :=
    MorphismProperty.of_postcomp _ (W' := @Etale) f₁.left (Y₁.hom ≫ a)
      (MorphismProperty.comp_mem _ _ _ Y₁.prop ha) (by rw [hw]; exact W.prop)
  let W' : V.Etale := MorphismProperty.Over.mk ⊤ (f₁.left ≫ Y₁.hom)
    (MorphismProperty.comp_mem _ _ _ e1 Y₁.prop)
  let g₁' : W' ⟶ Y₁ := MorphismProperty.Over.homMk f₁.left rfl
  have hw2 : f₂.left ≫ Y₂.hom = f₁.left ≫ Y₁.hom := by
    have a1 : g₁.left ≫ Z.hom = Y₁.hom := MorphismProperty.Over.w g₁
    have a2 : g₂.left ≫ Z.hom = Y₂.hom := MorphismProperty.Over.w g₂
    rw [← a1, ← a2]
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Z.hom) h'.symm).trans (Category.assoc _ _ _)))
  let g₂' : W' ⟶ Y₂ := MorphismProperty.Over.homMk f₂.left hw2
  let e : (composeEtale a ha).obj W' ≅ W := MorphismProperty.Over.isoMk (Iso.refl _)
    ((Category.id_comp _).trans hw.symm)
  have key := hx g₁' g₂' hg₁ hg₂ (etale_hom_ext h')
  have k1 : f₁ = e.inv ≫ (composeEtale a ha).map g₁' := etale_hom_ext rfl
  have k2 : f₂ = e.inv ≫ (composeEtale a ha).map g₂' := etale_hom_ext rfl
  rw [k1, k2, op_comp, op_comp, Functor.map_comp, Functor.map_comp, types_comp_apply,
    types_comp_apply]
  exact congrArg (F.obj.map e.inv.op) key

end ComposeHelpers

/-- Paper: Complete Proposition A.3.6.9, p. 503. Composition preserves the small étale coverings. -/
theorem compose_continuous {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    (composeEtale a ha).IsContinuous V.smallEtaleTopology U.smallEtaleTopology :=
  Functor.isContinuous_of_coverPreserving (composeEtale_compatiblePreserving a ha)
    (composeEtale_coverPreserving a ha)

/-- Paper: Complete Proposition A.3.6.9, p. 503. Inverse image of sheaves along an étale arrow
is restriction of the underlying presheaves by the étale composition functor. -/
@[expose] def restrictSheaf {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    Sheaf U.smallEtaleTopology (ModuleCat.{0} Sh) ⥤ Sheaf V.smallEtaleTopology (ModuleCat.{0} Sh) :=
  letI := compose_continuous a ha
  (composeEtale a ha).sheafPushforwardContinuous (ModuleCat.{0} Sh) V.smallEtaleTopology U.smallEtaleTopology

/-- Paper: Complete Proposition A.3.6.9, p. 503. The restriction of module sheaves preserves zero maps. -/
theorem restrict_zero {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    (restrictSheaf a ha).PreservesZeroMorphisms := by
  refine ⟨fun X Y ↦ ?_⟩
  apply Sheaf.hom_ext
  ext W : 2
  rfl

/-- Paper: Complete Proposition A.3.6.9, p. 503. Termwise small étale restriction on actual complexes. -/
@[expose] def restrictComplex {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    CochainComplex (Sheaf U.smallEtaleTopology (ModuleCat.{0} Sh)) ℕ ⥤
      CochainComplex (Sheaf V.smallEtaleTopology (ModuleCat.{0} Sh)) ℕ :=
  letI := restrict_zero a ha
  (restrictSheaf a ha).mapHomologicalComplex (.up ℕ)

/-- Paper: Complete Proposition A.3.6.9, p. 503 ("an affine étale object `W₀` of `V₀` is also étale over `U₀`").
Composition with an étale arrow on the small affine étale sites. -/
@[expose] def affineCompose {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    V.AffineEtale ⥤ U.AffineEtale where
  obj W :=
    haveI := etale_stable
    (MorphismProperty.CostructuredArrow.mk ⊤ (W.hom ≫ a)
      (MorphismProperty.comp_mem _ _ _ W.prop ha) : U.AffineEtale)
  map {W₁ W₂} u := MorphismProperty.CostructuredArrow.homMk u.left trivial (by
    have hu : Scheme.Spec.map u.left ≫ W₂.hom = W₁.hom := u.w.trans (Category.comp_id _)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) hu)))
  map_id W := rfl
  map_comp u v := rfl

/-- Paper: Complete Proposition A.3.6.9, p. 503. The affine object obtained by composition has the same
ring and the composite structure map. -/
theorem affineCompose_obj_hom {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) (W : V.AffineEtale) :
    ((affineCompose a ha).obj W).hom = W.hom ≫ a := rfl

/-- Paper: Complete Proposition A.3.6.9, p. 503. Restriction of the ordinary de Rham augmentation
complex again represents ordinary de Rham forms. -/
theorem restrict_forms {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) (Ω : OrdinaryForms U) :
    ∃ Ω' : OrdinaryForms V, Nonempty ((restrictComplex a ha).obj Ω.complex ≅ Ω'.complex) :=
  ⟨⟨(restrictComplex a ha).obj Ω.complex, fun W ↦ Ω.atAffine ((affineCompose a ha).obj W),
    fun W₁ W₂ u r ↦ Ω.natural _ _ ((affineCompose a ha).map u) r⟩, ⟨Iso.refl _⟩⟩

/-- Paper: Complete Proposition A.3.6.9, p. 503. The inverse image functor on augmented complexes
uses the identification of the restricted ordinary forms on V. -/
@[expose] def restrictOver {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a)
    {Ω : OrdinaryForms U} {Ω' : OrdinaryForms V} (e : (restrictComplex a ha).obj Ω.complex ≅ Ω'.complex) :
    Over Ω.complex ⥤ Over Ω'.complex :=
  Over.post (X := Ω.complex) (restrictComplex a ha) ⋙ Over.map e.hom

section LocalizationHelpers

/-- Composition with an étale arrow lifts coverings: it is cocontinuous. -/
private theorem composeEtale_isCocontinuous {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    (composeEtale a ha).IsCocontinuous V.smallEtaleTopology U.smallEtaleTopology := by
  have := etale_stable
  constructor
  intro Y R hR
  rw [mem_smallEtale_iff] at hR ⊢
  intro x
  obtain ⟨W, f, w, hf, hx⟩ := hR x
  have hw : f.left ≫ Y.hom ≫ a = W.hom := MorphismProperty.Over.w f
  have e1 : Etale f.left :=
    MorphismProperty.of_postcomp _ (W' := @Etale) f.left (Y.hom ≫ a)
      (MorphismProperty.comp_mem _ _ _ Y.prop ha) (by rw [hw]; exact W.prop)
  let W' : V.Etale := MorphismProperty.Over.mk ⊤ (f.left ≫ Y.hom)
    (MorphismProperty.comp_mem _ _ _ e1 Y.prop)
  let g : W' ⟶ Y := MorphismProperty.Over.homMk f.left rfl
  let e : (composeEtale a ha).obj W' ≅ W := MorphismProperty.Over.isoMk (Iso.refl _)
    ((Category.id_comp _).trans hw.symm)
  refine ⟨W', g, w, ?_, hx⟩
  have hg : (composeEtale a ha).map g = e.hom ≫ f := etale_hom_ext (Category.id_comp _).symm
  change R.arrows ((composeEtale a ha).map g)
  rw [hg]
  exact R.downward_closed hf _

/-- Restriction of sheaves is additive. -/
private theorem restrictSheaf_additive {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    (restrictSheaf a ha).Additive :=
  ⟨by
    intros
    apply Sheaf.hom_ext
    ext W : 2
    rfl⟩

/-- Restriction of sheaves preserves epimorphisms (local surjectivity is preserved by
the cocontinuous composition functor). -/
private theorem restrictSheaf_preservesEpis {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    (restrictSheaf a ha).PreservesEpimorphisms := by
  constructor
  intro X Y f hf
  have := composeEtale_isCocontinuous a ha
  rw [← Sheaf.isLocallySurjective_iff_epi'] at hf ⊢
  exact Presheaf.isLocallySurjective_whisker V.smallEtaleTopology U.smallEtaleTopology
    (composeEtale a ha) f.hom

/-- Restriction of sheaves preserves kernels (computed on presheaves). -/
private theorem restrictSheaf_preservesKernels {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a)
    {X Y : Sheaf U.smallEtaleTopology (ModuleCat.{0} Sh)} (f : X ⟶ Y) :
    Limits.PreservesLimit (Limits.parallelPair f 0) (restrictSheaf a ha) := by
  have := compose_continuous a ha
  have : Limits.PreservesLimit (Limits.parallelPair f 0)
      (restrictSheaf a ha ⋙ sheafToPresheaf V.smallEtaleTopology (ModuleCat.{0} Sh)) :=
    Limits.preservesLimit_of_natIso _
      (Functor.sheafPushforwardContinuousCompSheafToPresheafIso (composeEtale a ha)
        (ModuleCat.{0} Sh) V.smallEtaleTopology U.smallEtaleTopology).symm
  exact Limits.preservesLimit_of_reflects_of_preserves _
    (sheafToPresheaf V.smallEtaleTopology (ModuleCat.{0} Sh))

/-- Restriction of complexes of sheaves preserves quasi-isomorphisms. -/
private theorem restrictComplex_quasiIso {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a)
    {K L : CochainComplex (Sheaf U.smallEtaleTopology (ModuleCat.{0} Sh)) ℕ} (f : K ⟶ L)
    (hf : QuasiIso f) : QuasiIso ((restrictComplex a ha).map f) := by
  have := restrict_zero a ha
  have := restrictSheaf_additive a ha
  have := restrictSheaf_preservesEpis a ha
  have := fun {X Y} (f : X ⟶ Y) ↦ restrictSheaf_preservesKernels a ha f
  have : (restrictSheaf a ha).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact HomologicalComplex.quasiIso_map_of_preservesHomology f (restrictSheaf a ha)

end LocalizationHelpers

/-- Paper: Complete Proposition A.3.6.9, p. 503. Restriction descends to the localizations over
the two augmentations, with the natural comparison on unlocalized complexes. -/
theorem restrict_localization {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a)
    {Ω : OrdinaryForms U} {Ω' : OrdinaryForms V} (e : (restrictComplex a ha).obj Ω.complex ≅ Ω'.complex) :
    ∃ F : (augmentedEquivalences Ω).Localization ⥤ (augmentedEquivalences Ω').Localization,
      Nonempty (localize Ω ⋙ F ≅ restrictOver a ha e ⋙ localize Ω') := by
  have hinv : (augmentedEquivalences Ω).IsInvertedBy (restrictOver a ha e ⋙ localize Ω') :=
    fun _ _ f hf ↦ (augmentedEquivalences Ω').Q_inverts _
      (restrictComplex_quasiIso a ha f.left hf)
  exact ⟨Localization.Construction.lift _ hinv,
    ⟨eqToIso (Localization.Construction.fac _ hinv)⟩⟩

/-- Paper: Complete Proposition A.3.6.9, p. 503. The identification `a₀⁻¹ Ω^•_{U₀} ≅ Ω^•_{V₀}` is the usual one:
on every affine étale object `W` of `V₀`, which is also an affine étale object of `U₀`, it is the
identity of the ordinary de Rham complex of the ring of `W`. -/
@[expose] def IsFormsRestriction {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a)
    {Ω : OrdinaryForms U} {Ω' : OrdinaryForms V}
    (e : (restrictComplex a ha).obj Ω.complex ≅ Ω'.complex) : Prop :=
  ∀ (W : V.AffineEtale) (r : ℕ)
      (x : (Ω.complex.X r).obj.obj (op ((Scheme.AffineEtale.Spec U).obj ((affineCompose a ha).obj W)))),
    (Ω'.atAffine W).hom.f r ((e.hom.f r).hom.app (op ((Scheme.AffineEtale.Spec V).obj W)) x) =
      (Ω.atAffine ((affineCompose a ha).obj W)).hom.f r x

/-- Paper: Complete Proposition A.3.6.9, p. 503. The ordinary forms of `U₀` restrict to ordinary forms of `V₀`
with the usual identification. -/
theorem exists_formsRestriction {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) (Ω : OrdinaryForms U) :
    ∃ (Ω' : OrdinaryForms V) (e : (restrictComplex a ha).obj Ω.complex ≅ Ω'.complex),
      IsFormsRestriction a ha e :=
  ⟨⟨(restrictComplex a ha).obj Ω.complex, fun W ↦ Ω.atAffine ((affineCompose a ha).obj W),
    fun _ _ u r ↦ Ω.natural _ _ ((affineCompose a ha).map u) r⟩, Iso.refl _, fun _ _ _ ↦ rfl⟩

/-- Paper: Complete Proposition A.3.6.9, p. 503 ("using the systems of étale coordinates they induce on `V`").
A map from the restriction to `V₀` of the chart sheaf of `(R, g)` to the chart sheaf of `(R', g')`
is the usual identification if, on every affine étale object `W` of `V₀`, it applies to every
exterior coefficient the map of marked lifts of `W` over `φ : R → R'` which induces the identity
on residues. The basis forms `dt_J` of the two frames correspond. -/
@[expose] def IsChartRestriction {R R' : CommAlgCat.{0} S} (φ : R →ₐ[S] R') {d : ℕ}
    {g : Chart S R d} {g' : Chart S R' d} (a : fibre ⟨R',d,g'⟩ ⟶ fibre ⟨R,d,g⟩) (ha : Etale a)
    {Ω : OrdinaryForms (fibre ⟨R,d,g⟩)} {Ω' : OrdinaryForms (fibre ⟨R',d,g'⟩)}
    (e : (restrictComplex a ha).obj Ω.complex ≅ Ω'.complex)
    (L : NaturalChart ⟨R,d,g⟩ Ω) (M : NaturalChart ⟨R',d,g'⟩ Ω')
    (c : (restrictOver a ha e).obj L.object ⟶ M.object) : Prop :=
  ∀ (W : (fibre ⟨R',d,g'⟩).AffineEtale)
      (D : FormalLift ⟨R,d,g⟩ ((Scheme.AffineEtale.Spec _).obj ((affineCompose a ha).obj W)))
      (D' : FormalLift ⟨R',d,g'⟩ ((Scheme.AffineEtale.Spec _).obj W)),
    ∃ ρ : D.A →ₐ[S] D'.A,
      (∀ x, ρ (D.fromRing x) = D'.fromRing (φ x)) ∧
      (∀ b, FormalLift.residue W D' (ρ b) = FormalLift.residue ((affineCompose a ha).obj W) D b) ∧
      ∀ r (x : D.complex.X r),
        (c.left.f r).hom.app (op ((Scheme.AffineEtale.Spec _).obj W))
            ((L.affine ((affineCompose a ha).obj W) D).hom.f r (AdicCompletion.of Ih _ x)) =
          (M.affine W D').hom.f r (AdicCompletion.of Ih (D'.complex.X r) (fun J ↦ ρ (x J)))

/-- Paper: Complete Proposition A.3.6.9, p. 503. For an étale arrow of affine charts with the inherited
coordinates, the restriction of the chart sheaf is the chart sheaf, by exactly one isomorphism of the
form `IsChartRestriction`. (The closed fibres are those of one fixed pair of frames `g₀`, `g₀'`, so
that the statement applies to several frames on the same arrow.) -/
theorem existsUnique_chartRestriction {R R' : CommAlgCat.{0} S} (φ : R →ₐ[S] R') {d₀ d : ℕ}
    (g₀ : Chart S R d₀) (g₀' : Chart S R' d₀) (g : Chart S R d) (g' : Chart S R' d)
    (hc₀ : Inherited ⟨R,d₀,g₀⟩ ⟨R',d₀,g₀'⟩ φ) (hc : Inherited ⟨R,d,g⟩ ⟨R',d,g'⟩ φ) :
    let a := fibreMap (X := ⟨R,d₀,g₀⟩) (Y := ⟨R',d₀,g₀'⟩) φ
    let ha := etale_fibreMap (X := ⟨R,d₀,g₀⟩) (Y := ⟨R',d₀,g₀'⟩) φ hc₀
    ∀ (Ω : OrdinaryForms (fibre ⟨R,d₀,g₀⟩)) (Ω' : OrdinaryForms (fibre ⟨R',d₀,g₀'⟩))
      (e : (restrictComplex a ha).obj Ω.complex ≅ Ω'.complex) (_ : IsFormsRestriction a ha e)
      (L : NaturalChart ⟨R,d,g⟩ Ω) (M : NaturalChart ⟨R',d,g'⟩ Ω'),
      ∃! c : (restrictOver a ha e).obj L.object ≅ M.object,
        IsChartRestriction (g := g) (g' := g') φ a ha e L M c.hom := by
  sorry

/-- Paper: Complete Proposition A.3.6.9, p. 503 (first sentence). The change `T_{g,g'}` between two systems of
étale coordinates on `U` is compatible with restriction along `a₀`: for the functor `F` on
localized categories induced by restriction (`restrict_localization`),
`F(T_{g₀,g₁}) = T_{g₀',g₁'}`, where `gᵢ'` are the coordinates induced on `V`, under the usual
identifications `c i` of the restricted chart sheaves (`IsChartRestriction`). Both changes are those
of `sheafChange`. The equation holds for every model of the forms and of the chart sheaves, and for every
`F` with its comparison `η`. -/
theorem restrict_change {R R' : CommAlgCat.{0} S}
    (φ : R →ₐ[S] R') {d : Fin 2 → ℕ} (g : ∀ i, Chart S R (d i)) (g' : ∀ i, Chart S R' (d i))
    (hc : ∀ i, Inherited ⟨R,d i,g i⟩ ⟨R',d i,g' i⟩ φ) :
    let X := fun i ↦ (⟨R,d i,g i⟩ : AffineChart)
    let Y := fun i ↦ (⟨R',d i,g' i⟩ : AffineChart)
    let a := fibreMap (X := X 0) (Y := Y 0) φ
    let ha := etale_fibreMap (X := X 0) (Y := Y 0) φ (hc 0)
    ∀ (Ω : OrdinaryForms (fibre (X 0))) (Ω' : OrdinaryForms (fibre (Y 0)))
      (e : (restrictComplex a ha).obj Ω.complex ≅ Ω'.complex) (_ : IsFormsRestriction a ha e)
      (L : ∀ i, NaturalChart (X i) Ω) (M : ∀ i, NaturalChart (Y i) Ω')
      (c : ∀ i, (restrictOver a ha e).obj (L i).object ≅ (M i).object)
      (_ : ∀ i, IsChartRestriction (g := g i) (g' := g' i) φ a ha e (L i) (M i) (c i).hom)
      (F : (augmentedEquivalences Ω).Localization ⥤ (augmentedEquivalences Ω').Localization)
      (η : localize Ω ⋙ F ≅ restrictOver a ha e ⋙ localize Ω'),
      η.inv.app (L 0).object ≫ F.map (sheafChange (L 0) (L 1)) ≫ η.hom.app (L 1).object ≫
          (localize Ω').map (c 1).hom =
        (localize Ω').map (c 0).hom ≫ sheafChange (M 0) (M 1) := by sorry

section RoofTransport

/-- Transport of a represented morphism along a functor of localizations. -/
private theorem rf2A_transport {C C' D D' : Type*} [Category C] [Category C'] [Category D]
    [Category D'] (Q : C ⥤ D) (Q' : C' ⥤ D') (F : D ⥤ D') (G : C ⥤ C') (η : Q ⋙ F ≅ G ⋙ Q')
    {L₀ L₁ B : C} {M₀ M₁ : C'} (c₀ : G.obj L₀ ≅ M₀) (c₁ : G.obj L₁ ≅ M₁)
    (T : Q.obj L₀ ⟶ Q.obj L₁) (T' : Q'.obj M₀ ⟶ Q'.obj M₁) (b₀ : L₀ ⟶ B) (b₁ : L₁ ⟶ B)
    (key : η.inv.app L₀ ≫ F.map T ≫ η.hom.app L₁ ≫ Q'.map c₁.hom = Q'.map c₀.hom ≫ T')
    (hT : T ≫ Q.map b₁ = Q.map b₀) :
    T' ≫ Q'.map (c₁.inv ≫ G.map b₁) = Q'.map (c₀.inv ≫ G.map b₀) := by
  have h₁ : F.map (Q.map b₁) ≫ η.hom.app B = η.hom.app L₁ ≫ Q'.map (G.map b₁) := η.hom.naturality b₁
  have h₀ : F.map (Q.map b₀) ≫ η.hom.app B = η.hom.app L₀ ≫ Q'.map (G.map b₀) := η.hom.naturality b₀
  have h2 : Q'.map c₁.hom ≫ Q'.map (c₁.inv ≫ G.map b₁) = Q'.map (G.map b₁) := by
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_assoc]
  have h3 : η.inv.app L₀ ≫ η.hom.app L₀ = 𝟙 (Q'.obj (G.obj L₀)) := η.inv_hom_id_app L₀
  rw [← cancel_epi (Q'.map c₀.hom), ← Category.assoc, ← key, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id_assoc]
  simp only [Category.assoc]
  rw [h2, ← h₁, ← Category.assoc (F.map T), ← CategoryTheory.Functor.map_comp, hT, h₀,
    ← Category.assoc, h3]
  exact Category.id_comp _

/-- An isomorphism followed by a quasi-isomorphism of sheaf complexes is a quasi-isomorphism. -/
private theorem rf2A_quasiIso_comp {V : Scheme.{0}}
    {K L M : CochainComplex (Sheaf V.smallEtaleTopology (ModuleCat.{0} Sh)) ℕ} (f : K ⟶ L) (g : L ⟶ M)
    (hf : IsIso f) (hg : QuasiIso g) : QuasiIso (f ≫ g) := inferInstance

end RoofTransport

/-- Paper: Complete Proposition A.3.6.9, p. 503. Restriction of a common roof: if `b₀, b₁` are arrows from
the two chart sheaves on `U` to one augmented complex which represent the change `T_{g₀,g₁}`, then
their restrictions to `V` represent the change `T_{g₀',g₁'}` between the inherited coordinates. With
`overlap_common_roof` this restricts the roofs of the affine frame changes. -/
theorem restrict_common_roof {R R' : CommAlgCat.{0} S}
    (φ : R →ₐ[S] R') {d : Fin 2 → ℕ} (g : ∀ i, Chart S R (d i)) (g' : ∀ i, Chart S R' (d i))
    (hc : ∀ i, Inherited ⟨R,d i,g i⟩ ⟨R',d i,g' i⟩ φ) :
    let X := fun i ↦ (⟨R,d i,g i⟩ : AffineChart)
    let Y := fun i ↦ (⟨R',d i,g' i⟩ : AffineChart)
    let a := fibreMap (X := X 0) (Y := Y 0) φ
    let ha := etale_fibreMap (X := X 0) (Y := Y 0) φ (hc 0)
    ∀ (Ω : OrdinaryForms (fibre (X 0))) (Ω' : OrdinaryForms (fibre (Y 0)))
      (e : (restrictComplex a ha).obj Ω.complex ≅ Ω'.complex) (_ : IsFormsRestriction a ha e)
      (L : ∀ i, NaturalChart (X i) Ω) (M : ∀ i, NaturalChart (Y i) Ω')
      (c : ∀ i, (restrictOver a ha e).obj (L i).object ≅ (M i).object)
      (_ : ∀ i, IsChartRestriction (g := g i) (g' := g' i) φ a ha e (L i) (M i) (c i).hom)
      (B : Over Ω.complex) (b : ∀ i, (L i).object ⟶ B),
      (∀ i, augmentedEquivalences Ω (b i)) →
      sheafChange (L 0) (L 1) ≫ (localize Ω).map (b 1) = (localize Ω).map (b 0) →
      let b' := fun i ↦ (c i).inv ≫ (restrictOver a ha e).map (b i)
      (∀ i, augmentedEquivalences Ω' (b' i)) ∧
        sheafChange (M 0) (M 1) ≫ (localize Ω').map (b' 1) = (localize Ω').map (b' 0) := by
  intro X Y a ha Ω Ω' e he L M c hcr B b hb hT b'
  obtain ⟨F, ⟨η⟩⟩ := restrict_localization a ha e
  have key := restrict_change φ g g' hc Ω Ω' e he L M c hcr F η
  refine ⟨fun i ↦ ?_, ?_⟩
  · exact rf2A_quasiIso_comp (c i).inv.left ((restrictComplex a ha).map (b i).left)
      ((Over.forget Ω'.complex).mapIso (c i).symm).isIso_hom
      (restrictComplex_quasiIso a ha (b i).left (hb i))
  · exact rf2A_transport (localize Ω) (localize Ω') F (restrictOver a ha e) η (c 0) (c 1)
      (sheafChange (L 0) (L 1)) (sheafChange (M 0) (M 1)) (b 0) (b 1) key hT

section WitnessHelpers

/-- Composition with the identity étale arrow is isomorphic to the identity functor. -/
private def composeEtaleIdIso (X : Scheme.{0}) (ha : Etale (𝟙 X)) :
    composeEtale (𝟙 X) ha ≅ 𝟭 _ :=
  haveI := etale_stable
  MorphismProperty.Over.mapId (P := @AlgebraicGeometry.Etale.{0}) ⊤ X

/-- Restriction of complexes along the identity étale arrow is isomorphic to the identity. -/
private def restrictComplexIdIso (X : Scheme.{0}) (ha : Etale (𝟙 X)) :
    restrictComplex (𝟙 X) ha ≅ 𝟭 _ :=
  letI := compose_continuous (𝟙 X) ha
  haveI : ((composeEtale (𝟙 X) ha).sheafPushforwardContinuous (ModuleCat.{0} Sh)
      X.smallEtaleTopology X.smallEtaleTopology).PreservesZeroMorphisms := restrict_zero (𝟙 X) ha
  NatIso.mapHomologicalComplex
      (Functor.sheafPushforwardContinuousId' (composeEtaleIdIso X ha) (ModuleCat.{0} Sh)
        X.smallEtaleTopology) (.up ℕ) ≪≫
    Functor.mapHomologicalComplexIdIso _ _

end WitnessHelpers

/-- Paper: Complete Proposition A.3.6.9, p. 503. On the identity neighborhood the actual
restriction has nonzero sections on the ordinary differential forms of the line. -/
theorem restriction_witness :
    let A := MvPolynomial (Fin 1) S
    let X : AffineChart := ⟨CommAlgCat.of S A,1,Graph.identityChart 1⟩
    let a := 𝟙 (fibre X)
    ∃ (ha : Etale a) (Ω : OrdinaryForms (fibre X)),
      Nonempty ((restrictComplex a ha).obj Ω.complex ≅ Ω.complex) ∧ Ω.complex.d 0 1 ≠ 0 ∧
      (composeEtale a ha).IsEquivalence := by
  intro A X a
  obtain ⟨Ω, hd, -⟩ := ordinary_line_witness
  have ha : Etale a := inferInstance
  refine ⟨ha, Ω, ⟨(restrictComplexIdIso (fibre X) ha).app Ω.complex⟩, hd, ?_⟩
  exact Functor.isEquivalence_of_iso (composeEtaleIdIso (fibre X) ha).symm

/-- Paper: Complete Proposition A.3.6.9, p. 503. The hypotheses of `restrict_change` hold together on the
line, for the two different frames `X` and `X + 1` and the identity arrow. The restricted forms have nonzero
differential and the two chart sheaves have nonzero augmentations. -/
theorem restrict_change_witness :
    let R := CommAlgCat.of S (MvPolynomial (Fin 1) S)
    let φ := AlgHom.id S R
    ∃ (g : Fin 2 → Chart S R 1) (hc : ∀ i, Inherited ⟨R,1,g i⟩ ⟨R,1,g i⟩ φ),
      let a := fibreMap (X := ⟨R,1,g 0⟩) (Y := ⟨R,1,g 0⟩) φ
      let ha := etale_fibreMap (X := ⟨R,1,g 0⟩) (Y := ⟨R,1,g 0⟩) φ (hc 0)
      ∃ (Ω Ω' : OrdinaryForms (fibre ⟨R,1,g 0⟩))
        (e : (restrictComplex a ha).obj Ω.complex ≅ Ω'.complex)
        (L : ∀ i, NaturalChart ⟨R,1,g i⟩ Ω) (M : ∀ i, NaturalChart ⟨R,1,g i⟩ Ω')
        (c : ∀ i, (restrictOver a ha e).obj (L i).object ≅ (M i).object)
        (F : (augmentedEquivalences Ω).Localization ⥤ (augmentedEquivalences Ω').Localization),
        (g 0).map (MvPolynomial.X 0) = MvPolynomial.X 0 ∧
        (g 1).map (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧
        IsFormsRestriction a ha e ∧
        (∀ i, IsChartRestriction (g := g i) (g' := g i) φ a ha e (L i) (M i) (c i).hom) ∧
        Nonempty (localize Ω ⋙ F ≅ restrictOver a ha e ⋙ localize Ω') ∧
        Ω.complex.d 0 1 ≠ 0 ∧ (∀ i, (L i).object.hom ≠ 0) := by
  intro R φ
  obtain ⟨g, g', Ω, L, L', hg, hg', hL, hL', hd, -, -⟩ := sheafChange_line_witness
  let G : Fin 2 → Chart S R 1 := fun i ↦ match i with | 0 => g | 1 => g'
  have hc (i : Fin 2) : Inherited ⟨R,1,G i⟩ ⟨R,1,G i⟩ φ :=
    ⟨RingHom.Etale.of_bijective Function.bijective_id, rfl, fun _ ↦ rfl⟩
  let a := fibreMap (X := ⟨R,1,G 0⟩) (Y := ⟨R,1,G 0⟩) φ
  let ha := etale_fibreMap (X := ⟨R,1,G 0⟩) (Y := ⟨R,1,G 0⟩) φ (hc 0)
  obtain ⟨Ω', e, he⟩ := exists_formsRestriction a ha Ω
  let Ls : ∀ i, NaturalChart ⟨R,1,G i⟩ Ω := fun i ↦ match i with | 0 => L | 1 => L'
  choose M _ using fun i ↦ (⟨Classical.choice (naturalChart_nonempty ⟨R,1,G i⟩ Ω'), trivial⟩ :
    ∃ _ : NaturalChart ⟨R,1,G i⟩ Ω', True)
  choose c hcr _ using fun i ↦
    existsUnique_chartRestriction φ (G 0) (G 0) (G i) (G i) (hc 0) (hc i) Ω Ω' e he (Ls i) (M i)
  obtain ⟨F, hF⟩ := restrict_localization a ha e
  refine ⟨G, hc, Ω, Ω', e, Ls, M, c, F, hg, hg', he, hcr, hF, hd, fun i ↦ ?_⟩
  match i with
  | 0 => exact hL
  | 1 => exact hL'

end Masullo.ADI.EtaleSite
