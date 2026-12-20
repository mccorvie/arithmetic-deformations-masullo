module

public import Masullo.AppendixA.PresentationSites.FlagSite
public import Masullo.AppendixA.CoordinateChange.SpecialFibreResiduals
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Masullo.AppendixA.GlobalSite.SmallEtaleHyperdescent_Imports

/-! Complete, Appendix A.

ADI v1, §5.6, pp. 66–67 (TeX lines 4373–4505): the complex on the small étale site.

Lemma 5.6.1 (`lem:i46-basis-hyperdescent`, TeX 4377–4385, proof through 4412) and Proposition 5.6.2
(`prop:globaletale`, TeX 4414–4437, proof through 4505). The site of presentations with chosen
equations over a smooth scheme (§5.7, TeX 4509ff.) begins in `Sec5j`.

Conventions (whole file). As in `Sec3n` (Proposition 3.5.3), a complex of sheaves of `Ŝ`-modules on
a small étale site is recorded by a representative `I`; when `I` is K-injective its derived sections
on an étale object `W` are the sections `EtaleSite.sections I W`. The special fibre
`X₀ = X ×_{Spec S} Spec ℤ` (`q ↦ 1`) is `EtaleSite.thickening f 0 = X ×_{Spec S} Spec(S/(h))`, and
`S/(h) = ℤ`.

Coherence (whole file). The printed statements concern coherent diagrams and maps of sheaf
complexes, not merely their values in derived categories (detecting an equivalence on a basis does
not construct the map). Lemma 5.6.1 is therefore stated for a strict presheaf of complexes compared
with the completed affine diagram in the localized *diagram* category, with the actual augmentation
of every hypercover required to be a homotopy limit cone (`basisHyperdescent`). The pullbacks of
Proposition 5.6.2 are natural *chain maps* on the sections of chosen models, with identities,
composition and the affine pullbacks of §3 imposed on the chosen chart identifications
(`globalPullback`), the adjoint form `K_Y → a₀,* K_X` of the sheaf map on base-change squares.

Deviation (whole file): Mathlib has no étale hypercovers and no inverse image between small étale
sites. Hypercovers are encoded as simplicial objects of the small étale site with the local filling
condition `localFill` (including degree zero), and the pullback `a₀⁻¹ 𝒦_Y → 𝒦_X` by its adjoint
chain maps on sections over all squares `V → W` lying over `a₀`. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Derived sections and their restriction maps -/

section SmallSiteSections

/-- Paper: Complete §A.5.6 (derived sections, as in Proposition 3.5.3). The complex of sections over an
étale object `W` of a complex of sheaves of `Ŝ`-modules on a small étale site. -/
@[expose] def sectionsCx {Z : Scheme.{0}}
    (I : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ) (W : Z.Etale) :
    CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (((sheafSections _ _).obj (op W)).mapHomologicalComplex (.up ℤ)).obj I

/-- Paper: Complete §A.5.6. The restriction `RΓ(W', I) → RΓ(W, I)` along an arrow `u : W → W'` of the
small étale site, for a K-injective representative `I`. -/
@[expose] def sectionsMap {Z : Scheme.{0}}
    (I : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ) {W W' : Z.Etale}
    (u : W ⟶ W') : EtaleSite.sections I W' ⟶ EtaleSite.sections I W :=
  DerivedCategory.Q.map
    ((NatTrans.mapHomologicalComplex ((sheafSections _ _).map u.op) (.up ℤ)).app I)

/-- Paper: Complete §A.5.6. The chain-level restriction `Γ(W, I) → Γ(V, I)` of sections along an arrow
`u : V → W` of the small étale site (its image in `D(Ŝ)` is `sectionsMap I u`). -/
@[expose] def sectionsMapCx {Z : Scheme.{0}}
    (I : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
    {V W : Z.Etale} (u : V ⟶ W) : sectionsCx I W ⟶ sectionsCx I V :=
  (NatTrans.mapHomologicalComplex ((sheafSections _ _).map u.op) (.up ℤ)).app I

end SmallSiteSections

/-! ### Lemma 5.6.1: hyperdescent on the basis of affines with étale coordinates -/

section BasisHyperdescent

/-- Paper: Complete Lemma A.5.6.1, p. 543. An étale `S`-algebra map gives an étale map of spectra. -/
theorem etale_specMap {R R' : CommAlgCat.{0} S} (φ : R →ₐ[S] R') (hφ : φ.toRingHom.Etale) :
    Etale (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hφ

/-- Paper: Complete Lemma A.5.6.1, p. 543. The affine étale object `Spec R' → Spec R` of the small étale site of
`Spec R` given by an étale `S`-algebra map `R → R'`. -/
@[expose] def specEtaleObj {R R' : CommAlgCat.{0} S} (φ : R →ₐ[S] R') (hφ : φ.toRingHom.Etale) :
    (Spec (CommRingCat.of R)).Etale :=
  @Scheme.Etale.mk _ _ (Spec.map (CommRingCat.ofHom φ.toRingHom)) (etale_specMap φ hφ)

/-- Paper: Complete Lemma A.5.6.1, p. 543 (proof; "augmented étale hypercover"). The local filling condition
of an étale hypercover, a simplicial object `D` of the small étale site of `Z`: in every degree
`n ≥ 0` (degree zero included), every compatible family of maps `V → D_k` for the proper faces
`k → n` (for `n = 0` the empty family) lifts to `D_n` étale-locally on `V`. Together with an
augmentation to the terminal object this is the hypercover condition `D_n → (cosk_{n-1} D)_n`
covering. -/
@[expose] def localFill {Z : Scheme.{0}} (D : SimplexCategoryᵒᵖ ⥤ Z.Etale) : Prop :=
  ∀ (n : SimplexCategory) (V : Z.Etale)
    (b : ∀ k : SimplexCategory, k.len < n.len → (k ⟶ n) → (V ⟶ D.obj (op k))),
    (∀ k l hk hl (u : k ⟶ l) (v : l ⟶ n),
      b k hk (u ≫ v) = b l hl v ≫ D.map u.op) →
    ∃ R ∈ Z.smallEtaleTopology V, ∀ (W : Z.Etale) (t : W ⟶ V), R t →
      ∃ x : W ⟶ D.obj (op n), ∀ k hk (u : k ⟶ n), x ≫ D.map u.op = t ≫ b k hk u

open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone diagramEquivalences) in
/-- Paper: Complete Lemma A.5.6.1, p. 543, `lem:i46-basis-hyperdescent`, display (A.5.6.1), ADI TeX lines 4377–4412.
Let `U` be an affine with étale coordinates and `𝒬` the completed affine diagram (4.2.29), built
from a coherent Kan model (`Coherent K`, `Sec4m2`; strict diagram `completedCh K`). There is a
strict
presheaf `F` of complexes of `Ŝ`-modules on the small étale site of `U` such that
* on the basis of affines with étale coordinates étale over `U`, `F` agrees with `𝒬` as a
  *diagram*: for every small diagram `A` of such affines realized by a diagram `W` of étale
  `U`-schemes, `A ⋙ completedCh K` and `W ⋙ F` are isomorphic in the localization of `J`-diagrams
  at objectwise quasi-isomorphisms;
* coproducts are evaluated by products: `F` sends every coproduct decomposition of an étale
  `U`-scheme to a product (an affine mapping to a coproduct splits along a clopen partition);
* hyperdescent (5.6.1): for every augmented étale hypercover `a : U → D` (simplicial object with
  `localFill`) whose terms are coproducts of affines with étale coordinates, the augmentation
  `F(U) → F(D_•)` is a homotopy limit cone (i.e. `𝒬(U) ≃ Tot 𝒬(U_•)`).

Deviation: hypercovers are encoded through `localFill` (Mathlib has no étale hypercovers). -/
theorem basisHyperdescent {Ch : Choices} (K : KanModel Ch) (_H : Coherent K) (U : AffObj) :
    let Z := Spec (CommRingCat.of U.ring)
    let B := fun (R : AffObj) (φ : U ⟶ R) (e : (toAlg φ).toRingHom.Etale) ↦
      specEtaleObj (toAlg φ) e
    ∃ F : Z.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ,
      (∀ (J : Type 1) [Category.{0} J] (A : J ⥤ AffObj) (W : J ⥤ Z.Etaleᵒᵖ)
        (φ : ∀ j, U ⟶ A.obj j) (e : ∀ j, (toAlg (φ j)).toRingHom.Etale)
        (i : ∀ j, (W.obj j).unop ≅ B _ (φ j) (e j)),
        (∀ {j k} (u : j ⟶ k), (W.map u).unop.left ≫ (i j).hom.left =
          (i k).hom.left ≫ Spec.map (CommRingCat.ofHom (toAlg (A.map u)).toRingHom)) →
        let L := (diagramEquivalences (qis Sh) J).Q
        Nonempty (L.obj (A ⋙ completedCh K) ≅ L.obj (W ⋙ F))) ∧
      (∀ (V : Z.Etale) (ι : Type) (Y : ι → Z.Etale) (j : ∀ a, Y a ⟶ V),
        IsColimit (Cofan.mk V j) →
        Nonempty (IsLimit (Fan.mk (F.obj (op V)) (fun a ↦ F.map (j a).op)))) ∧
      ∀ (D : SimplexCategoryᵒᵖ ⥤ Z.Etale)
        (a : (Functor.const SimplexCategory).obj (op (Scheme.Etale.mk (𝟙 Z))) ⟶ D.rightOp),
        localFill D →
        (∀ n, ∃ (ι : Type) (R : ι → AffObj) (φ : ∀ j, U ⟶ R j)
          (e : ∀ j, (toAlg (φ j)).toRingHom.Etale)
          (i : ∀ j, B (R j) (φ j) (e j) ⟶ D.obj n), Nonempty (IsColimit (Cofan.mk _ i))) →
        IsHomotopyLimitCone (qis Sh)
          ((Functor.constComp _ _ F).inv ≫ Functor.whiskerRight a F) := by
  sorry

section Sec5iConstCover

/-- Maps into the terminal object `Z → Z` of the small étale site are unique. -/
private theorem sec5i_toTerminal_ext {Z : Scheme.{0}} {W : Z.Etale}
    (x y : W ⟶ Scheme.Etale.mk (𝟙 Z)) : x = y := by
  refine MorphismProperty.Over.Hom.ext ?_
  have hx := MorphismProperty.Over.w x
  have hy := MorphismProperty.Over.w y
  exact ((Category.comp_id _).symm.trans hx).trans ((Category.comp_id _).symm.trans hy).symm

/-- The constant simplicial object at the terminal object satisfies the local filling condition
(every matching family lifts globally and uniquely). -/
private theorem sec5i_localFill_const (Z : Scheme.{0}) :
    localFill ((Functor.const SimplexCategoryᵒᵖ).obj (Scheme.Etale.mk (𝟙 Z))) := by
  intro n V b _
  refine ⟨⊤, Z.smallEtaleTopology.top_mem V, fun W t _ ↦ ?_⟩
  have x : W ⟶ Scheme.Etale.mk (𝟙 Z) := MorphismProperty.Over.homMk W.hom (Category.comp_id _)
  exact ⟨x, fun k hk u ↦ sec5i_toTerminal_ext _ _⟩

end Sec5iConstCover

/-- Paper: Complete Lemma A.5.6.1, p. 543 (joint non-vacuity). For the polynomial line `U = S[x]` with the
identity étale coordinate there are a coherent Kan model (the hypothesis of `basisHyperdescent`),
the identity is an étale map (so `U` lies in the basis), the constant simplicial object at `U`
satisfies the hypercover condition `localFill`, and `𝒬(U)` is nonzero. -/
theorem constantCover_joint :
    let U : AffObj := ⟨CommAlgCat.of S P[1], ⟨1, ⟨Graph.identityChart 1⟩⟩⟩
    let Z := Spec (CommRingCat.of U.ring)
    let D := (Functor.const SimplexCategoryᵒᵖ).obj (Scheme.Etale.mk (𝟙 Z))
    ∃ (Ch : Choices) (K : KanModel Ch) (_ : Coherent K),
      (toAlg (𝟙 U)).toRingHom.Etale ∧ localFill D ∧ ¬ IsZero ((completedDiagram K).obj U) := by
  intro U Z D
  obtain ⟨Ch⟩ := choices_nonempty
  obtain ⟨K, ⟨H⟩⟩ := kan Ch
  refine ⟨Ch, K, H, ?_, sec5i_localFill_const Z, fun hz ↦ ?_⟩
  · exact RingHom.Etale.of_bijective (f := (toAlg (𝟙 U)).toRingHom)
      ⟨fun _ _ hxy ↦ hxy, fun y ↦ ⟨y, rfl⟩⟩
  · obtain ⟨e⟩ := completedDiagram_obj_iso K U
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hnz⟩ := FramedPresentation.permutation_witness
    have hnz' : ¬ IsZero (AffineChart.object ⟨U.ring, 1, Graph.identityChart 1⟩) := hnz
    have hiso := AffineChart.change_isIso (R := U.ring) (Ch.chart U) (Graph.identityChart 1)
    exact hnz' ((hz.of_iso e.symm).of_iso
      (@asIso _ _ _ _ (AffineChart.change (Ch.chart U) (Graph.identityChart 1)) hiso).symm)

end BasisHyperdescent

/-! ### Proposition 5.6.2: the complex on the small étale site -/

section GlobalEtale

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Proposition A.5.6.2, p. 544. An `S`-algebra map carries `hR` into `hR'`. -/
theorem hIdeal_le_comap_sec5i {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    (φ : R →ₐ[S] R') : hIdeal R ≤ (hIdeal R').comap φ.toRingHom := by
  rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  exact Ideal.subset_span rfl

/-- Paper: Complete Proposition A.5.6.2, p. 544. The map `R/hR → R'/hR'` of special fibres induced by
`φ : R → R'`; on spectra it is the map `U'₀ → U₀` of special fibres (used in place of the unexposed
`EtaleSite.fibreMap`, with which it agrees by uniqueness on residue classes). -/
@[expose] def fibreHom {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    (φ : R →ₐ[S] R') : (R ⧸ hIdeal R) →+* (R' ⧸ hIdeal R') :=
  Ideal.quotientMap _ φ.toRingHom (hIdeal_le_comap_sec5i φ)

/-- Paper: Complete Proposition A.5.6.2, p. 544. The base ideal `(h)` of `S` is carried into `hR` by the
structure map of any `S`-algebra `R`. -/
theorem hIdeal_one_le_comap (R : Type) [CommRing R] [Algebra S R] :
    (hIdeal S) ^ (0 + 1) ≤ (hIdeal R).comap (algebraMap S R) := by
  rw [zero_add, pow_one, hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
    Ideal.mem_comap, Algebra.algebraMap_self, RingHom.id_apply]
  exact Ideal.subset_span rfl

section Sec5iPushout

/-- `R/hR` is the pushout of `R` and `S/(h)` over `S`. -/
private theorem sec5i_isPushout_quot (R : Type) [CommRing R] [Algebra S R] :
    IsPushout (CommRingCat.ofHom (algebraMap S R))
      (CommRingCat.ofHom (Ideal.Quotient.mk ((hIdeal S) ^ (0 + 1))))
      (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal R)))
      (CommRingCat.ofHom (Ideal.quotientMap (hIdeal R) (algebraMap S R)
        (hIdeal_one_le_comap R))) := by
  have hw : CommRingCat.ofHom (algebraMap S R) ≫ CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal R)) =
      CommRingCat.ofHom (Ideal.Quotient.mk ((hIdeal S) ^ (0 + 1))) ≫
        CommRingCat.ofHom (Ideal.quotientMap (hIdeal R) (algebraMap S R)
          (hIdeal_one_le_comap R)) := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, Ideal.quotientMap_comp_mk]
  have hk : ∀ s : PushoutCocone (CommRingCat.ofHom (algebraMap S R))
      (CommRingCat.ofHom (Ideal.Quotient.mk ((hIdeal S) ^ (0 + 1)))),
      ∀ a ∈ hIdeal R, s.inl.hom a = 0 := by
    intro s
    have hle : hIdeal R ≤ RingHom.ker s.inl.hom := by
      rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      have h1 := congrArg (fun k ↦ k.hom h) s.condition
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h1
      rw [h1]
      have h0 : Ideal.Quotient.mk ((hIdeal S) ^ (0 + 1)) h = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, zero_add, pow_one, hIdeal, Algebra.algebraMap_self,
          RingHom.id_apply]
        exact Ideal.subset_span rfl
      rw [h0, map_zero]
    exact fun a ha ↦ hle ha
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ CommRingCat.ofHom (Ideal.Quotient.lift (hIdeal R) s.inl.hom (hk s))) ?_ ?_ ?_⟩⟩
  · intro s
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Ideal.Quotient.lift_mk]
  · intro s
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_))
    have h1 := congrArg (fun k ↦ k.hom x) s.condition
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h1
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Ideal.quotientMap_mk, Ideal.Quotient.lift_mk]
    exact h1
  · intro s m hm _
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_))
    have h1 := congrArg (fun k ↦ k.hom x) hm
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h1
    simp only [CommRingCat.hom_ofHom, RingHom.comp_apply, Ideal.Quotient.lift_mk]
    exact h1

/-- Pasting of pullback squares, with the outer legs given up to equality (stated in an abstract
category so that no unfolding is needed at the use site). -/
private theorem sec5i_isPullback_of_bot {C : Type*} [Category C] {X₁₁ X₁₂ X₂₁ X₂₂ X₃₁ X₃₂ : C}
    {h₁₁ : X₁₁ ⟶ X₁₂} {h₂₁ : X₂₁ ⟶ X₂₂} {h₃₁ : X₃₁ ⟶ X₃₂} {v₁₁ : X₁₁ ⟶ X₂₁} {v₁₂ : X₁₂ ⟶ X₂₂}
    {v₂₁ : X₂₁ ⟶ X₃₁} {v₂₂ : X₂₂ ⟶ X₃₂} {l : X₁₁ ⟶ X₃₁} {r : X₁₂ ⟶ X₃₂}
    (s : IsPullback h₁₁ l r h₃₁) (hl : v₁₁ ≫ v₂₁ = l) (hr : v₁₂ ≫ v₂₂ = r)
    (p : h₁₁ ≫ v₁₂ = v₁₁ ≫ h₂₁) (t : IsPullback h₂₁ v₂₁ v₂₂ h₃₁) : IsPullback h₁₁ v₁₁ v₁₂ h₂₁ := by
  subst hl hr
  exact IsPullback.of_bot s p t

end Sec5iPushout

/-- Paper: Complete Proposition A.5.6.2, p. 544. An affine étale chart `U = Spec R → X` over `S` whose smooth
affine source has étale coordinates `g` (Definition 2.2.1): the data `(R, g)` of an affine chart
(`AffineChart`, Proposition 3.4.19) together with an étale `S`-morphism `Spec R → X`. -/
structure EtaleChartOver where
  /-- The coordinate ring of `U`. -/
  R : CommAlgCat.{0} S
  /-- The number of étale coordinates. -/
  dim : ℕ
  /-- The étale coordinates `g`. -/
  chart : Chart S R dim
  /-- The étale map `U → X`. -/
  map : Spec (CommRingCat.of R) ⟶ X
  /-- `U → X` is étale. -/
  etale : Etale map
  /-- `U → X` is an `S`-morphism. -/
  over : map ≫ f = Spec.map (CommRingCat.ofHom (algebraMap S R))

variable {f}

/-- Paper: Complete Proposition A.5.6.2, p. 544. The affine chart `(R, g)` underlying an étale chart of `X`. -/
@[expose] def EtaleChartOver.toAffineChart (c : EtaleChartOver f) : AffineChart :=
  ⟨c.R, c.dim, c.chart⟩

/-- Paper: Complete Proposition A.5.6.2, p. 544. The square defining `U₀ → X₀` commutes over `Spec S`. -/
theorem EtaleChartOver.fibreTo_comm (c : EtaleChartOver f) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal c.R))) ≫ c.map) ≫ f =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap (hIdeal c.R) (algebraMap S c.R)
        (hIdeal_one_le_comap c.R))) ≫ EtaleSite.base 0 := by
  rw [Category.assoc, c.over, EtaleSite.base, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, Ideal.quotientMap_comp_mk]

/-- Paper: Complete Proposition A.5.6.2, p. 544. The special fibre `U₀ = Spec(R/hR) → X₀` of an étale chart. -/
@[expose] def EtaleChartOver.fibreTo (c : EtaleChartOver f) :
    EtaleSite.fibre c.toAffineChart ⟶ EtaleSite.thickening f 0 :=
  pullback.lift _ _ c.fibreTo_comm

/-- Paper: Complete Proposition A.5.6.2, p. 544. `U₀ = U ×_X X₀`: the special fibre of the chart is the base
change of `U → X` along `X₀ → X`. -/
theorem EtaleChartOver.isPullback_fibreTo (c : EtaleChartOver f) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal c.R)))) c.fibreTo c.map
      (pullback.fst f (EtaleSite.base 0)) := by
  have h2 : c.fibreTo ≫ pullback.snd f (EtaleSite.base 0) =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap (hIdeal c.R) (algebraMap S c.R)
        (hIdeal_one_le_comap c.R))) := pullback.lift_snd _ _ c.fibreTo_comm
  exact sec5i_isPullback_of_bot
    (isPullback_SpecMap_of_isPushout _ _ _ _ (sec5i_isPushout_quot c.R)) h2 c.over
    (pullback.lift_fst _ _ c.fibreTo_comm).symm (IsPullback.of_hasPullback f (EtaleSite.base 0))

/-- Paper: Complete Proposition A.5.6.2, p. 544. `U₀ → X₀` is étale (base change of `U → X`). -/
theorem EtaleChartOver.etale_fibreTo (c : EtaleChartOver f) : Etale c.fibreTo := by
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)
    c.isPullback_fibreTo c.etale

/-- Paper: Complete Proposition A.5.6.2, p. 544. `U₀` as an object of the small étale site of `X₀`. -/
@[expose] def EtaleChartOver.fibreObj (c : EtaleChartOver f) : (EtaleSite.thickening f 0).Etale :=
  @Scheme.Etale.mk _ _ c.fibreTo c.etale_fibreTo

variable (f) in
/-- Paper: Complete Proposition A.5.6.2, p. 544, ADI TeX lines 4422–4424. The special fibre of `𝒦` is the de Rham
complex: for every affine étale `W = Spec B → X₀`, the derived reduction `RΓ(W, 𝒦) ⊗^L_Ŝ ℤ` (along
`q ↦ 1`) is `Ω^•_{B/ℤ}`, naturally in `W`; the comparison along `W' → W` is the de Rham map of the
ring map `B → B'`, specified on every exterior monomial `b · db₁ ∧ ⋯ ∧ db_r`. On affines this is the
sheaf statement `𝒦 ⊗^L_Ŝ ℤ ≃ Ω^•_{X₀/ℤ}`, since derived sections commute with the cofibre of `h` and
the sheaves of differentials have no higher cohomology on affines. -/
@[expose] def HasDeRhamFibre
    (I : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ) :
    Prop :=
  let F := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
    ADII.completedBaseAug).functor
  let Z := EtaleSite.thickening f 0
  let dr := fun V : Z.AffineEtale ↦ KaehlerDifferential.deRhamComplex ℤ V.left.unop
  let emb := ComplexShape.embeddingUpNat
  ∃ e : ∀ V : Z.AffineEtale,
      F.obj (EtaleSite.sections I ((Scheme.AffineEtale.Spec Z).obj V)) ≅
        DerivedCategory.Q.obj ((dr V).extend emb),
    ∀ {V V' : Z.AffineEtale} (u : V' ⟶ V), ∃ p : dr V ⟶ dr V',
      F.map (sectionsMap I ((Scheme.AffineEtale.Spec Z).map u)) ≫ (e V').hom =
          (e V).hom ≫ DerivedCategory.Q.map (HomologicalComplex.extendMap p emb) ∧
        ∀ r (b : V.left.unop) (a : Fin r → V.left.unop),
          p.f r (b • exteriorPower.ιMulti V.left.unop r
              (fun j ↦ KaehlerDifferential.D ℤ V.left.unop (a j))) =
            u.left.unop.hom b • exteriorPower.ιMulti V'.left.unop r
              (fun j ↦ KaehlerDifferential.D ℤ V'.left.unop (u.left.unop.hom (a j)))

variable (f) in
/-- Paper: Complete Proposition A.5.6.2, p. 544, `prop:globaletale`, ADI TeX lines 4414–4437. The properties of
the complex `𝒦_X` on `(X₀)_ét` (K-injective representative `I`):
* derived `h`-completeness: the derived sections on every étale object are derived `h`-complete
  (`IsHComplete`, Definition 2.4.1; this is equivalent to derived `h`-completeness of `𝒦_X`, since
  derived sections commute with derived limits and detect zero objects);
* derived reduction modulo `h` equal to `Ω^•_{X₀/ℤ}` (`HasDeRhamFibre`).

The derived identification of the special fibre as a map of *sheaf* complexes is `sheafFibre`. The
sections formula (5.6.2) and its compatibility with the affine pullbacks of §3 are conditions on
the chosen chart identifications, so they are fields of `GlobalModel` (`chartIso`,
`chartIso_map`) and not part of this predicate. -/
@[expose] def IsGlobalComplex
    (I : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ) :
    Prop :=
  I.IsKInjective ∧ (∀ W, IsHComplete (sectionsCx I W)) ∧ HasDeRhamFibre f I

variable (f) in
/-- Paper: Complete Proposition A.5.6.2, p. 544, ADI TeX lines 4422–4424 ("with derived reduction modulo `h`
equal to `Ω^•_{X₀/ℤ}`"), as a statement about sheaf complexes. There are ordinary de Rham forms
`Ω` on `(X₀)_ét` (`EtaleSite.OrdinaryForms`, Definition 3.6.7) and an endomorphism `t` of `I`
acting by `h` on all sections (`EtaleSite.IsHAction`, as in `Sec3t`), whose cone
`I ⊗^L_Ŝ ℤ = cone(t)` is isomorphic to `Ω^•_{X₀/ℤ}` in the derived category of sheaves. -/
@[expose] def sheafFibre (I : CochainComplex
    (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ) : Prop :=
  ∃ (Ω : EtaleSite.OrdinaryForms (EtaleSite.thickening f 0)) (t : I ⟶ I),
    EtaleSite.IsHAction I t ∧ Nonempty (DerivedCategory.Q.obj (CochainComplex.mappingCone t) ≅
      DerivedCategory.Q.obj (Ω.complex.extend ComplexShape.embeddingUpNat))

variable (f) in
/-- Paper: Complete Proposition A.5.6.2, p. 544, `prop:globaletale`. A model of `𝒦_X`: a representative `I`
with the properties of `IsGlobalComplex`, the sheaf-level special fibre `sheafFibre`, and chosen
identifications (5.6.2) `RΓ(U₀, 𝒦_X) ≃ q-Ω^•_{R,g}` (`AffineChart.object`) for every étale chart
`U = Spec R → X` with étale coordinates `g` and special fibre `U₀ = U ×_X X₀`. "These identifications
give the affine pullbacks of §3" is the condition `chartIso_map` on the chosen identifications
themselves; the pullbacks of `globalPullback` are tied to the same identifications. -/
structure GlobalModel where
  /-- The representative of `𝒦_X`. -/
  I : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ
  /-- K-injectivity, completeness, and the de Rham fibre on sections. -/
  global : IsGlobalComplex f I
  /-- The derived reduction modulo `h` is `Ω^•_{X₀/ℤ}` as a sheaf complex. -/
  fibre : sheafFibre f I
  /-- The chosen chart identifications (5.6.2). -/
  chartIso : ∀ c : EtaleChartOver f, EtaleSite.sections I c.fibreObj ≅ c.toAffineChart.object
  /-- The identifications `chartIso` give the affine pullbacks of §3: for a map `U' → U` of étale charts
  over `X` with ring map `φ : R → R'`, restriction of derived sections along `U'₀ → U₀` corresponds
  under `chartIso` to the affine pullback `AffineChart.map φ` of Proposition 3.4.19. -/
  chartIso_map : ∀ (c c' : EtaleChartOver f) (φ : c.R →ₐ[S] c'.R),
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c.map = c'.map →
    ∀ u : c'.fibreObj ⟶ c.fibreObj, u.left = Spec.map (CommRingCat.ofHom (fibreHom φ)) →
      sectionsMap I u ≫ (chartIso c').hom =
        (chartIso c).hom ≫ AffineChart.map (X := c.toAffineChart) (Y := c'.toAffineChart) φ

/-- Paper: Complete Proposition A.5.6.2, p. 544. The special fibre `a₀ : X₀ → Y₀` of an `S`-morphism
`a : X → Y`. -/
@[expose] def specialMap {Y : Scheme.{0}} {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y)
    (ha : a ≫ g = f) : EtaleSite.thickening f 0 ⟶ EtaleSite.thickening g 0 :=
  pullback.map f (EtaleSite.base 0) g (EtaleSite.base 0) a (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ha]) (by rw [Category.comp_id, Category.id_comp])

section Sec5iSpecialMap

private theorem sec5i_specialMap_fst {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f) :
    specialMap a ha ≫ pullback.fst g (EtaleSite.base 0) = pullback.fst f (EtaleSite.base 0) ≫ a :=
  pullback.lift_fst _ _ _

private theorem sec5i_specialMap_snd {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f) :
    specialMap a ha ≫ pullback.snd g (EtaleSite.base 0) = pullback.snd f (EtaleSite.base 0) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

private theorem sec5i_comp_fst {C : Type*} [Category C] {P Q R X Y Z : C} {u : P ⟶ Q} {v : Q ⟶ R}
    {w : P ⟶ R} {p : P ⟶ X} {q : Q ⟶ Y} {r : R ⟶ Z} {a : X ⟶ Y} {b : Y ⟶ Z}
    (hu : u ≫ q = p ≫ a) (hv : v ≫ r = q ≫ b) (hw : w ≫ r = p ≫ a ≫ b) :
    w ≫ r = (u ≫ v) ≫ r := by
  rw [hw, Category.assoc, hv, ← Category.assoc u, hu, Category.assoc]

private theorem sec5i_comp_snd {C : Type*} [Category C] {P Q R Z : C} {u : P ⟶ Q} {v : Q ⟶ R}
    {w : P ⟶ R} {p : P ⟶ Z} {q : Q ⟶ Z} {r : R ⟶ Z}
    (hu : u ≫ q = p) (hv : v ≫ r = q) (hw : w ≫ r = p) : w ≫ r = (u ≫ v) ≫ r := by
  rw [hw, Category.assoc, hv, hu]

end Sec5iSpecialMap

/-- Paper: Complete Proposition A.5.6.2, p. 544. The special fibre of a composite is the composite of the
special fibres. -/
theorem specialMap_comp {Y Z : Scheme.{0}} {g : Y ⟶ Spec (CommRingCat.of S)}
    {k : Z ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (b : Y ⟶ Z) (ha : a ≫ g = f) (hb : b ≫ k = g) :
    specialMap (a ≫ b) (by rw [Category.assoc, hb, ha]) = specialMap a ha ≫ specialMap b hb := by
  refine pullback.hom_ext ?_ ?_
  · exact sec5i_comp_fst (sec5i_specialMap_fst a ha) (sec5i_specialMap_fst b hb)
      (sec5i_specialMap_fst (a ≫ b) _)
  · exact sec5i_comp_snd (sec5i_specialMap_snd a ha) (sec5i_specialMap_snd b hb)
      (sec5i_specialMap_snd (a ≫ b) _)

end GlobalEtale

section GlobalPullback

/-- Paper: Complete Proposition A.5.6.2, p. 544, last assertions, ADI TeX lines 4433–4436 ("There is a pullback
`a₀⁻¹𝒦_Y → 𝒦_X`, compatible with composition. It is an equivalence if `a` is étale"), with the
proof, TeX 4472–4505 ("compatible with composition also before passage to the ordinary derived
category"). There are models `M f hf` of `𝒦_X` for all smooth `X` (chosen together with the
comparisons), and natural chain maps `θ_a(W, V, t) : Γ(W, 𝒦_Y) → Γ(V, 𝒦_X)` for every étale
`W → Y₀`, `V → X₀` and every map `t : V → W` over `a₀` (the adjoint form `𝒦_Y → a₀,* 𝒦_X` of the
pullback on sections), such that
* they commute with restriction along arrows of both small étale sites (naturality on squares);
* they are compatible with composition: `θ_{b a}(W, U, s ≫ t) = θ_b(W, V, t) ≫ θ_a(V, U, s)`;
* `θ_{id}(W, W, id) = id`;
* if `a` is étale, `θ_a(W, V, t)` is a quasi-isomorphism whenever `t` is an isomorphism;
* on special fibres of étale charts `d → c` over `a` they are the affine pullbacks
  `AffineChart.map φ` of §3, under the chosen chart identifications of the models. -/
theorem globalPullback :
    ∃ (M : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)), Smooth f → GlobalModel f)
      (θ : ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
        (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
        (W : (EtaleSite.thickening g 0).Etale) (V : (EtaleSite.thickening f 0).Etale)
        (t : V.left ⟶ W.left), t ≫ W.hom = V.hom ≫ specialMap a ha →
          (sectionsCx (M g hg).I W ⟶ sectionsCx (M f hf).I V)),
      (∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
          (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
          {W₁ W₂ : (EtaleSite.thickening g 0).Etale} {V₁ V₂ : (EtaleSite.thickening f 0).Etale}
          (u : W₁ ⟶ W₂) (v : V₁ ⟶ V₂) (t₁ : V₁.left ⟶ W₁.left) (t₂ : V₂.left ⟶ W₂.left)
          (h₁ : t₁ ≫ W₁.hom = V₁.hom ≫ specialMap a ha)
          (h₂ : t₂ ≫ W₂.hom = V₂.hom ≫ specialMap a ha), v.left ≫ t₂ = t₁ ≫ u.left →
          sectionsMapCx (M g hg).I u ≫ θ a ha hf hg W₁ V₁ t₁ h₁ =
            θ a ha hf hg W₂ V₂ t₂ h₂ ≫ sectionsMapCx (M f hf).I v) ∧
      (∀ {X Y Z : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
          {k : Z ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (b : Y ⟶ Z) (ha : a ≫ g = f)
          (hb : b ≫ k = g) (hab : (a ≫ b) ≫ k = f) (hf : Smooth f) (hg : Smooth g) (hk : Smooth k)
          (W : (EtaleSite.thickening k 0).Etale) (V : (EtaleSite.thickening g 0).Etale)
          (U : (EtaleSite.thickening f 0).Etale) (t : V.left ⟶ W.left) (s : U.left ⟶ V.left)
          (ht : t ≫ W.hom = V.hom ≫ specialMap b hb) (hs : s ≫ V.hom = U.hom ≫ specialMap a ha)
          (hc : (s ≫ t) ≫ W.hom = U.hom ≫ specialMap (a ≫ b) hab),
          θ (a ≫ b) hab hf hk W U (s ≫ t) hc = θ b hb hg hk W V t ht ≫ θ a ha hf hg V U s hs) ∧
      (∀ {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} (hf : Smooth f)
          (W : (EtaleSite.thickening f 0).Etale) h₁,
          θ (𝟙 X) (Category.id_comp f) hf hf W W (𝟙 _) h₁ = 𝟙 _) ∧
      (∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
          (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g), Etale a →
          ∀ W V t h₁, IsIso t → QuasiIso (θ a ha hf hg W V t h₁)) ∧
      ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
        (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
        (c : EtaleChartOver g) (d : EtaleChartOver f) (φ : c.R →ₐ[S] d.R),
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c.map = d.map ≫ a →
        let t := Spec.map (CommRingCat.ofHom (fibreHom φ))
        ∃ ht, DerivedCategory.Q.map (θ a ha hf hg c.fibreObj d.fibreObj t ht) ≫
          ((M f hf).chartIso d).hom = ((M g hg).chartIso c).hom ≫
            AffineChart.map (X := c.toAffineChart) (Y := d.toAffineChart) φ := by
  sorry

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} in
/-- Paper: Complete Proposition A.5.6.2, p. 544, `prop:globaletale`, first assertions, ADI TeX lines 4414–4433. For
`X` smooth over `S = ℤ[q]` there is a model of `𝒦_X`: a derived `h`-complete complex of
`Ŝ`-modules on `(X₀)_ét` whose derived reduction modulo `h` is `Ω^•_{X₀/ℤ}` (as sheaf complexes,
and on sections), with derived sections `q-Ω^•_{R,g}` on the special fibres of étale charts with
étale coordinates, where these chart identifications themselves carry restriction of derived
sections to the affine pullbacks of §3 (`GlobalModel.chartIso_map`). -/
theorem globalEtale (hf : Smooth f) : Nonempty (GlobalModel f) := by
  obtain ⟨M, -⟩ := globalPullback
  exact ⟨M f hf⟩

end GlobalPullback

section GlobalWitness

/-- Paper: Complete Proposition A.5.6.2, p. 544 (joint non-vacuity). For the affine line `X = Spec S[x]`,
which is smooth over `S`, the identity is an étale chart with the identity étale coordinates, a
model of `𝒦_X` exists, and its derived sections on `U₀ = X₀` are nonzero. -/
theorem globalEtale_witness :
    let f : Spec (CommRingCat.of P[1]) ⟶ Spec (CommRingCat.of S) :=
      Spec.map (CommRingCat.ofHom (algebraMap S P[1]))
    ∃ (c : EtaleChartOver f) (M : GlobalModel f),
      Smooth f ∧ c.R = CommAlgCat.of S P[1] ∧ ¬ IsZero (EtaleSite.sections M.I c.fibreObj) := by
  intro f
  have hf : Smooth f :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr (inferInstanceAs (Algebra.Smooth S P[1])))
  obtain ⟨M⟩ := globalEtale hf
  let c : EtaleChartOver f :=
    ⟨CommAlgCat.of S P[1], 1, Graph.identityChart 1, 𝟙 _, inferInstance, Category.id_comp _⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hnz⟩ := FramedPresentation.permutation_witness
  have hnz' : ¬ IsZero c.toAffineChart.object := hnz
  exact ⟨c, M, hf, rfl, fun hz ↦ hnz' (hz.of_iso (M.chartIso c).symm)⟩

end GlobalWitness

end Masullo.ADI.Globalization
