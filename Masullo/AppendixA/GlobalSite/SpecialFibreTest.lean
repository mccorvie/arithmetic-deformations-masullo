module

public import Masullo.AppendixA.GlobalSite.FlagDirectImage
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import Masullo.AppendixA.GlobalSite.SpecialFibreTest_Imports

/-! Complete, Appendix A.

ADI v1, §5.7.1, p. 70 (TeX lines 4755–4794): the restriction morphism (5.7.11)
(`eq:full-site-rest`, TeX 4757–4765, discussion through 4776) from the full presentation site to
the sites of flags, and Proposition 5.7.11 (`prop:full-site-test`, TeX 4781–4794, a test for the
full presentation site).

Conventions are those of `Sec5j` and `Sec5m`. The paper fixes `X` smooth over `S`: the
restriction machinery is stated in general (helpers), and the paper claims bind `(_hf : Smooth f)`
(for `X = Spec S` smoothness is automatic). Derived limits and derived direct images are formed on
K-injective resolutions of the towers `n ↦ 𝒪_{q;n+1,n+1}` (cofinal diagonal of the precisions) as
apexes of homotopy limit cones (Lemma 5.7.8, `derivedLimit_projDirect`). The derived reduction
modulo
`h` of a map `θ : K → L` of complexes of `SU`-module sheaves is the induced map of mapping cones of
multiplication by `h` (`modH`): `K ⊗^L S/h = cone(h : K → K)`, `h` being a nonzerodivisor of `S`. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt d)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Derived reduction modulo `h` -/

section ModH

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}

/-- Paper: Complete Proposition A.5.7.11, p. 549. The element `h = q − 1` of `SU`. -/
@[expose] def hSU : SU := ULift.up h

/-- Paper: Complete Proposition A.5.7.11, p. 549. Multiplication by `h` commutes with maps of complexes. -/
theorem hSU_smul_comm {K L : CochainComplex (Sheaf J (ModuleCat.{1} SU)) ℤ} (θ : K ⟶ L) :
    (hSU • 𝟙 K) ≫ θ = θ ≫ (hSU • 𝟙 L) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Paper: Complete Proposition A.5.7.11, p. 549 ("its derived reduction modulo `h`"). The derived reduction
modulo `h` of a map of complexes: the induced map `cone(h : K → K) → cone(h : L → L)`. -/
@[expose] def modH {K L : CochainComplex (Sheaf J (ModuleCat.{1} SU)) ℤ} (θ : K ⟶ L) :
    CochainComplex.mappingCone (hSU • 𝟙 K) ⟶ CochainComplex.mappingCone (hSU • 𝟙 L) :=
  CochainComplex.mappingCone.map _ _ θ θ (hSU_smul_comm θ)

end ModH

/-! ### The restriction morphism (5.7.11) -/

/-! Helpers for `FlagChart.toSpecial_comm` and `FlagChart.etale_toSpecial`: an object of `𝒯_X` over
the chart of a flag chart, reducing both to Lemma 5.7.2 (`Sec5k`). -/

section Sec5oTripleHelpers

private theorem sec5o_etale_id (R : CommAlgCat.{0} S) : Etale (𝟙 (fibreSpec R)) := inferInstance

/-- The object `(U, T_∗, U₀)` of `𝒯_X` over the chart of `c` (one-letter sequence `∗`). -/
private def sec5o_triple {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}
    (c : FlagChart f I) : SiteTriple f :=
  c.triple (@Scheme.AffineEtale.mk _ _ (𝟙 (fibreSpec c.R)) (sec5o_etale_id c.R))
    ⟨0, fun _ ↦ c.D.star⟩

end Sec5oTripleHelpers

section Restriction

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

/-- Paper: Complete (A.5.7.11), p. 548. The square defining `U₀ → X₀` commutes over `Spec S`. -/
theorem FlagChart.toSpecial_comm (c : FlagChart f I) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal c.R))) ≫ c.chart) ≫ f =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap (hIdeal c.R) (algebraMap S c.R)
        (hIdeal_one_le_comap c.R))) ≫ EtaleSite.base 0 := by
  exact (sec5o_triple c).toSpecial_comm

/-- Paper: Complete (A.5.7.11), p. 548. The special fibre `U₀ → X₀` of the chart. -/
@[expose] def FlagChart.toSpecial (c : FlagChart f I) : fibreSpec c.R ⟶ EtaleSite.thickening f 0 :=
  pullback.lift _ _ c.toSpecial_comm

/-- Paper: Complete (A.5.7.11), p. 548. `U₀ → X₀` is étale. -/
theorem FlagChart.etale_toSpecial (c : FlagChart f I) : Etale c.toSpecial := by
  exact (sec5o_triple c).etale_toSpecial

/-- Paper: Complete (A.5.7.11), p. 548 ("restrict first to the site over `U₀`"). The étale slice
`(U₀)_ét → (X₀)_ét`, `V ↦ (V → U₀ → X₀)`. -/
@[expose] def FlagChart.slice (c : FlagChart f I) :
    (fibreSpec c.R).Etale ⥤ (EtaleSite.thickening f 0).Etale :=
  letI : MorphismProperty.IsStableUnderComposition @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  MorphismProperty.Over.map (P := @Etale) ⊤ c.etale_toSpecial

section Sec5oSliceHelpers

/-- Two arrows with equal composites into the slice lift to arrows over its base. -/
private theorem sec5o_slice_compatible (c : FlagChart f I) :
    CompatiblePreserving (EtaleSite.thickening f 0).smallEtaleTopology c.slice := by
  constructor
  intro G Z R x hx Y₁ Y₂ V a₁ a₂ b₁ b₂ hb₁ hb₂ e
  let j₁ : V.left ⟶ Y₁.left := a₁.left
  let j₂ : V.left ⟶ Y₂.left := a₂.left
  have he : j₁ ≫ b₁.left = j₂ ≫ b₂.left :=
    congrArg (fun g : V ⟶ c.slice.obj Z ↦ g.left) e
  have hw : j₁ ≫ Y₁.hom = j₂ ≫ Y₂.hom := by
    have h₁ : b₁.left ≫ Z.hom = Y₁.hom := CategoryTheory.Over.w b₁.hom
    have h₂ : b₂.left ≫ Z.hom = Y₂.hom := CategoryTheory.Over.w b₂.hom
    simpa only [Category.assoc, h₁, h₂] using congrArg (· ≫ Z.hom) he
  have hj : Etale j₁ := inferInstanceAs (Etale a₁.left)
  have hcomp : Etale (j₁ ≫ Y₁.hom) := by
    let hE : MorphismProperty.IsStableUnderComposition @Etale :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    exact hE.comp_mem _ _ hj Y₁.prop
  let V' : (fibreSpec c.R).Etale := @Scheme.Etale.mk _ V.left _ hcomp
  let a₁' : V' ⟶ Y₁ := MorphismProperty.Over.homMk j₁ rfl trivial
  let a₂' : V' ⟶ Y₂ := MorphismProperty.Over.homMk j₂ hw.symm trivial
  have hbase : j₁ ≫ (Y₁.hom ≫ c.toSpecial) = V.hom := CategoryTheory.Over.w a₁.hom
  let i : c.slice.obj V' ≅ V :=
    MorphismProperty.Over.isoMk (Iso.refl _) ((Category.id_comp _).trans
      ((Category.assoc _ _ _).trans hbase).symm)
  have hi₁ : i.hom ≫ a₁ = c.slice.map a₁' :=
    MorphismProperty.Over.Hom.ext (Category.id_comp _)
  have hi₂ : i.hom ≫ a₂ = c.slice.map a₂' :=
    MorphismProperty.Over.Hom.ext (Category.id_comp _)
  have hc : a₁' ≫ b₁ = a₂' ≫ b₂ := MorphismProperty.Over.Hom.ext he
  apply (G.obj.mapIso i.op).toEquiv.injective
  simp only [Iso.toEquiv_fun, Functor.mapIso_hom, Iso.op_hom, ← Functor.map_comp_apply,
    ← op_comp, hi₁, hi₂]
  exact hx a₁' a₂' hb₁ hb₂ hc

end Sec5oSliceHelpers

/-- Paper: Complete (A.5.7.11), p. 548. The étale slice is continuous. -/
theorem FlagChart.slice_isContinuous (c : FlagChart f I) :
    c.slice.IsContinuous (fibreSpec c.R).smallEtaleTopology
      (EtaleSite.thickening f 0).smallEtaleTopology := by
  refine Functor.isContinuous_of_coverPreserving (sec5o_slice_compatible c) ⟨?_⟩
  intro W R hR
  obtain ⟨ι, V, g, rfl⟩ := R.exists_eq_ofArrows
  rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  exact (Scheme.ofArrows_mem_smallEtaleTopology_iff g).1 hR

/-- Paper: Complete (A.5.7.11), p. 548. Restriction `G ↦ G|_{U₀}` of sheaves on `(X₀)_ét`. -/
@[expose] def FlagChart.sliceRestrict (c : FlagChart f I) :
    Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} SU) ⥤
      Sheaf (fibreSpec c.R).smallEtaleTopology (ModuleCat.{1} SU) :=
  letI := c.slice_isContinuous
  c.slice.sheafPushforwardContinuous (ModuleCat.{1} SU) (fibreSpec c.R).smallEtaleTopology
    (EtaleSite.thickening f 0).smallEtaleTopology

/-- Paper: Complete Proposition A.5.7.11, p. 549, proof ("on abelian sheaves it has the exact extension-by-zero
left adjoint"). Restriction to the étale slice is additive. -/
theorem FlagChart.sliceRestrict_additive (c : FlagChart f I) : c.sliceRestrict.Additive := by
  constructor
  intro P Q a b
  apply Sheaf.hom_ext
  rfl

/-- Paper: Complete Proposition A.5.7.11, p. 549, proof ("on abelian sheaves it has the exact extension-by-zero
left adjoint"). Restriction to the étale slice preserves finite limits. -/
theorem FlagChart.sliceRestrict_preservesFiniteLimits (c : FlagChart f I) :
    PreservesFiniteLimits c.sliceRestrict := by
  have := c.slice_isContinuous
  have : (c.slice.sheafPushforwardContinuous (ModuleCat.{1} SU) (fibreSpec c.R).smallEtaleTopology
      (EtaleSite.thickening f 0).smallEtaleTopology).IsRightAdjoint := inferInstance
  exact inferInstanceAs (PreservesFiniteLimits
    (c.slice.sheafPushforwardContinuous (ModuleCat.{1} SU) (fibreSpec c.R).smallEtaleTopology
      (EtaleSite.thickening f 0).smallEtaleTopology))

section Sec5oSliceCocontinuity

/-- Covering sieves in the small étale site are jointly surjective. -/
private theorem sec5o_smallEtale_cover {Y : Scheme.{0}} (W : Y.Etale) (R : Sieve W) :
    R ∈ Y.smallEtaleTopology W ↔
      ∀ x : W.left, ∃ (Z : Y.Etale) (g : Z ⟶ W) (z : Z.left),
        R g ∧ Etale g.left ∧ g.left z = x := by
  have : MorphismProperty.IsStableUnderComposition @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have e : Y.smallEtaleTopology = Y.smallEtalePretopology.toGrothendieck :=
    Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology Y le_rfl
  rw [e]
  exact Scheme.mem_toGrothendieck_smallPretopology W R

/-- An étale cover of an object over the chart lifts by composition over the chart. -/
private theorem sec5o_slice_cocontinuous (c : FlagChart f I) :
    c.slice.IsCocontinuous (fibreSpec c.R).smallEtaleTopology
      (EtaleSite.thickening f 0).smallEtaleTopology := by
  constructor
  intro W R hR
  rw [sec5o_smallEtale_cover] at hR ⊢
  intro x
  obtain ⟨Z, g, z, hg, hge, hz⟩ := hR x
  let gl : Z.left ⟶ W.left := g.left
  have : Etale gl := hge
  have : Etale W.hom := W.prop
  have : Etale (gl ≫ W.hom) := inferInstance
  let Z' : (fibreSpec c.R).Etale := Scheme.Etale.mk (gl ≫ W.hom)
  let g' : Z' ⟶ W := MorphismProperty.Over.homMk gl rfl trivial
  have hw : g.left ≫ (W.hom ≫ c.toSpecial) = Z.hom := CategoryTheory.Over.w g.hom
  let e : c.slice.obj Z' ⟶ Z :=
    MorphismProperty.Over.homMk (𝟙 _)
      ((Category.id_comp _).trans (hw.symm.trans (Category.assoc _ _ _).symm)) trivial
  have he : c.slice.map g' = e ≫ g := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
  refine ⟨Z', g', z, ?_, hge, hz⟩
  show R (c.slice.map g')
  rw [he]
  exact R.downward_closed hg e

end Sec5oSliceCocontinuity

/-- Paper: Complete (A.5.7.11) and Proposition A.5.7.11, pp. 548, 549. Restriction to the étale slice preserves finite
colimits (so it is exact on abelian sheaves). -/
theorem FlagChart.sliceRestrict_preservesFiniteColimits (c : FlagChart f I) :
    PreservesFiniteColimits c.sliceRestrict := by
  have := c.slice_isContinuous
  have := sec5o_slice_cocontinuous c
  have hRan : ∀ F : (fibreSpec c.R).Etaleᵒᵖ ⥤ ModuleCat.{1} SU,
      c.slice.op.HasPointwiseRightKanExtension F := by
    intro F
    have : HasLimitsOfSize.{0, 1} (ModuleCat.{1} SU) := hasLimitsOfSizeShrink.{0, 1, 1, 1} _
    infer_instance
  have : c.sliceRestrict.IsLeftAdjoint :=
    (c.slice.sheafAdjunctionCocontinuous (ModuleCat.{1} SU) (fibreSpec c.R).smallEtaleTopology
      (EtaleSite.thickening f 0).smallEtaleTopology).isLeftAdjoint
  infer_instance

/-- Paper: Complete (A.5.7.11), p. 548. The projection of `(U, T_w, V)` to `(X₀)_ét` is the étale slice of
`V → U₀`. -/
theorem FlagChart.siteProj_toSite (c : FlagChart f I)
    (x : (fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ) :
    (siteProj f).obj (c.toSite.obj x) = c.slice.obj ((flagProj c.R I).obj x) := by
  rfl

/-- Paper: Complete (A.5.7.11), p. 548. The component at `(V, w)` of the comparison
`p⁻¹((π_{X,*}G)|_{U₀}) → G|_{𝓕_{U,I}}`: the counit `(π_{X,*}G)(V → X₀) → G(U, T_w, V)` of
`π_X⁻¹ ⊣ π_{X,*}` at `(U, T_w, V)`. -/
@[expose] def FlagChart.counitAt (c : FlagChart f I) (G : Sheaf (siteTopology f) (ModuleCat.{1} SU))
    (x : (fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ) :
    ((flagInverse c.R I).obj (c.sliceRestrict.obj ((projDirect f).obj G))).obj.obj (op x) ⟶
      (c.restrict.obj G).obj.obj (op x) :=
  eqToHom (congrArg (fun W ↦ ((projDirect f).obj G).obj.obj (op W)) (c.siteProj_toSite x).symm) ≫
    ((projAdjunction f).counit.app G).hom.app (op (c.toSite.obj x))

section Sec5oCounitHelpers

/-- The comparison component is the counit of `π_X⁻¹ ⊣ π_{X,*}` at `(U, T_w, V)` (the transport in
`counitAt` is along a definitional equality). -/
private theorem sec5o_counitAt_eq (c : FlagChart f I)
    (G : Sheaf (siteTopology f) (ModuleCat.{1} SU))
    (z : (fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ) :
    c.counitAt G z = ((projAdjunction f).counit.app G).hom.app (op (c.toSite.obj z)) :=
  Category.id_comp _

end Sec5oCounitHelpers

/-- Paper: Complete (A.5.7.11), p. 548. The counit components are natural in `(V, w)`. -/
theorem FlagChart.counitAt_naturality (c : FlagChart f I)
    (G : Sheaf (siteTopology f) (ModuleCat.{1} SU))
    {x y : ((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ} (g : x ⟶ y) :
    ((flagInverse c.R I).obj (c.sliceRestrict.obj ((projDirect f).obj G))).obj.map g ≫
        c.counitAt G y.unop = c.counitAt G x.unop ≫ (c.restrict.obj G).obj.map g := by
  rw [sec5o_counitAt_eq, sec5o_counitAt_eq]
  exact (((projAdjunction f).counit.app G).hom).naturality (c.toSite.map g.unop).op

/-- Paper: Complete (A.5.7.11), p. 548. The comparison `p⁻¹((π_{X,*}G)|_{U₀}) → G|_{𝓕_{U,I}}` of sheaves. -/
@[expose] def FlagChart.counitSheaf (c : FlagChart f I) (G : Sheaf (siteTopology f) (ModuleCat.{1} SU)) :
    (flagInverse c.R I).obj (c.sliceRestrict.obj ((projDirect f).obj G)) ⟶ c.restrict.obj G :=
  ObjectProperty.homMk
    { app := fun x ↦ c.counitAt G x.unop
      naturality := fun _ _ g ↦ c.counitAt_naturality G g }

/-- Paper: Complete (A.5.7.11), p. 548. The comparison is natural in the sheaf `G`. -/
theorem FlagChart.counitSheaf_naturality (c : FlagChart f I)
    {G G' : Sheaf (siteTopology f) (ModuleCat.{1} SU)} (a : G ⟶ G') :
    (flagInverse c.R I).map (c.sliceRestrict.map ((projDirect f).map a)) ≫ c.counitSheaf G' =
      c.counitSheaf G ≫ c.restrict.map a := by
  apply Sheaf.hom_ext
  ext x : 2
  have key := congrArg (fun t ↦ t.hom.app (op (c.toSite.obj x.unop)))
    ((projAdjunction f).counit.naturality a)
  refine Eq.trans ?_ (key.trans ?_)
  · exact congrArg (_ ≫ ·) (sec5o_counitAt_eq c G' x.unop)
  · exact congrArg (· ≫ _) (sec5o_counitAt_eq c G x.unop).symm

/-- Paper: Complete (A.5.7.11), p. 548, ADI TeX lines 4757–4772. The restriction morphism of sheaves
`(π_{X,*}G)|_{U₀} → p_{U,I,*}(G|_{𝓕_{U,I}})` ("restrict first to the site over `U₀` and then to the
indicated sequences"): the transpose under `p_{U,I}⁻¹ ⊣ p_{U,I,*}` of `counitSheaf`. Applied to
K-injective resolutions it gives the arrow (5.7.11) on derived limits. -/
@[expose] def FlagChart.restriction (c : FlagChart f I) :
    projDirect f ⋙ c.sliceRestrict ⟶ c.restrict ⋙ flagDirect c.R I :=
  Functor.whiskerLeft (projDirect f ⋙ c.sliceRestrict) (flagAdjunction c.R I).unit ≫
    Functor.whiskerRight
      ({ app := c.counitSheaf
         naturality := fun _ _ a ↦ c.counitSheaf_naturality a } :
        projDirect f ⋙ c.sliceRestrict ⋙ flagInverse c.R I ⟶ c.restrict)
      (flagDirect c.R I)

/-- Paper: Complete (A.5.7.11), p. 548, ADI TeX lines 4757–4772. A map `θ : L_src → L_tgt` of complexes on
`(U₀)_ét` represents the restriction morphism
`(R lim_{m,N} Rπ_{X,*} 𝒪_{q;m,N})|_{U₀} → R lim_{m,N} Rp_{U,I,*}(𝒪_{q;m,N}|_{𝓕_{U,I}})`: there are
K-injective resolutions `r : 𝒪_{q;n+1,n+1} → Iₙ` on `𝒯_X` and `r' : 𝒪_{q;n+1,n+1}|_{𝓕_{U,I}} → I'ₙ`
on `𝓕_{U,I}`, a map of resolutions `ρ : Iₙ|_{𝓕_{U,I}} → I'ₙ` under the restriction of `r`, homotopy
limit cones with apexes `L_src` over `(π_{X,*}Iₙ)|_{U₀}` and `L_tgt` over `p_{U,I,*}I'ₙ`, and `θ` is
compatible with the termwise restriction morphisms followed by `ρ`. -/
@[expose] def FlagChart.IsRestriction (c : FlagChart f I)
    {Lsrc Ltgt : CochainComplex (Sheaf (fibreSpec c.R).smallEtaleTopology (ModuleCat.{1} SU)) ℤ}
    (θ : Lsrc ⟶ Ltgt) : Prop :=
  letI := projDirect_additive (f := f)
  letI := c.sliceRestrict_additive
  letI := c.restrict_additive
  letI := flagDirect_additive c.R I
  let Z := HomologicalComplex.single (Sheaf (siteTopology f) (ModuleCat.{1} SU)) (ComplexShape.up ℤ) 0
  let Z' := HomologicalComplex.single (Sheaf (flagProdTopology c.R I) (ModuleCat.{1} SU))
    (ComplexShape.up ℤ) 0
  let Res := c.restrict.mapHomologicalComplex (ComplexShape.up ℤ)
  let Src := (projDirect f ⋙ c.sliceRestrict).mapHomologicalComplex (ComplexShape.up ℤ)
  let Pd := (flagDirect c.R I).mapHomologicalComplex (ComplexShape.up ℤ)
  ∃ (In : ℕᵒᵖ ⥤ CochainComplex (Sheaf (siteTopology f) (ModuleCat.{1} SU)) ℤ)
    (r : diagTowerSheaf f ⋙ Z ⟶ In)
    (In' : ℕᵒᵖ ⥤ CochainComplex (Sheaf (flagProdTopology c.R I) (ModuleCat.{1} SU)) ℤ)
    (r' : c.tower ⋙ Z' ⟶ In') (ρ : In ⋙ Res ⟶ In')
    (cs : (Functor.const ℕᵒᵖ).obj Lsrc ⟶ In ⋙ Src) (ct : (Functor.const ℕᵒᵖ).obj Ltgt ⟶ In' ⋙ Pd),
    (∀ n, QuasiIso (r.app n) ∧ (In.obj n).IsKInjective) ∧
    (∀ n, QuasiIso (r'.app n) ∧ (In'.obj n).IsKInjective) ∧
    (∀ n, (HomologicalComplex.singleMapHomologicalComplex c.restrict (ComplexShape.up ℤ) 0).inv.app
        ((diagTowerSheaf f).obj n) ≫ Res.map (r.app n) ≫ ρ.app n = r'.app n) ∧
    IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) cs ∧
    IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) ct ∧
    ∀ n, θ ≫ ct.app n =
      cs.app n ≫ (NatTrans.mapHomologicalComplex c.restriction (ComplexShape.up ℤ)).app (In.obj n) ≫
        Pd.map (ρ.app n)

/-- Paper: Complete (A.5.7.11), p. 548, ADI TeX lines 4757–4772 ("there is a restriction morphism, on each such
`U₀`"). For `X` smooth over `S`, the restriction morphism exists. -/
theorem FlagChart.exists_restriction (_hf : Smooth f) (c : FlagChart f I) :
    ∃ (Lsrc Ltgt : CochainComplex (Sheaf (fibreSpec c.R).smallEtaleTopology (ModuleCat.{1} SU)) ℤ)
      (θ : Lsrc ⟶ Ltgt), c.IsRestriction θ := by
  sorry

end Restriction

/-! ### Proposition 5.7.11: a test for the full presentation site -/

section FullSiteTest

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

/-- Paper: Complete Proposition A.5.7.11, p. 549, `prop:full-site-test`, first assertion, ADI TeX lines 4781–4783.
For `X` smooth over `S`, on a chart as in Proposition 5.7.10, the restriction (5.7.11) is an
equivalence (a
quasi-isomorphism of representing complexes) if and only if its derived reduction modulo `h` is an
equivalence. -/
theorem FlagChart.fullSiteTest (_hf : Smooth f) (c : FlagChart f I)
    {Lsrc Ltgt : CochainComplex (Sheaf (fibreSpec c.R).smallEtaleTopology (ModuleCat.{1} SU)) ℤ}
    (θ : Lsrc ⟶ Ltgt) (hθ : c.IsRestriction θ) : QuasiIso θ ↔ QuasiIso (modH θ) := by
  sorry

/-- Paper: Complete Proposition A.5.7.11, p. 549, proof. The identity chart `X → X` of `X = Spec S` is an
`S`-morphism. -/
theorem sObj_over : 𝟙 (Spec (CommRingCat.of (CommAlgCat.of S S))) ≫ 𝟙 (Spec (CommRingCat.of S)) =
    Spec.map (CommRingCat.ofHom (algebraMap S (CommAlgCat.of S S))) := by
  rw [Category.comp_id]
  exact (Spec.map_id _).symm

/-- Paper: Complete Proposition A.5.7.11, p. 549, proof, ADI TeX lines 4788–4789. For `X = Spec S` and `W` étale
over
`Spec ℤ`, the object `s(W) = (X, S →¹ S, W)` of `𝒯_X` with the empty list of equations (the
presentation `T` of `S` by itself with empty list; its `Λ`-structure is forced by `ψⁿ(q) = qⁿ`). -/
@[expose] def sObj (T : SitePresentation S S)
    (W : (fibreSpec (CommAlgCat.of S S)).AffineEtale) : SiteTriple (𝟙 (Spec (CommRingCat.of S))) where
  R := CommAlgCat.of S S
  chart := 𝟙 _
  etale := inferInstance
  over := sObj_over
  A := CommAlgCat.of S S
  T := T
  V := W

section Sec5oSObjHelpers

/-- The structure map commutes with exterior powers, since it commutes with Adams operations on
the polynomial generator and the target is additively torsion-free. -/
private theorem sec5o_base_lambda {A : Type} [CommRing A] [Algebra S A]
    (L : Masullo.ADII.Ambient S) (M : Masullo.ADII.Ambient A) (n : ℕ) (s : S) :
    algebraMap S A (L.lambda.lambda n s) = M.lambda.lambda n (algebraMap S A s) := by
  let φ := algebraMap S A
  have hadams (k : ℕ) (hk : k ≠ 0) :
      φ (L.lambda.adams k s) = M.lambda.adams k (φ s) := by
    have e : φ.comp (L.special.adamsRingHom hk) = (M.special.adamsRingHom hk).comp φ := by
      apply Polynomial.ringHom_ext
      · intro z
        have hz : Polynomial.C z = (z : S) := Polynomial.C_eq_intCast z
        exact ((congrArg (φ.comp (L.special.adamsRingHom hk)) hz).trans (map_intCast _ z)).trans
          (((congrArg ((M.special.adamsRingHom hk).comp φ) hz).trans (map_intCast _ z)).symm)
      · have hq : L.lambda.adams k (Polynomial.X : S) = Polynomial.X ^ k := L.adams_q k hk
        simp only [RingHom.comp_apply, TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom]
        rw [hq, M.adams_q k hk, map_pow]
    simpa only [RingHom.comp_apply, TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom] using
      RingHom.congr_fun e s
  have : IsAddTorsionFree A := by
    have : Module.Flat S A := M.flat
    refine ⟨fun {k} hk {x y} _ hxy ↦ ?_⟩
    have hr : IsRegular (k : S) := IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr hk)
    apply Module.Flat.isSMulRegular_of_isRegular (M := A) hr
    simpa only [Nat.cast_smul_eq_nsmul] using hxy
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [L.lambda.lambda_zero, M.lambda.lambda_zero, map_one]
    have e := hadams n hn
    rw [L.lambda.adams_eq_sum, M.lambda.adams_eq_sum, map_add, map_sum] at e
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast] at e
    have hsum : (∑ i ∈ Finset.Ico 1 n, (-1 : A) ^ (i + 1) * φ (L.lambda.lambda i s) *
        φ (L.lambda.adams (n - i) s)) =
        ∑ i ∈ Finset.Ico 1 n, (-1 : A) ^ (i + 1) * M.lambda.lambda i (φ s) *
          M.lambda.adams (n - i) (φ s) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hlt := (Finset.mem_Ico.mp hi).2
      rw [ih i hlt, hadams _ (Nat.sub_ne_zero_of_lt hlt)]
    rw [hsum] at e
    have hs : IsUnit ((-1 : A) ^ (n + 1)) := isUnit_one.neg.pow _
    apply eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
    apply hs.mul_left_cancel
    simpa only [nsmul_eq_mul, ← mul_assoc] using add_left_cancel e

/-- The structure maps are admissible from the presentation of the base with an empty list. -/
private theorem sec5o_sObj_admissible {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (T : SitePresentation S S) (hT : T.arity = 0) (U : SitePresentation A R) :
    IsAdmissibleOver T U (Algebra.ofId S R) (Algebra.ofId S A) := by
  refine ⟨sec5o_base_lambda T.toAmbient U.toAmbient, AlgHom.ext (fun s ↦ ?_), ?_⟩
  · have hε : T.ε s = s := T.ε.commutes s
    exact (U.ε.commutes s).trans (congrArg (algebraMap S R) hε.symm)
  have : IsEmpty (Fin T.arity) := by rw [hT]; infer_instance
  intro b y hy
  cases b with
  | zero =>
    rw [tailL_zero] at hy ⊢
    have hspan : T.mixedSpan ≤ Submodule.span S {(1 : Localization (scalarDenoms S))} := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨ν, rfl⟩
      have hν : T.mixed ν = 1 := Finset.prod_of_isEmpty _
      rw [hν]
      exact Submodule.mem_span_singleton_self 1
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hspan hy)
    have hy' : y = algebraMap S (Localization (scalarDenoms S)) s := by
      rw [← hs, Algebra.smul_def, mul_one]
    have hone : (1 : Localization (scalarDenoms A)) ∈ U.mixedSpan := by
      have hzero : U.mixed (fun _ ↦ 0) = 1 :=
        Finset.prod_eq_one fun i _ ↦ (U.power_spec _).1
      exact hzero ▸ Submodule.subset_span (Set.mem_range_self (fun _ ↦ 0))
    rw [hy', locMap_algebraMap]
    simpa only [Algebra.smul_def, mul_one] using
      U.mixedSpan.smul_mem ((Algebra.ofId S A) s) hone
  | succ b =>
    have htail : T.tail (b + 1) = ⊥ := by
      refine Submodule.span_eq_bot.2 ?_
      rintro _ ⟨ν, hν, rfl⟩
      have hb : b + 1 ≤ ∑ i, ν i := hν
      rw [Finset.sum_of_isEmpty] at hb
      exact (Nat.not_succ_le_zero _ hb).elim
    rw [tailL, htail, Submodule.map_bot, Submodule.mem_bot] at hy
    rw [hy, map_zero]
    exact zero_mem _

/-- Lift an étale arrow into the projected object to an arrow into the empty presentation. -/
private def sec5o_sObj_lift (T : SitePresentation S S) (hT : T.arity = 0)
    (W : (fibreSpec (CommAlgCat.of S S)).AffineEtale)
    (P : SiteTriple (𝟙 (Spec (CommRingCat.of S)))) (g : P.projObj ⟶ (sObj T W).projObj) :
    P ⟶ sObj T W := by
  let Q := sObj T W
  let φ := Algebra.ofId S P.R
  let k := Scheme.Spec.preimage g.left
  have hk : Scheme.Spec.map k = g.left := Scheme.Spec.map_preimage _
  have hc : Spec.map (CommRingCat.ofHom φ.toRingHom) = P.chart := by
    exact (P.over.symm.trans (Category.comp_id _))
  refine ⟨φ, (Category.comp_id _).trans hc, Algebra.ofId S P.A,
    sec5o_sObj_admissible T hT P.T, k, ?_⟩
  let qS := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal S)))
  let qP := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal P.R)))
  let p := pullback.fst (𝟙 (Spec (CommRingCat.of S))) (EtaleSite.base 0)
  have : IsClosedImmersion qS := IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of S) _
  have : Mono qS := inferInstance
  have hQ : Q.toSpecial ≫ p = qS :=
    (pullback.lift_fst _ _ Q.toSpecial_comm).trans (Category.comp_id _)
  have hP : P.toSpecial ≫ p = qP ≫ P.chart := pullback.lift_fst _ _ P.toSpecial_comm
  have hφ : Spec.map (CommRingCat.ofHom (fibreHom φ)) ≫ qS = qP ≫ P.chart := by
    rw [← hc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hg : g.left ≫ (Q.V.hom ≫ Q.toSpecial) = P.V.hom ≫ P.toSpecial :=
    CategoryTheory.Over.w g.hom
  have h₁ : (g.left ≫ (Q.V.hom ≫ Q.toSpecial)) ≫ p = g.left ≫ Q.V.hom ≫ qS :=
    (Category.assoc _ _ _).trans (congrArg (g.left ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (Q.V.hom ≫ ·) hQ)))
  have h₂ : (P.V.hom ≫ P.toSpecial) ≫ p = P.V.hom ≫ qP ≫ P.chart :=
    (Category.assoc _ _ _).trans (congrArg (P.V.hom ≫ ·) hP)
  have hg' := h₁.symm.trans ((congrArg (· ≫ p) hg).trans h₂)
  apply (cancel_mono qS).1
  exact (Category.assoc _ _ _).trans ((congrArg (· ≫ Q.V.hom ≫ qS) hk).trans
    (hg'.trans ((congrArg (P.V.hom ≫ ·) hφ.symm).trans (Category.assoc _ _ _).symm)))

/-- A map into the empty presentation is determined by its projected étale arrow. -/
private theorem sec5o_sObj_lift_unique (T : SitePresentation S S) (hT : T.arity = 0)
    (W : (fibreSpec (CommAlgCat.of S S)).AffineEtale)
    {P : SiteTriple (𝟙 (Spec (CommRingCat.of S)))} (g : P.projObj ⟶ (sObj T W).projObj)
    (a : P ⟶ sObj T W) (ha : SiteTriple.projMap a = g) :
    a = sec5o_sObj_lift T hT W P g := by
  refine SiteTriple.Hom.ext (AlgHom.ext (fun s ↦ ?_)) (AlgHom.ext (fun s ↦ ?_)) ?_
  · exact a.φ.commutes (s : S)
  · exact a.ρ.commutes (s : S)
  apply Scheme.Spec.map_injective
  exact (congrArg (fun u : P.projObj ⟶ (sObj T W).projObj ↦ u.left) ha).trans
    (Scheme.Spec.map_preimage g.left).symm

/-- The identity arrow at the empty presentation is initial in the comma category for the
pointwise right Kan extension. -/
private def sec5o_sObj_initial (T : SitePresentation S S) (hT : T.arity = 0)
    (W : (fibreSpec (CommAlgCat.of S S)).AffineEtale) :
    IsInitial (StructuredArrow.mk (𝟙 (op (sObj T W).projObj)) :
      StructuredArrow (op (sObj T W).projObj) (siteProj (𝟙 (Spec (CommRingCat.of S)))).op) := by
  refine IsInitial.ofUniqueHom (fun Y ↦ ?_) (fun Y m ↦ ?_)
  · let a := sec5o_sObj_lift T hT W Y.right.unop Y.hom.unop
    have ha : SiteTriple.projMap a = Y.hom.unop :=
      MorphismProperty.Over.Hom.ext (Scheme.Spec.map_preimage Y.hom.unop.left)
    exact StructuredArrow.homMk a.op ((Category.id_comp _).trans (congrArg Quiver.Hom.op ha))
  · apply StructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    apply sec5o_sObj_lift_unique T hT W Y.hom.unop
    have hm : 𝟙 _ ≫ (SiteTriple.projMap m.right.unop).op = Y.hom := StructuredArrow.w m
    exact congrArg Quiver.Hom.unop ((Category.id_comp _).symm.trans hm)

end Sec5oSObjHelpers

section Sec5oKanCounit

/-- At an object where the identity is initial in the comma category, the sheaf counit is the
projection from a limit to its value at the initial object. -/
private theorem sec5o_sheaf_counit_iso {C D A : Type*} [Category* C] [Category* D] [Category* A]
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsContinuous J K] [G.IsCocontinuous J K]
    [∀ F : Cᵒᵖ ⥤ A, G.op.HasPointwiseRightKanExtension F]
    (P : C) (F : Sheaf J A)
    (hi : IsInitial (StructuredArrow.mk (𝟙 (G.op.obj (op P))) :
      StructuredArrow (G.op.obj (op P)) G.op)) :
    IsIso (((G.sheafAdjunctionCocontinuous A J K).counit.app F).hom.app (op P)) := by
  rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom, Functor.ranAdjunction_counit]
  have hLimit := Functor.isPointwiseRightKanExtensionRanCounit G.op F.obj (G.op.obj (op P))
  have hπ : IsIso ((G.op.ran.obj F.obj).map (𝟙 (G.op.obj (op P))) ≫
      (G.op.ranCounit.app F.obj).app (op P)) :=
    IsLimit.isIso_π_app_of_isInitial hLimit _ hi
  let ε := (G.op.ranCounit.app F.obj).app (op P)
  have he : (G.op.ran.obj F.obj).map (𝟙 (G.op.obj (op P))) ≫ ε = ε :=
    (congrArg (· ≫ ε) ((G.op.ran.obj F.obj).map_id _)).trans (Category.id_comp _)
  exact Eq.mp (congrArg (fun g ↦ IsIso g) he) hπ

end Sec5oKanCounit

/-- Paper: Complete Proposition A.5.7.11, p. 549, proof, ADI TeX lines 4789–4791 ("an arrow `(U, T, V) → s(W)` is
uniquely determined by a map `V → W` over `ℤ` ... Thus `π_X⁻¹h_W = h_{s(W)}`, so
`(π_{X,*}F)(W) = F(s(W))`"). For `X = Spec S` and a presentation of `S` with empty list, the counit
of `π_X⁻¹ ⊣ π_{X,*}` is an isomorphism at `s(W)` for every sheaf `F` on `𝒯_X`. -/
theorem sObj_counit (T : SitePresentation S S) (hT : T.arity = 0)
    (W : (fibreSpec (CommAlgCat.of S S)).AffineEtale)
    (F : Sheaf (siteTopology (𝟙 (Spec (CommRingCat.of S)))) (ModuleCat.{1} SU)) :
    IsIso (((projAdjunction (𝟙 (Spec (CommRingCat.of S)))).counit.app F).hom.app (op (sObj T W))) := by
  let f := 𝟙 (Spec (CommRingCat.of S))
  have := siteProj_isContinuous (f := f)
  have := siteProj_isCocontinuous (f := f)
  have hRan := siteProj_hasRan (f := f)
  exact sec5o_sheaf_counit_iso (siteProj f) (siteTopology f) (EtaleSite.thickening f 0).smallEtaleTopology
    (sObj T W) F (sec5o_sObj_initial T hT W)

/-- Paper: Complete (A.5.7.11) and Proposition A.5.7.11, pp. 548, 549, ADI TeX lines 4757–4794. The restriction morphism
(5.7.11) for a *given* source: `θ : K|_{U₀} → L_tgt` represents (5.7.11) with source the
restriction of `K`, where `K` is the apex of a homotopy limit cone `cg` over the termwise direct
images `π_{X,*} Iₙ` of K-injective resolutions `𝒪_{q;n+1,n+1} → Iₙ` on `𝒯_X`, `L_tgt` is the apex of
a homotopy limit cone `ct` over `p_{U,I,*} I'ₙ` for resolutions on `𝓕_{U,I}` compatible with
restriction (`ρ`), and `θ` followed by `ct` is the restriction of `cg` followed by the termwise
restriction morphisms and `ρ`. (Unlike `IsRestriction`, the left leg is literally
`R.map (cg.app n)` for the chosen global cone with apex `K`.) -/
@[expose] def FlagChart.IsRestrictionOf (c : FlagChart f I)
    (K : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} SU)) ℤ)
    (Ltgt : CochainComplex (Sheaf (fibreSpec c.R).smallEtaleTopology (ModuleCat.{1} SU)) ℤ) :
    letI := c.sliceRestrict_additive
    let R := c.sliceRestrict.mapHomologicalComplex (.up ℤ)
    (R.obj K ⟶ Ltgt) → Prop :=
  letI := c.sliceRestrict_additive
  let R := c.sliceRestrict.mapHomologicalComplex (.up ℤ)
  fun θ ↦
    letI := projDirect_additive (f := f)
    let Pπ := (projDirect f).mapHomologicalComplex (.up ℤ)
    letI := c.restrict_additive
    letI := flagDirect_additive c.R I
    let Z := HomologicalComplex.single (Sheaf (siteTopology f) (ModuleCat.{1} SU)) (ComplexShape.up ℤ) 0
    let Z' := HomologicalComplex.single (Sheaf (flagProdTopology c.R I) (ModuleCat.{1} SU))
      (ComplexShape.up ℤ) 0
    let Res := c.restrict.mapHomologicalComplex (ComplexShape.up ℤ)
    let Pd := (flagDirect c.R I).mapHomologicalComplex (ComplexShape.up ℤ)
    ∃ (In : ℕᵒᵖ ⥤ CochainComplex (Sheaf (siteTopology f) (ModuleCat.{1} SU)) ℤ)
      (r : diagTowerSheaf f ⋙ Z ⟶ In)
      (In' : ℕᵒᵖ ⥤ CochainComplex (Sheaf (flagProdTopology c.R I) (ModuleCat.{1} SU)) ℤ)
      (r' : c.tower ⋙ Z' ⟶ In') (ρ : In ⋙ Res ⟶ In')
      (cg : (Functor.const ℕᵒᵖ).obj K ⟶ In ⋙ Pπ)
      (ct : (Functor.const ℕᵒᵖ).obj Ltgt ⟶ In' ⋙ Pd),
      (∀ n, QuasiIso (r.app n) ∧ (In.obj n).IsKInjective) ∧
      (∀ n, QuasiIso (r'.app n) ∧ (In'.obj n).IsKInjective) ∧
      (∀ n, (HomologicalComplex.singleMapHomologicalComplex c.restrict (ComplexShape.up ℤ) 0).inv.app
          ((diagTowerSheaf f).obj n) ≫ Res.map (r.app n) ≫ ρ.app n = r'.app n) ∧
      IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) cg ∧
      IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) ct ∧
      ∀ n, θ ≫ ct.app n =
        R.map (cg.app n) ≫
          (NatTrans.mapHomologicalComplex c.restriction (ComplexShape.up ℤ)).app (In.obj n) ≫
            Pd.map (ρ.app n)

/-- Paper: Complete Proposition A.5.7.11, p. 549, second and last assertions, ADI TeX lines 4781–4794 ("If
`X = Spec(S)`, the full presentation site computes `𝒦_X`, and restriction to the flags of the
identity presentation gives this identification"). For `X = Spec S`, the chart `U = X` and the
one-label family of the identity presentation (empty list): there are a model `M` of `𝒦_X` with the
properties of Proposition 5.6.2 (`GlobalModel`, including the chart identifications and their
compatibility with the affine pullbacks), a representative `ℒ_g` (`jacksonSheaf`) and a
quasi-isomorphism `θ : 𝒦_X|_{U₀} → ℒ_g` which is the restriction morphism (5.7.11) for a homotopy
limit cone `𝒦_X → π_{X,*} Iₙ` on the full site (`IsRestrictionOf`); in
particular `𝒦_X ≃ R lim Rπ_{X,*} 𝒪_{q;m,N}`. -/
theorem specComparison (c : FlagChart (𝟙 (Spec (CommRingCat.of S))) PUnit.{2})
    (_hU : IsIso c.chart) (_hT : c.D.framed.data.arity = 0) :
    let f := 𝟙 (Spec (CommRingCat.of S))
    letI := c.sliceRestrict_additive
    let R := c.sliceRestrict.mapHomologicalComplex (.up ℤ)
    ∃ (M : GlobalModel f)
      (Ig : CochainComplex (Sheaf (fibreSpec c.R).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
      (θ : R.obj ((liftSheafCx _).obj M.I) ⟶ (liftSheafCx _).obj Ig),
      jacksonSheaf c Ig ∧ QuasiIso θ ∧
      c.IsRestrictionOf ((liftSheafCx _).obj M.I) ((liftSheafCx _).obj Ig) θ := by
  sorry

/-- Paper: Complete Proposition A.5.7.11, p. 549 (joint non-vacuity). For `X = Spec S` (smooth over `S`) there
are a presentation `T` of `S` with empty list and an affine étale `W` with a nonzero value of `𝒪_q`
at `s(W)`, and a one-label flag chart on `U = X` with the identity presentation, together with a
representative `θ` of its restriction morphism which is nonzero in the derived category both before
and after derived reduction modulo `h`. -/
theorem test_joint :
    let f := 𝟙 (Spec (CommRingCat.of S))
    ∃ (T : SitePresentation S S) (W : (fibreSpec (CommAlgCat.of S S)).AffineEtale)
      (c : FlagChart f PUnit.{2})
      (L K : CochainComplex (Sheaf (fibreSpec c.R).smallEtaleTopology (ModuleCat.{1} SU)) ℤ)
      (θ : L ⟶ K), Smooth f ∧ T.arity = 0 ∧
      Nontrivial ((completedSheafLifted f).obj.obj (op (sObj T W))) ∧
      IsIso c.chart ∧ c.D.framed.data.arity = 0 ∧ c.IsRestriction θ ∧
      DerivedCategory.Q.map θ ≠ 0 ∧ DerivedCategory.Q.map (modH θ) ≠ 0 := by
  sorry

end FullSiteTest

end Masullo.ADI.Globalization
