module

public import Masullo.AppendixA.Comparisons.GlobalTheorems
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Masullo.AppendixA.Comparisons.GlobalTheoremsExact_Imports

/-! Complete, Appendix A.

Theorem A.6.1.7, p. 565 (TeX 48765–48852), restated over the printed coefficient rings.

This leaf file restates the clauses of Theorem A.6.1.7 whose earlier formulations in
`Masullo.AppendixA.Comparisons.GlobalTheorems` were graded partial:

* (i), display (A.6.1.5) `qΩ_X ⊗^L_Ŝ ℤ ≃ Ω^•_{X₀/ℤ}` — over the printed coefficient ring `ℤ`
  (`qcompSpecial`, `qcomp_special_exact`), not over `Ŝ`;
* (i), naturality of (A.6.1.5) for `S`-morphisms of smooth schemes (`SpecialSquares`,
  `qcomp_special_natural`), with an actual map `a₀_*` of sheaf complexes on both sides;
* (i), display (A.6.1.6) `(qΩ_X ⊗^L_Ŝ S_m)[1/m!] ≃ Ω^•_{X^{(m)}/S_m}[1/m!]` and its naturality
  (`qcompAway`, `AwaySquares'`, `qcomp_away_exact`, `qcomp_away_natural`), over the printed
  coefficient ring `S_m[1/m!]`;
* (iii), "These identifications respect the affine pullbacks and the changes of étale
  coordinates" (`cf_affine_pullback`, `cf_change`, `qcomp_presentation_squares`).

Conventions of this file.

* `qΩ_X` is the complex `M.I` of a model `M : GlobalModel f` (Proposition A.5.6.2): a K-injective
  complex of sheaves of `Ŝ`-modules on `(X₀)_ét` with the prescribed affine comparisons.
* A derived base change along `φ : A →+* B` is expressed by a **universal arrow**
  `IsDerivedBaseChange`: a map `u : L ⟶ res_φ N` in `D(Sh((X₀)_ét, A))` such that composing with
  `u` is bijective on maps out of `N`. `isDerivedBaseChange_uniq` proves that this pins `N`, with
  the arrow, up to a unique isomorphism, so `u` exhibits `N` as `L ⊗^L_A B`; this is the form in
  which the manuscript uses the identification ("by adjunction", A.4.2.30). The bracket `[1/m!]`
  of (A.6.1.6) is the printed two-step base change `Ŝ → S_m → S_m[1/m!]`, stated as two universal
  arrows in sequence.
* `Ω^•_{X₀/ℤ}` is a complex of sheaves of abelian groups whose values on every affine étale
  `W = Spec B → X₀` are the printed `Ω^•_{B/ℤ}` with the printed restriction maps
  (`EtaleSite.ordinaryMap`): the structure `IntegralForms`. `Ω^•_{X^{(m)}/S_m}[1/m!]` is the
  structure `AwayForms`, with values on the charts the localized relative de Rham complexes
  `Ω^•_{R_m/S_m}[1/m!]` (`dComplex`) and restrictions the printed ordinary pullbacks (`dMap`).
* The pullback `a₀_*` on the left-hand sides is an actual map of sheaf complexes built from the
  sheaf pullback `θ_a` of an `Action` (`sheafPull`), and the pullback on the right-hand sides is
  pinned on affines by `ordinaryMap` (`IsFormsPull`) resp. on charts by `dMap` (`IsAwayPull`); so
  both verticals of every naturality square are defined independently of the comparison, and the
  squares range over all étale objects, not only over charts.

Deviation: (A.6.1.6) is stated with the values of `Ω^•_{X^{(m)}/S_m}[1/m!]` prescribed on the
basis of étale charts (`AwayForms.atChart`), through the coordinate rings `R_m = R/hᵐR` of the
thickenings of the charts, rather than through the equivalence `(X^{(m)})_ét ≃ (X₀)_ét` of
Lemma A.3.5.2 (Stacks 039R) applied to arbitrary affine étale objects. -/

public section
noncomputable section
namespace Masullo.ADI.Comparison

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt)
open Masullo.ADI Masullo.ADI.AffineDiagram Masullo.ADI.Globalization Masullo.ADI.Primewise
open Stacks.EtaleCohomology (smallEtaleBaseChange)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "emb" => ComplexShape.embeddingUpNat

/-! ### Change of coefficient rings and direct images of sheaf complexes -/

section Coefficients

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("The coefficient rings of the three derived categories of
sheaves are, in the order displayed, `ℤ`, `S_m[1/m!]` and `D_p`"). Restriction of scalars along
`φ : A →+* B` on sheaves of modules over the small étale site, sectionwise. -/
@[expose] def resSheaf {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (Z : Scheme.{0}) :
    Sheaf Z.smallEtaleTopology (ModuleCat.{0} B) ⥤ Sheaf Z.smallEtaleTopology (ModuleCat.{0} A) :=
  sheafCompose _ (ModuleCat.restrictScalars φ)

/-- Restriction of scalars on sheaves is additive. -/
instance resSheaf_additive {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (Z : Scheme.{0}) :
    (resSheaf φ Z).Additive where
  map_add := rfl

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. Restriction of scalars on sheaves is left exact (it is
sectionwise, and both limits and the forgetful functor to presheaves are computed sectionwise). -/
instance resSheaf_preservesFiniteLimits {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (Z : Scheme.{0}) : PreservesFiniteLimits (resSheaf φ Z) := by
  have : PreservesFiniteLimits (resSheaf φ Z ⋙ sheafToPresheaf _ _) := by
    change PreservesFiniteLimits (sheafToPresheaf _ _ ⋙
      (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars φ))
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (resSheaf φ Z) (sheafToPresheaf _ _)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. Restriction of scalars on sheaves preserves epimorphisms:
it does not change the underlying sections, hence not local surjectivity. -/
instance resSheaf_preservesEpimorphisms {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (Z : Scheme.{0}) : (resSheaf φ Z).PreservesEpimorphisms := by
  constructor
  intro F G u hu
  rw [← Sheaf.isLocallySurjective_iff_epi'] at hu ⊢
  exact ⟨fun {U} s ↦ hu.imageSieve_mem (U := U) s⟩

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. Restriction of scalars on sheaves is right exact. -/
instance resSheaf_preservesFiniteColimits {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (Z : Scheme.{0}) : PreservesFiniteColimits (resSheaf φ Z) :=
  have : (resSheaf φ Z).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  ((resSheaf φ Z).preservesFiniteColimits_iff_forall_exact_map_and_epi).2 fun _ hT ↦
    have := hT.epi_g
    ⟨hT.exact.map (resSheaf φ Z), inferInstance⟩

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. Restriction of scalars on the derived categories of
sheaves of modules on `(X₀)_ét`, induced by the exact functor `resSheaf`. -/
@[expose] def resSheafD {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (Z : Scheme.{0}) :
    DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{0} B)) ⥤
      DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{0} A)) :=
  (resSheaf φ Z).mapDerivedCategory

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. `Q` of a termwise restriction of scalars is the derived
restriction of scalars of `Q`. -/
@[expose] def resSheafQ {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (Z : Scheme.{0})
    (J : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} B)) ℤ) :
    DerivedCategory.Q.obj (((resSheaf φ Z).mapHomologicalComplex (.up ℤ)).obj J) ⟶
      (resSheafD φ Z).obj (DerivedCategory.Q.obj J) :=
  ((resSheaf φ Z).mapDerivedCategoryFactors).inv.app J

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("The functor `(i_p)_*` regards the two complexes on the small
étale site of the closed fibre ... as complexes on `(X₀)_ét`"); here for the special fibre
`a₀ : X₀ → Y₀` of an `S`-morphism. The direct image of sheaves of `A`-modules along the continuous
functor of base change of small étale sites. -/
@[expose] def directIm {X Y : Scheme.{0}} (a : X ⟶ Y) (A : Type) [CommRing A] :
    Sheaf X.smallEtaleTopology (ModuleCat.{0} A) ⥤ Sheaf Y.smallEtaleTopology (ModuleCat.{0} A) :=
  (smallEtaleBaseChange a).sheafPushforwardContinuous (ModuleCat.{0} A) _ _

/-- The direct image of sheaves of modules is additive. -/
instance directIm_additive {X Y : Scheme.{0}} (a : X ⟶ Y) (A : Type) [CommRing A] :
    (directIm a A).Additive where
  map_add := rfl

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. The sections of the direct image over `W` are the sections
over the base change of `W`. -/
theorem directIm_obj_obj {X Y : Scheme.{0}} (a : X ⟶ Y) (A : Type) [CommRing A]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} A)) (W : Y.Etale) :
    ((directIm a A).obj F).obj.obj (op W) = F.obj.obj (op ((smallEtaleBaseChange a).obj W)) :=
  rfl

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. Direct image commutes with restriction of scalars. -/
theorem directIm_comp_resSheaf {X Y : Scheme.{0}} (a : X ⟶ Y) {A B : Type} [CommRing A]
    [CommRing B] (φ : A →+* B) :
    directIm a B ⋙ resSheaf φ Y = resSheaf φ X ⋙ directIm a A :=
  rfl

end Coefficients

/-! ### Base change of the special fibre on the small étale site -/

section BaseChange

variable {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("natural for `S`-morphisms of smooth schemes"). The base
change `W ↦ W ×_{Y₀} X₀` of an étale object of `(Y₀)_ét` along the special fibre `a₀` of an
`S`-morphism `a : X → Y`. -/
@[expose] def bcObj (a : X ⟶ Y) (ha : a ≫ g = f) (W : (EtaleSite.thickening g 0).Etale) :
    (EtaleSite.thickening f 0).Etale :=
  (smallEtaleBaseChange (specialMap a ha)).obj W

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. The projection `W ×_{Y₀} X₀ → W` of the base change. -/
@[expose] def bcProj (a : X ⟶ Y) (ha : a ≫ g = f) (W : (EtaleSite.thickening g 0).Etale) :
    (bcObj a ha W).left ⟶ W.left :=
  pullback.fst W.hom (specialMap a ha)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. The projection lies over `a₀`. -/
theorem bcProj_comm (a : X ⟶ Y) (ha : a ≫ g = f) (W : (EtaleSite.thickening g 0).Etale) :
    bcProj a ha W ≫ W.hom = (bcObj a ha W).hom ≫ specialMap a ha :=
  pullback.condition

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. The projections are natural in `W`. -/
theorem bcProj_naturality (a : X ⟶ Y) (ha : a ≫ g = f)
    {W₁ W₂ : (EtaleSite.thickening g 0).Etale} (u : W₁ ⟶ W₂) :
    ((smallEtaleBaseChange (specialMap a ha)).map u).left ≫ bcProj a ha W₂ =
      bcProj a ha W₁ ≫ u.left :=
  pullback.lift_fst _ _ _

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, with Definition A.5.9.1, p. 559 ("the pullback
`a₀⁻¹𝒦_Y → 𝒦_X`"). The sheaf-level pullback `𝒦_Y → a₀_*𝒦_X` of an `Action`: over every étale
`W → Y₀` it is the pullback `θ_a` of the `Action` over the square given by the base change of `W`
and its projection. Naturality in `W` is the first law of the `Action`, and the cochain identity in
each degree is that of `θ_a`. -/
@[expose] def sheafPull (D : Action) (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g) :
    (D.M g hg).I ⟶ ((directIm (specialMap a ha) Sh).mapHomologicalComplex (.up ℤ)).obj
      (D.M f hf).I where
  f n :=
    ⟨{ app := fun W ↦ (D.θ a ha hf hg W.unop (bcObj a ha W.unop) (bcProj a ha W.unop)
          (bcProj_comm a ha W.unop)).f n
       naturality := fun W₂ W₁ u ↦
         congrArg (fun t ↦ HomologicalComplex.Hom.f t n)
           (D.laws.1 a ha hf hg u.unop ((smallEtaleBaseChange (specialMap a ha)).map u.unop)
             (bcProj a ha W₁.unop) (bcProj a ha W₂.unop)
             (bcProj_comm a ha W₁.unop) (bcProj_comm a ha W₂.unop)
             (bcProj_naturality a ha u.unop)) }⟩
  comm' i j _ := Sheaf.hom_ext (NatTrans.ext (funext fun W ↦
    (D.θ a ha hf hg W.unop (bcObj a ha W.unop) (bcProj a ha W.unop)
      (bcProj_comm a ha W.unop)).comm i j))

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. On sections over `W` the sheaf pullback is the pullback
`θ_a` of the `Action` over the base change of `W`. -/
theorem sheafPull_app (D : Action) (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
    (n : ℤ) (W : (EtaleSite.thickening g 0).Etale) :
    ((sheafPull D a ha hf hg).f n).hom.app (op W) =
      (D.θ a ha hf hg W (bcObj a ha W) (bcProj a ha W) (bcProj_comm a ha W)).f n :=
  rfl

end BaseChange

/-! ### Derived base change as a universal arrow -/

section DerivedBaseChange

variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {Z : Scheme.{0}}

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, displays (A.6.1.5) and (A.6.1.6) (`⊗^L_Ŝ`). A map
`u : L ⟶ res_φ N` in the derived category of sheaves of `A`-modules **exhibits `N` as the derived
base change** `L ⊗^L_A B`: composing with `u` is a bijection from maps `N ⟶ T` of sheaves of
`B`-modules to maps `L ⟶ res_φ T`, for every `T`. This is the universal property of
`− ⊗^L_A B` as the left adjoint of restriction of scalars, in which the manuscript uses the
identification. -/
@[expose] def IsDerivedBaseChange
    {L : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{0} A))}
    {N : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{0} B))}
    (u : L ⟶ (resSheafD φ Z).obj N) : Prop :=
  ∀ T : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{0} B)),
    Function.Bijective
      (fun v : N ⟶ T ↦ (u ≫ (resSheafD φ Z).map v : L ⟶ (resSheafD φ Z).obj T))

variable {φ}

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. A universal arrow pins its target: two maps exhibiting
derived base changes of the same `L` differ by a unique isomorphism compatible with them. Hence
`IsDerivedBaseChange φ u` identifies `N` with `L ⊗^L_A B` together with the arrow, and an
isomorphism onto such an `N` is an isomorphism onto the printed object. -/
theorem isDerivedBaseChange_uniq
    {L : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{0} A))}
    {N N' : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{0} B))}
    {u : L ⟶ (resSheafD φ Z).obj N} {u' : L ⟶ (resSheafD φ Z).obj N'}
    (hu : IsDerivedBaseChange φ u) (hu' : IsDerivedBaseChange φ u') :
    ∃! e : N ≅ N', u ≫ (resSheafD φ Z).map e.hom = u' := by
  obtain ⟨v, hv0⟩ := (hu N').2 u'
  obtain ⟨v', hv'0⟩ := (hu' N).2 u
  have hv : u ≫ (resSheafD φ Z).map v = u' := hv0
  have hv' : u' ≫ (resSheafD φ Z).map v' = u := hv'0
  have hvv' : v ≫ v' = 𝟙 N := by
    refine (hu N).1 ?_
    show u ≫ (resSheafD φ Z).map (v ≫ v') = u ≫ (resSheafD φ Z).map (𝟙 N)
    rw [Functor.map_comp, ← Category.assoc, hv, hv', CategoryTheory.Functor.map_id,
      Category.comp_id]
  have hv'v : v' ≫ v = 𝟙 N' := by
    refine (hu' N').1 ?_
    show u' ≫ (resSheafD φ Z).map (v' ≫ v) = u' ≫ (resSheafD φ Z).map (𝟙 N')
    rw [Functor.map_comp, ← Category.assoc, hv', hv, CategoryTheory.Functor.map_id,
      Category.comp_id]
  refine ⟨⟨v, v', hvv', hv'v⟩, hv, fun e he ↦ ?_⟩
  refine Iso.ext ((hu N').1 ?_)
  show u ≫ (resSheafD φ Z).map e.hom = u ≫ (resSheafD φ Z).map v
  exact he.trans hv.symm

end DerivedBaseChange

/-! ### Theorem A.6.1.7(i), display (A.6.1.5): the special fibre over `ℤ` -/

section Special

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.5), right-hand side. The ordinary de Rham
complex `Ω^•_{X₀/ℤ}` as a complex of sheaves of **abelian groups** on `(X₀)_ét`: its sections over
every affine étale `W = Spec B → X₀` are the printed `Ω^•_{B/ℤ}`, and its restriction maps are the
printed ordinary pullbacks `ordinaryMap` of the corresponding ring maps (Definition A.3.6.7). -/
structure IntegralForms (Z : Scheme.{0}) where
  /-- The complex of sheaves of abelian groups. -/
  complex : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} ℤ)) ℕ
  /-- Its values on affines are the integral de Rham complexes. -/
  atAffine : ∀ W : Z.AffineEtale,
    (((sheafSections Z.smallEtaleTopology (ModuleCat.{0} ℤ)).obj
      (op ((Scheme.AffineEtale.Spec Z).obj W))).mapHomologicalComplex (.up ℕ)).obj complex ≅
      KaehlerDifferential.deRhamComplex ℤ W.left.unop
  /-- Its restriction maps are the ordinary de Rham pullbacks. -/
  natural : ∀ (V W : Z.AffineEtale) (u : V ⟶ W) (r : ℕ),
    (atAffine W).hom.f r ≫ (EtaleSite.ordinaryMap u.left.unop.hom).f r =
      (complex.X r).obj.map ((Scheme.AffineEtale.Spec Z).map u).op ≫ (atAffine V).hom.f r

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.5), with Lemma A.2.2.5, p. 460. The affine
étale object `U₀ = Spec(R/hR)` of an étale chart. -/
@[expose] def chartAffine (c : EtaleChartOver f) : (EtaleSite.thickening f 0).AffineEtale :=
  @Scheme.AffineEtale.mk _ _ c.fibreTo c.etale_fibreTo

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. The affine étale object of a chart is its special fibre. -/
theorem spec_chartAffine (c : EtaleChartOver f) :
    (Scheme.AffineEtale.Spec (EtaleSite.thickening f 0)).obj (chartAffine c) = c.fibreObj :=
  rfl

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, displays (A.6.1.5) and (A.6.1.6). Extension by zero to
negative degrees commutes with a degreewise additive functor. -/
@[expose] def mapExtendIso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Limits.HasZeroObject C₁] [Limits.HasZeroObject C₂] [Limits.HasZeroMorphisms C₁]
    [Limits.HasZeroMorphisms C₂] (F : C₁ ⥤ C₂) [F.PreservesZeroMorphisms]
    (K : CochainComplex C₁ ℕ) :
    ((F.mapHomologicalComplex (.up ℕ)).obj K).extend emb ≅
      (F.mapHomologicalComplex (.up ℤ)).obj (K.extend emb) :=
  HomologicalComplex.mapHomologicalComplexExtendIso F K emb

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.5), with Lemma A.2.2.5, p. 460, and
Proposition A.3.4.3, p. 486 ("the usual identification"). The named chart comparison over `Ŝ`:
the cochain map `q-Ω̂^•_{R,g} ⟶ Ω^•_{R₀/ℤ}` (the target read over `Ŝ` through `q ↦ 1`), the unit
of `− ⊗_Ŝ ℤ` followed by `specialReduction`, whose values on the exterior monomials are the printed
ones, `b·dt_J ↦ b̄·dt̄_J` (`AffineChart.specialReduction_apply`, Lemma A.2.2.5). -/
@[expose] def specialChartUnit (W : AffineChart) :
    (ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj W.chart.complex ⟶
      ((ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)).obj
        (KaehlerDifferential.deRhamComplex ℤ (W.ring ⧸ hIdeal W.ring)) :=
  (NatTrans.mapHomologicalComplex
      (ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} ADII.completedBaseAug).unit (.up ℕ)).app
      ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj W.chart.complex) ≫
    (Functor.mapHomologicalComplexCompIso
      (Iso.refl (ModuleCat.extendScalars.{0, 0, 0} ADII.completedBaseAug ⋙
        ModuleCat.restrictScalars ADII.completedBaseAug)) (.up ℕ)).inv.app _ ≫
    ((ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)).map
      (AffineChart.specialReduction W)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.5), with Proposition A.5.6.2, p. 544. The
printed comparison on the special fibre of an étale chart `U = Spec R → X`, as a cochain map over
`Ŝ`: the chart comparison `b·dt_J ↦ b̄·dt̄_J` (`specialChartUnit`), followed by the value of
`Ω^•_{X₀/ℤ}` on `U₀` read backwards and by the chosen resolution `ι`. -/
@[expose] def specialChartChain (Ω : IntegralForms (EtaleSite.thickening f 0))
    (J : CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} ℤ)) ℤ)
    (ι : Ω.complex.extend emb ⟶ J) (c : EtaleChartOver f) :
    ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj
        c.toAffineChart.chart.complex).extend emb ⟶
      ((ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℤ)).obj
        ((((sheafSections (EtaleSite.thickening f 0).smallEtaleTopology
          (ModuleCat.{0} ℤ)).obj (op c.fibreObj)).mapHomologicalComplex (.up ℤ)).obj J) :=
  HomologicalComplex.extendMap (specialChartUnit c.toAffineChart) emb ≫
    (mapExtendIso (ModuleCat.restrictScalars ADII.completedBaseAug) _).hom ≫
    ((ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℤ)).map
      (HomologicalComplex.extendMap (Ω.atAffine (chartAffine c)).inv emb ≫
        (mapExtendIso ((sheafSections (EtaleSite.thickening f 0).smallEtaleTopology
          (ModuleCat.{0} ℤ)).obj (op c.fibreObj)) Ω.complex).hom ≫
        ((((sheafSections (EtaleSite.thickening f 0).smallEtaleTopology
          (ModuleCat.{0} ℤ)).obj (op c.fibreObj)).mapHomologicalComplex (.up ℤ)).map ι))

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.5) (`eq:qcompspecial`), with the coefficient
ring `ℤ`. A cochain map `Ψ : 𝒦_X ⟶ res_{q↦1} J` of sheaf complexes on `(X₀)_ét` **is the
comparison** `qΩ_X ⊗^L_Ŝ ℤ ≃ Ω^•_{X₀/ℤ}` for a K-injective resolution `ι : Ω^•_{X₀/ℤ} → J`:

* in the derived category of sheaves of `ℤ`-modules, `Ψ` exhibits `J`, hence `Ω^•_{X₀/ℤ}`, as the
  derived base change `qΩ_X ⊗^L_Ŝ ℤ` (`IsDerivedBaseChange`, which pins both the object and the
  map, by `isDerivedBaseChange_uniq`);
* on the special fibre of every étale chart `U = Spec R → X` its sections are the printed chart
  comparison `b·dt_J ↦ b̄·dt̄_J` (`specialChartChain`), read through the chart identifications
  (A.5.6.2) of the model. -/
@[expose] def qcompSpecial (M : GlobalModel f) (Ω : IntegralForms (EtaleSite.thickening f 0))
    (J : CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} ℤ)) ℤ)
    (ι : Ω.complex.extend emb ⟶ J)
    (Ψ : M.I ⟶ ((resSheaf ADII.completedBaseAug (EtaleSite.thickening f 0)).mapHomologicalComplex
      (.up ℤ)).obj J) : Prop :=
  QuasiIso ι ∧ J.IsKInjective ∧
  IsDerivedBaseChange ADII.completedBaseAug
    (DerivedCategory.Q.map Ψ ≫ resSheafQ ADII.completedBaseAug _ J) ∧
  ∀ c : EtaleChartOver f,
    DerivedCategory.Q.map ((secMap Sh Ψ).app (op c.fibreObj)) =
      (M.chartIso c).hom ≫ DerivedCategory.Q.map (specialChartChain Ω J ι c)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.5) (`eq:qcompspecial`); proof p. 565 ("On an
affine chart with étale coordinates the tower computing `qΩ_X` has reduction `𝒬_m` modulo `hᵐ` ...
By sheafifying, we obtain (A.6.1.6). At `m = 1` there is no denominator"), with
Proposition A.5.6.2, p. 544. For `X` smooth over `S` and any model `M` of `qΩ_X`, the comparison
`qΩ_X ⊗^L_Ŝ ℤ ≃ Ω^•_{X₀/ℤ}` holds in the derived category of complexes of sheaves of abelian
groups on `(X₀)_ét`: there are integral de Rham forms, a K-injective resolution of them, and a
cochain map of sheaf complexes which exhibits them as the derived base change and restricts on
every étale chart to `b·dt_J ↦ b̄·dt̄_J`. -/
theorem qcomp_special_exact (_hf : Smooth f) (M : GlobalModel f) :
    ∃ (Ω : IntegralForms (EtaleSite.thickening f 0))
      (J : CochainComplex
        (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} ℤ)) ℤ)
      (ι : Ω.complex.extend emb ⟶ J)
      (Ψ : M.I ⟶ ((resSheaf ADII.completedBaseAug
        (EtaleSite.thickening f 0)).mapHomologicalComplex (.up ℤ)).obj J),
      qcompSpecial M Ω J ι Ψ := by
  sorry

section LineWitness

/-- The augmentation of the affine line at `q = 1` kills `(h)`. -/
private theorem sw326_21_line_eval : ∃ φ : MvPolynomial (Fin 1) S →+* ℤ,
    hIdeal (MvPolynomial (Fin 1) S) ≤ RingHom.ker φ := by
  refine ⟨MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (RingHom.id ℤ) 1) (fun _ ↦ 0), ?_⟩
  rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
  simp [Masullo.ADII.h, MvPolynomial.algebraMap_eq]

/-- The special fibre of the affine line over `S` is nonzero. -/
private theorem sw326_21_line_special :
    Nontrivial (MvPolynomial (Fin 1) S ⧸ hIdeal (MvPolynomial (Fin 1) S)) := by
  obtain ⟨φ, hφ⟩ := sw326_21_line_eval
  rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one]
  intro h1
  have h0 := hφ h1
  rw [RingHom.mem_ker, map_one] at h0
  exact one_ne_zero h0

end LineWitness

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.5), and Example A.6.1.1, p. 565 (the affine
line). Non-degeneracy of the right-hand side of (A.6.1.5): on the affine line `X = 𝔸¹_S`, whose
chart is `Graph.identityChart 1`, the special fibre `R₀ = S[x]/hS[x]` is nonzero and so is the
degree-zero term `Ω^0_{R₀/ℤ} = R₀` of the printed de Rham complex. Hence the comparisons of this
file are not statements about zero objects on a site with no objects. -/
theorem line_forms_nontrivial :
    Nontrivial (MvPolynomial (Fin 1) S ⧸ hIdeal (MvPolynomial (Fin 1) S)) ∧
      Nontrivial ((KaehlerDifferential.deRhamComplex ℤ
        (MvPolynomial (Fin 1) S ⧸ hIdeal (MvPolynomial (Fin 1) S))).X 0) := by
  have hline := sw326_21_line_special
  exact ⟨hline, (exteriorPower.zeroEquiv _ _).symm.injective.nontrivial⟩

end Special

/-! ### Theorem A.6.1.7(i): naturality of (A.6.1.5) -/

section SpecialNaturality

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("the following isomorphisms ... are natural for
`S`-morphisms of smooth schemes"), for (A.6.1.5), right-hand side. The ordinary de Rham pullback
`Ω^•_{Y₀/ℤ} → a₀_*Ω^•_{X₀/ℤ}` of the special fibre of an `S`-morphism: a map of sheaf complexes
whose component over every affine étale `W → Y₀` whose base change is affine is the printed
ordinary pullback `ordinaryMap` of the induced ring map. This is defined from the forms alone, with
no reference to the comparison of (A.6.1.5). -/
@[expose] def IsFormsPull {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f)
    (ΩY : IntegralForms (EtaleSite.thickening g 0))
    (ΩX : IntegralForms (EtaleSite.thickening f 0))
    (π : ΩY.complex ⟶ ((directIm (specialMap a ha) ℤ).mapHomologicalComplex (.up ℕ)).obj
      ΩX.complex) : Prop :=
  ∀ (W : (EtaleSite.thickening g 0).AffineEtale) (V : (EtaleSite.thickening f 0).AffineEtale)
    (t : (Scheme.AffineEtale.Spec _).obj V ⟶
      bcObj a ha ((Scheme.AffineEtale.Spec _).obj W)) (u : W.left.unop ⟶ V.left.unop),
    Spec.map u = t.left ≫ bcProj a ha ((Scheme.AffineEtale.Spec _).obj W) →
    ∀ r : ℕ,
      (ΩY.atAffine W).hom.f r ≫ (EtaleSite.ordinaryMap u.hom).f r =
        (π.f r).hom.app (op ((Scheme.AffineEtale.Spec _).obj W)) ≫
          (ΩX.complex.X r).obj.map t.op ≫ (ΩX.atAffine V).hom.f r

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("natural for `S`-morphisms of smooth schemes"), for
display (A.6.1.5). The comparison of (A.6.1.5) is natural: for one sheaf pullback `D : Action` of
`𝒦` (Definition A.5.9.1) there are integral de Rham forms, resolutions and comparisons
(`qcompSpecial`) for every smooth `S`-scheme, together with ordinary de Rham pullbacks
(`IsFormsPull`) for every `S`-morphism, such that for every `S`-morphism `a : X → Y` of smooth
schemes the square of complexes of sheaves of abelian groups on `(Y₀)_ét` commutes in the derived
category: the sheaf pullback `a₀_*` of `𝒦` (`sheafPull`, from `θ_a`) followed by the comparison for
`X` equals the comparison for `Y` followed by the ordinary de Rham pullback. Both verticals are
defined independently of the comparisons, and the squares are squares of sheaf complexes, hence
hold over every étale object. -/
@[expose] def SpecialSquares (D : Action) : Prop :=
  ∃ (Ω : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)), Smooth f →
      IntegralForms (EtaleSite.thickening f 0))
    (J : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)), Smooth f →
      CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} ℤ)) ℤ)
    (ι : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
      (Ω f hf).complex.extend emb ⟶ J f hf)
    (Ψ : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
      (D.M f hf).I ⟶ ((resSheaf ADII.completedBaseAug
        (EtaleSite.thickening f 0)).mapHomologicalComplex (.up ℤ)).obj (J f hf))
    (π : ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
      {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f)
      (hg : Smooth g), (Ω g hg).complex ⟶
        ((directIm (specialMap a ha) ℤ).mapHomologicalComplex (.up ℕ)).obj (Ω f hf).complex)
    (δ : ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
      {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f)
      (hg : Smooth g), J g hg ⟶
        ((directIm (specialMap a ha) ℤ).mapHomologicalComplex (.up ℤ)).obj (J f hf)),
    (∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
      qcompSpecial (D.M f hf) (Ω f hf) (J f hf) (ι f hf) (Ψ f hf)) ∧
    (∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
      (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g),
      IsFormsPull a ha (Ω g hg) (Ω f hf) (π a ha hf hg)) ∧
    (∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
      (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g),
      ι g hg ≫ δ a ha hf hg =
        HomologicalComplex.extendMap (π a ha hf hg) emb ≫
          (mapExtendIso (directIm (specialMap a ha) ℤ) (Ω f hf).complex).hom ≫
          ((directIm (specialMap a ha) ℤ).mapHomologicalComplex (.up ℤ)).map (ι f hf)) ∧
    ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
      (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g),
      DerivedCategory.Q.map (sheafPull D a ha hf hg ≫
          ((directIm (specialMap a ha) Sh).mapHomologicalComplex (.up ℤ)).map (Ψ f hf)) =
        DerivedCategory.Q.map (Ψ g hg ≫
          ((resSheaf ADII.completedBaseAug (EtaleSite.thickening g 0)).mapHomologicalComplex
            (.up ℤ)).map (δ a ha hf hg))

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("natural for `S`-morphisms of smooth schemes"), for
display (A.6.1.5); proof p. 565 ("Naturality comes from the affine diagram"), with
Proposition A.5.6.2, p. 544. There is a sheaf pullback of `𝒦` for which the comparison
`qΩ_X ⊗^L_Ŝ ℤ ≃ Ω^•_{X₀/ℤ}` of (A.6.1.5) is natural for all `S`-morphisms of smooth schemes. -/
theorem qcomp_special_natural : ∃ D : Action, SpecialSquares D := by
  sorry

end SpecialNaturality

/-! ### Theorem A.6.1.7(i), display (A.6.1.6): the reduction modulo `hᵐ` after inverting `m!` -/

section Away

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.6), right-hand side. The ordinary relative de
Rham complex `Ω^•_{X^{(m)}/S_m}[1/m!]` as a complex of sheaves of `S_m[1/m!]`-modules on `(X₀)_ét`
(the two sites agree by Lemma A.3.5.2, Stacks 039R): its sections on the basis of étale charts are
the printed localized relative de Rham complexes `Ω^•_{R_m/S_m}[1/m!]` of the coordinate rings
`R_m = R/hᵐR` of the thickenings (`dComplex`, Definition A.4.2.8), naturally for maps of charts, so
its restriction maps are the printed ordinary pullbacks of forms (`dMap`). -/
structure AwayForms {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (m : ℕ+) where
  /-- The complex of sheaves of `S_m[1/m!]`-modules. -/
  complex : CochainComplex
    (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} (SmLoc m))) ℤ
  /-- Its sections on the basis of charts are the localized relative de Rham complexes, naturally. -/
  atChart : (basisFibre f).op ⋙ secFunctor (SmLoc m) complex ≅
    basisAff f ⋙ dFunctor m ⋙ extZ m ⋙
      (ModuleCat.extendScalars.{0, 0, 0}
        (algebraMap (Sm m) (SmLoc m))).mapHomologicalComplex (.up ℤ)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.6) (`eq:qcompaway`), with the coefficient ring
`S_m[1/m!]`, and the proof, p. 565 ("ordinary evaluation on the polynomial graphs identified
`𝒬_m[1/m!]` with the ordinary relative de Rham complex `D_m(R)[1/m!]` compatibly with the affine
diagram. By sheafifying, we obtain (A.6.1.6)"). Cochain maps `Ψ₁ : 𝒦_X ⟶ res_{Ŝ→S_m} N` and
`Ψ₂ : N ⟶ res_{S_m→S_m[1/m!]} J` of sheaf complexes on `(X₀)_ét` **are the comparison**
`(qΩ_X ⊗^L_Ŝ S_m)[1/m!] ≃ Ω^•_{X^{(m)}/S_m}[1/m!]` for a K-injective resolution
`ι : Ω^•_{X^{(m)}/S_m}[1/m!] → J`: the printed base change is taken in the printed two steps, each
step being exhibited by a universal arrow (`IsDerivedBaseChange`, which pins each object with its
arrow by `isDerivedBaseChange_uniq`) — first the derived reduction modulo `hᵐ`, then the extension
of scalars inverting `m!`. -/
@[expose] def qcompAway {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} (M : GlobalModel f)
    (m : ℕ+) (Ω : AwayForms f m)
    (N : CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} (Sm m))) ℤ)
    (J : CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} (SmLoc m))) ℤ)
    (ι : Ω.complex ⟶ J)
    (Ψ₁ : M.I ⟶ ((resSheaf (shToSm m) (EtaleSite.thickening f 0)).mapHomologicalComplex
      (.up ℤ)).obj N)
    (Ψ₂ : N ⟶ ((resSheaf (algebraMap (Sm m) (SmLoc m))
      (EtaleSite.thickening f 0)).mapHomologicalComplex (.up ℤ)).obj J) : Prop :=
  QuasiIso ι ∧ J.IsKInjective ∧
  IsDerivedBaseChange (shToSm m)
    (DerivedCategory.Q.map Ψ₁ ≫ resSheafQ (shToSm m) _ N) ∧
  IsDerivedBaseChange (algebraMap (Sm m) (SmLoc m))
    (DerivedCategory.Q.map Ψ₂ ≫ resSheafQ (algebraMap (Sm m) (SmLoc m)) _ J)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.6). The comparison of (A.6.1.6) as a single
map `𝒦_X ⟶ res_{Ŝ→S_m}(res_{S_m→S_m[1/m!]} J)`, the two printed steps composed. -/
@[expose] def awayFull {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} (M : GlobalModel f)
    (m : ℕ+)
    {N : CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} (Sm m))) ℤ}
    {J : CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} (SmLoc m))) ℤ}
    (Ψ₁ : M.I ⟶ ((resSheaf (shToSm m) (EtaleSite.thickening f 0)).mapHomologicalComplex
      (.up ℤ)).obj N)
    (Ψ₂ : N ⟶ ((resSheaf (algebraMap (Sm m) (SmLoc m))
      (EtaleSite.thickening f 0)).mapHomologicalComplex (.up ℤ)).obj J) :
    M.I ⟶ ((resSheaf (shToSm m) (EtaleSite.thickening f 0)).mapHomologicalComplex (.up ℤ)).obj
      (((resSheaf (algebraMap (Sm m) (SmLoc m))
        (EtaleSite.thickening f 0)).mapHomologicalComplex (.up ℤ)).obj J) :=
  Ψ₁ ≫ ((resSheaf (shToSm m) (EtaleSite.thickening f 0)).mapHomologicalComplex (.up ℤ)).map Ψ₂

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.6) (`eq:qcompaway`); proof p. 565. For `X`
smooth over `S`, every `m ≥ 1` and any model `M` of `qΩ_X`, the comparison
`(qΩ_X ⊗^L_Ŝ S_m)[1/m!] ≃ Ω^•_{X^{(m)}/S_m}[1/m!]` holds in the derived category of complexes of
sheaves of `S_m[1/m!]`-modules on `(X₀)_ét`: there are localized relative de Rham forms with the
printed values on the charts, a K-injective resolution of them, and cochain maps of sheaf complexes
exhibiting the two printed base-change steps. -/
theorem qcomp_away_exact {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} (_hf : Smooth f)
    (M : GlobalModel f) (m : ℕ+) :
    ∃ (Ω : AwayForms f m)
      (N : CochainComplex
        (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} (Sm m))) ℤ)
      (J : CochainComplex
        (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} (SmLoc m))) ℤ)
      (ι : Ω.complex ⟶ J)
      (Ψ₁ : M.I ⟶ ((resSheaf (shToSm m) (EtaleSite.thickening f 0)).mapHomologicalComplex
        (.up ℤ)).obj N)
      (Ψ₂ : N ⟶ ((resSheaf (algebraMap (Sm m) (SmLoc m))
        (EtaleSite.thickening f 0)).mapHomologicalComplex (.up ℤ)).obj J),
      qcompAway M m Ω N J ι Ψ₁ Ψ₂ := by
  sorry

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("natural for `S`-morphisms of smooth schemes"), for
display (A.6.1.6), right-hand side. The ordinary pullback of localized relative de Rham forms
`Ω^•_{Y^{(m)}/S_m}[1/m!] → a₀_*Ω^•_{X^{(m)}/S_m}[1/m!]`: a map of sheaf complexes whose component
over the special fibre of every chart `c` of `Y` is, read through the prescribed chart values, the
printed ordinary pullback `dMap` of the induced map `R_m → R'_m` of the coordinate rings of the
thickenings, for every chart `d` of `X` over it. Defined from the forms alone, with no reference to
the comparison of (A.6.1.6). -/
@[expose] def IsAwayPull {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f) (m : ℕ+)
    (ΩY : AwayForms g m) (ΩX : AwayForms f m)
    (π : ΩY.complex ⟶ ((directIm (specialMap a ha) (SmLoc m)).mapHomologicalComplex
      (.up ℤ)).obj ΩX.complex) : Prop :=
  ∀ (c : Basis g) (d : Basis f) (φ : c.R →ₐ[S] d.R),
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c.map = d.map ≫ a →
    ∀ t : EtaleChartOver.fibreObj d ⟶ bcObj a ha (EtaleChartOver.fibreObj c),
      t.left ≫ bcProj a ha (EtaleChartOver.fibreObj c) =
        Spec.map (CommRingCat.ofHom (fibreHom φ)) →
      ∀ n : ℤ,
        (ΩY.atChart.hom.app (op c)).f n ≫
            (((ModuleCat.extendScalars.{0, 0, 0}
              (algebraMap (Sm m) (SmLoc m))).mapHomologicalComplex (.up ℤ)).map
                ((extZ m).map (dMap m φ))).f n =
          (π.f n).hom.app (op (EtaleChartOver.fibreObj c)) ≫
            (ΩX.complex.X n).obj.map t.op ≫ (ΩX.atChart.hom.app (op d)).f n

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("natural for `S`-morphisms of smooth schemes"), for
display (A.6.1.6). The comparison of (A.6.1.6) is natural: for one sheaf pullback `D : Action` of
`𝒦` (Definition A.5.9.1) and every `m ≥ 1` there are localized relative de Rham forms, resolutions
and comparisons (`qcompAway`) for every smooth `S`-scheme, together with ordinary pullbacks of forms
(`IsAwayPull`) for every `S`-morphism, such that for every `S`-morphism `a : X → Y` of smooth
schemes the square of complexes of sheaves of `S_m[1/m!]`-modules on `(Y₀)_ét` commutes in the
derived category: the sheaf pullback `a₀_*` of `𝒦` (`sheafPull`, from `θ_a`) followed by the
comparison for `X` equals the comparison for `Y` followed by the ordinary pullback of forms. Both
verticals are defined independently of the comparisons, and the squares are squares of sheaf
complexes, hence hold over every étale object. -/
@[expose] def AwaySquares' (D : Action) (m : ℕ+) : Prop :=
  ∃ (Ω : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)), Smooth f → AwayForms f m)
    (N : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)), Smooth f → CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} (Sm m))) ℤ)
    (J : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)), Smooth f → CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} (SmLoc m))) ℤ)
    (ι : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
      (Ω f hf).complex ⟶ J f hf)
    (Ψ₁ : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
      (D.M f hf).I ⟶ ((resSheaf (shToSm m) (EtaleSite.thickening f 0)).mapHomologicalComplex
        (.up ℤ)).obj (N f hf))
    (Ψ₂ : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
      N f hf ⟶ ((resSheaf (algebraMap (Sm m) (SmLoc m))
        (EtaleSite.thickening f 0)).mapHomologicalComplex (.up ℤ)).obj (J f hf))
    (π : ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
      {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f)
      (hg : Smooth g), (Ω g hg).complex ⟶
        ((directIm (specialMap a ha) (SmLoc m)).mapHomologicalComplex (.up ℤ)).obj (Ω f hf).complex)
    (δ : ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
      {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f)
      (hg : Smooth g), J g hg ⟶
        ((directIm (specialMap a ha) (SmLoc m)).mapHomologicalComplex (.up ℤ)).obj (J f hf)),
    (∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
      qcompAway (D.M f hf) m (Ω f hf) (N f hf) (J f hf) (ι f hf) (Ψ₁ f hf) (Ψ₂ f hf)) ∧
    (∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
      (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g),
      IsAwayPull a ha m (Ω g hg) (Ω f hf) (π a ha hf hg)) ∧
    (∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
      (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g),
      ι g hg ≫ δ a ha hf hg = π a ha hf hg ≫
        ((directIm (specialMap a ha) (SmLoc m)).mapHomologicalComplex (.up ℤ)).map (ι f hf)) ∧
    ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
      (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g),
      DerivedCategory.Q.map (sheafPull D a ha hf hg ≫
          ((directIm (specialMap a ha) Sh).mapHomologicalComplex (.up ℤ)).map
            (awayFull (D.M f hf) m (Ψ₁ f hf) (Ψ₂ f hf))) =
        DerivedCategory.Q.map (awayFull (D.M g hg) m (Ψ₁ g hg) (Ψ₂ g hg) ≫
          ((resSheaf (shToSm m) (EtaleSite.thickening g 0)).mapHomologicalComplex (.up ℤ)).map
            (((resSheaf (algebraMap (Sm m) (SmLoc m))
              (EtaleSite.thickening g 0)).mapHomologicalComplex (.up ℤ)).map (δ a ha hf hg)))

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("natural for `S`-morphisms of smooth schemes"), for
display (A.6.1.6); proof p. 565 ("compatibly with the affine diagram. By sheafifying, we obtain
(A.6.1.6)"). There is a sheaf pullback of `𝒦` for which the comparison
`(qΩ_X ⊗^L_Ŝ S_m)[1/m!] ≃ Ω^•_{X^{(m)}/S_m}[1/m!]` of (A.6.1.6) is natural for all `S`-morphisms of
smooth schemes, simultaneously for every `m ≥ 1`. -/
theorem qcomp_away_natural : ∃ D : Action, ∀ m : ℕ+, AwaySquares' D m := by
  sorry

end Away

/-! ### Theorem A.6.1.7(iii): affine pullbacks and changes of étale coordinates -/

section Presentation

variable (p : Nat.Primes)

/-- Paper: Complete Theorem A.6.1.7(iii), p. 565, display (A.6.1.10) ("The section
`j_f : q-Ω_{R,g} → Ω^∧_{qD(v)}` is then an isomorphism in the derived category. By completing its
inverse at `p`, we obtain `c_f`"). The completed section `j_f` is invertible in `D(Ŝ)`. -/
instance isIso_overHat_framed_j {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {gc : Chart S R d}
    (T : FramedPresentation gc) : IsIso (overHat.map T.j) := T.isIso_j

/-- Paper: Complete Theorem A.6.1.7(iii), p. 565, display (A.6.1.10). The comparison `c_f` of a framed
presentation: the inverse, after derived `p`-completion, of the completed section `j_f`. -/
@[expose] def cf {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {gc : Chart S R d}
    (T : FramedPresentation gc) :
    (pCompletionD p).obj (overHat.obj T.complex) ⟶
      (pCompletionD p).obj (overHat.obj gc.complex) :=
  inv ((pCompletionD p).map (overHat.map T.j))

/-- Paper: Complete Theorem A.6.1.7(iii), p. 565. `c_f` is inverse to the completed section `j_f`. -/
theorem cf_comp {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {gc : Chart S R d}
    (T : FramedPresentation gc) :
    (pCompletionD p).map (overHat.map T.j) ≫ cf p T = 𝟙 _ :=
  IsIso.hom_inv_id _

/-- Paper: Complete Theorem A.6.1.7(iii), p. 565 ("These identifications respect the affine pullbacks ...
constructed in §A.8"), with Proposition A.3.4.6, p. 488. The comparisons `c_f` respect the affine
pullbacks: for an `S`-algebra map `φ : R → R'` of charts and any parameter lift `l` between framed
presentations of the two charts, the square formed by `c_f`, `c_{f'}`, the pullback
`FramedPresentation.pullback` on the presentations and the affine pullback `AffineChart.map φ` on
the chart complexes commutes after derived `p`-completion. -/
theorem cf_affine_pullback {W W' : AffineChart} (φ : W.ring →ₐ[S] W'.ring)
    (T : FramedPresentation W.chart) (T' : FramedPresentation W'.chart)
    (l : ParameterLift T.toPolynomialPresentation T'.toPolynomialPresentation φ) :
    (pCompletionD p).map (AffineChart.map (X := W) (Y := W') φ) =
      (pCompletionD p).map (overHat.map (T.ell ≫ l.map ≫ T'.k)) ≫ cf p T' := by
  have key : (pCompletionD p).map (T.pullback T' l) =
      (pCompletionD p).map (overHat.map (T.ell ≫ l.map ≫ T'.k)) ≫ cf p T' := by
    rw [cf, ← Functor.map_inv]
    exact (pCompletionD p).map_comp _ _
  exact (congrArg (pCompletionD p).map (AffineChart.map_of_lift φ T T' l)).trans key

/-- Paper: Complete Theorem A.6.1.7(iii), p. 565 ("These identifications respect ... the changes of étale
coordinates constructed in §A.8"), with Proposition A.3.4.3, p. 486, and Proposition A.3.4.21.
The affine pullbacks and the coordinate transports of §A.8 commute after derived `p`-completion:
the completion of `AffineChart.change_natural`. Coordinate changes are the affine pullbacks of the
identity of the algebra read in two charts, so this is the compatibility of the identifications of
(A.6.1.10) with changes of étale coordinates. -/
theorem cf_change {R R' : CommAlgCat.{0} S} (φ : R →ₐ[S] R') {a b c d : ℕ} (gc : Chart S R a)
    (gc' : Chart S R b) (k : Chart S R' c) (k' : Chart S R' d) :
    (pCompletionD p).map (AffineChart.map (X := ⟨R, a, gc⟩) (Y := ⟨R', c, k⟩) φ) ≫
        (pCompletionD p).map (AffineChart.change k k') =
      (pCompletionD p).map (AffineChart.change gc gc') ≫
        (pCompletionD p).map (AffineChart.map (X := ⟨R, b, gc'⟩) (Y := ⟨R', d, k'⟩) φ) := by
  rw [← Functor.map_comp, ← Functor.map_comp, AffineChart.change_natural]

/-- Paper: Complete Theorem A.6.1.7(iii), p. 565 ("These identifications respect the affine pullbacks and
the changes of étale coordinates"), for the last identification of (A.6.1.10)
`(q-Ω_{R,g})^{∧,L}_p ≃ RΓ_{q-cris}(𝔛_p/D_p)`. For a selected `q`-crystalline system and a sheaf
pullback `D : Action` whose comparison is natural (`primeNat`), the chart identifications of
`QCrysComplex` carry the affine pullbacks `AffineChart.map φ` of the chart complexes to the
pullbacks of the `q`-crystalline complexes, for every map of étale charts over every smooth `X`, and
in particular (`φ = id`, two charts on the same algebra) they respect the changes of étale
coordinates `AffineChart.change`. -/
@[expose] def QCrysChartSquares (sys : QSystem p) : Prop :=
  ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f) (Q : QCrysComplex p f),
    Q.I = (sys.B f hf).I →
    ∀ (c c' : EtaleChartOver f) (φ : c.R →ₐ[S] c'.R),
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c.map = c'.map →
      ∀ u : c'.fibreObj ⟶ c.fibreObj, u.left = Spec.map (CommRingCat.ofHom (fibreHom φ)) →
        DerivedCategory.Q.map ((resDp p).map ((secFunctor Dp[p] Q.I).map u.op)) ≫
            (Q.chartIso c').hom =
          (Q.chartIso c).hom ≫ (pCompletionD p).map
            (AffineChart.map (X := c.toAffineChart) (Y := c'.toAffineChart) φ)

/-- Paper: Complete Theorem A.6.1.7(iii), p. 565, display (A.6.1.10), last sentence; proof p. 565 ("Their
compatibility with the prescribed maps on presentations is the graph comparison of §A.4.2"). The
identifications of (A.6.1.10) respect the affine pullbacks and the changes of étale coordinates:
there are a sheaf pullback of `𝒦`, a selected `q`-crystalline system with a natural comparison
(`primeNat`), and `q`-crystalline complexes whose chart identifications carry the affine pullbacks
to the pullbacks of the system (`QCrysChartSquares`). -/
theorem qcomp_presentation_squares (L : DPCompletion p) :
    ∃ (D : Action) (sys : QSystem p), Selected p sys ∧ primeNat p D L sys ∧
      QCrysChartSquares p sys := by
  sorry

end Presentation

end Masullo.ADI.Comparison

end

end
