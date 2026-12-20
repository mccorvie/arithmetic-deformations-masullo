module

public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Comparison
import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Imports

/-!
# The pullback on the cohomology of the completed structure sheaf

Complete Proposition I.3.4.3.1 (Functorial pullback), p. 98, has four assertions. This file states
the last one, c4: "On cohomology of the completed structure sheaf the pullback is the one obtained
by completing the pullback over `ℋ` at `h` as in Theorem I.3.2.1.4." The statement is
`completedPullback_eq_completion`, for every morphism `f : X ⟶ Y` of smooth schemes.

* The left side is `completedPullback f : RΓ(Cris_q(Y), Ô) ⟶ RΓ(Cris_q(X), Ô)`. It is defined on the
  sites, from the charts of `Y` and of `X` in one diagram (`JointChart f`) and the substitutions
  `X_v ↦ X_{u^*v}` for the maps `u : U' → U` over `f`.
* The right side is the derived `h`-adic completion of `HabiroModel.pullback f`, the pullback
  `C_ℋ^ét(Y) ⟶ C_ℋ^ét(X)` over `ℋ`. It extends the maps `C_ℋ(u^*)` of the affine rule
  (`HabiroModel.unit_pull_app`, `HabiroModel.pullbackComplex_π`).
* The two sides are compared by the equivalence of Theorem I.3.2.1.4. Here it is the isomorphism
  `completedComparison`, the completion of the explicit map `siteToEtale` over `ℋ`
  (`completionMap_completedComparison`, `completedComparison_unique`).

`completedPullback_plane_witness` gives a morphism that is not étale with non-zero pullback.

Deviation: the equation is in `D(ℋ)`. The pullback over `ℋ` is the one on `C_ℋ^ét`, because without
completion the substitutions define a pullback on `RΓ(Cris_q(Y), O)` only where the affine rule
already satisfies étale descent.

The companion modules separate the two uses of the joint diagram.
* `_Charts` defines the restrictions. In `_Joint` we put the étale topology on the joint
  category and prove that the target charts compute sections of a sheaf. By `_Comparison`
  this gives an isomorphism modulo `h`. The tower argument in `_Completion` then gives
  `targetRestriction_isIso`.
* In `_Models` we resolve the affine rule before étale sheafification and compare its two
  restrictions with the prescribed pullback over `ℋ`. In `_Comparison` we identify these
  maps with the restrictions on the sites after composing with `siteToEtale`. The universal
  property of derived completion gives the square in `completedPullback_eq_completion`.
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

section Pullback

open ChartSite

variable {X Y : SmSch} (f : X ⟶ Y)

-- A joint étale resolution computes the same sections on the target branch.
-- On every chart its unit is invertible modulo h.
private theorem target_reduction :
    IsIso ((derivedReduction H).map (DerivedCategory.Plus.ι.map (targetRestrictionO f))) := by
  obtain ⟨P, u, hb, hi, ht, hu, hs⟩ := JointDescent.modelData f
  exact targetRestrictionO_reduction f P u hb hi ht hu hs

/-- Paper: Complete Theorem I.3.2.1.4 (proof), p. 85, and Proposition I.3.4.3.1 (proof), p. 98. The
cohomology of `Ô` over the charts of `Y` and of `X` together is that of `Cris_q(Y)`. Every point of
`X` has an affine étale neighbourhood `U'` with a map `U' → U` over `Y` to an affine étale chart `U`
of `Y`, and the completed cohomology satisfies étale descent (Theorem I.3.2.1.4). Descent is used
for `Ô` and not for `O_q`. Before completion the pullback is available on `C_ℋ^ét` only
(`HabiroModel`). -/
theorem targetRestriction_isIso : IsIso (targetRestriction f) := by
  obtain ⟨hc, hu⟩ := DiagramCompletion.isCompletion (jointRings f)
  have hr := target_reduction f
  let R := DerivedCategory.Plus.ι ⋙ derivedReduction H
  let u := completionHat (chartAlgebras (jointRings f))
  have h : u ≫ targetRestriction f = targetRestrictionO f ≫ completionMap Y :=
    (completionHat_labelRestriction (targetCharts f) (jointRings f) (jointRings_charts f).1).trans
      (congrArg (targetRestrictionO f ≫ ·) (completionHat_diagram Y))
  have hi : IsIso (R.map u) := hu
  have ht : IsIso (R.map u ≫ R.map (targetRestriction f)) :=
    (congrArg IsIso ((R.map_comp _ _).symm.trans
      ((congrArg R.map h).trans (R.map_comp _ _)))).mpr
      (IsIso.comp_isIso' hr (completedSiteCohomology_isCompletion Y).2)
  have hred : IsIso ((derivedReduction H).map (DerivedCategory.Plus.ι.map (targetRestriction f))) :=
    IsIso.of_isIso_comp_left (R.map u) (R.map (targetRestriction f))
  let a := DerivedCategory.Plus.ι.map (targetRestriction f)
  let b := taylorCompletionUnit.app (DerivedCategory.Plus.ι.obj (hatCohomology (diagram Y)))
  have hy : IsIso b :=
    isIso_taylorCompletionUnit_app (completedSiteCohomology_isCompletion Y).1
  have hi' : IsIso (a ≫ b) :=
    (congrArg IsIso (taylorCompletionUnit.naturality a)).mpr
      (IsIso.comp_isIso' (isIso_taylorCompletionUnit_app hc) (isIso_taylorCompletionFunctor_map hred))
  have : IsIso (DerivedCategory.Plus.ι.map (targetRestriction f)) :=
    IsIso.of_isIso_comp_right a b
  exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The pullback
`f^* : RΓ(Cris_q(Y), Ô_{q,Y}) → RΓ(Cris_q(X), Ô_{q,X})` of a morphism `f : X ⟶ Y` of smooth schemes.
We extend to the charts of `X` by `targetRestriction_isIso` and restrict to them. Over a map
`u : U' → U` of charts and generators with `u^*V ⊆ V'` it is the substitution `X_{j,v} ↦ X_{j,u^*v}`
("on the structure sheaf these are the original substitutions on the generators", p. 98). -/
@[expose] def completedPullback : completedSiteCohomology Y ⟶ completedSiteCohomology X :=
  (@inv _ _ _ _ (targetRestriction f) (targetRestriction_isIso f) ≫ sourceRestriction f :
    hatCohomology (diagram Y) ⟶ hatCohomology (diagram X))

/-- Characterization of `completedPullback f`: it carries the restriction to the charts of `Y` to
the restriction to the charts of `X`. -/
theorem targetRestriction_completedPullback :
    targetRestriction f ≫ completedPullback f = sourceRestriction f :=
  @IsIso.hom_inv_id_assoc _ _ _ _ (targetRestriction f) (targetRestriction_isIso f) _ _

/-- Paper: Complete Proposition I.3.4.3.1 (proof), p. 98. On classes over `ℋ` which come from both
families of charts, `completedPullback f` is the restriction from the charts of `Y` to the charts of
`X` before completion. -/
theorem completionMap_completedPullback :
    targetRestrictionO f ≫ completionMap Y ≫ completedPullback f =
      sourceRestrictionO f ≫ completionMap X := by
  have h1 : completionHat (chartAlgebras (jointRings f)) ≫ targetRestriction f =
      targetRestrictionO f ≫ completionMap Y :=
    (completionHat_labelRestriction (targetCharts f) (jointRings f) (jointRings_charts f).1).trans
      (congrArg (targetRestrictionO f ≫ ·) (completionHat_diagram Y))
  have h2 : completionHat (chartAlgebras (jointRings f)) ≫ sourceRestriction f =
      sourceRestrictionO f ≫ completionMap X :=
    (completionHat_labelRestriction (sourceCharts f) (jointRings f) (jointRings_charts f).2).trans
      (congrArg (sourceRestrictionO f ≫ ·) (completionHat_diagram X))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ completedPullback f) h1.symm).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ h2)
  exact congrArg (completionHat (chartAlgebras (jointRings f)) ≫ ·)
    (targetRestriction_completedPullback f)

end Pullback

section Comparison

variable (N : NaturalComparison) (M : HabiroModel) (X : SmSch)

/-- Paper: Complete Theorem I.3.2.1.4, pp. 84–85. The equivalence
`RΓ(Cris_q(X), Ô_{q,X}) ≃ R lim_s (C_ℋ^ét(X) ⊗ᴸ_ℋ S/(h^s))` for a smooth scheme `X`, affine or not.
The right side is the derived `h`-adic completion `taylorCompletionFunctor` of `C_ℋ^ét(X)`. The map
is the completion of `siteToEtale`, where the completion of `RΓ(O) → RΓ(Ô)` is an isomorphism. -/
@[expose] def completedComparison : DerivedCategory.Plus.ι.obj (completedSiteCohomology X) ≅
    taylorCompletionFunctor.obj (M.sections X) :=
  @asIso _ _ _ _ _ (isIso_taylorCompletionUnit_app (completedSiteCohomology_isCompletion X).1) ≪≫
    (@asIso _ _ _ _ _
      (isIso_taylorCompletionFunctor_map (completedSiteCohomology_isCompletion X).2)).symm ≪≫
    @asIso _ _ _ _ _ (isIso_taylorCompletionFunctor_map (siteToEtale_reduction N M X))

/-- Characterization of `completedComparison`: it completes the map `siteToEtale` over `ℋ`. -/
theorem completionMap_completedComparison :
    DerivedCategory.Plus.ι.map (completionMap X) ≫ (completedComparison N M X).hom =
      siteToEtale N M X ≫ taylorCompletionUnit.app (M.sections X) := by
  let c := DerivedCategory.Plus.ι.map (completionMap X)
  have h1 := isIso_taylorCompletionFunctor_map (completedSiteCohomology_isCompletion X).2
  have h2 : c ≫ taylorCompletionUnit.app _ =
      taylorCompletionUnit.app _ ≫ taylorCompletionFunctor.map c :=
    taylorCompletionUnit.naturality c
  have h3 : siteToEtale N M X ≫ taylorCompletionUnit.app _ =
      taylorCompletionUnit.app _ ≫ taylorCompletionFunctor.map (siteToEtale N M X) :=
    taylorCompletionUnit.naturality (siteToEtale N M X)
  change c ≫ taylorCompletionUnit.app _ ≫ inv (taylorCompletionFunctor.map c) ≫
    taylorCompletionFunctor.map (siteToEtale N M X) = _
  rw [← Category.assoc, h2, Category.assoc, IsIso.hom_inv_id_assoc]
  exact h3.symm

/-- The equivalence `completedComparison` is the only map compatible with `siteToEtale`. -/
theorem completedComparison_unique (φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology X) ⟶
      taylorCompletionFunctor.obj (M.sections X))
    (hφ : DerivedCategory.Plus.ι.map (completionMap X) ≫ φ =
      siteToEtale N M X ≫ taylorCompletionUnit.app (M.sections X)) :
    φ = (completedComparison N M X).hom :=
  (bijective_precomp_of_taylor_reduction (completedSiteCohomology_isCompletion X).2
    (taylorCompletion_complete (isTaylorCompletion_obj (M.sections X)) _
      (Ideal.mem_span_singleton_self _))).injective
    (hφ.trans (completionMap_completedComparison N M X).symm)

end Comparison

section Comparison

variable (N : NaturalComparison) (M : HabiroModel) {X Y Z : SmSch}

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Clause c4 (Functorial pullback): "On cohomology of
the completed structure sheaf the pullback is the one obtained by completing the pullback over `ℋ`
at `h` as in Theorem I.3.2.1.4."

Let `f : X ⟶ Y` be any morphism of smooth schemes. Then the square
```
RΓ(Cris_q(Y), Ô_{q,Y}) ≃ C_ℋ^ét(Y)^∧_h
        | f^*                 | (f^*)^∧_h
RΓ(Cris_q(X), Ô_{q,X}) ≃ C_ℋ^ét(X)^∧_h
```
commutes. On the left `f^*` is `completedPullback f`, defined on the sites of `X` and `Y` by the
substitutions on the generators. On the right it is the completion at `h` of the pullback
`M.pullback f` over `ℋ`. The rows are the equivalences `completedComparison` of Theorem I.3.2.1.4.
The equation holds for all étale models `M` and for every natural comparison `N` of the sites with
their chart complexes. Both exist (`nonempty_habiroModel`, `nonempty_naturalComparison`).

Deviation: the square is in the derived category `D(ℋ)`. The left side is the pullback of the
structure sheaf itself, where the print says that the pullbacks of crystals "are the original
substitutions on the generators"; it is not defined through a category of crystals. -/
theorem completedPullback_eq_completion (f : X ⟶ Y) :
    DerivedCategory.Plus.ι.map (completedPullback f) ≫ (completedComparison N M X).hom =
      (completedComparison N M Y).hom ≫ taylorCompletionFunctor.map (M.pullback f) := by
  have hr := target_reduction f
  have hsq := siteToEtale_joint f N M
  have hc := taylorCompletion_complete (isTaylorCompletion_obj (M.sections X)) H
    (Ideal.mem_span_singleton_self _)
  apply (bijective_precomp_of_taylor_reduction (completedSiteCohomology_isCompletion Y).2 hc).injective
  apply (bijective_precomp_of_taylor_reduction hr hc).injective
  have he := congrArg DerivedCategory.Plus.ι.map (completionMap_completedPullback f)
  simp only [CategoryTheory.Functor.map_comp] at he
  have hn : M.pullback f ≫ taylorCompletionUnit.app (M.sections X) =
      taylorCompletionUnit.app (M.sections Y) ≫ taylorCompletionFunctor.map (M.pullback f) :=
    taylorCompletionUnit.naturality _
  dsimp only
  rw [← Category.assoc (DerivedCategory.Plus.ι.map (completionMap Y)), ← Category.assoc, he, Category.assoc,
    completionMap_completedComparison, ← Category.assoc, hsq, Category.assoc, Category.assoc,
    hn, ← Category.assoc (DerivedCategory.Plus.ι.map (completionMap Y)),
    completionMap_completedComparison, Category.assoc]

/-- The pullback of the identity is the identity on `RΓ(Cris_q(X), Ô_{q,X})`. -/
theorem completedPullback_id : completedPullback (𝟙 X) = 𝟙 (completedSiteCohomology X) := by
  obtain ⟨N⟩ := nonempty_naturalComparison
  obtain ⟨M⟩ := nonempty_habiroModel
  refine DerivedCategory.Plus.ι.map_injective ((cancel_mono (completedComparison N M X).hom).mp ?_)
  rw [completedPullback_eq_completion, M.pullback_id, CategoryTheory.Functor.map_id,
    Category.comp_id, CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).symm

/-- Pullbacks on the cohomology of the completed structure sheaf compose. -/
theorem completedPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    completedPullback (f ≫ g) = completedPullback g ≫ completedPullback f := by
  obtain ⟨N⟩ := nonempty_naturalComparison
  obtain ⟨M⟩ := nonempty_habiroModel
  refine DerivedCategory.Plus.ι.map_injective ((cancel_mono (completedComparison N M X).hom).mp ?_)
  rw [completedPullback_eq_completion, M.pullback_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, Category.assoc, completedPullback_eq_completion,
    ← Category.assoc, ← Category.assoc, completedPullback_eq_completion]

end Comparison

section Witness

private theorem sw327_39_zero_of_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (K : DerivedCategory (ModuleCat.{0} B))
    (h : IsZero ((ModuleCat.restrictScalars.{0} φ).mapDerivedCategory.obj K)) : IsZero K := by
  let F := ModuleCat.restrictScalars.{0} φ
  let L := DerivedCategory.Q.objPreimage K
  let a := DerivedCategory.Q.objObjPreimageIso K
  have h1 (i : ℤ) : IsZero ((DerivedCategory.homologyFunctor _ i).obj K) := by
    let T := DerivedCategory.homologyFunctor (ModuleCat.{0} B) i
    let T' := DerivedCategory.homologyFunctor (ModuleCat.{0} A) i
    let e : T'.obj (F.mapDerivedCategory.obj K) ≅ F.obj (T.obj K) :=
      T'.mapIso ((F.mapDerivedCategory.mapIso a).symm ≪≫ F.mapDerivedCategoryFactors.app L) ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app _ ≪≫ (L.sc i).mapHomologyIso F ≪≫
      F.mapIso ((DerivedCategory.homologyFunctorFactors _ i).symm.app L ≪≫ T.mapIso a)
    have h2 : IsZero (F.obj (T.obj K)) := (T'.map_isZero h).of_iso e.symm
    have h3 := ModuleCat.subsingleton_of_isZero h2
    exact @ModuleCat.isZero_of_subsingleton _ _ _ h3
  have h4 : IsIso (0 : K ⟶ K) := by
    rw [DerivedCategory.isIso_iff]
    exact fun i => ⟨0, (h1 i).eq_of_src _ _, (h1 i).eq_of_src _ _⟩
  exact (IsZero.iff_id_eq_zero _).mpr ((IsIso.hom_inv_id (0 : K ⟶ K)).symm.trans zero_comp)

private theorem sw327_39_line :
    ∃ (A : SmoothZ) (_ : A.obj ≃+* Polynomial ℤ), ¬ IsZero (DerivedCategory.Plus.ι.obj
      (completedSiteCohomology (smoothSpec.obj (op A)))) := by
  obtain ⟨A, e, hA, -⟩ := Scholze.qOmegaSh_line_witness
  obtain ⟨-, φ, -⟩ := completedSiteCohomology_affine (X := smoothSpec.obj (op A)) A (Iso.refl _)
  exact ⟨A, e, fun hz => hA (sw327_39_zero_of_map _ _
    ((hz.of_iso φ.symm).of_iso (Scholze.qOmegaSh_restrict_iso.app A)))⟩

/-- Non-vacuity of `completedPullback_eq_completion`, for a morphism which is not étale. Let `Y` be
the line `Spec A` with `A ≅ ℤ[t]`, let `X` be the plane `Spec B` with `B ≅ A[y]`, and let
`f : X ⟶ Y` be the projection, given by the inclusion `i : A ⟶ B` of the constants. The models and
the comparison over `ℋ` exist. The pullback `f^*` on the cohomology of `Ô` is not zero, and for every
`M` the completion at `h` of the pullback over `ℋ` is not zero. -/
theorem completedPullback_plane_witness :
    ∃ (A : SmoothZ) (_ : A.obj ≃+* Polynomial ℤ) (B : SmoothZ) (e : B.obj ≃+* Polynomial A.obj)
      (i : A ⟶ B), (∀ a : A.obj, e (i.hom a) = Polynomial.C a) ∧
      Nonempty NaturalComparison ∧ Nonempty HabiroModel ∧
      completedPullback (smoothSpec.map i.op) ≠ 0 ∧
      ∀ M : HabiroModel, taylorCompletionFunctor.map (M.pullback (smoothSpec.map i.op)) ≠ 0 := by
  obtain ⟨A, e, hA⟩ := sw327_39_line
  have hs : Algebra.Smooth ℤ A.obj := A.property
  have h1 : Algebra.Smooth A.obj (Polynomial A.obj) :=
    { formallySmooth := inferInstance, finitePresentation := inferInstance }
  let B : SmoothZ := ⟨CommRingCat.of (Polynomial A.obj), Algebra.Smooth.comp ℤ A.obj _⟩
  let i : A ⟶ B := ObjectProperty.homMk (CommRingCat.ofHom Polynomial.C)
  let r : B ⟶ A := ObjectProperty.homMk (CommRingCat.ofHom (Polynomial.evalRingHom 0))
  have hr : i ≫ r = 𝟙 A := by
    apply ObjectProperty.hom_ext
    apply CommRingCat.hom_ext
    ext x
    exact Polynomial.eval_C
  let f := smoothSpec.map i.op
  let s := smoothSpec.map r.op
  have hf : s ≫ f = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, hr, op_id, CategoryTheory.Functor.map_id]
  have h0 : completedPullback f ≠ 0 := fun h0 => hA (by
    have h2 := completedPullback_comp s f
    rw [hf, completedPullback_id, h0, zero_comp] at h2
    refine (IsZero.iff_id_eq_zero _).mpr ?_
    rw [← CategoryTheory.Functor.map_id, h2, CategoryTheory.Functor.map_zero])
  refine ⟨A, e, B, RingEquiv.refl _, i, fun _ => rfl, nonempty_naturalComparison,
    nonempty_habiroModel, h0, fun M hM => h0 ?_⟩
  obtain ⟨N⟩ := nonempty_naturalComparison
  refine DerivedCategory.Plus.ι.map_injective ((cancel_mono (completedComparison N M _).hom).mp ?_)
  rw [completedPullback_eq_completion, hM, comp_zero, CategoryTheory.Functor.map_zero, zero_comp]

end Witness

end Masullo.Complete.CrystallineSite.PairedSite
