module

public import Masullo.AppendixA.GlobalSite.PresentationSite
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Generator.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Masullo.AppendixA.GlobalSite.ProjectionAndThickenings_Imports

/-! Complete, Appendix A.

ADI v1, §5.7, pp. 67–68 (TeX lines 4548–4587): Lemma 5.7.2 (`lem:i46-global-site-projection`,
TeX 4548–4564, the projection `π_X : Sh(𝒯_X) → Sh((X₀)_ét)`), Definition 5.7.3
(`def:i46-ordinary-ideal`, TeX 4568–4575) and Lemma 5.7.4 (`lem:i46-nilpotence`, TeX 4576–4587).

Conventions are those of `Sec5j`: objects of `𝒯_X` are `SiteTriple f` with `V` affine étale over
`U₀` (Deviation recorded there), module-valued sheaves on the large sites are taken in
`ModuleCat.{1} SU`, and small coefficient modules are lifted by `liftSU`. The site machinery is
stated for an arbitrary `S`-scheme as a general helper; the paper claims bind `(_hf : Smooth f)`. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt d)
open Masullo.ADI Masullo.ADI.AffineDiagram
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! Helpers for `SiteTriple.etale_toSpecial`: the special fibre is a base change. -/

section

private theorem sec5k_a_h_mem : h ∈ (hIdeal S) ^ (0 + 1) := by
  rw [zero_add, pow_one]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem sec5k_a_isPushout (R : Type) [CommRing R] [Algebra S R] :
    IsPushout (CommRingCat.ofHom (algebraMap S R))
      (CommRingCat.ofHom (Ideal.Quotient.mk ((hIdeal S) ^ (0 + 1))))
      (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal R)))
      (CommRingCat.ofHom (Ideal.quotientMap (hIdeal R) (algebraMap S R)
        (hIdeal_one_le_comap R))) := by
  have key : ∀ s : PushoutCocone (CommRingCat.ofHom (algebraMap S R))
      (CommRingCat.ofHom (Ideal.Quotient.mk ((hIdeal S) ^ (0 + 1)))),
      ∀ a ∈ hIdeal R, s.inl.hom a = 0 := by
    intro s
    have h1 : s.inl.hom (algebraMap S R h) = 0 := by
      have := congrArg (fun g ↦ g.hom h) s.condition
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
      rw [this, Ideal.Quotient.eq_zero_iff_mem.2 sec5k_a_h_mem, map_zero]
    have hle : hIdeal R ≤ RingHom.ker s.inl.hom :=
      Ideal.span_le.2 (by
        rintro _ ⟨⟩
        exact h1)
    exact fun a ha ↦ hle ha
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ CommRingCat.ofHom (Ideal.Quotient.lift (hIdeal R) s.inl.hom (key s))) ?_ ?_ ?_⟩⟩
  · refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Ideal.quotientMap_mk]
  · intro s
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Ideal.Quotient.lift_mk]
  · intro s
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have := congrArg (fun g ↦ g.hom y) s.condition
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Ideal.quotientMap_mk, Ideal.Quotient.lift_mk]
    exact this
  · intro s m hm _
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have := congrArg (fun g ↦ g.hom y) hm
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
    simp only [CommRingCat.hom_ofHom, Ideal.Quotient.lift_mk]
    exact this

private theorem sec5k_a_etale_lift {U₀ U X B B₀ : Scheme.{0}} (f : X ⟶ B) (b : B₀ ⟶ B)
    (c : U ⟶ X) (i : U₀ ⟶ U) (j : U₀ ⟶ B₀) (g : U ⟶ B) (hg : c ≫ f = g)
    (w : (i ≫ c) ≫ f = j ≫ b) (hsq : IsPullback i j g b) (hc : Etale c) :
    Etale (pullback.lift (i ≫ c) j w) := by
  have s : IsPullback i (pullback.lift (i ≫ c) j w ≫ pullback.snd f b) (c ≫ f) b := by
    rw [pullback.lift_snd, hg]
    exact hsq
  exact MorphismProperty.of_isPullback (P := @Etale)
    (s.of_bot (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback f b)) hc

end

/-! Helpers for `siteTopology_mem_iff` and `siteProj_isContinuous`: pointwise covering criteria,
base change of affine étale covers, and the explicit description of `siteTopology`. -/

section

/-- Pointwise criterion for covering sieves of the small étale site. -/
private theorem sec5k_b_mem_small_iff {U : Scheme.{0}} (W : U.Etale) (R : Sieve W) :
    R ∈ U.smallEtaleTopology W ↔
      ∀ x : W.left, ∃ (Y : U.Etale) (g : Y ⟶ W) (y : Y.left), R g ∧ g.left y = x := by
  have hR : Sieve.ofArrows (fun i : Σ Y : U.Etale, {g : Y ⟶ W // R g} ↦ i.1)
      (fun i ↦ i.2.1) = R := by
    ext Y g
    rw [Sieve.mem_ofArrows_iff]
    constructor
    · rintro ⟨i, a, rfl⟩
      exact R.downward_closed i.2.2 a
    · intro hg
      exact ⟨⟨Y, g, hg⟩, 𝟙 _, (Category.id_comp _).symm⟩
  rw [← hR, Scheme.ofArrows_mem_smallEtaleTopology_iff, hR, Set.eq_univ_iff_forall]
  refine forall_congr' fun x ↦ ?_
  simp only [Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, y, hy⟩
    exact ⟨i.1, i.2.1, y, i.2.2, hy⟩
  · rintro ⟨Y, g, y, hg, hy⟩
    exact ⟨⟨Y, g, hg⟩, y, hy⟩

/-- Pointwise criterion for covering sieves of the small affine étale site. -/
private theorem sec5k_b_mem_affine_iff {U : Scheme.{0}} (V : U.AffineEtale) (Sv : Sieve V) :
    Sv ∈ Scheme.AffineEtale.topology U V ↔
      ∀ x : ((Scheme.AffineEtale.Spec U).obj V).left, ∃ (W : U.AffineEtale) (u : W ⟶ V)
        (z : ((Scheme.AffineEtale.Spec U).obj W).left),
        Sv u ∧ ((Scheme.AffineEtale.Spec U).map u).left z = x := by
  have h0 : Sv ∈ Scheme.AffineEtale.topology U V ↔
      Sv.functorPushforward (Scheme.AffineEtale.Spec U) ∈
        U.smallEtaleTopology ((Scheme.AffineEtale.Spec U).obj V) :=
    (Functor.functorPushforward_mem_iff (J := Scheme.AffineEtale.topology U)
      (K := U.smallEtaleTopology) (G := Scheme.AffineEtale.Spec U)).symm
  rw [h0, sec5k_b_mem_small_iff]
  refine forall_congr' fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨Y, g, y, ⟨W, u, k, hu, rfl⟩, hy⟩
    exact ⟨W, u, k.left y, hu, hy⟩
  · rintro ⟨W, u, z, hu, hz⟩
    exact ⟨_, _, z, Sieve.image_mem_functorPushforward _ _ hu, hz⟩

/-- Base change of an affine étale neighbourhood of a point along a map of bases. -/
private theorem sec5k_b_baseChange {U U' : Scheme.{0}} (g : U' ⟶ U) (V : U.AffineEtale)
    (V' : U'.AffineEtale) (k : V'.left ⟶ V.left)
    (hk : Scheme.Spec.map k ≫ V.hom = V'.hom ≫ g) (W : U.AffineEtale) (v : W ⟶ V)
    (x' : ↥(Scheme.Spec.obj V'.left)) (z : ↥(Scheme.Spec.obj W.left))
    (hz : (Scheme.Spec.map v.left) z = (Scheme.Spec.map k) x') :
    ∃ (W' : U'.AffineEtale) (u : W' ⟶ V') (k' : W'.left ⟶ W.left)
      (t : ↥(Scheme.Spec.obj W'.left)),
      Scheme.Spec.map k' ≫ W.hom = W'.hom ≫ g ∧ u.left ≫ k = k' ≫ v.left ∧
        (Scheme.Spec.map u.left) t = x' := by
  have : Etale V'.hom := V'.prop
  have : Etale (Scheme.Spec.map v.left) :=
    inferInstanceAs (Etale ((Scheme.AffineEtale.Spec U).map v).left)
  obtain ⟨t, ht1, ht2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := Scheme.Spec.map k) (g := Scheme.Spec.map v.left) x' z hz.symm
  let T : Scheme.{0} := pullback (Scheme.Spec.map k) (Scheme.Spec.map v.left)
  have : IsAffine T := inferInstance
  let p1 : Scheme.Spec.obj (op Γ(T, ⊤)) ⟶ Scheme.Spec.obj V'.left :=
    T.isoSpec.inv ≫ pullback.fst _ _
  let p2 : Scheme.Spec.obj (op Γ(T, ⊤)) ⟶ Scheme.Spec.obj W.left :=
    T.isoSpec.inv ≫ pullback.snd _ _
  have : Etale (p1 ≫ V'.hom) := inferInstance
  let W' : U'.AffineEtale :=
    MorphismProperty.CostructuredArrow.mk ⊤ (A := op Γ(T, ⊤)) (p1 ≫ V'.hom) inferInstance
  have hw : Scheme.Spec.map v.left ≫ V.hom = W.hom :=
    MorphismProperty.Over.w ((Scheme.AffineEtale.Spec U).map v)
  have e1 : Scheme.Spec.map (Scheme.Spec.preimage p1) = p1 := Scheme.Spec.map_preimage p1
  have e2 : Scheme.Spec.map (Scheme.Spec.preimage p2) = p2 := Scheme.Spec.map_preimage p2
  refine ⟨W', MorphismProperty.CostructuredArrow.homMk (Scheme.Spec.preimage p1) trivial
    (congrArg (fun q ↦ q ≫ V'.hom) e1), Scheme.Spec.preimage p2, T.isoSpec.hom t, ?_, ?_, ?_⟩
  · refine (congrArg (fun q ↦ q ≫ W.hom) e2).trans ?_
    change (T.isoSpec.inv ≫ pullback.snd _ _) ≫ W.hom =
      ((T.isoSpec.inv ≫ pullback.fst _ _) ≫ V'.hom) ≫ g
    rw [← hw, Category.assoc, Category.assoc, Category.assoc, ← hk, ← pullback.condition_assoc]
  · apply Scheme.Spec.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    refine (congrArg (fun q ↦ q ≫ Scheme.Spec.map k) e1).trans
      (Eq.trans ?_ (congrArg (fun q ↦ q ≫ Scheme.Spec.map v.left) e2).symm)
    change (T.isoSpec.inv ≫ pullback.fst _ _) ≫ _ = (T.isoSpec.inv ≫ pullback.snd _ _) ≫ _
    rw [Category.assoc, Category.assoc, pullback.condition]
  · refine (congrArg (fun q : Scheme.Spec.obj (op Γ(T, ⊤)) ⟶ Scheme.Spec.obj V'.left ↦
      q (T.isoSpec.hom t)) e1).trans ?_
    rw [← ht1]
    simp [p1]

end

section

/-- Post-composition with an étale map on small étale sites. -/
private def sec5k_b_post {U Y : Scheme.{0}} (j : U ⟶ Y) [Etale j] : U.Etale ⥤ Y.Etale where
  obj W := Scheme.Etale.mk (W.hom ≫ j)
  map g := MorphismProperty.Over.homMk g.left
    ((Category.assoc _ _ _).symm.trans (congrArg (fun q ↦ q ≫ j) (MorphismProperty.Over.w g)))
    trivial
  map_id _ := MorphismProperty.Over.Hom.ext rfl
  map_comp _ _ := MorphismProperty.Over.Hom.ext rfl

private theorem sec5k_b_post_preserves {U Y : Scheme.{0}} (j : U ⟶ Y) [Etale j] :
    PreservesLimitsOfShape WalkingCospan (sec5k_b_post j) := by
  have e : sec5k_b_post j ⋙ (Scheme.Etale.forget Y ⋙ Over.forget Y) ≅
      Scheme.Etale.forget U ⋙ Over.forget U :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun g ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  have : PreservesLimitsOfShape WalkingCospan
      (sec5k_b_post j ⋙ (Scheme.Etale.forget Y ⋙ Over.forget Y)) :=
    preservesLimitsOfShape_of_natIso e.symm
  exact preservesLimitsOfShape_of_reflects_of_preserves (sec5k_b_post j)
    (Scheme.Etale.forget Y ⋙ Over.forget Y)

private theorem sec5k_b_post_cover {U Y : Scheme.{0}} (j : U ⟶ Y) [Etale j] :
    CoverPreserving U.smallEtaleTopology Y.smallEtaleTopology (sec5k_b_post j) := ⟨by
  intro W R hR
  rw [sec5k_b_mem_small_iff] at hR ⊢
  intro x
  obtain ⟨Y', g, y, hg, hy⟩ := hR x
  exact ⟨_, (sec5k_b_post j).map g, y, Sieve.image_mem_functorPushforward _ _ hg, hy⟩⟩

private theorem sec5k_b_post_continuous {U Y : Scheme.{0}} (j : U ⟶ Y) [Etale j] :
    (sec5k_b_post j).IsContinuous U.smallEtaleTopology Y.smallEtaleTopology := by
  have := sec5k_b_post_preserves j
  have : Functor.PreservesOneHypercovers.{1} (sec5k_b_post j) U.smallEtaleTopology
      Y.smallEtaleTopology :=
    Functor.PreservesOneHypercovers.of_coverPreserving (sec5k_b_post_cover j)
  infer_instance

private theorem sec5k_b_affine_sheaf {U Y : Scheme.{0}} (j : U ⟶ Y) [Etale j]
    (G : Sheaf Y.smallEtaleTopology (Type 1)) :
    Presieve.IsSheaf (Scheme.AffineEtale.topology U)
      ((Scheme.AffineEtale.Spec U ⋙ sec5k_b_post j).op ⋙ G.obj) := by
  have := sec5k_b_post_continuous j
  have : (Scheme.AffineEtale.Spec U ⋙ sec5k_b_post j).IsContinuous
      (Scheme.AffineEtale.topology U) Y.smallEtaleTopology :=
    Functor.isContinuous_comp _ _ _ U.smallEtaleTopology _
  exact Functor.op_comp_isSheaf_of_types _ _ _ G

end

section

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- The arrows of a sieve on `(U, T, V)` that keep `U, T` fixed, as a sieve on `V`. -/
private def sec5k_b_pb (P : SiteTriple f) (R : Sieve P) : Sieve P.V :=
  Sieve.functorPullback (fibreIncl P) (X := P.V) R

private theorem sec5k_b_pb_pullback {P Q : SiteTriple f} (a : Q ⟶ P) (R : Sieve P)
    (hR : sec5k_b_pb P R ∈ Scheme.AffineEtale.topology (fibreSpec P.R) P.V) :
    sec5k_b_pb Q (R.pullback a) ∈ Scheme.AffineEtale.topology (fibreSpec Q.R) Q.V := by
  rw [sec5k_b_mem_affine_iff] at hR ⊢
  intro x'
  obtain ⟨W, v, z, hv, hz⟩ := hR ((Scheme.Spec.map a.k) x')
  obtain ⟨W', u, k', t, h1, h2, h3⟩ := sec5k_b_baseChange
    (Spec.map (CommRingCat.ofHom (fibreHom a.φ))) P.V Q.V a.k a.k_comm W v x' z hz
  refine ⟨W', u, t, ?_, h3⟩
  let b : (fibreIncl Q).obj W' ⟶ (fibreIncl P).obj W := ⟨a.φ, a.chart_comm, a.ρ, a.adm, k', h1⟩
  have hb : (fibreIncl Q).map u ≫ a = b ≫ (fibreIncl P).map v := SiteTriple.Hom.ext rfl rfl h2
  change R.arrows ((fibreIncl Q).map u ≫ a)
  rw [hb]
  exact R.downward_closed hv b

/-- The topology on `𝒯_X` whose covering sieves contain an étale covering of `V` keeping `U, T`
fixed. -/
private def sec5k_b_top (f : X ⟶ Spec (CommRingCat.of S)) :
    GrothendieckTopology (SiteTriple f) where
  sieves P := {R | sec5k_b_pb P R ∈ Scheme.AffineEtale.topology (fibreSpec P.R) P.V}
  top_mem' P := by
    have h : sec5k_b_pb P ⊤ = ⊤ := Sieve.functorPullback_top _ _
    change sec5k_b_pb P ⊤ ∈ Scheme.AffineEtale.topology (fibreSpec P.R) P.V
    rw [h]
    exact GrothendieckTopology.top_mem _ _
  pullback_stable' P Q R a hR := sec5k_b_pb_pullback a R hR
  transitive' P Sp hS R hR := by
    refine GrothendieckTopology.transitive (Scheme.AffineEtale.topology (fibreSpec P.R))
      (show sec5k_b_pb P Sp ∈ Scheme.AffineEtale.topology (fibreSpec P.R) P.V from hS)
      (sec5k_b_pb P R) fun W v hv ↦ ?_
    have h : sec5k_b_pb ((fibreIncl P).obj W) (R.pullback ((fibreIncl P).map v)) ∈
        Scheme.AffineEtale.topology (fibreSpec P.R) W := hR hv
    refine GrothendieckTopology.superset_covering
      (Scheme.AffineEtale.topology (fibreSpec P.R)) ?_ h
    intro W'' w hw
    change R.arrows ((fibreIncl P).map (w ≫ v))
    rw [Functor.map_comp]
    exact hw

private theorem sec5k_b_mem_top (P : SiteTriple f) (R : Sieve P) :
    R ∈ sec5k_b_top f P ↔
      sec5k_b_pb P R ∈ Scheme.AffineEtale.topology (fibreSpec P.R) P.V := Iff.rfl

/-- The sieve on `(U, T, V)` generated by a sieve on `V`. -/
private def sec5k_b_gen (P : SiteTriple f) (Sv : Sieve P.V) : Sieve P :=
  Sieve.functorPushforward (fibreIncl P) Sv

private theorem sec5k_b_pushforward_pb_le (P : SiteTriple f) (R : Sieve P) :
    sec5k_b_gen P (sec5k_b_pb P R) ≤ R := by
  rintro Y g ⟨W, u, k, hu, rfl⟩
  exact R.downward_closed hu k

private theorem sec5k_b_siteTopology_eq : siteTopology f = sec5k_b_top f := by
  refine le_antisymm (sInf_le ?_) ?_
  · intro P Sv hSv
    change sec5k_b_pb P (Sv.functorPushforward (fibreIncl P)) ∈
      Scheme.AffineEtale.topology (fibreSpec P.R) P.V
    refine GrothendieckTopology.superset_covering
      (Scheme.AffineEtale.topology (fibreSpec P.R)) ?_ hSv
    intro W u hu
    exact Sieve.image_mem_functorPushforward _ _ hu
  · intro P R hR
    rw [siteTopology, GrothendieckTopology.mem_sInf]
    intro J hJ
    exact GrothendieckTopology.superset_covering _ (sec5k_b_pushforward_pb_le P R)
      (hJ P _ hR)

end

/-! ### Lemma 5.7.2: the projection to the special fibre -/

section Projection

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Lemma A.5.7.2, p. 545. The square defining `U₀ → X₀` commutes over `Spec S`. -/
theorem SiteTriple.toSpecial_comm (P : SiteTriple f) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal P.R))) ≫ P.chart) ≫ f =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap (hIdeal P.R) (algebraMap S P.R)
        (hIdeal_one_le_comap P.R))) ≫ EtaleSite.base 0 := by
  rw [Category.assoc, P.over, EtaleSite.base, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2

/-- Paper: Complete Lemma A.5.7.2, p. 545. The special fibre `U₀ → X₀` of the chart of an object. -/
@[expose] def SiteTriple.toSpecial (P : SiteTriple f) : fibreSpec P.R ⟶ EtaleSite.thickening f 0 :=
  pullback.lift _ _ P.toSpecial_comm

/-- Paper: Complete Lemma A.5.7.2, p. 545. `U₀ → X₀` is étale (base change of `U → X` along `X₀ → X`). -/
theorem SiteTriple.etale_toSpecial (P : SiteTriple f) : Etale P.toSpecial :=
  sec5k_a_etale_lift f (EtaleSite.base 0) P.chart _ _ _ P.over P.toSpecial_comm
    (isPullback_SpecMap_of_isPushout _ _ _ _ (sec5k_a_isPushout P.R)) P.etale

/-- Paper: Complete Lemma A.5.7.2, p. 545. `U₀ → X₀` is natural for maps of charts over `X`. -/
theorem SiteTriple.toSpecial_naturality {P Q : SiteTriple f} (a : P ⟶ Q) :
    Spec.map (CommRingCat.ofHom (fibreHom a.φ)) ≫ Q.toSpecial = P.toSpecial := by
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
    rw [← a.chart_comm, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 3
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun x ↦ ?_
    simp only [RingHom.comp_apply, fibreHom, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.commutes]

/-- Paper: Complete Lemma A.5.7.2, p. 545. The composite `V → U₀ → X₀` is étale. -/
theorem SiteTriple.etale_projHom (P : SiteTriple f) :
    Etale (((Scheme.AffineEtale.Spec _).obj P.V).hom ≫ P.toSpecial) := by
  have := P.etale_toSpecial
  infer_instance

/-- Paper: Complete Lemma A.5.7.2, p. 545. Arrows of `𝒯_X` project to arrows over `X₀`. -/
theorem SiteTriple.proj_condition {P Q : SiteTriple f} (a : P ⟶ Q) :
    Scheme.Spec.map a.k ≫ (((Scheme.AffineEtale.Spec _).obj Q.V).hom ≫ Q.toSpecial) =
      ((Scheme.AffineEtale.Spec _).obj P.V).hom ≫ P.toSpecial :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q.toSpecial) a.k_comm).trans
    ((Category.assoc _ _ _).trans
      (congrArg (P.V.hom ≫ ·) (SiteTriple.toSpecial_naturality a))))

/-- Paper: Complete Lemma A.5.7.2, p. 545. The projection object `V → U₀ → X₀` of `(X₀)_ét`. -/
@[expose] def SiteTriple.projObj (P : SiteTriple f) : (EtaleSite.thickening f 0).Etale :=
  @Scheme.Etale.mk _ _ (((Scheme.AffineEtale.Spec _).obj P.V).hom ≫ P.toSpecial) P.etale_projHom

/-- Paper: Complete Lemma A.5.7.2, p. 545. The projection of an arrow. -/
@[expose] def SiteTriple.projMap {P Q : SiteTriple f} (a : P ⟶ Q) : P.projObj ⟶ Q.projObj :=
  MorphismProperty.Over.homMk (Scheme.Spec.map a.k) (SiteTriple.proj_condition a) trivial

/-- Paper: Complete Lemma A.5.7.2, p. 545. The projection preserves identities and composites. -/
theorem SiteTriple.projMap_id_comp :
    (∀ P : SiteTriple f, SiteTriple.projMap (𝟙 P) = 𝟙 P.projObj) ∧
      ∀ {P Q Q' : SiteTriple f} (a : P ⟶ Q) (b : Q ⟶ Q'),
        SiteTriple.projMap (a ≫ b) = SiteTriple.projMap a ≫ SiteTriple.projMap b := by
  refine ⟨fun P ↦ ?_, fun a b ↦ ?_⟩
  · apply MorphismProperty.Over.Hom.ext
    exact Scheme.Spec.map_id _
  · apply MorphismProperty.Over.Hom.ext
    exact Scheme.Spec.map_comp _ _

variable (f) in
/-- Paper: Complete Lemma A.5.7.2, p. 545, display (A.5.7.2). The projection `(U, T, V) ↦ (V → U₀ → X₀)` from
`𝒯_X` to the small étale site of `X₀`. -/
@[expose] def siteProj : SiteTriple f ⥤ (EtaleSite.thickening f 0).Etale where
  obj P := P.projObj
  map a := SiteTriple.projMap a
  map_id P := SiteTriple.projMap_id_comp.1 P
  map_comp a b := SiteTriple.projMap_id_comp.2 a b

/-- Paper: Complete Lemma A.5.7.2, p. 545, `lem:i46-global-site-projection`, first assertion, TeX lines
4548–4564, for `X` smooth over `S`. The coverings of Definition 5.7.1 form a basis for the topology
`siteTopology`: a sieve
on `(U, T, V)` covers if and only if it contains the image of an étale covering sieve of `V`
(keeping `U, T` fixed). (Along an arrow such a cover pulls back to `(U', T', V' ×_V Vᵢ)`, and
composite coverings are again of this form.) -/
theorem siteTopology_mem_iff (_hf : Smooth f) (P : SiteTriple f) (R : Sieve P) :
    R ∈ siteTopology f P ↔ ∃ Sv ∈ Scheme.AffineEtale.topology (fibreSpec P.R) P.V,
      Sv.functorPushforward (fibreIncl P) ≤ R := by
  rw [sec5k_b_siteTopology_eq, sec5k_b_mem_top]
  constructor
  · intro hR
    exact ⟨sec5k_b_pb P R, hR, sec5k_b_pushforward_pb_le P R⟩
  · rintro ⟨Sv, hSv, hle⟩
    refine GrothendieckTopology.superset_covering _ ?_ hSv
    intro W u hu
    exact hle _ (Sieve.image_mem_functorPushforward _ _ hu)

/-- Paper: Complete Lemma A.5.7.2, p. 545, proof. The projection is continuous: precomposition with it sends
sheaves on `(X₀)_ét` to sheaves on `𝒯_X` (the inverse image `π_X⁻¹ G` has value `G(V)`).
Generality: stated for every `S`-scheme (helper). -/
theorem siteProj_isContinuous :
    (siteProj f).IsContinuous (siteTopology f) (EtaleSite.thickening f 0).smallEtaleTopology := by
  refine ⟨fun G ↦ ?_⟩
  have hA : ∀ Q' : SiteTriple f, Presieve.IsSheaf (Scheme.AffineEtale.topology (fibreSpec Q'.R))
      ((fibreIncl Q').op ⋙ (siteProj f).op ⋙ G.obj) := fun Q' ↦ by
    have := Q'.etale_toSpecial
    exact sec5k_b_affine_sheaf Q'.toSpecial G
  intro Q R hR
  rw [sec5k_b_siteTopology_eq, sec5k_b_mem_top] at hR
  refine Presieve.isSheafFor_subsieve_aux _
    (show ((sec5k_b_gen Q (sec5k_b_pb Q R) : Sieve Q) : Presieve Q) ≤ R from
      sec5k_b_pushforward_pb_le Q R) ?_ ?_
  · intro x hx
    let xv : Presieve.FamilyOfElements ((fibreIncl Q).op ⋙ (siteProj f).op ⋙ G.obj)
        (sec5k_b_pb Q R).arrows :=
      fun W u hu ↦ x ((fibreIncl Q).map u) (Sieve.image_mem_functorPushforward _ _ hu)
    have hxv : xv.Compatible := by
      intro W₁ W₂ Z g₁ g₂ u₁ u₂ h₁ h₂ e
      exact hx ((fibreIncl Q).map g₁) ((fibreIncl Q).map g₂) _ _
        (((fibreIncl Q).map_comp g₁ u₁).symm.trans
          ((congrArg (fun q ↦ (fibreIncl Q).map q) e).trans ((fibreIncl Q).map_comp g₂ u₂)))
    obtain ⟨t, ht, huniq⟩ := hA Q _ hR xv hxv
    refine ⟨t, ?_, ?_⟩
    · intro Y g hg
      obtain ⟨W, u, k, hu, rfl⟩ := hg
      have h1 := (Presieve.compatible_iff_sieveCompatible x).1 hx ((fibreIncl Q).map u) k
        (Sieve.image_mem_functorPushforward _ _ hu)
      refine Eq.trans ?_ h1.symm
      refine Eq.trans ?_
        (congrArg (fun y ↦ ((siteProj f).op ⋙ G.obj).map k.op y) (ht u hu))
      exact (congrArg (fun m ↦ (ConcreteCategory.hom m) t)
        (((siteProj f).op ⋙ G.obj).map_comp ((fibreIncl Q).map u).op k.op)).trans
        (CategoryTheory.comp_apply _ _ _)
    · intro t' ht'
      exact huniq t' fun W u hu ↦ ht' ((fibreIncl Q).map u) _
  · intro Q' a _ x s₁ s₂ h₁ h₂
    have hcov : sec5k_b_pb Q' ((sec5k_b_gen Q (sec5k_b_pb Q R)).pullback a) ∈
        Scheme.AffineEtale.topology (fibreSpec Q'.R) Q'.V := by
      refine sec5k_b_pb_pullback a _ ?_
      refine GrothendieckTopology.superset_covering
        (Scheme.AffineEtale.topology (fibreSpec Q.R)) ?_ hR
      intro W u hu
      exact Sieve.image_mem_functorPushforward _ _ hu
    exact (hA Q' _ hcov).isSeparatedFor
      (fun W u hu ↦ x ((fibreIncl Q').map u) hu) s₁ s₂
      (fun W u hu ↦ h₁ ((fibreIncl Q').map u) hu) (fun W u hu ↦ h₂ ((fibreIncl Q').map u) hu)

/-! Helpers for `siteProj_isCocontinuous`: generators cover, and covers of `V → X₀` restrict to
covers over `U₀`. -/

section Sec5kC

private theorem sec5k_c_generator (P : SiteTriple f) (Sv : Sieve P.V)
    (hSv : Sv ∈ Scheme.AffineEtale.topology (fibreSpec P.R) P.V) :
    Sv.functorPushforward (fibreIncl P) ∈ siteTopology f P := by
  exact (GrothendieckTopology.mem_sInf _ _).2 fun J hJ ↦ hJ P Sv hSv

private theorem sec5k_c_mem_small {Y : Scheme.{0}} (W : Y.Etale) (R : Sieve W) :
    R ∈ Y.smallEtaleTopology W ↔
      ∀ x : W.left, ∃ (Z : Y.Etale) (g : Z ⟶ W) (z : Z.left),
        R g ∧ Etale g.left ∧ g.left z = x := by
  have : MorphismProperty.IsStableUnderComposition @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have e : Y.smallEtaleTopology = Y.smallEtalePretopology.toGrothendieck :=
    Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology Y le_rfl
  exact (iff_of_eq (congrArg (fun J : GrothendieckTopology Y.Etale ↦ R ∈ J W) e)).trans
    (Scheme.mem_toGrothendieck_smallPretopology W R)

private def sec5k_c_post (P : SiteTriple f) :
    (fibreSpec P.R).Etale ⥤ (EtaleSite.thickening f 0).Etale :=
  letI : MorphismProperty.IsStableUnderComposition @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  MorphismProperty.Over.map ⊤ P.etale_toSpecial

private theorem sec5k_c_post_cover (P : SiteTriple f)
    (Sx : Sieve ((sec5k_c_post P).obj ((Scheme.AffineEtale.Spec _).obj P.V)))
    (hSx : Sx ∈ (EtaleSite.thickening f 0).smallEtaleTopology _) :
    Sx.functorPullback (sec5k_c_post P) ∈
      (fibreSpec P.R).smallEtaleTopology ((Scheme.AffineEtale.Spec _).obj P.V) := by
  rw [sec5k_c_mem_small] at hSx ⊢
  intro x
  obtain ⟨Z, g, z, hg, hge, hz⟩ := hSx x
  let gl : Z.left ⟶ ((Scheme.AffineEtale.Spec (fibreSpec P.R)).obj P.V).left := g.left
  have h1 : Etale gl := hge
  have h2 : Etale ((Scheme.AffineEtale.Spec (fibreSpec P.R)).obj P.V).hom :=
    ((Scheme.AffineEtale.Spec (fibreSpec P.R)).obj P.V).prop
  have h3 : Etale (gl ≫ ((Scheme.AffineEtale.Spec (fibreSpec P.R)).obj P.V).hom) := inferInstance
  let Z' : (fibreSpec P.R).Etale :=
    Scheme.Etale.mk (gl ≫ ((Scheme.AffineEtale.Spec (fibreSpec P.R)).obj P.V).hom)
  let g' : Z' ⟶ (Scheme.AffineEtale.Spec _).obj P.V :=
    MorphismProperty.Over.homMk gl rfl trivial
  have hw : g.left ≫ (((Scheme.AffineEtale.Spec _).obj P.V).hom ≫ P.toSpecial) = Z.hom :=
    CategoryTheory.Over.w g.hom
  let e : (sec5k_c_post P).obj Z' ⟶ Z :=
    MorphismProperty.Over.homMk (𝟙 _)
      ((Category.id_comp _).trans (hw.symm.trans (Category.assoc _ _ _).symm)) trivial
  have he : (sec5k_c_post P).map g' = e ≫ g := by
    exact MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
  refine ⟨Z', g', z, ?_, hge, hz⟩
  show Sx.arrows ((sec5k_c_post P).map g')
  rw [he]
  exact Sx.downward_closed hg e

end Sec5kC

/-- Paper: Complete Lemma A.5.7.2, p. 545, proof ("it commutes with sheafification because the covering families
used to compute associated sheaves keep `U, T` fixed"). The projection is cocontinuous (cover
lifting), so the direct image is the sheaf right Kan extension. Generality: stated for every
`S`-scheme (helper). -/
theorem siteProj_isCocontinuous :
    (siteProj f).IsCocontinuous (siteTopology f) (EtaleSite.thickening f 0).smallEtaleTopology := by
  constructor
  intro P Sx hSx
  have hT := sec5k_c_post_cover P Sx hSx
  have hV := (Scheme.AffineEtale.Spec (fibreSpec P.R)).cover_lift
    (Scheme.AffineEtale.topology (fibreSpec P.R)) (fibreSpec P.R).smallEtaleTopology hT
  refine (siteTopology f).superset_covering ?_ (sec5k_c_generator P _ hV)
  rintro Q a ⟨W, u, b, hu, rfl⟩
  have hu' : Sx.arrows ((siteProj f).map ((fibreIncl P).map u)) := hu
  have e : (siteProj f).map (b ≫ (fibreIncl P).map u) =
      (siteProj f).map b ≫ (siteProj f).map ((fibreIncl P).map u) := (siteProj f).map_comp _ _
  exact Eq.mpr (congrArg (fun a ↦ Sx.arrows a) e) (Sx.downward_closed hu' _)

/-- Paper: Complete Lemma A.5.7.2, p. 545. Sheaves of modules on `𝒯_X` admit sheafification. -/
theorem siteTopology_hasSheafify : HasSheafify (siteTopology f) (ModuleCat.{1} SU) := by
  infer_instance

/-- Paper: Complete Lemma A.5.7.2, p. 545. Abelian sheaves of modules on `𝒯_X` form a Grothendieck abelian
category, so they have enough injectives (used for all derived functors on `𝒯_X`). -/
theorem siteTopology_isGrothendieckAbelian :
    IsGrothendieckAbelian.{1} (Sheaf (siteTopology f) (ModuleCat.{1} SU)) := {}

/-- Paper: Complete Lemma A.5.7.2, p. 545. Sheaves of modules on `(X₀)_ét` in the universe of `𝒯_X` form a
Grothendieck abelian category. -/
theorem specialTopology_isGrothendieckAbelian :
    IsGrothendieckAbelian.{1}
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} SU)) := {}

/-- Paper: Complete Lemma A.5.7.2, p. 545. The right Kan extensions defining the direct image exist. -/
theorem siteProj_hasRan (F : (SiteTriple f)ᵒᵖ ⥤ ModuleCat.{1} SU) :
    (siteProj f).op.HasPointwiseRightKanExtension F := by
  have : HasLimitsOfSize.{0, 1} (ModuleCat.{1} SU) := hasLimitsOfSizeShrink.{0, 1, 1, 1} _
  infer_instance

variable (f) in
/-- Paper: Complete Lemma A.5.7.2, p. 545, display (A.5.7.2). The inverse image `π_X⁻¹`,
`G ↦ ((U, T, V) ↦ G(V))`. -/
@[expose] def projInverse :
    Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} SU) ⥤
      Sheaf (siteTopology f) (ModuleCat.{1} SU) :=
  letI := siteProj_isContinuous (f := f)
  (siteProj f).sheafPushforwardContinuous (ModuleCat.{1} SU) (siteTopology f)
    (EtaleSite.thickening f 0).smallEtaleTopology

variable (f) in
/-- Paper: Complete Lemma A.5.7.2, p. 545, display (A.5.7.2). The direct image `π_{X,*}`, the sheaf right Kan
extension along the projection. -/
@[expose] def projDirect :
    Sheaf (siteTopology f) (ModuleCat.{1} SU) ⥤
      Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} SU) :=
  letI := siteProj_isCocontinuous (f := f)
  letI := siteProj_hasRan (f := f)
  (siteProj f).sheafPushforwardCocontinuous (ModuleCat.{1} SU) (siteTopology f)
    (EtaleSite.thickening f 0).smallEtaleTopology

/-- Paper: Complete Lemma A.5.7.2, p. 545. The inverse image has value `G(V)` at `(U, T, V)`. -/
theorem projInverse_obj_val
    (G : Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} SU)) (P : SiteTriple f) :
    ((projInverse f).obj G).obj.obj (op P) = G.obj.obj (op P.projObj) :=
  rfl

variable (f) in
/-- Paper: Complete Lemma A.5.7.2, p. 545, display (A.5.7.2), module-level helper. The adjunction
`π_X⁻¹ ⊣ π_{X,*}` on sheaves of `SU`-modules (for the continuous and cocontinuous projection), used
for the derived direct images. The topos assertion of Lemma 5.7.2 (on sheaves of sets) is
`topoi`. -/
@[expose] def projAdjunction : projInverse f ⊣ projDirect f :=
  letI := siteProj_isContinuous (f := f)
  letI := siteProj_isCocontinuous (f := f)
  letI := siteProj_hasRan (f := f)
  (siteProj f).sheafAdjunctionCocontinuous (ModuleCat.{1} SU) (siteTopology f)
    (EtaleSite.thickening f 0).smallEtaleTopology

/-- Paper: Complete Lemma A.5.7.2, p. 545, proof ("This rule preserves finite limits"), module-level helper.
The inverse image `π_X⁻¹` on sheaves of `SU`-modules preserves finite limits. (This is not the
topos assertion: the terminal module sheaf is also initial. See `topoi`.) -/
theorem projInverse_preservesFiniteLimits : PreservesFiniteLimits (projInverse f) := by
  have := siteProj_isContinuous (f := f)
  constructor
  intro K _ _
  have : PreservesLimitsOfShape K
      (projInverse f ⋙ sheafToPresheaf (siteTopology f) (ModuleCat.{1} SU)) :=
    preservesLimitsOfShape_of_natIso
      ((siteProj f).sheafPushforwardContinuousCompSheafToPresheafIso (ModuleCat.{1} SU)
        (siteTopology f) (EtaleSite.thickening f 0).smallEtaleTopology).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves (projInverse f)
    (sheafToPresheaf (siteTopology f) (ModuleCat.{1} SU))

/-- Paper: Complete Lemma A.5.7.2, p. 545. The direct image is additive (it is a right adjoint). -/
theorem projDirect_additive : (projDirect f).Additive := by
  have : (projDirect f).IsRightAdjoint := (projAdjunction f).isRightAdjoint
  have : PreservesLimitsOfSize.{0, 0} (projDirect f) :=
    (projAdjunction f).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

/-- Paper: Complete Lemma A.5.7.2, p. 545, `lem:i46-global-site-projection`, second assertion, display (A.5.7.2),
TeX lines 4551–4564. For `X` smooth over `S`, projection to `V` gives a morphism of topoi
`π_X : Sh(𝒯_X) → Sh((X₀)_ét)` on sheaves of sets: the inverse image `π_X⁻¹` (precomposition with
the projection) preserves finite limits and has a right adjoint `π_{X,*}`. -/
theorem topoi (_hf : Smooth f) :
    letI := siteProj_isContinuous (f := f)
    let J := siteTopology f
    let K := (EtaleSite.thickening f 0).smallEtaleTopology
    let P := (siteProj f).sheafPushforwardContinuous (Type 1) J K
    PreservesFiniteLimits P ∧
      ∃ G : Sheaf J (Type 1) ⥤ Sheaf K (Type 1), Nonempty (P ⊣ G) := by
  have := siteProj_isContinuous (f := f)
  have := siteProj_isCocontinuous (f := f)
  intro J K P
  have hRan : ∀ F : (SiteTriple f)ᵒᵖ ⥤ Type 1, (siteProj f).op.HasPointwiseRightKanExtension F :=
    fun F ↦ inferInstance
  refine ⟨⟨fun L _ _ ↦ ?_⟩, (siteProj f).sheafPushforwardCocontinuous (Type 1) J K,
    ⟨(siteProj f).sheafAdjunctionCocontinuous (Type 1) J K⟩⟩
  have : PreservesLimitsOfShape L (P ⋙ sheafToPresheaf J (Type 1)) :=
    preservesLimitsOfShape_of_natIso
      ((siteProj f).sheafPushforwardContinuousCompSheafToPresheafIso (Type 1) J K).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves P (sheafToPresheaf J (Type 1))

end Projection

/-! Helpers for `bIdeal_empty_witness`: the augmentation to `ℚ` and the class of `1`. -/

section Sec5kEmptyWitness

variable {A : Type} [CommRing A] [Algebra S A]

private theorem sec5k_e_exists_base :
    ∃ U₀ : SitePresentation S S, U₀.arity = 0 ∧ U₀.ε = AlgHom.id S S := by
  obtain ⟨V, hε, ha, hreg⟩ := Presentation.empty_witness
  exact ⟨V.toSite hreg, ha, hε⟩

/-- The augmentation followed by `q ↦ 1` and `ℤ → ℚ`. -/
private def sec5k_e_aug (U : SitePresentation A S) : A →+* ℚ :=
  ((Int.castRingHom ℚ).comp (Polynomial.evalRingHom (1 : ℤ))).comp U.ε.toRingHom

private theorem sec5k_e_aug_apply (U : SitePresentation A S) (x : A) :
    sec5k_e_aug U x = (((U.ε x).eval 1 : ℤ) : ℚ) := rfl

private theorem sec5k_e_aug_algebraMap (U : SitePresentation A S) (s : S) :
    sec5k_e_aug U (algebraMap S A s) = ((s.eval 1 : ℤ) : ℚ) := by
  rw [sec5k_e_aug_apply, U.ε.commutes s, Algebra.algebraMap_self_apply]

private theorem sec5k_e_aug_denoms (U : SitePresentation A S) :
    ∀ y : scalarDenoms A, IsUnit (sec5k_e_aug U y) := by
  rintro ⟨y, hy⟩
  refine Submonoid.closure_induction (motive := fun y _ ↦ IsUnit (sec5k_e_aug U y)) ?_ ?_ ?_ hy
  · rintro _ ⟨n, rfl⟩
    rw [sec5k_e_aug_algebraMap, qInt_eval_one, Int.cast_natCast]
    exact IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  · rw [map_one]; exact isUnit_one
  · intro x y _ _ hx hy
    rw [map_mul]; exact hx.mul hy

/-- The extension of `sec5k_e_aug` to the scalar localization. -/
private def sec5k_e_chi (U : SitePresentation A S) : Localization (scalarDenoms A) →+* ℚ :=
  IsLocalization.lift (M := scalarDenoms A) (sec5k_e_aug_denoms U)

private theorem sec5k_e_chi_algebraMap (U : SitePresentation A S) (x : A) :
    sec5k_e_chi U (algebraMap A _ x) = sec5k_e_aug U x :=
  IsLocalization.lift_eq _ x

private theorem sec5k_e_chi_smul (U : SitePresentation A S) (c : A)
    (y : Localization (scalarDenoms A)) : sec5k_e_chi U (c • y) = sec5k_e_aug U c * sec5k_e_chi U y := by
  rw [Algebra.smul_def, map_mul, sec5k_e_chi_algebraMap]

private theorem sec5k_e_h_eval : (h.eval 1 : ℤ) = 0 := by
  simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]

private theorem sec5k_e_chi_power (U : SitePresentation A S) {x : A} (hx : U.ε x = 0) :
    ∀ n, 0 < n → sec5k_e_chi U (U.power n x) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hrec := congrArg (sec5k_e_chi U) ((U.power_spec x).2 n hn)
    rw [map_mul, sec5k_e_chi_algebraMap, sec5k_e_aug_algebraMap, qInt_eval_one, Int.cast_natCast,
      map_sum] at hrec
    have hz : ∑ j ∈ Finset.Icc 1 n, sec5k_e_chi U (algebraMap A (Localization (scalarDenoms A))
        (algebraMap S A h ^ (j - 1) * U.lambda.lambda j x) * U.power (n - j) x) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hj
      rw [map_mul, sec5k_e_chi_algebraMap, map_mul, map_pow, sec5k_e_aug_algebraMap, sec5k_e_h_eval,
        Int.cast_zero]
      rcases Nat.lt_or_ge 1 j with h2 | h1
      · rw [zero_pow (by omega), zero_mul, zero_mul]
      · obtain rfl : j = 1 := by omega
        rw [U.lambda.lambda_one, sec5k_e_aug_apply, hx, Polynomial.eval_zero, Int.cast_zero,
          mul_zero, zero_mul]
    rw [hz] at hrec
    exact (mul_eq_zero.mp hrec).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

private theorem sec5k_e_equation_ker (U : SitePresentation A S) (i : Fin U.arity) :
    U.ε (U.equation i) = 0 := by
  have hm : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
    U.generates ▸ Ideal.subset_span ⟨i, rfl⟩
  exact RingHom.mem_ker.mp hm

private theorem sec5k_e_chi_mixed (U : SitePresentation A S) {ν : Fin U.arity → ℕ}
    (hν : 1 ≤ ∑ i, ν i) : sec5k_e_chi U (U.mixed ν) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < ν i := by
    by_contra hc
    have h0 : ∑ i, ν i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_not_pos fun hp ↦ hc ⟨i, hp⟩
    omega
  rw [SitePresentation.mixed, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (sec5k_e_chi_power U (sec5k_e_equation_ker U i) _ hi)

private theorem sec5k_e_mixed_zero (U : SitePresentation A S) : U.mixed (fun _ ↦ 0) = 1 := by
  rw [SitePresentation.mixed]
  exact Finset.prod_eq_one fun i _ ↦ (U.power_spec (U.equation i)).1

private theorem sec5k_e_chi_level (U : SitePresentation A S) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (y : U.mixedSpan) (hy : y ∈ U.level a b) :
    sec5k_e_chi U (y : Localization (scalarDenoms A)) = 0 := by
  have htail : ∀ t ∈ U.tail b, sec5k_e_chi U (t : Localization (scalarDenoms A)) = 0 := by
    intro t ht
    rw [SitePresentation.tail] at ht
    refine Submodule.span_induction (p := fun (t : U.mixedSpan) _ ↦
      sec5k_e_chi U (t : Localization (scalarDenoms A)) = 0) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨ν, hν, rfl⟩
      exact sec5k_e_chi_mixed U (hb.trans hν)
    · rw [Submodule.coe_zero, map_zero]
    · intro x y _ _ hx hy
      rw [Submodule.coe_add, map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [Submodule.coe_smul, sec5k_e_chi_smul, hx, mul_zero]
  rw [SitePresentation.level] at hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨z₁, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy₁
  obtain ⟨z₂, hz₂, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy₂
  rw [Submodule.coe_add, map_add, Submodule.coe_smul, Submodule.coe_smul, sec5k_e_chi_smul,
    sec5k_e_chi_smul, htail z₂ hz₂, mul_zero, add_zero, map_pow, sec5k_e_aug_algebraMap,
    sec5k_e_h_eval, Int.cast_zero, zero_pow (by omega), zero_mul]

private theorem sec5k_e_structureOne_ne_zero (U : SitePresentation A S) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) : structureOne U a b ≠ 0 := by
  intro h0
  have hmem : U.generator (fun _ ↦ 0) ∈ U.level a b :=
    (Submodule.Quotient.mk_eq_zero _).mp h0
  have hchi := sec5k_e_chi_level U ha hb _ hmem
  rw [show ((U.generator fun _ ↦ 0 : U.mixedSpan) : Localization (scalarDenoms A)) =
    U.mixed (fun _ ↦ 0) from rfl, sec5k_e_mixed_zero, map_one] at hchi
  exact one_ne_zero hchi

end Sec5kEmptyWitness

/-! ### Definition 5.7.3 and Lemma 5.7.4: the ordinary ideal -/

section OrdinaryIdeal

variable {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]

/-- Paper: Complete Definition A.5.7.3, p. 546, `def:i46-ordinary-ideal`, display (A.5.7.3), ADI TeX lines 4568–4575.
The ordinary ideal
`𝔟_T = (h, I)` of `A`, `I = ker(f)`. The module
`M_{T;m,N} = D_v / (hᵐ D_v + [N]_q! F^N D_v)` of (5.7.3), with the positive precision indices
`(m, N)`
of (5.2.3), is `structureModule T m N` (Definition 5.2.1, `Sec5b`). -/
@[expose] def bIdeal (T : SitePresentation A R) : Ideal A :=
  hIdeal A ⊔ RingHom.ker T.ε.toRingHom

/-! Helpers for `nilpotentSupport`: the recurrence of Definition 5.2.1 modulo `h`, and the pigeonhole
on powers of the chosen list. -/

section Sec5kNilpotent

open scoped Pointwise

private theorem sec5k_f_qInt_sub_dvd (n : ℕ) :
    algebraMap S A h ∣ algebraMap S A (qInt n) - (n : A) := by
  have hS : h ∣ qInt n - (n : S) := by
    simpa only [h, map_one, qInt_eval_one, Polynomial.C_eq_natCast] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (p := qInt n) (a := (1 : ℤ)))
  simpa only [map_sub, map_natCast] using map_dvd (algebraMap S A) hS

private theorem sec5k_f_sup_pow (I J : Ideal A) (n m : ℕ) :
    (I ⊔ J) ^ (n + m + 1) ≤ I ^ (n + 1) ⊔ J ^ (m + 1) := by
  rw [← Ideal.add_eq_sup, ← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro i hi
  by_cases hn : n + 1 ≤ i
  · exact (Ideal.mul_le_left.trans (Ideal.mul_le_left.trans
      ((Ideal.pow_le_pow_right hn).trans le_sup_left)))
  · refine (Ideal.mul_le_left.trans (Ideal.mul_le_right.trans
      ((Ideal.pow_le_pow_right ?_).trans le_sup_right)))
    omega

private theorem sec5k_f_pigeonhole {ι : Type} (g : ι → A) (U : Ideal A) (N : ℕ) (hN : 0 < N)
    (s : Finset ι) (hg : ∀ i ∈ s, g i ^ N ∈ U) :
    Ideal.span (g '' (s : Set ι)) ^ (s.card * (N - 1) + 1) ≤ U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Finset.card_empty, zero_mul,
      zero_add, pow_one]
    exact bot_le
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Finset.card_insert_of_notMem ha]
    have he : (s.card + 1) * (N - 1) + 1 = (N - 1) + s.card * (N - 1) + 1 := by ring
    rw [he]
    refine (sec5k_f_sup_pow _ _ _ _).trans
      (sup_le ?_ (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))
    rw [Nat.sub_add_cancel hN, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    exact hg a (Finset.mem_insert_self a s)

private theorem sec5k_f_alg {L : Type} [CommRing L] (q n η c x Pk Pn Z C : L)
    (hq : q - n = η * c) (hrec : q * Pn = x * Pk + η * Z) :
    x * (Pk * C) - n * (Pn * C) = η * (c * (Pn * C) - Z * C) := by
  linear_combination (-C) * hrec + (Pn * C) * hq

private theorem sec5k_f_level_def (T : SitePresentation A R) (a b : ℕ) :
    T.level a b = (algebraMap S A h ^ a) • (⊤ : Submodule A T.mixedSpan) ⊔
      (algebraMap S A (d b)) • T.tail b :=
  rfl

private theorem sec5k_f_mixed_update (T : SitePresentation A R) (μ : Fin T.arity → ℕ)
    (i : Fin T.arity) (k : ℕ) :
    T.mixed (Function.update μ i k) = T.power k (T.equation i) *
      ∏ j ∈ Finset.univ.erase i, T.power (μ j) (T.equation j) := by
  refine (Finset.mul_prod_erase Finset.univ
    (fun j ↦ T.power (Function.update μ i k j) (T.equation j)) (Finset.mem_univ i)).symm.trans ?_
  rw [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem sec5k_f_step_loc (T : SitePresentation A R) (μ : Fin T.arity → ℕ)
    (i : Fin T.arity) (k : ℕ) :
    ∃ w ∈ T.mixedSpan, algebraMap A (Localization (scalarDenoms A)) (T.equation i) *
        T.mixed (Function.update μ i k) -
      algebraMap A (Localization (scalarDenoms A)) ((k + 1 : ℕ) : A) *
        T.mixed (Function.update μ i (k + 1)) =
      algebraMap A (Localization (scalarDenoms A)) (algebraMap S A h) * w := by
  obtain ⟨c, hc⟩ := sec5k_f_qInt_sub_dvd (A := A) (k + 1)
  have hrec := (T.power_spec (T.equation i)).2 (k + 1) (Nat.succ_pos k)
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.succ_le_succ (Nat.zero_le k)),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hrec
  simp only [Nat.sub_self, pow_zero, one_mul, T.lambda.lambda_one, Nat.add_sub_cancel] at hrec
  have hZ : ∑ j ∈ Finset.Icc (1 + 1) (k + 1),
        algebraMap A (Localization (scalarDenoms A))
          ((algebraMap S A h) ^ (j - 1) * T.lambda.lambda j (T.equation i)) *
            T.power (k + 1 - j) (T.equation i) =
      algebraMap A (Localization (scalarDenoms A)) (algebraMap S A h) *
        ∑ j ∈ Finset.Icc (1 + 1) (k + 1),
          algebraMap A (Localization (scalarDenoms A))
            ((algebraMap S A h) ^ (j - 2) * T.lambda.lambda j (T.equation i)) *
              T.power (k + 1 - j) (T.equation i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : j - 1 = (j - 2) + 1 := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    rw [hj2, pow_succ', mul_assoc, map_mul, mul_assoc]
  have hq : algebraMap A (Localization (scalarDenoms A)) (algebraMap S A (qInt (k + 1))) -
      algebraMap A (Localization (scalarDenoms A)) ((k + 1 : ℕ) : A) =
      algebraMap A (Localization (scalarDenoms A)) (algebraMap S A h) *
        algebraMap A (Localization (scalarDenoms A)) c := by
    rw [← map_sub, hc, map_mul]
  refine ⟨algebraMap A (Localization (scalarDenoms A)) c * T.mixed (Function.update μ i (k + 1)) -
    ∑ j ∈ Finset.Icc (1 + 1) (k + 1), algebraMap A (Localization (scalarDenoms A))
      ((algebraMap S A h) ^ (j - 2) * T.lambda.lambda j (T.equation i)) *
        T.mixed (Function.update μ i (k + 1 - j)), ?_, ?_⟩
  · refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun j _ ↦ ?_)
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · have hsum : ∑ j ∈ Finset.Icc (1 + 1) (k + 1), algebraMap A (Localization (scalarDenoms A))
          ((algebraMap S A h) ^ (j - 2) * T.lambda.lambda j (T.equation i)) *
            T.mixed (Function.update μ i (k + 1 - j)) =
        (∑ j ∈ Finset.Icc (1 + 1) (k + 1), algebraMap A (Localization (scalarDenoms A))
          ((algebraMap S A h) ^ (j - 2) * T.lambda.lambda j (T.equation i)) *
            T.power (k + 1 - j) (T.equation i)) *
          ∏ j ∈ Finset.univ.erase i, T.power (μ j) (T.equation j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sec5k_f_mixed_update, mul_assoc]
    rw [hsum, sec5k_f_mixed_update, sec5k_f_mixed_update]
    exact sec5k_f_alg _ _ _ _ _ _ _ _ _ hq (hrec.trans (congrArg _ hZ))

private theorem sec5k_f_mem_h_smul (T : SitePresentation A R) (y : T.mixedSpan)
    (w : Localization (scalarDenoms A)) (hw : w ∈ T.mixedSpan)
    (hy : (y : Localization (scalarDenoms A)) =
      algebraMap A (Localization (scalarDenoms A)) (algebraMap S A h) * w) :
    y ∈ (algebraMap S A h) • (⊤ : Submodule A T.mixedSpan) := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨⟨w, hw⟩, Submodule.mem_top,
    Subtype.ext ((Submodule.coe_smul _ _).trans ((Algebra.smul_def _ _).trans hy.symm))⟩

private theorem sec5k_f_step (T : SitePresentation A R) (μ : Fin T.arity → ℕ)
    (i : Fin T.arity) (k : ℕ) :
    T.equation i • T.generator (Function.update μ i k) -
      ((k + 1 : ℕ) : A) • T.generator (Function.update μ i (k + 1)) ∈
      (algebraMap S A h) • (⊤ : Submodule A T.mixedSpan) := by
  obtain ⟨w, hw, hEq⟩ := sec5k_f_step_loc T μ i k
  refine sec5k_f_mem_h_smul T _ w hw ?_
  rw [← hEq, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def,
    Algebra.smul_def]
  rfl

private theorem sec5k_f_iter (T : SitePresentation A R) (i : Fin T.arity) (k : ℕ)
    (ν : Fin T.arity → ℕ) :
    T.equation i ^ k • T.generator ν -
      (((ν i + k).descFactorial k : ℕ) : A) • T.generator (Function.update ν i (ν i + k)) ∈
      (algebraMap S A h) • (⊤ : Submodule A T.mixedSpan) := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul, Nat.add_zero, Nat.descFactorial_zero, Nat.cast_one, one_smul,
      Function.update_eq_self, sub_self]
    exact Submodule.zero_mem _
  | succ k ih =>
    have h1 := Submodule.smul_mem _ (T.equation i) ih
    have h2 := Submodule.smul_mem _ (((ν i + k).descFactorial k : ℕ) : A)
      (sec5k_f_step T ν i (ν i + k))
    have h3 := Submodule.add_mem _ h1 h2
    have key : T.equation i ^ (k + 1) • T.generator ν -
        (((ν i + (k + 1)).descFactorial (k + 1) : ℕ) : A) •
          T.generator (Function.update ν i (ν i + (k + 1))) =
        T.equation i • (T.equation i ^ k • T.generator ν -
          (((ν i + k).descFactorial k : ℕ) : A) • T.generator (Function.update ν i (ν i + k))) +
        (((ν i + k).descFactorial k : ℕ) : A) •
          (T.equation i • T.generator (Function.update ν i (ν i + k)) -
            ((ν i + k + 1 : ℕ) : A) • T.generator (Function.update ν i (ν i + k + 1))) := by
      rw [show ν i + (k + 1) = (ν i + k) + 1 from rfl, Nat.succ_descFactorial_succ, Nat.cast_mul]
      module
    rw [key]
    exact h3

private theorem sec5k_f_pow_gen (T : SitePresentation A R) (N : ℕ) (i : Fin T.arity)
    (ν : Fin T.arity → ℕ) :
    T.equation i ^ N • T.generator ν ∈ T.level 1 N := by
  rw [level_one]
  have h1 := sec5k_f_iter T i N ν
  obtain ⟨c0, hc0⟩ := Nat.factorial_dvd_descFactorial (ν i + N) N
  have h2 : (((ν i + N).descFactorial N : ℕ) : A) •
      T.generator (Function.update ν i (ν i + N)) ∈ ((N.factorial : ℕ) : A) • T.tail N := by
    rw [hc0, Nat.cast_mul, mul_smul]
    refine Submodule.smul_mem_pointwise_smul _ _ _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩))
    exact (Nat.le_add_left N (ν i)).trans ((Function.update_self i _ ν).symm.le.trans
      (Finset.single_le_sum (f := Function.update ν i (ν i + N)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)))
  rw [pow_one]
  have h3 := Submodule.add_mem
    (algebraMap S A h • (⊤ : Submodule A T.mixedSpan) ⊔ ((N.factorial : ℕ) : A) • T.tail N)
    (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
  rwa [sub_add_cancel] at h3

private theorem sec5k_f_pow_all (T : SitePresentation A R) (N : ℕ) (i : Fin T.arity)
    (z : T.mixedSpan) : T.equation i ^ N • z ∈ T.level 1 N := by
  obtain ⟨w, hw⟩ := z
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨ν, rfl⟩ := hw
    exact sec5k_f_pow_gen T N i ν
  | zero =>
    have h0 : (⟨0, Submodule.zero_mem _⟩ : T.mixedSpan) = 0 := rfl
    rw [h0, smul_zero]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    have hadd : (⟨x + y, Submodule.add_mem _ hx hy⟩ : T.mixedSpan) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hadd, smul_add]
    exact Submodule.add_mem _ ihx ihy
  | smul a x hx ih =>
    have hsmul : (⟨a • x, Submodule.smul_mem _ a hx⟩ : T.mixedSpan) = a • ⟨x, hx⟩ := rfl
    rw [hsmul, smul_comm]
    exact Submodule.smul_mem _ _ ih

private theorem sec5k_f_colon_step (T : SitePresentation A R) (N : ℕ) (u : A)
    (hu : ∀ z : T.mixedSpan, u • z ∈ T.level 1 N) (j : ℕ) (w : T.mixedSpan)
    (hw : w ∈ T.level j N) : u • w ∈ T.level (j + 1) N := by
  rw [sec5k_f_level_def, Submodule.mem_sup] at hw
  obtain ⟨a, ha, b, hb, rfl⟩ := hw
  obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
  obtain ⟨t, ht, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hb
  have hz := hu z
  rw [sec5k_f_level_def, Submodule.mem_sup] at hz
  obtain ⟨a', ha', b', hb', hab⟩ := hz
  obtain ⟨z', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha'
  obtain ⟨t', ht', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hb'
  rw [smul_add, smul_comm u (algebraMap S A h ^ j) z, ← hab, smul_add, sec5k_f_level_def]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left ?_)
    (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
  · rw [smul_smul, ← pow_add]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  · rw [smul_comm]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _ _ ht')
  · rw [smul_comm]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _ _ ht)

private theorem sec5k_f_pow_colon (T : SitePresentation A R) (N : ℕ) (U : Ideal A)
    (hU : ∀ u ∈ U, ∀ z : T.mixedSpan, u • z ∈ T.level 1 N) :
    ∀ m : ℕ, ∀ x ∈ U ^ m, ∀ z : T.mixedSpan, x • z ∈ T.level m N := by
  intro m
  induction m with
  | zero =>
    intro x _ z
    rw [sec5k_f_level_def, pow_zero, one_smul]
    exact Submodule.mem_sup_left Submodule.mem_top
  | succ m ih =>
    intro x hx z
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun r ↦ r • z ∈ T.level (m + 1) N) hx
      (fun a ha u hu ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [mul_comm, mul_smul]
      exact sec5k_f_colon_step T N u (hU u hu) m _ (ih a ha z)
    · rw [add_smul]
      exact Submodule.add_mem _ hx hy

private theorem sec5k_f_bIdeal_le (T : SitePresentation A R) (N : ℕ) (hN : 0 < N) :
    bIdeal T ^ (T.arity * (N - 1) + 1) ≤ (T.level 1 N).colon Set.univ := by
  have hh : hIdeal A ≤ (T.level 1 N).colon Set.univ := by
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.mem_colon.mpr fun z _ ↦ ?_))
    rw [sec5k_f_level_def, pow_one]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  have hI : RingHom.ker T.ε.toRingHom ^ (T.arity * (N - 1) + 1) ≤
      (T.level 1 N).colon Set.univ := by
    have hp := sec5k_f_pigeonhole T.equation ((T.level 1 N).colon Set.univ) N hN Finset.univ
      (fun i _ ↦ Submodule.mem_colon.mpr fun z _ ↦ sec5k_f_pow_all T N i z)
    rwa [Finset.coe_univ, Set.image_univ, T.generates, Finset.card_univ, Fintype.card_fin] at hp
  have hs := sec5k_f_sup_pow (hIdeal A) (RingHom.ker T.ε.toRingHom) 0 (T.arity * (N - 1))
  rw [zero_add, zero_add, pow_one] at hs
  exact hs.trans (sup_le hh hI)

end Sec5kNilpotent

/-- Paper: Complete Lemma A.5.7.4, p. 546, `lem:i46-nilpotence`, display (A.5.7.4), ADI TeX lines 4576–4587. For
positive precision indices `m, N ≥ 1` (Definition 5.2.1, (5.2.2)–(5.2.3)): if the chosen list has
`e` entries and `b = e(N − 1) + 1`, then `𝔟_T^{mb} M_{T;m,N} = 0`.

The quotient `R` is taken `S`-flat, as for every object of `𝒯_X` (`R` is étale over a smooth
`S`-scheme). The printed proof identifies `M/hM` with `D₀/(N! J^{[N]})` at the *finite* level `N`,
via the filtered specialization of Lemma 3.3.3 (p. 13) and the coefficient argument of Lemma 5.5.6
(p. 64). The Lean proof is complete: it bypasses the finite-level reduction by the colon-ideal
pigeonhole `sec5k_f_pow_colon` / `sec5k_f_bIdeal_le`. -/
theorem nilpotentSupport (T : SitePresentation A R) (_hR : Module.Flat S R) (m N : ℕ) (_hm : 0 < m)
    (_hN : 0 < N) :
    ∀ x ∈ bIdeal T ^ (m * (T.arity * (N - 1) + 1)), ∀ y : structureModule T m N, x • y = 0 := by
  intro x hx y
  obtain ⟨z, rfl⟩ := structureMk_surjective T m N y
  rw [pow_mul'] at hx
  have hmem : x • z ∈ T.level m N :=
    sec5k_f_pow_colon T N ((T.level 1 N).colon Set.univ)
      (fun u hu z ↦ Submodule.mem_colon.mp hu z (Set.mem_univ z)) m x
      (Ideal.pow_right_mono (sec5k_f_bIdeal_le T N _hN) m hx) z
  have hsm : x • structureMk T m N z = structureMk T m N (x • z) :=
    ((structureMk T m N).map_smul x z).symm
  rw [hsm]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hmem

/-- Paper: Complete Lemma A.5.7.4, p. 546, last sentence of the proof (non-vacuity). For the empty list
`𝔟_T = (h)`: for the identity presentation of `S` (empty list) the ordinary ideal is `hS`, and the
structure module at `(m, N) = (1, 1)` is nonzero (it is `S/(h) = ℤ`). -/
theorem bIdeal_empty_witness :
    ∃ T : SitePresentation S S, T.arity = 0 ∧ bIdeal T = hIdeal S ∧
      Nontrivial (structureModule T 1 1) := by
  obtain ⟨T, har, hε⟩ := sec5k_e_exists_base
  refine ⟨T, har, ?_, ⟨⟨_, _, sec5k_e_structureOne_ne_zero T le_rfl le_rfl⟩⟩⟩
  have hker : RingHom.ker T.ε.toRingHom = ⊥ := by
    rw [hε]
    exact (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  rw [bIdeal, hker, sup_bot_eq]

end OrdinaryIdeal

end Masullo.ADI.Globalization
