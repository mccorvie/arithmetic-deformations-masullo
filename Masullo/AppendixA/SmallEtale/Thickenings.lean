module

public import Masullo.AppendixA.CoordinateChange.AffineChartFunctor
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Masullo.AppendixA.SmallEtale.Thickenings_Imports

/-! Complete, Appendix A.

ADI v1, §3.5. Nilpotent thickenings and inherited coordinates on the small étale site. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-- Paper: Complete Definition A.3.5.1, p. 498. The base immersion at positive precision m+1. -/
@[expose] def base (m : ℕ) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((hIdeal S)^(m+1))))

/-- Paper: Complete Definition A.3.5.1, p. 498. X at precision m+1 is the scheme-theoretic
base change along the corresponding base immersion. Index zero gives the special fibre. -/
@[expose] def thickening {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (m : ℕ) := pullback f (base m)

/-- Paper: Complete Lemma A.3.5.2, p. 498. The closed-fibre inclusion over X is given on scalars
by the quotient S/(h^{m+1}) → S/(h). -/
theorem exists_closed {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (m : ℕ) :
    let red := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m))
    ∃! i : thickening f 0 ⟶ thickening f m,
      i ≫ pullback.fst f (base m) = pullback.fst f (base 0) ∧
      i ≫ pullback.snd f (base m) = pullback.snd f (base 0) ≫ Spec.map (CommRingCat.ofHom red) := by
  intro red
  have hb : Spec.map (CommRingCat.ofHom red) ≫ base m = base 0 := by
    rw [base, base, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  have w : pullback.fst f (base 0) ≫ f =
      (pullback.snd f (base 0) ≫ Spec.map (CommRingCat.ofHom red)) ≫ base m := by
    rw [Category.assoc, hb, pullback.condition]
  refine ⟨pullback.lift _ _ w, ⟨pullback.lift_fst _ _ w, pullback.lift_snd _ _ w⟩, ?_⟩
  rintro j ⟨h1, h2⟩
  exact pullback.hom_ext (h1.trans (pullback.lift_fst _ _ w).symm)
    (h2.trans (pullback.lift_snd _ _ w).symm)

/-- Paper: Complete Lemma A.3.5.2, p. 498. The map of the closed fibre into each thickening. -/
def closed {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (m : ℕ) := (exists_closed f m).exists.choose

section ClosedHelpers

/-- The closed-fibre map is the base change of `Spec (S/(h)) → Spec (S/(h^{m+1}))`. -/
private theorem closed_isPullback {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (m : ℕ) :
    IsPullback (pullback.snd f (base 0)) (closed f m)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
        (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m)))))
      (pullback.snd f (base m)) := by
  obtain ⟨hfst, hsnd⟩ := (exists_closed f m).exists.choose_spec
  have hb : Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m)))) ≫ base m = base 0 := by
    rw [base, base, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  refine IsPullback.of_bot ?_ hsnd.symm (IsPullback.of_hasPullback f (base m)).flip
  convert (IsPullback.of_hasPullback f (base 0)).flip using 1
  exact hfst

/-- The closed-fibre map is a closed immersion. -/
private theorem closed_isClosedImmersion {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (m : ℕ) :
    IsClosedImmersion (closed f m) := by
  have := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m))))
    (Ideal.Quotient.factor_surjective
      (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m)))
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
    (closed_isPullback f m) this

/-- The closed-fibre map is surjective on points: its ideal is nilpotent. -/
private theorem closed_surjective {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (m : ℕ) :
    Function.Surjective (closed f m).base := by
  have hs : Surjective (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m))))) := by
    refine ⟨Spec_map_base_surjective_of_ker_le_nilradical _
      (Ideal.Quotient.factor_surjective
        (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m))) fun x hx ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [CommRingCat.hom_ofHom, RingHom.mem_ker, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq_zero_iff_mem, pow_one] at hx
    rw [mem_nilradical]
    refine ⟨m + 1, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hx _
  exact (MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
    (closed_isPullback f m) hs).surj

end ClosedHelpers

/-- Paper: Complete Lemma A.3.5.2, p. 498. Base change induces an equivalence of the actual
categories of étale neighborhoods, giving lifts unique up to unique marked isomorphism. -/
theorem etale_equivalence {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (_hf : Smooth f) (m : ℕ) :
    ∃ e : (thickening f m).Etale ≌ (thickening f 0).Etale,
      ∃ p : ∀ W, (e.functor.obj W).left ⟶ W.left,
        (∀ W, IsPullback ((e.functor.obj W).hom) (p W) (closed f m) W.hom) ∧
        ∀ (V W) (u : V ⟶ W), (e.functor.map u).left ≫ p W = p V ≫ u.left := by
  have := closed_isClosedImmersion f m
  have : MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{0}) (closed f m) :=
    ⟨fun _ _ ↦ inferInstance⟩
  have : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{0})
      (closed f m) :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  have := Stacks.Etale.etalePullback_isEquivalence_of_surjective_isClosedImmersion (closed f m)
    (closed_surjective f m)
  let F : (thickening f m).Etale ⥤ (thickening f 0).Etale :=
    MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0}) ⊤ (closed f m)
  have : F.IsEquivalence := by assumption
  refine ⟨F.asEquivalence, fun W ↦ pullback.fst W.hom (closed f m), fun W ↦ ?_, fun V W u ↦ ?_⟩
  · exact (IsPullback.of_hasPullback W.hom (closed f m)).flip
  · exact pullback.lift_fst _ _ _

/-- Paper: Complete Proposition A.3.5.3, p. 498. The scheme on which the small site of an affine
chart is taken. -/
@[expose] def fibre (X : AffineChart) := Spec (CommRingCat.of (X.ring ⧸ hIdeal X.ring))

section FibreHelpers

/-- An `S`-algebra map carries the ideal `(h)` into `(h)`. -/
private theorem hIdeal_le_comap {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) :
    hIdeal X.ring ≤ (hIdeal Y.ring).comap φ.toRingHom := by
  rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  exact Ideal.subset_span rfl

end FibreHelpers

/-- Paper: Complete Proposition A.3.5.3, p. 498. The ring map of closed fibres induced by a
map of the original algebras is characterized on all residue classes. -/
theorem exists_fibreMap {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) :
    ∃! f : (X.ring ⧸ hIdeal X.ring) →+* (Y.ring ⧸ hIdeal Y.ring), ∀ x,
      f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (φ x) := by
  have hle := hIdeal_le_comap φ
  refine ⟨Ideal.quotientMap _ φ.toRingHom hle, fun x ↦ Ideal.quotientMap_mk (H := hle), ?_⟩
  intro g hg
  exact Ideal.Quotient.ringHom_ext
    (RingHom.ext fun x ↦ (hg x).trans (Ideal.quotientMap_mk (H := hle)).symm)

/-- Paper: Complete Definition A.3.5.4, p. 499. Map of special fibres for restriction. -/
def fibreMap {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) : fibre Y ⟶ fibre X :=
  Spec.map (CommRingCat.ofHom ((exists_fibreMap φ).exists.choose))

/-- Paper: Complete Proposition A.3.5.3, p. 498. Derived sections on an étale object are evaluated
on a K-injective complex representing the sheaf complex. -/
@[expose] def sections {Z : Scheme.{0}} (I : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
    (W : Z.Etale) :=
  DerivedCategory.Q.obj ((((sheafSections _ _).obj (op W)).mapHomologicalComplex (.up ℤ)).obj I)

/-- Paper: Complete Definition A.3.5.4, p. 499. The morphism of affine charts is étale and
pulls back every one of the chosen parameters. -/
@[expose] def Inherited (X Y : AffineChart) (φ : X.ring →ₐ[S] Y.ring) : Prop :=
  φ.toRingHom.Etale ∧ ∃ v : X.dim = Y.dim, ∀ i,
    φ (X.chart.map (MvPolynomial.X i)) = Y.chart.map (MvPolynomial.X (Fin.cast v i))

section EtaleQuotientHelpers
open scoped TensorProduct
open Algebra.TensorProduct

/-- Reduction of an étale ring map modulo an ideal and its extension is étale
(base change along `A → A ⧸ I`). -/
private theorem etale_quotientMap_aux {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Etale) (I : Ideal A) (J : Ideal B) (hJ : I.map f = J) (hle : I ≤ J.comap f) :
    (Ideal.quotientMap J f hle).Etale := by
  algebraize [f]
  have hJ' : I.map (algebraMap A B) = J := hJ
  let e1 := (quotIdealMapEquivQuotTensor B I).symm
  let e2 := Ideal.quotEquivOfEq hJ'
  have hb : (algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] B)).Etale :=
    RingHom.etale_algebraMap.mpr inferInstance
  have key : Ideal.quotientMap J f hle =
      (e1.toRingEquiv.trans e2).toRingHom.comp (algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] B)) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, Ideal.quotientMap_mk]
    rfl
  rw [key]
  exact RingHom.Etale.respectsIso.1 _ _ hb

end EtaleQuotientHelpers

/-- Paper: Complete Proposition A.3.5.3, p. 498. Every affine étale arrow with the inherited
parameters defines an étale object on the special fibre. -/
theorem etale_fibreMap {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) (hφ : Inherited X Y φ) :
    Etale (fibreMap φ) := by
  have hle := hIdeal_le_comap φ
  have hJ : (hIdeal X.ring).map φ.toRingHom = hIdeal Y.ring := by
    rw [hIdeal, hIdeal, Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.commutes]
  have hc : (exists_fibreMap φ).exists.choose = Ideal.quotientMap _ φ.toRingHom hle :=
    (exists_fibreMap φ).unique (exists_fibreMap φ).exists.choose_spec
      fun x ↦ Ideal.quotientMap_mk (H := hle)
  have he : Etale (Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ φ.toRingHom hle))) :=
    HasRingHomProperty.Spec_iff.mpr (etale_quotientMap_aux _ hφ.1 _ _ hJ hle)
  rw [fibreMap, hc]
  exact he

/-- Paper: Complete Proposition A.3.5.3, p. 498. A K-injective representative of the complex
on the small site has the framed affine complex as derived sections on every affine
étale neighborhood lifted over S with the inherited parameters. -/
theorem inherited_descent (X : AffineChart) :
    ∃ I : CochainComplex (Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ,
      I.IsKInjective ∧ ∀ (Y : AffineChart) (φ : X.ring →ₐ[S] Y.ring) (hφ : Inherited X Y φ),
        letI := etale_fibreMap φ hφ
        Nonempty (sections I (Scheme.Etale.mk (fibreMap φ)) ≅ Y.object) := by sorry

section AffineLineHelpers

/-- The powers of the base ideal `(h)` of `S = ℤ[q]` strictly decrease from 1 to 2. -/
private theorem hIdeal_sq_lt : (hIdeal S)^2 < (hIdeal S)^1 := by
  have hh : (Masullo.ADII.h : S) = Polynomial.X - Polynomial.C 1 := by
    rw [Masullo.ADII.h, map_one]
  have hI : hIdeal S = Ideal.span {Masullo.ADII.h} := by
    rw [hIdeal, Algebra.algebraMap_self, RingHom.id_apply]
  refine lt_of_le_of_ne (Ideal.pow_le_pow_right (by norm_num)) fun heq ↦ ?_
  have hmem : Masullo.ADII.h ∈ (hIdeal S)^2 := by
    rw [heq, pow_one, hI]
    exact Ideal.mem_span_singleton_self _
  rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hne : (Masullo.ADII.h : S) ≠ 0 := hh ▸ Polynomial.X_sub_C_ne_zero 1
  have h1 : Masullo.ADII.h * 1 = Masullo.ADII.h * (Masullo.ADII.h * c) := by
    rw [mul_one, ← mul_assoc, ← pow_two]
    exact hc
  have hu : IsUnit (Masullo.ADII.h : S) :=
    IsUnit.of_mul_eq_one c (mul_left_cancel₀ hne h1).symm
  exact Polynomial.not_isUnit_X_sub_C (1 : ℤ) (hh ▸ hu)

end AffineLineHelpers

/-- Paper: Complete Proposition A.3.5.3, p. 498. The polynomial line with the identity étale
arrow gives nonzero derived sections. The first two base thickenings are distinct. -/
theorem affine_line_witness :
    let B := MvPolynomial (Fin 1) S
    let X : AffineChart := ⟨CommAlgCat.of S B,1,Graph.identityChart 1⟩
    let φ := AlgHom.id S B
    ∃ (hφ : Inherited X X φ) (I : CochainComplex (Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ),
      letI := etale_fibreMap (X := X) (Y := X) φ hφ
      I.IsKInjective ∧ Nonempty (sections I (Scheme.Etale.mk (fibreMap (X := X) (Y := X) φ)) ≅ X.object) ∧
        ¬ IsZero X.object ∧ (hIdeal S)^2 < (hIdeal S)^1 := by
  intro B X φ
  have hφ : Inherited X X φ :=
    ⟨RingHom.Etale.of_bijective (f := φ.toRingHom) ⟨fun _ _ hxy ↦ hxy, fun y ↦ ⟨y, rfl⟩⟩,
      rfl, fun _ ↦ rfl⟩
  obtain ⟨I, hI, hs⟩ := inherited_descent X
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hnz⟩ := FramedPresentation.permutation_witness
  exact ⟨hφ, I, hI, hs X φ hφ, hnz, hIdeal_sq_lt⟩

section RestrictionHelpers

local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- The polynomial variable at a retained index augments to the chart parameter. -/
private theorem sw341_03_aug_coord {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    {g : Chart S R d} (T : FramedPresentation g) (i : Fin d) :
    T.data.ε (MvPolynomial.X (T.coord i)) = g.map (MvPolynomial.X i) := by
  have h := AlgHom.congr_fun T.extendsChart (MvPolynomial.X i)
  rwa [AlgHom.comp_apply, MvPolynomial.rename_X] at h

/-- Adjoin lifts of the auxiliary variables. The retained variables can use the corresponding target chart variables. -/
private theorem sw341_03_coordinate_lift {R R' : CommAlgCat.{0} S} [Nontrivial R']
    {d : ℕ} (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale)
    (T : FramedPresentation g) :
    ∃ (V : FramedPresentation (g.inherit u hu))
      (l : ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation u),
      ∀ i, l.vars (T.coord i) = V.coord i := by
  obtain ⟨U, -⟩ := FramedPresentation.exists_of_chart (g.inherit u hu)
  choose a ha using fun j : Fin T.vars ↦ U.data.onto (u (T.data.ε (MvPolynomial.X j)))
  obtain ⟨_, _, V, l, _, _, _, _, hfresh, _, hcoord⟩ := T.adjoin_lift U u a ha false
  let v : Fin T.vars → Fin V.vars := fun j ↦
    if hj : j ∈ Set.range T.coord then V.coord hj.choose else l.vars j
  have hv₁ (j : Fin T.vars) (hj : j ∈ Set.range T.coord) : v j = V.coord hj.choose :=
    dite_eq_left hj
  have hv₂ (j : Fin T.vars) (hj : j ∉ Set.range T.coord) : v j = l.vars j :=
    dite_eq_right hj
  have hdisjoint (i : Fin d) (j : Fin T.vars) : V.coord i ≠ l.vars j := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    rw [hcoord i, hfresh j] at hVal
    have hi := (U.coord i).isLt
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hVal
    omega
  have hvinj : Function.Injective v := by
    intro j k hjk
    by_cases hj : j ∈ Set.range T.coord <;> by_cases hk : k ∈ Set.range T.coord
    · rw [hv₁ j hj, hv₁ k hk] at hjk
      exact hj.choose_spec.symm.trans ((congrArg T.coord (V.coord.injective hjk)).trans hk.choose_spec)
    · rw [hv₁ j hj, hv₂ k hk] at hjk
      exact (hdisjoint _ _ hjk).elim
    · rw [hv₂ j hj, hv₁ k hk] at hjk
      exact (hdisjoint _ _ hjk.symm).elim
    · rw [hv₂ j hj, hv₂ k hk] at hjk
      exact l.vars.injective hjk
  refine ⟨V, ⟨⟨v, hvinj⟩, ?_⟩, fun i ↦ ?_⟩
  · apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, Function.Embedding.coeFn_mk]
    by_cases hj : j ∈ Set.range T.coord
    · rw [hv₁ j hj, sw341_03_aug_coord, Chart.inherit_map, AlgHom.comp_apply,
        ← congrArg MvPolynomial.X hj.choose_spec, sw341_03_aug_coord]
    · rw [hv₂ j hj]
      simpa only [AlgHom.comp_apply, MvPolynomial.rename_X] using
        AlgHom.congr_fun l.over (MvPolynomial.X j)
  · let hi : T.coord i ∈ Set.range T.coord := ⟨i, rfl⟩
    exact (hv₁ _ hi).trans (congrArg V.coord (T.coord.injective hi.choose_spec))

private theorem sw341_03_evalOne_map {A B : Type} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] {I : Ideal A} {J : Ideal B} (f : A →ₐ[S] B)
    (hf : I ≤ J.comap f) (x : AdicCompletion I A) :
    AdicCompletion.evalOneₐ J (AdicCompletion.mapₐ f hf x) =
      Ideal.quotientMap J f.toRingHom hf (AdicCompletion.evalOneₐ I x) := by
  rw [← AdicCompletion.factorₐ_evalₐ_one, AdicCompletion.evalₐ_mapₐ,
    ← AdicCompletion.factorₐ_evalₐ_one I x]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 1 x)
  rw [← ha, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
  rfl

/-- Formally étale uniqueness on the original ring at each precision extends to the completed ring. -/
private theorem sw341_03_section_ext {R B : Type} [CommRing R] [CommRing B]
    [Algebra S R] [Algebra S B] {d : ℕ} (g : Chart S R d)
    (I : Ideal B) (hh : algebraMap S B h ∈ I)
    (f f' : AdicCompletion (hIdeal R) R →ₐ[S] AdicCompletion I B)
    (hc : ∀ i, f (g.coord i) = f' (g.coord i))
    (hred : ∀ x : R, AdicCompletion.evalOneₐ I (f (algebraMap R _ x)) =
      AdicCompletion.evalOneₐ I (f' (algebraMap R _ x))) :
    f = f' := by
  let J := I.map (algebraMap B (AdicCompletion I B))
  have : IsHausdorff J (AdicCompletion I B) :=
    IsHausdorff.map_algebraMap_iff.2 (inferInstance : IsHausdorff I (AdicCompletion I B))
  have hmap (w : AdicCompletion (hIdeal R) R →ₐ[S] AdicCompletion I B) :
      (hIdeal R).map (algebraMap R _) ≤ J.comap w.toRingHom := by
    refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    change w (algebraMap R _ (algebraMap S R h)) ∈ J
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes, IsScalarTower.algebraMap_apply S B]
    exact Ideal.mem_map_of_mem _ hh
  apply AlgHom.toRingHom_injective
  refine AdicCompletion.ringHom_ext (J := J) (Submodule.fg_span_singleton _) (hmap f) (hmap f') ?_
  refine RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  let z := fun w : AdicCompletion (hIdeal R) R →ₐ[S] AdicCompletion I B ↦
    w.comp (IsScalarTower.toAlgHom S R (AdicCompletion (hIdeal R) R))
  let q := fun n ↦ (AdicCompletion.evalₐ I n).restrictScalars S
  have hlevel : ∀ m, (q (m + 1)).comp (z f) = (q (m + 1)).comp (z f') := by
    intro m
    let p := Ideal.Quotient.factor (Ideal.pow_le_self m.succ_ne_zero : I ^ (m + 1) ≤ I)
    have hp : IsNilpotent (RingHom.ker p) := by
      refine ⟨m + 1, ?_⟩
      rw [Ideal.zero_eq_bot, Ideal.Quotient.factor_ker, ← Ideal.map_pow]
      exact Ideal.map_mk_eq_bot_of_le le_rfl
    let a := (q (m + 1)).comp (z f)
    let b := (q (m + 1)).comp (z f')
    have hab : a.comp g.map = b.comp g.map := by
      apply MvPolynomial.algHom_ext
      intro i
      exact congrArg (q (m + 1)) (hc i)
    let : Algebra P[d] R := g.map.toRingHom.toAlgebra
    let : Algebra.Etale P[d] R := g.etale.toAlgebra
    let : Algebra P[d] (B ⧸ I ^ (m + 1)) := (a.comp g.map).toRingHom.toAlgebra
    let a' : R →ₐ[P[d]] (B ⧸ I ^ (m + 1)) := { a.toRingHom with commutes' := fun _ ↦ rfl }
    let b' : R →ₐ[P[d]] (B ⧸ I ^ (m + 1)) :=
      { b.toRingHom with commutes' := fun i ↦ (AlgHom.congr_fun hab i).symm }
    have hfactor (y : AdicCompletion I B) : p (q (m + 1) y) = AdicCompletion.evalOneₐ I y := by
      change Ideal.Quotient.factor _ (AdicCompletion.evalₐ I (m + 1) y) = _
      rw [← AdicCompletion.factorₐ_evalₐ_one, ← AdicCompletion.factor_evalₐTC m.succ_pos y,
        Ideal.Quotient.factor_comp_apply]
    have he : a' = b' := Algebra.FormallyUnramified.ext' p hp a' b' fun y ↦ by
      change p (q (m + 1) (f (algebraMap R _ y))) = p (q (m + 1) (f' (algebraMap R _ y)))
      rw [hfactor, hfactor, hred]
    exact AlgHom.ext fun y ↦ AlgHom.congr_fun he y
  cases n with
  | zero =>
    have : Subsingleton (B ⧸ I ^ 0) := by
      exact Ideal.Quotient.subsingleton_iff.mpr ((pow_zero I).trans Ideal.one_eq_top)
    exact Subsingleton.elim _ _
  | succ n => exact AlgHom.congr_fun (hlevel n) x

/-- A parameter lift preserving the chart variables commutes with the completed coefficient sections. -/
private theorem sw341_03_section_natural {R R' : CommAlgCat.{0} S}
    {d : ℕ} (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale)
    (T : FramedPresentation g) (V : FramedPresentation (g.inherit u hu))
    (l : ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation u)
    (hl : ∀ i, l.vars (T.coord i) = V.coord i) (x : AdicCompletion (hIdeal R) R) :
    l.ordinaryMap (T.sectionMap x) = V.sectionMap (Chart.completedCoeff u x) := by
  have hh : algebraMap S P[V.vars] h ∈ V.ordinaryIdeal := Ideal.mem_sup_left (Ideal.subset_span rfl)
  have hφ : l.ordinaryMap.comp T.sectionMap = V.sectionMap.comp (Chart.completedCoeff u) := by
    refine sw341_03_section_ext g _ hh _ _ (fun i ↦ ?_) (fun y ↦ ?_)
    · have hc (i : Fin d) : Chart.completedCoeff u (g.coord i) = (g.inherit u hu).coord i := by
        rw [Chart.coord, Chart.coord, Chart.completedCoeff_algebraMap, Chart.inherit_map, AlgHom.comp_apply]
      rw [AlgHom.comp_apply, AlgHom.comp_apply, T.sectionMap_spec.1, hc, V.sectionMap_spec.1,
        ParameterLift.ordinaryMap, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
        AdicCompletion.mapₐ_of, MvPolynomial.rename_X, hl, AdicCompletion.algebraMap_apply,
        Algebra.algebraMap_self_apply]
    · obtain ⟨p, rfl⟩ := T.data.onto y
      have hq : V.data.ε (MvPolynomial.rename l.vars p) = u (T.data.ε p) :=
        AlgHom.congr_fun l.over p
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Chart.completedCoeff_algebraMap,
        ← hq, V.sectionMap_spec.2, ParameterLift.ordinaryMap, sw341_03_evalOne_map,
        T.sectionMap_spec.2]
      rfl
  exact AlgHom.congr_fun hφ x

private theorem sw341_03_sorted_wedge {r n : ℕ} {v : Fin r → Fin n}
    (hv : Function.Injective v) :
    ∃ (K : Fin r ↪o Fin n) (σ : Equiv.Perm (Fin r)), v = K ∘ σ := by
  have hcard : (Finset.univ.image v).card = r := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let e := (Finset.univ.image v).orderIsoOfFin hcard
  let π : Fin r → Fin r := fun t ↦ e.symm ⟨v t, Finset.mem_image_of_mem v (Finset.mem_univ t)⟩
  have hπ : Function.Injective π := by
    intro a b hab
    exact hv (congrArg Subtype.val (e.symm.injective hab))
  refine ⟨(Finset.univ.image v).orderEmbOfFin hcard,
    Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ), ?_⟩
  funext t
  simp only [Function.comp_apply, Equiv.ofBijective_apply, π, ← Finset.coe_orderIsoOfFin_apply,
    e, OrderIso.apply_symm_apply]

private theorem sw341_03_wedge_permute {B : Type} [AddCommGroup B] [Module S B]
    {r n : ℕ} (v : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) (b : B) :
    wedgeForm (v ∘ σ) b = (↑↑(Equiv.Perm.sign σ) : S) • wedgeForm v b := by
  funext K
  rw [Pi.smul_apply, wedgeForm_apply, wedgeForm_apply, ← smul_assoc, smul_eq_mul,
    ← Matrix.det_permute']
  rfl

private theorem sw341_03_lift_wedge {R R' : CommAlgCat.{0} S}
    {T : PolynomialPresentation R} {V : PolynomialPresentation R'} {u : R →ₐ[S] R'}
    (l : ParameterLift T V u) (r : ℕ) (v : Fin r → Fin T.vars) (hv : Function.Injective v)
    (x : AdicCompletion T.ordinaryIdeal P[T.vars]) :
    (l.map.f r).hom (wedgeForm v x) = wedgeForm (l.vars ∘ v) (l.ordinaryMap x) := by
  obtain ⟨K, σ, rfl⟩ := sw341_03_sorted_wedge hv
  have hK : (l.map.f r).hom (wedgeForm K x) = wedgeForm (l.vars ∘ K) (l.ordinaryMap x) := by
    funext I
    rw [wedgeForm_orderEmb, l.map_apply, wedgeForm_apply]
    rfl
  let f : ((Fin r ↪o Fin T.vars) → AdicCompletion T.ordinaryIdeal P[T.vars]) →ₗ[S]
      ((Fin r ↪o Fin V.vars) → AdicCompletion V.ordinaryIdeal P[V.vars]) := (l.map.f r).hom
  change f (wedgeForm (K ∘ σ) x) = _
  rw [sw341_03_wedge_permute, map_smul, show f (wedgeForm K x) = _ from hK]
  exact (sw341_03_wedge_permute (l.vars ∘ K) σ (l.ordinaryMap x)).symm

/-- The maps into the ordinary Jackson complexes commute before applying the coefficient comparison. -/
private theorem sw341_03_ell_natural {R R' : CommAlgCat.{0} S}
    {d : ℕ} (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale)
    (T : FramedPresentation g) (V : FramedPresentation (g.inherit u hu))
    (l : ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation u)
    (hl : ∀ i, l.vars (T.coord i) = V.coord i)
    (hs : ∀ x, l.ordinaryMap (T.sectionMap x) = V.sectionMap (Chart.completedCoeff u x)) :
    T.ell ≫ l.map = g.restriction u hu ≫ V.ell := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext ?_
  apply LinearMap.pi_ext
  intro J b
  have hsingle {A : Type} [Zero A] (c : A) :
      Pi.single J c = fun K ↦ if K = J then c else 0 := by
    funext K
    rw [Pi.single_apply]
  let basis {A : Type} [Zero A] (c : A) := fun K ↦ if K = J then c else 0
  have hρ : ((g.restriction u hu).f r).hom (basis b) = basis (Chart.completedCoeff u b) := by
    funext I
    refine (g.restriction_apply u hu r (basis b) I).trans ?_
    dsimp only [basis]
    split_ifs <;> simp only [map_zero]
  have hT : (T.ell.f r).hom (basis b) = wedgeForm (T.coord ∘ J) (T.sectionMap b) := by
    funext I
    exact T.ell_apply r J I b
  have hV : (V.ell.f r).hom (basis (Chart.completedCoeff u b)) =
      wedgeForm (V.coord ∘ J) (V.sectionMap (Chart.completedCoeff u b)) := by
    funext I
    exact V.ell_apply r J I (Chart.completedCoeff u b)
  have hvars : l.vars ∘ (T.coord ∘ J) = V.coord ∘ J := funext fun i ↦ hl (J i)
  have hmid : (l.map.f r).hom (wedgeForm (T.coord ∘ J) (T.sectionMap b)) =
      wedgeForm (V.coord ∘ J) (V.sectionMap (Chart.completedCoeff u b)) := by
    refine (sw341_03_lift_wedge l r _ (T.coord.injective.comp J.injective) _).trans ?_
    rw [hvars, hs]
  have hh : (l.map.f r).hom ((T.ell.f r).hom (basis b)) =
      (V.ell.f r).hom (((g.restriction u hu).f r).hom (basis b)) :=
    (congrArg (l.map.f r).hom hT).trans
      (hmid.trans (hV.symm.trans (congrArg (V.ell.f r).hom hρ.symm)))
  exact (congrArg ((T.ell ≫ l.map).f r).hom (hsingle b)).trans
    (hh.trans (congrArg ((g.restriction u hu ≫ V.ell).f r).hom (hsingle b).symm))

/-- Evaluate the derived chart map using a lift that preserves the chart variables. -/
private theorem sw341_03_map_restriction {R R' : CommAlgCat.{0} S} {d : ℕ}
    (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) :
    overHat.map (g.restriction u hu) =
      AffineChart.map (X := ⟨R, d, g⟩) (Y := ⟨R', d, g.inherit u hu⟩) u := by
  rcases subsingleton_or_nontrivial R' with hzero | hnontrivial
  · have hz : IsZero (g.inherit u hu).complex := by
      rw [IsZero.iff_id_eq_zero]
      ext i x
      exact funext fun _ ↦ AdicCompletion.ext fun _ ↦ Subsingleton.elim _ _
    have : overHat.PreservesZeroMorphisms :=
      inferInstanceAs (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)) ⋙
        ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q).PreservesZeroMorphisms)
    exact (overHat.map_isZero hz).eq_of_tgt _ _
  · have : Nontrivial R := u.toRingHom.domain_nontrivial
    obtain ⟨T, -⟩ := FramedPresentation.exists_of_chart g
    obtain ⟨V, l, hl⟩ := sw341_03_coordinate_lift g u hu T
    have hsec := sw341_03_section_natural g u hu T V l hl
    have hcochain := sw341_03_ell_natural g u hu T V l hl hsec
    have := V.isIso_j
    refine Eq.trans ?_ (AffineChart.map_of_lift
      (X := ⟨R, d, g⟩) (Y := ⟨R', d, g.inherit u hu⟩) u T V l).symm
    rw [FramedPresentation.pullback, ← Category.assoc, hcochain, Category.assoc,
      ← FramedPresentation.j, Functor.map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private theorem sw341_03_chart_ext {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    {g g' : Chart S R d} (hm : g.map = g'.map) : g = g' := by
  cases g
  cases g'
  cases hm
  rfl

private theorem sw341_03_cast_refl {r d : ℕ} (I : Fin r ↪o Fin d) :
    I.trans (Fin.castOrderIso (rfl : d = d)).toOrderEmbedding = I := by
  ext i
  rfl

private theorem sw341_03_restriction_same_dim {R R' : CommAlgCat.{0} S} {d : ℕ}
    (g : Chart S R d) (g' : Chart S R' d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale)
    (hg : g' = g.inherit u hu) :
    ∃ (ρ : g.complex ⟶ g'.complex)
      (α : AdicCompletion (hIdeal R) R →ₐ[S] AdicCompletion (hIdeal R') R'),
      (∀ x, α (algebraMap R _ x) = algebraMap R' _ (u x)) ∧
      (∀ r x (I : Fin r ↪o Fin d),
        ρ.f r x (I.trans (Fin.castOrderIso (rfl : d = d)).toOrderEmbedding) = α (x I)) ∧
      overHat.map ρ = AffineChart.map (X := ⟨R, d, g⟩) (Y := ⟨R', d, g'⟩) u := by
  subst g'
  have hcompare := sw341_03_map_restriction g u hu
  refine ⟨g.restriction u hu, Chart.completedCoeff u, Chart.completedCoeff_algebraMap u,
    fun r x I ↦ ?_, hcompare⟩
  exact (congrArg (((g.restriction u hu).f r).hom x) (sw341_03_cast_refl I)).trans
    (g.restriction_apply u hu r x I)

end RestrictionHelpers

/-- Paper: Complete Definition A.3.5.4, p. 499. The inherited restriction acts coefficientwise by
the completed algebra map, retaining the ordered tuple of exterior indices. -/
theorem inherited_restriction {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) (v : X.dim = Y.dim)
    (_he : φ.toRingHom.Etale) (_hc : ∀ i,
      φ (X.chart.map (MvPolynomial.X i)) = Y.chart.map (MvPolynomial.X (Fin.cast v i))) :
    ∃ (ρ : X.chart.complex ⟶ Y.chart.complex)
      (α : AdicCompletion (hIdeal X.ring) X.ring →ₐ[S] AdicCompletion (hIdeal Y.ring) Y.ring),
      (∀ x, α (algebraMap X.ring _ x) = algebraMap Y.ring _ (φ x)) ∧
      (∀ r x (I : Fin r ↪o Fin X.dim),
        ρ.f r x (I.trans (Fin.castOrderIso v).toOrderEmbedding) = α (x I)) ∧
      overHat.map ρ = AffineChart.map (X := X) (Y := Y) φ := by
  rcases X with ⟨R, d, g⟩
  rcases Y with ⟨R', e, g'⟩
  dsimp only at v
  subst e
  have hg : g.inherit φ _he = g' := by
    apply sw341_03_chart_ext
    rw [Chart.inherit_map]
    exact MvPolynomial.algHom_ext _hc
  exact sw341_03_restriction_same_dim g g' φ _he hg.symm

end Masullo.ADI.EtaleSite
