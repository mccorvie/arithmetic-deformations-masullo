module

public import Masullo.PartI.Chapter1.Completion.HabiroEnvelope
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Reduction
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Substitutions
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Reduction
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence

/-! Complete, Part I, Chapter 3.

ADII v1, Proposition 10.1.1, p. 33. Compare the coefficient rings
before passing to the colimit. -/

noncomputable section
namespace Masullo.ADII.Hab.Taylor

open CategoryTheory _root_.Masullo.ADII.Affine ToricPresentation
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  (U : ToricPresentation e R) (V : ToricPresentation k R')

private theorem map_level (n : ℕ) :
    U.fractional.H n ≤ ((OrderRing.localD U.toPresentation poly).H n).comap
      (toCompletion (U.Bf U.J)).toRingHom := by
  apply OrderRing.map_H U.fractional (OrderRing.localD U.toPresentation poly)
    (PresentationMap.id U.toAmbient U.J)
  · apply RingHom.ext
    intro x
    refine ((toCompletion (U.Bf U.J)).commutes x).trans (congrArg (algebraMap _ _) ?_)
    change x = TauCeti.PreLambdaHom.id _ x
    rw [TauCeti.PreLambdaHom.coe_id, id_eq]
  · rw [completedMap_id]
    rfl

private def comparison : U.habiroEnvelope →+* coefficient U :=
  U.fractional.HSystem.map (OrderRing.localD U.toPresentation poly).HSystem
    (toCompletion (U.Bf U.J)).toRingHom id monotone_id (map_level U)

private theorem polynomial (s : S) :
    comparison U (algebraMap Habiro U.habiroEnvelope (algebraMap S Habiro s)) =
      algebraMap Sh (coefficient U) (algebraMap S Sh s) := by
  rw [← U.toHabiroEnvelope_algebraMap]
  let Y := OrderRing.localD U.toPresentation poly
  refine (U.fractional.HSystem.map_of Y.HSystem _ id monotone_id (map_level U) _).trans ?_
  let f := ((algebraMap P[e] (U.Bf U.J)).comp (algebraMap S P[e])).toIntAlgHom
  exact congrArg Y.HSystem.of (AdicCompletion.mapₐ_of (I := Ideal.span {h})
    (I' := Ideal.span {parameter (U.Bf U.J)}) f
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_singleton _)))) s).symm

private theorem decomp (x : Habiro) :
    ∃ (y : Habiro) (s : S), x = algebraMap S Habiro s + algebraMap S Habiro h * y := by
  obtain ⟨u, hu⟩ := (quotient_bijective isTaylorOrCyclotomic_h (le_refl 1)).surjective
    (Ideal.Quotient.mk _ x)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [Ideal.quotientMap_mk] at hu
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hu.symm)
  rw [pow_one] at hy
  exact ⟨y, s, (sub_eq_iff_eq_add'.mp hy)⟩

/-- Agreement on polynomials forces agreement on the Habiro ring. Successive
expansions modulo h give a homogeneous recurrence for the differences, which
has only the zero solution in the derived complete coefficient module. -/
private theorem scalars (x : Habiro) :
    comparison U (algebraMap Habiro U.habiroEnvelope x) =
      algebraMap Sh (coefficient U) (taylor x) := by
  let M := Comparison.underlying.obj (coefficient U)
  have hd := (CompletionPair.localPolynomial U.toPresentation poly).derivedComplete
  have hi := ((DerivedCompleteRecurrence.isDerivedCompleteModule_iff_forall_bijective_recurrence
    _ M).mp hd _ (Ideal.mem_span_singleton_self _)).injective
  choose y s hs using decomp
  let φ := (comparison U).comp (algebraMap Habiro U.habiroEnvelope)
  let ψ := (algebraMap Sh (coefficient U)).comp taylor
  let a : ℕ → Habiro := fun n => y^[n] x
  let b : ℕ → M := fun n => φ (a n) - ψ (a n)
  have hpoly (t : S) : φ (algebraMap S Habiro t) = ψ (algebraMap S Habiro t) := by
    exact (polynomial U t).trans (congrArg (algebraMap Sh (coefficient U)) (taylor_algebraMap t).symm)
  have hb : b = 0 := by
    apply hi
    rw [map_zero]
    funext n
    rw [DerivedCompleteRecurrence.recurrence_apply]
    apply sub_eq_zero.mpr
    change φ (a n) - ψ (a n) = algebraMap S Sh h • (φ (a (n+1)) - ψ (a (n+1)))
    have ha : a n = algebraMap S Habiro (s (a n)) + algebraMap S Habiro h * a (n+1) := by
      rw [show a (n+1) = y (a n) from Function.iterate_succ_apply' y n x]
      exact hs _
    conv_lhs => rw [ha, map_add, map_add, map_mul, map_mul, hpoly, add_sub_add_left_eq_sub,
      ← hpoly, show φ (algebraMap S Habiro h) = _ from polynomial U h]
    rw [Algebra.smul_def, mul_sub]
  exact sub_eq_zero.mp (congrFun hb 0)

/-- The underlying module functor for the Habiro stages. -/
@[expose] public def underlying : CommAlgCat.{0} Habiro ⥤ ModuleCat.{0} Habiro :=
  forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙ forget₂ (AlgCat Habiro) (ModuleCat Habiro)

/-- Restrict the §7 coefficients to the Habiro ring. -/
@[expose] public def restricted : CommAlgCat.{0} Sh ⥤ ModuleCat.{0} Habiro :=
  Comparison.underlying ⋙ ModuleCat.restrictScalars taylor

/-- The map of factorial completions induced by completing the fraction ring at h. -/
public def map : underlying.obj U.habiroEnvelope ⟶ restricted.obj (coefficient U) :=
  ConcreteCategory.ofHom (C := ModuleCat Habiro)
    (show underlying.obj U.habiroEnvelope →ₗ[Habiro] restricted.obj (coefficient U) from
    { toFun := comparison U
      map_add' := map_add _
      map_smul' := fun c x => by
        change comparison U (c • (show U.habiroEnvelope from x)) =
          taylor c • comparison U x
        rw [Algebra.smul_def, map_mul, scalars, Algebra.smul_def] })

/-- The underlying map is unital before passing to cochains. -/
public theorem taylor_one :
    (map U) (1 : U.habiroEnvelope) = (1 : coefficient U) :=
  _root_.map_one (comparison U)

/-- Multiplication is respected before passing to cochains. -/
public theorem taylor_mul (x y : U.habiroEnvelope) :
    (map U) (x * y : U.habiroEnvelope) =
      (show coefficient U from (map U) x) * (show coefficient U from (map U) y) :=
  _root_.map_mul (comparison U) x y

local notation "Y(" U ")" => (OrderRing.localD (ToricPresentation.toPresentation U) poly)
local notation "H" => algebraMap S Habiro h

private theorem smul_left (x : underlying.obj U.habiroEnvelope) :
    H • x = parameter U.fractional.HLimit * (show U.fractional.HLimit from x) := by
  change H • (show U.habiroEnvelope from x) = _
  rw [Algebra.smul_def, ← U.toHabiroEnvelope_algebraMap]
  rfl

private theorem smul_right (x : restricted.obj (coefficient U)) :
    H • x = parameter Y(U).HLimit * (show Y(U).HLimit from x) := by
  change taylor H • (show coefficient U from x) = _
  rw [taylor_algebraMap, Algebra.smul_def]
  have he : algebraMap Sh (coefficient U) (algebraMap S Sh h) = parameter Y(U).HLimit := by
    change (OrderRing.localD _ _).completedBaseMap (AdicCompletion.of _ S h) = _
    exact congrArg (OrderRing.localD _ _).HSystem.of
      ((AdicCompletion.mapₐ_of _ _ h).trans
        ((toCompletion (U.Bf U.J)).commutes (algebraMap S _ h)))
  rw [he]
  rfl

private def fibre {A : CommAlgCat.{0} P[e]} (X : OrderRing U.toPresentation A) :
    (X.HLimit ⧸ Ideal.span {parameter X.HLimit}) ≃+*
      (pdSystem U.specialEnvelope.object.dividedPowers).limit :=
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  letI := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  X.specialFiberEquiv.toRingEquiv

private theorem special (x : U.fractional.HLimit) :
    (fibre U Y(U)) (Ideal.Quotient.mk _ (comparison U x)) =
      (fibre U U.fractional) (Ideal.Quotient.mk _ x) := by
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have hy : (show Y(U).HLimit from comparison U x).val n =
      Ideal.Quotient.mk _ (toCompletion (U.Bf U.J) a) := by
    change Ideal.quotientMap _ _ (map_level U n) (x.val n) = _
    rw [← ha]
    rfl
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  let := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  exact (Y(U).exists_specialFiberEquiv.choose_spec (comparison U x) n _ hy).trans
    (U.fractional.exists_specialFiberEquiv.choose_spec x n _ ha.symm).symm

/-- The two special-fibre maps agree on every factorial residue. -/
public theorem reduction : Reduction H (map U) := by
  refine ⟨fun x y hxy => U.fractional.H_limit_regular
    ((smul_left U x).symm.trans (hxy.trans (smul_left U y))),
    fun x y hxy => Y(U).H_limit_regular
      ((smul_right U x).symm.trans (hxy.trans (smul_right U y))), ?_, ?_⟩
  · intro y
    obtain ⟨a, ha⟩ := (fibre U U.fractional).surjective
      ((fibre U Y(U)) (Ideal.Quotient.mk _ y))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    have he := (fibre U Y(U)).injective ((special U x).trans ha).symm
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
    exact ⟨x, z, hz.trans (smul_right U z).symm⟩
  · intro x y he
    have hy : Ideal.Quotient.mk (Ideal.span {parameter Y(U).HLimit}) (comparison U x) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
        ⟨y, he.trans (smul_right U y)⟩)
    have hx : Ideal.Quotient.mk (Ideal.span {parameter U.fractional.HLimit})
        (show U.fractional.HLimit from x) = 0 := by
      apply (fibre U U.fractional).injective
      rw [← special, hy, map_zero, map_zero]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    exact ⟨z, hz.trans (smul_left U z).symm⟩

private theorem fractions (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : U.Bf U.J) :
    g.completedMap (toCompletion _ x) = toCompletion (V.Bf V.J) (fractionalMap g x) := by
  have hp : fractionalMap g (parameter (U.Bf U.J)) = parameter (V.Bf V.J) := by
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    rw [parameter, ← (U.includeFraction U.J p).commutes, fractionalMap_includeFraction,
      parameter, ← (V.includeFraction V.J p).commutes, ← g.over h]
    exact congrArg (V.includeFraction V.J p)
      (Subtype.ext (IsLocalization.map_eq (M := U.denoms p) (T := V.denoms p)
        (g.maps_denoms p) _))
  let f := (fractionalMap g).toIntAlgHom
  have hf : Ideal.span {parameter (U.Bf U.J)} ≤
      (Ideal.span {parameter (V.Bf V.J)}).comap f :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_comap.mpr
      (show fractionalMap g _ ∈ _ from hp.symm ▸ Ideal.mem_span_singleton_self _)))
  let G : completed (U.Bf U.J) →+* completed (V.Bf V.J) := (AdicCompletion.mapₐ f hf).toRingHom
  have hG (a : U.Bf U.J) : G (toCompletion _ a) = toCompletion _ (fractionalMap g a) :=
    AdicCompletion.mapₐ_of f hf a
  have he : g.completedMap = G := by
    refine g.exists_completedMap.unique g.completedMap_apply (fun p y => ?_)
    rw [hG, fractionalMap_includeFraction]
  rw [he, hG]

/-- Naturality on the maps of presentations, evaluated on compatible residues. -/
public theorem natural (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : underlying.obj U.habiroEnvelope) :
    map V (habiroEnvelopeMap g x) =
      U.localCompletedMap V.toPresentation poly poly g (map U x) := by
  apply Subtype.ext
  funext n
  let b : U.fractional.HLimit := x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (b.val n)
  change Ideal.quotientMap _ _ (map_level V n)
      (Ideal.quotientMap _ _ (fractionalMap_H g n) (b.val n)) =
    Ideal.quotientMap _ _ (U.local_map_H V.toPresentation poly poly g n)
      (Ideal.quotientMap _ _ (map_level U n) (b.val n))
  erw [← ha]
  exact congrArg (Ideal.Quotient.mk (Y(V).H n)) (fractions U V g a).symm

end Masullo.ADII.Hab.Taylor
