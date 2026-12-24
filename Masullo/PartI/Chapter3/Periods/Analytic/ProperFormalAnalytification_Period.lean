module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Principal
public import Masullo.PartI.Chapter3.Periods.Analytic.PrincipalLocalization
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_GenericFibre

/-!
# Specialization to the completed period models

The coefficient isomorphism targets the actual pairs of `GenericAffine`.
It intertwines maps of smooth algebras with the pair morphisms of
`PrincipalLocalization`, including the rational open immersions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti Huber ValuationSpectrum CategoryTheory Topology Filter
open scoped NormedField Valued

open scoped TensorProduct
open AdicSpace

namespace Period

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "Completed" A:max => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A)
local notation "Fibre" A:max => GenericRing p.val (Completed A)
local notation "Raw" A:max =>
  𝒪[c.C] ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj (A : SmoothZ))
local notation "Hat" x:max D:max => AdicCompletion (Ideal.span {x}) D

theorem pseudo : IsPseudoUniformizer (p.val : c.C) := by
  rw [isPseudoUniformizer_iff_norm_lt_one, ← map_natCast (algebraMap ℚ_[p.val] c.C),
    norm_algebraMap']
  exact ⟨(map_ne_zero _).mpr (Nat.cast_ne_zero.mpr p.property.ne_zero), Padic.norm_p_lt_one⟩

/-- The complete affinoid constructed from the period pair. -/
@[expose] def test (A : SmoothZ) := Test.ofStrong (affinePair c A)

/-- Algebraic presentation before passing to the completed period model. -/
structure Coordinates (A : SmoothZ) where
  D : Type
  [ring : CommRing D]
  [alg : Algebra c.C D]
  [integral : Algebra (Raw A) D]
  [loc : IsLocalization.Away (p.val : Raw A) D]
  P : Presentation c.C D
  M : Model P (p.val : Raw A)

attribute [instance] Coordinates.ring Coordinates.alg Coordinates.integral Coordinates.loc

/-- Existence uses the finite generation of the original smooth algebra. -/
def coordinates (A : SmoothZ) : Coordinates c A := by
  let R := Raw A
  let D := Localization.Away (p.val : R)
  have : Algebra.Smooth ℤ A.obj := A.property
  have hp : IsPseudoUniformizer ((p.val : 𝒪[c.C]) : c.C) := by
    rw [Subring.coe_natCast]
    exact pseudo c
  have := field_localization (p.val : 𝒪[c.C]) hp
  have : IsLocalization.Away (algebraMap 𝒪[c.C] R p.val) D := by
    rw [map_natCast]
    infer_instance
  let u := IsLocalization.Away.map c.C D (algebraMap 𝒪[c.C] R) (p.val : 𝒪[c.C])
  letI := u.toAlgebra
  have hs (t : 𝒪[c.C]) : algebraMap R D (algebraMap 𝒪[c.C] R t) = algebraMap c.C D t.val :=
    (IsLocalization.Away.map_eq (algebraMap 𝒪[c.C] R) (p.val : 𝒪[c.C]) c.C D t).symm
  have hr := hs (p.val : 𝒪[c.C])
  rw [map_natCast, Subring.coe_natCast] at hr
  have h := Model.exists_presentation (pseudo c) hs hr
  exact { D := D, P := h.choose, M := h.choose_spec.2.some }

variable {c} {A B : SmoothZ}

namespace Coordinates

variable (X : Coordinates c A)

section

variable (c A)

local instance fibreAlg : Algebra (Hat (p.val : Raw A) (Raw A)) (Fibre A) :=
  inferInstanceAs (Algebra (Completed A) (Fibre A))

private theorem basis :
    Formal.Basis (p.val : Raw A) (Fibre A) := by
  let R := Raw A
  let S := Hat (p.val : R) R
  change (𝓝 (0 : Fibre A)).HasBasis (fun _ : ℕ => True)
    (fun n => (awayNhd (algebraMap R S (p.val : R)) (Fibre A) n : Set (Fibre A)))
  rw [map_natCast]
  exact GenericRing.basis p.val (Completed A)

local instance fibreLoc :
    IsLocalization.Away (algebraMap (Raw A) (Hat (p.val : Raw A) (Raw A)) p.val) (Fibre A) := by
  rw [map_natCast]
  exact GenericRing.instAway p.val (Completed A)

private theorem pair_eq :
    Formal.pair (p.val : Raw A) (basis c A) = affinePair c A := by
  apply Pair.ext
  rw [affinePair_plus]
  rfl

end

attribute [local instance] fibreAlg fibreLoc

private theorem existsIso (T : Pair (Fibre A)) (hT : IsSheafyForEveryPresentation T.plus)
    (he : Formal.pair (p.val : Raw A) (basis c A) = T) :
    ∃ e : (X.P.chart 0).space ≅ ofPair T hT, ∀ x : Raw A,
      (ofPairHomEquiv hT (X.P.chart 0).sheaf e.hom).toRingHom
        (Formal.coeff (p.val : Raw A) (G := Fibre A) x) =
        X.P.point 0 (algebraMap (Raw A) X.D x) := by
  subst T
  refine ⟨X.M.boundOneIso (basis c A), fun x => ?_⟩
  rw [Model.boundOneIso_hom]
  exact (congrArg (fun f : Pair.Hom (Formal.pair (p.val : Raw A) (basis c A))
    (X.P.chart 0).pair => f.toRingHom (Formal.coeff (p.val : Raw A) x))
    (ofPairHomEquiv_comapOfPair _ _ _)).trans (X.M.comparison_apply _ _)

/-- The bound-one isomorphism for the period pair of the original affine model. -/
def iso : (X.P.chart 0).space ≅ (test c A).space :=
  (X.existsIso (affinePair c A) (test c A).sheaf (pair_eq c A)).choose

theorem iso_apply (x : Raw A) :
    (Test.pull X.iso.hom).toRingHom (affineGeneric.coefficient c A
      (affineGeneric.modelTensor c A x)) = X.P.point 0 (algebraMap (Raw A) X.D x) :=
  (X.existsIso (affinePair c A) (test c A).sheaf (pair_eq c A)).choose_spec x

variable (Y : Coordinates c B) (u : A ⟶ B)

/-- Extension to the algebraic generic fibres. -/
def genericMap : X.D →ₐ[c.C] Y.D := by
  let f : Raw A →ₐ[𝒪[c.C]] Raw B := ((qScalarExtension (.period c)).map u).hom
  let t := (algebraMap (Raw B) Y.D).comp f.toRingHom
  have ht : IsUnit (t (p.val : Raw A)) := by
    rw [RingHom.comp_apply, map_natCast]
    exact IsLocalization.Away.algebraMap_isUnit _
  let v : X.D →+* Y.D := IsLocalization.Away.lift (p.val : Raw A) ht
  refine { v with commutes' := ?_ }
  have he : v.comp (algebraMap c.C X.D) = algebraMap c.C Y.D := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors 𝒪[c.C])
    refine RingHom.ext fun x => ?_
    change v (algebraMap c.C X.D x.val) = algebraMap c.C Y.D x.val
    rw [← X.M.scalar, ← Y.M.scalar]
    exact (IsLocalization.Away.lift_eq (p.val : Raw A) ht _).trans
      (congrArg (algebraMap (Raw B) Y.D) (f.commutes x))
  exact DFunLike.congr_fun he

theorem genericMap_apply (x : Raw A) :
    X.genericMap Y u (algebraMap (Raw A) X.D x) =
      algebraMap (Raw B) Y.D (((qScalarExtension (.period c)).map u).hom x) := by
  let f : Raw A →ₐ[𝒪[c.C]] Raw B := ((qScalarExtension (.period c)).map u).hom
  let t := (algebraMap (Raw B) Y.D).comp f.toRingHom
  have ht : IsUnit (t (p.val : Raw A)) := by
    rw [RingHom.comp_apply, map_natCast]
    exact IsLocalization.Away.algebraMap_isUnit _
  exact IsLocalization.Away.lift_eq (S := X.D) (p.val : Raw A) ht x

private theorem ext_raw {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
    [IsTopologicalRing E] [IsHuberRing E] [T2Space E] {L : Pair E}
    (T : Pair (Fibre A)) (he : Formal.pair (p.val : Raw A) (basis c A) = T)
    (f g : Pair.Hom T L)
    (h : ∀ x : Raw A, f.toRingHom (affineGeneric.coefficient c A
      (affineGeneric.modelTensor c A x)) = g.toRingHom (affineGeneric.coefficient c A
      (affineGeneric.modelTensor c A x))) : f = g := by
  subst T
  exact Formal.ext _ (basis c A) h

/-- The period morphism already defined on pairs in `PrincipalLocalization`,
now viewed as a morphism of adic spaces. -/
@[expose] def periodMap (c : Cyclo p) [PeriodPair c] {A B : SmoothZ} (u : A ⟶ B) :
    (test c B).space ⟶ (test c A).space := Test.map (affineGeneric.affineMap c u)

/-- The restriction induced by the algebraic morphism on the bounded charts. -/
def boundedMap : (Y.P.chart 0).space ⟶ (X.P.chart 0).space :=
  X.M.restriction Y.M ((qScalarExtension (.period c)).map u).hom.toRingHom (X.genericMap Y u)
    (X.genericMap_apply Y u)

theorem boundedMap_incl :
    X.boundedMap Y u ≫ X.P.incl 0 = Y.P.incl 0 ≫ X.P.map Y.P (X.genericMap Y u) :=
  X.M.restriction_incl Y.M ((qScalarExtension (.period c)).map u).hom.toRingHom
    (X.genericMap Y u) (X.genericMap_apply Y u)

private theorem boundedMap_apply (x : Raw A) :
    (Test.pull (X.boundedMap Y u)).toRingHom (X.P.point 0 (algebraMap (Raw A) X.D x)) =
      Y.P.point 0 (algebraMap (Raw B) Y.D (((qScalarExtension (.period c)).map u).hom x)) := by
  have e := congrArg (X.P.functions (B := Y.P.chart 0)) (X.boundedMap_incl Y u)
  rw [Presentation.functions_incl, Presentation.functions_map, Presentation.functions_chart] at e
  change X.P.eval 0 (X.boundedMap Y u) (algebraMap (Raw A) X.D x) = _
  rw [e, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, genericMap_apply]

private theorem raw_apply (x : Raw A) :
    (Test.pull (periodMap c u)).toRingHom (affineGeneric.coefficient c A
      (affineGeneric.modelTensor c A x)) = affineGeneric.coefficient c B
        (affineGeneric.modelTensor c B (((qScalarExtension (.period c)).map u).hom x)) := by
  have e : Test.pull (periodMap c u) = affineGeneric.affineMap c u :=
    Test.pull_map (B := test c B) (C := test c A) _
  refine (congrArg (fun g : Pair.Hom (affinePair c A) (affinePair c B) =>
    g.toRingHom (affineGeneric.coefficient c A (affineGeneric.modelTensor c A x))) e).trans ?_
  refine (affineGeneric.affineMap_apply c u _).trans ?_
  exact congrArg (affineGeneric.coefficient c B) (AdicCompletion.mapₐ_of
    ((qScalarExtension (.period c)).map u).hom (preserves_p p.val _) x)

/-- The bound-one comparison commutes with the actual pair maps of the period
models, including restriction along `affineGeneric.toAway`. -/
theorem natural :
    Y.iso.hom ≫ periodMap c u = X.boundedMap Y u ≫ X.iso.hom := by
  apply Test.pull_injective
  rw [Test.pull_comp, Test.pull_comp]
  apply ext_raw (affinePair c A) (pair_eq c A)
  intro x
  rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp]
  exact ((congrArg (Test.pull Y.iso.hom).toRingHom (raw_apply u x)).trans
    (Y.iso_apply _)).trans ((congrArg (Test.pull (X.boundedMap Y u)).toRingHom
      (X.iso_apply x)).trans (X.boundedMap_apply Y u x)).symm

end Coordinates

section Rational

open affineGeneric

private theorem open_restrict {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsTateRing D] (Z : Chart D) (s : D)
    (h : IsSheafyForEveryPresentation Z.pair.plus) :
    ∃ hs : IsSheafyForEveryPresentation (Z.localizedPair s).plus,
      PreAdicSpace.IsOpenImmersion (comapOfPair h hs (Z.restrictMap s)).hom := by
  let L := Localization.Away s
  let T : Finset D := {1}
  have ho : IsOpen (Ideal.span (T : Set D) : Set D) := by
    simp only [T, Finset.coe_singleton, Ideal.span_singleton_one, Submodule.top_coe, isOpen_univ]
  let := Z.presentation.locUniformSpace T s L (Z.denominator s)
  have := Z.presentation.isUniformAddGroup_locUniformSpace T s L (Z.denominator s)
  have := Z.presentation.isTopologicalRing_locUniformSpace T s L (Z.denominator s)
  have := Z.presentation.isHuberRing_completion_locTopology T s L (Z.denominator s)
  have hs := isSheafyForEveryPresentation_rationalLocalizationPair Z.presentation Z.pair
    Z.le_plus T s L (Z.denominator s) ho h
  exact ⟨hs, isOpenImmersion_comapOfPair_toCompletionLocHom Z.presentation Z.pair Z.le_plus
    T s L (Z.denominator s) ho h hs⟩

private theorem open_iso {D E F : Type} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D]
    [IsHuberRing D] [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [IsHuberRing E]
    [CommRing F] [TopologicalSpace F] [IsTopologicalRing F] [IsHuberRing F]
    {S : Pair D} {T : Pair E} {U : Pair F}
    (hs : IsSheafyForEveryPresentation S.plus) (ht : IsSheafyForEveryPresentation T.plus)
    (hu : IsSheafyForEveryPresentation U.plus) (f : Pair.Hom S T) (g : Pair.Hom S U)
    (i : Pair.Hom T U) (j : Pair.Hom U T) (e : j.comp g = f) (h₁ : i.comp j = Pair.Hom.id U)
    (h₂ : j.comp i = Pair.Hom.id T)
    (ho : PreAdicSpace.IsOpenImmersion (comapOfPair hs hu g).hom) :
    PreAdicSpace.IsOpenImmersion (comapOfPair hs ht f).hom := by
  have : IsIso (comapOfPair hu ht j) := by
    refine ⟨comapOfPair ht hu i, ?_, ?_⟩
    · rw [← comapOfPair_comp, h₂, comapOfPair_id]
    · rw [← comapOfPair_comp, h₁, comapOfPair_id]
  rw [← e, comapOfPair_comp hs hu ht]
  infer_instance

variable (c A) (f : A.obj)
local notation "Af" => smoothAway A f
local notation "z" => modelFunction c A f
local notation "d" => coefficient c A z
local notation "L" => Chart.localizedPair (chart c A) d

/-- The morphism supplied by the completed algebraic localization is
the adic open immersion of the rational domain from the period model. -/
theorem principal_open :
    PreAdicSpace.IsOpenImmersion (Coordinates.periodMap c (toAway A f)).hom := by
  let h := (test c A).sheaf
  let ht := (test c Af).sheaf
  obtain ⟨hl, ho⟩ := open_restrict (chart c A) d h
  exact open_iso (S := affinePair c A) (T := affinePair c Af) (U := L)
    h ht hl (affineMap c (toAway A f)) (principalMap c A z) (toPrincipal c A f)
    (fromPrincipal c A f) (fromPrincipal_comp c A f) (toPrincipal_fromPrincipal c A f)
    (fromPrincipal_toPrincipal c A f) ho

end Rational

end Period

end Masullo.Foundations.PrismaticSite.Analytification
