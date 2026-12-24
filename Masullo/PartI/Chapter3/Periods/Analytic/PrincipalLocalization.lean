module

public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffine
import Masullo.PartI.Chapter3.Periods.Analytic.PrincipalLocalization_Imports

/-!
# Principal opens of the completed period model

Complete, Theorem I.3.5.3.1, p. 102. For the model in (I.3.5.3.1), restriction
to a principal open can be computed before scalar extension, by completed
localization of the model, or on the generic fibre by rational localization.
We distinguish the ring of definition from its integral closure throughout.

* `formalModelEquiv` compares the two completed models using `awayLevel`.
* `principalFormalEquiv` upgrades `principalFormalMap` to an isomorphism.
* `toPrincipal` and `fromPrincipal` identify the Huber pairs. On spectra
  `smoothAwayHomeomorph` identifies the map with inclusion of the unit locus.
* `formalTransition` and `principalTransition` compare the restrictions
  for an arbitrary commuting square of principal charts.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.affineGeneric

open CategoryTheory TauCeti Huber ValuationSpectrum TopologicalSpace Filter Topology
open scoped NormedField Valued TensorProduct Pointwise

local notation "SmoothZ" => smoothZ.FullSubcategory

section Smooth

variable (A : SmoothZ) (f : A.obj)

/-- Any presentation of the principal localization is again smooth over ℤ. -/
theorem smooth_of_away (D : Type) [CommRing D] [Algebra A.obj D]
    [IsLocalization.Away f D] : smoothZ (CommRingCat.of D) := by
  have : Algebra.Smooth ℤ A.obj := A.property
  have : Algebra.Smooth A.obj D := .of_isLocalization_Away f
  exact Algebra.Smooth.comp ℤ A.obj D

/-- The smooth algebra of the distinguished open D(f). -/
@[expose] def smoothAway : SmoothZ :=
  ⟨CommRingCat.of (Localization.Away f), smooth_of_away A f _⟩

/-- Restriction of smooth functions to D(f). -/
@[expose] def toAway : A ⟶ smoothAway A f :=
  ObjectProperty.homMk (CommRingCat.ofHom (algebraMap A.obj (Localization.Away f)))

theorem toAway_unit : IsUnit ((toAway A f).hom.hom f) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f

/-- Restriction along a map sending f to a unit. -/
def awayLift {A' : SmoothZ} (u : A ⟶ A') (h : IsUnit (u.hom.hom f)) :
    smoothAway A f ⟶ A' :=
  ObjectProperty.homMk (CommRingCat.ofHom
    (IsLocalization.Away.lift (S := Localization.Away f) f h))

theorem toAway_lift {A' : SmoothZ} (u : A ⟶ A') (h : IsUnit (u.hom.hom f)) :
    toAway A f ≫ awayLift A f u h = u :=
  smoothZ.hom_ext (CommRingCat.hom_ext (IsLocalization.Away.lift_comp
    (S := Localization.Away f) f h))

theorem away_ext {A' : SmoothZ} {u v : smoothAway A f ⟶ A'}
    (h : toAway A f ≫ u = toAway A f ≫ v) : u = v :=
  smoothZ.hom_ext (CommRingCat.hom_ext (IsLocalization.ringHom_ext
    (S := Localization.Away f) (.powers f) (j := u.hom.hom) (k := v.hom.hom)
    (congrArg (fun w : A ⟶ A' => w.hom.hom) h)))

end Smooth

local notation "pIdeal" n:max R:max => Ideal.span {(n : R)}
local notation "pComp" n:max R:max => AdicCompletion (pIdeal n R) R

section Completion

variable (n : ℕ) {R T : Type} [CommRing R] [CommRing T]

private theorem map_pIdeal (u : R →+* T) :
    (pIdeal n R).map u = pIdeal n T := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

private theorem complete_pComp (R : Type) [CommRing R] :
    IsAdicComplete (pIdeal n (pComp n R)) (pComp n R) := by
  have h := AdicCompletion.isAdicComplete_self _ (Submodule.fg_span_singleton (n : R))
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact h

private theorem pComp_ext [IsAdicComplete (pIdeal n T) T] {u v : pComp n R →+* T}
    (h : ∀ a : R, u (algebraMap R (pComp n R) a) = v (algebraMap R (pComp n R) a)) :
    u = v := by
  refine AdicCompletion.ringHom_ext (J := pIdeal n T)
    (Submodule.fg_span_singleton (n : R)) ?_ ?_ (RingHom.ext h)
  all_goals rw [← Ideal.map_le_iff_le_comap, map_pIdeal, map_pIdeal]

private def pLift [IsAdicComplete (pIdeal n T) T] (u : R →+* T) : pComp n R →+* T :=
  AdicCompletion.liftOfComplete (J := pIdeal n T) u (map_pIdeal n u).le

private theorem pLift_apply [IsAdicComplete (pIdeal n T) T] (u : R →+* T) (x : R) :
    pLift n u (algebraMap R (pComp n R) x) = u x :=
  AdicCompletion.liftOfComplete_algebraMap u (map_pIdeal n u).le x

private def reduceMap (k : ℕ) (u : R →+* T) : R ⧸ (pIdeal n R) ^ k →+* T ⧸ (pIdeal n T) ^ k :=
  Ideal.quotientMap _ u (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, map_pIdeal])

private theorem level_ext [IsAdicComplete (pIdeal n T) T] {u v : R →+* T}
    (h : ∀ k, reduceMap n k u = reduceMap n k v) : u = v :=
  DFunLike.coe_injective (IsHausdorff.funext' (pIdeal n T)
    fun k x => RingHom.congr_fun (h k) (Ideal.Quotient.mk _ x))

variable (V D : Type) [CommRing V] [CommRing D]

local notation "R₀" => V ⊗[ℤ] D

private def completionLevel (R : Type) [CommRing R] (k : ℕ) :
    (pComp n R) ⧸ (pIdeal n (pComp n R)) ^ k ≃+* R ⧸ (pIdeal n R) ^ k :=
  (Ideal.quotEquivOfEq (by rw [Ideal.map_pow, map_pIdeal])).trans
    (AdicCompletion.quotientMapPowAlgEquiv (I := pIdeal n R)
      (Submodule.fg_span_singleton (n : R)) k).toRingEquiv

private theorem completionLevel_apply (k : ℕ) (x : R) :
    completionLevel n R k (Ideal.Quotient.mk _ (algebraMap R (pComp n R) x)) =
      Ideal.Quotient.mk _ x := by
  rw [completionLevel, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact (AdicCompletion.quotientMapPowAlgEquiv_mk (I := pIdeal n R) _ k
    (AdicCompletion.of _ R x)).trans (AdicCompletion.evalₐ_of _ k x)

private def tensorLevel (k : ℕ) :
    (pComp n R₀) ⧸ (pIdeal n (pComp n R₀)) ^ k ≃+* (V ⧸ (pIdeal n V) ^ k) ⊗[ℤ] D :=
  (completionLevel n R₀ k).trans <|
    (Ideal.quotEquivOfEq (by rw [Ideal.map_pow, map_pIdeal])).trans
      (Algebra.TensorProduct.quotientTensorEquiv (R := ℤ) ℤ D V ((pIdeal n V) ^ k)).symm.toRingEquiv

private theorem tensorLevel_apply (k : ℕ) (v : V) (a : D) :
    tensorLevel n V D k (Ideal.Quotient.mk _
      (algebraMap R₀ (pComp n R₀) (v ⊗ₜ[ℤ] a))) = Ideal.Quotient.mk _ v ⊗ₜ[ℤ] a := by
  rw [tensorLevel, RingEquiv.trans_apply, completionLevel_apply, RingEquiv.trans_apply,
    Ideal.quotEquivOfEq_mk]
  exact Algebra.TensorProduct.quotientTensorEquiv_symm_apply_tmul ℤ D V _ v a

private def tensorAway (V : Type) [CommRing V] {D : Type} [CommRing D] (f : D)
    (E : Type) [CommRing E] [Algebra D E] [IsLocalization.Away f E] :
    V ⊗[ℤ] E ≃+* Localization.Away ((1 : V) ⊗ₜ[ℤ] f) :=
  (IsLocalization.Away.tensorProductEquivTMulRight ℤ V f E).toRingEquiv

private theorem tensorAway_apply (V : Type) [CommRing V] {D : Type} [CommRing D] (f : D)
    (E : Type) [CommRing E] [Algebra D E] [IsLocalization.Away f E] (v : V) (a : D) :
    tensorAway V f E (v ⊗ₜ[ℤ] algebraMap D E a) = algebraMap (V ⊗[ℤ] D) _ (v ⊗ₜ[ℤ] a) :=
  IsLocalization.Away.tensorProductEquivTMulRight_tmul D f E v a

end Completion

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "Model" A:max => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A)
local notation "Fibre" A:max => GenericRing p.val (Model A)
local notation "Raw" A:max =>
  𝒪[c.C] ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj (A : SmoothZ))
local notation "Residue" k:max => 𝒪[c.C] ⧸ (pIdeal p.val 𝒪[c.C]) ^ k

section Models

variable {A A' A'' : SmoothZ}

/-- The action of the period specialization on integral models. -/
@[expose] def modelMap (u : A ⟶ A') : Model A →+* Model A' :=
  ((qTarget (.period c)).map u).hom.toRingHom

theorem modelMap_id (A : SmoothZ) : modelMap c (𝟙 A) = RingHom.id (Model A) := by
  rw [modelMap, CategoryTheory.Functor.map_id]
  rfl

theorem modelMap_comp (u : A ⟶ A') (v : A' ⟶ A'') :
    modelMap c (u ≫ v) = (modelMap c v).comp (modelMap c u) := by
  rw [modelMap, Functor.map_comp]
  rfl

/-- The map from the uncompleted tensor product into the period model. -/
@[expose] def modelTensor (A : SmoothZ) : Raw A →+* Model A :=
  algebraMap (Raw A) (pComp p.val (Raw A))

theorem modelMap_tmul (u : A ⟶ A') (v : 𝒪[c.C]) (a : A.obj) :
    modelMap c u (modelTensor c A (v ⊗ₜ[ℤ] a)) =
      modelTensor c A' (v ⊗ₜ[ℤ] u.hom.hom a) := by
  exact AdicCompletion.mapₐ_of ((qScalarExtension (.period c)).map u).hom
    (preserves_p p.val _) (v ⊗ₜ[ℤ] a)

/-- A function on A viewed in its completed scalar extension. -/
@[expose] def modelFunction (A : SmoothZ) : A.obj →+* Model A :=
  (modelTensor c A).comp Algebra.TensorProduct.includeRight.toRingHom

theorem modelMap_function (u : A ⟶ A') (f : A.obj) :
    modelMap c u (modelFunction c A f) = modelFunction c A' (u.hom.hom f) :=
  modelMap_tmul c u 1 f

/-- Reduction of the completed model modulo pᵏ removes the completion. -/
def modelLevel (A : SmoothZ) (k : ℕ) :
    (Model A) ⧸ (pIdeal p.val (Model A)) ^ k ≃+* (Residue k) ⊗[ℤ] A.obj :=
  tensorLevel p.val 𝒪[c.C] A.obj k

theorem modelLevel_tmul (A : SmoothZ) (k : ℕ) (v : 𝒪[c.C]) (a : A.obj) :
    modelLevel c A k (Ideal.Quotient.mk _ (modelTensor c A (v ⊗ₜ[ℤ] a))) =
      Ideal.Quotient.mk _ v ⊗ₜ[ℤ] a :=
  tensorLevel_apply p.val 𝒪[c.C] A.obj k v a

/-- At each level, the reduction of the localized model is the localization
of the reduced tensor product at 1 ⊗ f. -/
def awayLevel (A : SmoothZ) (f : A.obj) (k : ℕ) :
    (Model (smoothAway A f)) ⧸ (pIdeal p.val (Model (smoothAway A f))) ^ k ≃+*
      Localization.Away ((1 : Residue k) ⊗ₜ[ℤ] f) :=
  (modelLevel c (smoothAway A f) k).trans
    (tensorAway (Residue k) f (Localization.Away f))

theorem awayLevel_tmul (A : SmoothZ) (f : A.obj) (k : ℕ) (v : 𝒪[c.C]) (a : A.obj) :
    awayLevel c A f k (Ideal.Quotient.mk _
      (modelMap c (toAway A f) (modelTensor c A (v ⊗ₜ[ℤ] a)))) =
      algebraMap ((Residue k) ⊗[ℤ] A.obj) _ (Ideal.Quotient.mk _ v ⊗ₜ[ℤ] a) := by
  rw [modelMap_tmul]
  exact (congrArg (tensorAway (Residue k) f (Localization.Away f))
    (modelLevel_tmul c (smoothAway A f) k v ((toAway A f).hom.hom a))).trans
      (tensorAway_apply (Residue k) f (Localization.Away f) _ a)

end Models

section Extension

private theorem tensor_ext {V D T : Type} [CommRing V] [CommRing D] [CommRing T]
    {u v : V ⊗[ℤ] D →+* T} (h : ∀ x y, u (x ⊗ₜ[ℤ] y) = v (x ⊗ₜ[ℤ] y)) : u = v := by
  apply Algebra.TensorProduct.ringHom_ext
  · exact RingHom.ext fun x => h x 1
  · exact RingHom.ext fun y => h 1 y

private theorem localized_ext {R V D T : Type} [CommRing R] [CommRing V] [CommRing D]
    [CommRing T] {f : D} (e : R ≃+* Localization.Away ((1 : V) ⊗ₜ[ℤ] f))
    {u v : R →+* T} (h : ∀ x y, u (e.symm (algebraMap (V ⊗[ℤ] D) _ (x ⊗ₜ[ℤ] y))) =
      v (e.symm (algebraMap (V ⊗[ℤ] D) _ (x ⊗ₜ[ℤ] y)))) : u = v := by
  have he : u.comp e.symm.toRingHom = v.comp e.symm.toRingHom :=
    IsLocalization.ringHom_ext (.powers ((1 : V) ⊗ₜ[ℤ] f)) (tensor_ext h)
  apply RingHom.ext
  intro z
  obtain ⟨w, rfl⟩ := e.symm.surjective z
  exact RingHom.congr_fun he w

variable (A : SmoothZ) (f : A.obj) {T : Type} [CommRing T]

/-- Maps from the completed localized model to a p-complete ring are
determined by the original model. At every level this is ordinary
localization of the reduced scalar extension. -/
theorem modelAway_ext [IsAdicComplete (pIdeal p.val T) T]
    {u v : Model (smoothAway A f) →+* T}
    (h : ∀ b, u (modelMap c (toAway A f) b) = v (modelMap c (toAway A f) b)) : u = v := by
  apply level_ext p.val
  intro k
  apply localized_ext (awayLevel c A f k)
  intro x a
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← awayLevel_tmul, RingEquiv.symm_apply_apply, reduceMap, reduceMap,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk, h]

theorem modelAway_unit : IsUnit (modelMap c (toAway A f) (modelFunction c A f)) := by
  rw [modelMap_function]
  exact (toAway_unit A f).map (modelFunction c _)

private theorem model_ext [IsAdicComplete (pIdeal p.val T) T] {u v : Model A →+* T}
    (h : ∀ x a, u (modelTensor c A (x ⊗ₜ[ℤ] a)) = v (modelTensor c A (x ⊗ₜ[ℤ] a))) :
    u = v :=
  pComp_ext p.val (R := Raw A) (fun a => RingHom.congr_fun
    (tensor_ext (u := u.comp (modelTensor c A)) (v := v.comp (modelTensor c A)) h) a)

private def rawAwayLift (u : Model A →+* T) (h : IsUnit (u (modelFunction c A f))) :
    Raw (smoothAway A f) →+* T :=
  (IsLocalization.Away.lift (S := Localization.Away ((1 : 𝒪[c.C]) ⊗ₜ[ℤ] f))
    ((1 : 𝒪[c.C]) ⊗ₜ[ℤ] f) (g := u.comp (modelTensor c A)) h).comp
      (tensorAway 𝒪[c.C] f (Localization.Away f)).toRingHom

private theorem rawAwayLift_apply (u : Model A →+* T) (h : IsUnit (u (modelFunction c A f)))
    (x : 𝒪[c.C]) (a : A.obj) :
    rawAwayLift c A f u h (x ⊗ₜ[ℤ] (toAway A f).hom.hom a) =
      u (modelTensor c A (x ⊗ₜ[ℤ] a)) := by
  let l := IsLocalization.Away.lift (S := Localization.Away ((1 : 𝒪[c.C]) ⊗ₜ[ℤ] f))
    ((1 : 𝒪[c.C]) ⊗ₜ[ℤ] f) (g := u.comp (modelTensor c A)) h
  exact (congrArg l (tensorAway_apply 𝒪[c.C] f (Localization.Away f) x a)).trans
    (IsLocalization.Away.lift_eq ((1 : 𝒪[c.C]) ⊗ₜ[ℤ] f) (g := u.comp (modelTensor c A)) h _)

/-- Extension from the original model when the image of f is invertible. -/
def modelAwayLift [IsAdicComplete (pIdeal p.val T) T]
    (u : Model A →+* T) (h : IsUnit (u (modelFunction c A f))) :
    Model (smoothAway A f) →+* T :=
  pLift p.val (rawAwayLift c A f u h)

theorem modelAwayLift_apply [IsAdicComplete (pIdeal p.val T) T]
    (u : Model A →+* T) (h : IsUnit (u (modelFunction c A f))) (b : Model A) :
    modelAwayLift c A f u h (modelMap c (toAway A f) b) = u b := by
  refine RingHom.congr_fun (model_ext c A
    (u := (modelAwayLift c A f u h).comp (modelMap c (toAway A f))) (v := u) ?_) b
  intro x a
  rw [RingHom.comp_apply, modelMap_tmul]
  exact (pLift_apply p.val (rawAwayLift c A f u h) _).trans (rawAwayLift_apply c A f u h x a)

end Extension

section Formal

variable (A : SmoothZ) (f : A.obj)

local notation "s" => modelFunction c A f
local notation "L" => Localization.Away s
local notation "C" => pComp p.val L

/-- The canonical map from B into its completed localization at f. -/
@[expose] def formalRestriction : Model A →+* C :=
  (algebraMap L C).comp (algebraMap (Model A) L)

theorem formalRestriction_unit : IsUnit (formalRestriction c A f s) :=
  (IsLocalization.Away.algebraMap_isUnit (S := L) s).map (algebraMap L C)

/-- The formal localization of B has the same universal property among
p-complete rings as the period model of the smooth localization. -/
theorem formalRestriction_ext {T : Type} [CommRing T] [IsAdicComplete (pIdeal p.val T) T]
    {u v : C →+* T}
    (h : ∀ b, u (formalRestriction c A f b) = v (formalRestriction c A f b)) : u = v := by
  have he : u.comp (algebraMap L C) = v.comp (algebraMap L C) :=
    IsLocalization.ringHom_ext (.powers s) (RingHom.ext h)
  exact pComp_ext p.val (RingHom.congr_fun he)

private def formalToModel : C →+* Model (smoothAway A f) :=
  have := affineModel_complete c (smoothAway A f)
  pLift p.val (IsLocalization.Away.lift s (modelAway_unit c A f))

private theorem formalToModel_apply (b : Model A) :
    formalToModel c A f (formalRestriction c A f b) = modelMap c (toAway A f) b := by
  have := affineModel_complete c (smoothAway A f)
  exact (pLift_apply p.val (IsLocalization.Away.lift (S := L) s (modelAway_unit c A f))
    (algebraMap (Model A) L b)).trans (IsLocalization.Away.lift_eq _ _ _)

private def modelToFormal : Model (smoothAway A f) →+* C :=
  have := complete_pComp p.val L
  modelAwayLift c A f (formalRestriction c A f) (formalRestriction_unit c A f)

private theorem modelToFormal_apply (b : Model A) :
    modelToFormal c A f (modelMap c (toAway A f) b) = formalRestriction c A f b :=
  have := complete_pComp p.val L
  modelAwayLift_apply c A f (formalRestriction c A f) (formalRestriction_unit c A f) b

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The completed model of A[1/f]
is canonically the p-adic completion of B[1/f]. -/
def formalModelEquiv : C ≃+* Model (smoothAway A f) :=
  RingEquiv.ofRingHom (formalToModel c A f) (modelToFormal c A f)
    (by
      have := affineModel_complete c (smoothAway A f)
      apply modelAway_ext c A f
      intro b
      rw [RingHom.comp_apply, modelToFormal_apply, formalToModel_apply, RingHom.id_apply])
    (by
      have := complete_pComp p.val L
      apply formalRestriction_ext c A f
      intro b
      rw [RingHom.comp_apply, formalToModel_apply, modelToFormal_apply, RingHom.id_apply])

theorem formalModelEquiv_apply (b : Model A) :
    formalModelEquiv c A f (formalRestriction c A f b) = modelMap c (toAway A f) b :=
  formalToModel_apply c A f b

theorem formalModelEquiv_symm_apply (b : Model A) :
    (formalModelEquiv c A f).symm (modelMap c (toAway A f) b) = formalRestriction c A f b :=
  modelToFormal_apply c A f b

end Formal

section GenericMaps

variable {B E : Type} [CommRing B] [CommRing E] [TopologicalSpace E]
  [IsTopologicalRing E] [IsHuberRing E] (n : ℕ) (Y : Chart E)

private theorem generic_continuous (hn : IsPseudoUniformizer (n : E))
    (u : GenericRing n B →+* E)
    (hu : ∀ b, u (algebraMap B (GenericRing n B) b) ∈ Y.presentation.ringOfDefinition) :
    Continuous u := by
  apply continuous_of_continuousAt_zero u
  rw [ContinuousAt, map_zero]
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨k, hk⟩ := Y.presentation.isBounded_ringOfDefinition.exists_pow_mul_subset
    hn.isTopologicallyNilpotent hU
  refine (GenericRing.basis n B).mem_iff.mpr ⟨k, trivial, fun z hz => ?_⟩
  obtain ⟨b, rfl⟩ := mem_awayNhd.mp hz
  rw [Set.mem_preimage, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast]
  exact hk ⟨_, rfl, _, hu b, rfl⟩

private theorem generic_plus (u : GenericRing n B →+* E)
    (hu : ∀ b, u (algebraMap B (GenericRing n B) b) ∈ Y.presentation.ringOfDefinition)
    (z : GenericRing n B) (hz : z ∈ (GenericRing.pair n B).plus) : u z ∈ Y.pair.plus := by
  let S := (GenericRing.presentation n B).ringOfDefinition
  have h : ∀ a ∈ S, u a ∈ Y.pair.plus := by
    rw [show S = _ from GenericRing.presentation_ring n B]
    rintro _ ⟨b, rfl⟩
    exact Y.le_plus (hu b)
  have hi : IsIntegral S z := hz
  apply Subring.isIntegrallyClosedIn_iff.mp Y.pair.isRingOfIntegralElements.isIntegrallyClosedIn
  exact hi.map_of_comp_eq (u.restrict S Y.pair.plus h) u (RingHom.ext fun _ => rfl)

/-- A map into a ring of definition extends to the Tate ring whenever the
image of p is a pseudouniformizer. -/
private def genericLift (hn : IsPseudoUniformizer (n : E))
    (u : B →+* E) (hu : ∀ b, u b ∈ Y.presentation.ringOfDefinition) :
    Huber.Pair.Hom (GenericRing.pair n B) Y.pair :=
  let h : IsUnit (u (n : B)) := by rw [map_natCast]; exact hn.isUnit
  let l := IsLocalization.Away.lift (S := GenericRing n B) (n : B) h
  have hl : ∀ b, l (algebraMap B (GenericRing n B) b) ∈ Y.presentation.ringOfDefinition :=
    fun b => (IsLocalization.Away.lift_eq (S := GenericRing n B) _ h b).symm ▸ hu b
  ⟨l, generic_continuous n Y hn l hl, generic_plus n Y l hl⟩

private theorem genericLift_apply (hn : IsPseudoUniformizer (n : E))
    (u : B →+* E) (hu : ∀ b, u b ∈ Y.presentation.ringOfDefinition) (b : B) :
    (genericLift n Y hn u hu).toRingHom (algebraMap B (GenericRing n B) b) = u b :=
  IsLocalization.Away.lift_eq (S := GenericRing n B) (n : B) (g := u)
    (by rw [map_natCast]; exact hn.isUnit) b

end GenericMaps

section Functoriality

variable {A A' A'' : SmoothZ}

/-- The morphism of generic Huber pairs induced by a smooth algebra map. -/
def affineMap (u : A ⟶ A') : Huber.Pair.Hom (affinePair c A) (affinePair c A') :=
  genericLift p.val (chart c A') (affinePair_pseudoUniformizer c A')
    ((coefficient c A').comp (modelMap c u)) (fun _ => coefficient_mem c A' _)

theorem affineMap_apply (u : A ⟶ A') (b : Model A) :
    (affineMap c u).toRingHom (coefficient c A b) = coefficient c A' (modelMap c u b) :=
  genericLift_apply p.val (chart c A') (affinePair_pseudoUniformizer c A')
    ((coefficient c A').comp (modelMap c u)) (fun _ => coefficient_mem c A' _) b

theorem affineMap_ext {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    [IsHuberRing E] {Y : Huber.Pair E} {u v : Huber.Pair.Hom (affinePair c A) Y}
    (h : ∀ b, u.toRingHom (coefficient c A b) = v.toRingHom (coefficient c A b)) : u = v :=
  Huber.Pair.Hom.ext (IsLocalization.ringHom_ext (.powers (p.val : Model A)) (RingHom.ext h))

theorem affineMap_id (A : SmoothZ) : affineMap c (𝟙 A) = Huber.Pair.Hom.id (affinePair c A) := by
  apply affineMap_ext c
  intro b
  rw [affineMap_apply, modelMap_id, Huber.Pair.Hom.toRingHom_id, RingHom.id_apply,
    RingHom.id_apply]

theorem affineMap_comp (u : A ⟶ A') (v : A' ⟶ A'') :
    affineMap c (u ≫ v) = (affineMap c v).comp (affineMap c u) := by
  apply affineMap_ext c
  intro b
  rw [Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply, affineMap_apply, affineMap_apply,
    affineMap_apply, modelMap_comp, RingHom.comp_apply]

end Functoriality

namespace Chart

variable {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsHuberRing D] (X : Chart D) (s : D)

local notation "Loc" => ratLoc (Chart.presentation X) {1} s (denominator X s)

/-- The localized chart retains the presentation used in the completion. -/
@[expose] def localizedChart : Chart Loc where
  pair := X.localizedPair s
  presentation := X.localizedPresentation s
  le_plus := X.localized_le_plus s

/-- The integral target of the formal comparison is the closure of the
localized ring of definition in the separated completion. -/
theorem localizedPresentation_ring :
    let T : Finset D := {1}
    let L := Localization.Away s
    letI := X.presentation.locUniformSpace T s L (X.denominator s)
    letI := X.presentation.isUniformAddGroup_locUniformSpace T s L (X.denominator s)
    letI := X.presentation.isTopologicalRing_locUniformSpace T s L (X.denominator s)
    (X.localizedPresentation s).ringOfDefinition =
      (X.presentation.localizationUniform T s L (X.denominator s)).completionRingOfDefinition :=
  X.presentation.completionLocalization_ringOfDefinition _ _ _ (X.denominator s)

/-- A continuous map out of the completed rational ring is determined on D. -/
theorem localized_ext {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    [IsHuberRing E] [T2Space E] {Y : Huber.Pair E}
    {g h : Huber.Pair.Hom (X.localizedPair s) Y}
    (he : g.comp (X.restrictMap s) = h.comp (X.restrictMap s)) : g = h := by
  have he' := congrArg Huber.Pair.Hom.toRingHom he
  rw [Huber.Pair.Hom.toRingHom_comp, Huber.Pair.Hom.toRingHom_comp, restrictMap_eq,
    algebraMap_ratLoc] at he'
  exact Huber.Pair.Hom.ext
    (X.presentation.completion_locTopology_ringHom_ext_of_continuous _ _ _ (X.denominator s)
      g.toRingHom h.toRingHom g.continuous_toRingHom h.continuous_toRingHom he')

section Extension

variable {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
  [NonarchimedeanRing E] [IsHuberRing E] [CompleteSpace E] [T0Space E]
  (Y : Chart E) (φ : Huber.Pair.Hom X.pair Y.pair)

local notation "L" => Localization.Away s
local notation "T" => (({1} : Finset D) : Set D)
local notation "ι" => PairOfDefinition.toCompletionLoc (Chart.presentation X) T s L (denominator X s)

/-- The closed target lattice contains the closure of the algebra generated
by the source lattice and the inverse. -/
private theorem lift_mem_definition (g : Loc →+* E) (hg : Continuous g)
    (he : g.comp ι = φ.toRingHom)
    (hφ : ∀ a ∈ X.presentation.ringOfDefinition, φ.toRingHom a ∈ Y.presentation.ringOfDefinition)
    (hi : ∀ a, a * φ.toRingHom s = 1 → a ∈ Y.presentation.ringOfDefinition) :
    (X.localizedPresentation s).ringOfDefinition ≤ Y.presentation.ringOfDefinition.comap g := by
  let := X.presentation.locUniformSpace T s L (X.denominator s)
  have := X.presentation.isUniformAddGroup_locUniformSpace T s L (X.denominator s)
  have := X.presentation.isTopologicalRing_locUniformSpace T s L (X.denominator s)
  have hc : IsClosed (Y.presentation.ringOfDefinition : Set E) :=
    Y.presentation.ringOfDefinition.toAddSubgroup.isClosed_of_isOpen
      Y.presentation.isOpen_ringOfDefinition
  have hle : X.presentation.locSubring T s L ≤
      Y.presentation.ringOfDefinition.comap (g.comp UniformSpace.Completion.coeRingHom) := by
    apply (X.presentation.locSubring_le_iff T s L).mpr
    constructor
    · intro a ha
      have he' := RingHom.congr_fun he a
      rw [RingHom.comp_apply, PairOfDefinition.toCompletionLoc_apply] at he'
      rw [Subring.mem_comap, RingHom.comp_apply]
      exact (congrArg (fun z => z ∈ Y.presentation.ringOfDefinition) he').mpr (hφ a ha)
    · intro t ht
      obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp ht)
      apply hi
      have hm := X.presentation.map_divBy_mul_toCompletionLoc T s L (X.denominator s) 1 g
      rw [← RingHom.comp_apply g ι, he, map_one, map_one] at hm
      exact hm
  intro z hz
  rw [localizedPresentation_ring, PairOfDefinition.mem_completionRingOfDefinition_iff,
    PairOfDefinition.localizationUniform_ringOfDefinition] at hz
  refine closure_minimal ?_ (hc.preimage hg) hz
  rintro _ ⟨a, ha, rfl⟩
  exact hle ha

private theorem lift_mem_plus (g : Loc →+* E) (hg : Continuous g)
    (he : g.comp ι = φ.toRingHom)
    (hi : ∀ a, a * φ.toRingHom s = 1 → a ∈ Y.presentation.ringOfDefinition) :
    (X.localizedPair s).plus ≤ Y.pair.plus.comap g := by
  let := X.presentation.locUniformSpace T s L (X.denominator s)
  have := X.presentation.isUniformAddGroup_locUniformSpace T s L (X.denominator s)
  have := X.presentation.isTopologicalRing_locUniformSpace T s L (X.denominator s)
  have := Y.pair.isRingOfIntegralElements.isIntegrallyClosedIn
  have hc : IsClosed (Y.pair.plus : Set E) :=
    Y.pair.plus.toAddSubgroup.isClosed_of_isOpen Y.pair.isRingOfIntegralElements.isOpen
  rw [localizedPair, PairOfDefinition.rationalLocalizationPair_plus]
  refine X.presentation.completedPlusSubring_le_comap _ _ _ _ (X.denominator s) hc hg ?_ ?_
  · intro a ha
    rw [← RingHom.comp_apply, he]
    exact φ.map_mem_plus a ha
  · intro t ht
    obtain rfl := Finset.mem_singleton.mp ht
    apply Y.le_plus
    apply hi
    have hm := X.presentation.map_divBy_mul_toCompletionLoc T s L (X.denominator s) 1 g
    rw [← RingHom.comp_apply g ι, he, map_one, map_one] at hm
    exact hm

/-- The universal property with control of the ring of definition as well
as the plus ring. The denominator must have an inverse in the target lattice. -/
theorem exists_localizedLift
    (hφ : ∀ a ∈ X.presentation.ringOfDefinition, φ.toRingHom a ∈ Y.presentation.ringOfDefinition)
    (hi : ∃ y ∈ Y.presentation.ringOfDefinition, y * φ.toRingHom s = 1) :
    ∃ g : Huber.Pair.Hom (X.localizedPair s) Y.pair,
      g.comp (X.restrictMap s) = φ ∧
      (X.localizedPresentation s).ringOfDefinition ≤
        Y.presentation.ringOfDefinition.comap g.toRingHom := by
  obtain ⟨y, hy, he⟩ := hi
  have hs : IsUnit (φ.toRingHom s) := isUnit_iff_exists_inv'.mpr ⟨y, he⟩
  have hinv : ∀ a, a * φ.toRingHom s = 1 → a ∈ Y.presentation.ringOfDefinition :=
    fun a ha => (hs.mul_left_inj.mp (ha.trans he.symm) : a = y).symm ▸ hy
  have hp : ∀ t ∈ ({1} : Finset D), IsPowerBounded (φ.toRingHom t * ↑hs.unit⁻¹) := by
    intro t ht
    obtain rfl := Finset.mem_singleton.mp ht
    rw [map_one, one_mul]
    exact Y.pair.isRingOfIntegralElements.isPowerBounded_of_mem (Y.le_plus (hinv _ hs.val_inv_mul))
  obtain ⟨g, ⟨hg, hgφ⟩, _⟩ := X.presentation.existsUnique_continuous_ringHom_completion_locTopology
    {1} s L (X.denominator s) φ.continuous_toRingHom.continuousAt hs hp
  refine ⟨⟨g, hg, fun _ ha => X.lift_mem_plus s Y φ g hg hgφ hinv ha⟩, ?_,
    X.lift_mem_definition s Y φ g hg hgφ hφ hinv⟩
  apply Huber.Pair.Hom.ext
  rw [Huber.Pair.Hom.toRingHom_comp, restrictMap_eq, algebraMap_ratLoc]
  exact hgφ

end Extension
end Chart

section Principal

variable (A : SmoothZ) (f : A.obj)

local notation "Af" => smoothAway A f
local notation "s" => modelFunction c A f
local notation "d" => coefficient c A s
local notation "X" => chart c A
local notation "Y" => chart c Af
local notation "P" => Chart.localizedPair X d
local notation "I" => PairOfDefinition.ringOfDefinition (principalPresentation c A s)
local notation "Loc" => ratLoc (Chart.presentation X) {1} d (Chart.denominator X d)

/-- The integral comparison is the previously constructed formal map,
after the identification with the completed localized model. -/
def modelToPrincipal : Model Af →+* I :=
  (principalFormalMap c A s).comp (formalModelEquiv c A f).symm.toRingHom

theorem modelToPrincipal_apply (b : Model A) :
    (modelToPrincipal c A f (modelMap c (toAway A f) b)).val =
      (principalMap c A s).toRingHom (coefficient c A b) := by
  rw [modelToPrincipal, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, formalModelEquiv_symm_apply]
  exact principalFormalMap_apply c A s b

private theorem localized_pseudoUniformizer : IsPseudoUniformizer (p.val : Loc) := by
  have h := (affinePair_pseudoUniformizer c A).map (principalMap c A s).continuous_toRingHom
  rwa [map_natCast] at h

/-- The generic fibre of A[1/f] maps in ring variance to the rational chart. -/
def toPrincipal : Huber.Pair.Hom (affinePair c Af) P :=
  genericLift p.val ((X).localizedChart d) (localized_pseudoUniformizer c A f)
    ((I).subtype.comp (modelToPrincipal c A f)) (fun b => (modelToPrincipal c A f b).property)

theorem toPrincipal_apply (b : Model Af) :
    (toPrincipal c A f).toRingHom (coefficient c Af b) = (modelToPrincipal c A f b).val :=
  genericLift_apply p.val ((X).localizedChart d) (localized_pseudoUniformizer c A f)
    ((I).subtype.comp (modelToPrincipal c A f)) (fun x => (modelToPrincipal c A f x).property) b

theorem toPrincipal_comp :
    (toPrincipal c A f).comp (affineMap c (toAway A f)) = principalMap c A s := by
  apply affineMap_ext c
  intro b
  rw [Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply, affineMap_apply, toPrincipal_apply,
    modelToPrincipal_apply]

private theorem exists_fromPrincipal :
    ∃ g : Huber.Pair.Hom P (affinePair c Af),
      g.comp (principalMap c A s) = affineMap c (toAway A f) ∧
      I ≤ (coefficient c Af).range.comap g.toRingHom := by
  have hY : (Y).presentation.ringOfDefinition = (coefficient c Af).range :=
    GenericRing.presentation_ring p.val (Model Af)
  rw [← hY]
  apply (X).exists_localizedLift d Y (affineMap c (toAway A f))
  · rw [show (X).presentation.ringOfDefinition = (coefficient c A).range from
      GenericRing.presentation_ring p.val (Model A)]
    rintro _ ⟨a, rfl⟩
    rw [affineMap_apply]
    exact coefficient_mem c Af _
  · obtain ⟨y, hy⟩ := isUnit_iff_exists_inv'.mp (modelAway_unit c A f)
    refine ⟨coefficient c Af y, coefficient_mem c Af y, ?_⟩
    rw [affineMap_apply, ← map_mul, hy, map_one]

/-- The inverse comparison, extending the analytic restriction by the
universal property of the completed rational localization. -/
def fromPrincipal : Huber.Pair.Hom P (affinePair c Af) :=
  (exists_fromPrincipal c A f).choose

theorem fromPrincipal_comp :
    (fromPrincipal c A f).comp (principalMap c A s) = affineMap c (toAway A f) :=
  (exists_fromPrincipal c A f).choose_spec.1

theorem fromPrincipal_mem (b : I) :
    (fromPrincipal c A f).toRingHom b.val ∈ (coefficient c Af).range :=
  (exists_fromPrincipal c A f).choose_spec.2 b.property

theorem toPrincipal_fromPrincipal :
    (toPrincipal c A f).comp (fromPrincipal c A f) = Huber.Pair.Hom.id P := by
  apply (X).localized_ext d
  rw [Huber.Pair.Hom.comp_assoc, Huber.Pair.Hom.id_comp]
  exact (congrArg ((toPrincipal c A f).comp) (fromPrincipal_comp c A f)).trans
    (toPrincipal_comp c A f)

private def coefficientEquiv : Model A ≃+* (coefficient c A).range :=
  RingEquiv.ofBijective (coefficient c A).rangeRestrict
    ⟨fun _ _ h => affineModel_injective c A (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

private def principalToModel : I →+* Model Af :=
  (coefficientEquiv c Af).symm.toRingHom.comp
    (((fromPrincipal c A f).toRingHom.comp (I).subtype).codRestrict (coefficient c Af).range
      (fromPrincipal_mem c A f))

private theorem principalToModel_apply (b : I) :
    coefficient c Af (principalToModel c A f b) = (fromPrincipal c A f).toRingHom b.val :=
  congrArg Subtype.val ((coefficientEquiv c Af).apply_symm_apply
    ⟨_, fromPrincipal_mem c A f b⟩)

private theorem principalToModel_left :
    (principalToModel c A f).comp (modelToPrincipal c A f) = RingHom.id (Model Af) := by
  have := affineModel_complete c Af
  apply modelAway_ext c A f
  intro b
  apply affineModel_injective c Af
  have h := congrArg Huber.Pair.Hom.toRingHom (fromPrincipal_comp c A f)
  rw [Huber.Pair.Hom.toRingHom_comp] at h
  rw [RingHom.comp_apply, RingHom.id_apply]
  exact (principalToModel_apply c A f _).trans
    ((congrArg (fromPrincipal c A f).toRingHom (modelToPrincipal_apply c A f b)).trans
      ((RingHom.congr_fun h (coefficient c A b)).trans (affineMap_apply c (toAway A f) b)))

private theorem principalToModel_right :
    (modelToPrincipal c A f).comp (principalToModel c A f) = RingHom.id I := by
  apply RingHom.ext
  intro b
  apply Subtype.ext
  rw [RingHom.comp_apply, ← toPrincipal_apply, principalToModel_apply]
  have h := congrArg Huber.Pair.Hom.toRingHom (toPrincipal_fromPrincipal c A f)
  rw [Huber.Pair.Hom.toRingHom_comp, Huber.Pair.Hom.toRingHom_id] at h
  exact RingHom.congr_fun h b.val

/-- The completed model of the smooth open is the ring of definition
of the completed rational localization. -/
def principalModelEquiv : Model Af ≃+* I :=
  RingEquiv.ofRingHom (modelToPrincipal c A f) (principalToModel c A f)
    (principalToModel_right c A f) (principalToModel_left c A f)

theorem principalModelEquiv_apply (b : Model Af) :
    (principalModelEquiv c A f b).val = (toPrincipal c A f).toRingHom (coefficient c Af b) :=
  (toPrincipal_apply c A f b).symm

/-- The map on completed formal localizations from GenericAffine is an isomorphism. -/
def principalFormalEquiv : pComp p.val (Localization.Away s) ≃+* I :=
  (formalModelEquiv c A f).trans (principalModelEquiv c A f)

theorem principalFormalEquiv_apply (b : pComp p.val (Localization.Away s)) :
    principalFormalEquiv c A f b = principalFormalMap c A s b := by
  exact congrArg (principalFormalMap c A s) ((formalModelEquiv c A f).symm_apply_apply b)

/-- The formal and smooth comparisons give the same integral coefficients. -/
theorem principalFormalMap_eq (b : pComp p.val (Localization.Away s)) :
    principalFormalMap c A s b = principalModelEquiv c A f (formalModelEquiv c A f b) :=
  (principalFormalEquiv_apply c A f b).symm

theorem principalFormalMap_bijective : Function.Bijective (principalFormalMap c A s) := by
  rw [← funext (principalFormalEquiv_apply c A f)]
  exact (principalFormalEquiv c A f).bijective

theorem fromPrincipal_toPrincipal :
    (fromPrincipal c A f).comp (toPrincipal c A f) =
      Huber.Pair.Hom.id (affinePair c Af) := by
  apply affineMap_ext c
  intro b
  rw [Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply, toPrincipal_apply,
    ← principalToModel_apply, Huber.Pair.Hom.toRingHom_id, RingHom.id_apply]
  exact congrArg (coefficient c Af) (RingHom.congr_fun (principalToModel_left c A f) b)

/-- The Tate ring comparison with the actual ring of the rational localization. -/
def principalTateEquiv : Fibre Af ≃+* Loc :=
  RingEquiv.ofRingHom (toPrincipal c A f).toRingHom (fromPrincipal c A f).toRingHom
    (by
      rw [← Huber.Pair.Hom.toRingHom_comp, toPrincipal_fromPrincipal,
        Huber.Pair.Hom.toRingHom_id])
    (by
      rw [← Huber.Pair.Hom.toRingHom_comp, fromPrincipal_toPrincipal,
        Huber.Pair.Hom.toRingHom_id])

theorem principalTateEquiv_apply (x : Fibre Af) :
    principalTateEquiv c A f x = (toPrincipal c A f).toRingHom x := by rfl

/-- On the formal localization the Tate equivalence induces exactly the
formal coefficient map, after the completed base change comparison. -/
theorem principalTateEquiv_formal (b : pComp p.val (Localization.Away s)) :
    principalTateEquiv c A f (coefficient c Af (formalModelEquiv c A f b)) =
      (principalFormalMap c A s b).val := by
  rw [principalFormalMap_eq, principalModelEquiv_apply, principalTateEquiv_apply]

theorem principalTateEquiv_continuous :
    Continuous (principalTateEquiv c A f) ∧ Continuous (principalTateEquiv c A f).symm :=
  ⟨(toPrincipal c A f).continuous_toRingHom, (fromPrincipal c A f).continuous_toRingHom⟩

theorem principalTateEquiv_plus (x : Fibre Af) :
    principalTateEquiv c A f x ∈ (P).plus ↔ x ∈ (affinePair c Af).plus := by
  refine ⟨fun hx => ?_, (toPrincipal c A f).map_mem_plus x⟩
  have h : (principalTateEquiv c A f).symm (principalTateEquiv c A f x) ∈
      (affinePair c Af).plus := (fromPrincipal c A f).map_mem_plus _ hx
  rwa [RingEquiv.symm_apply_apply] at h

private def spectrumEquiv : spa (affinePair c Af).plus ≃ₜ spa (P).plus where
  toFun := (fromPrincipal c A f).spaComap
  invFun := (toPrincipal c A f).spaComap
  continuous_toFun := (fromPrincipal c A f).continuous_spaComap
  continuous_invFun := (toPrincipal c A f).continuous_spaComap
  left_inv x := by
    have h := Huber.Pair.Hom.spaComap_comp (fromPrincipal c A f) (toPrincipal c A f)
    rw [fromPrincipal_toPrincipal, Huber.Pair.Hom.spaComap_id] at h
    exact congrFun h.symm x
  right_inv x := by
    have h := Huber.Pair.Hom.spaComap_comp (toPrincipal c A f) (fromPrincipal c A f)
    rw [toPrincipal_fromPrincipal, Huber.Pair.Hom.spaComap_id] at h
    exact congrFun h.symm x

/-- The generic fibre of the smooth localization is homeomorphic to the
principal domain, by the map induced by the original smooth restriction. -/
def smoothAwayHomeomorph :
    spa (affinePair c Af).plus ≃ₜ ↥(principalDomain c A s) :=
  (spectrumEquiv c A f).trans (principalHomeomorph c A s)

theorem smoothAwayHomeomorph_apply (x : spa (affinePair c Af).plus) :
    (smoothAwayHomeomorph c A f x).val = (affineMap c (toAway A f)).spaComap x := by
  rw [smoothAwayHomeomorph, Homeomorph.trans_apply, principalHomeomorph_apply,
    ← fromPrincipal_comp, Huber.Pair.Hom.spaComap_comp]
  rfl

end Principal

section SmoothRestrictions

variable {A A' A'' : SmoothZ}

/-- Base change of the principal open along a smooth algebra homomorphism. -/
def smoothAwayMap (u : A ⟶ A') (f : A.obj) :
    smoothAway A f ⟶ smoothAway A' (u.hom.hom f) :=
  awayLift A f (u ≫ toAway A' (u.hom.hom f)) (toAway_unit A' (u.hom.hom f))

theorem toAway_naturality (u : A ⟶ A') (f : A.obj) :
    toAway A f ≫ smoothAwayMap u f = u ≫ toAway A' (u.hom.hom f) :=
  toAway_lift A f _ _

theorem smoothAwayMap_id (A : SmoothZ) (f : A.obj) :
    smoothAwayMap (𝟙 A) f = 𝟙 (smoothAway A f) := by
  apply away_ext A f
  rw [toAway_naturality, Category.id_comp, Category.comp_id]
  rfl

theorem smoothAwayMap_comp (u : A ⟶ A') (v : A' ⟶ A'') (f : A.obj) :
    smoothAwayMap (u ≫ v) f = smoothAwayMap u f ≫ smoothAwayMap v (u.hom.hom f) := by
  apply away_ext A f
  rw [toAway_naturality, ← Category.assoc, toAway_naturality, Category.assoc,
    Category.assoc, toAway_naturality]
  rfl

variable (A) (f g : A.obj)

/-- Restriction from D(f) to D(fg). -/
def awayMul : smoothAway A f ⟶ smoothAway A (f * g) :=
  ObjectProperty.homMk (CommRingCat.ofHom
    (IsLocalization.Away.awayToAwayRight (S := Localization.Away f)
      (P := Localization.Away (f * g)) f g))

theorem toAway_mul : toAway A f ≫ awayMul A f g = toAway A (f * g) :=
  smoothZ.hom_ext (CommRingCat.hom_ext (RingHom.ext
    (IsLocalization.Away.awayToAwayRight_eq (S := Localization.Away f)
      (P := Localization.Away (f * g)) f g)))

local notation "Af" => smoothAway A f

private theorem awayMul_unit : IsUnit ((awayMul A f g).hom.hom ((toAway A f).hom.hom g)) := by
  have h := toAway_unit A (f * g)
  rw [map_mul, ← toAway_mul] at h
  exact isUnit_of_mul_isUnit_right h

private theorem iterated_unit :
    IsUnit ((toAway A f ≫ toAway Af ((toAway A f).hom.hom g)).hom.hom (f * g)) := by
  rw [map_mul]
  exact ((toAway_unit A f).map (toAway Af ((toAway A f).hom.hom g)).hom.hom).mul
    (toAway_unit Af ((toAway A f).hom.hom g))

/-- A[1/fg] is canonically the iterated smooth localization (A[1/f])[1/g]. -/
def awayMulIso : smoothAway A (f * g) ≅ smoothAway Af ((toAway A f).hom.hom g) where
  hom := awayLift A (f * g) _ (iterated_unit A f g)
  inv := awayLift Af _ (awayMul A f g) (awayMul_unit A f g)
  hom_inv_id := by
    apply away_ext A (f * g)
    rw [← Category.assoc, toAway_lift, Category.assoc, toAway_lift, toAway_mul, Category.comp_id]
  inv_hom_id := by
    apply away_ext Af _
    rw [← Category.assoc, toAway_lift, Category.comp_id]
    apply away_ext A f
    rw [← Category.assoc, toAway_mul, toAway_lift]

theorem awayMulIso_hom :
    toAway A (f * g) ≫ (awayMulIso A f g).hom =
      toAway A f ≫ toAway Af ((toAway A f).hom.hom g) :=
  toAway_lift A (f * g) _ (iterated_unit A f g)

theorem awayMulIso_inv :
    toAway Af ((toAway A f).hom.hom g) ≫ (awayMulIso A f g).inv = awayMul A f g :=
  toAway_lift Af _ _ (awayMul_unit A f g)

end SmoothRestrictions

section Domains

variable {A A' : SmoothZ}

/-- The analytic inverse image of a formal distinguished open is computed
by pulling back its defining function. -/
theorem principalDomain_preimage (u : A ⟶ A') (f : A.obj) :
    (affineMap c u).spaComap ⁻¹' (principalDomain c A (modelFunction c A f) : Set _) =
      (principalDomain c A' (modelFunction c A' (u.hom.hom f)) : Set _) := by
  classical
  have h := (affineMap c u).spaComap_preimage_rationalSubset {1}
    (coefficient c A (modelFunction c A f))
  rw [Finset.image_singleton, map_one, affineMap_apply, modelMap_function] at h
  apply Set.ext
  intro x
  exact mem_spaBasicOpen.trans ((Set.ext_iff.mp h x).trans mem_spaBasicOpen.symm)

theorem range_affineMap_toAway (A : SmoothZ) (f : A.obj) :
    Set.range (affineMap c (toAway A f)).spaComap =
      (principalDomain c A (modelFunction c A f) : Set _) := by
  rw [← show Subtype.val ∘ (smoothAwayHomeomorph c A f) =
    (affineMap c (toAway A f)).spaComap from funext (smoothAwayHomeomorph_apply c A f),
    Set.range_comp, (smoothAwayHomeomorph c A f).surjective.range_eq,
    Set.image_univ, Subtype.range_val]

theorem principalDomain_mul_le (A : SmoothZ) (f g : A.obj) :
    principalDomain c A (modelFunction c A (f * g)) ≤ principalDomain c A (modelFunction c A f) := by
  suffices Set.range (affineMap c (toAway A (f * g))).spaComap ⊆
      Set.range (affineMap c (toAway A f)).spaComap by
    rw [range_affineMap_toAway, range_affineMap_toAway] at this
    exact this
  rw [← toAway_mul, affineMap_comp, Huber.Pair.Hom.spaComap_comp]
  exact Set.range_comp_subset_range _ _

theorem principalDomain_mul (A : SmoothZ) (f g : A.obj) :
    principalDomain c A (modelFunction c A (f * g)) =
      principalDomain c A (modelFunction c A f) ⊓ principalDomain c A (modelFunction c A g) := by
  apply le_antisymm
  · exact le_inf (principalDomain_mul_le c A f g)
      (mul_comm g f ▸ principalDomain_mul_le c A g f)
  · intro x hx
    rw [mem_principalDomain, map_mul, map_mul, map_mul,
      (mem_principalDomain c A _ x).mp hx.1, (mem_principalDomain c A _ x).mp hx.2, one_mul]

end Domains

section Transitions

variable {A A' A'' : SmoothZ} {f : A.obj} {g : A'.obj} {h : A''.obj}

local notation "FormalRing" U:max a:max => pComp p.val (Localization.Away (modelFunction c U a))
local notation "Rational" U:max a:max => Chart.localizedPair (chart c U)
  (coefficient c U (modelFunction c U a))

/-- Transport a map of smooth principal charts to the completed formal
localizations. The restriction equation below characterizes it uniquely. -/
def formalTransition (v : smoothAway A f ⟶ smoothAway A' g) :
    FormalRing A f →+* FormalRing A' g :=
  (formalModelEquiv c A' g).symm.toRingHom.comp
    ((modelMap c v).comp (formalModelEquiv c A f).toRingHom)

theorem formalTransition_apply (v : smoothAway A f ⟶ smoothAway A' g) (x : FormalRing A f) :
    formalModelEquiv c A' g (formalTransition c v x) =
      modelMap c v (formalModelEquiv c A f x) :=
  (formalModelEquiv c A' g).apply_symm_apply _

theorem formalTransition_restrict (u : A ⟶ A') (v : smoothAway A f ⟶ smoothAway A' g)
    (hv : toAway A f ≫ v = u ≫ toAway A' g) (b : Model A) :
    formalTransition c v (formalRestriction c A f b) =
      formalRestriction c A' g (modelMap c u b) := by
  apply (formalModelEquiv c A' g).injective
  rw [formalTransition_apply, formalModelEquiv_apply, formalModelEquiv_apply,
    ← RingHom.comp_apply, ← modelMap_comp, hv, modelMap_comp, RingHom.comp_apply]

theorem formalTransition_id (A : SmoothZ) (f : A.obj) :
    formalTransition c (𝟙 (smoothAway A f)) = RingHom.id (FormalRing A f) := by
  apply RingHom.ext
  intro x
  apply (formalModelEquiv c A f).injective
  rw [formalTransition_apply, modelMap_id, RingHom.id_apply, RingHom.id_apply]

theorem formalTransition_comp (v : smoothAway A f ⟶ smoothAway A' g)
    (w : smoothAway A' g ⟶ smoothAway A'' h) :
    formalTransition c (v ≫ w) = (formalTransition c w).comp (formalTransition c v) := by
  apply RingHom.ext
  intro x
  apply (formalModelEquiv c A'' h).injective
  rw [RingHom.comp_apply, formalTransition_apply, formalTransition_apply, formalTransition_apply,
    modelMap_comp, RingHom.comp_apply]

/-- Transition on rational Huber pairs. For a commuting square of smooth
algebras this is the unique morphism extending the given restriction. -/
def principalTransition (v : smoothAway A f ⟶ smoothAway A' g) :
    Huber.Pair.Hom (Rational A f) (Rational A' g) :=
  (toPrincipal c A' g).comp ((affineMap c v).comp (fromPrincipal c A f))

theorem principalTransition_comp_toPrincipal (v : smoothAway A f ⟶ smoothAway A' g) :
    (principalTransition c v).comp (toPrincipal c A f) =
      (toPrincipal c A' g).comp (affineMap c v) := by
  rw [principalTransition, Huber.Pair.Hom.comp_assoc, Huber.Pair.Hom.comp_assoc,
    fromPrincipal_toPrincipal, Huber.Pair.Hom.comp_id]

theorem principalTransition_restrict (u : A ⟶ A') (v : smoothAway A f ⟶ smoothAway A' g)
    (hv : toAway A f ≫ v = u ≫ toAway A' g) :
    (principalTransition c v).comp (principalMap c A (modelFunction c A f)) =
      (principalMap c A' (modelFunction c A' g)).comp (affineMap c u) := by
  rw [← toPrincipal_comp, ← Huber.Pair.Hom.comp_assoc, principalTransition_comp_toPrincipal,
    Huber.Pair.Hom.comp_assoc, ← affineMap_comp, hv, affineMap_comp,
    ← Huber.Pair.Hom.comp_assoc, toPrincipal_comp]

theorem principalTransition_unique (u : A ⟶ A') (v : smoothAway A f ⟶ smoothAway A' g)
    (hv : toAway A f ≫ v = u ≫ toAway A' g)
    (w : Huber.Pair.Hom (Rational A f) (Rational A' g))
    (hw : w.comp (principalMap c A (modelFunction c A f)) =
      (principalMap c A' (modelFunction c A' g)).comp (affineMap c u)) :
    w = principalTransition c v :=
  (chart c A).localized_ext _ (hw.trans (principalTransition_restrict c u v hv).symm)

theorem principalTransition_id (A : SmoothZ) (f : A.obj) :
    principalTransition c (𝟙 (smoothAway A f)) = Huber.Pair.Hom.id (Rational A f) := by
  rw [principalTransition, affineMap_id, Huber.Pair.Hom.id_comp, toPrincipal_fromPrincipal]

theorem principalTransition_comp (v : smoothAway A f ⟶ smoothAway A' g)
    (w : smoothAway A' g ⟶ smoothAway A'' h) :
    principalTransition c (v ≫ w) = (principalTransition c w).comp (principalTransition c v) := by
  have hv : principalTransition c v =
      (toPrincipal c A' g).comp ((affineMap c v).comp (fromPrincipal c A f)) := rfl
  rw [hv, ← Huber.Pair.Hom.comp_assoc, principalTransition_comp_toPrincipal,
    Huber.Pair.Hom.comp_assoc, ← Huber.Pair.Hom.comp_assoc (affineMap c w),
    ← affineMap_comp]
  rfl

/-- On the integral models this transition agrees with the map on the
completed smooth algebras. -/
theorem principalTransition_model (v : smoothAway A f ⟶ smoothAway A' g)
    (x : Model (smoothAway A f)) :
    (principalTransition c v).toRingHom (principalModelEquiv c A f x).val =
      (principalModelEquiv c A' g (modelMap c v x)).val := by
  have he := congrArg Huber.Pair.Hom.toRingHom (principalTransition_comp_toPrincipal c v)
  rw [Huber.Pair.Hom.toRingHom_comp, Huber.Pair.Hom.toRingHom_comp] at he
  rw [principalModelEquiv_apply, principalModelEquiv_apply, ← affineMap_apply]
  exact RingHom.congr_fun he (coefficient c (smoothAway A f) x)

/-- Compatibility with the actual formal coefficient maps on *all* elements
of the completions, including limits of fractions. -/
theorem principalTransition_formal (v : smoothAway A f ⟶ smoothAway A' g)
    (x : FormalRing A f) :
    (principalTransition c v).toRingHom (principalFormalMap c A (modelFunction c A f) x).val =
      (principalFormalMap c A' (modelFunction c A' g) (formalTransition c v x)).val := by
  rw [principalFormalMap_eq, principalFormalMap_eq, formalTransition_apply,
    principalTransition_model]

/-- The restriction square for pullback of D(f) along a smooth algebra map. -/
theorem principalTransition_naturality (u : A ⟶ A') (f : A.obj) :
    (principalTransition c (smoothAwayMap u f)).comp (principalMap c A (modelFunction c A f)) =
      (principalMap c A' (modelFunction c A' (u.hom.hom f))).comp (affineMap c u) :=
  principalTransition_restrict c u _ (toAway_naturality u f)

/-- On the nested principal domains D(fg) ⊆ D(f), the composite of the
two rational restrictions is restriction directly to D(fg). -/
theorem principalTransition_mul (A : SmoothZ) (f g : A.obj) :
    (principalTransition c (awayMul A f g)).comp (principalMap c A (modelFunction c A f)) =
      principalMap c A (modelFunction c A (f * g)) := by
  have he := principalTransition_restrict c (𝟙 A) (awayMul A f g)
    ((toAway_mul A f g).trans (Category.id_comp _).symm)
  rwa [affineMap_id, Huber.Pair.Hom.comp_id] at he

/-- Restrict first to D(f) and then to the principal open defined by g in
that chart. The smooth algebra isomorphism identifies the result with D(fg). -/
theorem affineMap_iterated (A : SmoothZ) (f g : A.obj) :
    (affineMap c (awayMulIso A f g).hom).comp (affineMap c (toAway A (f * g))) =
      (affineMap c (toAway (smoothAway A f) ((toAway A f).hom.hom g))).comp
        (affineMap c (toAway A f)) := by
  rw [← affineMap_comp, ← affineMap_comp, awayMulIso_hom]

/-- Under the isomorphism A[1/fg] ≅ (A[1/f])[1/g], the transition on
D(fg) out of the rational chart for f is the principal map for g on A[1/f]. -/
theorem principalTransition_iterated (A : SmoothZ) (f g : A.obj) :
    (principalTransition c (awayMulIso A f g).hom).comp (principalTransition c (awayMul A f g)) =
      (principalMap c (smoothAway A f)
        (modelFunction c (smoothAway A f) ((toAway A f).hom.hom g))).comp
          (fromPrincipal c A f) := by
  have h : awayMul A f g ≫ (awayMulIso A f g).hom =
      toAway (smoothAway A f) ((toAway A f).hom.hom g) := by
    rw [← awayMulIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← principalTransition_comp, h, principalTransition, ← Huber.Pair.Hom.comp_assoc,
    toPrincipal_comp]

/-- On points, the homeomorphisms to the principal domains commute with
pullback along any map of smooth algebras. -/
theorem smoothAwayHomeomorph_naturality (u : A ⟶ A') (f : A.obj)
    (x : spa (affinePair c (smoothAway A' (u.hom.hom f))).plus) :
    (smoothAwayHomeomorph c A f ((affineMap c (smoothAwayMap u f)).spaComap x)).val =
      (affineMap c u).spaComap (smoothAwayHomeomorph c A' (u.hom.hom f) x).val := by
  rw [smoothAwayHomeomorph_apply, smoothAwayHomeomorph_apply]
  have he := congrArg (fun v => (affineMap c v).spaComap) (toAway_naturality u f)
  simp only [affineMap_comp, Huber.Pair.Hom.spaComap_comp] at he
  exact congrFun he x

end Transitions

end Masullo.Foundations.PrismaticSite.affineGeneric
