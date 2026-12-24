module

public import Masullo.PartI.Chapter1.Jackson.AllOrdersEnvelope
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerConnectionChange
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerAlgebraChange
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.LocalFibreNaturality
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.AdamsStagesComparisonExact
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline
public import Masullo.PartI.Chapter3.QDeRham.TaylorPairPullback
public import Masullo.PartI.Chapter3.EtaleFrames.Comparison
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.CompletedComparison

/-!
# Chapter I.3 under change of prime-power envelope

Complete, Theorem I.2.3.5.1, pp. 68–69, TeX 5148–5152 and 5192–5200.
We keep the comparison on the uncompleted algebras, including the actual
representatives of root classes. On complexes the change starts with the map
on alternating cochains. Both completion units and the change of scalars
comparison are retained. On schemes we use the same injective resolutions
with the two different chart units of `changeModel`.
-/

public section
noncomputable section

namespace Masullo.Complete.Globalisation.PrimePower

open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Affine
  Masullo.ADII.Scholze.RelativeNerve Masullo.ADII.Hab.PrimePower

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "DH" => (DerivedCategory (ModuleCat Habiro) : Type 1)
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro)

section Fractions

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. The prime-power representative
in the tensor product clears its denominator there and maps to the prescribed
fraction in the cyclotomic localization. -/
theorem exists_root_fraction {n : ℕ} (hn : IsPrimePow n) {x : P[e]} (hx : x ∈ U.J) :
    ∃ b : U.toAmbient.Bf U.J,
      algebraMap P[e] _ (algebraMap S P[e] (Polynomial.cyclotomic n ℤ)) * b =
        algebraMap P[e] _ (U.toAmbient.lambda.adams n x) ∧
      inclF U (toF U b) = IsLocalization.mk' (Localization (adamsDenoms P[e]))
        (U.toAmbient.lambda.adams n x)
        (⟨_, cyclotomic_mem_adamsDenoms P[e] hn.one_lt⟩ : adamsDenoms P[e]) := by
  obtain ⟨b, hb⟩ := U.adams_frac_mem_range hx hn
  refine ⟨b, U.toCommon_injective ?_, adamsToCommon_injective e ?_⟩
  · rw [map_mul, AlgHom.commutes, AlgHom.commutes, hb, frac,
      Localization.mk_eq_mk'_apply]
    exact IsLocalization.mk'_spec' (Localization (commonDenominators e))
      (U.toAmbient.lambda.adams n x) ⟨_, cycl_mem_commonDenominators e hn.one_lt⟩
  · rw [inclF_toF, adamsToCommon_multiplication, hb, ← Localization.mk_eq_mk'_apply]
    exact (adamsToCommon_fraction U x hn.one_lt).symm

end Fractions

/-! ## Data on all presentations -/

/-- Paper: Complete §I.2.3.5, pp. 68–69. The algebra over the polynomial
presentation, its two order filtrations, reduction to the common PD envelope,
Jackson operators, completion map and substitutions. -/
structure ComparisonInput (E : EnvelopeData) where
  ring : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R],
    ToricPresentation e R → CommAlgCat.{0} P[e]
  G : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
    ℕ → Ideal (ring U)
  H : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
    ℕ → Ideal (ring U)
  reduce : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
    ring U →+* U.toPresentation.C
  jackson : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
    Fin e → ring U → ring U
  complete : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
    ring U →+* E.obj U
  subst : ∀ {e k : ℕ} {R T : Type} [CommRing R] [Algebra S R] [CommRing T] [Algebra S T]
    {U : ToricPresentation e R} {V : ToricPresentation k T},
    PresentationMap U.toAmbient U.J V.toAmbient V.J → (ring U →+* ring V)

section Input

open ToricPresentation

variable {E E' : EnvelopeData} {e : ℕ} {R : Type} [CommRing R] [Algebra S R]

/-- The divided powers of the reductions of representatives, including the
PD generators given by the equations of the presentation. -/
@[expose] def ComparisonInput.pd (B : ComparisonInput E) (U : ToricPresentation e R)
    (m : ℕ) (b : B.ring U) : U.toPresentation.C :=
  U.toPresentation.specialEnvelope.object.dividedPowers.dpow m (B.reduce U b)

/-- The tensor-product inputs. -/
@[expose] def inputB : ComparisonInput habiroData where
  ring U := CommAlgCat.of _ (U.toAmbient.Bf U.J)
  G U := U.fractional.G
  H U := U.fractional.H
  reduce U := U.fractional.rho
  jackson U i := fractionPartial U i
  complete U := U.toHabiroEnvelope
  subst g := fractionalMap g

/-- The prime-power subalgebra inputs. -/
@[expose] def inputF : ComparisonInput dataF where
  ring U := CommAlgCat.of _ (FV U)
  G U := GF U
  H U := HF U
  reduce U := (rhoF U).toRingHom
  jackson U i := partialF U i
  complete U := toEnvelopeF U
  subst g := mapF g

/-- An isomorphism of the inputs for two different choices of completed
envelopes. The two quotient isomorphisms act on representatives by the
algebra isomorphism, and the last two squares allow all substitutions. -/
structure ComparisonInput.Iso (B : ComparisonInput E) (F : ComparisonInput E') where
  alg : ∀ {d : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation d T),
    B.ring U ≃ₐ[P[d]] F.ring U
  quotG : ∀ {d : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation d T) (m : ℕ),
    (B.ring U ⧸ B.G U m) ≃+* (F.ring U ⧸ F.G U m)
  quotH : ∀ {d : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation d T) (m : ℕ),
    (B.ring U ⧸ B.H U m) ≃+* (F.ring U ⧸ F.H U m)
  completed : ∀ {d : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation d T),
    E.obj U ≅ E'.obj U
  mkG : ∀ {d : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation d T) m b,
    quotG U m (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (alg U b)
  mkH : ∀ {d : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation d T) m b,
    quotH U m (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (alg U b)
  special : ∀ {d : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation d T) b,
    F.reduce U (alg U b) = B.reduce U b
  operator : ∀ {d : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation d T) i b,
    alg U (B.jackson U i b) = F.jackson U i (alg U b)
  unit : ∀ {d : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation d T) b,
    (completed U).hom (B.complete U b) = F.complete U (alg U b)
  chart : ∀ {d k : ℕ} {T T' : Type} [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T']
    {U : ToricPresentation d T} {V : ToricPresentation k T'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) b,
    alg V (B.subst g b) = F.subst g (alg U b)
  natural : ∀ {d k : ℕ} {T T' : Type} [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T']
    {U : ToricPresentation d T} {V : ToricPresentation k T'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) hJ,
    E.map g hJ ≫ (completed V).hom = (completed U).hom ≫ E'.map g hJ

/-- Paper: Complete Theorem I.2.3.5.1, pp. 68–69. Multiplication on all
comparison inputs for `habiroData` and `dataF`. -/
@[expose] def changeInput : ComparisonInput.Iso inputB inputF where
  alg U := AlgEquiv.ofBijective (toF U) (toF_bijective U)
  quotG U m := RingEquiv.ofBijective (quotG U m) (quotG_bijective U m)
  quotH U m := RingEquiv.ofBijective (quotH U m) (quotH_bijective U m)
  completed U := @asIso _ _ _ _ _ (isIso_envelopeComparison U)
  mkG U m b := quotG_mk U m b
  mkH U m b := quotH_mk U m b
  special U b := rhoF_toF U b
  operator U i b := toF_fractionPartial U i b
  unit U b := envelopeComparison_apply U b
  chart g b := toF_natural g b
  natural g _ := envelopeComparison_natural g

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Reduction gives the very
same divided powers, in every order. -/
theorem change_pd (U : ToricPresentation e R) (m : ℕ) (b : inputB.ring U) :
    inputF.pd U m (changeInput.alg U b) = inputB.pd U m b :=
  congrArg (U.toPresentation.specialEnvelope.object.dividedPowers.dpow m)
    (changeInput.special U b)

end Input

/-! ## Functorial operations -/

section Operations

variable {C D : Type*} [Category* C] [Category* D]

/-- A comparison operation on complexes or diagrams, with its source and
target functors. For example, a completion unit has source the identity,
whereas a connecting map has target a shifted scalar extension. -/
structure ComparisonConstruction (C D : Type*) [Category* C] [Category* D] where
  source : C ⥤ D
  target : C ⥤ D
  arrow : source ⟶ target

/-- Apply a comparison before or after change of model. Both vertical
arrows are isomorphisms. -/
theorem change_comparison (c : ComparisonConstruction C D) {X Y : C} (e : X ≅ Y) :
    (c.source.mapIso e).hom ≫ c.arrow.app Y =
      c.arrow.app X ≫ (c.target.mapIso e).hom :=
  c.arrow.naturality e.hom

/-- Specialize a natural comparison of constructions on completed
presentation algebras to the specified change of inputs. -/
theorem change_input_comparison (c : ComparisonConstruction (CommAlgCat.{0} Habiro) D)
    {d : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation d R) :
    c.source.map (envelopeComparison U) ≫ c.arrow.app (envelopeF U) =
      c.arrow.app U.habiroEnvelope ≫ c.target.map (envelopeComparison U) :=
  change_comparison c (changeInput.completed U)

/-- Multiplication before completion on the extended alternating nerve. -/
@[expose] def nerveChange :
    totalComplexFunctor habiroData ⋙ extZ ≅ totalComplexFunctor dataF ⋙ extZ :=
  Functor.isoWhiskerRight (@asIso _ _ _ _ _ isIso_totalChange) extZ

/-- The component on any finite list and simplex is the completion
isomorphism of the comparison inputs. -/
theorem changeInput_stage (A : SmoothZ) (V : generatingSets A.obj) (a : SimplexCategory) :
    (colimit.ι (stages habiroData A) V).app a ≫ (commonChange.app A).app a =
      (changeInput.completed ((stage A V).blocks a.len)).hom ≫
        (colimit.ι (stages dataF A) V).app a :=
  (change_cohomology A).2.2.2 V a

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Both completion units,
cyclotomic and Taylor, commute with multiplication. -/
theorem change_completion (A : SmoothZ) :
    derivedTotalChange.app A ≫ cohomologyUnitF.app A =
      habiroCohomologyUnit.app A ≫ cohomologyChange.app A ∧
    cohomologyChange.app A ≫ taylorCompletionUnit.app ((envelopeCohomology dataF).obj A) =
      taylorCompletionUnit.app (habiroCohomology.obj A) ≫
        taylorCompletionFunctor.map (cohomologyChange.app A) :=
  ⟨cohomologyUnitF_change A, change_comparison
    ⟨𝟭 DH, taylorCompletionFunctor, taylorCompletionUnit⟩
    ((@asIso _ _ _ _ _ isIso_cohomologyChange).app A)⟩

open CochainComplex.DerivedExtensionScalars

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. The square between derived
and ordinary extension holds on the actual alternating complexes. -/
theorem change_scalar {T : Type} [CommRing T] (f : Habiro →+* T) (A : SmoothZ) :
    let u := derivedExtensionScalarsGeneral.{0,0,0} f
    let v := Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℤ)
    u.functor.map (derivedTotalChange.app A) ≫
        u.comparison.app ((totalComplexFunctor dataF ⋙ extZ).obj A) =
      u.comparison.app ((totalComplexFunctor habiroData ⋙ extZ).obj A) ≫
        DerivedCategory.Q.map (v.map (nerveChange.hom.app A)) :=
  change_comparison ⟨_, _, (derivedExtensionScalarsGeneral.{0,0,0} f).comparison⟩
    (nerveChange.app A)

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. A rule on the affine étale
charts and its change of envelope have the same hypersheafification, with
the map determined by the two units for arbitrary injective resolutions. -/
theorem change_hyper (X : SmSch)
    (M : HyperModel (AlgebraicGeometry.Scheme.AffineEtale.topology X.obj) (chartRule X))
    (N : HyperModel (AlgebraicGeometry.Scheme.AffineEtale.topology X.obj) (chartRuleF X)) :
    ∃! e : (hypersheaf X).obj M.val ≅ (hypersheaf X).obj N.val,
      (hypersheaf X).map M.unit ≫ e.hom =
        (hypersheaf X).map (chartRuleChange X) ≫ (hypersheaf X).map N.unit :=
  change_models X M N

end Operations

section Boundary

open MonoidalCategory Pretriangulated CochainComplex.DerivedExtensionScalars
local notation "BC" => derivedExtensionScalarsGeneral
local notation "L[" p "," n "," j "]" =>
  (TotalDerivedExtensionScalars.functor (BC (localStagePoint p n j)))
local notation "Res[" p "," n "," j "]" =>
  (L[p,n,j] ⋙ Functor.mapDerivedCategory (ModuleCat.restrictScalars (localStagePoint p n j)))
local notation "Tens[" M "]" => (Functor.mapHomologicalComplex (tensorLeft M) (ComplexShape.up ℤ))

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Before taking the boundary,
identify the entire sequence tensored with the two complexes. Its arrows
are multiplication by `t_n^r` and reduction. At `r = s = 1` the middle
coefficient ring is the one modulo `t_n²`. -/
@[expose] def change_sequence (p : Nat.Primes) (n r s : ℕ) [NeZero n]
    {K K' : Cx} (e : K ≅ K') :
    stageTensorSequence p n r s K ≅ stageTensorSequence p n r s K' :=
  let W := stageScalarSequence p n r s
  ShortComplex.isoMk (Tens[W.X₁].mapIso e) (Tens[W.X₂].mapIso e) (Tens[W.X₃].mapIso e)
    ((stageTensorMap W.f).naturality e.hom) ((stageTensorMap W.g).naturality e.hom)

/-- On degreewise flat models the map on short exact sequences gives
the square of the connecting morphisms before descent. -/
theorem change_boundary (p : Nat.Primes) (n r s : ℕ) [NeZero n]
    {K K' : Cx} (e : K ≅ K') (h : ∀ i, Module.Flat Habiro (K.X i))
    (h' : ∀ i, Module.Flat Habiro (K'.X i)) :
    let u := (change_sequence p n r s e).hom
    DerivedCategory.Q.map u.τ₃ ≫
        DerivedCategory.triangleOfSESδ (stageTensorSequence_shortExact p n r s K' h') =
      DerivedCategory.triangleOfSESδ (stageTensorSequence_shortExact p n r s K h) ≫
        (DerivedCategory.Q.map u.τ₁)⟦(1 : ℤ)⟧' :=
  (DerivedCategory.triangleOfSESδ_naturality (stageTensorSequence_shortExact p n r s K h)
    (stageTensorSequence_shortExact p n r s K' h') (change_sequence p n r s e).hom).symm

/-- The derived operation of taking the boundary of a cyclotomic extension. -/
@[expose] def connecting (p : Nat.Primes) (n r s : ℕ) [NeZero n] :
    ComparisonConstruction DH DH where
  source := Res[p,n,r]
  target := Res[p,n,s] ⋙ shiftFunctor DH (1 : ℤ)
  arrow := (stageConnecting_existsUnique p n r s).exists.choose

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. The descended boundary for
all powers of the divisor on the two derived completed envelopes. -/
theorem change_connecting (p : Nat.Primes) (n r s : ℕ) [NeZero n] (A : SmoothZ) :
    Res[p,n,r].map (cohomologyChange.app A) ≫
        stageConnecting p n r s ((envelopeCohomology dataF).obj A) =
      stageConnecting p n r s (habiroCohomology.obj A) ≫
        (Res[p,n,s].map (cohomologyChange.app A))⟦(1 : ℤ)⟧' := by
  rw [stageConnecting_def, stageConnecting_def]
  exact change_comparison (connecting p n r s) ((@asIso _ _ _ _ _ isIso_cohomologyChange).app A)

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. On cohomology the change
intertwines the Bockstein in every degree. -/
theorem change_bockstein (p : Nat.Primes) (n : ℕ) [NeZero n] (A : SmoothZ) (i : ℤ) :
    let u := Res[p,n,1].map (cohomologyChange.app A)
    let H := DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) 0
    let β := fun K => H.shiftMap (stageConnecting p n 1 1 K) i (i + 1) (Int.add_comm 1 i)
    (H.shift i).map u ≫ β _ = β _ ≫ (H.shift (i + 1)).map u := by
  dsimp only
  rw [← Functor.shiftMap_comp', ← Functor.shiftMap_comp, change_connecting]

/-! ### Adams enlargement at all finite precisions -/

/-- Inclusion of the prime-power subalgebra in the actual Adams enlargement. -/
@[expose] def toAd {d : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation d T) : FV U →+* U.enlarged .ad :=
  (U.toEnlarged .ad).comp (changeInput.alg U).symm.toRingEquiv.toRingHom

theorem toAd_toF {d : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation d T) (b : U.toAmbient.Bf U.J) :
    toAd U (toF U b) = U.toEnlarged .ad b :=
  congrArg (U.toEnlarged .ad) ((changeInput.alg U).symm_apply_apply b)

/-- The inclusion is the identity on fractions in the cyclotomic localization. -/
theorem inclAd_toAd {d : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation d T) (z : FV U) : inclAd U (toAd U z) = inclF U z := by
  obtain ⟨b, rfl⟩ := (toF_bijective U).surjective z
  rw [toAd_toF, ← allOrdersEquiv_toAllOrders, inclAd_allOrdersEquiv, inclF_toF]
  rfl

section AdamsOperators

variable {d : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation d T)

/-- The Jackson operator on F extends along the inclusion in the
all-orders enlargement. -/
theorem partialAd_toAd (i : Fin d) (z : FV U) :
    partialAd U i (toAd U z) = toAd U (partialF U i z) := by
  obtain ⟨b, rfl⟩ := (toF_bijective U).surjective z
  rw [← toF_fractionPartial, toAd_toF, toAd_toF, partialAd_toEnlarged]

/-- The arrow on the completed envelopes induces the indicated inclusion
of fractions, before passing to the alternating complexes. -/
theorem change_includeEnvelope (z : FV U) :
    ((changeInput.completed U).inv ≫ TaylorNerve.includeEnvelope U .ad) (toEnvelopeF U z) =
      (U.GνSystem .ad).of (toAd U z) := by
  obtain ⟨b, rfl⟩ := (toF_bijective U).surjective z
  rw [← envelopeComparison_apply, toAd_toF, ← TaylorNerve.includeEnvelope_of]
  exact ConcreteCategory.congr_hom
    ((changeInput.completed U).hom_inv_id_assoc (TaylorNerve.includeEnvelope U .ad))
    (U.toHabiroEnvelope b)

/-- The completed Jackson operator acts on every F representative by
the operator of the comparison input. -/
theorem change_partialAdLimit (i : Fin d) (z : FV U) :
    let f := (changeInput.completed U).inv ≫ TaylorNerve.includeEnvelope U .ad
    partialAdLimit U i (f (toEnvelopeF U z)) = f (toEnvelopeF U (partialF U i z)) := by
  dsimp only
  rw [change_includeEnvelope, change_includeEnvelope, partialAdLimit_of, partialAd_toAd]

end AdamsOperators

/-- The natural inclusion on alternating cochains, using the common enlarged
target. The inverse multiplication is taken before any scalar extension. -/
@[expose] def enlargedArrowF (ν : Enlargement) :
    totalComplexFunctor dataF ⋙ extZ ⟶ NaturalEta.nerve ν :=
  nerveChange.inv ≫ Original.extended ν

/-- The square on the original complexes, before localization or completion. -/
theorem change_enlargement (ν : Enlargement) (A : SmoothZ) :
    nerveChange.hom.app A ≫ (enlargedArrowF ν).app A = (Original.extended ν).app A :=
  nerveChange.hom_inv_id_app_assoc A _

section

private theorem map_factor {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    {X Y Z : C} (e : X ≅ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : e.hom ≫ g = f) (hf : IsIso (L.map f)) :
    IsIso (L.map g) ∧ L.map e.hom ≫ L.map g = L.map f := by
  have w := (L.map_comp e.hom g).symm.trans (congrArg L.map h)
  exact ⟨IsIso.of_isIso_fac_left (f := L.map e.hom) w, w⟩

end

/-- Paper: Complete Proposition I.3.1.5.1, pp. 81–82, (I.3.1.5.3).
The two comparisons to the common enlargement agree at every positive
precision, before and after cyclotomic completion. In particular both
arrows from the `F` model are isomorphisms at each such stage. -/
theorem change_adams (p : Nat.Primes) (b s n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (hs : 1 ≤ s) (ν : Enlargement) (A : SmoothZ) :
    let f := DerivedCategory.Q.map ((Original.extended ν).app A)
    let g := DerivedCategory.Q.map ((enlargedArrowF ν).app A)
    let L := L[p,n,s]
    IsIso (L.map g) ∧ L.map (derivedTotalChange.app A) ≫ L.map g = L.map f ∧
      IsIso (L.map (cyclotomicCompletionFunctor.map g)) ∧
      L.map (cohomologyChange.app A) ≫ L.map (cyclotomicCompletionFunctor.map g) =
        L.map (cyclotomicCompletionFunctor.map f) := by
  intro f g L
  let e := DerivedCategory.Q.mapIso (nerveChange.app A)
  have he : e.hom ≫ g = f := (DerivedCategory.Q.map_comp _ _).symm.trans
    (congrArg DerivedCategory.Q.map (change_enlargement ν A))
  have hb := stage_derived p b s n hn hs ν A
  have hu := map_factor L e f g he hb.1
  exact ⟨hu.1, hu.2, map_factor (cyclotomicCompletionFunctor ⋙ L) e f g he hb.2.1⟩

/-- Paper: Complete Proposition I.3.1.5.1, p. 82. Before and after
completion, both F maps in `change_adams` commute with the Bockstein
of the extension modulo the square. -/
theorem change_adams_bockstein (p : Nat.Primes) (n : ℕ) [NeZero n]
    (ν : Enlargement) (A : SmoothZ) (i : ℤ) :
    let f := DerivedCategory.Q.map ((enlargedArrowF ν).app A)
    let L := Res[p,n,1]
    let H := DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) 0
    let β := fun K => H.shiftMap (stageConnecting p n 1 1 K) i (i + 1) (Int.add_comm 1 i)
    ((H.shift i).map (L.map f) ≫ β _ = β _ ≫ (H.shift (i + 1)).map (L.map f)) ∧
      ((H.shift i).map (L.map (cyclotomicCompletionFunctor.map f)) ≫ β _ =
        β _ ≫ (H.shift (i + 1)).map (L.map (cyclotomicCompletionFunctor.map f))) := by
  dsimp only
  constructor <;> rw [← Functor.shiftMap_comp', ← Functor.shiftMap_comp, stageConnecting_naturality]

/-- The change on finite fibres is compatible with transition to a lower
precision by derived scalar extension. -/
theorem change_stage_reduction (p : Nat.Primes) (n r s : ℕ) [NeZero n] (A : SmoothZ) :
    let L := L[p,n,r+s] ⋙ (BC (stageReduction p n r s)).functor
    let e := (stageReductionCompIso p n r s).hom
    L.map (cohomologyChange.app A) ≫ e.app _ =
      e.app _ ≫ L[p,n,r].map (cohomologyChange.app A) :=
  (stageReductionCompIso p n r s).hom.naturality _

end Boundary

/-! ## Décalage -/

section Decalage

open FunctorialDecalage CochainComplex.DerivedExtensionScalars

section

private theorem eta_cancel (c : Habiro) {K L : Cx}
    (rK : ∀ i, IsSMulRegular (K.X i) c) (rL : ∀ i, IsSMulRegular (L.X i) c)
    (e : K ≅ L) :
    NaturalEta.lift c rK rL e.hom ≫ NaturalEta.lift c rL rK e.inv = 𝟙 _ := by
  ext i x
  apply Subtype.ext
  refine (NaturalEta.lift_val c rL rK e.inv i _).trans ?_
  refine (congrArg (e.inv.f i).hom (NaturalEta.lift_val c rK rL e.hom i x)).trans ?_
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom e.hom_inv_id i) x.val

end

/-- Transport termwise regularity in the direction of a complex isomorphism. -/
theorem regular_change {K L : Cx} (e : K ≅ L) {c : Habiro}
    (rK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) : IsSMulRegular (L.X i) c :=
  let a := (HomologicalComplex.eval _ _ i).mapIso e.symm
  IsSMulRegular.of_injective a.toLinearEquiv a.toLinearEquiv.injective (rK i)

/-- The change of strict décalages restricts the two maps to the submodules
defined by the divisibility condition on the differential. -/
def decalageChange (c : Habiro) {K L : SmoothZ ⥤ Cx} (e : K ≅ L)
    (rK : ∀ A i, IsSMulRegular ((K.obj A).X i) c) :
    decalageFunctor c K rK ≅ decalageFunctor c L
      (fun A => regular_change (e.app A) (rK A)) where
  hom := decalageNatTrans c e.hom _ _
  inv := decalageNatTrans c e.inv _ _
  hom_inv_id := NatTrans.ext (funext fun A => eta_cancel c _ _ (e.app A))
  inv_hom_id := NatTrans.ext (funext fun A => eta_cancel c _ _ (e.app A).symm)

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. The concrete map on each
décalage term is the restriction of the change of cochain complexes. -/
theorem change_decalage (c : Habiro) {K L : SmoothZ ⥤ Cx} (e : K ≅ L)
    (rK : ∀ A i, IsSMulRegular ((K.obj A).X i) c)
    (A : SmoothZ) (i : ℤ) (x : decalageCycles c (K.obj A) i) :
    ((((decalageChange c e rK).hom.app A).f i).hom x :
        decalageCycles c (L.obj A) i).val = ((e.hom.app A).f i).hom x.val :=
  NaturalEta.lift_val c _ _ (e.hom.app A) i x

local notation "strictChange" => (@asIso _ _ _ _ _ isIso_cohomologyComplexChange)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76, (I.3.1.3.4).
The prime-power comparison for either allowed scalar on the completed
`F` décalage. Its restriction to `B` is the normalized comparison. -/
theorem change_decalage_fibre (ν : Enlargement) (m : ℕ) [NeZero m] (hm : IsPrimePow m)
    {c : S} (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    let e := Functor.isoWhiskerRight (decalageChange (algebraMap S Habiro c)
      strictChange (habiroCohomologyComplex_regular m hc))
      (DerivedCategory.Q ⋙ (derivedExtensionScalarsGeneral.{0,0,0} (zetaHom m)).functor)
    ∃! d : _ ≅ deRhamFibre m, e.hom ≫ d.hom = (habiroDecalageComparison ν m hm hc).hom := by
  intro e
  refine ⟨e.symm ≪≫ habiroDecalageComparison ν m hm hc, e.hom_inv_id_assoc _, ?_⟩
  intro d hd
  exact Iso.ext ((cancel_epi e.hom).mp (hd.trans (e.hom_inv_id_assoc _).symm))

end Decalage

/-! ## The local Hodge–Tate symbols -/

section HodgeTate

open HomologicalComplex CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings Simplicial

local notation "GO[" p "," n "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (localPoint p n)) (ComplexShape.up ℤ))
local notation "H[" p "," n "," i "]" =>
  DerivedCategory.homologyFunctor (ModuleCat (localCycl p n)) (i : ℤ)
local notation "EF" => (totalComplexFunctor dataF ⋙ extZ)
local notation "EB" => (Original.ordinary ⋙ extZ)
local notation "cmp[" p "," n "]" =>
  (TotalDerivedExtensionScalars.comparison (derivedExtensionScalarsGeneral (localPoint p n)))
local notation "upN" => ComplexShape.embeddingUpNat

section

private theorem right_iso {C : Type*} [Category* C] {X Y Z W : C}
    (a : X ≅ Y) (b : X ≅ Z) (d : Z ≅ W) (f : Y ⟶ W)
    (h : a.hom ≫ f = b.hom ≫ d.hom) : IsIso f :=
  IsIso.of_isIso_fac_left (f := a.hom) (h := b.hom ≫ d.hom) h

end

/-- The derived-to-ordinary scalar comparison on the `F` nerve is invertible
by the scalar extension square on cochains. -/
theorem isIso_localComparisonF (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n)
    (A : SmoothZ) : IsIso (cmp[p,n].app ((EF).obj A)) := by
  have hi : IsIso (cmp[p,n].app ((EB).obj A)) := isIso_localComparison p n hn A
  let e := (localFibreFunctor p n).mapIso (DerivedCategory.Q.mapIso (nerveChange.app A))
  let g := DerivedCategory.Q.mapIso (GO[p,n].mapIso (nerveChange.app A))
  let b := asIso (cmp[p,n].app ((EB).obj A))
  exact right_iso e b g (cmp[p,n].app ((EF).obj A)) (change_scalar (localPoint p n) A)

/-- Paper: Complete Theorem I.3.1.4.1, p. 79. The `F` comparison is
constructed from its own derived scalar comparison and completion unit. -/
def localNerveIsoF (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n) :
    EF ⋙ GO[p,n] ⋙ DerivedCategory.Q ≅ envelopeCohomology dataF ⋙ localFibreFunctor p n :=
  let e : derivedTotalFunctor dataF ⋙ localFibreFunctor p n ≅
      EF ⋙ GO[p,n] ⋙ DerivedCategory.Q :=
    NatIso.ofComponents (fun A => @asIso _ _ _ _ _ (isIso_localComparisonF p n hn A))
      (fun f => cmp[p,n].naturality ((EF).map f))
  e.symm ≪≫ Functor.isoWhiskerRight (@asIso _ _ _ _ _ isIso_cohomologyUnitF)
    (localFibreFunctor p n)

/-- Computation on the uncompleted derived fibre. -/
theorem localNerveIsoF_comparison (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n)
    (A : SmoothZ) :
    cmp[p,n].app ((EF).obj A) ≫ (localNerveIsoF p n hn).hom.app A =
      (localFibreFunctor p n).map (cohomologyUnitF.app A) :=
  (@asIso _ _ _ _ _ (isIso_localComparisonF p n hn A)).hom_inv_id_assoc _

section

private theorem compare_after_units {C : Type*} [Category* C]
    {B F B' F' X Y : C} (b : B ⟶ B') [IsIso b] (f : F ⟶ F')
    (u : B ⟶ F) (v : B' ⟶ F') (w : X ⟶ Y) (m : B' ⟶ X) (l : F' ⟶ Y)
    (i : B ⟶ X) (j : F ⟶ Y)
    (h : u ≫ f = b ≫ v) (hb : b ≫ m = i) (hf : f ≫ l = j) (hu : u ≫ j = i ≫ w) :
    v ≫ l = m ≫ w := by
  rw [← cancel_epi b, ← Category.assoc, ← h, Category.assoc, hf, hu, ← hb, Category.assoc]

end

/-- The square of the two local nerve comparisons, before taking homology. -/
theorem change_localNerve (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n) (A : SmoothZ) :
    DerivedCategory.Q.map (GO[p,n].map (nerveChange.hom.app A)) ≫
        (localNerveIsoF p n hn).hom.app A =
      (localNerveIso p n hn).hom.app A ≫ (localFibreFunctor p n).map (cohomologyChange.app A) := by
  have hi : IsIso (cmp[p,n].app ((EB).obj A)) := isIso_localComparison p n hn A
  let L := localFibreFunctor p n
  exact compare_after_units (cmp[p,n].app ((EB).obj A)) (cmp[p,n].app ((EF).obj A))
    (L.map (derivedTotalChange.app A)) _ _ _ _ (L.map (habiroCohomologyUnit.app A))
    (L.map (cohomologyUnitF.app A)) (change_scalar (localPoint p n) A)
    (localNerveIso_comparison p n hn A) (localNerveIsoF_comparison p n hn A)
    ((L.map_comp _ _).symm.trans ((congrArg L.map (cohomologyUnitF_change A)).trans
      (L.map_comp _ _)))

/-- Homology of the specialized alternating nerve of `F` computes the
cohomology of its derived local fibre. -/
@[expose] def localHomologyF (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n) (i : ℤ) :
    (EF ⋙ GO[p,n]) ⋙ homologyFunctor _ _ i ≅
      envelopeCohomology dataF ⋙ localFibreFunctor p n ⋙ H[p,n,i] :=
  Functor.isoWhiskerLeft (EF ⋙ GO[p,n]) (DerivedCategory.homologyFunctorFactors _ i).symm ≪≫
    Functor.isoWhiskerRight (localNerveIsoF p n hn) H[p,n,i]

/-- Change of the specialized alternating nerve on homology. -/
@[expose] def symbolChange (p : Nat.Primes) (n : ℕ) [NeZero n] (i : ℤ) :
    (EB ⋙ GO[p,n]) ⋙ homologyFunctor _ _ i ≅ (EF ⋙ GO[p,n]) ⋙ homologyFunctor _ _ i :=
  Functor.isoWhiskerRight nerveChange (GO[p,n] ⋙ homologyFunctor _ _ i)

theorem change_localHomology (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n)
    (i : ℤ) (A : SmoothZ) :
    (symbolChange p n i).hom.app A ≫ (localHomologyF p n hn i).hom.app A =
      (localNerveHomologyIso p n hn i).hom.app A ≫
        H[p,n,i].map ((localFibreFunctor p n).map (cohomologyChange.app A)) := by
  let α := (DerivedCategory.homologyFunctorFactors (ModuleCat (localCycl p n)) i).inv
  let f := GO[p,n].map (nerveChange.hom.app A)
  let H := H[p,n,i]
  change (homologyFunctor _ _ i).map f ≫ α.app _ ≫ H.map ((localNerveIsoF p n hn).hom.app A) =
    (α.app _ ≫ H.map ((localNerveIso p n hn).hom.app A)) ≫ _
  rw [← Category.assoc, α.naturality, Category.assoc, Category.assoc, Functor.comp_map,
    ← H.map_comp, change_localNerve]
  exact congrArg (α.app _ ≫ ·) (H.map_comp _ _)

variable {p : Nat.Primes} {n : ℕ} [NeZero n]

/-- Paper: Complete Theorem I.3.1.4.1, pp. 79–80. Send the ordered
symbol to the specialized `F` nerve, then use its local comparison. -/
@[expose] def htNatF (hn : n = p.val) (i : ℕ) :
    twistedForms p n i ≅ envelopeCohomology dataF ⋙ localFibreFunctor p n ⋙ H[p,n,i] :=
  htNat hn i ≪≫ (localNerveHomologyIso p n (hn ▸ p.property.one_lt) i).symm ≪≫
    symbolChange p n i ≪≫ localHomologyF p n (hn ▸ p.property.one_lt) i

/-- Paper: Complete Theorem I.2.3.5.1, p. 69, applied to (I.3.1.4.3).
The comparison of twisted forms with localized cohomology agrees with
multiplication on the derived fibres. -/
theorem change_ht (hn : n = p.val) (i : ℕ) (A : SmoothZ) :
    (htNat hn i).hom.app A ≫ H[p,n,i].map
        ((localFibreFunctor p n).map (cohomologyChange.app A)) =
      (htNatF hn i).hom.app A := by
  let e := localNerveHomologyIso p n (hn ▸ p.property.one_lt) i
  exact congrArg ((htNat hn i).hom.app A ≫ ·)
    (((e.app A).inv_hom_id_assoc _).symm.trans (congrArg ((e.app A).inv ≫ ·)
      (change_localHomology p n (hn ▸ p.property.one_lt) i A).symm))

/-- The stage class of an `F` representative, as an alternating cochain. -/
@[expose] def stageClassF (A : SmoothZ) (V : generatingSets A.obj) (i : ℕ)
    (b : envelopeF ((stage A V).blocks i)) : ((EF).obj A).X (i : ℤ) :=
  let x : (totalComplex dataF A).X i :=
    ((colimit.ι (stages dataF A) V).app ⦋i⦌).hom b
  ((totalComplex dataF A).extendXIso upN (i := i) (i' := i) rfl).inv x

/-- Multiplication on a cochain given at any one stage. -/
theorem change_stageClass (A : SmoothZ) (V : generatingSets A.obj) (i : ℕ)
    (b : ((stage A V).blocks i).habiroEnvelope) :
    (nerveChange.hom.app A).f i (habiroStageClass A V i b) =
      stageClassF A V i (envelopeComparison ((stage A V).blocks i) b) := by
  let w : totalComplex habiroData A ⟶ totalComplex dataF A := totalChange.app A
  change (extendMap w upN).f (Int.ofNat i) _ = _
  let x : (totalComplex habiroData A).X i :=
    ((colimit.ι (stages habiroData A) V).app ⦋i⦌).hom b
  have h : ((totalComplex habiroData A).extendXIso upN (i := i) (i' := i) rfl).inv ≫
      (extendMap w upN).f i =
      w.f i ≫ ((totalComplex dataF A).extendXIso upN (i := i) (i' := i) rfl).inv := by
    rw [extendMap_f w upN (i := i) (i' := (i : ℤ)) rfl, Iso.inv_hom_id_assoc]
  refine (ConcreteCategory.congr_hom h x).trans ?_
  exact congrArg ((totalComplex dataF A).extendXIso upN (i := i) (i' := i) rfl).inv
    (ConcreteCategory.congr_hom (changeInput_stage A V ⦋i⦌) b)

section

private theorem change_powerProduct {d : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation d T) (x : P[d]) {i : ℕ} (u : Fin i → U.toAmbient.Bf U.J) :
    envelopeComparison U (ofPhabiro U x * ∏ k, U.toHabiroEnvelope (u k)) =
      toEnvelopeF U (algebraMap P[d] (FV U) x) * ∏ k, toEnvelopeF U (toF U (u k)) := by
  let f := (envelopeComparison U).hom
  change f _ = _
  rw [map_mul, map_prod, ofPhabiro_def]
  have h (b : U.toAmbient.Bf U.J) : f (U.toHabiroEnvelope b) = toEnvelopeF U (toF U b) :=
    envelopeComparison_apply U b
  simp only [h, ofPoly_def, AlgHom.commutes]

private theorem change_dividedPower {d : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation d T) (x : P[d]) (t : S) (b : U.toAmbient.Bf U.J)
    (hb : U.scalar t * b = ofPoly U x) :
    algebraMap P[d] (FV U) (algebraMap S P[d] t) * toF U b = algebraMap P[d] (FV U) x := by
  have h := congrArg (toF U) hb
  rw [map_mul, ToricPresentation.scalar, ofPoly_def, AlgHom.commutes, AlgHom.commutes] at h
  exact h

end

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. Formula on labelled forms
in the `F` model. The equations hold in the uncompleted algebra, and
the ordered product gives the representative in the specialized complex. -/
theorem change_ht_labels (hn : n = p.val) (i : ℕ) (A : SmoothZ) (V : generatingSets A.obj)
    (j : Fin (i + 1) → Fin V.val.card) :
    let O := localCycl p n
    let a := fun k => (1 : O) ⊗ₜ[ℤ] (V.val.equivFin.symm (j k)).val
    let α : (deRhamComplexOver O A).X i := a 0 • exteriorPower.ιMulti (O ⊗[ℤ] A.obj) i
      (fun k => KaehlerDifferential.D O (O ⊗[ℤ] A.obj) (a k.succ))
    let U := (stage A V).blocks i
    let K := GO[p,n].obj ((EF).obj A)
    let P₀ := algebraMap P[(i+1)*V.val.card] (FV U)
    ∃ (u : Fin i → FV U) (z : K.cycles i),
      (∀ k, P₀ (algebraMap S _ (cycl n)) * u k = P₀
        (MvPolynomial.X (finProdFinEquiv (k.succ, j k.succ)) ^ p.val -
          MvPolynomial.X (finProdFinEquiv (k.castSucc, j k.succ)) ^ p.val)) ∧
      K.iCycles i z = (1 : O) ⊗ₜ[Habiro, localPoint p n]
        stageClassF A V i (toEnvelopeF U (P₀
          (MvPolynomial.X (finProdFinEquiv (0, j 0)) ^ p.val)) * ∏ k, toEnvelopeF U (u k)) ∧
      (htNatF hn i).hom.app A (α ⊗ₜ[O] twistGenerator p n i) =
        (localHomologyF p n (hn ▸ p.property.one_lt) i).hom.app A (K.homologyπ i z) := by
  intro O a α U K P₀
  obtain ⟨u, z, hu, hz, hy⟩ := htNat_labels hn i A V j
  let f := GO[p,n].map (nerveChange.hom.app A)
  refine ⟨fun k => toF U (u k), cyclesMap f i z,
    fun k => change_dividedPower U _ _ _ (hu k), ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (cyclesMap_i f i) z).trans ?_
    refine (congrArg (f.f i) hz).trans ?_
    refine (ModuleCat.ExtendScalars.map_tmul (localPoint p n) ((nerveChange.hom.app A).f i)
      1 _).trans ?_
    exact congrArg (fun y : ((EF).obj A).X i => (1 : O) ⊗ₜ[Habiro, localPoint p n] y)
      ((change_stageClass A V i _).trans
        (congrArg (stageClassF A V i) (change_powerProduct U _ u)))
  · let h := (localHomologyF p n (hn ▸ p.property.one_lt) i).hom.app A
    let g := H[p,n,i].map ((localFibreFunctor p n).map (cohomologyChange.app A))
    refine (ConcreteCategory.congr_hom (change_ht hn i A).symm
      (α ⊗ₜ[O] twistGenerator p n i)).trans ?_
    refine (congrArg g hy).trans ?_
    refine (ConcreteCategory.congr_hom (change_localHomology p n (hn ▸ p.property.one_lt)
      i A).symm _).trans ?_
    exact congrArg h (ConcreteCategory.congr_hom (homologyπ_naturality f i) z)

end HodgeTate

/-! ## The integral special fibre -/

section SpecialFibre

open AlgebraicGeometry Masullo.Complete.UncompletedCrystalline
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)

/-- Derived reduction of multiplication at `q = 1` on the strict models. -/
@[expose] def specialChange :
    habiroCohomologyComplex ⋙ DerivedCategory.Q ⋙ fibreAtOne ≅
      envelopeCohomologyComplex dataF ⋙ DerivedCategory.Q ⋙ fibreAtOne :=
  Functor.isoWhiskerRight (@asIso _ _ _ _ _ isIso_cohomologyComplexChange)
    (DerivedCategory.Q ⋙ fibreAtOne)

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. Reduce the `F` model using
the same integral presentation and the classical comparison of forms. -/
@[expose] def chartComparisonF :
    envelopeCohomologyComplex dataF ⋙ DerivedCategory.Q ⋙ fibreAtOne ≅
      forms ⋙ DerivedCategory.Q :=
  specialChange.symm ≪≫ chartComparison

/-- The affine square with the de Rham comparison. -/
theorem change_atOne (A : SmoothZ) :
    fibreAtOne.map (DerivedCategory.Q.map (cohomologyComplexChange.app A)) ≫
      chartComparisonF.hom.app A = chartComparison.hom.app A :=
  specialChange.hom_inv_id_app_assoc A _

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. The affine square
continues to commute with the same integral crystalline comparison,
normalized by its restriction to the trivial thickenings. -/
theorem change_uncompleted_crystalline :
    ∃ c : forms ⋙ DerivedCategory.Q ⋙ lift ≅ smoothSpec.rightOp ⋙ crystallineCohomology,
      (∀ A : SmoothZ, c.hom.app A ≫ crystallineToFunctions.app (op (smoothSpec.obj (op A))) =
        affineDeRham.hom.app A ≫ deRhamToFunctions.app (op (smoothSpec.obj (op A)))) ∧
      ∀ A : SmoothZ,
        lift.map (fibreAtOne.map (DerivedCategory.Q.map (cohomologyComplexChange.app A))) ≫
          lift.map (chartComparisonF.hom.app A) ≫ c.hom.app A =
        lift.map (chartComparison.hom.app A) ≫ c.hom.app A := by
  obtain ⟨c, hc, _⟩ := chart_crystalline
  refine ⟨c, hc, fun A => ?_⟩
  rw [← Category.assoc, ← Functor.map_comp, change_atOne]

variable {X : SmSch}
  (M : HyperModel (Scheme.AffineEtale.topology X.obj) (chartRule X))

/-- Both chart units commute with derived reduction and change of envelope. -/
theorem change_fibre_unit (U : X.obj.AffineEtaleᵒᵖ) :
    specialChange.hom.app ((Descent.chartRings X).obj U) ≫
      fibreAtOne.map (DerivedCategory.Q.map ((changeModel X M).unit.app U)) =
    fibreAtOne.map (DerivedCategory.Q.map (M.unit.app U)) :=
  let L := DerivedCategory.Q ⋙ fibreAtOne
  (L.map_comp ((chartRuleChange X).app U) ((changeModel X M).unit.app U)).symm.trans
    (congrArg L.map (NatTrans.congr_app (changeModel_unit X M) U))

section

private theorem isIso_of_units {C : Type*} [Category* C] {A A' B : C}
    (e : A ≅ A') (i : A ≅ B) (j : A' ⟶ B) (h : e.hom ≫ j = i.hom) : IsIso j :=
  IsIso.of_isIso_fac_left h

end

theorem isIso_fibre_unitF (U : X.obj.AffineEtaleᵒᵖ) :
    IsIso (fibreAtOne.map (DerivedCategory.Q.map ((changeModel X M).unit.app U))) := by
  let e := specialChange.app ((Descent.chartRings X).obj U)
  let b := @asIso _ _ _ _ _ (isIso_fibre_unit M U)
  exact isIso_of_units e b _ (change_fibre_unit M U)

/-- The restriction from the common injective resolution, using the
`F` chart unit and the `F` comparison with forms. -/
@[expose] def restrictToFormsF (U : X.obj.AffineEtale) :
    fibreAtOne.obj M.sections ⟶
      DerivedCategory.Q.obj (forms.obj ((Descent.chartRings X).obj (op U))) :=
  fibreAtOne.map (DerivedCategory.Q.map (limit.π M.val (op U))) ≫
    (@asIso _ _ _ _ _ (isIso_fibre_unitF M (op U))).inv ≫
      chartComparisonF.hom.app ((Descent.chartRings X).obj (op U))

section

private theorem restrict_eq {C : Type*} [Category* C] {A A' B D : C}
    (e : A ≅ A') (i : A ≅ B) (j : A' ≅ B) (f : A ⟶ D) (g : A' ⟶ D)
    (hi : e.hom ≫ j.hom = i.hom) (hf : e.hom ≫ g = f) :
    j.inv ≫ g = i.inv ≫ f := by
  rw [← cancel_epi i.hom, Iso.hom_inv_id_assoc, ← hi, Category.assoc, Iso.hom_inv_id_assoc, hf]

end

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. The restrictions from
étale hypercohomology agree on every affine étale chart. -/
theorem change_restrictToForms (U : X.obj.AffineEtale) :
    restrictToFormsF M U = restrictToForms M U :=
  let A := (Descent.chartRings X).obj (op U)
  congrArg (fibreAtOne.map (DerivedCategory.Q.map (limit.π M.val (op U))) ≫ ·)
    (restrict_eq (specialChange.app A) (@asIso _ _ _ _ _ (isIso_fibre_unit M (op U)))
      (@asIso _ _ _ _ _ (isIso_fibre_unitF M (op U)))
      (chartComparison.hom.app A) (chartComparisonF.hom.app A)
      (change_fibre_unit M (op U)) (change_atOne A))

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. One geometric comparison
of functors to integral de Rham and classical crystalline cohomology works
simultaneously with the two systems of chart restrictions. -/
theorem change_crystalline_global :
    ∃ (N : NaturalValues) (d : N.C ⋙ fibreAtOne ⋙ lift ≅ deRhamCohomology)
      (c : deRhamCohomology ≅ crystallineCohomology),
      N.Geometric ∧ IsIso (Functor.whiskerRight N.u fibreAtOne) ∧
      IsIso (Functor.whiskerRight N.v fibreAtOne) ∧ N.ChartCompatible d ∧
      c.hom ≫ crystallineToFunctions = deRhamToFunctions ∧
      ∀ (Y : SmSch) (T : ThreeValues Y) (U : Y.obj.AffineEtale),
        d.hom.app (op Y) ≫ deRhamCohomology.map (chartMap Y U).op =
          lift.map (fibreAtOne.map (N.k Y T).hom ≫ restrictToFormsF T.et U) ≫
            affineDeRham.hom.app ((Descent.chartRings Y).obj (op U)) := by
  obtain ⟨N, d, c, hg, hu, hv, hd, _, hc⟩ := crystallineComparison
  refine ⟨N, d, c, hg, hu, hv, hd, hc, fun Y T U => ?_⟩
  exact (hd Y T U).trans (congrArg (fun q =>
    lift.map (fibreAtOne.map (N.k Y T).hom ≫ q) ≫
      affineDeRham.hom.app ((Descent.chartRings Y).obj (op U)))
    (change_restrictToForms T.et U).symm)

end SpecialFibre

/-! ## Affine Taylor completion and the framed comparison -/

section Taylor

open TaylorNatural Higher

/-- Change of the intrinsic affine complexes at `q = 1`. -/
@[expose] def omegaChange :
    habiroCohomology ⋙ taylorCompletionFunctor ≅
      envelopeCohomology dataF ⋙ taylorCompletionFunctor :=
  Functor.isoWhiskerRight (@asIso _ _ _ _ _ isIso_cohomologyChange) taylorCompletionFunctor

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The two envelopes
have the same normalized Taylor cochains over the completed base. -/
@[expose] def taylorF :
    envelopeCohomology dataF ⋙ taylorCompletionFunctor ≅ restrictedCochains :=
  omegaChange.symm ≪≫ completedComparison

/-- Compatibility of the affine Taylor comparison with the change
on derived cohomology. -/
theorem change_taylor_affine (A : SmoothZ) :
    taylorCompletionFunctor.map (cohomologyChange.app A) ≫ taylorF.hom.app A =
      completedComparison.hom.app A :=
  omegaChange.hom_inv_id_app_assoc A _

/-- The comparison on the `F` side recovers the map of the original
presentations after the two units. This fixes the normalization. -/
theorem taylorF_fac (A : SmoothZ) :
    derivedTotalChange.app A ≫ cohomologyUnitF.app A ≫
      taylorCompletionUnit.app ((envelopeCohomology dataF).obj A) ≫ taylorF.hom.app A =
        TaylorNatural.comparison.app A := by
  rw [← Category.assoc, cohomologyUnitF_change, Category.assoc, ← Category.assoc
    (cohomologyChange.app A), (change_completion A).2, Category.assoc, change_taylor_affine]
  exact (Category.assoc _ _ _).symm.trans (NatTrans.congr_app completedComparison_fac A)

local notation "EvD" => ChainAlgebra.evaluation (CommRingCat.of Habiro) ⋙ DerivedCategory.Q

/-- The same affine square starts on the multiplicative models. -/
theorem change_taylor_algebra (A : SmoothZ) :
    taylorCompletionFunctor.map ((EvD).map (algebraChange.app A)) ≫
        taylorCompletionFunctor.map (realizeF A).hom ≫ taylorF.hom.app A =
      taylorCompletionFunctor.map (realizesAffine.hom.app A) ≫ completedComparison.hom.app A := by
  rw [← Category.assoc, ← Functor.map_comp, algebraChange_realizes, Functor.map_comp,
    Category.assoc, change_taylor_affine]

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "resD" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
local notation "Hcomp" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)

variable {R : Type} [CommRing R] [Algebra S R] {d k : ℕ}
  (E : FramedPresentation d k R) (A : SmoothZ)
  (φ : (R ⧸ Ideal.span {algebraMap S R h}) ≃+* A.obj)

/-- Paper: Complete Theorem I.3.2.4.1, p. 88. The framed zigzag followed
by restriction of scalars in the derived category. -/
@[expose] def framedCommon :
    (resD).obj ((Qh).obj ((Hcomp).obj E.L)) ≅ restrictedCochains.obj A :=
  (resD).mapIso (framedEquiv E A φ) ≪≫ restrictCochainsIso.app A

/-- The frame maps to the intrinsic complex using the tensor envelope. -/
@[expose] def framedB :
    (resD).obj ((Qh).obj ((Hcomp).obj E.L)) ≅ taylorCompletionFunctor.obj (habiroCohomology.obj A) :=
  framedCommon E A φ ≪≫ (completedComparison.app A).symm

/-- The frame maps to the intrinsic complex using the prime-power subalgebra. -/
@[expose] def framedF :
    (resD).obj ((Qh).obj ((Hcomp).obj E.L)) ≅
      taylorCompletionFunctor.obj ((envelopeCohomology dataF).obj A) :=
  framedCommon E A φ ≪≫ (taylorF.app A).symm

/-- Paper: Complete Theorem I.3.2.4.1, p. 88. The specified zigzag
through the common Taylor model commutes with change of envelope. -/
theorem change_framed :
    (framedB E A φ).hom ≫ taylorCompletionFunctor.map (cohomologyChange.app A) =
      (framedF E A φ).hom := by
  refine (cancel_mono (taylorF.hom.app A)).mp ?_
  rw [Category.assoc, change_taylor_affine]
  change ((framedCommon E A φ).hom ≫ (completedComparison.app A).inv) ≫
      (completedComparison.app A).hom =
    ((framedCommon E A φ).hom ≫ (taylorF.app A).inv) ≫ (taylorF.app A).hom
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id]

end Taylor

/-! ## Completion of the structure sheaf

Work on the identified site, with the actual `F` structure algebras pulled
back along `siteChange`. Quotients are cokernels in sheaves, as in §I.3.2.1.
-/

section Sheaves

open Masullo.Complete.CrystallineSite Masullo.Foundations

local notation "underlyingH" =>
  (forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙ forget₂ (AlgCat Habiro) (ModuleCat Habiro))
local notation "ModSh[" X "]" => Sheaf (topology X) (ModuleCat Habiro : Type 1)

variable (X : SmSch)

/-- The structure sheaf read in the charts of the identified site. -/
@[expose] def structureF : ModSh[X] :=
  ⟨((siteChange X).op ⋙ structureAlgebrasF X) ⋙ underlyingH,
    (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerRight (structureChange X) underlyingH)).mp
      (structureAlgebras_isSheaf X)⟩

/-- The sheaf isomorphism induced by multiplication on the chart rings. -/
@[expose] def sheafChange : structureSheaf X ≅ structureF X :=
  ObjectProperty.isoMk _ ((structureSheafIso X).symm ≪≫
    Functor.isoWhiskerRight (structureChange X) underlyingH)

/-- On the two structure sheaves multiplication induces an
isomorphism of the cokernels of each power of h. -/
@[expose] def quotientSheafChange (s : ℕ) :
    quotientSheaf X s ≅ cokernel (hPowMul X s (structureF X)) :=
  cokernel.mapIso (hPowMul X s (structureSheaf X)) (hPowMul X s (structureF X))
    (sheafChange X) (sheafChange X) (by
      rw [hPowMul, hPowMul, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])

theorem quotientSheafChange_projection (s : ℕ) :
    quotientProjection X s ≫ (quotientSheafChange X s).hom =
      (sheafChange X).hom ≫ cokernel.π (hPowMul X s (structureF X)) :=
  cokernel.π_desc _ _ _

/-- The tower on the `F` structure sheaf. We give the transition on
cokernels by transport and verify it on the quotient projections. -/
@[expose] def towerF : ℕᵒᵖ ⥤ ModSh[X] :=
  (quotientTower X).copyObj (fun i => cokernel (hPowMul X i.unop (structureF X)))
    (fun i => quotientSheafChange X i.unop)

/-- The isomorphism of the two towers. -/
@[expose] def towerChange : quotientTower X ≅ towerF X :=
  (quotientTower X).isoCopyObj _ (fun i => quotientSheafChange X i.unop)

/-- The transition on the `F` side really is reduction modulo the lower
power of `h`. -/
theorem towerF_projection (s : ℕ) :
    cokernel.π (hPowMul X (s + 1) (structureF X)) ≫
        (towerF X).map (homOfLE (s.le_add_right 1)).op =
      cokernel.π (hPowMul X s (structureF X)) := by
  have w := (towerChange X).hom.naturality (homOfLE (s.le_add_right 1)).op
  rw [quotientTower_map_succ] at w
  apply (cancel_epi (sheafChange X).hom).mp
  erw [← Category.assoc, ← quotientSheafChange_projection, ← quotientSheafChange_projection,
    Category.assoc]
  exact (congrArg (quotientProjection X (s + 1) ≫ ·) w.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (quotientSheafChange X s).hom)
      (quotientProjection_quotientSheafMap X s)))

/-- Multiplication on the inverse limits of the structure sheaves. -/
@[expose] def completedSheafChange : completedSheaf X ≅ limit (towerF X) :=
  lim.mapIso (towerChange X)

/-- The map from the `F` structure sheaf to its completion. -/
@[expose] def completionSheafMapF : structureF X ⟶ limit (towerF X) :=
  (sheafChange X).inv ≫ completionSheafMap X ≫ (completedSheafChange X).hom

theorem change_completionSheaf :
    (sheafChange X).hom ≫ completionSheafMapF X =
      completionSheafMap X ≫ (completedSheafChange X).hom :=
  (sheafChange X).hom_inv_id_assoc _

/-- The completion unit on `F` is pinned by every cokernel projection. -/
theorem completionSheafMapF_projection (s : ℕ) :
    completionSheafMapF X ≫ limit.π (towerF X) (op s) =
      cokernel.π (hPowMul X s (structureF X)) := by
  apply (cancel_epi (sheafChange X).hom).mp
  erw [← Category.assoc, change_completionSheaf, ← quotientSheafChange_projection, Category.assoc]
  exact (congrArg (completionSheafMap X ≫ ·) (limMap_π (towerChange X).hom (op s))).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (quotientSheafChange X s).hom)
      (completionSheafMap_completedProjection X s)))

end Sheaves

section SiteSections

open Masullo.Complete.CrystallineSite Masullo.Foundations

local notation "ModSh[" X "]" => Sheaf (topology X) (ModuleCat Habiro : Type 1)
local notation "Dplus" => DerivedCategory.Plus (ModuleCat Habiro : Type 1)
variable (X : SmSch)

/-- Derived sections of a sheaf in degree zero, on the identified site. -/
@[expose] def sectionsOfSheaf : ModSh[X] ⥤ Dplus :=
  ObjectProperty.lift _ (CochainComplex.singleFunctor (ModSh[X]) 0)
    (fun A => (ChartSite.inDegreeZero A).property) ⋙ DerivedCategory.Plus.Q ⋙
      ChartSite.derivedGlobalSections Habiro (topology X)

/-- Change of site cohomology before completion. -/
@[expose] def siteCohomologyChange :
    CrystallineSite.cohomology X ≅ (sectionsOfSheaf X).obj (structureF X) :=
  (sectionsOfSheaf X).mapIso (sheafChange X)

/-- Change of site cohomology after completion. -/
@[expose] def completedSiteChange :
    completedSiteCohomology X ≅ (sectionsOfSheaf X).obj (limit (towerF X)) :=
  (sectionsOfSheaf X).mapIso (completedSheafChange X)

/-- The vertical isomorphisms are induced by the multiplications on the
sheaf and on the full tower of its quotients. -/
theorem change_site_unit :
    (siteCohomologyChange X).hom ≫ (sectionsOfSheaf X).map (completionSheafMapF X) =
      completionMap X ≫ (completedSiteChange X).hom :=
  let L := sectionsOfSheaf X
  (L.map_comp (sheafChange X).hom (completionSheafMapF X)).symm.trans
    ((congrArg L.map (change_completionSheaf X)).trans (L.map_comp _ _))

end SiteSections

section Abutments

variable (p : Nat.Primes) (n : ℕ) [NeZero n] (X : SmSch) (d : ℕ)

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The map of abutments
induced by the change of structure sheaf, before choosing a filtration. -/
@[expose] def spectralAbutmentChange :
    hodgeTateSiteTarget p n X d ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{0} (localCycl p n)) (d : ℤ)).obj
        (localFibre p n (DerivedCategory.Plus.ι.obj ((sectionsOfSheaf X).obj (structureF X)))) :=
  (DerivedCategory.Plus.ι ⋙ localFibreFunctor p n ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{0} (localCycl p n)) (d : ℤ)).mapIso
      (siteCohomologyChange X)

/-- The two routes from the site to the étale abutment induce the same
inverse image of every step of a filtration. This applies in particular to
the filtration in `hodgeTate_spectralSequence_site_etale`. -/
theorem change_spectral (T : ThreeValues X)
    (a : DerivedCategory.Plus.ι.obj (CrystallineSite.cohomology X) ≅ T.site.sections)
    (b : T.et.sections ≅ (Descent.etaleSections X habiroCohomologyShifted)⟦(1 : ℤ)⟧)
    (V : Submodule (localCycl p n) (hodgeTateTarget p n X d)) :
    let e := spectralAbutmentChange p n X d
    let g := hodgeTateTargetMap T p n a b d
    (V.comap (e.inv ≫ g).hom).comap e.hom.hom = V.comap g.hom := by
  intro e g
  change V.comap (e.hom ≫ e.inv ≫ g).hom = V.comap g.hom
  rw [Iso.hom_inv_id_assoc]

end Abutments

section Crystals

open Masullo.Complete.Crystals Masullo.ADII.Site.ChartLabels
open Masullo.Foundations.ChartSite Masullo.Foundations.ChartSite.EtaleChart
open Masullo.Complete.CrystallineSite (diagram)

variable (X : SmSch) {C : Type*} [Category* C]
local notation "SiteB" => ObjectProperty.FullSubcategory (finiteLocallyFreeCrystal (diagram X))
local notation "SiteF" => ObjectProperty.FullSubcategory (finiteLocallyFreeCrystal (diagramF X))
local notation "RX" => etaleRings X

/-- Change of envelope followed by any functor on crystals, in particular a
completion. The direction uses pushforward on the identified sites. -/
@[expose] def realizationChange (L : SiteB ⥤ C) :
    (((connChange X).functor ⋙ toCrystalF X) ⋙ changeCrystal X) ⋙ L ≅ toCrystalB X ⋙ L :=
  Functor.isoWhiskerRight (changeSquare_pushforward X) L

/-- A comparison on crystals, for example a completion unit, gives the
same map on both realizations of every connection. -/
theorem change_crystal_comparison (c : ComparisonConstruction SiteB C) (A : ConnPair RX) :
    (realizationChange X c.source).hom.app A ≫ c.arrow.app ((toCrystalB X).obj A) =
      c.arrow.app ((changeCrystal X).obj ((toCrystalF X).obj ((connChange X).functor.obj A))) ≫
        (realizationChange X c.target).hom.app A :=
  change_comparison c ((changeSquare_pushforward X).app A)

end Crystals

/-! ## Taylor completion and descent -/

section GlobalTaylor

open AlgebraicGeometry Masullo.Complete.CrystallineSite
open Masullo.Complete.CrystallineSite.TaylorGlobal
open Masullo.Complete.CrystallineSite.PairedSite

local notation "Tay" => (taylorCompletionComplex : Cx ⥤ Cx)
local notation "Q" => DerivedCategory.Q
local notation "Et[" X "]" => Scheme.AffineEtale.topology (ObjectProperty.FullSubcategory.obj X)

section

private theorem post_natural {C : Type*} [Category.{0} C] [EssentiallySmall.{0} C]
    [HasLimitsOfShape Cᵒᵖ Cx] {G G' : Cᵒᵖ ⥤ Cx} (u : G ⟶ G') :
    taylorCompletionFunctor.map ((Q).map (limMap u)) ≫
        (taylorCompletionComplexIso (limit G')).hom ≫ (Q).map (limit.post G' Tay) =
      ((taylorCompletionComplexIso (limit G)).hom ≫ (Q).map (limit.post G Tay)) ≫
        (Q).map (limMap (Functor.whiskerRight u Tay)) := by
  rw [← Category.assoc, taylorCompletionComplexIso_natural, Category.assoc,
    ← Functor.map_comp, limit.map_post, Functor.map_comp, Category.assoc]

end

/-- Paper: Complete Theorem I.3.2.1.4, p. 85, second arrow.
On models related by a map of resolutions, completing the induced
map on sections and taking sections of the completed map give the same
square. The unit equation identifies the latter map on affine charts. -/
theorem change_taylor {X : SmSch} (M : HabiroModel)
    (N : HyperModel (Et[X]) (chartRuleF X)) (u : (M.model X).val ⟶ N.val)
    (hu : (M.model X).unit ≫ u = chartRuleChange X ≫ N.unit) :
    taylorCompletionFunctor.map ((Q).map (limMap u)) ≫ completionToSections N =
      etaleCompletion M X ≫ (Q).map (limMap (Functor.whiskerRight u Tay)) ∧
    (etaleOmega M X).unit ≫ Functor.whiskerRight u Tay =
      Functor.whiskerRight (chartRuleChange X) Tay ≫ Functor.whiskerRight N.unit Tay := by
  constructor
  · exact post_natural u
  · exact (Functor.whiskerRight_comp (M.model X).unit u Tay).symm.trans
      ((congrArg (Functor.whiskerRight · Tay) hu).trans (Functor.whiskerRight_comp _ _ Tay))

variable (M : HabiroModel) {X Y : SmSch}

/-- The completed unit of the F model, on the common injective resolution. -/
@[expose] def omegaUnitF (X : SmSch) :
    chartRuleF X ⋙ Tay ⟶ (M.model X).val ⋙ Tay :=
  Functor.whiskerRight (changeModel X (M.model X)).unit Tay

/-- The two chart units identify the completed resolution used to compute
sections and the entire diagram of the affine comparison. -/
theorem change_omega_unit (X : SmSch) :
    Functor.whiskerRight (chartRuleChange X) Tay ≫ omegaUnitF M X =
      (etaleOmega M X).unit :=
  (Functor.whiskerRight_comp (chartRuleChange X) (changeModel X (M.model X)).unit Tay).symm.trans
    (congrArg (Functor.whiskerRight · Tay) (changeModel_unit X (M.model X)))

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The completed F unit
really gives a hypersheafification on the same injective resolution. -/
theorem omegaUnitF_isLocal (X : SmSch) :
    IsLocalQuasiIso (Et[X]) (omegaUnitF M X) := by
  let e := Functor.isoWhiskerRight (@asIso _ _ _ _ _ (isIso_chartRuleChange X)) Tay
  have h : omegaUnitF M X = e.inv ≫ (etaleOmega M X).unit :=
    Functor.whiskerRight_comp (@asIso _ _ _ _ _ (isIso_chartRuleChange X)).inv
      (M.model X).unit Tay
  rw [h]
  exact isLocalQuasiIso_comp_of_isIso e.inv (etaleOmega M X).isLocal

/-- The completed chart model with the F unit. -/
@[expose] def etaleOmegaF (X : SmSch) : HyperModel (Et[X]) (chartRuleF X ⋙ Tay) :=
  { etaleOmega M X with unit := omegaUnitF M X, isLocal := omegaUnitF_isLocal M X }

section

private theorem map_square {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    {A B X Y : C} {u : A ⟶ X} {v : B ⟶ Y} {g : A ⟶ B} {p : X ⟶ Y}
    (w : u ≫ p = g ≫ v) : L.map u ≫ L.map p = L.map g ≫ L.map v :=
  (L.map_comp u p).symm.trans ((congrArg L.map w).trans (L.map_comp g v))

private theorem change_unit_pull {C : Type*} [Category* C] {X Y X' Y' A B : C}
    (x : X ≅ X') (y : Y ≅ Y') {u : X ⟶ A} {v : Y ⟶ B} {u' : X' ⟶ A}
    {v' : Y' ⟶ B} {f : X ⟶ Y} {g : X' ⟶ Y'} {p : A ⟶ B}
    (hu : x.hom ≫ u' = u) (hv : y.hom ≫ v' = v)
    (hf : f ≫ y.hom = x.hom ≫ g) (hp : u ≫ p = f ≫ v) : u' ≫ p = g ≫ v' := by
  rw [← cancel_epi x.hom, ← Category.assoc, hu, hp, ← hv, ← Category.assoc, hf, Category.assoc]

end

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. On every pair of charts
the completed substitution extends the `F` affine map via the `F` units. -/
theorem change_taylor_pair (f : X ⟶ Y) (p : ChartPairs f) :
    (omegaUnitF M Y).app ((pairTarget f).obj p) ≫ (Tay).map ((M.pull f).app p) =
      (Tay).map ((envelopeCohomologyComplex dataF).map ((pairRingMap f).app p)) ≫
        (omegaUnitF M X).app ((pairSource f).obj p) := by
  let t := (pairTarget f).obj p
  let s := (pairSource f).obj p
  let e := @asIso _ _ _ _ _ isIso_cohomologyComplexChange
  let u := (pairRingMap f).app p
  have w := change_unit_pull (e.app ((Descent.chartRings Y).obj t))
    (e.app ((Descent.chartRings X).obj s))
    (u := (M.model Y).unit.app t) (v := (M.model X).unit.app s)
    (u' := (changeModel Y (M.model Y)).unit.app t) (v' := (changeModel X (M.model X)).unit.app s)
    (f := habiroCohomologyComplex.map u) (g := (envelopeCohomologyComplex dataF).map u)
    (p := (M.pull f).app p)
    (NatTrans.congr_app (changeModel_unit Y (M.model Y)) t)
    (NatTrans.congr_app (changeModel_unit X (M.model X)) s)
    (cohomologyComplexChange.naturality u) (HabiroModel.unit_pull_app f M p)
  exact map_square Tay w

/-- Paper: Complete Theorem I.3.2.1.4, p. 85, first arrow.
The comparison on the completed structure sheaf of the identified site,
with the unit of the completed chart model on the F side. -/
@[expose] def siteOmegaF (N : PairedSite.NaturalComparison) (X : SmSch) :
    DerivedCategory.Plus.ι.obj ((sectionsOfSheaf X).obj (limit (towerF X))) ≅
      (etaleOmega M X).sections :=
  (DerivedCategory.Plus.ι.mapIso (completedSiteChange X)).symm ≪≫
    @asIso _ _ _ _ _ (siteToOmega_isIso N M X)

/-- The first square of (I.3.2.1.5). The right vertical identification
uses the same completed resolution, with units related by `change_omega_unit`. -/
theorem change_siteOmega (N : PairedSite.NaturalComparison) (X : SmSch) :
    DerivedCategory.Plus.ι.map (completedSiteChange X).hom ≫ (siteOmegaF M N X).hom =
      siteToOmega N M X :=
  (DerivedCategory.Plus.ι.mapIso (completedSiteChange X)).hom_inv_id_assoc
    (siteToOmega N M X)

/-- The square on the identified sites commutes with completed pullback
for each pair of schemes. -/
theorem change_site_pullback (N : PairedSite.NaturalComparison) (f : X ⟶ Y) :
    DerivedCategory.Plus.ι.map (PairedSite.completedPullback f) ≫
        DerivedCategory.Plus.ι.map (completedSiteChange X).hom ≫ (siteOmegaF M N X).hom =
      (DerivedCategory.Plus.ι.map (completedSiteChange Y).hom ≫ (siteOmegaF M N Y).hom) ≫
        (Q).map (omegaPairMap M f) ∧
    taylorCompletionFunctor.map (M.pullback f) ≫ etaleCompletion M X =
      etaleCompletion M Y ≫ (Q).map (omegaPairMap M f) := by
  refine ⟨?_, (omegaPairMap_natural N M f).2⟩
  exact (congrArg (DerivedCategory.Plus.ι.map (PairedSite.completedPullback f) ≫ ·)
    (change_siteOmega M N X)).trans ((omegaPairMap_natural N M f).1.trans
      (congrArg (· ≫ (Q).map (omegaPairMap M f)) (change_siteOmega M N Y).symm))

end GlobalTaylor
end Masullo.Complete.Globalisation.PrimePower
