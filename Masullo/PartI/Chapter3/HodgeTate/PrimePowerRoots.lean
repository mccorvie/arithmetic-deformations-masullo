module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.LocalCoefficients
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.AdamsStages
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.Spectral
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeComparison
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Etale
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
public import Masullo.PartII.Chapter3.Comparisons.Interpolation
public import Masullo.Supplement.HabiroTests.IntegralRootTests
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots_Imports

/-! Complete, Part I, Chapter 3, §§I.3.1.4–I.3.1.5, pp. 79–82.

The Hodge–Tate comparison at a primitive `p`th root of unity (Theorem I.3.1.4.1),
the Hodge–Tate spectral sequence (Proposition I.3.1.4.2, in `PrimePowerRoots.Spectral`), the change of envelope at
`q = ζ_{p^a}` after localization at `p` (Proposition I.3.1.5.1) and the torsion class at
a root of order `p^a`, `a ≥ 2` (Proposition I.3.1.5.2).

The coefficients are the *localized* cyclotomic ring `O = O_m ⊗_ℤ ℤ_(p) = ℤ_(p)[ζ_m]` of
(I.3.1.4.1): no `(q−1)`-adic or `p`-adic completion enters. -/


public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" c "]" => algebraMap S Habiro c

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

/-! ### Theorem I.3.1.4.1: the Hodge–Tate comparison at a primitive `p`th root of unity -/

/-- Paper: Complete Theorem I.3.1.4.1 (proof), p. 80. A polynomial in the variables of a toric
presentation, as an element of the algebra of fractions `B = U.toAmbient.Bf U.J` (the original,
uncompleted envelope). -/
@[expose] def ofPoly {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    (f : MvPolynomial (Fin e) S) : U.toAmbient.Bf U.J :=
  algebraMap (MvPolynomial (Fin e) S) (U.toAmbient.Bf U.J) f

/-- Paper: Complete Theorem I.3.1.4.1 (proof), p. 80. A polynomial in the variables of a toric
presentation, as an element of the factorially completed original envelope `𝒟_ℋ(P,J)`: its
residue in the completion of the algebra of fractions. -/
@[expose] def ofPhabiro {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    (f : MvPolynomial (Fin e) S) : U.habiroEnvelope :=
  U.toHabiroEnvelope (ofPoly U f)

/-- Paper: Complete Theorem I.3.1.4.1 (proof), p. 80. The element of `B` attached to a polynomial
is its image under the structure map of the ambient polynomial ring. -/
theorem ofPoly_def {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    (f : MvPolynomial (Fin e) S) :
    ofPoly U f = algebraMap (MvPolynomial (Fin e) S) (U.toAmbient.Bf U.J) f := by rfl

/-- Paper: Complete Theorem I.3.1.4.1 (proof), p. 80. The completed element is the residue of the
element of `B`. -/
theorem ofPhabiro_def {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    (f : MvPolynomial (Fin e) S) : ofPhabiro U f = U.toHabiroEnvelope (ofPoly U f) := by rfl

/-- Paper: Complete Theorem I.3.1.4.1 (proof), p. 80. The variable `X_a` of the label `a` in block
`b` of the stage presentation, raised to the power `e`; for `e = p` this is the element
`X_a^p` used to define the structure map `θ`. -/
@[expose] def habiroLabelPower (A : SmoothZ) (V : generatingSets A.obj) (n e : ℕ)
    (b : Fin (n+1)) (i : Fin V.val.card) : ((stage A V).blocks n).habiroEnvelope :=
  ofPhabiro ((stage A V).blocks n) (MvPolynomial.X (finProdFinEquiv (b, i)) ^ e)

/-- Paper: Complete Theorem I.3.1.4.1 (proof), p. 80. An element of the stage
`𝒟_ℋ(P_V(n))` of the original envelope, as a degree-`n` cochain of the nerve `E(A)`. -/
@[expose] def habiroStageClass (A : SmoothZ) (V : generatingSets A.obj) (n : ℕ)
    (b : ((stage A V).blocks n).habiroEnvelope) :
    ((totalComplex habiroData A).extend upN).X (n : ℤ) :=
  let x : (totalComplex habiroData A).X n :=
    ((colimit.ι (stages habiroData A) V).app ⦋n⦌).hom b
  ((totalComplex habiroData A).extendXIso upN (i := n) (i' := n) rfl).inv x

/-- Paper: Complete Theorem I.3.1.4.1 (proof), p. 80. Scalars are unchanged: the residue of a
scalar polynomial is the scalar of `ℋ`. -/
theorem ofPhabiro_algebraMap {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (s : S) :
    ofPhabiro U (algebraMap S (MvPolynomial (Fin e) S) s) =
      algebraMap Habiro U.habiroEnvelope t[s] :=
  U.toHabiroEnvelope_algebraMap s

/-- Paper: Complete Theorem I.3.1.4.1 (proof), p. 80. The cochain attached to a stage element is
its image in the degreewise colimit over presentations. -/
theorem habiroStageClass_def (A : SmoothZ) (V : generatingSets A.obj) (n : ℕ)
    (b : ((stage A V).blocks n).habiroEnvelope) :
    habiroStageClass A V n b =
      ((totalComplex habiroData A).extendXIso upN (i := n) (i' := n) rfl).inv
        (((colimit.ι (stages habiroData A) V).app ⦋n⦌).hom b) := by rfl

/-- Paper: Complete Theorem I.3.1.4.1 (proof), p. 80. The label power is the residue of the
`e`-th power of the corresponding variable. -/
theorem habiroLabelPower_def (A : SmoothZ) (V : generatingSets A.obj) (n e : ℕ)
    (b : Fin (n+1)) (i : Fin V.val.card) :
    habiroLabelPower A V n e b i =
      ofPhabiro ((stage A V).blocks n) (MvPolynomial.X (finProdFinEquiv (b, i)) ^ e) := by rfl

section LabelNonvanishing

open scoped Pointwise

private theorem polynomial_vanishes {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (x : MvPolynomial (Fin e) S) (hx : ofPhabiro U x = 0) :
    Ideal.Quotient.mk (Ideal.span {algebraMap S R h}) (U.ε x) = 0 := by
  have hq : Ideal.Quotient.mk (U.fractional.H 1) (ofPoly U x) = 0 :=
    congrArg (fun z : U.fractional.HLimit => z.val 1) hx
  have hp : U.fractional.rho (ofPoly U x) ∈
      ((Nat.factorial 1 : U.specialEnvelope.object) •
        U.specialEnvelope.object.dividedPowers.pdFiltration 1 : Ideal U.specialEnvelope.object) :=
    (Ideal.Quotient.eq_zero_iff_mem.mp hq).2
  rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one] at hp
  have he : U.fractional.rho (ofPoly U x) = algebraMap _ U.C x := by
    obtain ⟨E, hE⟩ := U.toPresentation.localRho_factors ⟨e, ⟨AlgEquiv.refl⟩⟩
    change U.toPresentation.localRho _ (toCompletion _ (algebraMap _ _ x)) = _
    rw [(toCompletion _).commutes, hE]
    exact E.commutes x
  rw [he] at hp
  have hz := (RingHom.congr_fun U.specialAug_spec.1 x).symm.trans
    (RingHom.mem_ker.mp (U.specialAug_spec.2 hp))
  exact (congrArg (Ideal.quotEquivOfEq (pow_one (Ideal.span {algebraMap S R h}))) hz).trans
    (map_zero _)

private theorem map_ofPhabiro {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : MvPolynomial (Fin e) S) :
    ToricPresentation.habiroEnvelopeMap g (ofPhabiro U x) = ofPhabiro V (g.toRingHom x) := by
  rw [ofPhabiro_def, ToricPresentation.habiroEnvelopeMap_apply, ofPhabiro_def, ofPoly_def,
    ofPoly_def]
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  apply congrArg V.toHabiroEnvelope
  rw [← (U.toAmbient.includeFraction U.J p).commutes x,
    ToricPresentation.fractionalMap_includeFraction,
    ← (V.toAmbient.includeFraction V.J p).commutes (g.toRingHom x)]
  exact congrArg (V.toAmbient.includeFraction V.J p) (Subtype.ext
    (IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := V.toAmbient.denoms p)
      (g.maps_denoms p) x))

private theorem label_image (A : SmoothZ) (V W : generatingSets A.obj) (f : V ⟶ W)
    (i : Fin V.val.card) :
    let j := labelMap (𝟙 A) V W (fun _ hx => leOfHom f hx) i
    (((stages habiroData A).map f).app ⦋0⦌).hom (habiroLabelPower A V 0 2 0 i) =
      habiroLabelPower A W 0 2 0 j := by
  intro j
  let a : A ⟶ A := 𝟙 A
  have hw : ∀ x ∈ V.val, a.hom.hom x ∈ W.val := fun _ hx => leOfHom f hx
  obtain ⟨g, hg, hg', hφ⟩ := substitution_app habiroData (stage A V) (stage A W)
    (Algebra.TensorProduct.map (AlgHom.id S S) a.hom.hom.toIntAlgHom)
    (labelMap (𝟙 A) V W hw) (stage_eval_labelMap (𝟙 A) V W hw) ⦋0⦌
  refine (ConcreteCategory.congr_hom hφ (habiroLabelPower A V 0 2 0 i)).trans ?_
  refine (map_ofPhabiro g (MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i)) ^ 2)).trans ?_
  rw [hg', map_pow]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
    Equiv.symm_apply_apply, habiroLabelPower_def]
  rfl

private theorem label_ne_zero (A : SmoothZ) (V : generatingSets A.obj) (i : Fin V.val.card)
    (hi : (V.val.equivFin.symm i).val ^ 2 ≠ 0) :
    habiroStageClass A V 0 (habiroLabelPower A V 0 2 0 i) ≠ 0 := by
  let := generatingSets_filtered A
  let F := stages habiroData A
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj ⦋0⦌
  let c := isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
    (isColimitOfPreserves ev (colimit.isColimit F))
  let x := habiroLabelPower A V 0 2 0 i
  let u := ((colimit.ι F V).app ⦋0⦌).hom
  let e := (totalComplex habiroData A).extendXIso upN (i := 0) (i' := (0 : ℕ)) rfl
  intro h
  have he : u x = u 0 := by
    rw [map_zero]
    exact e.symm.toLinearEquiv.injective (h.trans (map_zero e.symm.toLinearEquiv).symm)
  obtain ⟨W, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' c (i := V) x
    (0 : ((stage A V).blocks 0).habiroEnvelope)).mp he
  let j := labelMap (𝟙 A) V W (fun _ hx => leOfHom f hx) i
  change ((F.map f).app ⦋0⦌).hom x = ((F.map f).app ⦋0⦌).hom 0 at hf
  rw [map_zero] at hf
  have hz := (label_image A V W f i).symm.trans hf
  have hy := polynomial_vanishes ((stage A W).blocks 0)
    (MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), j)) ^ 2) hz
  have hr := congrArg (fiberEquiv A) hy
  rw [map_pow, map_pow, map_pow, map_zero, ToricPresentation.blocks_eval,
    ToricPresentation.blockEval, MvPolynomial.aeval_X, Equiv.symm_apply_apply,
    stage_label] at hr
  have hj : (W.val.equivFin.symm j).val = (V.val.equivFin.symm i).val :=
    congrArg Subtype.val (W.val.equivFin.symm_apply_apply
      ⟨_, leOfHom f (V.val.equivFin.symm i).property⟩)
  exact hi (hj ▸ hr)

end LabelNonvanishing

/-- Paper: Complete Theorem I.3.1.4.1 (proof), p. 80. Sanity witness for the label power on the
line `ℤ[x]`: with the actual generator `x` as the label, the stage class of its `p`-th power
(here the square) is nonzero. This excludes empty label sets and the degenerate case in which
every label equation is reflexive. -/
theorem labels_witness :
    ∃ (V : generatingSets lineZ.obj) (j : Fin V.val.card),
      (V.val.equivFin.symm j).val = (Polynomial.X : Polynomial ℤ) ∧
      habiroStageClass lineZ V 0 (habiroLabelPower lineZ V 0 2 0 j) ≠ 0 := by
  let V : generatingSets lineZ.obj := ⟨{Polynomial.X}, by
    show Algebra.adjoin ℤ (({Polynomial.X} : Finset (Polynomial ℤ)) : Set (Polynomial ℤ)) = ⊤
    simpa only [Finset.coe_singleton] using (Polynomial.adjoin_X (R := ℤ))⟩
  let j : Fin V.val.card := V.val.equivFin ⟨Polynomial.X, Finset.mem_singleton_self _⟩
  have hj : (V.val.equivFin.symm j).val = Polynomial.X := by
    simp only [j, Equiv.symm_apply_apply]
    rfl
  have hx : (Polynomial.X : Polynomial ℤ) ^ 2 ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  exact ⟨V, j, hj, label_ne_zero lineZ V j (by rw [hj]; exact hx)⟩

section StageScalars

open CochainComplex.DerivedExtensionScalars

local notation "BC[" p "," n "," s "]" =>
  (derivedExtensionScalarsGeneral (localStagePoint p n s))

local notation "N[" p "]" =>
  (Submonoid.map (RingHom.toMonoidHom (algebraMap S Habiro))
    (Submonoid.map (RingHom.toMonoidHom (Polynomial.C : ℤ →+* S)) (pComplement p)))
local notation "L[" p "]" => Localization N[p]
local notation "loc[" p "," a "]" => (RingHom.comp (Ideal.Quotient.mk
  (Ideal.map (algebraMap Habiro L[p]) (Ideal.span (Singleton.singleton a))))
    (algebraMap Habiro L[p]))

-- Localizing the Habiro quotient agrees with quotienting the localized ring.
attribute [local instance] Polynomial.algebra in
private theorem stage_point_equiv (p : Nat.Primes) (n s : ℕ) [NeZero n]
    (hn : 1 < n) (hs : 1 ≤ s) :
    ∃ e : (L[p] ⧸ (Ideal.span {t[cycl n ^ s]}).map (algebraMap Habiro L[p])) ≃+* localStage p n s,
      e.toRingHom.comp loc[p,t[cycl n ^ s]] = localStagePoint p n s := by
  let I : Ideal S := Ideal.span {cycl n ^ s}
  let J : Ideal Habiro := Ideal.span {t[cycl n ^ s]}
  let M := (pComplement p).map (Polynomial.C : ℤ →+* S)
  let P := Polynomial (localInts p)
  have : IsLocalization M P := Polynomial.isLocalization (pComplement p) (localInts p)
  have hI : I.map (algebraMap S P) = localStageIdeal p n s := by
    rw [show I = Ideal.span {cycl n ^ s} from rfl, Ideal.map_span, Set.image_singleton, map_pow]
    rfl
  let e : (S ⧸ I) ≃+* (Habiro ⧸ J) := RingEquiv.ofBijective _
    (quotient_bijective (Or.inr ⟨n, hn, rfl⟩) hs)
  let d : (P ⧸ I.map (algebraMap S P)) ≃+* localStage p n s := Ideal.quotEquivOfEq hI
  let l := algebraMap (S ⧸ I) (P ⧸ I.map (algebraMap S P))
  let r := algebraMap (Habiro ⧸ J) (L[p] ⧸ J.map (algebraMap Habiro L[p]))
  have he (f : S) : e (Ideal.Quotient.mk I f) = Ideal.Quotient.mk J t[f] := by rfl
  have hM : (Algebra.algebraMapSubmonoid (S ⧸ I) M).map e.toMonoidHom =
      Algebra.algebraMapSubmonoid (Habiro ⧸ J) N[p] := by
    ext x
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, hf, rfl⟩, (he f).symm⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, hf, rfl⟩, he f⟩
  let j := IsLocalization.ringEquivOfRingEquiv (P ⧸ I.map (algebraMap S P))
    (L[p] ⧸ J.map (algebraMap Habiro L[p])) e hM
  let g := (j.symm.trans d).toRingHom
  refine ⟨j.symm.trans d, ?_⟩
  have hg (f : S) : g (r (Ideal.Quotient.mk J t[f])) = toLocalStage p n s f := by
    have hj : j (l (Ideal.Quotient.mk I f)) = r (e (Ideal.Quotient.mk I f)) :=
      IsLocalization.ringEquivOfRingEquiv_eq hM _
    rw [← he, ← hj]
    change d (j.symm (j _)) = _
    rw [RingEquiv.symm_apply_apply]
    exact Ideal.quotEquivOfEq_mk hI _
  ext x
  obtain ⟨y, hy⟩ := e.surjective (Ideal.Quotient.mk J x)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [he] at hy
  have hkill : J ≤ RingHom.ker (localStagePoint p n s) := by
    apply Ideal.span_le.mpr
    exact Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr
      ((localStagePoint_algebraMap p n s _).trans (toLocalStage_cycl_pow p n s)))
  have hval : localStagePoint p n s t[f] = localStagePoint p n s x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact RingHom.mem_ker.mp (hkill (Ideal.Quotient.eq.mp hy))
  have hr : loc[p,t[cycl n ^ s]] x = r (Ideal.Quotient.mk J x) :=
    (Ideal.Quotient.algebraMap_quotient_map_quotient x).symm
  change g (loc[p,t[cycl n ^ s]] x) = _
  rw [hr, ← hy, hg, ← hval, localStagePoint_algebraMap]

attribute [local instance] Polynomial.algebra in
private theorem sw339_38_stage_flat_factor (p : Nat.Primes) (n s : ℕ) [NeZero n]
    (hn : 1 < n) (hs : 1 ≤ s) :
    ∃ g : (Habiro ⧸ Ideal.span {t[cycl n ^ s]}) →+* localStage p n s,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = localStagePoint p n s := by
  obtain ⟨e, he⟩ := stage_point_equiv p n s hn hs
  let J := Ideal.span {t[cycl n ^ s]}
  let r := algebraMap (Habiro ⧸ J) (L[p] ⧸ J.map (algebraMap Habiro L[p]))
  have hr : r.Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat _ (Algebra.algebraMapSubmonoid (Habiro ⧸ J) N[p]))
  refine ⟨e.toRingHom.comp r, hr.comp (RingHom.Flat.of_bijective e.bijective), ?_⟩
  rw [← he]
  exact RingHom.ext fun x => congrArg e (Ideal.Quotient.algebraMap_quotient_map_quotient x)

private theorem sw339_38_first_stage_flat_factor (p : Nat.Primes) (n : ℕ) [NeZero n]
    (hn : 1 < n) : ∃ g : (Habiro ⧸ Ideal.span {t[cycl n]}) →+* localStage p n 1,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = localStagePoint p n 1 := by
  let P (c : S) := ∃ g : (Habiro ⧸ Ideal.span {t[c]}) →+* localStage p n 1,
    g.Flat ∧ g.comp (Ideal.Quotient.mk _) = localStagePoint p n 1
  have h : P (cycl n ^ 1) := sw339_38_stage_flat_factor p n 1 hn le_rfl
  rwa [pow_one] at h

private theorem sw339_38_stage_comparison (p : Nat.Primes) (n s : ℕ) [NeZero n]
    (hn : 1 < n) (hs : 1 ≤ s) (X : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (hX : ∀ i, IsSMulRegular (X.X i) t[cycl n]) :
    IsIso ((BC[p,n,s]).comparison.app X) := by
  obtain ⟨g, hg, he⟩ := sw339_38_stage_flat_factor p n s hn hs
  rw [← he]
  apply isIso_baseChange_comparison_comp_flat _ g hg
  exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl
    (show IsRegular t[cycl n ^ s] by
      rw [map_pow]
      exact (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn, rfl⟩)).pow s) X
    (fun i => by rw [map_pow]; exact IsSMulRegular.pow s (hX i))

private theorem sw339_38_derived_isIso_of_quasiIso {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) {X Y : CochainComplex (ModuleCat.{0} R) ℤ} (u : X ⟶ Y)
    (hX : IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} f).comparison.app X))
    (hY : IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} f).comparison.app Y))
    (hu : QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map u)) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} f).functor.map (DerivedCategory.Q.map u)) := by
  let D := derivedExtensionScalarsGeneral.{0, 0, 0} f
  change IsIso ((DerivedCategory.Q ⋙ D.functor).map u)
  rw [← isIso_comp_right_iff _ (D.comparison.app Y), D.comparison.naturality]
  exact IsIso.comp_isIso' hX ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hu)

private theorem sw339_38_single_regular {M : ModuleCat.{0} Habiro} {t : Habiro}
    (hM : IsSMulRegular M t) (i : ℤ) :
    IsSMulRegular (((HomologicalComplex.single (ModuleCat.{0} Habiro) (.up ℤ) 0).obj M).X i) t := by
  by_cases hi : i = 0
  · subst i
    let e := (singleObjXSelf (.up ℤ) 0 M).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective hM
  · have := ModuleCat.subsingleton_of_isZero (isZero_single_obj_X (.up ℤ) 0 M i hi)
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem sw339_38_localPoint_flat_factor (p : Nat.Primes) (n : ℕ) [NeZero n]
    (hn : 1 < n) :
    ∃ g : (Habiro ⧸ Ideal.span {t[cycl n]}) →+* localCycl p n,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = localPoint p n := by
  obtain ⟨e, he⟩ := stage_one_point p n
  obtain ⟨g, hg, hcomp⟩ := sw339_38_first_stage_flat_factor p n hn
  exact ⟨e.toRingHom.comp g, hg.comp (.of_bijective e.bijective), by
    rw [RingHom.comp_assoc, hcomp, he]⟩

end StageScalars

section LocalHodgeTate

local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "GO[" p "," n "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (localPoint p n)) (ComplexShape.up ℤ))
local notation "L[" p "," n "," i "]" =>
  _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) i

/-- Paper: Complete Theorem I.3.1.4.1, p. 79. The dual of the basis of `L` given by `t`
(`conormalLine_basis`): the linear form with `t ↦ 1`. -/
@[expose] def conormalDual (p : Nat.Primes) (m : ℕ) [NeZero m] :
    Module.Dual (localCycl p m) (conormalLine p m) :=
  (conormalLine_basis p m).choose.coord ()

/-- Paper: Complete Theorem I.3.1.4.1, p. 79. The dual basis vector takes the value `1` on `t`. -/
theorem conormalDual_apply (p : Nat.Primes) (m : ℕ) [NeZero m] :
    conormalDual p m (conormalClass p m) = 1 := by
  have h : (conormalLine_basis p m).choose () = conormalClass p m :=
    (conormalLine_basis p m).choose_spec
  rw [← h, conormalDual, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

/-- Paper: Complete Theorem I.3.1.4.1, p. 79. Non-vacuity: the dual basis vector is nonzero (it
takes the value `1 ≠ 0` on `t`), so the generators of the twists are not collapsed to zero. -/
theorem conormalDual_ne_zero (p : Nat.Primes) (m : ℕ) [NeZero m] : conormalDual p m ≠ 0 := by
  intro h
  have h1 := conormalDual_apply p m
  rw [h] at h1
  have := localCycl_nontrivial p m
  exact zero_ne_one h1

/-- Paper: Complete Theorem I.3.1.4.1, p. 79. The generator of `L^{⊗(−i)}` given by the basis `t`
of `L`: the `i`-th tensor power of the dual basis vector `t^∨` (and `1` for `i = 0`). Under it the
twist `L^{⊗(−i)}` is identified with `O`. -/
@[expose] def twistGenerator (p : Nat.Primes) (m : ℕ) [NeZero m] (i : ℕ) :
    (L[p,m,-(i : ℤ)] : Type) :=
  match i with
  | 0 => (1 : localCycl p m)
  | k + 1 => PiTensorProduct.tprod (localCycl p m) (fun _ : Fin (k + 1) => conormalDual p m)

/-- Paper: Complete Theorem I.3.1.4.1, p. 79. The generator of the zeroth twist is `1`. -/
theorem twistGenerator_zero (p : Nat.Primes) (m : ℕ) [NeZero m] :
    twistGenerator p m 0 = (1 : localCycl p m) := by rfl

/-- Paper: Complete Theorem I.3.1.4.1, p. 79. The generator of `L^{⊗(−(k+1))}` is the tensor power
of `t^∨`. -/
theorem twistGenerator_succ (p : Nat.Primes) (m : ℕ) [NeZero m] (k : ℕ) :
    twistGenerator p m (k + 1) =
      PiTensorProduct.tprod (localCycl p m) (fun _ : Fin (k + 1) => conormalDual p m) := by rfl

section IntegralComparisonHelpers

open CochainComplex.DerivedExtensionScalars

private theorem local_raw_fibre (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n)
    (A : SmoothZ) {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData A) C) :
    Nonempty (DerivedCategory.Q.obj (GO[p,n].obj E[A]) ≅ localFibre p n C) := by
  let f := localPoint p n
  let D := derivedExtensionScalarsGeneral.{0,0,0} f
  obtain ⟨g, hg, he⟩ := sw339_38_localPoint_flat_factor p n hn
  have hcmp : IsIso (D.comparison.app E[A]) := by
    dsimp only [D, f]
    rw [← he]
    apply isIso_baseChange_comparison_comp_flat _ g hg
    exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl
      (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn, rfl⟩)) E[A]
      (habiro_nerve_regular A hn (isCyclOrQInt_cycl n))
  have hunit : IsIso (D.functor.map hC.unit) := by
    have h := hC.unit_reduction (show IsTaylorOrCyclotomic (cycl n) from Or.inr ⟨n, hn, rfl⟩)
      (s := 1) le_rfl
    rw [pow_one] at h
    dsimp only [D, f]
    rw [← he]
    exact isIso_baseChange_of_quotient _ g hg hC.unit h
  exact ⟨(@asIso _ _ _ _ _ hcmp).symm ≪≫ @asIso _ _ _ _ _ hunit⟩

private theorem twist_basis (p : Nat.Primes) (n : ℕ) [NeZero n] (i : ℕ) :
    ∃ e : (L[p,n,-(i : ℤ)] : Type) ≃ₗ[localCycl p n] localCycl p n,
      e (twistGenerator p n i) = 1 := by
  let O := localCycl p n
  cases i with
  | zero => exact ⟨LinearEquiv.refl O O, rfl⟩
  | succ i =>
    let b := (conormalLine_basis p n).choose.dualBasis
    let e := b.equivFun.trans (LinearEquiv.funUnique Unit O O)
    have h : e (conormalDual p n) = 1 := by
      have he : conormalDual p n = b () :=
        congrFun (Module.Basis.coe_dualBasis (conormalLine_basis p n).choose).symm ()
      rw [he]
      change b.equivFun (b ()) () = 1
      simp
    refine ⟨(PiTensorProduct.congr (fun _ : Fin (i + 1) => e)).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin (i + 1)) O).toLinearEquiv, ?_⟩
    change PiTensorProduct.constantBaseRingEquiv (Fin (i + 1)) O
      (PiTensorProduct.congr (fun _ : Fin (i + 1) => e)
        (PiTensorProduct.tprod O (fun _ => conormalDual p n))) = 1
    rw [PiTensorProduct.congr_tprod, PiTensorProduct.constantBaseRingEquiv_tprod]
    simp only [h, Finset.prod_const_one]

variable {O V : Type} [CommRing O] [AddCommGroup V] [Module O V]

private def twistIso (e : V ≃ₗ[O] O) {X H : ModuleCat.{0} O} (u : X ≅ H) :
    ModuleCat.of O (X ⊗[O] V) ≅ H :=
  ((TensorProduct.congr (LinearEquiv.refl O X) e).trans
    (TensorProduct.rid O X)).toModuleIso ≪≫ u

private theorem twistIso_apply (e : V ≃ₗ[O] O) {X H : ModuleCat.{0} O} (u : X ≅ H)
    (x : X) (v : V) : (twistIso e u).hom (x ⊗ₜ[O] v) = e v • u.hom x := by
  change u.hom (TensorProduct.rid O X ((TensorProduct.congr (LinearEquiv.refl O X) e)
    (x ⊗ₜ[O] v))) = _
  rw [TensorProduct.congr_tmul, TensorProduct.rid_tmul, LinearEquiv.refl_apply,
    map_smul]

private theorem twistIso_natural (e : V ≃ₗ[O] O) {X Y H K : ModuleCat.{0} O} (u : X ≅ H)
    (w : Y ≅ K) (f : X ⟶ Y) (g : H ⟶ K) (h : f ≫ w.hom = u.hom ≫ g) :
    ModuleCat.ofHom (TensorProduct.map f.hom LinearMap.id) ≫ (twistIso e w).hom =
      (twistIso e u).hom ≫ g := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x v
  change (twistIso e w).hom (TensorProduct.map f.hom LinearMap.id (x ⊗ₜ[O] v)) =
    g ((twistIso e u).hom (x ⊗ₜ[O] v))
  rw [TensorProduct.map_tmul, LinearMap.id_apply, twistIso_apply, twistIso_apply, map_smul]
  exact congrArg (e v • ·) (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) x)

private theorem rel345_03_smooth_forms_regular (O : Type) [CommRing O] (A : SmoothZ)
    (i : ℕ) {r : O} (hr : IsRegular r) :
    IsSMulRegular ((deRhamComplexOver O A).X i) r := by
  let T := O ⊗[ℤ] A.obj
  let Ω := ⋀[T]^i (KaehlerDifferential O T)
  have : Algebra.Smooth ℤ A.obj := A.property
  have : Algebra.Smooth O T := inferInstanceAs (Algebra.Smooth O (O ⊗[ℤ] A.obj))
  have : Module.Projective T Ω := exteriorPower.instProjective i
  have : Module.Flat T Ω := Module.Flat.of_projective
  have : Module.Flat O Ω := Module.Flat.trans O T Ω
  exact Module.Flat.isSMulRegular_of_isRegular (M := Ω) hr

private theorem local_generic_point (p : Nat.Primes) [NeZero p.val] :
    let T := localCycl p p.val
    let K := CyclotomicField p.val ℚ
    ∃ g : T →+* K, g.comp (localPoint p p.val) = zetaHom p.val ∧
      letI := g.toAlgebra
      IsLocalization.Away (localUnif p p.val) K := by
  intro T K
  let M := Algebra.algebraMapSubmonoid (Om p.val) (pComplement p)
  let i : Om p.val →+* K := (Om p.val).val.toRingHom
  have hi : Function.Injective i := fun _ _ h => Subtype.ext h
  have hM : M ≤ nonZeroDivisors (Om p.val) := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero ?_
    have hz0 : z ≠ 0 := fun h => (mem_pComplement_iff p z).mp hz (h ▸ dvd_zero _)
    simpa using hz0
  have hu : ∀ x : M, IsUnit (i x) := fun x => isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff i hi).mpr (nonZeroDivisors.ne_zero (hM x.property)))
  let g : T →+* K := IsLocalization.lift hu
  have hg : Function.Injective g := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    exact fun _ _ => ⟨fun h => congrArg i (IsLocalization.injective T hM h),
      fun h => congrArg _ (hi h)⟩
  have hz : g (localZeta p p.val) = zeta p.val := IsLocalization.lift_eq hu (zetaO p.val)
  refine ⟨g, ?_, Symbols.away p g hg (localZeta p p.val) hz ?_⟩
  · have h : g.comp (evalLocal p p.val) = evalZeta p.val := by
      refine Polynomial.ringHom_ext' (Subsingleton.elim ..) ?_
      rw [RingHom.comp_apply, evalLocal_X, hz, evalZeta, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X]
    apply RingHom.ext
    intro x
    unfold localPoint habiroPoint zetaHom
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj p.val x)
    rw [← ha, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
    exact RingHom.congr_fun h a
  · intro n hn
    have h : (n : ℤ) ∈ pComplement p :=
      (mem_pComplement_iff p n).mpr (by exact_mod_cast hn)
    have he : IsUnit (algebraMap (Om p.val) T (algebraMap ℤ (Om p.val) (n : ℤ))) :=
      IsLocalization.map_units T (⟨_, ⟨(n : ℤ), h, rfl⟩⟩ : M)
    simpa only [map_natCast] using he

/-- Paper: Complete Theorem I.3.1.4.1, p. 80, (I.3.1.4.5). At q = 1 modulo p,
the inverse Cartier isomorphism for one smooth algebra in a single degree, on
the classes of elementary forms. The integral divided-difference representatives
are constructed in `Symbols.symbol_exists`. -/
private theorem cartier_symbols (p : Nat.Primes) (A : SmoothZ) (m : ℕ) :
    Symbols.SpecialAt p A ((algebraMap ℤ (ZMod p.val)).comp TaylorNerve.aug) m := by
  exact Symbols.specialAt_mod_p p A m

private theorem residue_symbols (p : Nat.Primes) [NeZero p.val] (A : SmoothZ) :
    Symbols.Residue p (localPoint p p.val) A (localUnif p p.val) := by
  have hf := sw339_38_localPoint_flat_factor p p.val p.property.one_lt
  have hπ : localPoint p p.val t[h] = localUnif p p.val := by
    rw [localPoint_algebraMap, h, map_sub, map_one, evalLocal_X, localUnif_def]
  exact Symbols.residue_of_cartier _ _ _ _ hf hπ
    (fun m => Symbols.cartier_of_mod_p p A _ _ hf hπ m (cartier_symbols p A m))

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. The objectwise integral comparison.
After localization at p, the divided symbols in the original nerve identify the complex
of forms with the Bockstein complex. This asks only for the formula with denominators
cleared, for one algebra at a time. -/
private theorem integral_symbols (p : Nat.Primes) [NeZero p.val] (A : SmoothZ) :
    let W := bockstein t[cycl p.val] E[A]
      (habiro_nerve_regular A p.property.one_lt (isCyclOrQInt_cycl p.val))
    ∃ θ : (deRhamComplexOver (localCycl p p.val) A).extend upN ≅ GO[p,p.val].obj W,
      Symbols.Represents p (localPoint p p.val) A θ := by
  obtain ⟨g, hg, hloc⟩ := local_generic_point p
  let := g.toAlgebra
  have : IsLocalization.Away (localUnif p p.val) (CyclotomicField p.val ℚ) := hloc
  have hr : IsRegular (localUnif p p.val) := isRegular_iff_ne_zero.mpr
    (sub_ne_zero.mpr ((localZeta_isPrimitiveRoot p p.val).ne_one p.property.one_lt))
  obtain ⟨β, hβ⟩ := Symbols.rational p A
  exact Symbols.descend p (localPoint p p.val) A (localUnif p p.val)
    (fun m => rel345_03_smooth_forms_regular _ A m hr) (residue_symbols p A)
    (zetaHom p.val) hg β hβ

end IntegralComparisonHelpers

/-- Paper: Complete Theorem I.3.1.4.1, pp. 79–80, equation (I.3.1.4.3). One natural,
multiplicative family of comparisons `ω, θ, ρ`, with its specified classes.

* `D` is a functorial model of the forms `Ω^•_{A_O/O}` with `ω A : D A ≅ Ω^•_{A_O/O}`, whose maps
  are the pullbacks of forms on generators.
* `θ A` is the identification of the forms with the Bockstein complex `W A` of the specialized
  Čech–Alexander nerve in the basis `t` of `L` (the printed "Bockstein corresponds to the de Rham
  differential"), and `ρ A i : W A ^ i ≅ H^i` is the comparison of the Bockstein complex with the
  cohomology of the specialization, pinned on classes of lifted cocycles.
* The degreewise isomorphism `e A i : Ω^i ⊗ L^{⊗(−i)} ≅ H^i(X A)` of (I.3.1.4.3) is `ρ ∘ θ` read
  through the generator `(t^∨)^{⊗ i}` of the twist (`twistGenerator`), and is natural in `A`.
  Replacing `e` by `−e` is therefore not allowed: it is tied to `θ` and `ρ` below.
* Multiplicativity (the printed "multiplicative isomorphisms"): the Alexander–Whitney product of
  arbitrary lifted cycles `x, y` of degrees `i, j` (front face of `x` times back face of `y`, in
  the common cosimplicial algebra) is a lift of a class whose form is the product, in the exterior
  algebra, of the forms of `x` and `y`; this includes degree zero.
* On generators `a_0, …, a_m` of a presentation, `a_0 da_1 ∧ … ∧ da_m` is sent to the class of
  `X_{0,a_0}^p ∏ᵢ uᵢ`, where the fractions `uᵢ` of the original (uncompleted) envelope `B` satisfy
  `t uᵢ = X_{i,aᵢ}^p − X_{i−1,aᵢ}^p` **in `B`**; the product is formed after passing to the
  completed envelope by `toHabiroEnvelope` (as in the proof on p. 80).
* The last clause identifies the specialized nerve with the localized fibre of every derived
  cyclotomic completion.

The enlarged envelopes are treated by transport along the inclusion `Original.extended`
(`local_hodgeTate_homology_enlarged`). -/
theorem local_hodgeTate_natural (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val) :
    let O := localCycl p n
    let t := t[cycl n]
    let X := (Original.ordinary ⋙ ComplexShape.embeddingUpNat.extendFunctor _) ⋙ GO[p,n]
    let W := fun A : SmoothZ => bockstein t E[A]
      (habiro_nerve_regular A (hn ▸ p.property.one_lt) (isCyclOrQInt_cycl n))
    ∃ (D : SmoothZ ⥤ CochainComplex (ModuleCat.{0} O) ℕ)
      (ω : ∀ A, D.obj A ≅ deRhamComplexOver O A)
      (θ : ∀ A, (D.obj A).extend upN ≅ GO[p,n].obj (W A))
      (ρ : ∀ (A : SmoothZ) (i : ℤ), (GO[p,n].obj (W A)).X i ≅ (GO[p,n].obj E[A]).homology i),
      (∀ {A B : SmoothZ} (f : A ⟶ B),
        let g := Algebra.TensorProduct.map (AlgHom.id O O) f.hom.hom.toIntAlgHom
        let v := (ω A).inv ≫ D.map f ≫ (ω B).hom
        ∀ i (b : O ⊗[ℤ] A.obj) (x : Fin i → O ⊗[ℤ] A.obj),
          v.f i (b • exteriorPower.ιMulti (O ⊗[ℤ] A.obj) i
            (fun j => KaehlerDifferential.D O (O ⊗[ℤ] A.obj) (x j))) =
            g b • exteriorPower.ιMulti (O ⊗[ℤ] B.obj) i
              (fun j => KaehlerDifferential.D O (O ⊗[ℤ] B.obj) (g (x j)))) ∧
      (∀ (A : SmoothZ) (i : ℤ) (x : decalageCycles t E[A] i),
        ∃ z : (GO[p,n].obj E[A]).cycles i,
          (GO[p,n].obj E[A]).iCycles i z = (1 : O) ⊗ₜ[Habiro, localPoint p n] x.val ∧
          (ρ A i).hom ((1 : O) ⊗ₜ[Habiro, localPoint p n]
              (Submodule.Quotient.mk (p := bocksteinRel t E[A] i) x)) =
            (GO[p,n].obj E[A]).homologyπ i z) ∧
      (∀ i : ℕ, ∃ e : ∀ A, ModuleCat.of O ((D.obj A).X i ⊗[O] L[p,n,-(i : ℤ)]) ≅
          (X.obj A).homology (i : ℤ),
        (∀ (A : SmoothZ) (x : (D.obj A).X i),
          (e A).hom (x ⊗ₜ[O] twistGenerator p n i) =
            (ρ A (i : ℤ)).hom ((θ A).hom.f (i : ℤ)
              (((D.obj A).extendXIso upN (i := i) (i' := (i : ℤ)) rfl).inv x))) ∧
        ∀ {A B : SmoothZ} (f : A ⟶ B),
          ModuleCat.ofHom (TensorProduct.map ((D.map f).f i).hom LinearMap.id) ≫ (e B).hom =
            (e A).hom ≫ homologyMap (X.map f) (i : ℤ)) ∧
      (∀ A : SmoothZ,
        let B := common habiroData A
        let J := fun i : ℕ => (totalComplex habiroData A).extendXIso upN (i := i) (i' := i) rfl
        let φ := fun (i : ℕ) (x : decalageCycles t E[A] i) =>
          ((ω A).hom.f i)
            (((D.obj A).extendXIso upN (i := i) (i' := i) rfl).hom
              ((θ A).inv.f i ((1 : O) ⊗ₜ[Habiro, localPoint p n]
                (Submodule.Quotient.mk (p := bocksteinRel t E[A] i) x))))
        ∀ (i j : ℕ) (x : decalageCycles t E[A] i) (y : decalageCycles t E[A] j),
          let l : ⦋i⦌ ⟶ ⦋i+j⦌ := SimplexCategory.mkHom
            (Fin.castLEOrderEmb (Nat.succ_le_succ (Nat.le_add_right i j))).toOrderHom
          let r : ⦋j⦌ ⟶ ⦋i+j⦌ := SimplexCategory.mkHom (Fin.natAddOrderEmb i).toOrderHom
          ∃ z : decalageCycles t E[A] ((i+j : ℕ) : ℤ),
            z.val = (J (i+j)).inv ((B.map l).hom ((J i).hom x.val) *
              (B.map r).hom ((J j).hom y.val)) ∧
            (φ (i+j) z).val = (φ i x).val * (φ j y).val) ∧
      (∀ (A : SmoothZ) (V : generatingSets A.obj) (m : ℕ) (j : Fin (m+1) → Fin V.val.card),
        let a := fun i => (1 : O) ⊗ₜ[ℤ] (V.val.equivFin.symm (j i)).val
        let α : (deRhamComplexOver O A).X m := a 0 • exteriorPower.ιMulti (O ⊗[ℤ] A.obj) m
          (fun i => KaehlerDifferential.D O (O ⊗[ℤ] A.obj) (a i.succ))
        let Y := habiroLabelPower A V m p.val
        let U := (stage A V).blocks m
        ∃ (u : Fin m → U.toAmbient.Bf U.J) (x : decalageCycles t[cycl n] E[A] m),
          (∀ i, U.scalar (cycl n) * u i =
            ofPoly U
              (MvPolynomial.X (finProdFinEquiv (i.succ, j i.succ)) ^ p.val -
                MvPolynomial.X (finProdFinEquiv (i.castSucc, j i.succ)) ^ p.val)) ∧
          x.val = habiroStageClass A V m (Y 0 (j 0) * ∏ i, U.toHabiroEnvelope (u i)) ∧
          (θ A).hom.f m (((D.obj A).extendXIso upN (i := m) (i' := m) rfl).inv
            ((ω A).inv.f m α)) =
            (1 : O) ⊗ₜ[Habiro, localPoint p n]
              (Submodule.Quotient.mk (p := bocksteinRel t[cycl n] E[A] m) x)) ∧
      ∀ (A : SmoothZ) C, IsCyclotomicCompletion (derivedTotal habiroData A) C →
        Nonempty (DerivedCategory.Q.obj (X.obj A) ≅ localFibre p n C) := by
  subst n
  intro O t X W
  obtain ⟨D₀, ω, hD⟩ := NaturalForms.exists_D O
  let D : SmoothZ ⥤ CochainComplex (ModuleCat.{0} O) ℕ :=
    { obj := fun A => deRhamComplexOver O A
      map := fun {A B} f => (ω A).inv ≫ D₀.map f ≫ (ω B).hom
      map_id := fun A => by rw [D₀.map_id, Category.id_comp, Iso.inv_hom_id]
      map_comp := fun f g => by rw [D₀.map_comp]; simp only [Category.assoc, Iso.hom_inv_id_assoc] }
  choose θ hθ using fun A => integral_symbols p A
  choose ρ hρ using fun A i => bockstein_flat_specialization t E[A]
    (habiro_nerve_regular A p.property.one_lt (isCyclOrQInt_cycl p.val)) (localPoint p p.val)
    (sw339_38_localPoint_flat_factor p p.val p.property.one_lt) i
  refine ⟨D, fun _ => Iso.refl _, θ, ρ, ?_, hρ, ?_, ?_, ?_,
    fun A _ hC => local_raw_fibre p p.val p.property.one_lt A hC⟩
  · intro A B f g v
    have hv : v = D.map f := by
      dsimp only [v, Iso.refl_inv, Iso.refl_hom]
      rw [Category.comp_id, Category.id_comp]
    rw [hv]
    exact hD f
  · intro i
    obtain ⟨e, he⟩ := twist_basis p p.val i
    let u (A : SmoothZ) : (D.obj A).X i ≅ (X.obj A).homology (i : ℤ) :=
      ((D.obj A).extendXIso upN (i := i) (i' := i) rfl).symm ≪≫
        (HomologicalComplex.eval _ _ (i : ℤ)).mapIso (θ A) ≪≫ ρ A i
    refine ⟨fun A => twistIso e (u A), ?_, ?_⟩
    · intro A x
      rw [twistIso_apply, he, one_smul]
      rfl
    intro A B f
    apply twistIso_natural
    exact Symbols.natural p (localPoint p p.val) f (D.map f) (hD f) i hθ
      (ρ := fun Z => ρ Z i) (fun Z => hρ Z i)
  · intro A
    exact Symbols.multiplicative A p (localPoint p p.val) (θ A) (hθ A)
  · intro A V m j
    exact Symbols.Represents.labels p (localPoint p p.val) (hθ A) V m j

/-- Paper: Complete Theorem I.3.1.4.1, p. 79, equation (I.3.1.4.3). In every nonnegative degree
`i` the cohomology of the localized fibre `C_{ℋ,p}(A)` is isomorphic to the `i`-forms of
`A_O = A ⊗_ℤ O` twisted by the `(−i)`-th power of the conormal line `L`.

Deviation: the printed isomorphisms are asserted to be natural and *multiplicative*. This
statement records only the objectwise isomorphism; the natural, multiplicative family with its
specified classes `θ(a) = [X_a^p]` and their Bocksteins is `local_hodgeTate_natural`. -/
theorem local_hodgeTate_homology (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (A : SmoothZ) {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData A) C) (i : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{0} (localCycl p n)) (i : ℤ)).obj
        (localFibre p n C) ≅
      ModuleCat.of (localCycl p n)
        ((deRhamComplexOver (localCycl p n) A).X i ⊗[localCycl p n] L[p,n,-(i : ℤ)])) := by
  obtain ⟨D, ω, _, _, _, _, hforms, _, _, hfibre⟩ := local_hodgeTate_natural p n hn
  obtain ⟨e, _, _⟩ := hforms i
  obtain ⟨fibre⟩ := hfibre A C hC
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} (localCycl p n)) (i : ℤ)
  let forms := TensorProduct.congr ((HomologicalComplex.eval _ _ i).mapIso (ω A)).toLinearEquiv
    (LinearEquiv.refl (localCycl p n) (L[p,n,-(i : ℤ)] : Type))
  exact ⟨H.mapIso fibre.symm ≪≫ (DerivedCategory.homologyFunctorFactors _ _).app _ ≪≫
    (e A).symm ≪≫ forms.toModuleIso⟩

section LocalFibreRegularityHelpers

private theorem rel345_03_twist_trivialization (p : Nat.Primes) (n : ℕ) [NeZero n] (i : ℕ) :
    Nonempty ((L[p,n,-(i : ℤ)] : Type) ≃ₗ[localCycl p n] localCycl p n) := by
  exact ⟨(twist_basis p n i).choose⟩

end LocalFibreRegularityHelpers

/-- Paper: Complete Theorem I.3.1.4.1 (proof), p. 80, equation (I.3.1.4.6). The cohomology of the
localized fibre has no `π`-torsion: `M_i[π] = 0` in every degree. This is the step that
upgrades the comparison over the fraction field to a comparison over `O`. -/
theorem localFibre_unif_regular (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (A : SmoothZ) {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData A) C) (i : ℤ) :
    IsSMulRegular ((DerivedCategory.homologyFunctor (ModuleCat.{0} (localCycl p n)) i).obj
      (localFibre p n C)) (localUnif p n) := by
  subst n
  let O := localCycl p p.val
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} O) i
  obtain ⟨e⟩ := local_raw_fibre p p.val p.property.one_lt A hC
  obtain ⟨ρ, _⟩ := bockstein_flat_specialization t[cycl p.val] E[A]
    (habiro_nerve_regular A p.property.one_lt (isCyclOrQInt_cycl p.val)) (localPoint p p.val)
    (sw339_38_localPoint_flat_factor p p.val p.property.one_lt) i
  let v := (H.mapIso e.symm ≪≫ (DerivedCategory.homologyFunctorFactors _ _).app
    (GO[p,p.val].obj E[A]) ≪≫ ρ.symm).toLinearEquiv
  exact IsSMulRegular.of_injective v v.injective ((residue_symbols p A).1 i)

end LocalHodgeTate

section StageWitnessHelpers

private theorem localInts_nontrivial (p : Nat.Primes) : Nontrivial (localInts p) := by
  have : IsDomain (localInts p) := IsLocalization.isDomain_localization (M := pComplement p) (by
    intro z hz
    rw [mem_pComplement_iff] at hz
    exact mem_nonZeroDivisors_of_ne_zero (fun h => hz (h ▸ dvd_zero _)))
  infer_instance

private theorem localStage_pow_pred_ne_zero (p : Nat.Primes) (n s : ℕ) [NeZero n] (hs : 1 ≤ s) :
    toLocalStage p n s (cycl n ^ (s-1)) ≠ 0 := by
  have := localInts_nontrivial p
  intro h
  have hmem : (cycl n).map (algebraMap ℤ (localInts p)) ^ (s - 1) ∈ localStageIdeal p n s := by
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    have h' : (Ideal.Quotient.mk (localStageIdeal p n s))
        (Polynomial.mapRingHom (algebraMap ℤ (localInts p)) (cycl n ^ (s - 1))) = 0 := h
    rwa [map_pow] at h'
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.mp hmem
  set P := (cycl n).map (algebraMap ℤ (localInts p)) with hP
  have hmonic : P.Monic := (Polynomial.cyclotomic.monic n ℤ).map _
  have hdeg : P.natDegree = n.totient := by
    rw [hP, cycl, Polynomial.map_cyclotomic, Polynomial.natDegree_cyclotomic]
  have hpos : 0 < P.natDegree := by
    rw [hdeg]; exact Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs' : s = (s - 1) + 1 := by omega
  have h1 : P ^ (s - 1) * (f * P) = P ^ (s - 1) * 1 := by
    have e : P ^ s = P ^ (s - 1) * P := by rw [← pow_succ, ← hs']
    calc P ^ (s - 1) * (f * P) = f * P ^ s := by rw [e]; ring
      _ = P ^ (s - 1) := hf
      _ = P ^ (s - 1) * 1 := (mul_one _).symm
  have h2 : f * P = 1 := ((hmonic.pow (s-1)).isRegular.left h1)
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at h2
  have h3 := hmonic.natDegree_mul' (q := f) hf0
  rw [mul_comm, h2] at h3
  rw [Polynomial.natDegree_one] at h3
  omega

end StageWitnessHelpers

section AdamsHodgeTate

open CochainComplex.DerivedExtensionScalars

local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) upN)
local notation "GR[" p "," n "," s "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (localStagePoint p n s)) (ComplexShape.up ℤ))
local notation "BC[" p "," n "," s "]" =>
  (derivedExtensionScalarsGeneral (localStagePoint p n s))

-- TODO(development): Proposition I.3.1.5.1 asserts that the equivalences (I.3.1.5.3) "respect
-- products". The Lean model of the cohomology carries no cup product, so the printed clause is
-- recorded through the Alexander–Whitney product on the underlying cosimplicial algebras:
-- `stage_product` (compatibility of the comparison arrow with the product of faces) together with
-- the multiplicative clause of `local_hodgeTate_natural` for both enlargements.

section StageEnvelopeHelpers

local notation "P[" e "]" => MvPolynomial (Fin e) S
local notation "Q[" e "]" => Localization (commonDenominators e)

-- The finite algebra over ℤ_(p) has residue characteristic p at every maximal ideal.
private theorem localStage_residue_char (p : Nat.Primes) (n s : ℕ)
    (M : Ideal (localStage p n s)) [M.IsMaximal] :
    CharP (localStage p n s ⧸ M) p.val := by
  let I := Ideal.span {(p.val : ℤ)}
  have : I.IsPrime := primeSpan_isPrime p
  have : IsLocalization.AtPrime (localInts p) I := instIsLocalizationLocalInts p
  have : IsLocalRing (localInts p) := IsLocalization.AtPrime.isLocalRing _ I
  let R := localInts p
  let _ : Algebra R (localStage p n s) :=
    inferInstanceAs (Algebra R (Polynomial R ⧸ localStageIdeal p n s))
  have : Module.Finite R (localStage p n s) :=
    (((Polynomial.cyclotomic.monic n ℤ).map (algebraMap ℤ R)).pow s).finite_quotient
  have he : M.under R = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal M)
  have hp : algebraMap ℤ R p.val ∈ M.under R := by
    rw [he]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R I _).mpr
      (Ideal.mem_span_singleton_self _)
  apply (CharP.charP_iff_prime_eq_zero p.property).mpr
  rw [Ideal.mem_under, map_natCast, map_natCast] at hp
  rw [← map_natCast (Ideal.Quotient.mk M)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp

private theorem sw339_38_mixed_unit (p : Nat.Primes) (b s n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (hs : 1 ≤ s) {j : ℕ} (hj : TwoPrimes j) :
    IsUnit (toLocalStage p n s (cycl j)) := by
  by_contra hnu
  obtain ⟨M, hM, hx⟩ := exists_max_ideal_of_mem_nonunits hnu
  have := localStage_residue_char p n s M
  have : Fact p.val.Prime := ⟨p.property⟩
  let f := (Ideal.Quotient.mk M).comp (toLocalStage p n s)
  have ht : f (cycl n) = 0 := by
    apply (pow_eq_zero_iff (show s ≠ 0 by omega)).mp
    rw [← map_pow, RingHom.comp_apply, toLocalStage_cycl_pow, map_zero]
  have hq : f (Polynomial.X ^ n - 1) = 0 := by
    have hd : cycl n ∣ Polynomial.X ^ n - 1 := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos n)]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self _ (NeZero.ne n))
    exact zero_dvd_iff.mp (ht ▸ map_dvd f hd)
  have hh : f h = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p.val ^ (b + 1))
    rw [h, map_sub, map_one, sub_pow_char_pow, one_pow, ← hn]
    rwa [map_sub, map_one, map_pow] at hq
  have hd : h ∣ cycl j - 1 := by
    simpa only [h, cycl_eval_one hj, Polynomial.C_1] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (p := cycl j) (a := 1))
  have hv : f (cycl j - 1) = 0 := zero_dvd_iff.mp (hh ▸ map_dvd f hd)
  rw [map_sub, map_one, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
    zero_sub] at hv
  exact one_ne_zero (neg_eq_zero.mp hv)

private theorem sw339_38_localized_tensor_bijective {R A B K : Type} [CommRing R]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing K] [Algebra R K]
    (f : A →ₐ[R] B) (hf : Function.Injective f) (M : Submonoid R)
    (hunit : ∀ m : M, IsUnit (algebraMap R K m))
    (hclear : ∀ b : B, ∃ (m : M) (a : A), f a = algebraMap R B m * b) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id K K) f :
      K ⊗[R] A →ₐ[K] K ⊗[R] B) := by
  let L := Localization M
  let _ : Algebra L K := (IsLocalization.lift hunit : L →+* K).toAlgebra
  have : IsScalarTower R L K := IsScalarTower.of_algebraMap_eq
    (fun r => (IsLocalization.lift_eq hunit r).symm)
  let MA := Algebra.algebraMapSubmonoid A M
  let MB := Algebra.algebraMapSubmonoid B M
  let _ : Algebra A (L ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra B (L ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization MA (L ⊗[R] A) := IsLocalization.tensorRight _ _
  have : IsLocalization MB (L ⊗[R] B) := IsLocalization.tensorRight _ _
  let F : L ⊗[R] A →ₐ[L] L ⊗[R] B := Algebra.TensorProduct.map (AlgHom.id L L) f
  have hF (a : A) : F (algebraMap A (L ⊗[R] A) a) = algebraMap B (L ⊗[R] B) (f a) := by rfl
  have hinj : Function.Injective F := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq MA F.toRingHom).mpr
    intro a a'
    refine ⟨congrArg _, fun h => ?_⟩
    change F (algebraMap A _ a) = F (algebraMap A _ a') at h
    rw [hF, hF, IsLocalization.eq_iff_exists MB] at h
    obtain ⟨⟨_, m, hm, rfl⟩, h⟩ := h
    apply (IsLocalization.eq_iff_exists MA _).mpr
    refine ⟨⟨_, m, hm, rfl⟩, hf ?_⟩
    simpa only [map_mul, f.commutes] using h
  have hsurj : Function.Surjective F := by
    intro z
    obtain ⟨⟨b, ⟨_, m, hm, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective MB z
    obtain ⟨v, a, ha⟩ := hclear b
    let mv : MA := ⟨algebraMap R A (m * v), m * v, M.mul_mem hm v.property, rfl⟩
    refine ⟨IsLocalization.mk' _ a mv, ?_⟩
    let mb : MB := ⟨algebraMap R B (m * v), m * v, M.mul_mem hm v.property, rfl⟩
    let mB : MB := ⟨algebraMap R B m, m, hm, rfl⟩
    apply (IsLocalization.map_units (L ⊗[R] B) mb).mul_right_cancel
    have hd : F (algebraMap A (L ⊗[R] A) mv) = algebraMap B (L ⊗[R] B) mb := by
      rw [hF]
      exact congrArg _ (f.commutes (m * v))
    have hd' : algebraMap B (L ⊗[R] B) mb =
        algebraMap B (L ⊗[R] B) mB * algebraMap B (L ⊗[R] B) (algebraMap R B v) := by
      change algebraMap B (L ⊗[R] B) (algebraMap R B (m * v)) = _
      rw [map_mul, map_mul]
    change F (IsLocalization.mk' _ a mv) * algebraMap B _ mb =
      IsLocalization.mk' _ b mB * algebraMap B _ mb
    calc
      _ = F (algebraMap A (L ⊗[R] A) a) := by
        rw [← hd, ← map_mul, IsLocalization.mk'_spec]
      _ = algebraMap B (L ⊗[R] B) b * algebraMap B (L ⊗[R] B) (algebraMap R B v) := by
        rw [hF, ha, map_mul, mul_comm]
      _ = _ := by rw [hd', ← mul_assoc, IsLocalization.mk'_spec]
  let e := AlgEquiv.ofBijective F ⟨hinj, hsurj⟩
  let a := Algebra.TensorProduct.cancelBaseChange R L K K A
  let b := Algebra.TensorProduct.cancelBaseChange R L K K B
  let i := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[L] K) e
  have hE : ⇑(Algebra.TensorProduct.map (AlgHom.id K K) f) = b ∘ i ∘ a.symm := by
    let G : K ⊗[R] A →ₐ[K] K ⊗[R] B := Algebra.TensorProduct.map (AlgHom.id K K) f
    have he (y : K ⊗[L] (L ⊗[R] A)) : G (a y) = b (i y) := by
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | tmul k x =>
        induction x using TensorProduct.inductionOn with
        | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hx, hy]
        | tmul l x => rfl
    funext x
    exact (congrArg G (a.apply_symm_apply x).symm).trans (he (a.symm x))
  rw [hE]
  exact b.bijective.comp (i.bijective.comp a.symm.bijective)

private theorem sw339_38_clear_enlarged (p : Nat.Primes) (b s n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (hs : 1 ≤ s) (ν : Enlargement)
    {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    (x : U.enlarged ν) :
    let M := IsUnit.submonoid (localStage p n s) |>.comap (toLocalStage p n s).toMonoidHom
    ∃ m : M, ∃ y, U.toCommon y = algebraMap S Q[e] m * x.val := by
  intro M
  have hfrac (f : P[e]) {j : ℕ} (hj : TwoPrimes j) :
      ∃ m : M, ∃ y, U.toCommon y = algebraMap S Q[e] m * frac f hj.one_lt := by
    refine ⟨⟨cycl j, sw339_38_mixed_unit p b s n hn hs hj⟩, ofPoly U f, ?_⟩
    rw [ofPoly_def, AlgHom.commutes, IsScalarTower.algebraMap_apply S P[e] Q[e], frac,
      Localization.mk_eq_mk'_apply]
    exact (IsLocalization.mk'_spec' _ f ⟨_, cycl_mem_commonDenominators e hj.one_lt⟩).symm
  refine Algebra.adjoin_induction (p := fun z _ =>
    ∃ m : M, ∃ y, U.toCommon y = algebraMap S Q[e] m * z) ?_ ?_ ?_ ?_ x.property
  · rintro z (⟨y, rfl⟩ | hz)
    · exact ⟨1, y, by rw [Submonoid.coe_one, map_one, one_mul]⟩
    · cases ν with
      | ord =>
        obtain ⟨f, _, j, hj, rfl⟩ := hz
        exact hfrac f hj
      | ad =>
        obtain ⟨f, _, j, hj, rfl⟩ := hz
        exact hfrac (U.toAmbient.lambda.adams j f) hj
  · intro r
    refine ⟨1, ofPoly U (algebraMap S P[e] r), ?_⟩
    rw [Submonoid.coe_one, map_one, one_mul, ofPoly_def, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
  · rintro x y _ _ ⟨u, a, ha⟩ ⟨v, b, hb⟩
    refine ⟨u * v, U.scalar v * a + U.scalar u * b, ?_⟩
    simp only [map_add, map_mul, Submonoid.coe_mul, ha, hb, ToricPresentation.scalar,
      AlgHom.commutes, ← IsScalarTower.algebraMap_apply S P[e] Q[e]]
    ring
  · rintro x y _ _ ⟨u, a, ha⟩ ⟨v, b, hb⟩
    refine ⟨u * v, a * b, ?_⟩
    rw [map_mul, ha, hb, Submonoid.coe_mul, map_mul]
    ac_rfl

end StageEnvelopeHelpers

/-- Paper: Complete Proposition I.3.1.5.1, p. 81, equation (I.3.1.5.2). For every toric
presentation the inclusion `B → B'`, `B' ∈ {B^Ad, B^ord}`, becomes an isomorphism after
`⊗_S R_{n,s}`, `n = p^a` with `a ≥ 1` and `s ≥ 1`. The `S`-algebra structure of `B` is the
one of its ambient polynomial ring, and the inclusion of fractions is pinned as `φ`. -/
theorem localStage_envelope_bijective (p : Nat.Primes) (b s n : ℕ)
    (hn : n = p.val ^ (b + 1)) (hs : 1 ≤ s) (ν : Enlargement)
    {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R) :
    letI : Algebra S (U.toAmbient.Bf U.J) :=
      ((algebraMap (MvPolynomial (Fin e) S) (U.toAmbient.Bf U.J)).comp
        (algebraMap S (MvPolynomial (Fin e) S))).toAlgebra
    ∃ φ : U.toAmbient.Bf U.J →ₐ[S] U.enlarged ν, (∀ x, φ x = U.toEnlarged ν x) ∧
      Function.Bijective (Algebra.TensorProduct.map (AlgHom.id S (localStage p n s)) φ) := by
  let _ : Algebra S (U.toAmbient.Bf U.J) :=
    ((algebraMap (MvPolynomial (Fin e) S) (U.toAmbient.Bf U.J)).comp
      (algebraMap S (MvPolynomial (Fin e) S))).toAlgebra
  have : NeZero n := ⟨hn ▸ pow_ne_zero _ p.property.ne_zero⟩
  let φ : U.toAmbient.Bf U.J →ₐ[S] U.enlarged ν :=
    { U.toEnlarged ν with
      commutes' := fun r => Subtype.ext (by
        change U.toCommon (ofPoly U (algebraMap S (MvPolynomial (Fin e) S) r)) =
          algebraMap S (Localization (commonDenominators e)) r
        rw [ofPoly_def]
        rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]) }
  let K := localStage p n s
  let M : Submonoid S := (IsUnit.submonoid K).comap (toLocalStage p n s).toMonoidHom
  have hφ : Function.Injective φ := fun _ _ h =>
    U.toCommon_injective (congrArg (fun z : U.enlarged ν => z.val) h)
  have hunit (m : M) : IsUnit (algebraMap S K m) := m.property
  have hclear (x : U.enlarged ν) : ∃ (m : M) (y : U.toAmbient.Bf U.J),
      φ y = algebraMap S (U.enlarged ν) m * x := by
    obtain ⟨m, y, hy⟩ := sw339_38_clear_enlarged p b s n hn hs ν U x
    exact ⟨m, y, Subtype.ext hy⟩
  have hb := sw339_38_localized_tensor_bijective (K := K) φ hφ M hunit hclear
  exact ⟨φ, fun _ => rfl, hb⟩

section CompletedEnvelopeHelpers

open TensorProduct.AlgebraTensorModule

private theorem sw339_38_baseChange_of_quotient {R K A B : Type}
    [CommRing R] [CommRing K] [CommRing A] [CommRing B] [Algebra R K] [Algebra R A] [Algebra R B]
    (c : R) (hc : algebraMap R K c = 0) (f : A →ₐ[R] B)
    (hf : Function.Bijective (Ideal.quotientMap (Ideal.span {f (algebraMap R A c)}) f.toRingHom
      (show Ideal.span {algebraMap R A c} ≤ _ from
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))))) :
    Function.Bijective (f.toLinearMap.baseChange K) := by
  let h := (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _)) :
    Ideal.span {algebraMap R A c} ≤ (Ideal.span {f (algebraMap R A c)}).comap f)
  have hg := PowerDescent.tensor_bijective K R c hc f h hf
  have hmap : (Algebra.TensorProduct.map (AlgHom.id R R) f).toLinearMap =
      f.toLinearMap.baseChange R := TensorProduct.AlgebraTensorModule.ext (fun _ _ => rfl)
  rw [hmap, LinearMap.baseChange_baseChange, LinearMap.coe_comp, LinearMap.coe_comp] at hg
  exact (Function.Bijective.of_comp_iff _ (cancelBaseChange R R K K A).bijective).mp
    ((Function.Bijective.of_comp_iff' (cancelBaseChange R R K K B).symm.bijective _).mp hg)

private theorem sw339_38_balance {R H K M : Type} [CommRing R] [CommRing H] [CommRing K]
    [Algebra R H] [Algebra R K] [Algebra H K] [IsScalarTower R H K]
    [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
    (c : R) (hc : algebraMap R K c = 0)
    (h : ∀ b : H, ∃ a u, b = algebraMap R H a + algebraMap R H c * u) :
    TensorProduct.CompatibleSMul R H K M := by
  have hz (x : K) : c • x = 0 := by rw [Algebra.smul_def, hc, zero_mul]
  constructor
  intro b x y
  obtain ⟨a, u, rfl⟩ := h b
  simp only [add_smul, mul_smul, algebraMap_smul, hz, add_zero, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul, TensorProduct.zero_tmul]

private theorem sw339_38_completion_square {R H K A B X Y : Type}
    [CommRing R] [CommRing H] [CommRing K] [CommRing A] [CommRing B] [CommRing X] [CommRing Y]
    [Algebra R H] [Algebra R K] [Algebra H K] [IsScalarTower R H K]
    [Algebra R A] [Algebra R B] [Algebra R X] [Algebra R Y]
    [Algebra H X] [Algebra H Y] [IsScalarTower R H X] [IsScalarTower R H Y]
    (c : R) (hc : algebraMap R K c = 0)
    (h : ∀ b : H, ∃ a u, b = algebraMap R H a + algebraMap R H c * u)
    (a : A →ₐ[R] X) (b : B →ₐ[R] Y) (f : A →ₐ[R] B) (g : X →ₗ[H] Y)
    (ha : Function.Bijective (a.toLinearMap.baseChange K))
    (hb : Function.Bijective (b.toLinearMap.baseChange K))
    (hf : Function.Bijective (f.toLinearMap.baseChange K))
    (hsq : ∀ x, g (a x) = b (f x)) : Function.Bijective (g.baseChange K) := by
  let gR := (g.restrictScalars R).baseChange K
  have hs : gR ∘ₗ a.toLinearMap.baseChange K =
      b.toLinearMap.baseChange K ∘ₗ f.toLinearMap.baseChange K :=
    TensorProduct.AlgebraTensorModule.ext (fun k x => congrArg (fun y : Y => k ⊗ₜ[R] y) (hsq x))
  have hg : Function.Bijective gR := by
    apply (Function.Bijective.of_comp_iff gR ha).mp
    change Function.Bijective (gR ∘ₗ a.toLinearMap.baseChange K)
    rw [hs]
    exact hb.comp hf
  have : TensorProduct.CompatibleSMul R H K X := sw339_38_balance c hc h
  have : TensorProduct.CompatibleSMul R H K Y := sw339_38_balance c hc h
  let eX := TensorProduct.equivOfCompatibleSMul H R K K X
  let eY := TensorProduct.equivOfCompatibleSMul H R K K Y
  have he : g.baseChange K ∘ₗ eX.toLinearMap = eY.toLinearMap ∘ₗ gR :=
    TensorProduct.AlgebraTensorModule.ext (fun _ _ => rfl)
  apply (Function.Bijective.of_comp_iff _ eX.bijective).mp
  change Function.Bijective (g.baseChange K ∘ₗ eX.toLinearMap)
  rw [he]
  exact eY.bijective.comp hg

end CompletedEnvelopeHelpers

/-- Paper: Complete Proposition I.3.1.5.1, p. 81, second sentence. The inclusion also induces an
isomorphism on the `h`-factorially completed envelopes after base change from `ℋ` to `R_{n,s}`.
This is the ordinary extension of scalars of the underlying modules; the derived extension of
scalars is treated by `stage_derived_envelope`. -/
theorem localStage_completedEnvelope (p : Nat.Primes) (b s n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (hs : 1 ≤ s) (ν : Enlargement)
    {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R) :
    IsIso ((ModuleCat.extendScalars (localStagePoint p n s)).map
      ((forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
        forget₂ (AlgCat Habiro) (ModuleCat Habiro)).map (TaylorNerve.includeEnvelope U ν))) := by
  let K := localStage p n s
  let _ := (localStagePoint p n s).toAlgebra
  have : IsScalarTower S Habiro K := IsScalarTower.of_algebraMap_eq
    (fun r => (localStagePoint_algebraMap p n s r).symm)
  let _ : Algebra S (U.toAmbient.Bf U.J) :=
    ((algebraMap (MvPolynomial (Fin e) S) (U.toAmbient.Bf U.J)).comp
      (algebraMap S (MvPolynomial (Fin e) S))).toAlgebra
  let _ := (U.toHabiroEnvelope.comp (algebraMap S (U.toAmbient.Bf U.J))).toAlgebra
  let _ : Algebra S (U.enlargedEnvelope ν) := ToricPresentation.instAlgebraGνLimit U ν
  have : IsScalarTower S Habiro U.habiroEnvelope :=
    IsScalarTower.of_algebraMap_eq U.toHabiroEnvelope_algebraMap
  have : IsScalarTower S Habiro (U.enlargedEnvelope ν) := IsScalarTower.of_algebraMap_eq fun r =>
    (habiroSystem.map_of (U.GνSystem ν) (algebraMap S (U.enlarged ν)) id monotone_id _ r).symm
  let a : U.toAmbient.Bf U.J →ₐ[S] U.habiroEnvelope :=
    { U.toHabiroEnvelope with commutes' := fun _ => rfl }
  let b' : U.enlarged ν →ₐ[S] U.enlargedEnvelope ν :=
    { (U.GνSystem ν).of with commutes' := fun _ => rfl }
  let g := (TaylorNerve.includeEnvelope U ν).hom.toLinearMap
  let c := cycl n ^ s
  have hn' : 1 < n := hn ▸ Nat.one_lt_pow b.succ_ne_zero p.property.one_lt
  have hc : algebraMap S K c = 0 := toLocalStage_cycl_pow p n s
  obtain ⟨φ, hφ, hf⟩ := localStage_envelope_bijective p b s n hn hs ν U
  have hlift (z : Habiro) : ∃ a u, z = t[a] + t[c] * u := by
    have hq := (quotient_bijective (Or.inr ⟨n, hn', rfl⟩) hs).surjective
    obtain ⟨y, hy⟩ := hq (Ideal.Quotient.mk _ z)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
    obtain ⟨u, hu⟩ := hy
    exact ⟨r, u, sub_eq_iff_eq_add'.mp hu⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (g.baseChange K)
  refine sw339_38_completion_square c hc hlift a b' φ g ?_ ?_ hf ?_
  · exact sw339_38_baseChange_of_quotient c hc a
      (habiroEnvelope_quotient_bijective U hn' (isCyclOrQInt_cycl n) s)
  · exact sw339_38_baseChange_of_quotient c hc b'
      (enlargedEnvelope_quotient_bijective U ν hn' (isCyclOrQInt_cycl n) hs)
  · intro x
    exact (TaylorNerve.includeEnvelope_of U ν x).trans (congrArg b' (hφ x).symm)

/-- Paper: Complete Proposition I.3.1.5.1, p. 81, second sentence. The inclusion of the completed
envelopes is an isomorphism after the **derived** extension of scalars from `ℋ` to `R_{n,s}`
(as opposed to the ordinary extension of `localStage_completedEnvelope`; for instance
`ℤ/2 ⊗ᴸ_ℤ ℤ/2` has an extra `Tor₁`). -/
theorem stage_derived_envelope (p : Nat.Primes) (b s n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (hs : 1 ≤ s) (ν : Enlargement)
    {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R) :
    let u := (forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
      forget₂ (AlgCat Habiro) (ModuleCat Habiro)).map (TaylorNerve.includeEnvelope U ν)
    IsIso (BC[p,n,s].functor.map ((DerivedCategory.singleFunctor _ 0).map u)) := by
  intro u
  let F := ModuleCat.extendScalars (localStagePoint p n s)
  let J := HomologicalComplex.single (ModuleCat.{0} Habiro) (.up ℤ) 0
  have hn' : 1 < n := hn ▸ Nat.one_lt_pow b.succ_ne_zero p.property.one_lt
  have hX : IsSMulRegular U.habiroEnvelope t[cycl n] :=
    habiroEnvelope_regular U hn' (isCyclOrQInt_cycl n)
  have hY : IsSMulRegular (U.enlargedEnvelope ν) t[cycl n] := by
    intro x y hxy
    have hscalar : algebraMap Habiro (U.enlargedEnvelope ν) t[cycl n] =
        (U.GνSystem ν).of (algebraMap S (U.enlarged ν) (cycl n)) :=
      habiroSystem.map_of (U.GνSystem ν) (algebraMap S (U.enlarged ν)) id monotone_id _ _
    change t[cycl n] • x = t[cycl n] • y at hxy
    rw [Algebra.smul_def, Algebra.smul_def, hscalar] at hxy
    exact enlargedEnvelope_regular U ν hn' (isCyclOrQInt_cycl n) hxy
  have hlocal : IsIso (F.map u) := localStage_completedEnvelope p b s n hn hs ν U
  have hterm : IsIso (GR[p,n,s].map (J.map u)) :=
    (NatIso.isIso_map_iff (singleMapHomologicalComplex F (.up ℤ) 0) u).mpr
      ((HomologicalComplex.single _ (.up ℤ) 0).map_isIso (F.map u))
  rw [← DerivedCategory.Q_map_single_map]
  exact sw339_38_derived_isIso_of_quasiIso (localStagePoint p n s) (J.map u)
    (sw339_38_stage_comparison p n s hn' hs _ (sw339_38_single_regular hX))
    (sw339_38_stage_comparison p n s hn' hs _ (sw339_38_single_regular hY)) inferInstance

section NerveComparison

private theorem stage_colim_iso {C D J : Type*} [Category* C] [Category* D] [Category* J]
    {F H : J ⥤ C} [HasColimit F] [HasColimit H] (G : C ⥤ D) (f : F ⟶ H)
    (P : IsColimit (G.mapCocone (colimit.cocone F)))
    (Q : IsColimit (G.mapCocone (colimit.cocone H)))
    (hf : ∀ j, IsIso (G.map (f.app j))) :
    IsIso (G.map (colimMap f)) := by
  have : IsIso (Functor.whiskerRight f G) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ hf
  let e := asIso (Functor.whiskerRight f G)
  have he : G.map (colimMap f) = (P.coconePointsIsoOfNatIso Q e).hom := by
    apply P.hom_ext
    intro j
    refine Eq.trans ?_ (P.comp_coconePointsIsoOfNatIso_hom Q e j).symm
    change G.map (colimit.ι F j) ≫ G.map (colimMap f) =
      G.map (f.app j) ≫ G.map (colimit.ι H j)
    rw [← G.map_comp, ι_colimMap, G.map_comp]
  rw [he]
  infer_instance

private theorem stage_iso_extend {R : Type} [CommRing R] (g : Habiro →+* R)
    {X Y : CochainComplex (ModuleCat.{0} Habiro) ℕ} (u : X ⟶ Y)
    (hu : ∀ i, IsIso ((ModuleCat.extendScalars g).map (u.f i))) :
    IsIso (((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℤ)).map (extendMap u upN)) := by
  let F := ModuleCat.extendScalars g
  apply +allowSynthFailures Hom.isIso_of_components
  intro i
  change IsIso (F.map ((extendMap u upN).f i))
  by_cases h : ∃ j, (upN).f j = i
  · obtain ⟨j, hj⟩ := h
    rw [extendMap_f u upN hj, F.map_comp, F.map_comp]
    have : IsIso (F.map (u.f j)) := hu j
    infer_instance
  · exact (F.map_isZero (X.isZero_extend_X upN i (not_exists.mp h))).isIso
      (F.map_isZero (Y.isZero_extend_X upN i (not_exists.mp h))) _

end NerveComparison

/-- Paper: Complete Proposition I.3.1.5.1, p. 81, equation (I.3.1.5.3), first line. The nerve of
the original envelope and the nerve of either enlargement agree termwise after base change
to `R_{n,s}`: `E(A) ⊗ᴸ_ℋ R_{n,s} ≅ E(A;B') ⊗ᴸ_ℋ R_{n,s}`. This is the ordinary termwise extension
of scalars; the derived statement on the prescribed arrow is `stage_derived`. -/
theorem localStage_nerve (p : Nat.Primes) (b s n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (hs : 1 ≤ s) (ν : Enlargement) (A : SmoothZ) :
    IsIso (GR[p,n,s].map ((Original.extended ν).app A)) := by
  rw [Original.extended, Functor.whiskerRight_app, Original.comparison_app]
  apply stage_iso_extend
  intro i
  let := generatingSets_filtered A
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj ⦋i⦌
  let U := forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙ forget₂ (AlgCat Habiro) (ModuleCat Habiro)
  let F := ModuleCat.extendScalars (localStagePoint p n s)
  let G := ev ⋙ U ⋙ F
  have hc (D : EnvelopeData) : IsColimit (G.mapCocone (colimit.cocone (stages D A))) := by
    have h : IsColimit (U.mapCocone (ev.mapCocone (colimit.cocone (stages D A)))) := by
      apply isColimitOfReflects (forget (ModuleCat.{0} Habiro))
      exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
        (isColimitOfPreserves ev (colimit.isColimit _))
    exact isColimitOfPreserves F h
  refine stage_colim_iso G (Original.stagesArrow ν A) (hc _) (hc _) ?_
  intro V
  change IsIso (F.map (U.map (((Original.stagesArrow ν A).app V).app ⦋i⦌)))
  rw [Original.stagesArrow_app_app]
  exact localStage_completedEnvelope p b s n hn hs ν _

section CompletionUnitHelpers

private theorem sw339_38_stage_unit (p : Nat.Primes) (n s : ℕ) [NeZero n]
    (hn : 1 < n) (hs : 1 ≤ s) {X Y : DerivedCategory (ModuleCat.{0} Habiro)}
    (hY : IsCyclotomicCompletion X Y) : IsIso ((BC[p,n,s]).functor.map hY.unit) := by
  obtain ⟨g, hg, he⟩ := sw339_38_stage_flat_factor p n s hn hs
  rw [← he]
  exact isIso_baseChange_of_quotient _ g hg hY.unit
    (hY.unit_reduction (Or.inr ⟨n, hn, rfl⟩) hs)

end CompletionUnitHelpers

/-- Paper: Complete Proposition I.3.1.5.1, p. 81, equation (I.3.1.5.3), second line. The same
comparison for the derived cyclotomic completions, for arbitrary choices of both:
`C_ℋ(A) ⊗ᴸ_ℋ R_{n,s} ≅ C_ℋ(A;B') ⊗ᴸ_ℋ R_{n,s}`. This gives only an isomorphism of the objects;
the prescribed arrows are those of `stage_derived`. -/
theorem localStage_completion (p : Nat.Primes) (b s n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (hs : 1 ≤ s) (ν : Enlargement) (A : SmoothZ)
    {C L : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData A) C)
    (hL : IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) L) :
    Nonempty (derivedBaseChange (localStagePoint p n s) C ≅
      derivedBaseChange (localStagePoint p n s) L) := by
  let G := (BC[p,n,s]).functor
  let u := (Original.extended ν).app A
  have hn' : 1 < n := hn ▸ Nat.one_lt_pow b.succ_ne_zero p.property.one_lt
  have : IsIso (GR[p,n,s].map u) := localStage_nerve p b s n hn hs ν A
  have hu := sw339_38_derived_isIso_of_quasiIso (localStagePoint p n s) u
    (sw339_38_stage_comparison p n s hn' hs E[A]
      (habiro_nerve_regular A hn' (isCyclOrQInt_cycl n)))
    (sw339_38_stage_comparison p n s hn' hs E[ν,A]
      (nerve_regular ν A hn' (isCyclOrQInt_cycl n))) inferInstance
  have h₁ := sw339_38_stage_unit p n s hn' hs hC
  have h₂ := sw339_38_stage_unit p n s hn' hs hL
  exact ⟨(@asIso _ _ _ _ (G.map hC.unit) h₁).symm ≪≫
    @asIso _ _ _ _ (G.map (DerivedCategory.Q.map u)) hu ≪≫
    @asIso _ _ _ _ (G.map hL.unit) h₂⟩

/-- Paper: Complete Proposition I.3.1.5.1, p. 81, equation (I.3.1.5.3). The map of derived
objects induced by the inclusion of nerves `Original.extended`, and the maps induced on the
derived cyclotomic completions through the completion functor and the completion units, become
isomorphisms after the derived extension of scalars `ℋ → R_{n,s}`. These are the actual arrows
of the two lines of (I.3.1.5.3): natural in `A`, with the same arrow before every base change
(so that reduction `t_n^{s+1} → t_n^s` is compatible by associativity along
`localStageReduction_point`). -/
theorem stage_derived (p : Nat.Primes) (b s n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (hs : 1 ≤ s) (ν : Enlargement) (A : SmoothZ) :
    let f := DerivedCategory.Q.map ((Original.extended ν).app A)
    let G := BC[p,n,s].functor
    IsIso (G.map f) ∧ IsIso (G.map (cyclotomicCompletionFunctor.map f)) ∧
      IsIso (G.map (cyclotomicCompletionUnit.app (derivedTotal habiroData A))) ∧
        IsIso (G.map (cyclotomicCompletionUnit.app (derivedTotal (enlargedData ν) A))) := by
  intro f G
  let u := (Original.extended ν).app A
  have hn' : 1 < n := hn ▸ Nat.one_lt_pow b.succ_ne_zero p.property.one_lt
  have : IsIso (GR[p,n,s].map u) := localStage_nerve p b s n hn hs ν A
  have hf : IsIso (G.map f) := sw339_38_derived_isIso_of_quasiIso (localStagePoint p n s) u
    (sw339_38_stage_comparison p n s hn' hs E[A]
      (habiro_nerve_regular A hn' (isCyclOrQInt_cycl n)))
    (sw339_38_stage_comparison p n s hn' hs E[ν,A]
      (nerve_regular ν A hn' (isCyclOrQInt_cycl n))) inferInstance
  let K := derivedTotal habiroData A
  let L := derivedTotal (enlargedData ν) A
  have hK : IsIso (G.map (cyclotomicCompletionUnit.app K)) := by
    rw [cyclotomicCompletionUnit_app]
    exact sw339_38_stage_unit p n s hn' hs (isCyclotomicCompletion_obj K)
  have hL : IsIso (G.map (cyclotomicCompletionUnit.app L)) := by
    rw [cyclotomicCompletionUnit_app]
    exact sw339_38_stage_unit p n s hn' hs (isCyclotomicCompletion_obj L)
  let g : K ⟶ L := f
  refine ⟨hf, ?_, hK, hL⟩
  change IsIso (G.map (cyclotomicCompletionFunctor.map g))
  apply (isIso_comp_left_iff (G.map (cyclotomicCompletionUnit.app K)) _).mp
  rw [← G.map_comp, ← cyclotomicCompletionUnit.naturality g, G.map_comp]
  exact IsIso.comp_isIso' hf hL

/-- Paper: Complete Proposition I.3.1.5.1, p. 82, first sentence after (I.3.1.5.3). The
equivalences respect products: the comparison arrow `Original.commonArrow` of the common
cosimplicial algebras is multiplicative, and carries the Alexander–Whitney product of faces
(front face `l`, back face `r`) of the original nerve to that of the enlarged nerve. -/
theorem stage_product (ν : Enlargement) (A : SmoothZ) (i j : ℕ)
    (l : ⦋i⦌ ⟶ ⦋i+j⦌) (r : ⦋j⦌ ⟶ ⦋i+j⦌)
    (x : (common habiroData A).obj ⦋i⦌) (y : (common habiroData A).obj ⦋j⦌) :
    let B := common habiroData A
    let D := common (enlargedData ν) A
    let u := (Original.commonArrow ν).app A
    (u.app ⦋i+j⦌).hom ((B.map l).hom x * (B.map r).hom y) =
      (D.map l).hom ((u.app ⦋i⦌).hom x) * (D.map r).hom ((u.app ⦋j⦌).hom y) := by
  intro B D u
  have hl : (u.app ⦋i+j⦌).hom ((B.map l).hom x) = (D.map l).hom ((u.app ⦋i⦌).hom x) :=
    congrArg (fun φ => φ.hom x) (u.naturality l)
  have hr : (u.app ⦋i+j⦌).hom ((B.map r).hom y) = (D.map r).hom ((u.app ⦋j⦌).hom y) :=
    congrArg (fun φ => φ.hom y) (u.naturality r)
  exact (map_mul (u.app ⦋i+j⦌).hom _ _).trans (congrArg₂ (· * ·) hl hr)

/-- Paper: Complete Proposition I.3.1.5.1, p. 82, last sentence. Both nerves are `c`-regular, for
`c = t_n`, `[n]_q` and `[n]_q / t_n` (the scalar with `t_n · c = [n]_q`). The third case follows
from the second: regularity of a product implies regularity of each factor. -/
theorem stage_regular (ν : Enlargement) (A : SmoothZ) {n : ℕ} (hn : 1 < n) {c : S}
    (hc : c = cycl n ∨ c = qInt n ∨ cycl n * c = qInt n) :
    (∀ i : ℤ, IsSMulRegular (E[A].X i) t[c]) ∧
      (∀ i : ℤ, IsSMulRegular (E[ν,A].X i) t[c]) := by
  rcases hc with h | h | h
  · subst h
    exact ⟨habiro_nerve_regular A hn (isCyclOrQInt_cycl n),
      nerve_regular ν A hn (isCyclOrQInt_cycl n)⟩
  · subst h
    exact ⟨habiro_nerve_regular A hn (Or.inr rfl), nerve_regular ν A hn (Or.inr rfl)⟩
  · have hmul : t[qInt n] = t[cycl n] * t[c] := by rw [← map_mul, h]
    refine ⟨fun i => IsSMulRegular.of_mul (a := t[cycl n]) ?_,
      fun i => IsSMulRegular.of_mul (a := t[cycl n]) ?_⟩
    · rw [← hmul]; exact habiro_nerve_regular A hn (Or.inr rfl) i
    · rw [← hmul]; exact nerve_regular ν A hn (Or.inr rfl) i

/-- Paper: Complete Proposition I.3.1.5.1, p. 82, last sentence. The comparison respects the
`t_n`-Bockstein, **on the prescribed arrow**: for the regularity witnesses `r` of `stage_regular`
at `c = t_n` there is an isomorphism of the specialized Bockstein complexes at `R_{n,1}` whose
action on classes is the one induced by the inclusion `Original.extended ν`,
`1 ⊗ [x] ↦ 1 ⊗ [u x]`. (An abstract complex isomorphism would permit multiplication by `−1`.) -/
theorem stage_bockstein (p : Nat.Primes) (b n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (ν : Enlargement) (A : SmoothZ) :
    let r := stage_regular ν A (hn ▸ Nat.one_lt_pow b.succ_ne_zero p.property.one_lt)
      (c := cycl n) (.inl rfl)
    let t := t[cycl n]
    let u := (Original.extended ν).app A
    ∃ e : GR[p,n,1].obj (bockstein t E[A] r.1) ≅ GR[p,n,1].obj (bockstein t E[ν,A] r.2),
      ∀ (i : ℤ) (x : decalageCycles t E[A] i),
        let y : decalageCycles t E[ν,A] i := ⟨u.f i x.val, map_mem_decalageCycles t u i x⟩
        e.hom.f i ((1 : localStage p n 1) ⊗ₜ[Habiro, localStagePoint p n 1]
          (Submodule.Quotient.mk (p := bocksteinRel t E[A] i) x)) =
          (1 : localStage p n 1) ⊗ₜ[Habiro, localStagePoint p n 1]
            (Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] i) y) := by
  intro r t u
  have hn' : 1 < n := hn ▸ Nat.one_lt_pow b.succ_ne_zero p.property.one_lt
  have hflat := sw339_38_first_stage_flat_factor p n hn'
  have : IsIso (GR[p,n,1].map u) := localStage_nerve p b 1 n hn le_rfl ν A
  let f := localStagePoint p n 1
  have hq : QuasiIso (GR[p,n,1].map u) := inferInstance
  refine ⟨bocksteinIsoOfQuasiIso t r.1 r.2 f hflat u hq, ?_⟩
  intro i x
  exact bocksteinIsoOfQuasiIso_hom_tmul t r.1 r.2 f hflat u hq i 1 x _ rfl

section StageDecalageHelpers

local notation "N[" p "]" =>
  (Submonoid.map (RingHom.toMonoidHom (algebraMap S Habiro))
    (Submonoid.map (RingHom.toMonoidHom (Polynomial.C : ℤ →+* S)) (pComplement p)))
local notation "L[" p "]" => Localization N[p]

private theorem stage_ring_regular {n : ℕ} (hn1 : 1 < n) {c : S}
    (hc : c = cycl n ∨ c = qInt n ∨ cycl n * c = qInt n) :
    IsSMulRegular Habiro t[c] := by
  rcases hc with rfl | rfl | h
  · exact (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn1, rfl⟩)).left
  · exact qInt_isSMulRegular hn1.le
  · have hmul : t[qInt n] = t[cycl n] * t[c] := by rw [← map_mul, h]
    refine IsSMulRegular.of_mul (a := t[cycl n]) ?_
    rw [← hmul]
    exact qInt_isSMulRegular hn1.le

private theorem stage_factor_dvd {n : ℕ} (hn : 1 < n) {c : S}
    (hc : c = cycl n ∨ c = qInt n ∨ cycl n * c = qInt n) :
    t[c] ∣ ∏ j ∈ n.divisors.erase 1, t[cycl j] := by
  rw [← map_prod, ← qInt_eq_prod_cycl (by omega)]
  apply map_dvd
  rcases hc with rfl | rfl | h
  · rw [qInt_eq_prod_cycl (by omega)]
    exact Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩⟩)
  · exact dvd_refl _
  · exact ⟨cycl n, h.symm.trans (mul_comm _ _)⟩

private theorem stage_eta_of_factors (p : Nat.Primes) (b s n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b+1)) (hs : 1 ≤ s) {c : S}
    (hc : c = cycl n ∨ c = qInt n ∨ cycl n * c = qInt n)
    {X Y : CochainComplex (ModuleCat.{0} Habiro) ℤ}
    (hX : ∀ i, IsSMulRegular (X.X i) t[c]) (hY : ∀ i, IsSMulRegular (Y.X i) t[c])
    (u : X ⟶ Y)
    (hu : ∀ (j k r : ℕ) [NeZero j], j = p.val ^ (k+1) → 1 ≤ r →
      (∀ i, IsSMulRegular (X.X i) t[cycl j]) ∧
      (∀ i, IsSMulRegular (Y.X i) t[cycl j]) ∧ QuasiIso (GR[p,j,r].map u)) :
    let f := NaturalEta.lift t[c] hX hY u
    QuasiIso (GR[p,n,s].map f) ∧ IsIso (BC[p,n,s].functor.map (DerivedCategory.Q.map f)) := by
  intro f
  have hn' : 1 < n := hn ▸ Nat.one_lt_pow b.succ_ne_zero p.property.one_lt
  obtain ⟨h₁, h₂, hv⟩ := hu n b s hn hs
  have hq : QuasiIso (GR[p,n,s].map f) := by
    obtain ⟨e, he⟩ := stage_point_equiv p n s hn' hs
    apply (StageDecalage.equiv _ _ e he f).mp
    refine StageDecalage.quasiIso_lift (L := L[p]) N[p] t[c] t[cycl n ^ s] hX hY u
      (fun i => by rw [map_pow]; exact IsSMulRegular.pow s (h₁ i))
      (fun i => by rw [map_pow]; exact IsSMulRegular.pow s (h₂ i))
      ((StageDecalage.equiv _ _ e he u).mpr hv) (n.divisors.erase 1)
      (fun j => t[cycl j]) (stage_factor_dvd hn' hc) ?_ ?_
    · intro j hj
      obtain ⟨hnj, hd⟩ := Finset.mem_erase.mp hj
      have hpos := Nat.pos_of_mem_divisors hd
      have hj' : 1 < j := by omega
      have : NeZero j := ⟨hpos.ne'⟩
      have hdiv := (Nat.mem_divisors.mp hd).1
      rw [hn, Nat.dvd_prime_pow p.property] at hdiv
      obtain ⟨k, _, hk⟩ := hdiv
      cases k with
      | zero => exact (hnj (hk.trans (pow_zero _))).elim
      | succ k =>
        obtain ⟨hx, hy, hw⟩ := hu j k 1 hk le_rfl
        obtain ⟨a, ha⟩ := stage_point_equiv p j 1 hj' le_rfl
        have ht := (StageDecalage.equiv _ _ a ha u).mpr hw
        rw [pow_one] at ht
        exact ⟨hx, hy, ht⟩
    · exact fun hf => StageDecalage.eta_reduction _ (stage_ring_regular hn' hc) hX hY _ hf u
  exact ⟨hq, sw339_38_derived_isIso_of_quasiIso (localStagePoint p n s) f
    (sw339_38_stage_comparison p n s hn' hs _ (fun i =>
      IsSMulRegular.submodule (decalageCycles t[c] X i) _ (h₁ i)))
    (sw339_38_stage_comparison p n s hn' hs _ (fun i =>
      IsSMulRegular.submodule (decalageCycles t[c] Y i) _ (h₂ i))) hq⟩

end StageDecalageHelpers

/-- Paper: Complete Proposition I.3.1.5.1, p. 82, last sentence. The comparison also holds after
applying `Lη_c` before base change, for `c = t_n`, `[n]_q` or `[n]_q / t_n` (specified by
`t_n · c = [n]_q`), on the actual arrow `NaturalEta.lift` between the décalages of the nerves:
it is a quasi-isomorphism after the termwise extension of scalars and an isomorphism after the
derived extension of scalars. -/
theorem stage_eta (p : Nat.Primes) (b s n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (hs : 1 ≤ s) (ν : Enlargement) (A : SmoothZ) {c : S}
    (hc : c = cycl n ∨ c = qInt n ∨ cycl n * c = qInt n) :
    let r := stage_regular ν A (hn ▸ Nat.one_lt_pow b.succ_ne_zero p.property.one_lt) hc
    let f := NaturalEta.lift t[c] r.1 r.2 ((Original.extended ν).app A)
    QuasiIso (GR[p,n,s].map f) ∧ IsIso (BC[p,n,s].functor.map (DerivedCategory.Q.map f)) := by
  intro r f
  apply stage_eta_of_factors p b s n hn hs hc r.1 r.2 ((Original.extended ν).app A)
  intro j k r _ hj hr
  have hj' : 1 < j := hj ▸ Nat.one_lt_pow k.succ_ne_zero p.property.one_lt
  have : IsIso (GR[p,j,r].map ((Original.extended ν).app A)) := localStage_nerve p k r j hj hr ν A
  have hq : QuasiIso (GR[p,j,r].map ((Original.extended ν).app A)) := inferInstance
  exact ⟨habiro_nerve_regular A hj' (isCyclOrQInt_cycl j),
    nerve_regular ν A hj' (isCyclOrQInt_cycl j), hq⟩

/-- Paper: Complete Proposition I.3.1.5.1, p. 82, last sentence. "Either of the maps before base
change" includes the completed arrow: the same statement for the strict cyclotomic completions
`T = cyclotomicCompletionComplex` of the nerves, with their own regularity witnesses. -/
theorem stage_eta_completed (p : Nat.Primes) (b s n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (hs : 1 ≤ s) (ν : Enlargement) (A : SmoothZ) {c : S}
    (hc : c = cycl n ∨ c = qInt n ∨ cycl n * c = qInt n) :
    let T := cyclotomicCompletionComplex
    ∃ (h : ∀ i, IsSMulRegular ((T.obj E[A]).X i) t[c])
      (k : ∀ i, IsSMulRegular ((T.obj E[ν,A]).X i) t[c]),
      IsIso (BC[p,n,s].functor.map (DerivedCategory.Q.map
        (NaturalEta.lift t[c] h k (T.map ((Original.extended ν).app A))))) := by
  intro T
  let u : E[A] ⟶ E[ν,A] := (Original.extended ν).app A
  have hn' : 1 < n := hn ▸ Nat.one_lt_pow b.succ_ne_zero p.property.one_lt
  obtain ⟨h, k⟩ := stage_regular ν A hn' hc
  have hx := cyclotomicCompletionComplex_regular _ _ h
  have hy := cyclotomicCompletionComplex_regular _ _ k
  refine ⟨hx, hy, (stage_eta_of_factors p b s n hn hs hc hx hy (T.map u) ?_).2⟩
  intro j a r _ hj hr
  have hj' : 1 < j := hj ▸ Nat.one_lt_pow a.succ_ne_zero p.property.one_lt
  have hjX := cyclotomicCompletionComplex_regular _ _
    (habiro_nerve_regular A hj' (isCyclOrQInt_cycl j))
  have hjY := cyclotomicCompletionComplex_regular _ _
    (nerve_regular ν A hj' (isCyclOrQInt_cycl j))
  refine ⟨hjX, hjY, ?_⟩
  let D := BC[p,j,r]
  obtain ⟨e, _⟩ := cyclotomicCompletionComplex_comparison.exists
  have hi : IsIso ((DerivedCategory.Q ⋙ D.functor).map (T.map u)) :=
    (NatIso.isIso_map_iff (Functor.isoWhiskerRight e D.functor) u).mp (stage_derived p a r j hj hr ν A).2.1
  have hsx : IsIso (D.comparison.app (T.obj E[A])) :=
    sw339_38_stage_comparison p j r hj' hr _ hjX
  have hsy : IsIso (D.comparison.app (T.obj E[ν,A])) :=
    sw339_38_stage_comparison p j r hj' hr _ hjY
  have hw := IsIso.comp_isIso' hi hsy
  rw [D.comparison.naturality (T.map u), isIso_comp_left_iff] at hw
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hw

/-- Paper: Complete Proposition I.3.1.5.1, pp. 81–82. Joint sanity witness for (I.3.1.5.1–3).
At positive stage `s` the ring `R_{n,s}` is nonzero and `t_n^{s-1}` survives in it (at
`p = n = 2`, `s = 2` the class `1 + q` survives while its square vanishes), and for every choice of
`c` both nerves have derived cyclotomic completions with `Lη_c`. -/
theorem stage_witness (p : Nat.Primes) (b s n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (hs : 1 ≤ s) (ν : Enlargement) (A : SmoothZ) {c : S}
    (hc : c = cycl n ∨ c = qInt n ∨ cycl n * c = qInt n) :
    Nontrivial (localStage p n s) ∧
    toLocalStage p n s (cycl n ^ (s-1)) ≠ 0 ∧
    ∃ C L K M, IsCyclotomicCompletion (derivedTotal habiroData A) C ∧
      IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) L ∧
      IsLEta t[c] C K ∧ IsLEta t[c] L M := by
  have hn1 : 1 < n := hn ▸ Nat.one_lt_pow b.succ_ne_zero p.property.one_lt
  have hreg := stage_ring_regular hn1 hc
  have hne := localStage_pow_pred_ne_zero p n s hs
  obtain ⟨C, hC⟩ := exists_isCyclotomicCompletion (derivedTotal habiroData A)
  obtain ⟨L, hL⟩ := exists_isCyclotomicCompletion (derivedTotal (enlargedData ν) A)
  obtain ⟨K, hK⟩ := exists_isLEta hreg C
  obtain ⟨M, hM⟩ := exists_isLEta hreg L
  exact ⟨⟨⟨_, 0, hne⟩⟩, hne, C, L, K, M, hC, hL, hK, hM⟩

end AdamsHodgeTate

section LocalEnlargement

local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)

local notation "GO[" p "," n "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (localPoint p n)) (ComplexShape.up ℤ))
local notation "L[" p "," n "," i "]" =>
  _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) i

section LocalTransportHelpers

open CochainComplex.DerivedExtensionScalars

private theorem sw339_38_localFibre_transport (p : Nat.Primes) (b n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (ν : Enlargement) (A : SmoothZ)
    {C L : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData A) C)
    (hL : IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) L) :
    Nonempty (localFibre p n C ≅ localFibre p n L) := by
  obtain ⟨e, he⟩ := stage_one_point p n
  obtain ⟨j⟩ := localStage_completion p b 1 n hn le_rfl ν A hC hL
  let α := totalDerivedExtensionScalarsComp.{0, 0} (localStagePoint p n 1) e.toRingHom
  let G := (derivedExtensionScalarsGeneral.{0, 0, 0} e.toRingHom).functor
  rw [localFibre_def, localFibre_def, ← he]
  exact ⟨(α.app C).symm ≪≫ G.mapIso j ≪≫ α.app L⟩

private theorem sw339_38_localFibre_nerve (p : Nat.Primes) (b n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 1)) (ν : Enlargement) (A : SmoothZ) :
    IsIso (GO[p,n].map ((Original.extended ν).app A)) := by
  obtain ⟨e, he⟩ := stage_one_point p n
  let f := localStagePoint p n 1
  let F := (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)
  let G := (ModuleCat.extendScalars e.toRingHom).mapHomologicalComplex (.up ℤ)
  let u := (Original.extended ν).app A
  let α := Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f e.toRingHom).symm (.up ℤ)
  have h : IsIso (F.map u) := localStage_nerve p b 1 n hn le_rfl ν A
  have hi : IsIso ((F ⋙ G).map u) := G.map_isIso (F.map u)
  rw [← he]
  exact (NatIso.isIso_map_iff α u).mp hi

end LocalTransportHelpers

/-- Paper: Complete §I.3.1.5, p. 82, paragraph after the change of envelope. For `a = 1` the
identification (I.3.1.4.3) of the cohomology with the twisted modules of forms holds without
change for either enlarged envelope. Transport along the inclusion: the map induced on the
specialized nerves by `Original.extended` is an isomorphism on every cohomology group, so
`e_ν := H^i(extended) ∘ e` (with `e` of `local_hodgeTate_natural`) is again an isomorphism of
the twisted forms with the cohomology of the enlarged nerve; and the localized fibre of every
derived cyclotomic completion of the enlarged nerve has the same cohomology. The change of
envelope for `a = 1` is `localStage_completion` and `stage_derived` at `s = 1`. -/
theorem local_hodgeTate_homology_enlarged (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (ν : Enlargement) (A : SmoothZ) {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C) (i : ℕ) :
    IsIso (homologyMap (GO[p,n].map ((Original.extended ν).app A)) (i : ℤ)) ∧
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{0} (localCycl p n)) (i : ℤ)).obj
        (localFibre p n C) ≅
      ModuleCat.of (localCycl p n)
        ((deRhamComplexOver (localCycl p n) A).X i ⊗[localCycl p n] L[p,n,-(i : ℤ)])) := by
  have hn' : n = p.val ^ (0 + 1) := by simpa only [Nat.zero_add, pow_one] using hn
  have h := sw339_38_localFibre_nerve p 0 n hn' ν A
  refine ⟨(homologyFunctor _ _ (i : ℤ)).map_isIso _, ?_⟩
  obtain ⟨L, hL⟩ := exists_isCyclotomicCompletion (derivedTotal habiroData A)
  obtain ⟨e⟩ := sw339_38_localFibre_transport p 0 n hn' ν A hL hC
  obtain ⟨j⟩ := local_hodgeTate_homology p n hn A hL i
  exact ⟨(DerivedCategory.homologyFunctor _ (i : ℤ)).mapIso e.symm ≪≫ j⟩

section LocalEtaHelpers

open CochainComplex.DerivedExtensionScalars

private theorem sw339_38_local_eta_transport (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n)
    {X C K : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion X C) (hK : IsLEta t[cycl n] C K)
    {Y : CochainComplex (ModuleCat.{0} Habiro) ℤ}
    (hY : DerivedCategory.Q.obj Y = X) (r : ∀ i, IsSMulRegular (Y.X i) t[cycl n]) :
    Nonempty (DerivedCategory.Q.obj (GO[p,n].obj (decalage t[cycl n] Y r)) ≅ localFibre p n K) := by
  let t := t[cycl n]
  let f := localPoint p n
  let η := decalage t Y r
  have ht := isRegular_of_isTaylorOrCyclotomic (show IsTaylorOrCyclotomic (cycl n) from
    Or.inr ⟨n, hn, rfl⟩)
  have hη : IsLEta t X (DerivedCategory.Q.obj η) :=
    ⟨ht.left, Y, r, ⟨eqToIso hY⟩, ⟨Iso.refl _⟩⟩
  have hred := hC.unit_reduction (show IsTaylorOrCyclotomic (cycl n) from Or.inr ⟨n, hn, rfl⟩)
    (s := 1) le_rfl
  rw [pow_one] at hred
  have hf : f t = 0 := (localPoint_algebraMap p n _).trans (evalLocal_cycl p n)
  obtain ⟨e⟩ := IsLEta.baseChange_iso_of_quotient hη hK hC.unit hred f hf
  obtain ⟨g, hg, he⟩ := sw339_38_localPoint_flat_factor p n hn
  have hcmp : IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} f).comparison.app η) := by
    rw [show f = g.comp (Ideal.Quotient.mk _) from he.symm]
    apply isIso_baseChange_comparison_comp_flat _ g hg
    exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ht η
      (fun i => IsSMulRegular.submodule (decalageCycles t Y i) t (r i))
  exact ⟨(@asIso _ _ _ _ _ hcmp).symm ≪≫ e⟩

private theorem sw339_38_prime_divisor_eq (p : Nat.Primes) {n : ℕ} (hn : n = p.val)
    {c : S} (hc : IsCyclOrQInt n c) : c = cycl n := by
  rcases hc with rfl | rfl
  · rfl
  · rw [hn, cycl_eq_qInt_of_prime]

end LocalEtaHelpers

/-- Paper: Complete Theorem I.3.1.4.1, p. 80, equation (I.3.1.4.4). Consequently the localized
fibre of the décalage `Lη_{[p]_q} C_ℋ(A)` is the de Rham complex of `A_O` over `O`. For a
prime `p` the two allowed scalars `t = Φ_p(q)` and `[p]_q` coincide
(`cycl_eq_qInt_of_prime`). -/
theorem local_hodgeTate_eta (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (A : SmoothZ) {c : S} (hc : IsCyclOrQInt n c)
    {C K : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData A) C) (hK : IsLEta t[c] C K) :
    Nonempty (localFibre p n K ≅ deRhamOver (localCycl p n) A) := by
  obtain rfl := sw339_38_prime_divisor_eq p hn hc
  have hn' : 1 < n := hn ▸ p.property.one_lt
  let t := t[cycl n]
  let r := habiro_nerve_regular A hn' (isCyclOrQInt_cycl n)
  obtain ⟨e⟩ := sw339_38_local_eta_transport p n hn' hC hK rfl r
  obtain ⟨proj, hproj⟩ := StageDecalage.projection t
    (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn', rfl⟩)).left E[A] r
    (localPoint p n) (sw339_38_localPoint_flat_factor p n hn')
  subst n
  obtain ⟨θ, _⟩ := integral_symbols p A
  exact ⟨e.symm ≪≫ asIso (DerivedCategory.Q.map proj) ≪≫ DerivedCategory.Q.mapIso θ.symm⟩

/-- Paper: Complete §I.3.1.5, p. 82, paragraph after the change of envelope. For `a = 1` the
de Rham identification (I.3.1.4.4) after décalage likewise holds for either enlarged
envelope: the map induced on the specialized décalages by the inclusion `Original.extended`
(`NaturalEta.lift`) is a quasi-isomorphism, and the localized fibre of the enlarged décalage is
the de Rham complex. -/
theorem local_hodgeTate_eta_enlarged (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (ν : Enlargement) (A : SmoothZ) {c : S} (hc : IsCyclOrQInt n c)
    {C K : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C) (hK : IsLEta t[c] C K) :
    QuasiIso (GO[p,n].map (NaturalEta.lift t[c] (habiro_nerve_regular A (hn ▸ p.property.one_lt) hc)
      (nerve_regular ν A (hn ▸ p.property.one_lt) hc) ((Original.extended ν).app A))) ∧
    Nonempty (localFibre p n K ≅ deRhamOver (localCycl p n) A) := by
  obtain rfl := sw339_38_prime_divisor_eq p hn hc
  let X := E[A]
  let Y := (totalComplex (enlargedData ν) A).extend upN
  let t := t[cycl n]
  let f := localPoint p n
  have hn' : 1 < n := hn ▸ p.property.one_lt
  let r := habiro_nerve_regular A hn' (isCyclOrQInt_cycl n)
  let s := nerve_regular ν A hn' (isCyclOrQInt_cycl n)
  let u : X ⟶ Y := (Original.extended ν).app A
  let v := NaturalEta.lift t r s u
  have hterm : IsIso (GO[p,n].map u) := sw339_38_localFibre_nerve p 0 n
    (by simpa only [Nat.zero_add, pow_one] using hn) ν A
  have hu : QuasiIso (GO[p,n].map u) := inferInstance
  have hflat := sw339_38_localPoint_flat_factor p n hn'
  have ht := (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn', rfl⟩)).left
  have hv : QuasiIso (GO[p,n].map v) := StageDecalage.eta_reduction t ht r s f hflat u hu
  refine ⟨hv, ?_⟩
  obtain ⟨C₀, hC₀⟩ := exists_isCyclotomicCompletion (derivedTotal habiroData A)
  obtain ⟨K₀, hK₀⟩ := exists_isLEta ht C₀
  obtain ⟨ex⟩ := sw339_38_local_eta_transport p n hn' hC₀ hK₀ rfl r
  obtain ⟨ey⟩ := sw339_38_local_eta_transport p n hn' hC hK rfl s
  obtain ⟨d⟩ := local_hodgeTate_eta p n hn A (isCyclOrQInt_cycl n) hC₀ hK₀
  exact ⟨ey.symm ≪≫ (asIso (DerivedCategory.Q.map (GO[p,n].map v))).symm ≪≫ ex ≪≫ d⟩

end LocalEnlargement

/-! ### Proposition I.3.1.5.2: torsion at a root of order `p^a` for `a ≥ 2` -/

section PrimePowerTorsion

/-- Paper: Complete Proposition I.3.1.5.2, p. 82, equation (I.3.1.5.4). At a root of order
`n = p^a` with `a ≥ 2` there is a split injection of `O`-modules
`O/(π^{p−1}) ↪ H¹(C_ℋ(ℤ[x]) ⊗ᴸ_ℋ O)`, with `O = R_{n,1} = ℤ_(p)[ζ_n]` and `π = ζ_n − 1`.

The statement records only the split injection. The printed proof takes `1 ↦ [u_{01}]` for
`u_{01} = (X_1^p − X_0^p)/[p]_q` and constructs a retraction; that `f 1` is this class is not
pinned here. The cochain identities (I.3.1.5.5) for `u_{01}` on the line, as fraction identities,
are `Masullo.ADII.Hab.line_cocycle` (at `m = p`); the valuation `v_π([p]_{ζ_n}) = p − 1` used for
the target is `qInt_associated_unif_pow`. -/
theorem prime_power_torsion (p : Nat.Primes) (b n : ℕ) [NeZero n] (hn : n = p.val ^ (b + 2))
    {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData lineZ) C) :
    let O := localCycl p n
    let I := Ideal.span {localUnif p n ^ (p.val - 1)}
    let H := (DerivedCategory.homologyFunctor (ModuleCat.{0} O) 1).obj (localFibre p n C)
    ∃ (f : (O ⧸ I) →ₗ[O] H) (r : H →ₗ[O] (O ⧸ I)),
      Function.Injective f ∧ r ∘ₗ f = LinearMap.id := by
  intro O I H
  -- The statement only asks for a split injection. Use the Taylor comparison
  -- and the degree p−1 Jackson coefficient to construct it.
  let f := localPoint p n
  have hp := p.property.one_lt
  have hζ : IsPrimitiveRoot (localZeta p n) (p.val ^ (b + 2)) := by
    rw [← hn]
    exact localZeta_isPrimitiveRoot p n
  have hv := Torsion.valuation p b _ hζ (evalLocal p n) (evalLocal_X p n)
  have hh : f t[h] = localUnif p n := by
    dsimp only [f]
    rw [localPoint_algebraMap, h, map_sub, evalLocal_X, map_one, localUnif_def]
  have hI : I = Ideal.span {f t[qInt (p.val - 1 + 1)]} := by
    dsimp only [f, I]
    rw [Nat.sub_add_cancel (by omega), localPoint_algebraMap, ← cycl_eq_qInt_of_prime p]
    exact Ideal.span_singleton_eq_span_singleton.mpr hv.symm
  exact Torsion.split f I (p.val - 1) (by omega) (by rw [hh]) hI lineZ (RingEquiv.refl _) hC

/-- Paper: Complete Proposition I.3.1.5.2, p. 82, last sentence. The same split injection for
either of the enlarged envelopes, by the change of envelope (`localStage_completion`). -/
theorem prime_power_torsion_enlarged (p : Nat.Primes) (b n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 2)) (ν : Enlargement)
    {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal (enlargedData ν) lineZ) C) :
    let O := localCycl p n
    let I := Ideal.span {localUnif p n ^ (p.val - 1)}
    let H := (DerivedCategory.homologyFunctor (ModuleCat.{0} O) 1).obj (localFibre p n C)
    ∃ (f : (O ⧸ I) →ₗ[O] H) (r : H →ₗ[O] (O ⧸ I)),
      Function.Injective f ∧ r ∘ₗ f = LinearMap.id := by
  intro O I H
  obtain ⟨L, hL⟩ := exists_isCyclotomicCompletion (derivedTotal habiroData lineZ)
  obtain ⟨f, r, hf, hr⟩ := prime_power_torsion p b n hn hL
  obtain ⟨e⟩ := sw339_38_localFibre_transport p (b + 1) n (by simpa only [Nat.add_assoc] using hn)
    ν lineZ hL hC
  let eH := ((DerivedCategory.homologyFunctor (ModuleCat.{0} O) 1).mapIso e).toLinearEquiv
  refine ⟨eH.toLinearMap ∘ₗ f, r ∘ₗ eH.symm.toLinearMap, eH.injective.comp hf, ?_⟩
  apply LinearMap.ext
  intro x
  change r (eH.symm (eH (f x))) = x
  rw [eH.symm_apply_apply]
  exact DFunLike.congr_fun hr x

section TorsionFreeHelpers

private theorem unif_isLeftRegular (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n) :
    IsLeftRegular (localUnif p n) := by
  have hz := localZeta_isPrimitiveRoot p n
  have hne : localUnif p n ≠ 0 := by
    intro h
    have h1 : localZeta p n = 1 := sub_eq_zero.mp h
    have h2 := hz.eq_orderOf
    rw [h1, orderOf_one] at h2
    omega
  exact (isRegular_iff_ne_zero.mpr hne).left

private theorem forms_smul_regular (p : Nat.Primes) (n : ℕ) [NeZero n] (k : ℕ)
    {r : localCycl p n} (hr : IsLeftRegular r) :
    IsSMulRegular ((deRhamComplexOver (localCycl p n) lineZ).X k) r := by
  exact rel345_03_smooth_forms_regular _ lineZ k (isLeftRegular_iff_isRegular.mp hr)

end TorsionFreeHelpers

/-- Paper: Complete §I.3.1.5, p. 83, closing remark. Even after localizing at `p` one cannot
replace `p` by `p^a` in Theorem I.3.1.4.1: the module of relative one-forms of the affine
line over `O` is `π`-torsion-free for `n = p^a`, `a ≥ 2`, while `H¹` of the fibre at `ζ_{p^a}`
is not. The printed range `a ≥ 2` is necessary: at `n = 1` one has `π = 0` and the module of
one-forms is nonzero. -/
theorem lineZ_oneForms_torsionFree (p : Nat.Primes) (b n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 2)) :
    IsSMulRegular ((deRhamComplexOver (localCycl p n) lineZ).X 1) (localUnif p n) :=
  forms_smul_regular p n 1 (unif_isLeftRegular p n (hn ▸ Nat.one_lt_pow (by omega)
    p.property.one_lt))

end PrimePowerTorsion

end Masullo.ADII.Hab.PrimePower
