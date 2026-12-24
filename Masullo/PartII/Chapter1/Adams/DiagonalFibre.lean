module

public import Masullo.PartII.Chapter1.Factorial.ToricFiltration
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Masullo.PartII.Chapter1.Adams.DiagonalFibre_Imports

/-! Complete, Part II, Chapter 1.

ADIV v1, §3.1. The polynomial diagonal and the two precision indices. -/

public section
noncomputable section
namespace Masullo.ADIV

open AlgebraicGeometry CategoryTheory Crystalline
open scoped TensorProduct AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
local notation "A₀" => A ⧸ G.I
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The coefficient homomorphism on an open of X. -/
@[expose] def openScalars (f : X ⟶ Spec (CommRingCat.of A₀)) (U : X.Opens) :
    A₀ →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

/-- Paper: Complete Definition II.1.6.1.1, p. 155. An affine open and a finite generating subset of its
sections. Surjectivity of evaluation expresses generation over the special fibre. -/
structure DiagonalChart (f : X ⟶ Spec (CommRingCat.of A₀)) where
  U : X.Opens
  affine : IsAffineOpen U
  V : Finset Γ(X, U)
  generates : Function.Surjective
    (MvPolynomial.eval₂Hom (openScalars f U) (Subtype.val : V → Γ(X, U)))

/-- Paper: Complete Definition II.1.6.1.1, p. 155. Every affine open of a smooth scheme over the
normalized special fibre admits a finite generating subset. -/
theorem diagonalChart_exists (_N : Normalization G) [Smooth f] (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ C : DiagonalChart f, C.U = U := by
  have h : (openScalars f U).FiniteType :=
    (f.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (.of_surjective _ (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.surjective)
  let := (openScalars f U).toAlgebra
  let : Algebra.FiniteType A₀ Γ(X, U) := h
  obtain ⟨V, hV⟩ := (Algebra.FiniteType.out (R := A₀) (A := Γ(X, U)))
  refine ⟨⟨U, hU, V, ?_⟩, rfl⟩
  have htop : (MvPolynomial.aeval (R := A₀) (Subtype.val : V → Γ(X, U))).range = ⊤ := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Subtype.range_coe_subtype,
      Finset.setOfPred_mem, hV]
  exact (AlgHom.range_eq_top _).mp htop

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The affine open and the finite set of sections determine the chart. -/
theorem DiagonalChart.eq_iff (C D : DiagonalChart f) :
    C = D ↔ C.U = D.U ∧ HEq C.V D.V := by
  constructor
  · rintro rfl
    exact ⟨rfl, HEq.rfl⟩
  · cases C
    cases D
    rintro ⟨hU, hV⟩
    cases hU
    cases eq_of_heq hV
    rfl

section

private theorem regular_completion {R : Type*} [CommRing R] {I : Ideal R} {h : R}
    (hI : I = Ideal.span {h}) (hreg : IsLeftRegular h) :
    IsLeftRegular (algebraMap R (AdicCompletion I R) h) := by
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro x hx
  apply AdicCompletion.ext_evalₐ
  intro n
  let q (k : ℕ) := AdicCompletion.evalₐ I k
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (q (n + 1) x)
  have hxy : Ideal.Quotient.mk (I ^ (n + 1)) (h * y) = 0 := by
    have hx' : AdicCompletion.of I R h * x = 0 := hx
    rw [map_mul, hy, ← AdicCompletion.evalₐ_of I (n + 1) h, ← map_mul, hx', map_zero]
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hxy
  rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨z, hz⟩ := hmem
  have hz' : y = h ^ n * z := by
    apply hreg
    show h * y = h * (h ^ n * z)
    rw [hz, pow_succ', mul_assoc]
  have hy' : y ∈ I ^ n := by
    rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨z, hz'⟩
  have hq : q n x = Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) (q (n+1) x) :=
    (AdicCompletion.factor_evalₐTC (Nat.le_succ n) x).symm
  rw [hq, ← hy, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hy', map_zero]

end

section

open CategoryTheory.Limits MonoidalCategory Stacks.Tor

private theorem tor_vanish_of_regular_quotient {R : Type u} [CommRing R]
    (I : Ideal R) (h : R) (hI : I = Ideal.span {h}) (hreg : IsLeftRegular h)
    (M : ModuleCat.{u} R) (hM : IsSMulRegular M h) (n : ℕ) (hn : 0 < n) :
    IsZero (((Tor (ModuleCat.{u} R) n).obj (ModuleCat.of R (R ⧸ I))).obj M) := by
  let U := ModuleCat.of R R
  let Q := ModuleCat.of R (R ⧸ I)
  let f : U ⟶ U := ModuleCat.ofHom (LinearMap.mulLeft R h)
  let q : U ⟶ Q := ModuleCat.ofHom I.mkQ
  have hfq : f ≫ q = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    show Ideal.Quotient.mk I (h * x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Ideal.mem_span_singleton.mpr ⟨x, rfl⟩)
  let S := ShortComplex.mk f q hfq
  have hS : S.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro x
      show Ideal.Quotient.mk I x = 0 ↔ ∃ y, h * y = x
      rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton]
      exact exists_congr (fun _ => eq_comm)
    · exact hreg
    · exact Submodule.mkQ_surjective I
  have hT : IsZero (((Tor' (ModuleCat.{u} R) n).obj Q).obj M) := by
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        have hten : Mono (f ▷ M) := by
          let e := (TensorProduct.lid R M).toModuleIso
          have he : (f ▷ M) ≫ e.hom = e.hom ≫ ModuleCat.ofHom (h • LinearMap.id) := by
            apply ModuleCat.hom_ext
            apply TensorProduct.ext'
            intro y x
            show TensorProduct.lid R M ((h * y) ⊗ₜ[R] x) = h • TensorProduct.lid R M (y ⊗ₜ[R] x)
            rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, mul_smul]
          have : Mono (ModuleCat.ofHom (h • (LinearMap.id : M →ₗ[R] M))) :=
            (ModuleCat.mono_iff_injective _).mpr hM
          have : Mono ((f ▷ M) ≫ e.hom) := he.symm ▸ inferInstance
          exact mono_of_mono _ e.hom
        let conn := Tor'δFirstZero hS M
        have hmc : Mono conn := mono_Tor'δFirstZero hS M
          (isZero_Tor'_succ_of_projective (ModuleCat.{u} R) U M 0)
        have hzero : conn = 0 := (cancel_mono (f ▷ M)).mp
          (((Tor'_composableArrows_exact_first_zero hS M).toIsComplex.zero 2).trans (by rw [zero_comp]))
        let : Mono (0 : ((Tor' (ModuleCat.{u} R) 1).obj Q).obj M ⟶ U ⊗ M) := hzero ▸ hmc
        exact IsZero.of_mono_zero _ (U ⊗ M)
      | succ k =>
        let conn := Tor'δFirst hS M (k + 1)
        have hex := Tor'_composableArrows_exact_first hS M (k + 1)
        have hprev := isZero_Tor'_succ_of_projective (ModuleCat.{u} R) U M (k + 1)
        have hx := isZero_Tor'_succ_of_projective (ModuleCat.{u} R) U M k
        let hmono : Mono conn := (hex.exact' 1 2 3).mono_g (hprev.eq_zero_of_src _)
        exact (IsZero.iff_id_eq_zero _).mpr (by
          apply (cancel_mono conn).mp
          rw [Category.id_comp, zero_comp]
          exact hx.eq_zero_of_tgt _)
  exact hT.of_iso (((Tor_iso_Tor' R n).app Q).app M)

end

section

open CategoryTheory.Limits MonoidalCategory Stacks.Tor CochainComplex.DerivedExtensionScalars

private theorem discrete_of_tor {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (M : ModuleCat.{u} R)
    (htor : ∀ n : ℕ, 0 < n → IsZero
      (((Tor (ModuleCat.{u} R) n).obj ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S))).obj M)) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} f).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M)) := by
  let ℛ := ModuleCat.restrictScalars.{u} f
  let E := ModuleCat.extendScalars.{u,u,u} f
  let P := projectiveResolution M
  let T := tensorLeft (ℛ.obj (ModuleCat.of S S))
  have eT : E ⋙ ℛ ≅ T := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  let cn := ComplexShape.down ℕ
  have hq : QuasiIso ((T.mapHomologicalComplex cn).map P.π) :=
    RingTheory.TorIndependence.quasiIso_tensor_map_projectiveResolution_of_isZero_Tor _ _ P htor
  have hπn : QuasiIso ((E.mapHomologicalComplex cn).map P.π) := by
    let e := (Functor.mapHomologicalComplexCompIso eT cn)
    apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ ℛ).mp
    exact (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality P.π).symm)).mpr hq
  let emb := ComplexShape.embeddingDownNat
  let cz := ComplexShape.up ℤ
  have hExt : QuasiIso ((E.mapHomologicalComplex cz).map (HomologicalComplex.extendMap P.π emb)) := by
    let e := fun K => HomologicalComplex.mapHomologicalComplexExtendIso E K emb
    apply (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (e _).symm (e _).symm
        (HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality E _ P.π emb).symm)).mpr
    exact (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hπn
  have hQ : QuasiIso ((E.mapHomologicalComplex cz).map P.π') := by
    show QuasiIso ((E.mapHomologicalComplex cz).map (HomologicalComplex.extendMap P.π emb ≫ _))
    rw [Functor.map_comp]
    infer_instance
  let D := totalDerivedExtensionScalars.{u,u,0} f
  let : IsIso (D.comparison.app P.cochainComplex) :=
    D.comparison_isIso_of_projective P.cochainComplex 0
  have hn := D.comparison.naturality P.π'
  have : IsIso ((DerivedCategory.Q ⋙ D.functor).map P.π') := by
    dsimp only [Functor.comp_map]
    infer_instance
  have : IsIso (D.comparison.app P.cochainComplex ≫
      (E.mapHomologicalComplex cz ⋙ DerivedCategory.Q).map P.π') := by
    dsimp only [Functor.comp_map]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      (D.comparison_isIso_of_projective P.cochainComplex 0)
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hQ)
  have : IsIso ((DerivedCategory.Q ⋙ D.functor).map P.π' ≫
      D.comparison.app ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M)) :=
    hn.symm ▸ ‹_›
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ D.functor).map P.π') _

end

section

open CategoryTheory.Limits MonoidalCategory Stacks.Tor CochainComplex.DerivedExtensionScalars

private theorem normalized_envelope_discrete {A : Type u} [CommRing A]
    {G : GlobalPrism A} (N : Normalization G) {ι : Type u}
    (L : LambdaAlgebra G (MvPolynomial ι A)) (K : Ideal (MvPolynomial ι A)) :
    let C := N.envelope L K
    letI := ((algebraMap (MvPolynomial ι A) C).comp (algebraMap A (MvPolynomial ι A))).toAlgebra
    Toric.reductionDiscrete G (CommAlgCat.of A C) := by
  dsimp only
  let P := MvPolynomial ι A
  let S := Localization (N.allDenoms P)
  let F := N.fractions L K
  let J := N.fractionIdeal L K
  let E := AdicCompletion J F
  let alg := ((algebraMap P E).comp (algebraMap A P)).toAlgebra
  let M := @ModuleCat.of A _ E _ alg.toModule
  apply discrete_of_tor (Ideal.Quotient.mk G.I) M
  intro n hn
  let Q := ModuleCat.of A (A ⧸ G.I)
  have hQ : (ModuleCat.restrictScalars (Ideal.Quotient.mk G.I)).obj
      (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)) = Q := rfl
  rw [hQ]
  rcases N.principal with hi | ⟨h, hh, hi⟩
  · let e := (Ideal.quotientEquivAlgOfEq A hi).trans (AlgEquiv.quotientBot A A)
    let j := e.toLinearEquiv.toModuleIso
    cases n with
    | zero => omega
    | succ n =>
      let c := ((torFlip_iso_Tor' A (n + 1)).app M).app (ModuleCat.of A (A ⧸ G.I))
      have hz := isZero_Tor'_succ_obj_of_flat M (ModuleCat.of A A) n
      exact hz.of_iso (c ≪≫ ((Tor' (ModuleCat.{u} A) (n + 1)).obj M).mapIso j)
  · let : Module.Flat A P := inferInstance
    let : Module.Flat A S := inferInstanceAs (Module.Flat A (Localization (N.allDenoms P)))
    have hh' : IsRegular h := ⟨hh, fun x y he => hh (by simpa only [mul_comm h] using he)⟩
    have hS := Module.Flat.isSMulRegular_of_isRegular (M := S) hh'
    have hF : IsLeftRegular (algebraMap A F h) := by
      intro x y hxy
      apply Subtype.ext
      apply hS
      have hxy' : (algebraMap A S h) * (x : S) = (algebraMap A S h) * (y : S) :=
        congrArg Subtype.val hxy
      simpa only [Algebra.smul_def] using hxy'
    have hJ : J = Ideal.span {algebraMap A F h} := by
      rw [show J = N.fractionIdeal L K from rfl, Normalization.fractionIdeal, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq A P F, hi, Ideal.map_span, Set.image_singleton]
    have hE := regular_completion hJ hF
    have hcomp : (algebraMap F E).comp (algebraMap A F) =
        (algebraMap P E).comp (algebraMap A P) := by
      rw [IsScalarTower.algebraMap_eq A P F, ← RingHom.comp_assoc,
        ← IsScalarTower.algebraMap_eq P F E]
    have hr : @IsSMulRegular A M alg.toSMul h := by
      intro x y hxy
      apply hE
      have he : algebraMap F E (algebraMap A F h) = @algebraMap A E _ _ alg h :=
        RingHom.congr_fun hcomp h
      rw [he]
      have hx := @Algebra.smul_def A E _ _ alg h x
      have hy := @Algebra.smul_def A E _ _ alg h y
      exact hx.symm.trans (hxy.trans hy)
    exact tor_vanish_of_regular_quotient G.I h hi hh M hr n hn

end

namespace DiagonalChart
variable (C : DiagonalChart f) (a : ℕ)
local notation "ι" => Fin (a + 1) × {v // v ∈ C.V}
local notation "P" => MvPolynomial ι A
local notation "P₀" => MvPolynomial ι A₀

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The same section v is substituted at every position. -/
@[expose] def evaluation : P →+* Γ(X, C.U) :=
  MvPolynomial.eval₂Hom ((openScalars f C.U).comp (Ideal.Quotient.mk G.I)) (fun i => i.2.val)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. All equations of the diagonal immersion. -/
@[expose] def kernel : Ideal P := RingHom.ker (C.evaluation a)

section

private theorem normalized_torsion_free {A : Type*} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) : IsAddTorsionFree A := by
  let : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  constructor
  intro n hn x y _ hxy
  apply sub_eq_zero.mp
  have hz : n • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
  have hdetect (z : A) (hz : n • z = 0) : z ∈ G.I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (nsmul_eq_zero_iff_right hn).mp
    rw [← map_nsmul, hz, map_zero]
  rcases N.principal with hI | ⟨t, ht, hI⟩
  · exact Ideal.mem_bot.mp (hI ▸ hdetect _ hz)
  apply N.complete.toIsHausdorff.haus (x - y)
  have hpow (m : ℕ) : x - y ∈ G.I ^ m := by
    induction m with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ m ih =>
      rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ih ⊢
      obtain ⟨w, hw⟩ := ih
      have hw0 : n • w = 0 := by
        apply (ht.pow m).mul_left_eq_zero_iff.mp
        rwa [nsmul_eq_mul, mul_left_comm, ← hw, ← nsmul_eq_mul]
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hI ▸ hdetect _ hw0)
      exact ⟨v, by rw [hw, hv, pow_succ, mul_assoc]⟩
  intro m
  simpa only [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top] using hpow m

private theorem polynomial_torsion_free {B σ : Type*} [CommRing B] [IsAddTorsionFree B] :
    IsAddTorsionFree (MvPolynomial σ B) := by
  constructor
  intro n hn x y _ h
  apply MvPolynomial.ext
  intro d
  apply eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
  show n • MvPolynomial.coeffAddMonoidHom d x = n • MvPolynomial.coeffAddMonoidHom d y
  simpa only [map_nsmul] using congrArg (MvPolynomial.coeffAddMonoidHom d) h

end

section

open TauCeti PowerSeries PreLambdaStructure

variable {B : Type*} [CommRing B] {σ : Type*}
local notation "BPoly" => MvPolynomial σ B

private def polynomialTotal (Λ : PreLambdaStructure B) : Multiplicative BPoly →* PowerSeries BPoly where
  toFun x := x.toAdd.coeff.prod fun d b =>
    rescale (MvPolynomial.monomial d 1) (PowerSeries.map MvPolynomial.C (Λ.totalSeries b))
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, AddMonoidAlgebra.coeff_add]
    exact Finsupp.prod_add_index' (fun _ => by simp only [Λ.totalSeries_zero, map_one])
      (fun _ _ _ => by simp only [Λ.totalSeries_add, map_mul])

private theorem polynomialTotal_monomial (Λ : PreLambdaStructure B) (d : σ →₀ ℕ)
    (b : B) (n : ℕ) :
    coeff n (polynomialTotal Λ (Multiplicative.ofAdd (MvPolynomial.monomial d b))) =
      MvPolynomial.monomial d 1 ^ n * MvPolynomial.C (Λ.lambda n b) := by
  simp only [polynomialTotal, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single, Finsupp.prod_single_index,
    Λ.totalSeries_zero, map_one, coeff_rescale, coeff_map, coeff_totalSeries]

private theorem polynomialTotal_constant (Λ : PreLambdaStructure B) (x : BPoly) :
    constantCoeff (polynomialTotal Λ (Multiplicative.ofAdd x)) = 1 := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [ofAdd_zero, map_one, map_one]
  | add a b ha hb => rw [ofAdd_add, map_mul, map_mul, ha, hb, mul_one]
  | single d b =>
    rw [MvPolynomial.single_eq_monomial, ← coeff_zero_eq_constantCoeff_apply,
      polynomialTotal_monomial, pow_zero, Λ.lambda_zero, map_one, mul_one]

private theorem polynomialTotal_linear (Λ : PreLambdaStructure B) (x : BPoly) :
    coeff 1 (polynomialTotal Λ (Multiplicative.ofAdd x)) = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [ofAdd_zero, map_one, coeff_one]; exact ite_eq_right (by decide)
  | add a b ha hb =>
    simp only [ofAdd_add, map_mul, coeff_one_mul, ha, hb, polynomialTotal_constant,
      mul_one]
  | single d b =>
    rw [MvPolynomial.single_eq_monomial, polynomialTotal_monomial, pow_one, Λ.lambda_one,
      mul_comm, MvPolynomial.C_mul_monomial, mul_one]

private def polynomialPreLambda (Λ : PreLambdaStructure B) : PreLambdaStructure BPoly :=
  ofTotalHom (polynomialTotal Λ)
    (fun x => by simpa only [ofAdd_toAdd] using polynomialTotal_constant Λ x.toAdd)
    (fun x => by simpa only [ofAdd_toAdd] using polynomialTotal_linear Λ x.toAdd)

private theorem polynomialLambda_monomial (Λ : PreLambdaStructure B) (d : σ →₀ ℕ)
    (b : B) (n : ℕ) :
    (polynomialPreLambda Λ).lambda n (MvPolynomial.monomial d b) =
      MvPolynomial.monomial d 1 ^ n * MvPolynomial.C (Λ.lambda n b) := by
  rw [polynomialPreLambda, ofTotalHom_lambda, polynomialTotal_monomial]

private theorem polynomialAdams_monomial (Λ : PreLambdaStructure B) (d : σ →₀ ℕ)
    (b : B) (n : ℕ) :
    (polynomialPreLambda Λ).adams n (MvPolynomial.monomial d b) =
      MvPolynomial.monomial d 1 ^ n * MvPolynomial.C (Λ.adams n b) := by
  let L : PreLambdaStructure BPoly := polynomialPreLambda Λ
  let x : BPoly := MvPolynomial.monomial d b
  let m : BPoly := MvPolynomial.monomial d 1
  let c : B →+* BPoly := MvPolynomial.C
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn (i) : L.lambda i x = m ^ i * MvPolynomial.C (Λ.lambda i b) :=
      polynomialLambda_monomial Λ d b i
    show L.adams n x = m ^ n * c (Λ.adams n b)
    rw [L.adams_eq_sum, Λ.adams_eq_sum, map_add, mul_add, map_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      have hprev : L.adams (n - i) x = m ^ (n - i) * c (Λ.adams (n - i) b) :=
        ih (n - i) (by omega)
      have hpow : m ^ n = m ^ i * m ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hi₂.le]
      simp only [hn, hprev, map_mul, map_pow, map_neg, map_one, hpow]
      ring
    · simp only [hn, map_mul, map_pow, map_neg, map_one, map_natCast]
      ring

private def polynomialAdams (Λ : PreLambdaStructure B) (hΛ : Λ.IsSpecial)
    (n : ℕ) (hn : n ≠ 0) : BPoly →+* BPoly :=
  (MvPolynomial.expand n).toRingHom.comp (MvPolynomial.map (hΛ.adamsRingHom hn))

private theorem polynomialAdams_C (Λ : PreLambdaStructure B) (hΛ : Λ.IsSpecial)
    (n : ℕ) (hn : n ≠ 0) (b : B) :
    polynomialAdams (σ := σ) Λ hΛ n hn (MvPolynomial.C b) = MvPolynomial.C (Λ.adams n b) := by
  simp only [polynomialAdams, RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, MvPolynomial.expand_C, hΛ.coe_adamsRingHom]

private theorem polynomialAdams_X (Λ : PreLambdaStructure B) (hΛ : Λ.IsSpecial)
    (n : ℕ) (hn : n ≠ 0) (i : σ) :
    polynomialAdams Λ hΛ n hn (MvPolynomial.X i) = MvPolynomial.X i ^ n := by
  simp only [polynomialAdams, RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, MvPolynomial.expand_X]

private theorem polynomialAdams_eq (Λ : PreLambdaStructure B) (hΛ : Λ.IsSpecial)
    (n : ℕ) (hn : n ≠ 0) (x : BPoly) :
    (polynomialPreLambda Λ).adams n x = polynomialAdams Λ hΛ n hn x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single d b =>
    rw [MvPolynomial.single_eq_monomial, polynomialAdams_monomial, polynomialAdams,
      RingHom.comp_apply, MvPolynomial.map_monomial, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.expand_monomial, hΛ.coe_adamsRingHom,
      MvPolynomial.monomial_pow, one_pow, mul_comm, MvPolynomial.C_mul_monomial, mul_one]

private theorem polynomialAdams_comp (Λ : PreLambdaStructure B) (hΛ : Λ.IsSpecial)
    (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) :
    (polynomialAdams (σ := σ) Λ hΛ n hn).comp (polynomialAdams Λ hΛ m hm) =
      polynomialAdams Λ hΛ (n * m) (mul_ne_zero hn hm) := by
  apply MvPolynomial.ringHom_ext
  · intro b
    simp only [RingHom.comp_apply, polynomialAdams_C, hΛ.adams_adams]
  · intro i
    simp only [RingHom.comp_apply, polynomialAdams_X, map_pow, ← pow_mul]

end

section

open TauCeti MvPolynomial PreLambdaStructure
-- The Newton-coordinate argument from ADII §2 (Sec2a) works over every
-- additively torsion-free ring.
private theorem adamsPolynomial_coordinates {A : Type*} [CommRing A] [IsAddTorsionFree A]
    {a b : ℕ → A}
    (h : ∀ n, n ≠ 0 → aeval a (lambdaAdamsPoly n) = aeval b (lambdaAdamsPoly n)) :
    a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hn := h (k + 1) (Nat.succ_ne_zero k)
    rw [lambdaAdamsPoly_eq_sum, map_add, map_add, map_sum, map_sum] at hn
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, aeval_X,
      Nat.add_sub_cancel] at hn
    have hs : ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * a (i - 1) * aeval a (lambdaAdamsPoly (k + 1 - i)) =
        ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * b (i - 1) * aeval b (lambdaAdamsPoly (k + 1 - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      rw [ih (i - 1) (by omega), h (k + 1 - i) (by omega)]
    rw [hs, add_right_inj, mul_assoc, mul_assoc] at hn
    have hunit : IsUnit ((-1 : A) ^ (k + 1 + 1)) := isUnit_one.neg.pow _
    exact eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero k) (AddCommute.all _ _)
      (by simpa only [nsmul_eq_mul] using hunit.mul_left_cancel hn)

private theorem iterationPolynomial_zero_order (j : ℕ) :
    lambdaIterationPoly (j + 1) 0 = if j = 0 then 1 else 0 := by
  symm
  apply eq_lambdaIterationPoly
  intro B _ s
  rw [Multiset.powersetCard_zero_left, Multiset.map_singleton, Multiset.prod_zero]
  cases j with
  | zero => simp only [ite_true, map_one, Nat.zero_add, Multiset.esymm_one, Multiset.sum_singleton]
  | succ j =>
    have hp : ({(1 : B)} : Multiset B).powersetCard (j + 1 + 1) = 0 :=
      Multiset.powersetCard_eq_empty _ (by simp only [Multiset.card_singleton]; omega)
    simp only [Nat.succ_ne_zero, ite_false, map_zero, Multiset.esymm, hp,
      Multiset.map_zero, Multiset.sum_zero]

-- Compare the universal λ-identities through their Adams polynomials.
private theorem special_of_adams {A : Type*} [CommRing A] [IsAddTorsionFree A]
    (L : PreLambdaStructure A) (hline : L.IsLine 1) (ψ : ℕ → A →+* A)
    (hψ : ∀ n, n ≠ 0 → ∀ x, L.adams n x = ψ n x)
    (hcomp : ∀ n m, n ≠ 0 → m ≠ 0 → ∀ x, ψ n (ψ m x) = ψ (n * m) x) :
    L.IsSpecial where
  isLine_one := hline
  lambda_mul n x y := by
    cases n with
    | zero => simp only [L.lambda_zero, lambdaProductPoly_zero, map_one]
    | succ n =>
      apply congrFun (adamsPolynomial_coordinates ?_) n
      intro k hk
      rw [← L.adams_eq_aeval_lambdaAdamsPoly, ← comp_aeval_apply,
        aeval_lambdaProductPoly_lambdaAdamsPoly]
      simp only [map_mul, aeval_rename,
        Sum.elim_comp_inl, Sum.elim_comp_inr, ← L.adams_eq_aeval_lambdaAdamsPoly, hψ k hk, map_mul]
  lambda_lambda n m x := by
    cases n with
    | zero => simp only [L.lambda_zero, lambdaIterationPoly_zero_left, map_one]
    | succ n =>
      cases m with
      | zero =>
        rw [L.lambda_zero, iterationPolynomial_zero_order]
        cases n with
        | zero => simp only [ite_true, map_one, L.lambda_one]
        | succ n => simpa only [Nat.succ_ne_zero, ite_false, map_zero] using
            hline.lambda_eq_zero (n := n + 1 + 1) (by omega)
      | succ m =>
        let a : ℕ → A := fun r => L.lambda (r + 1) x
        have ha (k) (hk : k ≠ 0) :
            (fun r => aeval (fun i => aeval a (lambdaIterationPoly (i + 1) (r + 1)))
              (lambdaAdamsPoly k)) = fun r => ψ k (a r) := by
          apply adamsPolynomial_coordinates
          intro l hl
          calc
            _ = aeval a (aeval (fun r => aeval
                  (fun i => lambdaIterationPoly (i + 1) (r + 1)) (lambdaAdamsPoly k))
                    (lambdaAdamsPoly l)) := by simp only [comp_aeval_apply]
            _ = ψ (k * l) x := by
              rw [aeval_aeval_lambdaIterationPoly_lambdaAdamsPoly,
                ← L.adams_eq_aeval_lambdaAdamsPoly, hψ _ (mul_ne_zero hk hl)]
            _ = _ := by
              rw [← hcomp k l hk hl, ← hψ l hl, L.adams_eq_aeval_lambdaAdamsPoly]
              exact comp_aeval_apply a (ψ k).toIntAlgHom _
        apply congrFun (adamsPolynomial_coordinates ?_) n
        intro k hk
        rw [← L.adams_eq_aeval_lambdaAdamsPoly, hψ k hk]
        exact (congrFun (ha k hk) m).symm


private theorem polynomial_special {B σ : Type*} [CommRing B] [IsAddTorsionFree (MvPolynomial σ B)]
    (Λ : PreLambdaStructure B) (hΛ : Λ.IsSpecial) :
    (polynomialPreLambda (σ := σ) Λ).IsSpecial := by
  classical
  let ψ (n : ℕ) : MvPolynomial σ B →+* MvPolynomial σ B :=
    if hn : n = 0 then RingHom.id _ else polynomialAdams Λ hΛ n hn
  refine special_of_adams _ ?_ ψ ?_ ?_
  · apply (isLine_iff _).mpr
    intro n hn
    rw [MvPolynomial.one_def, polynomialLambda_monomial, hΛ.isLine_one.lambda_eq_zero hn,
      map_zero, mul_zero]
  · intro n hn x
    simpa only [ψ, dite_eq_right hn] using polynomialAdams_eq Λ hΛ n hn x
  · intro n m hn hm x
    simp only [ψ, dite_eq_right hn, dite_eq_right hm, dite_eq_right (mul_ne_zero hn hm)]
    exact RingHom.congr_fun (polynomialAdams_comp Λ hΛ n m hn hm) x

end

section

open TauCeti PreLambdaStructure

private theorem polynomial_lambda_existsUnique {A σ : Type*} [CommRing A]
    [IsAddTorsionFree (MvPolynomial σ A)] (G : GlobalPrism A) :
    ∃! L : LambdaAlgebra G (MvPolynomial σ A), ∀ (n : ℕ+) (i : σ),
      L.lambda.adams n.val (MvPolynomial.X i) = MvPolynomial.X i ^ n.val := by
  let L : LambdaAlgebra G (MvPolynomial σ A) :=
    { lambda := polynomialPreLambda G.lambda
      special := polynomial_special G.lambda G.special
      map_lambda := fun n b => by
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_apply, polynomialLambda_monomial]
        simp only [← MvPolynomial.one_def, one_pow, one_mul] }
  have hL (n : ℕ+) (i : σ) :
      L.lambda.adams n.val (MvPolynomial.X i) = MvPolynomial.X i ^ n.val :=
    (polynomialAdams_eq G.lambda G.special n.val n.ne_zero _).trans
      (polynomialAdams_X G.lambda G.special n.val n.ne_zero i)
  refine ⟨L, hL, fun M hM => (LambdaAlgebra.eq_iff _ M L).mpr ?_⟩
  let baseMap (Q : LambdaAlgebra G (MvPolynomial σ A)) :
      PreLambdaHom G.lambda Q.lambda :=
    { toRingHom := algebraMap A (MvPolynomial σ A)
      map_lambda' := fun n b => (Q.map_lambda n b).symm }
  have heq (n : ℕ) (hn : n ≠ 0) : M.special.adamsRingHom hn = L.special.adamsRingHom hn := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [← MvPolynomial.algebraMap_eq, M.special.coe_adamsRingHom, L.special.coe_adamsRingHom]
      exact ((baseMap M).map_adams n b).symm.trans ((baseMap L).map_adams n b)
    · intro i
      let p : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
      rw [M.special.coe_adamsRingHom, L.special.coe_adamsRingHom]
      exact (hM p i).trans (hL p i).symm
  apply PreLambdaStructure.ext
  funext n x
  cases n with
  | zero => rw [M.lambda.lambda_zero, L.lambda.lambda_zero]
  | succ n =>
    apply congrFun (adamsPolynomial_coordinates ?_) n
    intro k hk
    rw [← M.lambda.adams_eq_aeval_lambdaAdamsPoly, ← L.lambda.adams_eq_aeval_lambdaAdamsPoly]
    simpa only [M.special.coe_adamsRingHom, L.special.coe_adamsRingHom] using
      RingHom.congr_fun (heq k hk) x

end

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The polynomial λ-structure over the normalized base
is determined by the positive Adams powers of the coordinates, also for an empty list. -/
theorem lambda_exists (_N : Normalization G) :
    ∃! L : LambdaAlgebra G P, ∀ (n : ℕ+) (i : ι),
      L.lambda.adams n.val (MvPolynomial.X i) = MvPolynomial.X i ^ n.val := by
  let : IsAddTorsionFree A := normalized_torsion_free _N
  let : IsAddTorsionFree P := polynomial_torsion_free
  exact polynomial_lambda_existsUnique G

variable (N : Normalization G)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. Exterior powers on the presenting polynomial ring. -/
@[expose] def polynomialLambda : LambdaAlgebra G P := (C.lambda_exists a N).exists.choose

/-- Paper: Complete Definition II.1.6.1.1, p. 155. If a chart has a single global list as in
2.1.1(iii), its evaluation is an AdamsPresentation with that list. The definition
of the envelope below also applies when such lists exist only locally. -/
theorem adamsPresentation_of_list [Smooth f] (xs : List P)
    (hK : C.kernel a = G.I.map (algebraMap A P) ⊔ Ideal.span {x | x ∈ xs})
    (hreg : FibreRegular P G xs) :
    letI := ((openScalars f C.U).comp (Ideal.Quotient.mk G.I)).toAlgebra
    ∃ U : AdamsPresentation (C.polynomialLambda a N) Γ(X, C.U),
      U.ε.toRingHom = C.evaluation a ∧ U.equations = xs := by
  classical
  let c := (openScalars f C.U).comp (Ideal.Quotient.mk G.I)
  let := c.toAlgebra
  let ε : P →ₐ[A] Γ(X, C.U) := MvPolynomial.aeval fun i : ι => i.2.val
  refine ⟨{ flat := inferInstance
            finiteType := inferInstance
            ε := ε
            onto := ?_
            equations := xs
            kernel := hK
            regular := hreg }, rfl, rfl⟩
  intro y
  obtain ⟨z, hz⟩ := C.generates y
  obtain ⟨w, rfl⟩ := MvPolynomial.map_surjective (σ := C.V) (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective z
  refine ⟨MvPolynomial.rename (fun v : C.V => (0, v)) w, ?_⟩
  show MvPolynomial.eval₂Hom c (fun i : ι => i.2.val) _ = _
  rw [MvPolynomial.eval₂Hom_rename]
  exact (MvPolynomial.eval₂Hom_map_hom (Ideal.Quotient.mk G.I)
    (Subtype.val : C.V → Γ(X, C.U)) (openScalars f C.U) w).symm.trans hz

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The I-adically completed actual fraction algebra,
with the A-algebra structure induced by its polynomial presentation. -/
@[expose] def envelope : CommAlgCat.{u} A :=
  let E := N.envelope (C.polynomialLambda a N) (C.kernel a)
  letI := ((algebraMap P E).comp (algebraMap A P)).toAlgebra
  CommAlgCat.of A E

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The polynomial structure map of the ADIV envelope. -/
@[expose] def polynomialMap : P →+* C.envelope a N :=
  algebraMap P (N.envelope (C.polynomialLambda a N) (C.kernel a))

local notation "E" => C.envelope a N
local notation "jet" r => ℚ ⊗[ℤ] (P ⧸ (C.kernel a) ^ (r : ℕ))

/-- Paper: Complete Definition II.1.6.1.1, p. 155. Integral polynomial representatives in the rational jet ring. -/
@[expose] def polynomialJet (r : ℕ+) : P →+* jet r :=
  Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk _)

section

private theorem completion_hom_ext {B D : Type*} [CommRing B] [CommRing D]
    {J : Ideal B} (hJ : J.FG) (n : ℕ) {f g : AdicCompletion J B →+* D}
    (hf : (J ^ n).map (algebraMap B (AdicCompletion J B)) ≤ RingHom.ker f)
    (hg : (J ^ n).map (algebraMap B (AdicCompletion J B)) ≤ RingHom.ker g)
    (h : f.comp (algebraMap B _) = g.comp (algebraMap B _)) : f = g := by
  ext x
  let q := AdicCompletion.evalₐ J n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (q x)
  have he : x - algebraMap B (AdicCompletion J B) b ∈ RingHom.ker q.toRingHom := by
    rw [RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr (hb.symm.trans (AdicCompletion.evalₐ_of J n b).symm)
  have hker : RingHom.ker q.toRingHom = (J ^ n).map (algebraMap B (AdicCompletion J B)) :=
    AdicCompletion.ker_evalₐ_eq_map_powTC hJ n
  rw [hker] at he
  have hfx := sub_eq_zero.mp (by simpa only [RingHom.mem_ker, map_sub] using hf he)
  have hgx := sub_eq_zero.mp (by simpa only [RingHom.mem_ker, map_sub] using hg he)
  exact hfx.trans ((RingHom.congr_fun h b).trans hgx.symm)

private theorem fraction_hom_ext {B D : Type*} [CommRing B] [CommRing D]
    {S : Submonoid B} {F : Subalgebra B (Localization S)} {f g : F →+* D}
    (h : f.comp (algebraMap B F) = g.comp (algebraMap B F))
    (hu : ∀ s : S, IsLeftRegular (g (algebraMap B F s.val))) : f = g := by
  ext x
  obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj S (x : Localization S)
  have hx : x * algebraMap B F s.val = algebraMap B F b := Subtype.ext hb
  apply (hu s)
  show g (algebraMap B F s.val) * f x = g (algebraMap B F s.val) * g x
  calc
    _ = f (algebraMap B F s.val) * f x :=
      congrArg (· * f x) (RingHom.congr_fun h s.val).symm
    _ = f (algebraMap B F b) := by rw [mul_comm, ← map_mul, hx]
    _ = g (algebraMap B F b) := RingHom.congr_fun h b
    _ = _ := by rw [mul_comm, ← map_mul, hx]

private theorem jet_kills_base (r : ℕ+) :
    (G.I.map (algebraMap A P)) ^ r.val ≤ RingHom.ker (C.polynomialJet a r) := by
  have h : G.I.map (algebraMap A P) ≤ C.kernel a := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, kernel, RingHom.mem_ker, evaluation, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
      map_zero]
  intro x hx
  rw [RingHom.mem_ker, polynomialJet, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_right_mono h r.val hx), map_zero]

private theorem jet_denoms_are_units (r : ℕ+) (s : N.allDenoms P) :
    IsUnit (C.polynomialJet a r s.val) := by
  let τ := C.polynomialJet a r
  have hint (k : ℤ) (hk : k ≠ 0) : IsUnit (k : jet r) := by
    rw [← map_intCast (algebraMap ℚ (jet r))]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hk)).map _
  have h : N.denoms ≤ (IsUnit.submonoid (jet r)).comap
      (τ.comp (algebraMap A P)).toMonoidHom := by
    rw [Normalization.denoms]
    refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
    · rintro _ ⟨k, hk, rfl⟩
      show IsUnit ((τ.comp (algebraMap A P)) (k : A))
      rw [map_intCast]
      exact hint k (mem_nonZeroDivisors_iff_ne_zero.mp hk)
    · rintro _ ⟨⟨p, j⟩, rfl⟩
      let g := τ.comp (algebraMap A P)
      have he : N.denom p j - (p.val : A) ∈ G.I := by
        rw [Normalization.denom]
        induction j with
        | zero =>
          exact Ideal.Quotient.eq.mp ((N.residue p).trans (map_natCast _ _).symm)
        | succ j ih =>
          rw [Function.iterate_succ_apply', ← map_natCast (G.phi p), ← map_sub]
          exact Ideal.map_le_iff_le_comap.mp (N.adams_I p.val p.property.ne_zero) ih
      have hn : IsNilpotent (g (N.denom p j - (p.val : A))) := by
        refine ⟨r.val, ?_⟩
        rw [← map_pow, RingHom.comp_apply, map_pow]
        exact jet_kills_base C a r (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ he) _)
      have hu : IsUnit (p.val : jet r) := by
        simpa only [Int.cast_natCast] using hint (p.val : ℤ)
          (Int.ofNat_ne_zero.mpr p.property.ne_zero)
      have hunit := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
      rw [map_sub, map_natCast, add_sub_cancel] at hunit
      exact hunit
  obtain ⟨x, hx, he⟩ := s.property
  rw [← he]
  exact h hx

end

section

/-- An integral lift to the fraction algebra extends uniquely to the completion when a finite
power of the ideal vanishes in the target. -/
private theorem integral_completion_lift {B D : Type*} [CommRing B] [CommRing D]
    {S : Submonoid B} (F : Subalgebra B (Localization S)) (I : Ideal B) (hI : I.FG)
    (n : ℕ) (t : B →+* D) (ht : I ^ n ≤ RingHom.ker t)
    (hu : ∀ s : S, IsLeftRegular (t s.val))
    (b : F →+* D) (hl : b.comp (algebraMap B F) = t) :
    let J := I.map (algebraMap B F)
    ∃! τ : AdicCompletion J F →+* D, τ.comp (algebraMap B _) = t := by
  dsimp only
  let J := I.map (algebraMap B F)
  let i : F →+* AdicCompletion J F := algebraMap F _
  let q := AdicCompletion.evalₐ J n
  have hJ : J.FG := hI.map _
  have annihilates (g : F →+* D) (hg : g.comp (algebraMap B F) = t) :
      J ^ n ≤ RingHom.ker g := by
    rw [show J = I.map (algebraMap B F) from rfl, ← Ideal.map_pow,
      Ideal.map_le_iff_le_comap, RingHom.comap_ker, hg]
    exact ht
  let τ := (Ideal.Quotient.lift _ b (annihilates b hl)).comp q.toRingHom
  have hτ : τ.comp i = b := by
    apply RingHom.ext
    intro x
    let φ := Ideal.Quotient.lift (J ^ n) b (annihilates b hl)
    have hqi : q (i x) = Ideal.Quotient.mk (J ^ n) x := AdicCompletion.evalₐ_of J n x
    exact (congrArg φ hqi).trans (Ideal.Quotient.lift_mk _ _ _)
  have hi : i.comp (algebraMap B F) = algebraMap B (AdicCompletion J F) :=
    (IsScalarTower.algebraMap_eq B F (AdicCompletion J F)).symm
  have hτB : τ.comp (algebraMap B (AdicCompletion J F)) = t := by
    rw [← hi, ← RingHom.comp_assoc, hτ, hl]
  refine ⟨τ, hτB, fun g hg => ?_⟩
  have hgF : (g.comp i).comp (algebraMap B F) = t := by
    rw [RingHom.comp_assoc, hi, hg]
  have hb : g.comp i = b := fraction_hom_ext (hgF.trans hl.symm) fun s =>
    (RingHom.congr_fun hl s.val).symm ▸ hu s
  apply completion_hom_ext hJ n ?_ ?_ (hb.trans hτ.symm)
  · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    exact annihilates _ hgF
  · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    exact annihilates _ (by rw [hτ, hl])

private theorem fraction_completion_lift {B D : Type*} [CommRing B] [CommRing D]
    {S : Submonoid B} (F : Subalgebra B (Localization S)) (I : Ideal B) (hI : I.FG)
    (n : ℕ) (t : B →+* D) (ht : I ^ n ≤ RingHom.ker t)
    (hu : ∀ s : S, IsUnit (t s.val)) :
    let J := I.map (algebraMap B F)
    ∃! τ : AdicCompletion J F →+* D, τ.comp (algebraMap B _) = t := by
  let l : Localization S →+* D := IsLocalization.lift (M := S) hu
  exact integral_completion_lift F I hI n t ht (fun s => (hu s).isRegular.left)
    (l.comp F.val.toRingHom) (RingHom.ext (IsLocalization.lift_eq hu))

end

/-- Paper: Complete Definition II.1.6.1.1, p. 155. Evaluation of actual fractions in the rational jets
extends uniquely over the I-adic completion because the target kills I to order r. -/
theorem jet_exists (r : ℕ+) :
    ∃! τ : E →+* jet r, τ.comp (C.polynomialMap a N) = C.polynomialJet a r := by
  exact fraction_completion_lift (N.fractions (C.polynomialLambda a N) (C.kernel a))
    (G.I.map (algebraMap A P)) (G.locallyPrincipal.fg.map _) r.val
    (C.polynomialJet a r) (jet_kills_base C a r) (jet_denoms_are_units C a N r)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. Evaluation on the rational jet of positive order r. -/
@[expose] def rationalJet (r : ℕ+) : E →+* jet r := (C.jet_exists a N r).exists.choose

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The rational order ideal Mᵣ uses total order along K. -/
@[expose] def orderIdeal (r : ℕ+) : Ideal E := RingHom.ker (C.rationalJet a N r)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. Gᵣ is the product of the extended deformed factorial
ideal and the kernel of the rational jet map. -/
@[expose] def weightedIdeal (r : ℕ+) : Ideal E :=
  (factorialIdeal G r.val).map (algebraMap A E) * C.orderIdeal a N r

section

private theorem factorialIdeal_decreasing : Antitone (factorialIdeal G) := by
  intro m n hmn
  have hmem (k : ℕ) (i : {p : ℕ // p.Prime} × ℕ) :
      i ∈ factorialIndices k ↔
        (i.1.val < k + 1 ∧ i.2 < k) ∧ i.1.val ^ (i.2 + 1) ≤ k := by
    show i ∈ Finset.filter (fun j : {p : ℕ // p.Prime} × ℕ => j.1.val ^ (j.2 + 1) ≤ k)
      ((Finset.subtype Nat.Prime (Finset.range (k + 1))).product (Finset.range k)) ↔ _
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_subtype,
      Finset.mem_range]
  have hidx : factorialIndices m ⊆ factorialIndices n := by
    intro i hi
    obtain ⟨⟨hp, hj⟩, hd⟩ := (hmem m i).mp hi
    exact (hmem n i).mpr ⟨⟨hp.trans_le (Nat.succ_le_succ hmn), hj.trans_le hmn⟩, hd.trans hmn⟩
  rw [factorialIdeal, factorialIdeal]
  refine (Finset.prod_le_prod_of_subset_of_le_one hidx (fun _ _ _ => ?_)).trans ?_
  · rw [Ideal.one_eq_top]
    exact le_top
  · exact Finset.prod_le_prod fun _ _ => Ideal.pow_le_pow_right (Nat.div_le_div_right hmn)

private theorem orderIdeal_decreasing : Antitone (C.orderIdeal a N) := by
  intro r s hrs
  have hpow : C.kernel a ^ s.val ≤ C.kernel a ^ r.val := Ideal.pow_le_pow_right hrs
  let q := Ideal.Quotient.factorₐ ℤ hpow
  let t := Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) q
  have hjet (n : ℕ+) : (C.rationalJet a N n).comp (C.polynomialMap a N) =
      C.polynomialJet a n := (C.jet_exists a N n).exists.choose_spec
  have ht : t.toRingHom.comp (C.rationalJet a N s) = C.rationalJet a N r := by
    apply (C.jet_exists a N r).unique ?_ (hjet r)
    rw [RingHom.comp_assoc, hjet]
    apply RingHom.ext
    intro x
    show t ((C.polynomialJet a s) x) = (C.polynomialJet a r) x
    simp only [polynomialJet, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Algebra.TensorProduct.includeRight_apply,
      t, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, q, Ideal.Quotient.factorₐ_apply_mk]
  intro x hx
  have hzero := RingHom.mem_ker.mp hx
  show C.rationalJet a N r x = 0
  rw [← ht, RingHom.comp_apply, hzero, map_zero]

end

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The weighted rational order ideals decrease with r. -/
theorem weightedIdeal_antitone : Antitone (C.weightedIdeal a N) := by
  intro r s hrs
  exact mul_le_mul' (Ideal.map_mono (factorialIdeal_decreasing (G := G) hrs))
    (orderIdeal_decreasing C a N hrs)

section

private theorem factorialIdeal_generated (n : ℕ) :
    factorialIdeal G n = Ideal.span {N.factorialGenerator n} := by
  have hadams (p : Nat.Primes) (j : ℕ) (x : A) :
      (G.phi p)^[j] x = G.lambda.adams (p.val ^ j) x := by
    induction j with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, TauCeti.PreLambdaStructure.adams_one,
        AddMonoidHom.id_apply]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, GlobalPrism.phi, G.special.coe_adamsRingHom,
        G.special.adams_adams, pow_succ']
  rw [factorialIdeal, Normalization.factorialGenerator, ← Ideal.prod_span_singleton]
  refine Finset.prod_congr rfl fun ⟨p, j⟩ _ => ?_
  rw [← N.generates p, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
  apply congrArg fun x : A => Ideal.span {x ^ (n / p.val ^ (j + 1))}
  rw [Normalization.denom, hadams, G.special.coe_adamsRingHom]

end

/-- Paper: Complete Definition II.1.6.1.1, p. 155. In oriented coordinates the weight is bᵣ. -/
theorem weightedIdeal_generator (r : ℕ+) :
    C.weightedIdeal a N r = Ideal.span {algebraMap A E (N.factorialGenerator r.val)} *
      C.orderIdeal a N r := by
  rw [weightedIdeal, factorialIdeal_generated N, Ideal.map_span, Set.image_singleton]

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The quotient ideal at independent positive precisions. -/
@[expose] def precisionIdeal (m r : ℕ+) : Ideal E :=
  (G.I ^ m.val).map (algebraMap A E) ⊔ C.weightedIdeal a N r

/-- Paper: Complete Definition II.1.6.1.1, p. 155. Both increases in precision shrink the quotient ideal. -/
theorem precisionIdeal_le {m m' r r' : ℕ+} (hm : m ≤ m') (hr : r ≤ r') :
    C.precisionIdeal a N m' r' ≤ C.precisionIdeal a N m r := by
  exact sup_le_sup (Ideal.map_mono (Ideal.pow_le_pow_right hm)) (C.weightedIdeal_antitone a N hr)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The finite coefficient algebra B at a chart. -/
@[expose] def coefficient (m r : ℕ+) : CommAlgCat.{u} A :=
  CommAlgCat.of A (E ⧸ C.precisionIdeal a N m r)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The cofinal diagonal starts at precision (1,1). -/
@[expose] def precisionSystem : Masullo.System E where
  level n := C.precisionIdeal a N n.succPNat n.succPNat
  anti := fun _ _ h => C.precisionIdeal_le a N (Nat.succPNat_mono h) (Nat.succPNat_mono h)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The factorial completion consists of compatible
families of finite residues, using the cofinal diagonal in the two precision indices. -/
@[expose] def completedEnvelope : CommAlgCat.{u} A :=
  let F := C.precisionSystem a N
  letI := (F.of.comp (algebraMap A E)).toAlgebra
  CommAlgCat.of A F.limit

/-- Paper: Complete Definition II.1.6.1.1, p. 155. Projection of a compatible diagonal family
to an arbitrary pair of precisions, via their maximum. -/
@[expose] def project (m r : ℕ+) (x : C.completedEnvelope a N) : C.coefficient a N m r :=
  let n := max m.natPred r.natPred
  let h₁ : m ≤ n.succPNat := (PNat.succPNat_natPred m) ▸ Nat.succPNat_mono (le_max_left _ _)
  let h₂ : r ≤ n.succPNat := (PNat.succPNat_natPred r) ▸ Nat.succPNat_mono (le_max_right _ _)
  Ideal.Quotient.factor (C.precisionIdeal_le a N h₁ h₂) (x.val n)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The diagonal limit represents precisely the
families compatible in the two independent positive indices. -/
theorem completion_families (b : ∀ m r : ℕ+, C.coefficient a N m r)
    (hb : ∀ {m m' r r' : ℕ+} (hm : m ≤ m') (hr : r ≤ r'),
      Ideal.Quotient.factor (C.precisionIdeal_le a N hm hr) (b m' r') = b m r) :
    ∃! x : C.completedEnvelope a N, ∀ m r, C.project a N m r x = b m r := by
  let F := C.precisionSystem a N
  let d (n : ℕ) : E ⧸ F.level n := b n.succPNat n.succPNat
  have hd : d ∈ F.limit := by
    rw [System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    exact hb (Nat.succPNat_mono (Nat.le_succ n)) (Nat.succPNat_mono (Nat.le_succ n))
  let y : F.limit := ⟨d, hd⟩
  refine ⟨y, fun m r => ?_, fun x hx => ?_⟩
  · let n := max m.natPred r.natPred
    have hm : m ≤ n.succPNat := (PNat.succPNat_natPred m) ▸ Nat.succPNat_mono (le_max_left _ _)
    have hr : r ≤ n.succPNat := (PNat.succPNat_natPred r) ▸ Nat.succPNat_mono (le_max_right _ _)
    exact hb hm hr
  · apply Subtype.ext
    funext n
    have h := hx n.succPNat n.succPNat
    have hin : C.project a N n.succPNat n.succPNat x = x.val n := by
      simp only [project, Nat.natPred_succPNat]
      exact F.compat x (le_max_left n n)
    exact hin.symm.trans h

/-- Paper: Complete Definition II.1.6.1.1, p. 155. At consecutive positive diagonal precisions
the transition is surjective. -/
theorem precisionStep_surjective (n : ℕ) :
    Function.Surjective ((C.precisionSystem a N).step n) := by
  exact Ideal.Quotient.factor_surjective ((C.precisionSystem a N).anti (Nat.le_succ n))

section

open CategoryTheory.Limits

variable {A : Type u} [CommRing A] [IsAddTorsionFree A]
local notation "Fgt" => (forget₂ (ModuleCat A) AddCommGrpCat)

private theorem forgetTower_preservesInjectives :
    ((Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{u} A) Ab.{u}).obj Fgt).PreservesInjectiveObjects := by
  let ext := ModuleCat.extendScalars.{0, u, u} (Int.castRingHom A)
  let e := (forget₂ (ModuleCat.{u} ℤ) Ab.{u}).asEquivalence
  let left := e.inverse ⋙ ext
  let : ext.PreservesMonomorphisms := ⟨fun f hf => by
    apply (ModuleCat.mono_iff_injective _).mpr
    let m : Module ℤ A := Module.compHom A (Int.castRingHom A)
    let : HasUniqueDiv A := ⟨fun _ hn _ _ h =>
      eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) h⟩
    have hm : AddCommGroup.toIntModule A = m := Subsingleton.elim _ _
    let : Module.IsTorsionFree ℤ A := Eq.mp (congrArg (fun M : Module ℤ A =>
      @Module.IsTorsionFree ℤ A _ _ M) hm)
      (Module.isTorsionFree_int_iff_hasUniqueDiv.mpr ‹HasUniqueDiv A›)
    let : Module.Flat ℤ A := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp ‹Module.IsTorsionFree ℤ A›)
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := A) f.hom
      ((ModuleCat.mono_iff_injective f).mp hf)⟩
  let : left.PreservesMonomorphisms := inferInstanceAs ((e.inverse ⋙ ext).PreservesMonomorphisms)
  let adj : left ⊣ Fgt := e.symm.toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj.{u, 0, u} (Int.castRingHom A))
  let : ((Functor.whiskeringRight ℕᵒᵖ Ab.{u} (ModuleCat.{u} A)).obj left).PreservesMonomorphisms :=
    ⟨fun η _ => (NatTrans.mono_iff_mono_app _).mpr fun i => by
      have : Mono (η.app i) := (NatTrans.mono_iff_mono_app η).mp inferInstance i
      exact left.map_mono (η.app i)⟩
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (adj.whiskerRight ℕᵒᵖ)

private local instance moduleTowerEnoughInjectives :
    EnoughInjectives (ℕᵒᵈ ⥤ ModuleCat.{u} A) := by
  let : AB5OfSize.{u, u} (ℕᵒᵈ ⥤ ModuleCat.{u} A) := ⟨fun _ _ _ => inferInstance⟩
  let reindex : (ℕᵒᵈ ⥤ ModuleCat.{u} A) ≌ (ℕᵒᵖ ⥤ ModuleCat.{u} A) :=
    (orderDualEquivalence ℕ).congrLeft
  let : HasSeparator (ℕᵒᵈ ⥤ ModuleCat.{u} A) := HasSeparator.of_equivalence reindex.symm
  let : IsGrothendieckAbelian.{u} (ℕᵒᵈ ⥤ ModuleCat.{u} A) := {}
  exact IsGrothendieckAbelian.enoughInjectives.{u}

private local instance moduleTowerLimAdditive :
    (lim : (ℕᵒᵈ ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A).Additive :=
  Functor.additive_of_preserves_binary_products _

private theorem module_lim_acyclic (T : ℕᵒᵈ ⥤ (ModuleCat.{u} A))
    (hT : ∀ {i j} (g : i ⟶ j), Function.Surjective (T.map g)) :
    Stacks.RightDerivedComp.acyclic (lim : (ℕᵒᵈ ⥤ (ModuleCat.{u} A)) ⥤ (ModuleCat.{u} A)) T := by
  let e := orderDualEquivalence ℕ
  let W := (Functor.whiskeringLeft ℕᵒᵖ ℕᵒᵈ (ModuleCat.{u} A)).obj e.inverse
  let U := (Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{u} A) Ab.{u}).obj Fgt
  let G := W ⋙ U
  let L : (ℕᵒᵈ ⥤ (ModuleCat.{u} A)) ⥤ ModuleCat.{u} A := lim
  let LA : (ℕᵒᵖ ⥤ Ab.{u}) ⥤ Ab.{u} := lim
  let : U.PreservesInjectiveObjects := forgetTower_preservesInjectives
  let reindex : (ℕᵒᵈ ⥤ ModuleCat.{u} A) ≌ (ℕᵒᵖ ⥤ ModuleCat.{u} A) := e.congrLeft
  have : W.IsEquivalence := inferInstanceAs (reindex.functor.IsEquivalence)
  have : G.PreservesInjectiveObjects := inferInstanceAs ((W ⋙ U).PreservesInjectiveObjects)
  let k : W ⋙ (lim (J := ℕᵒᵖ) (C := ModuleCat.{u} A)) ≅ L := Functor.Initial.limIso e.inverse
  let α : G ⋙ LA ≅ L ⋙ Fgt :=
    (Functor.associator _ _ _)
      ≪≫ Functor.isoWhiskerLeft W (preservesLimitNatIso Fgt).symm
      ≪≫ (Functor.associator _ _ _).symm
      ≪≫ Functor.isoWhiskerRight k Fgt
  intro n hn
  have hML : ((G.obj T) ⋙ forget Ab.{u}).IsMittagLeffler :=
    Functor.isMittagLeffler_of_surjective _ (fun {_ _} g => hT (e.inverse.map g))
  have ha : IsZero ((LA.rightDerived n).obj (G.obj T)) :=
    Rlim.acyclic_lim_of_isMittagLeffler _ hML n hn
  let β := (Functor.rightDerivedIsoOfNatIso α n).app T
  let comp := (L.rightDerivedCompIso Fgt n).app T
  let pre := G.rightDerivedCompIsoOfPreservesInjectiveObjects LA T n
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (Fgt).map_injective
  exact (ha.of_iso (comp.symm ≪≫ β.symm ≪≫ pre)).eq_of_src _ _

end

section

open CategoryTheory.Limits

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] (F : System R)

private def quotientTower : ℕᵒᵈ ⥤ ModuleCat.{u} A where
  obj i := ModuleCat.of A (R ⧸ F.level (OrderDual.ofDual i))
  map g := ModuleCat.ofHom (Ideal.Quotient.factorₐ A (F.anti (leOfHom g))).toLinearMap
  map_id i := by
    apply ModuleCat.hom_ext
    exact congrArg AlgHom.toLinearMap (Ideal.Quotient.factorₐ_refl (R := A) (F.level _))
  map_comp g h := by
    apply ModuleCat.hom_ext
    exact congrArg AlgHom.toLinearMap (Ideal.Quotient.factorₐ_comp A _ _).symm

private def quotientTowerLimit :
    let := (F.of.comp (algebraMap A R)).toAlgebra
    ModuleCat.of A F.limit ≅ limit (quotientTower (A := A) F) := by
  let := (F.of.comp (algebraMap A R)).toAlgebra
  let T := quotientTower (A := A) F
  let eq : F.limit ≃ₗ[A] ModuleCat.sectionsSubmodule T :=
    { toFun x := ⟨fun i => x.val (OrderDual.ofDual i), fun {_ _} g => F.compat x (leOfHom g)⟩
      invFun x := by
        let p (n : ℕ) : R ⧸ F.level n := x.val (OrderDual.toDual n)
        refine ⟨p, ?_⟩
        rw [System.limit, TauCeti.mem_ringTowerLimit]
        intro n
        exact x.property (homOfLE (X := ℕᵒᵈ) (Nat.le_succ n))
      left_inv x := rfl
      right_inv x := rfl
      map_add' x y := rfl
      map_smul' c x := by
        apply Subtype.ext
        funext i
        have hl := Algebra.smul_def c x
        have hr := Algebra.smul_def c (x.val (OrderDual.ofDual i))
        exact (congrArg (fun z : F.limit => z.val (OrderDual.ofDual i)) hl).trans hr.symm }
  exact eq.toModuleIso ≪≫
    (Shrink.linearEquiv A (α := ModuleCat.sectionsSubmodule T)).symm.toModuleIso ≪≫
    (ModuleCat.HasLimits.limitConeIsLimit T).conePointUniqueUpToIso (limit.isLimit T)

end

section

open CategoryTheory.Limits

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
  [HasInjectiveResolutions B] [HasDerivedCategory D]

private theorem resolution_of_acyclic (F : B ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (T : B) (J : InjectiveResolution T) (hT : Stacks.RightDerivedComp.acyclic F T) :
    Nonempty ((DerivedCategory.singleFunctor D 0).obj (F.obj T) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (J.cocomplex.extend ComplexShape.embeddingUpNat))) := by
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  let φ : F.obj T ⟶ K.X 0 := F.map (J.ι.f 0)
  have hφ : ∀ k : ℕ, (ComplexShape.up ℕ).Rel 0 k → φ ≫ K.d 0 k = 0 := by
    intro k hk
    have he : k = 1 := hk.symm
    subst k
    exact (F.map_comp _ _).symm.trans ((congrArg F.map J.ι_f_zero_comp_complex_d).trans (F.map_zero _ _))
  let η := HomologicalComplex.mkHomFromSingle φ hφ
  have hη : QuasiIso η := by
    rw [quasiIso_iff]
    intro n
    by_cases hn : n = 0
    · subst n
      let S := (HomologicalComplex.single D (ComplexShape.up ℕ) 0).obj (F.obj T)
      have hcycles : HomologicalComplex.cyclesMap η 0 =
          S.iCycles 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 (F.obj T)).hom ≫
            J.toRightDerivedZero' F := by
        apply (cancel_mono (K.iCycles 0)).mp
        have hJ : J.toRightDerivedZero' F ≫ K.iCycles 0 = φ :=
          J.toRightDerivedZero'_comp_iCycles F
        simp only [Category.assoc, HomologicalComplex.cyclesMap_i, η,
          HomologicalComplex.mkHomFromSingle_f, hJ, S]
      have : IsIso (S.iCycles 0) := S.isIso_iCycles 0 1 (by simp)
        (HomologicalComplex.single_obj_d _ _ _ _ _)
      have : IsIso (HomologicalComplex.cyclesMap η 0) := hcycles ▸ inferInstance
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have : IsIso (S.homologyπ 0 ≫ HomologicalComplex.homologyMap η 0) := by
        rw [HomologicalComplex.homologyπ_naturality]
        infer_instance
      exact IsIso.of_isIso_comp_left (S.homologyπ 0) _
    · apply (quasiIsoAt_iff_exactAt η n (HomologicalComplex.exactAt_single_obj _ _ _ _ hn)).mpr
      rw [HomologicalComplex.exactAt_iff_isZero_homology]
      exact (hT n (Nat.pos_of_ne_zero hn)).of_iso (J.isoRightDerivedObj F n).symm
  let e := ComplexShape.embeddingUpNat
  let ψ := HomologicalComplex.extendMap η e
  let : QuasiIso ψ := (HomologicalComplex.quasiIso_extendMap_iff η e).mpr hη
  exact ⟨(DerivedCategory.singleFunctorIsoCompQ D 0).app _ ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.extendSingleIso e _ 0 0 rfl).symm ≪≫
    asIso (DerivedCategory.Q.map ψ) ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.mapHomologicalComplexExtendIso F J.cocomplex e)⟩

end

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The surjective diagonal tower computes the
derived limit of the finite coefficients in degree zero. The arrow formula fixes
the tower for every change of precision. -/
theorem precision_derived_limit :
    let F := C.precisionSystem a N
    ∃ T : ℕᵒᵈ ⥤ ModuleCat.{u} A, ∃ e : ∀ n : ℕᵒᵈ, T.obj n ≅
      ModuleCat.of A (E ⧸ F.level (OrderDual.ofDual n)),
      (∀ {i j : ℕᵒᵈ} (g : i ⟶ j), T.map g ≫ (e j).hom =
        (e i).hom ≫ ModuleCat.ofHom
          (Ideal.Quotient.factorₐ A (F.anti (leOfHom g))).toLinearMap) ∧
      ∃ J : InjectiveResolution T,
        Nonempty ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A (C.completedEnvelope a N)) ≅ DerivedCategory.Q.obj
          (((CategoryTheory.Limits.lim (J := ℕᵒᵈ) (C := ModuleCat.{u} A)).mapHomologicalComplex _).obj
            (J.cocomplex.extend ComplexShape.embeddingUpNat))) := by
  classical
  let F := C.precisionSystem a N
  let T := quotientTower (A := A) F
  refine ⟨T, fun _ => Iso.refl _, ?_, ?_⟩
  · intro i j g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · let : IsAddTorsionFree A := normalized_torsion_free N
    let : EnoughInjectives (ℕᵒᵈ ⥤ ModuleCat.{u} A) := moduleTowerEnoughInjectives
    let : (CategoryTheory.Limits.lim (J := ℕᵒᵈ) (C := ModuleCat.{u} A)).Additive :=
      moduleTowerLimAdditive
    let J := injectiveResolution T
    have hT : ∀ {i j : ℕᵒᵈ} (g : i ⟶ j), Function.Surjective (T.map g) :=
      fun {_ _} g => Ideal.Quotient.factor_surjective (F.anti (leOfHom g))
    obtain ⟨e⟩ := resolution_of_acyclic CategoryTheory.Limits.lim T J (module_lim_acyclic T hT)
    exact ⟨J, ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).mapIso
      (quotientTowerLimit F) ≪≫ e⟩⟩

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The ordinary envelope of K₀ in the reduced polynomial
algebra uses the zero base divided powers. -/
@[expose] def pdEnvelope :=
  let K₀ := RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U) (fun i : ι => i.2.val))
  ordinaryEnvelope (botDPRing A₀) (MvPolynomial.C (σ := ι)) K₀
    ((Ideal.map_bot (f := _)).le.trans bot_le)

local notation "D" => DividedPowerRing.carrier (DividedPowerEnvelope.object (pdEnvelope C a))
local notation "ρP" => RingHom.comp (IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (pdEnvelope C a)))
  (MvPolynomial.map (Ideal.Quotient.mk G.I) : P →+* P₀)

section
open DividedPowers
open scoped nonZeroDivisors

private theorem hom_ext_pd {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] {i : K →+* B}
    {J : Ideal B} {hJ : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hJ) {T : DividedPowerRing.{u}}
    (f g : DPMorphism Q.object.dividedPowers T.dividedPowers)
    (h : f.toRingHom.comp Q.algebraMap.toRingHom = g.toRingHom.comp Q.algebraMap.toRingHom) :
    f = g := by
  apply envelopeHom_ext Q T f g _ h
  apply DPMorphism.ext
  funext x
  change f.toRingHom (Q.structureMap.toRingHom x) = g.toRingHom (Q.structureMap.toRingHom x)
  rw [← Q.algebraMap_comp]
  exact RingHom.congr_fun h (i x)

/-- When the presentation ideal is the unit ideal, its PD envelope inverts all positive integers. -/
private theorem flat_pd_top {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] {i : K →+* B}
    {J : Ideal B} {hJ : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hJ) (h : J = ⊤) :
    Q.algebraMap.toRingHom.Flat := by
  classical
  have hone : (1 : Q.object) ∈ Q.object.ideal := by
    rw [← Q.algebraMap.toRingHom.map_one]
    exact Q.algebraMap.ideal_comp
      (Ideal.mem_map_of_mem Q.algebraMap.toRingHom (h ▸ (Submodule.mem_top : (1 : B) ∈ ⊤)))
  have hfac (n : ℕ) : IsUnit (n.factorial : Q.object) :=
    isUnit_iff_exists_inv.mpr ⟨_, ((Q.object.dividedPowers.factorial_mul_dpow_eq_pow hone).trans (one_pow n))⟩
  let M := (nonZeroDivisors ℤ).map (algebraMap ℤ B)
  let T := Localization M
  let k := algebraMap B T
  let z : ℚ →+* T := IsLocalization.lift (M := nonZeroDivisors ℤ) (g := algebraMap ℤ T) fun s => by
    rw [IsScalarTower.algebraMap_apply ℤ B T]
    exact IsLocalization.map_units (M := M) T ⟨_, ⟨s.val, s.property, rfl⟩⟩
  let := z.toAlgebra
  let Tpd := DividedPowerRing.of T ⊤ (RatAlgebra.dividedPowers ⊤)
  let j := k.comp i
  let base : DPMorphism K.dividedPowers Tpd.dividedPowers := .mk'
    (isDPMorphism_of_isSMulRegular_factorial _ _ (f := j) le_top
      (fun n => (IsUnit.natCast_factorial_of_algebra ℚ n).isRegular.left))
  let t := IdealPair.Hom.ofRingHom (I := J) (J := Tpd.ideal) k le_top
  let v := (Q.homEquiv Tpd base).symm
    ⟨t, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  have hv : v.val.toRingHom.comp Q.algebraMap.toRingHom = k := by
    exact congrArg IdealPair.Hom.toRingHom ((Q.homEquiv_apply Tpd base v).symm.trans
      (congrArg Subtype.val ((Q.homEquiv Tpd base).apply_symm_apply _)))
  let g : T →+* Q.object := IsLocalization.lift (M := M) (g := Q.algebraMap.toRingHom) fun s => by
    obtain ⟨n, hn, he⟩ := s.property
    rw [← he]
    change IsUnit (Q.algebraMap.toRingHom (n : B))
    rw [map_intCast]
    have hpos := Int.natAbs_pos.mpr (nonZeroDivisors.coe_ne_zero ⟨n, hn⟩)
    have hu : IsUnit (n.natAbs : Q.object) := isUnit_of_dvd_unit
      (Nat.cast_dvd_cast (Nat.dvd_factorial hpos le_rfl)) (hfac n.natAbs)
    exact isUnit_of_dvd_unit (map_dvd (algebraMap ℤ Q.object) (Int.associated_natAbs n).dvd)
      (by simpa only [map_natCast] using hu)
  have hg : g.comp k = Q.algebraMap.toRingHom := RingHom.ext (IsLocalization.lift_eq _)
  have h₁ : v.val.toRingHom.comp g = RingHom.id T := by
    apply IsLocalization.ringHom_ext M
    rw [RingHom.comp_assoc, hg, hv, RingHom.id_comp]
  let gd : DPMorphism Tpd.dividedPowers Q.object.dividedPowers := .mk'
    (isDPMorphism_of_isSMulRegular_factorial _ _ (f := g)
      (le_top.trans ((Ideal.eq_top_iff_one _).mpr hone).ge) (fun n => (hfac n).isRegular.left))
  have h₂ : gd.comp v.val = DPMorphism.id _ := by
    apply hom_ext_pd Q
    change g.comp (v.val.toRingHom.comp Q.algebraMap.toRingHom) = Q.algebraMap.toRingHom
    rw [hv, hg]
  have hbij : Function.Bijective g := ⟨Function.LeftInverse.injective (g := v.val.toRingHom) (RingHom.congr_fun h₁),
    Function.RightInverse.surjective (g := v.val.toRingHom) (RingHom.congr_fun (congrArg DPMorphism.toRingHom h₂))⟩
  rw [← hg]
  exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat B T)).comp
    (RingHom.Flat.of_bijective hbij)

end

section

/-- The ordinary PD envelope is flat over the base on a flat-coordinate cover. -/
private theorem flat_pd_coordinates {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] [Algebra K B]
    [Module.Flat K B] {J : Ideal B} {hJ : K.ideal.map (algebraMap K B) ≤ J}
    (Q : DividedPowerEnvelope K (algebraMap K B) J hJ)
    (hc : HasLocalFlatCoordinates (A := K) J) : Q.structureMap.toRingHom.Flat := by
  refine RingHom.OfLocalizationSpanTarget.ofIsLocalization
    RingHom.Flat.ofLocalizationSpanTarget RingHom.Flat.respectsIso Q.structureMap.toRingHom
    (Q.algebraMap.toRingHom '' (flatCoordinateElements (A := K) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top]) ?_
  rintro ⟨_, b, hb, rfl⟩
  let B' := Localization.Away b
  let Q' := dividedPowerEnvelope K (algebraMap K B') (J.map (algebraMap B B'))
    (map_algebraMap_localization_le hJ b)
  let : Algebra Q.object Q'.object := (envelopeMapOfAlgebra le_rfl Q Q').toRingHom.toAlgebra
  refine ⟨Q'.object, inferInstance, inferInstance, isLocalization_away_envelopeMapOfAlgebra b rfl Q Q', ?_⟩
  have he : (algebraMap Q.object Q'.object).comp Q.structureMap.toRingHom = Q'.structureMap.toRingHom :=
    RingHom.ext (envelopeAlgebraMapHom_structureMap Q Q' _ le_rfl)
  rw [he]
  rcases hb with ⟨c, x, hx, hJ'⟩ | hb
  · obtain ⟨hf, hr⟩ := exists_ulift_coordinates x hx
    exact flat_structureMap_of_coordinates (x ∘ ULift.down) hf (by rwa [hr]) Q'
  · have hu := IsLocalization.Away.algebraMap_isUnit b (S := B')
    have ht := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem (algebraMap B B') hb) hu
    rw [← Q'.algebraMap_comp]
    exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K B')).comp (flat_pd_top Q' ht)

end

section

open DividedPowers
open scoped Pointwise

private theorem flat_saturated {B : Type*} [CommRing B] (J : Ideal B)
    (h : ∀ (k : ℕ), k ≠ 0 → ∀ x : B, k • x ∈ J → x ∈ J) :
    Module.Flat ℤ (B ⧸ J) := by
  have : HasUniqueDiv (B ⧸ J) := hasUniqueDiv_iff_isSMulRegular.mpr fun k hk => by
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h k hk x
      (Ideal.Quotient.eq_zero_iff_mem.mp ((map_nsmul (Ideal.Quotient.mk J) k x).trans hz)))
  infer_instance

private theorem saturated_of_flat {B : Type*} [CommRing B] (J : Ideal B)
    (hf : Module.Flat ℤ (B ⧸ J)) (k : ℕ) (hk : k ≠ 0) (x : B) (hx : k • x ∈ J) : x ∈ J := by
  have := Module.isTorsionFree_int_iff_hasUniqueDiv.mp (Module.Flat.isTorsionFree (R := ℤ) (M := B ⧸ J))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (nsmul_eq_zero_iff_right hk).mp
  rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem]
  exact hx

private theorem polynomial_saturated {K : Type*} [CommRing K] [IsAddTorsionFree K] (d n k : ℕ)
    (hk : k ≠ 0) (b : PDPoly K d) (hb : k • b ∈ (PDPoly.gamma K d).pdFiltration n) :
    b ∈ (PDPoly.gamma K d).pdFiltration n := by
  have coeff (y : PDPoly K d) : y ∈ (PDPoly.gamma K d).pdFiltration n ↔
      ∀ a : Fin d →₀ ℕ, a.degree < n → (PDPoly.basis K d).repr y a = 0 := by
    have e := congrArg (fun W : Submodule K (PDPoly K d) => y ∈ W)
      (PDPoly.pdFiltration_eq_span K d n)
    refine (Iff.of_eq e).trans ((PDPoly.basis K d).mem_span_image.trans
      (Finsupp.support_subset_iff.trans ?_))
    simp only [Set.mem_ofPred_eq, not_le]
  apply (coeff b).mpr
  intro a ha
  apply (nsmul_eq_zero_iff_right hk).mp
  simpa only [map_nsmul, Finsupp.smul_apply] using (coeff _).mp hb a ha

private theorem eq_filtration_of_ideal {B : Type*} [CommRing B] [IsAddTorsionFree B]
    {I J : Ideal B} (h : I = J) (γ : DividedPowers I) (δ : DividedPowers J) :
    γ.pdFiltration = δ.pdFiltration := by
  subst J
  congr 1
  apply γ.ext δ
  intro n x hx
  apply eq_of_nsmul_eq_nsmul_of_addCommute (Nat.factorial_ne_zero n) (AddCommute.all _ _)
  simp only [nsmul_eq_mul, factorial_mul_dpow_eq_pow _ hx]

private theorem model_flat {K : DividedPowerRing.{u}} [IsAddTorsionFree K] (hK : K.ideal = ⊥) (d n : ℕ) :
    let Q := polynomialModelEnvelopeX (A := K) (ULift.{u} (Fin d))
    Module.Flat ℤ (Q.object ⧸ Q.object.dividedPowers.pdFiltration n) := by
  let W := ULift.{u} (Fin d)
  let e := setIndexedDividedPowerPolynomialReindexEquiv K (Equiv.ulift : W ≃ Fin d)
  let γ := setIndexedDividedPowerPolynomialDividedPowers K W
  let δ := setIndexedDividedPowerPolynomialDividedPowers K (Fin d)
  have he := (setIndexedDividedPowerPolynomialReindexEquiv_isDPMorphism K
    (Equiv.ulift : W ≃ Fin d)).map_pdFiltration_le n
  have hi := (setIndexedDividedPowerPolynomialReindexEquiv_symm_isDPMorphism K
    (Equiv.ulift : W ≃ Fin d)).map_pdFiltration_le n
  have hJ : dividedPowerPolynomialIdeal K.ideal (Fin d) = PDPoly.augIdeal K d := by
    rw [dividedPowerPolynomialIdeal, hK, Ideal.map_bot, ← Ideal.zero_eq_bot, zero_add]
    refine (positiveIdeal_eq_span_variableMonomials K (Fin d)).trans ?_
    refine Eq.trans ?_ (PDPoly.augIdeal_eq_span K d).symm
    apply congrArg (Ideal.span (α := PDPoly K d))
    ext x
    simp only [Set.mem_ofPred_eq, Nat.pos_iff_ne_zero, PDPoly.dpow_X]
    rfl
  have : IsAddTorsionFree (PDPoly K d) := (PDPoly.basis K d).isAddTorsionFree
  have heq := eq_filtration_of_ideal (B := PDPoly K d) hJ δ (PDPoly.gamma K d)
  apply flat_saturated (γ.pdFiltration n)
  intro k hk x hx
  have hx' : k • e x ∈ δ.pdFiltration n := (map_nsmul e k x) ▸
    Ideal.map_le_iff_le_comap.mp he hx
  have hm : e x ∈ δ.pdFiltration n := by
    have hm (y : PDPoly K d) := congrArg (fun t : ℕ → Ideal (PDPoly K d) => y ∈ t n) heq
    exact (hm _).mpr (polynomial_saturated d n k hk _ ((hm _).mp hx'))
  exact (e.symm_apply_apply x) ▸ Ideal.map_le_iff_le_comap.mp hi hm

private theorem ideal_minimal {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B : Type u} [CommRing B] {i : K →+* B} {J : Ideal B} {hle : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hle) {H : Ideal Q.object}
    (hH : IsSubDPIdeal Q.object.dividedPowers H) (hJ : J.map Q.algebraMap.toRingHom ≤ H) :
    Q.object.ideal ≤ H := by
  classical
  let T := DividedPowerRing.of Q.object H (hH.dividedPowers Q.object.dividedPowers)
  let base : DPMorphism K.dividedPowers T.dividedPowers := .mk'
    (IsDPMorphism.on_span K.dividedPowers T.dividedPowers (hK.trans Ideal.span_empty.symm)
      (f := Q.structureMap.toRingHom) (fun _ h => h.elim) (fun _ h => h.elim))
  let t := IdealPair.Hom.ofRingHom (I := J) (J := T.ideal) Q.algebraMap.toRingHom hJ
  let v := (Q.homEquiv T base).symm ⟨t, IdealPair.Hom.ext_toRingHom _ _ Q.algebraMap_comp⟩
  have hv : v.val.toRingHom.comp Q.algebraMap.toRingHom = Q.algebraMap.toRingHom := by
    exact congrArg IdealPair.Hom.toRingHom ((Q.homEquiv_apply T base v).symm.trans
      (congrArg Subtype.val ((Q.homEquiv T base).apply_symm_apply _)))
  let incl : DPMorphism T.dividedPowers Q.object.dividedPowers := .mk' (hH.isDPMorphism _)
  have he : incl.comp v.val = DPMorphism.id _ := hom_ext_pd Q _ _ hv
  intro x hx
  have hx' := v.val.ideal_comp (Ideal.mem_map_of_mem v.val.toRingHom hx)
  have h : v.val.toRingHom x = x := RingHom.congr_fun (congrArg DPMorphism.toRingHom he) x
  exact h ▸ hx'

private theorem base_change_filtration {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
    {i : K →+* B} {i' : K →+* B'} {J : Ideal B} {J' : Ideal B'}
    {hle : K.ideal.map i ≤ J} {hle' : K.ideal.map i' ≤ J'}
    (Q : DividedPowerEnvelope K i J hle) (Q' : DividedPowerEnvelope K i' J' hle')
    (hc : i' = (algebraMap B B').comp i) (hj : J' = J.map (algebraMap B B')) (n : ℕ) :
    (Q.object.dividedPowers.pdFiltration n).map (envelopeAlgebraMapHom Q Q' hc hj.ge).toRingHom =
      Q'.object.dividedPowers.pdFiltration n := by
  let g := envelopeAlgebraMapHom Q Q' hc hj.ge
  apply g.isDPMorphism.map_pdFiltration_eq
  apply le_antisymm g.ideal_comp
  apply ideal_minimal hK Q' (isSubDPIdeal_map g.isDPMorphism)
  have he : Q'.algebraMap.toRingHom.comp (algebraMap B B') = g.toRingHom.comp Q.algebraMap.toRingHom :=
    (RingHom.ext (envelopeAlgebraMapHom_algebraMap Q Q' hc hj.ge)).symm
  refine (congrArg (Ideal.map Q'.algebraMap.toRingHom) hj).le.trans ?_
  rw [Ideal.map_map, he, ← Ideal.map_map]
  exact Ideal.map_mono Q.algebraMap.ideal_comp

private theorem local_quotient_flat {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥) [IsAddTorsionFree K]
    {B : Type u} [CommRing B] [Algebra K B] {d : ℕ} (t : ULift.{u} (Fin d) → B)
    (ht : (MvPolynomial.aeval t : MvPolynomial _ K →ₐ[K] B).toRingHom.Flat)
    {J : Ideal B} (hj : J = K.ideal.map (algebraMap K B) ⊔ Ideal.span (Set.range t))
    {hle : K.ideal.map (algebraMap K B) ≤ J} (Q : DividedPowerEnvelope K (algebraMap K B) J hle)
    (n : ℕ) : Module.Flat ℤ (Q.object ⧸ Q.object.dividedPowers.pdFiltration n) := by
  let W := ULift.{u} (Fin d)
  let B₁ := MvPolynomial W K
  let : Algebra B₁ B := (MvPolynomial.aeval t).toRingHom.toAlgebra
  have : IsScalarTower K B₁ B := IsScalarTower.of_algebraMap_eq fun a => ((MvPolynomial.aeval t).commutes a).symm
  have : Module.Flat B₁ B := ht
  let Q₁ := polynomialModelEnvelopeX (A := K) W
  have hi := IsScalarTower.algebraMap_eq K B₁ B
  have hJJ := map_polynomialModelIdeal_aeval t hj
  let g := envelopeAlgebraMapHom Q₁ Q hi hJJ.ge
  let : Algebra B₁ Q₁.object := Q₁.algebraMap.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := exists_envelope_tensor_equiv_of_flat Q₁ Q hi hJJ
  have hcomp : e.toRingHom.comp (algebraMap Q₁.object (Q₁.object ⊗[B₁] B)) = g.toRingHom := by
    ext x
    change e (x ⊗ₜ[B₁] 1) = g.toRingHom x
    rw [he, map_one, mul_one]
  have hg : g.toRingHom.Flat := hcomp ▸ (RingHom.flat_algebraMap_iff.mpr
    (inferInstance : Module.Flat Q₁.object (Q₁.object ⊗[B₁] B))).comp (RingHom.Flat.of_bijective e.bijective)
  let I := Q₁.object.dividedPowers.pdFiltration n
  have heq := base_change_filtration hK Q₁ Q hi hJJ n
  rw [← heq]
  let j := Ideal.quotientMap (I.map g.toRingHom) g.toRingHom Ideal.le_comap_map
  have h : (algebraMap ℤ (Q₁.object ⧸ I)).Flat := RingHom.flat_algebraMap_iff.mpr (model_flat hK d n)
  apply RingHom.flat_algebraMap_iff.mp
  exact (Subsingleton.elim (j.comp (algebraMap ℤ _)) (algebraMap ℤ _)) ▸
    h.comp (RingHom.flat_quotientMap g.toRingHom hg I)

/-- The ordinary PD filtration quotients are flat over the integers on a flat-coordinate cover. -/
private theorem quotient_flat_coordinates {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥) [IsAddTorsionFree K]
    {B : Type u} [CommRing B] [Algebra K B] {J : Ideal B} {hle : K.ideal.map (algebraMap K B) ≤ J}
    (Q : DividedPowerEnvelope K (algebraMap K B) J hle) (hc : HasLocalFlatCoordinates (A := K) J)
    (n : ℕ) : Module.Flat ℤ (Q.object ⧸ Q.object.dividedPowers.pdFiltration n) := by
  let I := Q.object.dividedPowers.pdFiltration n
  apply flat_saturated I
  intro k hk x hx
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem I
    (Q.algebraMap.toRingHom '' (flatCoordinateElements (A := K) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top])
  rintro ⟨_, b, hb, rfl⟩
  rcases hb with ⟨c, t, ht, hj⟩ | hb
  · let B' := Localization.Away b
    let Q' := dividedPowerEnvelope K (algebraMap K B') (J.map (algebraMap B B'))
      (map_algebraMap_localization_le hle b)
    let g := envelopeMapOfAlgebra le_rfl Q Q'
    let : Algebra Q.object Q'.object := g.toRingHom.toAlgebra
    have := isLocalization_away_envelopeMapOfAlgebra b rfl Q Q'
    obtain ⟨hf, hr⟩ := exists_ulift_coordinates t ht
    have hflat := local_quotient_flat hK (t ∘ ULift.down) hf (by rwa [hr]) Q' n
    have hmap : I.map (algebraMap Q.object Q'.object) = Q'.object.dividedPowers.pdFiltration n :=
      base_change_filtration hK Q Q' (IsScalarTower.algebraMap_eq K B B') rfl n
    have hx' : algebraMap Q.object Q'.object x ∈ I.map (algebraMap Q.object Q'.object) := by
      rw [hmap]
      apply saturated_of_flat _ hflat k hk
      rw [← map_nsmul, ← hmap]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨_, ⟨j, rfl⟩, hh⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (Submonoid.powers (Q.algebraMap.toRingHom b)) Q'.object I x).mp hx'
    exact ⟨j, hh⟩
  · exact ⟨n, I.mul_mem_right x (Q.object.dividedPowers.pow_le_pdFiltration n
      (Ideal.pow_mem_pow (Q.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hb)) n))⟩

end

section

private theorem polynomial_local_coordinates {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {σ R : Type u} [Finite σ] [CommRing R] (k : K →+* R) (hk : k.Smooth) (x : σ → R)
    (hsur : Function.Surjective (MvPolynomial.eval₂Hom k x)) :
    HasLocalFlatCoordinates (A := K) (RingHom.ker (MvPolynomial.eval₂Hom k x)) := by
  let := k.toAlgebra
  let e := (Ideal.quotEquivOfEq hK).trans (RingEquiv.quotientBot K)
  let := (k.comp e.toRingHom).toAlgebra
  let : IsScalarTower K (K ⧸ K.ideal) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth (K ⧸ K.ideal) R := (RingHom.Smooth.of_bijective e.bijective).comp hk
  let ev : MvPolynomial σ K →ₐ[K] R := MvPolynomial.aeval x
  exact hasLocalFlatCoordinates_ker_of_smooth (A := K) ev hsur

private theorem chart_local_coordinates [Smooth f] :
    HasLocalFlatCoordinates (A := botDPRing A₀) (B := MvPolynomial ι (botDPRing A₀))
      (RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U) (fun i : ι => i.2.val))) := by
  let R := Γ(X, C.U)
  let := (openScalars f C.U).toAlgebra
  let ev : P₀ →ₐ[A₀] R := MvPolynomial.aeval fun i : ι => i.2.val
  have hs : (openScalars f C.U).Smooth :=
    (RingHom.Smooth.of_bijective (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.bijective).comp
      (f.smooth_appLE (isAffineOpen_top _) C.affine le_top)
  have hsur : Function.Surjective ev := by
    intro y
    obtain ⟨z, hz⟩ := C.generates y
    refine ⟨MvPolynomial.rename (fun v : C.V => (0, v)) z, ?_⟩
    exact (MvPolynomial.eval₂Hom_rename _ _ _ _).trans hz
  exact polynomial_local_coordinates (K := botDPRing A₀) rfl (openScalars f C.U) hs _ hsur

private theorem chart_pd_flat [Smooth f] : (C.pdEnvelope a).structureMap.toRingHom.Flat :=
  flat_pd_coordinates (C.pdEnvelope a) (chart_local_coordinates C a)

end

section
open TauCeti

variable {p : ℕ} {W : Type*} [CommRing W] [Fact p.Prime] [DeltaRing p W]

private def powerTower (hu : IsUnit (p : W)) (z : W) : ℕ → W
  | 0 => z
  | j+1 => ↑hu.unit⁻¹ * (powerTower hu z j) ^ p

private theorem powerTower_spec (hu : IsUnit (p : W)) (z : W) (j : ℕ) :
    (p : W) * powerTower hu z (j+1) = powerTower hu z j ^ p := by
  rw [powerTower, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

private theorem tower_delta_mem (hu : IsUnit (p : W)) (H : Subring W)
    (z : W) (hv : ∀ j, powerTower hu z j ∈ H) (hz : DeltaRing.delta p z ∈ H) (n : ℕ) :
    DeltaRing.delta p (powerTower hu z n) ∈ H := by
  let v := powerTower hu z
  have hpow := powerTower_spec hu z
  let φ := DeltaRing.frobenius p W
  have hφ (j : ℕ) : ∃ w ∈ H, φ (v j) = p * w := by
    induction j with
    | zero =>
      refine ⟨v 1 + DeltaRing.delta p z, H.add_mem (hv 1) hz, ?_⟩
      rw [mul_add, hpow 0]
      exact DeltaRing.frobenius_apply _
    | succ j ih =>
      obtain ⟨w, hw, he⟩ := ih
      refine ⟨(p : W) ^ (p-2) * w ^ p, H.mul_mem (H.pow_mem ((p : H).property) _) (H.pow_mem hw _), ?_⟩
      apply hu.mul_left_cancel
      have h := congrArg φ (hpow j)
      simp only [map_mul, map_natCast, map_pow] at h
      calc
        (p : W) * φ (v (j+1)) = (φ (v j)) ^ p := h
        _ = ((p : W) * w) ^ p := by rw [he]
        _ = p * (p * ((p : W) ^ (p-2) * w ^ p)) := by
          rw [mul_pow, ← mul_assoc, ← mul_assoc, ← pow_two, ← pow_add]
          congr 2
          have := (Fact.out : p.Prime).two_le
          omega
  obtain ⟨w, hw, he⟩ := hφ n
  have hδ : DeltaRing.delta p (v n) = w - v (n+1) := by
    apply hu.mul_left_cancel
    rw [mul_sub, hpow n, ← he, DeltaRing.frobenius_apply]
    ring
  exact hδ ▸ H.sub_mem hw (hv _)

private theorem tower_integral {B R Q : Type*} [CommRing B] [CommRing R] [CommRing Q]
    {J : Ideal R} (γ : DividedPowers J) (e : R →+* Q)
    (k : B →+* W) (ev : W →+* Q) (hu : IsUnit (p : W)) (K : Ideal B)
    (hk : ∀ x, ev (k x) ∈ e.range)
    (hK : ∀ x ∈ K, ∃ d ∈ J, ev (k x) = e d)
    (hδ : ∀ x, ∃ y, DeltaRing.delta p (k x) = k y) :
    ∃ H : Subring W, (∀ x, k x ∈ H) ∧
      (∀ x ∈ K, powerTower hu (k x) 1 + DeltaRing.delta p (k x) ∈ H) ∧
      (∀ z ∈ H, DeltaRing.delta p z ∈ H) ∧ ∀ z ∈ H, ev z ∈ e.range := by
  let := k.toAlgebra
  let T : Set W := {z | ∃ x ∈ K, ∃ j, z = powerTower hu (k x) j}
  let H := Algebra.adjoin B T
  have hv {x} (hx : x ∈ K) (j : ℕ) : powerTower hu (k x) j ∈ H :=
    Algebra.subset_adjoin ⟨x, hx, j, rfl⟩
  have hd (x : B) : DeltaRing.delta p (k x) ∈ H := by
    obtain ⟨y, hy⟩ := hδ x
    exact hy ▸ H.algebraMap_mem y
  refine ⟨H.toSubring, H.algebraMap_mem, fun x hx => H.add_mem (hv hx 1) (hd x), ?_, ?_⟩
  · intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨x, hx, j, rfl⟩ := hz
      exact tower_delta_mem hu H.toSubring _ (hv hx) (hd x) j
    | algebraMap x => exact hd x
    | add x y hx hy hdx hdy =>
      have he := DeltaRing.map_addCorrection H.val (⟨x, hx⟩ : H) (⟨y, hy⟩ : H) (p := p)
      rw [DeltaRing.delta_add]
      exact H.add_mem (H.add_mem hdx hdy) (he ▸ Subtype.property _)
    | mul x y hx hy hdx hdy =>
      rw [DeltaRing.delta_mul]
      exact H.add_mem (H.add_mem (H.mul_mem (H.pow_mem hx _) hdy)
        (H.mul_mem (H.pow_mem hy _) hdx))
        (H.mul_mem (H.mul_mem (H.natCast_mem _) hdx) hdy)
  · intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨x, hx, j, rfl⟩ := hz
      obtain ⟨d, hd, hxd⟩ := hK x hx
      refine ⟨PrimePowerEnvelope.pdTower γ p d j, ?_⟩
      induction j with
      | zero => exact hxd.symm
      | succ j ih =>
        apply (hu.map ev).mul_left_cancel
        rw [map_natCast, ← map_natCast e p, ← map_mul, ← PrimePowerEnvelope.pdTower_pow γ
          (Fact.out : p.Prime).pos hd, map_pow, ih, ← map_pow, ← powerTower_spec,
          map_mul, map_natCast, map_natCast]
    | algebraMap x => exact hk x
    | add x y _ _ hx hy => rw [map_add]; exact e.range.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact e.range.mul_mem hx hy

end

section
open TauCeti

private def iterateHom {B : Type*} [CommRing B] (φ : B →+* B) : ℕ → B →+* B
  | 0 => RingHom.id _
  | j+1 => (iterateHom φ j).comp φ

private theorem prime_integral {A B R Q : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing R] [CommRing Q] [Algebra ℚ Q] {G : GlobalPrism A} (N : Normalization G)
    (L : LambdaAlgebra G B) (K : Ideal B) {J : Ideal R} (γ : DividedPowers J)
    (e : R →+* Q) (f : B →+* R) (hK : K ≤ J.comap f)
    (p : Nat.Primes) (t : Localization (N.primeDenoms B p) →+* Q)
    (ht : ∀ x : B, t (algebraMap B _ x) = e (f x))
    (hd : ∀ j, f (algebraMap A B (N.denom p j)) = (p.val : R)) :
    ∀ z ∈ N.primeFractions L K p, t z ∈ e.range := by
  let S := Localization (N.primeDenoms B p)
  let : Fact p.val.Prime := ⟨p.property⟩
  let : DeltaRing p.val S := N.localizedDelta L p
  let φ := DeltaRing.frobenius p.val S
  let i := algebraMap B S
  let W := ℕ → Q
  let ev := Pi.evalRingHom (fun _ : ℕ => Q) 0
  let α : S →+* W := RingHom.pi (fun j => t.comp (iterateHom φ j))
  let k := α.comp i
  let shift : W →+* W := RingHom.pi (fun j => Pi.evalRingHom (fun _ : ℕ => Q) (j+1))
  have hu : IsUnit (p.val : W) := by
    rw [← map_natCast (algebraMap ℚ W)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)).map _
  have hlift : DeltaRing.IsFrobeniusLift p.val shift := ⟨fun _ => (isUnit_iff_dvd_one.mp hu).trans (one_dvd _)⟩
  let := DeltaRing.ofFrobeniusLift hu.isRegular shift hlift
  have hα : DeltaRing.IsDeltaMap p.val α := by
    apply (DeltaRing.isDeltaMap_iff_comp_frobenius hu.isRegular α).mpr
    rw [DeltaRing.frobenius_ofFrobeniusLift]
    rfl
  have hspec (x : B) : φ (i x) = i (L.lambda.adams p.val x) :=
    (DeltaRing.frobenius_apply _).trans ((N.existsUnique_localizedDelta L p).exists.choose_spec x).symm
  have hus : IsUnit (p.val : S) := by
    simpa only [map_natCast] using IsLocalization.map_units S
      (⟨(p.val : B), (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms B p)
        (Submonoid.mem_powers _)⟩ : N.primeDenoms B p)
  have hδ (x : B) : DeltaRing.delta p.val (k x) = k (canonicalDelta L.lambda p x) := by
    apply (hα.map_delta _).symm.trans
    apply congrArg α
    apply hus.mul_left_cancel
    have h := (N.existsUnique_localizedDelta L p).exists.choose_spec x
    symm
    simpa only [adams_eq_pow_add_delta L.lambda L.special p x, map_add, map_mul, map_pow,
      map_natCast, add_right_inj] using h
  obtain ⟨H, hcoeff, hdiv, hstable, hev⟩ := tower_integral γ e k ev hu K
    (fun x => ⟨f x, (ht x).symm⟩) (fun x hx => ⟨f x, hK hx, ht x⟩)
    (fun x => ⟨_, hδ x⟩)
  let T : Subalgebra B S := { H.comap α with algebraMap_mem' := hcoeff }
  have hden (j n : ℕ) : iterateHom φ j (i (algebraMap A B (N.denom p n))) =
      i (algebraMap A B (N.denom p (j+n))) := by
    induction j generalizing n with
    | zero => simp only [iterateHom, RingHom.id_apply, zero_add]
    | succ j ih =>
      have ha (b : A) : L.lambda.adams p.val (algebraMap A B b) = algebraMap A B (G.phi p b) := by
        rw [GlobalPrism.phi, G.special.coe_adamsRingHom]
        simp only [PreLambdaStructure.adams_eq_aeval_lambdaAdamsPoly, L.map_lambda]
        exact (MvPolynomial.comp_aeval_apply (fun i : ℕ => G.lambda.lambda (i + 1) b)
          (IsScalarTower.toAlgHom ℤ A B) _).symm
      rw [iterateHom, RingHom.comp_apply, hspec, ha]
      rw [show G.phi p (N.denom p n) = N.denom p (n+1) from
        (Function.iterate_succ_apply' (G.phi p) n (N.d p)).symm, ih, Nat.succ_add, Nat.add_succ]
  have hd' : k (algebraMap A B (N.d p)) = p.val := by
    funext j
    change t (iterateHom φ j (i (algebraMap A B (N.denom p 0)))) = _
    rw [hden, ht, hd, map_natCast]
    rfl
  have hsub : N.primeFractions L K p ≤ T := by
    apply sInf_le
    constructor
    · intro x hx
      have hm : i (algebraMap A B (N.d p)) * N.fraction L p x = i (L.lambda.adams p.val x) := by
        rw [Normalization.fraction, Localization.mk_eq_mk']
        exact IsLocalization.mk'_spec' S _ _
      have hfrac : α (N.fraction L p x) = powerTower hu (k x) 1 + DeltaRing.delta p.val (k x) := by
        apply hu.mul_left_cancel
        have hm' := congrArg α hm
        rw [map_mul] at hm'
        change k (algebraMap A B (N.d p)) * _ = k (L.lambda.adams p.val x) at hm'
        rw [hd', adams_eq_pow_add_delta L.lambda L.special p x, map_add, map_mul, map_natCast, map_pow] at hm'
        rw [mul_add, powerTower_spec, hδ]
        exact hm'
      change α _ ∈ H
      rw [hfrac]
      exact hdiv x hx
    · intro z hz
      change α _ ∈ H
      rw [hα.map_delta]
      exact hstable _ hz
  intro z hz
  exact hev _ (hsub hz)

end
section
open scoped nonZeroDivisors

private theorem rational_denominators {A B R Q : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing R] [CommRing Q] [Algebra ℚ Q] {G : GlobalPrism A} (N : Normalization G)
    (f : B →+* R) (e : R →+* Q)
    (hd : ∀ p j, f (algebraMap A B (N.denom p j)) = (p.val : R)) :
    ∀ s : N.allDenoms B, IsUnit ((e.comp f) s.val) := by
  let g := e.comp f
  have h : N.denoms ≤ (IsUnit.submonoid Q).comap (g.comp (algebraMap A B)).toMonoidHom := by
    rw [Normalization.denoms]
    refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
    · rintro _ ⟨z, hz, rfl⟩
      change IsUnit ((g.comp (algebraMap A B)) (z : A))
      rw [map_intCast, ← map_intCast (algebraMap ℚ Q)]
      exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz))).map _
    · rintro _ ⟨⟨p, j⟩, rfl⟩
      change IsUnit (e (f (algebraMap A B (N.denom p j))))
      rw [hd, map_natCast, ← map_natCast (algebraMap ℚ Q)]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)).map _
  rintro ⟨_, d, hd, rfl⟩
  exact h hd

/-- Extend the coefficient map integrally by checking each prime fraction in a rational PD
algebra. -/
private theorem pd_fraction_lift {A B R Q : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing R] [CommRing Q] [Algebra ℚ Q] {G : GlobalPrism A} (N : Normalization G)
    (L : LambdaAlgebra G B) (K : Ideal B) {J : Ideal R} (γ : DividedPowers J)
    (e : R →+* Q) (hinj : Function.Injective e) (f : B →+* R) (hK : K ≤ J.comap f)
    (hf : G.I.map (algebraMap A B) ≤ RingHom.ker f)
    (hd : ∀ p j, f (algebraMap A B (N.denom p j)) = (p.val : R)) :
    ∃! ρ : N.envelope L K →+* R, ρ.comp (algebraMap B _) = f := by
  let S := N.allDenoms B
  let Z := Localization S
  let F := N.fractions L K
  let g := e.comp f
  have hu := rational_denominators N f e hd
  let t : Z →+* Q := IsLocalization.lift (M := S) hu
  have ht (x : B) : t (algebraMap B Z x) = e (f x) := IsLocalization.lift_eq hu x
  have hF : ∀ z : F, t z.val ∈ e.range := by
    intro z
    let T : Subalgebra B Z := { e.range.comap t with algebraMap_mem' := fun x => ⟨f x, (ht x).symm⟩ }
    apply (show F ≤ T from ?_) z.property
    apply Algebra.adjoin_le
    rintro _ ⟨_, ⟨p, rfl⟩, y, hy, rfl⟩
    apply prime_integral N L K γ e f hK p (t.comp (N.includeLocalization p)) _ (hd p) y hy
    intro x
    exact (congrArg t (IsLocalization.map_eq (N.primeDenoms_le («P» := B) p) x)).trans (ht x)
  let b₀ := t.comp (Subalgebra.val F).toRingHom
  let eq := RingEquiv.ofBijective e.rangeRestrict
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  let b := eq.symm.toRingHom.comp (b₀.codRestrict e.range hF)
  have hb : b.comp (algebraMap B F) = f := by
    ext x
    apply eq.injective
    exact (eq.apply_symm_apply _).trans (Subtype.ext (ht x))
  have hr (s : S) : IsLeftRegular (f s.val) := by
    intro x y h
    apply hinj
    apply (hu s).mul_left_cancel
    exact (e.map_mul _ _).symm.trans ((congrArg e h).trans (e.map_mul _ _))
  exact integral_completion_lift F (G.I.map (algebraMap A B)) (G.locallyPrincipal.fg.map _)
    1 f (by simpa only [pow_one] using hf) hr b hb

end

section

private theorem chart_denom_residue (p : Nat.Primes) (j : ℕ) :
    Ideal.Quotient.mk G.I (N.denom p j) = (p.val : A₀) := by
  have h : N.denom p j - (p.val : A) ∈ G.I := by
    induction j with
    | zero => exact Ideal.Quotient.eq.mp ((N.residue p).trans (map_natCast _ _).symm)
    | succ j ih =>
      rw [Normalization.denom, Function.iterate_succ_apply', ← map_natCast (G.phi p), ← map_sub]
      exact Ideal.map_le_iff_le_comap.mp (N.adams_I p.val p.property.ne_zero) ih
  exact (Ideal.Quotient.eq.mpr h).trans (map_natCast _ _)

private theorem chart_polynomial_reduction_scalar (x : A) :
    ρP (algebraMap A P x) = (C.pdEnvelope a).structureMap.toRingHom (Ideal.Quotient.mk G.I x) := by
  exact (congrArg (C.pdEnvelope a).algebraMap.toRingHom (MvPolynomial.map_C _ _)).trans
    (RingHom.congr_fun (C.pdEnvelope a).algebraMap_comp _)

end

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The natural reduction is specified on polynomial representatives. -/
theorem reduction_exists [Smooth f] :
    ∃! ρ : E →+* D, ρ.comp (C.polynomialMap a N) = ρP := by
  let Q := C.pdEnvelope a
  let : IsAddTorsionFree A₀ := N.torsionFree
  let : HasUniqueDiv A₀ := ⟨fun _ hn _ _ h =>
    eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) h⟩
  have hf : (algebraMap ℤ D).Flat := by
    have he : Q.structureMap.toRingHom.comp (algebraMap ℤ A₀) = algebraMap ℤ D := Subsingleton.elim _ _
    rw [← he]
    exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat ℤ A₀)).comp (chart_pd_flat C a)
  have : Module.Flat ℤ D := RingHom.flat_algebraMap_iff.mp hf
  let e : D →+* ℚ ⊗[ℤ] D := Algebra.TensorProduct.includeRight.toRingHom
  apply pd_fraction_lift N (C.polynomialLambda a N) (C.kernel a) Q.object.dividedPowers e
    (Module.Flat.tensorProduct_mk_injective ℤ D ℚ) ρP
  · intro x hx
    apply Q.algebraMap.ideal_comp
    apply Ideal.mem_map_of_mem
    exact (MvPolynomial.eval₂Hom_map_hom (Ideal.Quotient.mk G.I)
      (fun i : ι => i.2.val) (openScalars f C.U) x).trans hx
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact (chart_polynomial_reduction_scalar C a x).trans
      ((congrArg Q.structureMap.toRingHom (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero _))
  · intro p j
    rw [chart_polynomial_reduction_scalar, chart_denom_residue]
    exact map_natCast Q.structureMap.toRingHom p.val

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Reduction from the Adams envelope to the ordinary PD envelope. -/
@[expose] def reduction [Smooth f] : E →+* D := (C.reduction_exists a N).exists.choose

section
open TauCeti DeltaRing
variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [DeltaRing p A]
private theorem delta_mul_frobenius (x y : A) :
    delta p (x * y) = x ^ p * delta p y + delta p x * frobenius p A y := by
  rw [delta_mul, frobenius_apply]
  ring

private theorem delta_pow_of_division {x b v : A}
    (hf : frobenius p A x = p * b) (hx : x ^ p = p * v) (hd : delta p x = b - v) (n : ℕ) :
    delta p (x ^ (n+1)) = (p : A) ^ n * (b ^ (n+1) - v ^ (n+1)) := by
  induction n with
  | zero => simpa only [zero_add, pow_one, pow_zero, one_mul] using hd
  | succ n ih =>
    rw [pow_succ x (n+1), delta_mul_frobenius, ih, ← pow_mul, Nat.mul_comm (n+1),
      pow_mul, hx, mul_pow, hd, hf, pow_succ (p : A) n, pow_succ b (n+1), pow_succ v (n+1)]
    ring

private theorem frobenius_next_division {x b : A} (hx : frobenius p A x = p * b) :
    let v := b - delta p x
    x ^ p = p * v ∧ frobenius p A v = p * ((p : A) ^ (p - 2) * b ^ p) := by
  let v := b - delta p x
  have hv : x ^ p = (p : A) * v := by
    rw [frobenius_apply] at hx
    dsimp only [v]
    linear_combination hx
  refine ⟨hv, ?_⟩
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have hp2 : p - 2 + 1 = p - 1 := by have := hp.out.two_le; omega
  have hd := delta_pow_of_division hx hv (show delta p x = b - v by dsimp [v]; ring) (p-1)
  rw [hp1, hv, delta_mul_frobenius, delta_natCast_self, frobenius_apply] at hd
  change frobenius p A v = _
  rw [frobenius_apply]
  have he : (p : A) ^ p = (p : A) ^ (p-1) * p := by rw [← pow_succ, hp1]
  rw [he] at hd
  have he' : (p : A) ^ (p-1) = p * (p : A) ^ (p-2) := by rw [← pow_succ', hp2]
  rw [he'] at hd
  linear_combination hd

-- Track both v and the integral element representing φ(v)/p. The recursion never
-- divides in the quotient, so it applies before p-regularity has been established.
private def divisions (x b : A) : ℕ → A × A
  | 0 => (x, b)
  | n+1 => let t := divisions x b n
           (t.2 - delta p t.1, (p : A) ^ (p-2) * t.2 ^ p)

private theorem divisions_spec (x b : A) (h : frobenius p A x = p * b) (n : ℕ) :
    frobenius p A (divisions (p := p) x b n).1 = p * (divisions (p := p) x b n).2 ∧
    (divisions (p := p) x b n).1 ^ p = p * (divisions (p := p) x b (n+1)).1 := by
  have hf : ∀ j, frobenius p A (divisions (p := p) x b j).1 = p * (divisions (p := p) x b j).2 := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih => exact (frobenius_next_division ih).2
  exact ⟨hf n, (frobenius_next_division (hf n)).1⟩

end

section
open MvPolynomial

section
variable {R σ : Type*} [CommRing R]

private theorem variable_pow_cancel (s : Set σ) {i : σ} (hi : i ∉ s) (p : ℕ)
    (f : MvPolynomial σ R) (hf : MvPolynomial.X i ^ p * f ∈ Ideal.span ((fun k => MvPolynomial.X k ^ p) '' s)) :
    f ∈ Ideal.span ((fun k => MvPolynomial.X k ^ p) '' s) := by
  classical
  have hcrit (a : MvPolynomial σ R) :
      a ∈ Ideal.span ((fun k => MvPolynomial.X k ^ p) '' s) ↔
        ∀ m ∈ a.support, ∃ j ∈ s, p ≤ m j := by
    have h := @mem_ideal_span_monomial_image σ R _ a ((fun k => Finsupp.single k p) '' s)
    simpa only [Set.image_image, X_pow_eq_monomial, Set.mem_image, exists_exists_and_eq_and,
      Finsupp.single_le_iff] using h
  apply (hcrit _).mpr
  intro m hm
  have hh : Finsupp.single i p + m ∈ (MvPolynomial.X i ^ p * f).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul]
    simpa only [one_mul] using mem_support_iff.mp hm
  obtain ⟨j, hj, hle⟩ := (hcrit _).mp hf _ hh
  exact ⟨j, hj, by simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hj hi),
    zero_add] using hle⟩

/-- Modulo p, each division relation becomes a power of its own variable. Adding a
finite set of these relations therefore preserves p-saturation. -/
private theorem division_relations_saturated (p : ℕ) (hp : IsRegular (p : R))
    (next : σ → σ) (f : MvPolynomial σ R)
    (rel : σ → MvPolynomial σ R)
    (hrel : ∀ j, rel j = MvPolynomial.X j ^ p - (p : MvPolynomial σ R) * MvPolynomial.X (next j))
    (hf : (p : MvPolynomial σ R) * f ∈ Ideal.span (Set.range rel)) :
    f ∈ Ideal.span (Set.range rel) := by
  classical
  let I := Ideal.span {(p : R)}
  let q := MvPolynomial.map (σ := σ) (Ideal.Quotient.mk I)
  have hq : Function.Surjective q := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hk : RingHom.ker q = Ideal.span {(p : MvPolynomial σ R)} := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast]
  have hpq : q (p : MvPolynomial σ R) = 0 := RingHom.mem_ker.mp
    (hk.symm ▸ Ideal.subset_span (Set.mem_singleton _))
  have hr (j : σ) : q (rel j) = MvPolynomial.X j ^ p := by
    rw [hrel, map_sub, map_mul, map_pow, hpq, zero_mul, sub_zero]
    exact congrArg (· ^ p) (MvPolynomial.map_X _ _)
  let J (s : Set σ) := Ideal.span (rel '' s)
  have hmap (s : Set σ) : (J s).map q = Ideal.span ((fun j => MvPolynomial.X j ^ p) '' s) := by
    simp only [J, Ideal.map_span, Set.image_image, hr]
  have hfin (s : Finset σ) : ∀ b : MvPolynomial σ R, p * b ∈ J s → b ∈ J s := by
    induction s using Finset.induction_on with
    | empty =>
      intro b hb
      simp only [Finset.coe_empty, J, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hb ⊢
      have hpr : IsRegular (p : MvPolynomial σ R) := by
        have h := Module.Flat.isSMulRegular_of_isRegular (M := MvPolynomial σ R) hp
        exact isLeftRegular_iff_isRegular.mp fun x y he =>
          h (by simpa only [Algebra.smul_def, map_natCast] using he)
      exact hpr.left.mul_left_eq_zero_iff.mp hb
    | insert i s hi ih =>
      intro b hb
      have he : J (↑(insert i s : Finset σ)) = J s ⊔ Ideal.span {rel i} := by
        simp only [J, Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_comm]
      rw [he] at hb ⊢
      obtain ⟨u, hu, v, hv, hs⟩ := Submodule.mem_sup.mp hb
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hv
      have hzero := congrArg q hs
      simp only [map_add, map_mul, hr, hpq, zero_mul] at hzero
      have hmem : MvPolynomial.X i ^ p * q k ∈ (J s).map q := by
        rw [eq_neg_of_add_eq_zero_right hzero]
        exact ((J s).map q).neg_mem (Ideal.mem_map_of_mem _ hu)
      rw [hmap] at hmem
      have hkq := variable_pow_cancel (s : Set σ) hi p _ hmem
      rw [← hmap] at hkq
      obtain ⟨z, hz, hzq⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hkq
      have hsub : k - z ∈ RingHom.ker q := by rw [RingHom.mem_ker, map_sub, hzq, sub_self]
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hk ▸ hsub)
      have hmul : p * (b - rel i * w) = u + rel i * z := by
        linear_combination -hs + rel i * hw
      have hsmall := ih (b - rel i * w) (hmul ▸ (J s).add_mem hu ((J s).mul_mem_left _ hz))
      exact Submodule.mem_sup.mpr ⟨_, hsmall, _, Ideal.mem_span_singleton.mpr ⟨w, rfl⟩, sub_add_cancel _ _⟩
  obtain ⟨t, ht, htf⟩ := Submodule.mem_span_finite_of_mem_span hf
  choose j hj using fun z : t => ht z.property
  let s := Finset.univ.image j
  have hle : Ideal.span (t : Set (MvPolynomial σ R)) ≤ J s := by
    apply Ideal.span_mono
    intro z hz
    exact ⟨j ⟨z, hz⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hj _⟩
  exact Ideal.span_mono (Set.image_subset_range _ _) (hfin s f (hle htf))
end
section
open scoped TensorProduct
variable {R B T σ : Type*} [CommRing R] [CommRing B] [CommRing T] [Algebra R B]

private def clearedSubring {V W : Type*} [CommRing V] [CommRing W] (e : V →+* W) (p : ℕ) :
    Subring W where
  carrier := {z | ∃ n : ℕ, (p : W)^n * z ∈ e.range}
  one_mem' := ⟨0, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨n, h⟩
    exact ⟨n, by rw [mul_neg]; exact e.range.neg_mem h⟩
  mul_mem' := by
    rintro x y ⟨n, hx⟩ ⟨m, hy⟩
    exact ⟨n+m, by convert e.range.mul_mem hx hy using 1; ring⟩
  add_mem' := by
    rintro x y ⟨n, hx⟩ ⟨m, hy⟩
    refine ⟨n+m, ?_⟩
    convert e.range.add_mem (e.range.mul_mem (e.range.pow_mem (⟨(p : V), map_natCast e p⟩ : (p : W) ∈ e.range) m) hx)
      (e.range.mul_mem (e.range.pow_mem (⟨(p : V), map_natCast e p⟩ : (p : W) ∈ e.range) n) hy) using 1
    ring

/-- A tower of p-power divisions over flat coordinates embeds its generated algebra in the
localization at p whenever the coefficient ring embeds there. -/
private theorem regular_of_coordinate_towers (p : ℕ) (hp : IsRegular (p : R))
    (t : σ → B) (ht : (aeval t : MvPolynomial σ R →ₐ[R] B).toRingHom.Flat)
    (c : B →+* T) (hc : Function.Injective c)
    (w : σ → ℕ → T) (hw : ∀ i, w i 0 = c (t i))
    (hpow : ∀ i n, w i n ^ p = (p : T) * w i (n + 1))
    (hgen : ∀ H : Subring T, c.range ≤ H → (∀ i n, w i n ∈ H) → H = ⊤) :
    IsRegular (p : T) := by
  classical
  -- Present all the towers over the polynomial coordinate ring before flat base change.
  let P' := MvPolynomial σ R
  let Y := MvPolynomial (σ × ℕ) R
  let rel (j : σ × ℕ) : Y := MvPolynomial.X j ^ p - (p : Y) * MvPolynomial.X (j.1, j.2+1)
  let J := Ideal.span (Set.range rel)
  let U := Y ⧸ J
  let q := Ideal.Quotient.mk J
  let xs (i : σ) := q (MvPolynomial.X (i, 0))
  let f : P' →+* U := MvPolynomial.eval₂Hom (q.comp MvPolynomial.C) xs
  let g : P' →+* B := (aeval t : P' →ₐ[R] B).toRingHom
  let := f.toAlgebra
  let := g.toAlgebra
  let : Module.Flat P' B := ht
  let V := U ⊗[P'] B
  let j : U →+* V := Algebra.TensorProduct.includeLeftRingHom
  let k : B →+* V := Algebra.TensorProduct.includeRight.toRingHom
  have hpr : IsRegular (p : U) := by
    apply isLeftRegular_iff_isRegular.mp
    apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
    intro z hz
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply division_relations_saturated p hp (fun j : σ × ℕ => (j.1, j.2+1)) b rel (fun _ => rfl)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rwa [map_mul, map_natCast]
  have hflat : Module.Flat U V := inferInstance
  have hreg : IsRegular (p : V) := by
    have h := Module.Flat.isSMulRegular_of_isRegular (M := V) hpr
    exact isLeftRegular_iff_isRegular.mp fun x y he =>
      h (by simpa only [Algebra.smul_def, map_natCast] using he)
  let ev : Y →+* T := MvPolynomial.eval₂Hom (c.comp (algebraMap R B)) (fun j => w j.1 j.2)
  let e : U →+* T := Ideal.Quotient.lift J ev (by
    change Ideal.span (Set.range rel) ≤ RingHom.ker ev
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    simp only [rel, map_sub, map_pow, map_mul, map_natCast, sub_eq_zero]
    have hev (k : σ × ℕ) : ev (MvPolynomial.X k) = w k.1 k.2 := eval₂Hom_X' _ _ _
    rw [hev, hev, hpow])
  have hem (i : σ × ℕ) : e (q (MvPolynomial.X i)) = w i.1 i.2 := MvPolynomial.eval₂Hom_X' _ _ _
  let := (c.comp g).toAlgebra
  let ce : B →ₐ[P'] T := { toRingHom := c, commutes' := fun _ => rfl }
  have hec : e.comp f = c.comp g := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change e (f (MvPolynomial.C r)) = c (g (MvPolynomial.C r))
      rw [show f (MvPolynomial.C r) = q (MvPolynomial.C r) from MvPolynomial.eval₂Hom_C _ _ _]
      exact (MvPolynomial.eval₂Hom_C _ _ _).trans (congrArg c (MvPolynomial.aeval_C t r).symm)
    · intro i
      change e (f (MvPolynomial.X i)) = c (g (MvPolynomial.X i))
      rw [show f (MvPolynomial.X i) = xs i from MvPolynomial.eval₂Hom_X' _ _ _, hem, hw]
      exact congrArg c (MvPolynomial.aeval_X t i).symm
  let ue : U →ₐ[P'] T := { toRingHom := e, commutes' := RingHom.congr_fun hec }
  let v := Algebra.TensorProduct.lift ue ce (fun _ _ => Commute.all _ _)
  have hj (x : U) : v (j x) = e x := by
    change v (x ⊗ₜ[P'] 1) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have hk (x : B) : v (k x) = c x := by simp [v, k, ce]
  have hsur : Function.Surjective v := by
    apply RingHom.range_eq_top.mp
    apply hgen
    · rintro _ ⟨b, rfl⟩
      exact ⟨k b, hk b⟩
    · intro i n
      exact ⟨j (q (MvPolynomial.X (i, n))), (hj _).trans (hem _)⟩
  -- A power of p clears each tower variable, hence every element of the tensor product.
  let H := clearedSubring k p
  have hkH (b : B) : k b ∈ H := ⟨0, by rw [pow_zero, one_mul]; exact ⟨b, rfl⟩⟩
  have hcoeff (x : P') : j (f x) = k (g x) :=
    by
    change (algebraMap P' U x) ⊗ₜ[P'] 1 = 1 ⊗ₜ[P'] (algebraMap P' B x)
    simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  have hX (i : σ) (n : ℕ) : j (q (MvPolynomial.X (i, n))) ∈ H := by
    induction n with
    | zero =>
      have hh := hcoeff (MvPolynomial.X i)
      rw [show f (MvPolynomial.X i) = q (MvPolynomial.X (i, 0)) from MvPolynomial.eval₂Hom_X' _ _ _] at hh
      exact hh.symm ▸ hkH _
    | succ n ih =>
      have hr : q (rel (i, n)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_, rfl⟩)
      have hh := congrArg j hr
      simp only [rel, map_sub, map_pow, map_mul, map_natCast, map_zero, sub_eq_zero] at hh
      obtain ⟨d, hd⟩ := H.pow_mem ih p
      exact ⟨d+1, by rwa [pow_succ, mul_assoc, ← hh]⟩
  have hjH (b : U) : j b ∈ H := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction z using MvPolynomial.induction_on with
    | C r =>
      have hh := hcoeff (MvPolynomial.C r)
      rw [show f (MvPolynomial.C r) = q (MvPolynomial.C r) from MvPolynomial.eval₂Hom_C _ _ _] at hh
      exact hh.symm ▸ hkH _
    | add x y hx hy => rw [map_add, map_add]; exact H.add_mem hx hy
    | mul_X x i hx => rw [map_mul, map_mul]; exact H.mul_mem hx (hX i.1 i.2)
  have hclear (z : V) : z ∈ H := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      have h : (a ⊗ₜ[P'] (1:B)) * ((1:U) ⊗ₜ[P'] b) ∈ H := H.mul_mem (hjH a) (hkH b)
      simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h
    | add x y hx hy => exact H.add_mem hx hy
  have hinj : Function.Injective v := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨n, b, hb⟩ := hclear z
    have he := congrArg v hb
    rw [hk, map_mul, map_pow, map_natCast, hz, mul_zero] at he
    have hb0 := hc (he.trans (map_zero c).symm)
    rw [hb0, map_zero] at hb
    exact (hreg.left.pow n).mul_left_eq_zero_iff.mp hb.symm
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  obtain ⟨a, rfl⟩ := hsur x
  obtain ⟨b, rfl⟩ := hsur y
  exact congrArg v (hreg.left (hinj (by simpa only [map_mul, map_natCast] using hxy)))
end
section
open TauCeti DeltaRing IsLocalization

/-- Denominators that reduce to a power of the chart element modulo p. -/
private def coordinateDenoms {B : Type*} [CommRing B] (p : ℕ) (g : B) : Submonoid B :=
  let q := Ideal.Quotient.mk (Ideal.span {(p : B)})
  (Submonoid.powers (q g)).comap q

private theorem coordinateDenoms_self {B : Type*} [CommRing B] (p : ℕ) (g : B) :
    g ∈ coordinateDenoms p g := Submonoid.mem_powers _

/-- Enlarging the denominators by elements congruent to powers of g modulo p detects
p-torsion on the original principal open. -/
private theorem regular_away_of_coordinateDenoms {B T : Type*} [CommRing B] [CommRing T]
    (p : ℕ) (g : B) (c : B →+* T)
    (h : IsRegular (p : Localization ((coordinateDenoms p g).map c))) :
    IsRegular (p : Localization.Away (c g)) := by
  let M := coordinateDenoms p g
  let S := M.map c
  let V := Localization.Away (c g)
  let W := Localization S
  let l := algebraMap T V
  have hle : Submonoid.powers (c g) ≤ S :=
    Submonoid.powers_le.mpr ⟨g, coordinateDenoms_self _ _, rfl⟩
  let := localizationAlgebraOfSubmonoidLe V W _ _ hle
  have := localization_isScalarTower_of_submonoid_le V W _ _ hle
  have := isLocalization_of_submonoid_le V W _ _ hle
  apply isLeftRegular_iff_isRegular.mp
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro z hz
  have he := congrArg (algebraMap V W) hz
  rw [map_mul, map_natCast, map_zero] at he
  have hzero := h.left.mul_left_eq_zero_iff.mp he
  obtain ⟨⟨_, u, ⟨s, hs, rfl⟩, rfl⟩, hu⟩ :=
    (IsLocalization.map_eq_zero_iff (S.map l) W z).mp hzero
  let q := Ideal.Quotient.mk (Ideal.span {(p : B)})
  obtain ⟨n, hn⟩ := (show q s ∈ Submonoid.powers (q g) from hs)
  have hh : q (g^n) = q s := (map_pow _ _ _).trans hn
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hh)
  have hh' := congrArg (l.comp c) hr
  simp only [map_sub, map_mul, map_pow, map_natCast, RingHom.comp_apply] at hh'
  have hgz : (l (c g)) ^ n * z = 0 := by
    change l (c s) * z = 0 at hu
    calc
      _ = (l (c s) + (p : V) * l (c r)) * z := by rw [← hh']; ring
      _ = 0 := by rw [add_mul, hu, mul_right_comm, hz, zero_mul, zero_add]
  exact ((IsLocalization.Away.algebraMap_isUnit (c g) (S := V)).pow n).mul_right_eq_zero.mp hgz

end
section
open TauCeti DeltaRing IsLocalization

private def clearBy {T : Type*} [CommRing T] (M : Submonoid T) (S : Subring T)
    (hM : ∀ r ∈ M, r ∈ S) : Subring T where
  carrier := {z | ∃ s : M, s.val * z ∈ S}
  one_mem' := ⟨1, by simp⟩
  zero_mem' := ⟨1, by simp⟩
  neg_mem' := by rintro z ⟨s, hs⟩; exact ⟨s, by rw [mul_neg]; exact S.neg_mem hs⟩
  add_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s * t, ?_⟩
    change s.val * t.val * (x + y) ∈ S
    convert S.add_mem (S.mul_mem (hM _ t.property) hs) (S.mul_mem (hM _ s.property) ht) using 1
    ring
  mul_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s * t, ?_⟩
    change s.val * t.val * (x * y) ∈ S
    convert S.mul_mem hs ht using 1
    ring

private theorem delta_clearBy {T : Type*} [CommRing T] (p : ℕ) [Fact p.Prime] [DeltaRing p T]
    (M : Submonoid T) (S : Subring T) (hM : ∀ r ∈ M, r ∈ S)
    (hφ : ∀ r ∈ M, frobenius p T r ∈ M) (hS : ∀ z ∈ S, delta p z ∈ S)
    (z : T) (hz : z ∈ clearBy M S hM) : delta p z ∈ clearBy M S hM := by
  obtain ⟨s, hs⟩ := hz
  refine ⟨⟨s.val^p * frobenius p T s.val, M.mul_mem (M.pow_mem s.property _) (hφ _ s.property)⟩, ?_⟩
  have hd := delta_mul_frobenius (p := p) z s.val
  have hr : s.val^p * frobenius p T s.val * delta p z =
      s.val^p * delta p (s.val*z) - (s.val*z)^p * delta p s.val := by
    rw [mul_comm s.val z, hd, mul_pow]
    ring
  exact hr ▸ S.sub_mem (S.mul_mem (S.pow_mem (hM _ s.property) p) (hS _ hs))
    (S.mul_mem (S.pow_mem hs p) (hS _ (hM _ s.property)))

/-- On inverting a Frobenius-stable set of coefficients, the towers of the chosen
equations generate if their numerators generate the ideal after inverting g. -/
private theorem cleared_divisions_generate {B P' T σ : Type*} [CommRing B] [CommRing P'] [CommRing T]
    (p : ℕ) [Fact p.Prime] [DeltaRing p T] (q : P' →+* B) (c : B →+* T)
    (M : Submonoid T) (hM : ∀ s ∈ M, s ∈ c.range) (hφM : ∀ s ∈ M, frobenius p T s ∈ M)
    (K J : Ideal P') (b : K →+ T)
    (hmul : ∀ (r : P') (x : K), b (r • x) = frobenius p T (c (q r)) * b x)
    (hker : J ≤ K) (hJ : ∀ x : K, x.val ∈ J → b x ∈ c.range)
    (hδ : ∀ r : B, delta p (c r) ∈ c.range)
    (hgen : ∀ H : Subring T, c.range ≤ H → (∀ x, b x ∈ H) →
      (∀ z ∈ H, delta p z ∈ H) → H = ⊤)
    (g : P') (hg : c (q g) ∈ M) (x : σ → K)
    (hx : ∀ y ∈ K, ∃ n : ℕ, g ^ n * y ∈ J ⊔ Ideal.span (Set.range fun i => (x i).val)) :
    letI := c.toAlgebra
    let v (i : σ) := divisions (p := p) (c (q (x i).val)) (b (x i))
    let S := Algebra.adjoin B (Set.range fun j : σ × ℕ => (v j.1 j.2).1)
    ∀ z : T, ∃ s : M, s.val * z ∈ S := by
  let := c.toAlgebra
  let v (i : σ) := divisions (p := p) (c (q (x i).val)) (b (x i))
  let S := Algebra.adjoin B (Set.range fun z : σ × ℕ => (v z.1 z.2).1)
  have hv (i : σ) (n : ℕ) : (v i n).1 ∈ S := Algebra.subset_adjoin ⟨(i, n), rfl⟩
  have hcoeff : c.range ≤ S.toSubring := by rintro _ ⟨z, rfl⟩; exact S.algebraMap_mem z
  have hb0 (i : σ) : b (x i) ∈ S := by
    have hv1 : b (x i) - delta p (c (q (x i).val)) ∈ S := hv i 1
    simpa only [sub_add_cancel] using S.add_mem hv1 (hcoeff (hδ (q (x i).val)))
  have hbv (i : σ) (n : ℕ) : (v i n).2 ∈ S := by
    induction n with
    | zero => exact hb0 i
    | succ n ih => exact S.mul_mem (S.pow_mem (S.natCast_mem p) _) (S.pow_mem ih _)
  have hst : ∀ z ∈ S, delta p z ∈ S := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨⟨i, n⟩, rfl⟩ := hz
      have he : (v i (n + 1)).1 = (v i n).2 - delta p (v i n).1 := rfl
      have h := S.sub_mem (hbv i n) (he ▸ hv i (n + 1))
      rwa [sub_sub_self] at h
    | algebraMap r => exact hcoeff (hδ r)
    | add z y hz hy hd he =>
      rw [delta_add]
      have h := map_addCorrection S.val (⟨z, hz⟩ : S) (⟨y, hy⟩ : S) (p := p)
      exact S.add_mem (S.add_mem hd he) (h ▸ Subtype.property _)
    | mul z y hz hy hd he =>
      rw [delta_mul]
      exact S.add_mem (S.add_mem (S.mul_mem (S.pow_mem hz _) he) (S.mul_mem (S.pow_mem hy _) hd))
        (S.mul_mem (S.mul_mem (S.natCast_mem _) hd) he)
  let hMS := fun r hr => hcoeff (hM r hr)
  let D' := clearBy M S.toSubring hMS
  have hSD : S.toSubring ≤ D' := fun z hz => ⟨1, by simpa only [Submonoid.coe_one, one_mul] using hz⟩
  have hφmem (r : P') : frobenius p T (c (q r)) ∈ S := by
    rw [frobenius_apply]
    exact S.add_mem (S.pow_mem (S.algebraMap_mem _) _) (S.mul_mem (S.natCast_mem p) (hcoeff (hδ _)))
  let good : Ideal P' :=
    { carrier := {r | ∃ hr : r ∈ K, b ⟨r, hr⟩ ∈ D'}
      zero_mem' := ⟨K.zero_mem, by simpa only [show (⟨0, K.zero_mem⟩ : K) = 0 from rfl, map_zero] using D'.zero_mem⟩
      add_mem' := by
        rintro r z ⟨hr, hr'⟩ ⟨hz, hz'⟩
        exact ⟨K.add_mem hr hz, (b.map_add ⟨r, hr⟩ ⟨z, hz⟩).symm ▸ D'.add_mem hr' hz'⟩
      smul_mem' := by
        rintro r z ⟨hz, hz'⟩
        exact ⟨K.mul_mem_left _ hz, (hmul r ⟨z, hz⟩).symm ▸ D'.mul_mem (hSD (hφmem _)) hz'⟩ }
  have hle : J ⊔ Ideal.span (Set.range fun i => (x i).val) ≤ good := by
    refine sup_le (fun r hr => ⟨hker hr, hSD (hcoeff (hJ _ hr))⟩) (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨(x i).property, hSD (hb0 i)⟩
  have hball (z : K) : b z ∈ D' := by
    obtain ⟨n, hn⟩ := hx z z.property
    obtain ⟨_, hz⟩ := hle hn
    have he := hmul (g^n) z
    rw [map_pow, map_pow, map_pow] at he
    obtain ⟨s, hs⟩ := (show (frobenius p T (c (q g)))^n * b z ∈ D' from he ▸ hz)
    exact ⟨⟨s.val * (frobenius p T (c (q g)))^n, M.mul_mem s.property (M.pow_mem (hφM _ hg) n)⟩,
      by simpa only [mul_assoc] using hs⟩
  have htop := hgen D' (hcoeff.trans hSD) hball (delta_clearBy p M S.toSubring hMS hφM hst)
  exact fun z => (show z ∈ D' from htop ▸ trivial)
end
section
open TauCeti DeltaRing IsLocalization

private theorem lift_coordinate_equations {P' B σ : Type*} [CommRing P'] [CommRing B]
    (q : P' →+* B) (hq : Function.Surjective q) (K : Ideal P') (J : Ideal B)
    (hK : K = J.comap q) (g : P') (t : σ → Localization.Away (q g))
    (ht : J.map (algebraMap B _) = Ideal.span (Set.range t)) :
    ∃ (x : σ → K) (s : σ → Submonoid.powers (q g)),
      (∀ i, t i * algebraMap B _ (s i).val = algebraMap B _ (q (x i).val)) ∧
      ∀ y ∈ K, ∃ n : ℕ, g ^ n * y ∈ RingHom.ker q ⊔ Ideal.span (Set.range fun i => (x i).val) := by
  classical
  let V := Localization.Away (q g)
  let k := algebraMap B V
  have hm (i : σ) : t i ∈ J.map k := ht ▸ Ideal.subset_span ⟨i, rfl⟩
  choose v hv using fun i => (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (q g)) V).mp (hm i)
  choose r hr using fun i => hq (v i).1.val
  let x (i : σ) : K := ⟨r i, hK ▸ (show q (r i) ∈ J from hr i ▸ (v i).1.property)⟩
  let s (i : σ) := (v i).2
  have he (i : σ) : t i * k (s i).val = k (q (x i).val) := (hv i).trans (congrArg k (hr i).symm)
  refine ⟨x, s, he, ?_⟩
  let L := Ideal.span (Set.range fun i => (x i).val)
  have hle : J.map k ≤ (L.map q).map k := by
    rw [ht]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units V (s i))).mp
    rw [he]
    exact Ideal.mem_map_of_mem k (Ideal.mem_map_of_mem q (Ideal.subset_span ⟨i, rfl⟩))
  intro y hy
  have hy' : y ∈ J.comap q := hK ▸ hy
  have hm := hle (Ideal.mem_map_of_mem k hy')
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (q g)) V _ _).mp hm
  refine ⟨n, ?_⟩
  have hmem : g^n * y ∈ (L.map q).comap q := by simpa only [Ideal.mem_comap, map_mul, map_pow] using hn
  rwa [Ideal.comap_map_of_surjective _ hq, sup_comm] at hmem

end
section
open TauCeti DeltaRing IsLocalization
/-- Lift the flat coordinates to numerators, construct their division towers, and descend
prime cancellation from the Frobenius-stable localization to the given principal open. -/
private theorem regular_from_local_coordinates {R P' B T σ : Type*} [CommRing R] [CommRing P']
    [CommRing B] [Algebra R B] [CommRing T] (p : ℕ) [Fact p.Prime] [DeltaRing p T]
    (hp : IsRegular (p : R)) (q : P' →+* B) (hq : Function.Surjective q)
    (K : Ideal P') (J : Ideal B) (hK : K = J.comap q)
    (c : B →+* T) (hc : Function.Injective c) (b : K →+ T)
    (hb : ∀ x : K, frobenius p T (c (q x.val)) = p * b x)
    (hmul : ∀ (r : P') (x : K), b (r • x) = frobenius p T (c (q r)) * b x)
    (hJ : ∀ x : K, x.val ∈ RingHom.ker q → b x ∈ c.range)
    (hδ : ∀ r : B, delta p (c r) ∈ c.range)
    (hgen : ∀ H : Subring T, c.range ≤ H → (∀ x, b x ∈ H) →
      (∀ z ∈ H, delta p z ∈ H) → H = ⊤)
    (g : B) (t : σ → Localization.Away g)
    (ht : J.map (algebraMap B _) = Ideal.span (Set.range t))
    (hflat : (MvPolynomial.aeval t : MvPolynomial σ R →ₐ[R] Localization.Away g).toRingHom.Flat) :
    IsRegular (p : Localization.Away (c g)) := by
  obtain ⟨g, rfl⟩ := hq g
  let M := coordinateDenoms p (q g)
  let V := Localization M
  let W := Localization (M.map c)
  let V₀ := Localization.Away (q g)
  let k := algebraMap B V
  let l := algebraMap T W
  let e : V →+* W := IsLocalization.map W c M.le_comap_map
  have he (r : B) : e (k r) = l (c r) := IsLocalization.map_eq M.le_comap_map r
  obtain ⟨x, s, hs, hspan⟩ := lift_coordinate_equations q hq K J hK g t ht
  have hle : Submonoid.powers (q g) ≤ M := Submonoid.powers_le.mpr (coordinateDenoms_self _ _)
  let := localizationAlgebraOfSubmonoidLe V₀ V _ _ hle
  have := localization_isScalarTower_of_submonoid_le V₀ V _ _ hle
  have := isLocalization_of_submonoid_le V₀ V _ _ hle
  let m := algebraMap V₀ V
  let a := k.comp q
  have hmk (z : B) : m (algebraMap B V₀ z) = k z := (IsScalarTower.algebraMap_apply B V₀ V z).symm
  let us (i : σ) := (IsLocalization.map_units V (⟨(s i).val, hle (s i).property⟩ : M)).unit
  have hrescale (i : σ) : m (t i) * (us i).val = a (x i).val := by
    change m (t i) * k (s i).val = k (q (x i).val)
    exact (congrArg (m (t i) * ·) (hmk _).symm).trans
      ((map_mul m _ _).symm.trans ((congrArg m (hs i)).trans (hmk _)))
  have hmflat : m.Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat V (M.map (algebraMap B V₀)))
  let := ((algebraMap B V).comp (algebraMap R B)).toAlgebra
  have hfl : (MvPolynomial.aeval (fun i => m (t i)) : MvPolynomial σ R →ₐ[R] V).toRingHom.Flat := by
    have heq : (MvPolynomial.aeval (fun i => m (t i)) : MvPolynomial σ R →ₐ[R] V).toRingHom =
        m.comp (MvPolynomial.aeval t : MvPolynomial σ R →ₐ[R] V₀).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
        change k (algebraMap R B r) = m (MvPolynomial.aeval t (MvPolynomial.C r))
        rw [MvPolynomial.aeval_C]
        exact (hmk (algebraMap R B r)).symm
      · intro i
        exact (MvPolynomial.aeval_X _ i).trans (congrArg m (MvPolynomial.aeval_X t i).symm)
    exact heq ▸ hflat.comp hmflat
  let v (i : σ) := divisions (p := p) (c (q (x i).val)) (b (x i))
  let u (i : σ) : Wˣ := Units.map e.toMonoidHom (us i)
  let w (i : σ) (n : ℕ) := (↑((u i)⁻¹) : W) ^ (p^n) * l (v i n).1
  have hw0 (i : σ) : w i 0 = e (m (t i)) := by
    change (↑((u i)⁻¹) : W) ^ (p^0) * l (c (q (x i).val)) = _
    rw [pow_zero, pow_one, ← he]
    change _ * e (a (x i).val) = _
    rw [← hrescale, map_mul]
    change _ * (e (m (t i)) * (u i).val) = _
    rw [mul_left_comm, Units.inv_mul, mul_one]
  have hpow (i : σ) (n : ℕ) : w i n ^ p = (p : W) * w i (n + 1) := by
    have h := congrArg l (divisions_spec _ _ (hb (x i)) n).2
    simp only [map_pow, map_mul, map_natCast] at h
    change (_ * l (v i n).1)^p = (p : W) * (_ * l (v i (n + 1)).1)
    rw [mul_pow, ← pow_mul, show (l (v i n).1)^p = _ from h, mul_left_comm, pow_succ]
  apply regular_away_of_coordinateDenoms
  apply regular_of_coordinate_towers p hp (fun i => m (t i)) hfl e
    (IsLocalization.map_injective_of_injective M V W hc) w hw0 hpow
  intro H hcH hwH
  have hvl (i : σ) (n : ℕ) : l (v i n).1 ∈ H := by
    have hm := H.mul_mem (H.pow_mem (hcH ⟨(us i).val, rfl⟩) (p^n)) (hwH i n)
    change (u i).val^(p^n) * ((↑((u i)⁻¹) : W)^(p^n) * l (v i n).1) ∈ H at hm
    rwa [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul] at hm
  have hMc : ∀ s ∈ M.map c, s ∈ c.range := fun _ ⟨r, _, hr⟩ => ⟨r, hr⟩
  have hφM : ∀ s ∈ M.map c, frobenius p T s ∈ M.map c := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨d, hd⟩ := hδ r
    refine ⟨r^p + p * d, ?_, ?_⟩
    · let π := Ideal.Quotient.mk (Ideal.span {(p : B)})
      have hpπ : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      change π (r^p + p * d) ∈ Submonoid.powers (π (q g))
      rw [map_add, map_pow, map_mul, hpπ, zero_mul, add_zero]
      exact (Submonoid.powers _).pow_mem hr p
    · rw [map_add, map_pow, map_mul, map_natCast, hd, frobenius_apply]
  have hker : RingHom.ker q ≤ K := by
    intro r hr
    rw [hK]
    change q r ∈ J
    rw [RingHom.mem_ker.mp hr]
    exact J.zero_mem
  have hclear := cleared_divisions_generate p q c (M.map c) hMc hφM K (RingHom.ker q) b
    hmul hker hJ hδ hgen g ⟨_, coordinateDenoms_self _ _, rfl⟩ x hspan
  let := c.toAlgebra
  let S := Algebra.adjoin B (Set.range fun j : σ × ℕ => (v j.1 j.2).1)
  have hS (z : T) (hz : z ∈ S) : l z ∈ H := by
    induction hz using Algebra.adjoin_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact hvl i.1 i.2
    | algebraMap r => exact hcH ⟨k r, he r⟩
    | add _ _ _ _ h k => rw [map_add]; exact H.add_mem h k
    | mul _ _ _ _ h k => rw [map_mul]; exact H.mul_mem h k
  have hcancel (s : M) (z : W) (hz : l (c s.val) * z ∈ H) : z ∈ H := by
    let hu := IsLocalization.map_units V s
    have hm := H.mul_mem (hcH (show e (↑hu.unit⁻¹ : V) ∈ e.range from ⟨_, rfl⟩)) hz
    have hunit : e (↑hu.unit⁻¹ : V) * l (c s.val) = 1 := by
      exact (congrArg (e (↑hu.unit⁻¹ : V) * ·) ((congrArg e hu.unit_spec).trans (he s.val)).symm).trans
        ((map_mul e _ _).symm.trans ((congrArg e hu.unit.inv_mul).trans (map_one e)))
    rwa [← mul_assoc, hunit, one_mul] at hm
  have hlH (r : T) : l r ∈ H := by
    obtain ⟨⟨_, s, hs, rfl⟩, hr⟩ := hclear r
    apply hcancel ⟨s, hs⟩
    exact map_mul l _ _ ▸ hS _ hr
  apply top_unique
  intro z _
  obtain ⟨⟨r, ⟨_, s, hs, rfl⟩⟩, hr⟩ := IsLocalization.surj (M.map c) z
  apply hcancel ⟨s, hs⟩
  change z * l (c s) = l r at hr
  rw [mul_comm, hr]
  exact hlH r
end

end

section
open TauCeti DeltaRing
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {G : GlobalPrism A}
    (N : Normalization G) (L : LambdaAlgebra G B) (K : Ideal B) (p : Nat.Primes)

private theorem prime_fraction_properties :
    let F := N.primeFractions L K p
    (∀ x ∈ K, N.fraction L p x ∈ F) ∧
      ∀ z ∈ F, (N.localizedDelta L p).delta z ∈ F := by
  let S := Localization (N.primeDenoms B p)
  let F := N.primeFractions L K p
  have mem {x : S} (h : ∀ H : Subalgebra B S, (∀ x ∈ K, N.fraction L p x ∈ H) ∧
      (∀ z ∈ H, (N.localizedDelta L p).delta z ∈ H) → x ∈ H) : x ∈ F := by
    exact Algebra.mem_sInf.mpr h
  refine ⟨fun x hx => mem (fun H h => h.1 x hx), ?_⟩
  intro x hx
  exact mem (fun H h => h.2 x ((show F ≤ H from sInf_le h) hx))

private theorem prime_scalar_delta (x : A) :
    (N.localizedDelta L p).delta
      (algebraMap B (Localization (N.primeDenoms B p)) (algebraMap A B x)) =
    algebraMap B _ (algebraMap A B (canonicalDelta G.lambda p x)) := by
  let S := Localization (N.primeDenoms B p)
  let i := algebraMap B S
  have hus : IsUnit (p.val : S) := by
    simpa only [map_natCast] using IsLocalization.map_units S
      (⟨(p.val : B), (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms B p)
        (Submonoid.mem_powers _)⟩ : N.primeDenoms B p)
  have h := (N.existsUnique_localizedDelta L p).exists.choose_spec (algebraMap A B x)
  have ha : L.lambda.adams p.val (algebraMap A B x) = algebraMap A B (G.phi p x) := by
    rw [GlobalPrism.phi, G.special.coe_adamsRingHom]
    simp only [PreLambdaStructure.adams_eq_aeval_lambdaAdamsPoly, L.map_lambda]
    exact (MvPolynomial.comp_aeval_apply (fun i : ℕ => G.lambda.lambda (i + 1) x)
      (IsScalarTower.toAlgHom ℤ A B) _).symm
  apply hus.mul_left_cancel
  symm
  rw [ha, GlobalPrism.phi, G.special.coe_adamsRingHom,
    adams_eq_pow_add_delta G.lambda G.special p x] at h
  simpa only [map_add, map_mul, map_pow, map_natCast, add_right_inj] using h

private theorem delta_base_mem (N : Normalization G) {x : A} (hx : x ∈ G.I) : canonicalDelta G.lambda p x ∈ G.I := by
  let q := Ideal.Quotient.mk G.I
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have he := congrArg q (adams_eq_pow_add_delta G.lambda G.special p x)
  have hφ : q (G.lambda.adams p.val x) = 0 := by
    rw [← G.special.coe_adamsRingHom p.property.ne_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (N.adams_I p.val p.property.ne_zero (Ideal.mem_map_of_mem _ hx))
  rw [hφ, map_add, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_pow p.property.ne_zero,
    zero_add, map_mul, map_natCast, ← nsmul_eq_mul] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((nsmul_eq_zero_iff_right p.property.ne_zero).mp he.symm)

/-- The reductions of the actual fractions are additive and Frobenius-semilinear in
the numerator. They generate the fibre as a delta algebra over the coefficients. -/
private theorem prime_fibre_generators :
    let F := N.primeFractions L K p
    let i := algebraMap B F
    let H := G.I.map (i.comp (algebraMap A B))
    let q := Ideal.Quotient.mk H
    let c := q.comp i
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∃ dT : DeltaRing p.val (F ⧸ H), letI := dT
      ∃ b : K →+ F ⧸ H,
        (∀ x : K, frobenius p.val _ (c x) = p.val * b x) ∧
        (∀ (r : B) (x : K), b (r • x) = frobenius p.val _ (c r) * b x) ∧
        (∀ x : K, x.val ∈ G.I.map (algebraMap A B) → b x ∈ c.range) ∧
        (∀ r : B, delta p.val (c r) ∈ c.range) ∧
        (∀ D' : Subring (F ⧸ H), c.range ≤ D' → (∀ x, b x ∈ D') →
          (∀ z ∈ D', delta p.val z ∈ D') → D' = ⊤) := by
  let S := Localization (N.primeDenoms B p)
  let F := N.primeFractions L K p
  let : Fact p.val.Prime := ⟨p.property⟩
  let : DeltaRing p.val S := N.localizedDelta L p
  have hS := (prime_fraction_properties N L K p).2
  let : DeltaRing p.val F := DeltaRing.subring F.toSubring hS
  let i := algebraMap B F
  let ca := i.comp (algebraMap A B)
  let H := G.I.map ca
  let q := Ideal.Quotient.mk H
  let c := q.comp i
  have hδ (x : A) : delta p.val (ca x) = ca (canonicalDelta G.lambda p x) :=
    Subtype.ext ((coe_delta_subring F.toSubring hS (ca x)).trans (prime_scalar_delta N L p x))
  have hstable : ∀ z ∈ H, delta p.val z ∈ H := by
    have he : H = Ideal.span (ca '' (G.I : Set A)) := by rw [← Ideal.map_span, Ideal.span_eq]
    rw [he, forall_delta_mem_span_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [hδ, ← he]
    exact Ideal.mem_map_of_mem ca (delta_base_mem p N hx)
  let : DeltaRing p.val (F ⧸ H) := DeltaRing.quotient H hstable
  have hq : IsDeltaMap p.val q := isDeltaMap_quotient_mk hstable
  let f := L.special.adamsRingHom p.property.ne_zero
  let d := algebraMap A B (N.d p)
  let k := algebraMap B S
  have hu : IsUnit (k d) := IsLocalization.map_units S
    (⟨d, (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms B p)
      (Submonoid.subset_closure ⟨0, rfl⟩)⟩ : N.primeDenoms B p)
  have hf (r : B) : k d * N.fraction L p r = k (f r) := by
    rw [Normalization.fraction, Localization.mk_eq_mk', L.special.coe_adamsRingHom]
    exact IsLocalization.mk'_spec' S _ _
  have hφ (r : B) : frobenius p.val F (i r) = i (f r) := by
    apply Subtype.ext
    refine ((isDeltaMap_subtype_subring F.toSubring hS).map_frobenius (i r)).trans ?_
    change frobenius p.val S (k r) = k (L.special.adamsRingHom p.property.ne_zero r)
    rw [L.special.coe_adamsRingHom]
    exact (frobenius_apply _).trans ((N.existsUnique_localizedDelta L p).exists.choose_spec r).symm
  let bF : K →+ F :=
    { toFun := fun x => ⟨N.fraction L p x, (prime_fraction_properties N L K p).1 x x.property⟩
      map_zero' := Subtype.ext (hu.mul_left_cancel (by change k d * N.fraction L p 0 = k d * 0; rw [hf, map_zero, map_zero, mul_zero]))
      map_add' := fun x y => Subtype.ext (hu.mul_left_cancel (by
        change k d * N.fraction L p (x.val+y.val) = k d * (_ + _)
        rw [mul_add, hf, hf, hf, map_add, map_add])) }
  let b := q.toAddMonoidHom.comp bF
  have hsm (r : B) (x : K) : b (r • x) = frobenius p.val _ (c r) * b x := by
    change q (bF (r • x)) = frobenius p.val _ (q (i r)) * q (bF x)
    rw [← hq.map_frobenius, hφ, ← map_mul]
    apply congrArg q
    apply Subtype.ext
    apply hu.mul_left_cancel
    change k d * N.fraction L p (r * x.val) = k d * (k (f r) * N.fraction L p x)
    rw [hf, map_mul, map_mul, mul_left_comm, hf]
  have hd : q (ca (N.d p)) = (p.val : F ⧸ H) := by
    have h := Ideal.Quotient.eq.mp ((N.residue p).trans (map_natCast _ _).symm)
    have hh := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem ca h)
    simpa only [map_sub, map_natCast, sub_eq_zero] using hh
  refine ⟨inferInstance, b, ?_, hsm, ?_, ?_, ?_⟩
  · intro x
    change frobenius p.val _ (q (i x.val)) = p.val * q (bF x)
    rw [← hq.map_frobenius, hφ, ← hd, ← map_mul]
    exact congrArg q (Subtype.ext (hf x).symm)
  · intro x hx
    have hdvd : f x.val ∈ Ideal.span {d} := by
      have hle : G.I.map (algebraMap A B) ≤ (Ideal.span {d}).comap f := by
        apply Ideal.map_le_iff_le_comap.mpr
        intro a ha
        have ha' : G.phi p a ∈ Ideal.span {N.d p} := N.generates p ▸ G.map_I_le p (Ideal.mem_map_of_mem _ ha)
        obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp ha'
        have he : f (algebraMap A B a) = algebraMap A B (G.phi p a) := by
          rw [L.special.coe_adamsRingHom, GlobalPrism.phi, G.special.coe_adamsRingHom]
          simp only [PreLambdaStructure.adams_eq_aeval_lambdaAdamsPoly, L.map_lambda]
          exact (MvPolynomial.comp_aeval_apply (fun i : ℕ => G.lambda.lambda (i + 1) a)
            (IsScalarTower.toAlgHom ℤ A B) _).symm
        exact Ideal.mem_span_singleton.mpr ⟨_, he.trans ((congrArg (algebraMap A B) hv).trans (map_mul _ _ _))⟩
      exact hle hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hdvd
    exact ⟨y, congrArg q (Subtype.ext (hu.mul_left_cancel (by
      change k d * k y = k d * N.fraction L p x
      rw [hf, hy, map_mul])))⟩
  · intro r
    refine ⟨canonicalDelta L.lambda p r, (hq.map_delta _).symm ▸ congrArg q (Subtype.ext ?_)⟩
    have hun : IsUnit (p.val : S) := by
      simpa only [map_natCast] using IsLocalization.map_units S
        (⟨(p.val : B), (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms B p)
          (Submonoid.mem_powers _)⟩ : N.primeDenoms B p)
    refine Eq.trans ?_ (coe_delta_subring F.toSubring hS (i r)).symm
    change k (canonicalDelta L.lambda p r) = delta p.val (k r)
    apply hun.mul_left_cancel
    have h := (N.existsUnique_localizedDelta L p).exists.choose_spec r
    simpa only [k, S, adams_eq_pow_add_delta L.lambda L.special p r, map_add, map_mul, map_pow, map_natCast,
      add_right_inj] using h
  · intro D' hc hb hs
    let U : Subalgebra B F := {D'.comap q with algebraMap_mem' := fun r => hc ⟨r, rfl⟩}
    have hle : F ≤ U.map F.val := by
      apply sInf_le
      refine ⟨fun x hx => ⟨bF ⟨x, hx⟩, hb ⟨x, hx⟩, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨delta p.val z, ?_, coe_delta_subring F.toSubring hS z⟩
      change q (delta p.val z) ∈ D'
      rw [hq.map_delta]
      exact hs _ hz
    apply top_unique
    intro z _
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y', hy', hy⟩ := hle y.property
    exact (Subtype.ext hy : y' = y) ▸ hy'

private theorem prime_fibre_towers :
    let F := N.primeFractions L K p
    let c := (algebraMap B F).comp (algebraMap A B)
    let q := Ideal.Quotient.mk (G.I.map c)
    ∃ w : K → ℕ → F ⧸ G.I.map c,
      (∀ x, w x 0 = q (algebraMap B F x.val)) ∧
      ∀ x j, w x j ^ p.val = (p.val : F ⧸ G.I.map c) * w x (j+1) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨dT, b, hb, _, _, _, _⟩ := prime_fibre_generators N L K p
  let := dT
  exact ⟨fun x j => (divisions (p := p.val) _ (b x) j).1,
    fun _ => rfl, fun x j => (divisions_spec _ _ (hb x) j).2⟩

end

section
open DividedPowers
private def prime_to_fraction {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {G : GlobalPrism A} (N : Normalization G) (L : LambdaAlgebra G B) (K : Ideal B) (p : Nat.Primes) :
    N.primeFractions L K p →+* N.fractions L K :=
  ((N.includeLocalization p).comp (N.primeFractions L K p).val.toRingHom).codRestrict
    (N.fractions L K).toSubring (fun y => Algebra.subset_adjoin (Set.mem_iUnion.mpr
      ⟨p, y.val, y.property, rfl⟩))

private theorem prime_to_fraction_coeff {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {G : GlobalPrism A} (N : Normalization G) (L : LambdaAlgebra G B) (K : Ideal B) (p : Nat.Primes)
    (x : B) : prime_to_fraction N L K p (algebraMap B _ x) = algebraMap B _ x := by
  apply Subtype.ext
  change N.includeLocalization p (algebraMap B (Localization (N.primeDenoms B p)) x) = algebraMap B _ x
  exact IsLocalization.map_eq (N.primeDenoms_le («P» := B) p) x

private theorem towers_in_range {A B R : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {G : GlobalPrism A} (N : Normalization G) (L : LambdaAlgebra G B) (K : Ideal B)
    [CommRing R] [HasUniqueDiv R] {J : Ideal R} (γ : DividedPowers J) (q : N.envelope L K →+* R)
    (hc : ∀ a ∈ G.I, q (algebraMap B _ (algebraMap A B a)) = 0)
    (x : K) (hx : q (algebraMap B _ x.val) ∈ J) (p : Nat.Primes) (j : ℕ) :
    PrimePowerEnvelope.pdTower γ p.val (q (algebraMap B _ x.val)) j ∈ q.range := by
  let Fp := N.primeFractions L K p
  let F := N.fractions L K
  let c := (algebraMap B Fp).comp (algebraMap A B)
  let g := (algebraMap F (AdicCompletion (N.fractionIdeal L K) F)).comp (prime_to_fraction N L K p)
  have hg (y : B) : g (algebraMap B Fp y) = algebraMap B (N.envelope L K) y := by
    change (algebraMap F _) (prime_to_fraction N L K p _) = _
    rw [prime_to_fraction_coeff]
    exact (IsScalarTower.algebraMap_apply B F (AdicCompletion (N.fractionIdeal L K) F) y).symm
  have hI : G.I.map c ≤ RingHom.ker (q.comp g) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact (congrArg q (hg (algebraMap A B a))).trans (hc a ha)
  let t := Ideal.Quotient.lift (G.I.map c) (q.comp g) hI
  obtain ⟨w, hw, hpow⟩ := prime_fibre_towers N L K p
  let v := PrimePowerEnvelope.pdTower γ p.val (q (algebraMap B _ x.val))
  have he (k : ℕ) : t (w x k) = v k := by
    induction k with
    | zero => rw [hw]; exact congrArg q (hg x.val)
    | succ k ih =>
      apply nsmul_right_injective p.property.ne_zero
      simp only [nsmul_eq_mul]
      have hh := congrArg t (hpow x k)
      simp only [map_pow, map_mul, map_natCast] at hh
      exact hh.symm.trans ((congrArg (· ^ p.val) ih).trans (PrimePowerEnvelope.pdTower_pow
        γ p.property.pos hx k))
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := G.I.map c) (w x j)
  exact ⟨g b, (congrArg t hb).trans (he j)⟩

private theorem pd_lift_bot {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B : Type u} [CommRing B] {i : K →+* B} {J : Ideal B} {hle : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hle) (T : DividedPowerRing.{u})
    (j : B →+* T) (hj : J.map j ≤ T.ideal) :
    ∃ v : DPMorphism Q.object.dividedPowers T.dividedPowers,
      v.toRingHom.comp Q.algebraMap.toRingHom = j := by
  let base : DPMorphism K.dividedPowers T.dividedPowers := .mk'
    (IsDPMorphism.on_span K.dividedPowers T.dividedPowers (hK.trans Ideal.span_empty.symm)
      (f := j.comp i) (fun _ h => h.elim) (fun _ h => h.elim))
  let t := IdealPair.Hom.ofRingHom (I := J) (J := T.ideal) j hj
  let v := (Q.homEquiv T base).symm ⟨t, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  exact ⟨v.val, congrArg IdealPair.Hom.toRingHom ((Q.homEquiv_apply T base v).symm.trans
    (congrArg Subtype.val ((Q.homEquiv T base).apply_symm_apply _)))⟩

private theorem pd_range_top {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B : Type u} [CommRing B] {i : K →+* B} {J : Ideal B} {hle : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hle) (hfg : J.FG) (S : Subring Q.object)
    (hc : ∀ b, Q.algebraMap.toRingHom b ∈ S)
    (hd : ∀ b ∈ J, ∀ n, Q.object.dividedPowers.dpow n (Q.algebraMap.toRingHom b) ∈ S) :
    ∀ y, y ∈ S := by
  let T := dividedPowerEnvelope (botDPRing B) (RingHom.id B) J
    ((Ideal.map_bot (f := RingHom.id B)).le.trans bot_le)
  obtain ⟨g, hg⟩ := pd_lift_bot hK Q T.object T.algebraMap.toRingHom T.algebraMap.ideal_comp
  obtain ⟨v, hv⟩ := pd_lift_bot rfl T Q.object Q.algebraMap.toRingHom Q.algebraMap.ideal_comp
  have he : v.comp g = DPMorphism.id _ := by
    apply hom_ext_pd Q
    change v.toRingHom.comp (g.toRingHom.comp Q.algebraMap.toRingHom) = Q.algebraMap.toRingHom
    rw [hg, hv]
  obtain ⟨m, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  have hx' : J = (botDPRing B).ideal ⊔ Ideal.span (Set.range x) := by
    change J = ⊥ ⊔ Ideal.span (Set.range x)
    rw [bot_sup_eq]
    exact hx.symm
  have h := PrimePowerEnvelope.envelope_generated (botDPRing B) T x hx' (S.comap v.toRingHom)
    (fun b => by
      change (v.toRingHom.comp T.algebraMap.toRingHom) b ∈ S
      rw [hv]
      exact hc b) (fun j n => by
      have hj : x j ∈ J := hx ▸ Ideal.subset_span (Set.mem_range_self j)
      show v.toRingHom (T.object.dividedPowers.dpow n (T.algebraMap.toRingHom (x j))) ∈ S
      rw [← v.dpow_comp _ (T.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hj))]
      change Q.object.dividedPowers.dpow n ((v.toRingHom.comp T.algebraMap.toRingHom) _) ∈ S
      rw [hv]
      exact hd (x j) hj n)
  intro y
  have hy : v.toRingHom (g.toRingHom y) ∈ S := h _
  have he' : v.toRingHom (g.toRingHom y) = y := RingHom.congr_fun (congrArg DPMorphism.toRingHom he) y
  exact he' ▸ hy

private def primeSaturation {B : Type*} [CommRing B] (S : Subring B) (p : Nat.Primes) : Subring B where
  carrier := {z | ∃ k : ℕ, ¬p.val ∣ k ∧ (k : B) * z ∈ S}
  zero_mem' := ⟨1, p.property.not_dvd_one, by simpa only [mul_zero] using S.zero_mem⟩
  one_mem' := ⟨1, p.property.not_dvd_one, by simpa only [Nat.cast_one, mul_one] using S.one_mem⟩
  neg_mem' := by
    rintro x ⟨k,hk,hx⟩
    exact ⟨k,hk, by simpa only [mul_neg] using S.neg_mem hx⟩
  add_mem' := by
    rintro x y ⟨k,hk,hx⟩ ⟨l,hl,hy⟩
    refine ⟨k*l, fun h => (p.property.dvd_mul.mp h).elim hk hl, ?_⟩
    rw [Nat.cast_mul, show (k : B)*l*(x+y) = l*(k*x)+k*(l*y) by ring]
    exact S.add_mem (S.mul_mem (natCast_mem S _) hx) (S.mul_mem (natCast_mem S _) hy)
  mul_mem' := by
    rintro x y ⟨k,hk,hx⟩ ⟨l,hl,hy⟩
    refine ⟨k*l, fun h => (p.property.dvd_mul.mp h).elim hk hl, ?_⟩
    rw [Nat.cast_mul, mul_mul_mul_comm]
    exact S.mul_mem hx hy

private theorem dpow_mem_range {B : Type*} [CommRing B] {J : Ideal B} (γ : DividedPowers J)
    (S : Subring B) (x : B) (hx : x ∈ J)
    (hw : ∀ p : Nat.Primes, ∀ j, PrimePowerEnvelope.pdTower γ p.val x j ∈ S) (n : ℕ) :
    γ.dpow n x ∈ S := by
  let y := γ.dpow n x
  let H : Ideal ℤ := S.toAddSubgroup.toIntSubmodule.comap (LinearMap.toSpanSingleton ℤ B y)
  let a := Submodule.IsPrincipal.generator H
  have hI := Ideal.span_singleton_generator H
  by_contra hnot
  have hnu : ¬ IsUnit a := fun ha => hnot (by
    have h1 : (1 : ℤ) ∈ H := H.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem H) ha ▸ Submodule.mem_top
    change (1 : ℤ) • y ∈ S at h1
    rwa [one_smul] at h1)
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (fun h => hnu (Int.isUnit_iff_natAbs_eq.mpr h))
  let ℓ : Nat.Primes := ⟨p,hp⟩
  have hm := PrimePowerEnvelope.dpow_mem_of_tower γ ℓ (RingHom.id _) (primeSaturation S ℓ)
    (fun k hk z hz => by
      obtain ⟨l,hl,hh⟩ := hz
      exact ⟨l*k, fun h => (hp.dvd_mul.mp h).elim hl hk, by simpa only [Nat.cast_mul, mul_assoc] using hh⟩)
    hx (fun j => ⟨1,hp.not_dvd_one, by simpa only [Nat.cast_one, one_mul, RingHom.id_apply] using hw ℓ j⟩) n 0
  obtain ⟨k,hk,hky⟩ := hm
  have hkH : (k : ℤ) ∈ H := by
    change (k : ℤ) • y ∈ S
    change (k : B) * y ∈ S at hky
    simpa only [zsmul_eq_mul, Int.cast_natCast] using hky
  exact hk (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd.mpr hpa).trans
    (Ideal.mem_span_singleton.mp (hI.symm ▸ hkH))))
end

section

/-- The prime-power towers in the fraction algebra lift the divided powers of every diagonal
equation. -/
private theorem fibre_comparison_surjective [Smooth f] : Function.Surjective (C.reduction a N) := by
  let Q := C.pdEnvelope a
  let K := C.kernel a
  let L := C.polynomialLambda a N
  let q := C.reduction a N
  let qP : P →+* P₀ := MvPolynomial.map (Ideal.Quotient.mk G.I)
  let K₀ := RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U) (fun j : ι => j.2.val))
  have hq : q.comp (C.polynomialMap a N) = ρP := (C.reduction_exists a N).exists.choose_spec
  have hs : Function.Surjective qP := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hkill (x : A) (hx : x ∈ G.I) : q (C.polynomialMap a N (algebraMap A P x)) = 0 := by
    have he := RingHom.congr_fun hq (MvPolynomial.C x)
    change q (C.polynomialMap a N (MvPolynomial.C x)) = 0
    exact he.trans ((congrArg Q.algebraMap.toRingHom (MvPolynomial.map_C _ x)).trans (by
      exact (congrArg ((Q.algebraMap.toRingHom.comp (MvPolynomial.C : A₀ →+* P₀)))
        (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero _)))
  have : IsNoetherianRing A := N.noetherian
  have hfg : K₀.FG := IsNoetherian.noetherian K₀
  have hf : Module.Flat ℤ D := by
    have : IsAddTorsionFree A₀ := N.torsionFree
    have htf : HasUniqueDiv A₀ := ⟨fun _ hn x y h =>
      eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all x y) h⟩
    have hu := chart_pd_flat C a
    have he : Q.structureMap.toRingHom.comp (algebraMap ℤ A₀) = algebraMap ℤ D := Subsingleton.elim _ _
    apply RingHom.flat_algebraMap_iff.mp
    rw [← he]
    exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat ℤ A₀)).comp hu
  have := Module.isTorsionFree_int_iff_hasUniqueDiv.mp (Module.Flat.isTorsionFree (R := ℤ) (M := D))
  apply pd_range_top (K := botDPRing A₀) rfl Q hfg q.range
  · intro z
    obtain ⟨x, rfl⟩ := hs z
    exact ⟨_, RingHom.congr_fun hq x⟩
  · intro z hz n
    obtain ⟨x, rfl⟩ := hs z
    have hx : x ∈ K := (MvPolynomial.eval₂Hom_map_hom (Ideal.Quotient.mk G.I)
      (fun i : ι => i.2.val) (openScalars f C.U) x).symm.trans hz
    apply dpow_mem_range _ _ _ (Q.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hz)) _ n
    intro p j
    have hmem := Q.algebraMap.ideal_comp (Ideal.mem_map_of_mem Q.algebraMap.toRingHom hz)
    have he := RingHom.congr_fun hq x
    change q (C.polynomialMap a N x) = Q.algebraMap.toRingHom (qP x) at he
    rw [← he]
    exact towers_in_range N L K Q.object.dividedPowers q hkill ⟨x,hx⟩ (he.symm ▸ hmem) p j

private theorem regular_quotient_completion {B : Type*} [CommRing B] (I : Ideal B) (hI : I.FG)
    (p : ℕ) (hr : IsRegular (p : B ⧸ I)) :
    IsRegular (p : AdicCompletion I B ⧸ I.map (algebraMap B (AdicCompletion I B))) := by
  let q := AdicCompletion.evalₐ I 1
  let J := I.map (algebraMap B (AdicCompletion I B))
  have he : RingHom.ker q.toRingHom = J := by
    exact (AdicCompletion.ker_evalₐ_eq_map_powTC hI 1).trans (congrArg (Ideal.map _) (pow_one I))
  let k := Ideal.Quotient.lift J q.toRingHom he.ge
  have hk : Function.Injective k := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (he ▸ (show y ∈ RingHom.ker q.toRingHom from hx))
  let e := Ideal.quotEquivOfEq (pow_one I)
  have hr' : IsRegular (p : B ⧸ I ^ 1) := by
    apply isLeftRegular_iff_isRegular.mp
    intro x y hh
    apply e.injective
    apply hr.left
    simpa only [map_mul, map_natCast] using congrArg e hh
  apply isLeftRegular_iff_isRegular.mp
  intro x y hh
  apply hk
  apply hr'.left
  simpa only [map_mul, map_natCast] using congrArg k hh

private theorem int_flat_of_prime_regular {B : Type*} [CommRing B]
    (h : ∀ p : Nat.Primes, IsRegular (p.val : B)) : Module.Flat ℤ B := by
  have hall (n : ℕ) : n ≠ 0 → IsRegular (n : B) := by
    induction n using Nat.recOnMul with
    | zero => exact fun hn => (hn rfl).elim
    | one => exact fun _ => by rw [Nat.cast_one]; exact isRegular_one
    | prime p hp => exact fun _ => h ⟨p,hp⟩
    | mul a b ha hb =>
      intro hn
      rw [Nat.cast_mul]
      exact (ha (left_ne_zero_of_mul hn)).mul (hb (right_ne_zero_of_mul hn))
  have : HasUniqueDiv B := ⟨fun {n} hn x y hxy => (hall n hn).left
    (by simpa only [nsmul_eq_mul] using hxy)⟩
  infer_instance

private theorem prime_clears {A B R : Type*} [CommRing A] [CommRing B] [Algebra A B] [CommRing R]
    {G : GlobalPrism A} (N : Normalization G) (L : LambdaAlgebra G B) (K : Ideal B) (p : Nat.Primes)
    (f : N.primeFractions L K p →+* R) (c : B →+* R) (hc : f.comp (algebraMap B _) = c)
    (hd : ∀ j, c (algebraMap A B (N.denom p j)) = (p.val : R)) (z : N.primeFractions L K p) :
    ∃ (n : ℕ) (b : B), (p.val : R)^n * f z = c b := by
  have hm : N.primeDenoms B p ≤ (Submonoid.powers (p.val : R)).comap c := by
    rw [Normalization.primeDenoms]
    refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
    · change c (p.val : B) ∈ Submonoid.powers (p.val : R)
      rw [map_natCast]
      exact Submonoid.mem_powers _
    · rintro _ ⟨j,rfl⟩
      change c (algebraMap A B (N.denom p j)) ∈ Submonoid.powers (p.val : R)
      rw [hd]
      exact Submonoid.mem_powers _
  obtain ⟨⟨b,s⟩,hs⟩ := IsLocalization.surj (N.primeDenoms B p) z.val
  have h : z * algebraMap B _ s.val = algebraMap B _ b := Subtype.ext hs
  obtain ⟨n,hn⟩ := hm s.property
  change (p.val : R) ^ n = c s.val at hn
  refine ⟨n,b,?_⟩
  rw [hn, ← RingHom.congr_fun hc s.val, ← RingHom.congr_fun hc b, RingHom.comp_apply,
    RingHom.comp_apply, mul_comm, ← map_mul, h]

/-- A prime cancels on the full fibre if it cancels on its single-prime factor and the rational
specialization detects coefficients. -/
private theorem prime_regular_global {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {G : GlobalPrism A} (N : Normalization G) (L : LambdaAlgebra G B) (K : Ideal B)
    (p : Nat.Primes) (V : Type*) [CommRing V] (u : N.primeFractions L K p →+* V)
    (hu : Function.Surjective u) (hpV : IsRegular (p.val : V))
    (hdV : ∀ j, u (algebraMap B _ (algebraMap A B (N.denom p j))) = (p.val : V))
    (R : Type*) [CommRing R] (q : N.fractions L K →+* R) (hq : Function.Surjective q)
    (hd : ∀ ℓ j, q (algebraMap B _ (algebraMap A B (N.denom ℓ j))) = (ℓ.val : R))
    (v : V →+* R) (hv : v.comp u = q.comp (prime_to_fraction N L K p))
    (hc : ∀ b : B, (p.val : R) * q (algebraMap B _ b) = 0 → u (algebraMap B _ b) = 0) :
    IsRegular (p.val : R) := by
  let F := N.fractions L K
  let c := q.comp (algebraMap B F)
  have hcoef (b : B) : v (u (algebraMap B _ b)) = c b :=
    (RingHom.congr_fun hv _).trans (congrArg q (prime_to_fraction_coeff N L K p b))
  have hvr (z : V) (hz : (p.val : R) * v z = 0) : z = 0 := by
    obtain ⟨z,rfl⟩ := hu z
    obtain ⟨n,b,he⟩ := prime_clears N L K p u _ rfl hdV z
    change (p.val : V)^n * u z = u (algebraMap B _ b) at he
    have hzero : (p.val : R) * c b = 0 := by
      rw [← hcoef, ← he, map_mul, map_pow, map_natCast, mul_left_comm, hz, mul_zero]
    apply (hpV.pow n).left
    exact he.trans ((hc b hzero).trans (mul_zero _).symm)
  let H := primeSaturation v.range p
  have hH (x : R) : x ∈ H := by
    obtain ⟨x,rfl⟩ := hq x
    have hincl (z : F) : q z ∈ H := by
      obtain ⟨z,hz⟩ := z
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        obtain ⟨_,⟨ℓ,rfl⟩,y,hy,rfl⟩ := hz
        let z' : N.primeFractions L K ℓ := ⟨y,hy⟩
        let i := prime_to_fraction N L K ℓ
        have hh : q (i z') ∈ H := by
          by_cases h : ℓ = p
          · subst ℓ
            exact ⟨1,p.property.not_dvd_one,by rw [Nat.cast_one,one_mul]; exact ⟨_, RingHom.congr_fun hv z'⟩⟩
          · have hi : (q.comp i).comp (algebraMap B _) = c :=
              RingHom.ext fun x => congrArg q (prime_to_fraction_coeff N L K ℓ x)
            obtain ⟨j,b,hb⟩ := prime_clears N L K ℓ (q.comp i) c hi (hd ℓ) z'
            have hne : ¬ p.val ∣ ℓ.val ^ j := by
              intro hdvd
              exact h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property ℓ.property).mp
                (p.property.dvd_of_dvd_pow hdvd)).symm)
            exact ⟨ℓ.val ^ j, hne, ⟨_, (hcoef b).trans (by simpa only [Nat.cast_pow, RingHom.comp_apply] using hb.symm)⟩⟩
        exact hh
      | algebraMap b =>
        exact ⟨1,p.property.not_dvd_one,by rw [Nat.cast_one,one_mul]; exact ⟨_,hcoef b⟩⟩
      | add x y hx hy h₁ h₂ =>
        change q ((⟨x,hx⟩ : F) + ⟨y,hy⟩) ∈ H
        rw [map_add]
        exact H.add_mem h₁ h₂
      | mul x y hx hy h₁ h₂ =>
        change q ((⟨x,hx⟩ : F) * ⟨y,hy⟩) ∈ H
        rw [map_mul]
        exact H.mul_mem h₁ h₂
    exact hincl x
  apply isLeftRegular_iff_isRegular.mp
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro x hx
  obtain ⟨k,hk,z,hz⟩ := hH x
  have hzx : (k : R) * x = 0 := hz.symm.trans ((congrArg v (hvr z (by
    rw [hz, mul_left_comm, hx, mul_zero]))).trans (map_zero _))
  have hcop : IsCoprime (p.val : ℤ) (k : ℤ) := by
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using (p.property.coprime_iff_not_dvd.mpr hk))
  obtain ⟨a,b,he⟩ := hcop.map (Int.castRingHom R)
  simp only [map_natCast] at he
  calc
    x = (a * p.val + b * k) * x := by rw [he,one_mul]
    _ = 0 := by rw [add_mul,mul_assoc,mul_assoc,hx,hzx,mul_zero,mul_zero,zero_add]

private theorem quotient_coeff_mem_aux {B T B₀ : Type u} [CommRing B] [CommRing T] [CommRing B₀]
    [Module.Flat ℤ B₀] (i : B →+* T) (qP : B →+* B₀) (I : Ideal B)
    (hker : RingHom.ker qP = I) (f₀ : T →+* ℚ ⊗[ℤ] B₀)
    (hcoeff : f₀.comp i = Algebra.TensorProduct.includeRight.toRingHom.comp qP)
    (p : Nat.Primes) (b : B) (hb : (p.val : T ⧸ I.map i) * Ideal.Quotient.mk _ (i b) = 0) :
    b ∈ I := by
  let e : B₀ →+* ℚ ⊗[ℤ] B₀ := Algebra.TensorProduct.includeRight.toRingHom
  have hinj : Function.Injective e := Module.Flat.tensorProduct_mk_injective ℤ B₀ ℚ
  have h₀ : I.map i ≤ RingHom.ker f₀ := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hcoeff, ← hker]
    exact fun x hx => (congrArg e (RingHom.mem_ker.mp hx)).trans (map_zero e)
  let k := Ideal.Quotient.lift (I.map i) f₀ h₀
  have hh := congrArg k hb
  rw [map_mul, map_natCast, map_zero] at hh
  have hpoly : k (Ideal.Quotient.mk _ (i b)) = e (qP b) := RingHom.congr_fun hcoeff b
  rw [hpoly] at hh
  have hun : IsUnit (p.val : ℚ ⊗[ℤ] B₀) :=
    (map_natCast (algebraMap ℚ (ℚ ⊗[ℤ] B₀)) p.val) ▸
      ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero : (p.val : ℚ) ≠ 0)).map
        (algebraMap ℚ _))
  exact hker ▸ (show b ∈ RingHom.ker qP from hinj ((hun.mul_right_eq_zero.mp hh).trans (map_zero e).symm))

private theorem fraction_coefficient_mem {A B B₀ : Type u} [CommRing A] [CommRing B] [CommRing B₀]
    [Algebra A B] {G : GlobalPrism A} (N : Normalization G) (L : LambdaAlgebra G B) (K : Ideal B)
    (qP : B →+* B₀) (hker : RingHom.ker qP = G.I.map (algebraMap A B)) [Module.Flat ℤ B₀]
    (hd : ∀ p j, qP (algebraMap A B (N.denom p j)) = (p.val : B₀))
    (p : Nat.Primes) (b : B)
    (hb : (p.val : N.fractions L K ⧸ N.fractionIdeal L K) *
      Ideal.Quotient.mk _ (algebraMap B (N.fractions L K) b) = 0) :
    b ∈ G.I.map (algebraMap A B) := by
  let F := N.fractions L K
  let e : B₀ →+* ℚ ⊗[ℤ] B₀ := Algebra.TensorProduct.includeRight.toRingHom
  let hu := rational_denominators N qP e hd
  let S := Localization (N.allDenoms B)
  let t : S →+* ℚ ⊗[ℤ] B₀ := IsLocalization.lift (M := N.allDenoms B) hu
  have ht (x : B) : t (algebraMap B S x) = e (qP x) := IsLocalization.lift_eq hu x
  let f₀ := t.comp F.val.toRingHom
  have hcoeff : f₀.comp (algebraMap B F) = e.comp qP := RingHom.ext ht
  exact quotient_coeff_mem_aux (algebraMap B F) qP _ hker f₀ hcoeff p b hb

private theorem regular_fraction_fibre {A B B₀ : Type u} [CommRing A] [CommRing B] [CommRing B₀]
    [Algebra A B] {G : GlobalPrism A} (N : Normalization G) (L : LambdaAlgebra G B) (K : Ideal B)
    (qP : B →+* B₀) (hker : RingHom.ker qP = G.I.map (algebraMap A B)) [Module.Flat ℤ B₀]
    (hd : ∀ p j, qP (algebraMap A B (N.denom p j)) = (p.val : B₀))
    (hp : ∀ p : Nat.Primes, let Fp := N.primeFractions L K p
      IsRegular (p.val : Fp ⧸ G.I.map ((algebraMap B Fp).comp (algebraMap A B)))) :
    ∀ p : Nat.Primes, IsRegular (p.val : N.fractions L K ⧸ N.fractionIdeal L K) := by
  let F := N.fractions L K
  let J := N.fractionIdeal L K
  let c := (algebraMap B F).comp (algebraMap A B)
  let R := F ⧸ J
  let q := Ideal.Quotient.mk J
  have hJ : J = G.I.map c := Ideal.map_map _ _
  intro p
  let Fp := N.primeFractions L K p
  let c' := (algebraMap B Fp).comp (algebraMap A B)
  let u := Ideal.Quotient.mk (G.I.map c')
  let i := prime_to_fraction N L K p
  have hi (x : A) : i (c' x) = c x := prime_to_fraction_coeff N L K p (algebraMap A B x)
  have hcomp : i.comp c' = c := RingHom.ext hi
  have hH : (G.I.map c').map i ≤ J := (Ideal.map_map _ _).trans_le (hcomp ▸ hJ.ge)
  let v := Ideal.quotientMap J i (Ideal.map_le_iff_le_comap.mp hH)
  have hden (T : Type u) [CommRing T] (s : A →+* T) (hs : G.I ≤ RingHom.ker s) (ℓ : Nat.Primes) (j : ℕ) :
      s (N.denom ℓ j) = (ℓ.val : T) := by
    let b := Ideal.Quotient.lift G.I s hs
    exact (congrArg b (chart_denom_residue N ℓ j)).trans (map_natCast b _)
  refine prime_regular_global N L K p _ u Ideal.Quotient.mk_surjective (hp p) ?_ R q
    Ideal.Quotient.mk_surjective ?_ v rfl ?_
  · exact hden _ (u.comp c') (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)) p
  · exact hden _ (q.comp c) (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.symm ▸ Ideal.mem_map_of_mem c hx))
  · intro b hb
    have hmem := fraction_coefficient_mem N L K qP hker hd p b hb
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (Ideal.map_map (algebraMap A B) (algebraMap B Fp)) ▸ Ideal.mem_map_of_mem (algebraMap B Fp) hmem

private theorem flat_fibre_of_prime_factors
    (hp : ∀ p : Nat.Primes, let Fp := N.primeFractions (C.polynomialLambda a N) (C.kernel a) p
      IsRegular (p.val : Fp ⧸ G.I.map ((algebraMap P Fp).comp (algebraMap A P)))) :
    Module.Flat ℤ (E ⧸ G.I.map (algebraMap A E)) := by
  let L := C.polynomialLambda a N
  let K := C.kernel a
  let F := N.fractions L K
  let J := N.fractionIdeal L K
  let c := (algebraMap P F).comp (algebraMap A P)
  let qP := MvPolynomial.map (σ := ι) (Ideal.Quotient.mk G.I)
  have htf : IsAddTorsionFree A₀ := N.torsionFree
  have : HasUniqueDiv A₀ := ⟨fun _ hn x y h => eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all x y) h⟩
  have : Module.Flat ℤ P₀ := Module.Flat.trans ℤ A₀ P₀
  have hd (p : Nat.Primes) (j : ℕ) : qP (algebraMap A P (N.denom p j)) = (p.val : P₀) := by
    exact (MvPolynomial.map_C _ _).trans ((congrArg MvPolynomial.C (chart_denom_residue N p j)).trans
      (map_natCast _ _))
  have hker : RingHom.ker qP = G.I.map (algebraMap A P) :=
    (MvPolynomial.ker_map (Ideal.Quotient.mk G.I)).trans (congrArg (Ideal.map (algebraMap A P)) Ideal.mk_ker)
  have hpR := regular_fraction_fibre N L K qP hker hd hp
  have hJ : J = G.I.map c := Ideal.map_map _ _
  have hfg : J.FG := hJ ▸ G.locallyPrincipal.fg.map c
  let g := algebraMap F (AdicCompletion J F)
  have hcomp : g.comp c = algebraMap A E := by
    change (algebraMap F (AdicCompletion J F)).comp ((algebraMap P F).comp (algebraMap A P)) = _
    rw [← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq P F (AdicCompletion J F)]
    rfl
  have he : J.map g = G.I.map (algebraMap A E) :=
    (congrArg (Ideal.map g) hJ).trans ((Ideal.map_map _ _).trans (congrArg (Ideal.map · G.I) hcomp))
  apply int_flat_of_prime_regular
  intro p
  exact (congrArg (fun H : Ideal E => IsRegular (p.val : E ⧸ H)) he).mp
    (regular_quotient_completion J hfg p.val (hpR p))

/-- Test prime cancellation on flat-coordinate opens. On opens defined by equations, the first
division relation already kills prime torsion. -/
private theorem regular_on_coordinate_cover {K : DividedPowerRing.{u}} {B T : Type u}
    [CommRing B] [CommRing T] [Algebra K B] (J : Ideal B) (c : B →+* T)
    (hc : HasLocalFlatCoordinates (A := K) J) (p : ℕ)
    (hdiv : ∀ x ∈ J, (p : T) ∣ c x ^ p)
    (hlocal : ∀ g ∈ flatCoordinateElements (A := K) J, IsRegular (p : Localization.Away (c g))) :
    IsRegular (p : T) := by
  apply isLeftRegular_iff_isRegular.mp
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro z hz
  change z ∈ (⊥ : Ideal T)
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem (⊥ : Ideal T)
    (c '' (flatCoordinateElements (A := K) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top])
  rintro ⟨_, g, hg, rfl⟩
  rcases hg with hg | hg
  · let V := Localization.Away (c g)
    have h := congrArg (algebraMap T V) hz
    rw [map_mul, map_natCast, map_zero] at h
    have hzero := (isLeftRegular_iff_right_eq_zero_of_mul.mp (hlocal g hg).left) _ h
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (c g)) V z).mp hzero
    exact ⟨n, hn⟩
  · obtain ⟨y, hy⟩ := hdiv g hg
    exact ⟨p, show c g ^ p * z = 0 by rw [hy, mul_comm (p : T) y, mul_assoc, hz, mul_zero]⟩

private theorem prime_regular_zero_ideal {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {G : GlobalPrism A} (N : Normalization G) (L : LambdaAlgebra G B) (K : Ideal B)
    (p : Nat.Primes) (hI : G.I = ⊥) :
    let F := N.primeFractions L K p
    IsRegular (p.val : F ⧸ G.I.map ((algebraMap B F).comp (algebraMap A B))) := by
  let S := Localization (N.primeDenoms B p)
  let F := N.primeFractions L K p
  let c := (algebraMap B F).comp (algebraMap A B)
  have hp : IsUnit (p.val : S) := by
    simpa only [map_natCast] using IsLocalization.map_units S
      (⟨(p.val : B), (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms B p)
        (Submonoid.mem_powers _)⟩ : N.primeDenoms B p)
  have hF : IsRegular (p.val : F) := isLeftRegular_iff_isRegular.mp fun x y h =>
    Subtype.ext (hp.mul_left_cancel (show (p.val : S) * x.val = p.val * y.val from congrArg Subtype.val h))
  have he : G.I.map c = ⊥ := by rw [hI, Ideal.map_bot]
  let e := (Ideal.quotEquivOfEq he).trans (RingEquiv.quotientBot F)
  apply isLeftRegular_iff_isRegular.mp
  intro x y h
  apply e.injective
  apply hF.left
  simpa only [map_mul, map_natCast] using congrArg e h

section
private theorem fraction_regular_of_flat_coordinates
    {A B B₀ R : Type u} {σ : Type*} [CommRing A] [CommRing B] [Algebra A B] [CommRing B₀] [CommRing R]
    [Algebra R B₀] [Module.Flat ℤ B₀] {G : GlobalPrism A} (N : Normalization G) (L : LambdaAlgebra G B)
    (K : Ideal B) (J : Ideal B₀) (π : B →+* B₀) (hsur : Function.Surjective π)
    (hker : RingHom.ker π = G.I.map (algebraMap A B)) (hK : K = J.comap π)
    (hd : ∀ (ℓ : Nat.Primes) j, π (algebraMap A B (N.denom ℓ j)) = (ℓ.val : B₀))
    (p : Nat.Primes) (hp : IsRegular (p.val : R)) (g : B₀) (t : σ → Localization.Away g)
    (ht : J.map (algebraMap B₀ _) = Ideal.span (Set.range t))
    (hflat : (MvPolynomial.aeval t : MvPolynomial σ R →ₐ[R] Localization.Away g).toRingHom.Flat) :
    let F := N.primeFractions L K p
    let i := algebraMap B F
    let H := G.I.map (i.comp (algebraMap A B))
    ∀ c : B₀ →+* F ⧸ H, c.comp π = (Ideal.Quotient.mk H).comp i →
      IsRegular (p.val : Localization.Away (c g)) := by
  intro F i H c hc
  let q := Ideal.Quotient.mk H
  have hcomp (z : B) : c (π z) = q (i z) := RingHom.congr_fun hc z
  let e : B₀ →+* ℚ ⊗[ℤ] B₀ := Algebra.TensorProduct.includeRight.toRingHom
  have hu (s : N.primeDenoms B p) : IsUnit ((e.comp π) s.val) :=
    rational_denominators N π e hd ⟨s.val, N.primeDenoms_le («P» := B) p s.property⟩
  let k : Localization (N.primeDenoms B p) →+* ℚ ⊗[ℤ] B₀ := IsLocalization.lift (M := N.primeDenoms B p) hu
  have hk (r : B) : k (algebraMap B (Localization (N.primeDenoms B p)) r) = e (π r) :=
    IsLocalization.lift_eq hu r
  let ev : F →+* ℚ ⊗[ℤ] B₀ := k.comp F.val.toRingHom
  have hev : ev.comp i = e.comp π := RingHom.ext hk
  have hinc : Function.Injective c := by
    apply (injective_iff_map_eq_zero c).mpr
    intro z hz
    obtain ⟨r, rfl⟩ := hsur z
    apply RingHom.mem_ker.mp
    rw [hker]
    apply quotient_coeff_mem_aux i π _ hker ev hev p r
    rw [show (G.I.map (algebraMap A B)).map i = H from Ideal.map_map _ _]
    change (p.val : F ⧸ H) * q (i r) = 0
    rw [← hcomp, hz, mul_zero]
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨dT, b, hb, hm, hJ, hδ, hgen⟩ := prime_fibre_generators N L K p
  let : TauCeti.DeltaRing p.val (F ⧸ H) := dT
  have hrange : (q.comp i).range = c.range := by
    rw [← hc]
    ext z
    exact ⟨fun ⟨y, hy⟩ => ⟨π y, hy⟩, fun ⟨y, hy⟩ => by
      obtain ⟨r, rfl⟩ := hsur y
      exact ⟨r, hy⟩⟩
  refine regular_from_local_coordinates p.val hp π hsur K J hK c hinc b ?_ ?_ ?_ ?_ ?_ g t ht hflat
  · intro z
    rw [hcomp]
    exact hb z
  · intro r z
    rw [hcomp]
    exact hm r z
  · intro z hz
    exact hrange ▸ hJ z (hker ▸ hz)
  · intro r
    obtain ⟨y, rfl⟩ := hsur r
    rw [hcomp, ← hrange]
    exact hδ y
  · intro S hs
    exact hgen S (hrange.symm ▸ hs)
end

/-- On a flat-coordinate open of the smooth diagonal, multiplication by the chosen prime
is injective on the special fibre of its uncompleted single-prime fraction algebra. -/
private theorem prime_regular_coordinate_open [Smooth f] (_hI : G.I ≠ ⊥)
    (p : Nat.Primes) :
    let F := N.primeFractions (C.polynomialLambda a N) (C.kernel a) p
    let H := G.I.map ((algebraMap P F).comp (algebraMap A P))
    let qP := MvPolynomial.map (σ := ι) (Ideal.Quotient.mk G.I)
    let J := RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U) (fun i : ι => i.2.val))
    ∀ c : P₀ →+* F ⧸ H, c.comp qP = (Ideal.Quotient.mk H).comp (algebraMap P F) →
      ∀ g ∈ flatCoordinateElements (A := botDPRing A₀) (B := MvPolynomial ι (botDPRing A₀)) J,
        IsRegular (p.val : Localization.Away (c g)) := by
  let F := N.primeFractions (C.polynomialLambda a N) (C.kernel a) p
  let i := algebraMap P F
  let H := G.I.map (i.comp (algebraMap A P))
  let q := Ideal.Quotient.mk H
  let π : P →+* MvPolynomial ι (botDPRing A₀) := MvPolynomial.map (σ := ι) (Ideal.Quotient.mk G.I)
  let J : Ideal (MvPolynomial ι (botDPRing A₀)) := RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U) (fun j : ι => j.2.val))
  change ∀ c : P₀ →+* F ⧸ H, c.comp π = q.comp i →
    ∀ g ∈ flatCoordinateElements (A := botDPRing A₀) (B := MvPolynomial ι (botDPRing A₀)) J,
      IsRegular (p.val : Localization.Away (c g))
  intro c hc g hg
  obtain ⟨d, t, hflat, ht⟩ := hg
  rw [show (botDPRing A₀).ideal = ⊥ from rfl, Ideal.map_bot, bot_sup_eq] at ht
  have hsur : Function.Surjective π := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hK : C.kernel a = J.comap π := by
    apply Ideal.ext
    intro z
    exact (congrArg (· = 0) (MvPolynomial.eval₂Hom_map_hom (Ideal.Quotient.mk G.I)
      (fun j : ι => j.2.val) (openScalars f C.U) z)).symm.to_iff
  have hker : RingHom.ker π = G.I.map (algebraMap A P) :=
    (MvPolynomial.ker_map (Ideal.Quotient.mk G.I)).trans (congrArg (Ideal.map (algebraMap A P)) Ideal.mk_ker)
  have htf : IsAddTorsionFree (botDPRing A₀) := N.torsionFree
  have : HasUniqueDiv (botDPRing A₀) := ⟨fun _ hn x y h => eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all x y) h⟩
  have : Module.Flat ℤ (MvPolynomial ι (botDPRing A₀)) :=
    Module.Flat.trans ℤ (botDPRing A₀) (MvPolynomial ι (botDPRing A₀))
  have hd (ℓ : Nat.Primes) (j : ℕ) : π (algebraMap A P (N.denom ℓ j)) = (ℓ.val : P₀) :=
    (MvPolynomial.map_C _ _).trans ((congrArg MvPolynomial.C (chart_denom_residue N ℓ j)).trans
      (map_natCast _ _))
  have hr : IsRegular (p.val : botDPRing A₀) := isLeftRegular_iff_isRegular.mp fun x y he =>
    nsmul_right_injective p.property.ne_zero (by simpa only [nsmul_eq_mul] using he)
  exact fraction_regular_of_flat_coordinates N (C.polynomialLambda a N) (C.kernel a) J π hsur hker
    hK hd p hr g t ht hflat c hc

private theorem chart_prime_fibre_regular [Smooth f] (p : Nat.Primes) :
    let F := N.primeFractions (C.polynomialLambda a N) (C.kernel a) p
    IsRegular (p.val : F ⧸ G.I.map ((algebraMap P F).comp (algebraMap A P))) := by
  let L := C.polynomialLambda a N
  let K := C.kernel a
  by_cases hI : G.I = ⊥
  · exact prime_regular_zero_ideal N L K p hI
  let F := N.primeFractions L K p
  let i := algebraMap P F
  let H := G.I.map (i.comp (algebraMap A P))
  let q := Ideal.Quotient.mk H
  let qP := MvPolynomial.map (σ := ι) (Ideal.Quotient.mk G.I)
  let W := RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U) (fun j : ι => j.2.val))
  have hs : Function.Surjective qP := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker qP ≤ RingHom.ker (q.comp i) := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (i.comp (algebraMap A P)) hx)
  let c := qP.liftOfSurjective hs ⟨q.comp i,hker⟩
  have hc : c.comp qP = q.comp i := qP.liftOfSurjective_comp hs _
  refine regular_on_coordinate_cover (K := botDPRing A₀) (B := MvPolynomial ι (botDPRing A₀)) W c
    (chart_local_coordinates C a) p.val ?_
    (prime_regular_coordinate_open C a N hI p c hc)
  intro x hx
  obtain ⟨y, rfl⟩ := hs x
  have hy : y ∈ K := (MvPolynomial.eval₂Hom_map_hom (Ideal.Quotient.mk G.I)
    (fun j : ι => j.2.val) (openScalars f C.U) y).symm.trans hx
  obtain ⟨w, hw₀, hw⟩ := prime_fibre_towers N L K p
  have he : c (qP y) = w ⟨y, hy⟩ 0 :=
    (RingHom.congr_fun hc y).trans (hw₀ ⟨y, hy⟩).symm
  exact ⟨w ⟨y, hy⟩ 1, (congrArg (· ^ p.val) he).trans (hw ⟨y, hy⟩ 0)⟩

open DividedPowers in
/-- After integer torsion is excluded, the rational PD map detects the kernel of the special-fibre
comparison. -/
private theorem discrete_of_torsion_free [Smooth f]
    (ht : Module.Flat ℤ (E ⧸ G.I.map (algebraMap A E))) :
    ∃ e : (E ⧸ G.I.map (algebraMap A E)) ≃+* D,
      e.toRingHom.comp (Ideal.Quotient.mk _) = C.reduction a N := by
  classical
  let I := G.I.map (algebraMap A E)
  let B := E ⧸ I
  let q := Ideal.Quotient.mk I
  let red := C.reduction a N
  let Q := C.pdEnvelope a
  let c := q.comp (C.polynomialMap a N)
  let k := MvPolynomial.eval₂Hom (algebraMap A₀ B) (fun j : ι => c (MvPolynomial.X j))
  let qP := MvPolynomial.map (σ := ι) (Ideal.Quotient.mk G.I)
  have hk : k.comp qP = c := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change k (qP (MvPolynomial.C x)) = _
      rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
      rfl
    · intro j
      change k (qP (MvPolynomial.X j)) = _
      rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
  have hr : red.comp (C.polynomialMap a N) = ρP := (C.reduction_exists a N).exists.choose_spec
  have hI : I ≤ RingHom.ker red := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have he := RingHom.congr_fun hr (algebraMap A P x)
    exact he.trans ((chart_polynomial_reduction_scalar C a x).trans
      ((congrArg Q.structureMap.toRingHom (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero _)))
  let r := Ideal.Quotient.lift I red hI
  let inc : B →+* ℚ ⊗[ℤ] B := Algebra.TensorProduct.includeRight.toRingHom
  let T := DividedPowerRing.of (ℚ ⊗[ℤ] B) ⊤ (RatAlgebra.dividedPowers ⊤)
  obtain ⟨v,hv⟩ := pd_lift_bot (K := botDPRing A₀) rfl Q T (inc.comp k) le_top
  have hden (p : Nat.Primes) (j : ℕ) : c (algebraMap A P (N.denom p j)) = (p.val : B) := by
    have hs : ∀ x : A, c (algebraMap A P x) = algebraMap A₀ B (Ideal.Quotient.mk G.I x) := fun _ => rfl
    rw [hs, chart_denom_residue, map_natCast]
  have hu := rational_denominators N c inc hden
  have he : v.toRingHom.comp red = inc.comp q := by
    have huniq := fraction_completion_lift (N.fractions (C.polynomialLambda a N) (C.kernel a))
      (G.I.map (algebraMap A P)) (G.locallyPrincipal.fg.map _) 1 (inc.comp c)
      (by
        rw [pow_one, Ideal.map_le_iff_le_comap]
        intro x hx
        exact (congrArg inc (Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_map_of_mem (algebraMap A E) hx))).trans (map_zero inc)) hu
    apply huniq.unique _ rfl
    change v.toRingHom.comp (red.comp (C.polynomialMap a N)) = inc.comp c
    rw [hr]
    change (v.toRingHom.comp Q.algebraMap.toRingHom).comp qP = inc.comp c
    rw [hv]
    exact congrArg inc.comp hk
  have hi : Function.Injective inc := Module.Flat.tensorProduct_mk_injective ℤ B ℚ
  have hrinj : Function.Injective r := by
    intro x y h
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective y
    apply hi
    exact (RingHom.congr_fun he s).symm.trans ((congrArg v.toRingHom h).trans (RingHom.congr_fun he t))
  have hrsurj : Function.Surjective r := fun z => by
    obtain ⟨y,hy⟩ := fibre_comparison_surjective C a N z
    exact ⟨q y,hy⟩
  exact ⟨RingEquiv.ofBijective r ⟨hrinj,hrsurj⟩, rfl⟩

end

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Reduction identifies the ordinary degree-zero algebras. -/
theorem discrete_fibre [Smooth f] :
    ∃ e : (E ⧸ G.I.map (algebraMap A E)) ≃+* D,
      e.toRingHom.comp (Ideal.Quotient.mk _) = C.reduction a N := by
  exact discrete_of_torsion_free C a N (flat_fibre_of_prime_factors C a N (chart_prime_fibre_regular C a N))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The comparison from derived to ordinary extension of
scalars is invertible for the underlying A-module of E. -/
theorem discrete_derived [Smooth f] : Toric.reductionDiscrete G E := by
  exact normalized_envelope_discrete N (C.polynomialLambda a N) (C.kernel a)

section

open scoped Pointwise

private theorem flat_of_flat_fibre {S B : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [IsNoetherianRing S] {I : Ideal S} [IsAdicComplete I B]
    (hpr : I = ⊥ ∨ ∃ h : S, IsSMulRegular B h ∧ I = Ideal.span {h})
    (hf : Module.Flat (S ⧸ I) (B ⧸ I.map (algebraMap S B))) : Module.Flat S B := by
  rcases hpr with rfl | ⟨h, hreg, rfl⟩
  · let e := RingEquiv.quotientBot S
    let j := (Ideal.quotEquivOfEq (Ideal.map_bot (f := algebraMap S B))).trans (RingEquiv.quotientBot B)
    let q := algebraMap (S ⧸ (⊥ : Ideal S)) (B ⧸ (⊥ : Ideal S).map (algebraMap S B))
    have he : (j.toRingHom.comp q).comp e.symm.toRingHom = algebraMap S B := by ext x; rfl
    apply RingHom.flat_algebraMap_iff.mp
    rw [← he]
    exact (RingHom.Flat.of_bijective (f := e.symm.toRingHom) e.symm.bijective).comp
      ((RingHom.flat_algebraMap_iff.mpr hf).comp (RingHom.Flat.of_bijective j.bijective))
  · let J := (Ideal.span {h}).map (algebraMap S B)
    have : Module.Flat (S ⧸ Ideal.span {h}) (QuotSMulTop h B) := by
      apply Module.Flat.of_linearEquiv (M := B ⧸ J)
      apply LinearEquiv.extendScalarsOfSurjective (R := S) (S := S ⧸ Ideal.span {h})
        Ideal.Quotient.mk_surjective
      have he : h • (⊤ : Submodule S B) = J.restrictScalars S :=
        (Submodule.ideal_span_singleton_smul h ⊤).symm.trans (Ideal.smul_top_eq_map _)
      exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv S J)
    exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hreg

private theorem chart_flat_quotient [Smooth f] :
    Module.Flat A₀ (E ⧸ G.I.map (algebraMap A E)) := by
  obtain ⟨e, he⟩ := C.discrete_fibre a N
  have hp := (C.reduction_exists a N).exists.choose_spec
  let j := algebraMap A₀ (E ⧸ G.I.map (algebraMap A E))
  have h : e.toRingHom.comp j = (C.pdEnvelope a).structureMap.toRingHom := by
    apply Ideal.Quotient.ringHom_ext
    ext x
    have he' := RingHom.congr_fun he (algebraMap A E x)
    have hp' := RingHom.congr_fun hp (MvPolynomial.C x)
    change e (Ideal.Quotient.mk _ (algebraMap A E x)) = _
    refine he'.trans (hp'.trans ?_)
    exact (congrArg (C.pdEnvelope a).algebraMap.toRingHom (MvPolynomial.map_C _ _)).trans
      (RingHom.congr_fun (C.pdEnvelope a).algebraMap_comp _)
  have hj : e.symm.toRingHom.comp (C.pdEnvelope a).structureMap.toRingHom = j := by
    ext x
    exact (congrArg e.symm (RingHom.congr_fun h x).symm).trans (e.symm_apply_apply _)
  apply RingHom.flat_algebraMap_iff.mp
  change j.Flat
  rw [← hj]
  exact (chart_pd_flat C a).comp (RingHom.Flat.of_bijective e.symm.bijective)

end

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The local regular-immersion calculation gives
flatness of the uncompleted diagonal coefficient algebra over A. -/
theorem envelope_flat [Smooth f] : Module.Flat A E := by
  let F := N.fractions (C.polynomialLambda a N) (C.kernel a)
  let J := N.fractionIdeal (C.polynomialLambda a N) (C.kernel a)
  let c := algebraMap A F
  have hj : J = G.I.map c := by
    change (G.I.map (algebraMap A P)).map (algebraMap P F) = _
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq A P F]
  have hcomp : (algebraMap F (AdicCompletion J F)).comp c = algebraMap A E := by
    rw [show c = (algebraMap P F).comp (algebraMap A P) from IsScalarTower.algebraMap_eq A P F,
      ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq P F (AdicCompletion J F)]
    rfl
  have hmap : J.map (algebraMap F (AdicCompletion J F)) = G.I.map (algebraMap A E) := by
    exact (congrArg (Ideal.map (algebraMap F (AdicCompletion J F))) hj).trans
      ((Ideal.map_map _ _).trans (congrArg (fun g => G.I.map g) hcomp))
  have hfg : J.FG := hj ▸ G.locallyPrincipal.fg.map c
  have hcompl : IsAdicComplete (J.map (algebraMap F (AdicCompletion J F))) (AdicCompletion J F) :=
    (IsAdicComplete.map_algebraMap_iff J _).mpr (AdicCompletion.isAdicComplete hfg)
  have hEE : IsAdicComplete (G.I.map (algebraMap A E)) E :=
    Eq.mp (congrArg (fun I : Ideal E => IsAdicComplete I E) hmap) hcompl
  have : IsAdicComplete G.I E := (IsAdicComplete.map_algebraMap_iff G.I E).mp hEE
  have := N.noetherian
  apply flat_of_flat_fibre _ (chart_flat_quotient C a N)
  rcases N.principal with h | ⟨h, hh, hi⟩
  · exact Or.inl h
  refine Or.inr ⟨h, ?_, hi⟩
  let S := Localization (N.allDenoms P)
  have : Module.Flat A S := inferInstanceAs (Module.Flat A (Localization (N.allDenoms P)))
  have hr := Module.Flat.isSMulRegular_of_isRegular (M := S) (isLeftRegular_iff_isRegular.mp hh)
  have hF : IsLeftRegular (c h) := by
    intro x y hxy
    apply Subtype.ext
    apply hr
    have he : algebraMap A S h * (x : S) = algebraMap A S h * (y : S) := congrArg Subtype.val hxy
    simpa only [Algebra.smul_def] using he
  have hJ : J = Ideal.span {c h} := by rw [hj, hi, Ideal.map_span, Set.image_singleton]
  have hE := regular_completion hJ hF
  intro x y hxy
  apply hE
  have he : algebraMap F (AdicCompletion J F) (c h) = algebraMap A E h := RingHom.congr_fun hcomp h
  exact (congrArg (· * x) he).trans ((Algebra.smul_def h x).symm.trans
    (hxy.trans ((Algebra.smul_def h y).trans (congrArg (· * y) he.symm))))

section

open scoped Pointwise

private theorem reduced_kernel_le :
    (C.kernel a).map ρP ≤ (C.pdEnvelope a).object.ideal := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  apply (C.pdEnvelope a).algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  exact (MvPolynomial.eval₂Hom_map_hom (Ideal.Quotient.mk G.I)
    (fun i : ι => i.2.val) (openScalars f C.U) x).trans hx

private theorem reduced_order_le [Smooth f] (r : ℕ+) :
    (C.orderIdeal a N r).map (C.reduction a N) ≤
      (C.pdEnvelope a).object.dividedPowers.pdFiltration r.val := by
  let Q := C.pdEnvelope a
  let H := Q.object.dividedPowers.pdFiltration r.val
  let B := D ⧸ H
  let q := Ideal.Quotient.mk H
  let e : B →+* ℚ ⊗[ℤ] B := Algebra.TensorProduct.includeRight.toRingHom
  have : IsAddTorsionFree (botDPRing A₀) := N.torsionFree
  have : Module.Flat ℤ B := quotient_flat_coordinates (K := botDPRing A₀) rfl Q
    (chart_local_coordinates C a) r.val
  have hinj : Function.Injective e := Module.Flat.tensorProduct_mk_injective ℤ B ℚ
  have hk : (C.kernel a) ^ r.val ≤ RingHom.ker (q.comp ρP) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (Ideal.pow_right_mono (reduced_kernel_le C a) _).trans (Q.object.dividedPowers.pow_le_pdFiltration _)
  let b := Ideal.Quotient.lift _ (q.comp ρP) hk
  let j := (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) b.toIntAlgHom).toRingHom
  have hj : j.comp (C.polynomialJet a r) = e.comp (q.comp ρP) := by
    apply RingHom.ext
    intro x
    change (1 : ℚ) ⊗ₜ[ℤ] b (Ideal.Quotient.mk _ x) = _
    rfl
  have heq : j.comp (C.rationalJet a N r) = (e.comp q).comp (C.reduction a N) := by
    have huniq := fraction_completion_lift (N.fractions (C.polynomialLambda a N) (C.kernel a))
      (G.I.map (algebraMap A P)) (G.locallyPrincipal.fg.map _) r.val
      (j.comp (C.polynomialJet a r))
      (fun x hx => (congrArg j (jet_kills_base C a r hx)).trans (map_zero j))
      (fun s => (jet_denoms_are_units C a N r s).map j)
    apply huniq.unique
    · exact congrArg j.comp ((C.jet_exists a N r).exists.choose_spec)
    · exact (congrArg (e.comp q).comp (C.reduction_exists a N).exists.choose_spec).trans hj.symm
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  show C.reduction a N x ∈ H
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hinj
  exact (RingHom.congr_fun heq x).symm.trans ((congrArg j (RingHom.mem_ker.mp hx)).trans
    ((map_zero j).trans (map_zero e).symm))

end

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The image of Gᵣ lies inside the factorial PD level. -/
theorem reduction_upper [Smooth f] (r : ℕ+) :
    (C.weightedIdeal a N r).map (C.reduction a N) ≤
      (pdSystem (C.pdEnvelope a).object.dividedPowers).level r.val := by
  let q := C.reduction a N
  let Q := C.pdEnvelope a
  have hc : q.comp (algebraMap A E) = Q.structureMap.toRingHom.comp (Ideal.Quotient.mk G.I) := by
    ext x
    exact (RingHom.congr_fun (C.reduction_exists a N).exists.choose_spec (algebraMap A P x)).trans
      (chart_polynomial_reduction_scalar C a x)
  let i : A₀ →+* D := Q.structureMap.toRingHom
  have hi : (Ideal.span {(r.val.factorial : A₀)}).map i = Ideal.span {(r.val.factorial : D)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hw : ((factorialIdeal G r.val).map (algebraMap A E)).map q =
      Ideal.span {(r.val.factorial : D)} := calc
    _ = (factorialIdeal G r.val).map (q.comp (algebraMap A E)) := Ideal.map_map _ _
    _ = _ := (congrArg (fun g => (factorialIdeal G r.val).map g) hc).trans
      ((Ideal.map_map (Ideal.Quotient.mk G.I) i).symm.trans
        ((congrArg (Ideal.map i) (factorialIdeal_specialFibre N r.val)).trans hi))
  rw [weightedIdeal, Ideal.map_mul, hw]
  apply Ideal.span_singleton_mul_le_iff.mpr
  intro z hz
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨z, reduced_order_le C a N r hz, rfl⟩

/-- Paper: Complete Illustration after Lemma II.1.3.3.1, p. 145. For a coordinate on the double
diagonal, the difference of squares includes its second divided power. -/
theorem diagonal_taylor_square (v : C.V) :
    let Q := C.pdEnvelope 1
    let T := fun j : Fin 2 => Q.algebraMap.toRingHom (MvPolynomial.X (j, v))
    let ξ := T 1 - T 0
    T 1 ^ 2 - T 0 ^ 2 = 2 * T 0 * ξ + 2 * Q.object.dividedPowers.dpow 2 ξ := by
  dsimp only
  let q := C.pdEnvelope 1
  let t := q.algebraMap.toRingHom
  let x := MvPolynomial.X (R := A₀) ((1 : Fin 2), v)
  let y := MvPolynomial.X (R := A₀) ((0 : Fin 2), v)
  let ev := MvPolynomial.eval₂Hom (openScalars f C.U)
    (fun i : Fin 2 × C.V => i.2.val)
  have hxy : x - y ∈ RingHom.ker ev := by
    show ev (x - y) = 0
    have hx : ev x = v.val := MvPolynomial.eval₂Hom_X' _ _ _
    have hy : ev y = v.val := MvPolynomial.eval₂Hom_X' _ _ _
    rw [map_sub, hx, hy, sub_self]
  have hmem : t (x - y) ∈ q.object.ideal :=
    q.algebraMap.ideal_comp (Ideal.mem_map_of_mem t hxy)
  have htwo : 2 * q.object.dividedPowers.dpow 2 (t x - t y) = (t x - t y) ^ 2 := by
    have hsub : t (x - y) = t x - t y := map_sub t x y
    have hmem' : t x - t y ∈ q.object.ideal := hsub ▸ hmem
    simpa only [Nat.factorial_two, Nat.cast_ofNat] using
      q.object.dividedPowers.factorial_mul_dpow_eq_pow (n := 2) hmem'
  show t x ^ 2 - t y ^ 2 = 2 * t y * (t x - t y) +
    2 * q.object.dividedPowers.dpow 2 (t x - t y)
  rw [htwo]
  ring

/-- Paper: Complete Illustration after Lemma II.1.3.3.1, p. 145. The two successive coordinate
differences on a triple diagonal add to the difference between its endpoints. -/
theorem diagonal_displacements (v : C.V) :
    let Q := C.pdEnvelope 2
    let T := fun j : Fin 3 => Q.algebraMap.toRingHom (MvPolynomial.X (j, v))
    T 2 - T 0 = (T 2 - T 1) + (T 1 - T 0) := by
  exact (sub_add_sub_cancel _ _ _).symm

end DiagonalChart
end Masullo.ADIV
