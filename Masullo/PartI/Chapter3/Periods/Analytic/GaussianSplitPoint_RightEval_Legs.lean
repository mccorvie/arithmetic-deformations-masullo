module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightEval

/-!
# Gaussian c5: the two cone-leg facts for `taylorQ` on `1` and `z`

Paper: Complete, Theorems I.3.5.3.1 and I.3.5.3.2 c5, pp. 102–104; BS Remark 16.16 and
Theorem 17.2. Task 2513 (Release Wave 5p, right half of I.3.5.3.2 c5).

* `rightEvalChain_zero_val`: the degree-0 value of `rightEvalChain` on the generator is
  `periodRight (taylorEquiv⁻¹ (j x))`, computed from `normalizedComparison_inclusion`,
  `comparison_hom_app`, `component_tmul`, `taylorCochainIso_inv_inclusion` and `normalizeMap`.
* `gaussianBlockCone_zero_one`: the zeroth leg of `gaussianBlockCone x` at `1` is
  `qTestLift (periodTest ⦋0⦌) x` (via `blockNerveIso_hom_app`, `blockAlgebraIso_hom` and
  `qTestLift_natural`).
* `periodAugmentation_taylor_polynomial`: through the augmentation of the period block, the
  completed Taylor image of every polynomial coefficient is its special-fibre evaluation
  (`taylorEquiv_of`, `taylorEval_polynomial`, `periodResidue_polynomial`).
* For `z`, the étale section of the unit stage, carried by `gaussianUnitSubst`, has the
  residue of `z`, so `qTestLift_unique` identifies it with `qTestLift z`.
* `rightEvalLeg_one`, `rightEvalLeg_gaussZ` and the unconditional `gaussian_right_eval_taylorQ`.
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze.ToricNerve

open CategoryTheory Limits ModuleCat
open _root_.Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open CochainComplex.DerivedExtensionScalars DerivedCompletion AffineCompletion
open scoped Simplicial

section ChainEval

open Masullo.Foundations.PrismaticSite Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension
  Cyclo.nonunit Cyclo.adic

local instance legsNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance legsComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

variable {k : ℕ} {T : Type} [CommRing T] [Algebra (Polynomial ℤ) T] {U : ToricPresentation k T}

local notation "D₀[" q "]" => Functor.obj (cech q) ⦋0⦌
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "b" => toPadicTaylor p.val
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)

/-- `taylorModule` is inverted by `taylorEquiv.symm`. -/
theorem taylorModule_inv_apply (D : Chart)
    (y : (primeCompletionFunctor p ⋙ Affine.Comparison.underlying).obj
      (Affine.coefficient (Chart.pres D))) :
    (taylorModule p D).inv y = (taylorEquiv p D).symm y := by
  apply (taylorEquiv p D).injective
  refine Eq.trans ?_ (RingEquiv.apply_symm_apply _ _).symm
  refine Eq.trans (taylorModule_hom_apply p D _).symm ?_
  exact ConcreteCategory.congr_hom (taylorModule p D).inv_hom_id y

/-- The degree-0 value of `toPrime` on `1 ⊗ x`. -/
theorem toPrime_zero_val (q : Equations U) (x : normalizedTerm (finiteCech U) 0) :
    (((toPrime p q).f 0) (((extendRestrictScalarsAdj b).unit.app _).hom x)).val =
      (taylorEquiv p D₀[q]).symm (((completionUnit p).app ((finiteCech U).obj ⦋0⦌)).hom x.val) := by
  have h1 : ((toPrime p q).f 0) (((extendRestrictScalarsAdj b).unit.app _).hom x) =
      ((jointUnit p (finiteCech U) ≫ (taylorCochainIso p q).inv).f 0) x := by
    unfold toPrime chainTranspose
    erw [← ModuleCat.extendRestrictScalarsAdj_homEquiv_apply, Equiv.apply_symm_apply]
  have h2 := ConcreteCategory.congr_hom (taylorCochainIso_inv_inclusion p q 0)
    (((jointUnit p (finiteCech U)).f 0) x)
  have h3 := normalizeMap_apply_val
    ((Functor.rightUnitor (finiteCech U)).inv ≫ Functor.whiskerLeft (finiteCech U) (completionUnit p))
    0 x
  refine (congrArg Subtype.val h1).trans ?_
  refine h2.trans ?_
  refine (taylorModule_inv_apply D₀[q] _).trans ?_
  exact congrArg (taylorEquiv p D₀[q]).symm h3

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, lines 7921–7950. The degree-0 element of the
chain-level evaluation `rightEvalChain` of a horizontal toric element `x`, on the generator, is
the right factor of the completed Taylor image `taylorEquiv⁻¹ (x)`. -/
theorem rightEvalChain_zero_val (q : Equations U) (x : (finiteCech U).obj ⦋0⦌)
    (hx : ((finiteCech U).map (SimplexCategory.δ 0)).hom x =
      ((finiteCech U).map (SimplexCategory.δ 1)).hom x) :
    (((rightEvalChain c q (toricZeroChain U x hx)).f 0) (rightEvalGen c)).val =
      periodRight c D₀[q] ((taylorEquiv p D₀[q]).symm
        (((completionUnit p).app ((finiteCech U).obj ⦋0⦌)).hom x)) := by
  have hN := ConcreteCategory.congr_hom
    (normalizedComparison_inclusion p c.C c.ε c.roots (cech q) 0)
  have hT := toPrime_zero_val (p := p) q (⟨x, Submodule.mem_top⟩ : normalizedTerm (finiteCech U) 0)
  unfold rightEvalChain
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  refine (hN _).trans ?_
  erw [ConcreteCategory.comp_apply, comparison_hom_app]
  have h3 : ((toricZeroChain U x hx).f 0) (show ((CochainComplex.single₀ (ModuleCat.{0} Sh)).obj
      (ModuleCat.of Sh Sh)).X 0 from (1 : Sh)) = ⟨x, Submodule.mem_top⟩ := by
    unfold toricZeroChain
    erw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
    exact one_smul Sh _
  refine Eq.trans (congrArg (ConcreteCategory.hom (component p c.C c.ε c.roots D₀[q]).hom) ?_)
    ((component_tmul p c.C c.ε c.roots D₀[q] 1 _).trans (congrArg (periodRight c D₀[q]) hT))
  refine (AdicCompletion.map_of _ _ _).trans ?_
  rw [← h3]
  rfl

section Polynomials

open TauCeti
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "P[" D "]" => MvPolynomial (Fin (Chart.vars D)) S
local notation "Env(" D ")" => CommAlgCat.of P[D] (Setup.E (Chart.setup D) p)
local notation "T(" D ")" => Affine.coefficient (Chart.pres D)

/-- The completed scalars of the Taylor coefficients are the polynomial constants. -/
theorem coefficient_algebraMap {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (V : ToricPresentation e R) (a : S) :
    algebraMap Sh (Affine.coefficient V) (algebraMap S Sh a) = V.polynomial (MvPolynomial.C a) := by
  change (OrderRing.localD _ _).completedBaseMap (AdicCompletion.of _ S a) = _
  exact congrArg (OrderRing.localD _ _).HSystem.of
    ((AdicCompletion.mapₐ_of _ _ a).trans
      ((toCompletion (V.Bf V.J)).commutes (algebraMap S _ a)))

/-- On polynomials, the Taylor evaluation is the completed polynomial coefficient. -/
theorem taylorEval_polynomial (D : Chart) (z : P[D]) :
    taylorEval p D (algebraMap P[D] Env(D) z) = (Chart.pres D).polynomial z := by
  let g := (D.pres.includeFraction D.pres.J p).comp
    (Classical.choose (ExistsUnique.exists (Setup.exists_factorComparison (Chart.setup D) p)))
  have he := ((toCompletion _).comp g).commutes z
  exact congrArg (OrderRing.localD _ _).HSystem.of he

local notation "O" => valuationRing c.C
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The augmentation of the period block, after the
right factor of the completed Taylor image, evaluates every completed polynomial coefficient by
the specified special-fibre identification. -/
theorem periodAugmentation_taylor_polynomial (D : Chart) (A : smoothZ.FullSubcategory)
    (φ : red(D.R) ≃+* A.obj) (z : P[D]) :
    periodAugmentation c D A φ (periodRight c D ((taylorEquiv p D).symm
      (((completionUnit p).app T(D)).hom ((Chart.pres D).polynomial z)))) =
      AdicCompletion.of (Ideal.span {((p.val : ℕ) : O ⊗[ℤ] A.obj)}) (O ⊗[ℤ] A.obj)
        ((1 : O) ⊗ₜ[ℤ] φ (Ideal.Quotient.mk _ (D.pres.ε z))) := by
  have h1 := taylorEquiv_of p D (algebraMap P[D] Env(D) z)
  rw [taylorEval_polynomial] at h1
  have h2 : (taylorEquiv p D).symm (((completionUnit p).app T(D)).hom ((Chart.pres D).polynomial z)) =
      inclusion p D.setup (algebraMap P[D] Env(D) z) :=
    (RingEquiv.symm_apply_eq _).mpr h1.symm
  rw [h2]
  exact periodResidue_polynomial c D A φ z

end Polynomials

end ChainEval

end Masullo.ADII.Scholze.ToricNerve

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.ChartSite
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open AOmega AOmega.GaussianSplit AOmega.InvertMu
open scoped NormedField Valued TensorProduct Simplicial

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "GaussA" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)

section ConeLeg

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

local instance legsConeNonunit : Fact ¬IsUnit (l.val : valuationRing c.C) := c.nonunit
local instance legsConeComplete :
    IsAdicComplete (Ideal.span {(l.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

attribute [local instance] chosenSmallEnvelopes

local notation "test₀" => periodTest c gaussianEquations Gaussian.algebra gaussianBaseEquiv ⦋0⦌

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. The zeroth leg of
`gaussianBlockCone x` at `1` is `qTestLift` of `x` on the pointed period block `periodTest ⦋0⦌`. -/
theorem gaussianBlockCone_zero_one (hl : l.val = 3) (x : GaussA) :
    ((gaussianBlockCone c hl x).π.app ⦋0⦌).hom (1 : (QBase.period c).ring) =
      qTestLift c hl (test₀) x := by
  let ι := (blockNerveIso c gaussianEquations Gaussian.algebra gaussianBaseEquiv).inv.app ⦋0⦌
  let ε := (blockNerveIso c gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom.app ⦋0⦌
  have hH : ε.hom (qTestLift c hl (test₀) x) =
      qTestLift c hl ((chosenSmall c (present c gaussianEquations Gaussian.algebra
        gaussianBaseEquiv) ⦋0⦌).test) x :=
    (congrArg (fun g => g.hom (qTestLift c hl (test₀) x)) (blockNerveIso_hom_app c
      gaussianEquations Gaussian.algebra gaussianBaseEquiv ⦋0⦌)).trans
    ((RingHom.congr_fun (blockAlgebraIso_hom c gaussianEquations Gaussian.algebra
      gaussianBaseEquiv ⦋0⦌) _).trans (RingHom.congr_fun (qTestLift_natural c hl
        (blockIso c gaussianEquations Gaussian.algebra gaussianBaseEquiv ⦋0⦌).hom) x))
  have hI : ι.hom (ε.hom (qTestLift c hl (test₀) x)) = qTestLift c hl (test₀) x :=
    ConcreteCategory.congr_hom
      ((blockNerveIso c gaussianEquations Gaussian.algebra gaussianBaseEquiv).hom_inv_id_app ⦋0⦌) _
  refine Eq.trans ?_ ((congrArg ι.hom hH).symm.trans hI)
  refine congrArg ι.hom ?_
  exact one_smul (QBase.period c).ring _

end ConeLeg

section Residue

open _root_.Masullo.ADII.Affine _root_.Masullo.ADII.EtaleSection

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

local instance legsResNonunit : Fact ¬IsUnit (l.val : valuationRing c.C) := c.nonunit
local instance legsResComplete :
    IsAdicComplete (Ideal.span {(l.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "S" => Polynomial ℤ
local notation "Stg" => _root_.Masullo.ADII.Affine.stage Gaussian.algebra gaussianUnitStage
local notation "fib" => _root_.Masullo.ADII.Affine.fiberEquiv Gaussian.algebra
local notation "D₀" => Functor.obj (cech gaussianEquations) ⦋0⦌

/-- The parameter `q` is `1` in the special fibre. -/
private theorem red_X {R : Type} [CommRing R] [Algebra S R] :
    Ideal.Quotient.mk (Ideal.span {algebraMap S R h}) (algebraMap S R Polynomial.X) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {algebraMap S R h})), Ideal.Quotient.eq,
    ← map_one (algebraMap S R), ← map_sub]
  exact Ideal.subset_span rfl

/-- The `0`-th block evaluates each block variable at the original variable. -/
private theorem blocks_zero_ε_X {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (V : ToricPresentation e R) (j : Fin (0 + 1)) (i : Fin e) :
    (V.blocks 0).ε (MvPolynomial.X (finProdFinEquiv (j, i))) = V.ε (MvPolynomial.X i) := by
  rw [V.blocks_eval, ToricPresentation.blockEval, MvPolynomial.aeval_X, Equiv.symm_apply_apply]

/-- The completed Taylor image on the `0`-th Gaussian block, as a ring map into the period block. -/
private def legΦ : (finiteCech gaussianToric).obj ⦋0⦌ →+* periodObj l c.C c.ε c.roots D₀ :=
  (periodRight c D₀).comp ((taylorEquiv l D₀).symm.toRingHom.comp
    ((Scholze.completionUnit l).app ((finiteCech gaussianToric).obj ⦋0⦌)).hom.toRingHom)

/-- `legΦ` followed by the augmentation. -/
private def legΨ : (finiteCech gaussianToric).obj ⦋0⦌ →+* (qTarget (QBase.period c)).obj Gaussian.algebra :=
  (periodAugmentation c D₀ Gaussian.algebra gaussianBaseEquiv).comp (legΦ c)

/-- `legΨ` on the unit stage, through `gaussianUnitSubst`. -/
private def legΨS : (finiteCech Stg).obj ⦋0⦌ →+* (qTarget (QBase.period c)).obj Gaussian.algebra :=
  (legΨ c).comp (gaussianUnitSubst.app ⦋0⦌).hom.toRingHom

/-- The reduction of the constant lift `S ⊗ A` followed by the integral input. -/
private def legκ : S ⊗[ℤ] Gaussian.algebra.obj →+* (qTarget (QBase.period c)).obj Gaussian.algebra :=
  (integralInput (QBase.period c) Gaussian.algebra).comp ((fib).toRingHom.comp (Ideal.Quotient.mk _))

private theorem legΨ_polynomial (z : MvPolynomial (Fin ((0 + 1) * (Gaussian.frame.units.card +
      gaussianBaseBasis.l))) S) :
    legΨ c ((gaussianToric.blocks 0).polynomial z) = integralInput (QBase.period c) Gaussian.algebra
      (gaussianBaseEquiv (Ideal.Quotient.mk _ ((gaussianToric.blocks 0).ε z))) :=
  periodAugmentation_taylor_polynomial c D₀ Gaussian.algebra gaussianBaseEquiv z

/-- `legΨ` sends the completed parameter of the `0`-th Gaussian block to `1`. -/
private theorem legΨ_param :
    legΨ c ((gaussianToric.blocks 0).polynomial (MvPolynomial.C Polynomial.X)) = 1 := by
  rw [legΨ_polynomial, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, red_X, map_one, map_one]

private theorem legκ_param :
    legκ c (algebraMap S (S ⊗[ℤ] Gaussian.algebra.obj) Polynomial.X) = 1 := by
  rw [legκ, RingHom.comp_apply, RingHom.comp_apply, red_X, map_one, map_one]

private theorem legΨS_param :
    legΨS c (((Stg).blocks 0).polynomial (MvPolynomial.C Polynomial.X)) = 1 := by
  rw [← coefficient_algebraMap]
  exact (congrArg (legΨ c) ((gaussianUnitSubst.app ⦋0⦌).hom.commutes _)).trans
    ((congrArg (legΨ c) (coefficient_algebraMap (gaussianToric.blocks 0) Polynomial.X)).trans
      (legΨ_param c))

private theorem legΨS_X (j : Fin (0 + 1)) (i : Fin gaussianUnitStage.val.card) :
    legΨS c (((Stg).blocks 0).polynomial (MvPolynomial.X (finProdFinEquiv (j, i)))) =
      legκ c (((Stg).blocks 0).ε (MvPolynomial.X (finProdFinEquiv (j, i)))) := by
  have hs := substitution_X (Stg) gaussianToric
    (gaussianBaseEquiv.symm.toRingHom.comp (fib).toRingHom)
    (fun w => Fin.castAdd gaussianBaseBasis.l (gaussianUnitIndex w)) gaussianUnitSubst_labels 0 j i
  have hl := congrArg gaussianBaseEquiv (gaussianUnitSubst_labels i)
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply] at hl
  refine (congrArg (legΨ c) hs).trans ?_
  rw [legΨ_polynomial, blocks_zero_ε_X, blocks_zero_ε_X, legκ, RingHom.comp_apply,
    RingHom.comp_apply, ← hl]

private theorem legΨS_polynomial (z : MvPolynomial (Fin ((0 + 1) * gaussianUnitStage.val.card)) S) :
    legΨS c (((Stg).blocks 0).polynomial z) = legκ c (((Stg).blocks 0).ε z) := by
  suffices h : (legΨS c).comp ((Stg).blocks 0).polynomial =
      (legκ c).comp ((Stg).blocks 0).ε.toRingHom from RingHom.congr_fun h z
  apply MvPolynomial.ringHom_ext
  · intro r
    have hc : ((legΨS c).comp ((Stg).blocks 0).polynomial).comp MvPolynomial.C =
        ((legκ c).comp ((Stg).blocks 0).ε.toRingHom).comp MvPolynomial.C := by
      apply Polynomial.ringHom_ext
      · intro a
        exact RingHom.congr_fun (RingHom.ext_int
          ((((legΨS c).comp ((Stg).blocks 0).polynomial).comp MvPolynomial.C).comp Polynomial.C)
          ((((legκ c).comp ((Stg).blocks 0).ε.toRingHom).comp MvPolynomial.C).comp
            Polynomial.C)) a
      · refine (legΨS_param c).trans ?_
        refine Eq.trans ?_ (congrArg (legκ c) (MvPolynomial.algebraMap_eq (R := S)
          (σ := Fin ((0 + 1) * gaussianUnitStage.val.card)) ▸ (((Stg).blocks 0).ε.commutes
            Polynomial.X)).symm)
        exact (legκ_param c).symm
    exact RingHom.congr_fun hc r
  · intro t
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective t
    exact legΨS_X c j i

private theorem legκ_h : legκ c (algebraMap S (S ⊗[ℤ] Gaussian.algebra.obj) h) = 0 := by
  rw [legκ, RingHom.comp_apply, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero, map_zero]

/-- `legΨS` kills the reduction ideal `(h, J)` of the `0`-th block of the unit stage. -/
private theorem legΨS_redIdeal : redIdeal ((Stg).blocks 0) ≤ RingHom.ker (legΨS c) := by
  unfold redIdeal
  refine Ideal.map_le_iff_le_comap.mpr (sup_le ?_ ?_)
  · intro z hz
    exact Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ((legΨS_polynomial c z).trans
      ((congrArg (legκ c) (RingHom.mem_ker.mp hz)).trans (map_zero _))))
  · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    exact Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ((legΨS_polynomial c _).trans
      ((congrArg (legκ c) (((Stg).blocks 0).ε.commutes h)).trans (legκ_h c))))

/-- The Gaussian root is one of the labels of the unit stage. -/
private theorem gaussZ_mem_unitStage : gaussZ ∈ gaussianUnitStage.val := by
  classical
  obtain ⟨u, i, -, hi, hU⟩ := Gaussian.unit_labels
  refine Finset.mem_image.mpr ⟨i, ?_, hi⟩
  rw [hU]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- On the étale constant lift of `z`, `legΨS` is the integral input of `z`. -/
private theorem legΨS_stageSection :
    legΨS c (EtaleSection.stageSection Gaussian.algebra gaussianAlgebra_etale gaussianUnitStage
      gaussZ) = integralInput (QBase.period c) Gaussian.algebra gaussZ := by
  let i₀ := gaussianUnitStage.val.equivFin ⟨gaussZ, gaussZ_mem_unitStage⟩
  have hi₀ : (gaussianUnitStage.val.equivFin.symm i₀).val = gaussZ :=
    congrArg Subtype.val (Equiv.symm_apply_apply _ _)
  let z := MvPolynomial.X (R := S) (finProdFinEquiv ((0 : Fin (0 + 1)), i₀))
  have hε : ((Stg).blocks 0).ε z = (1 : S) ⊗ₜ[ℤ] gaussZ :=
    (blocks_zero_ε_X _ _ _).trans ((stage_eval _ _ _).trans
      (congrArg (fun a => (1 : S) ⊗ₜ[ℤ] a) hi₀))
  let s := etaleSection (constantLift_etale Gaussian.algebra gaussianAlgebra_etale) ((Stg).blocks 0)
  have hsec := etaleSection_isSection (constantLift_etale Gaussian.algebra gaussianAlgebra_etale)
    ((Stg).blocks 0) z
  have hdiff : legΨS c (s (((Stg).blocks 0).ε z)) = legΨS c (((Stg).blocks 0).polynomial z) :=
    sub_eq_zero.mp ((map_sub (legΨS c) _ _).symm.trans
      (legΨS_redIdeal c (Ideal.Quotient.eq.mp hsec)))
  refine (congrArg (fun y => legΨS c (s y)) hε.symm).trans
    (hdiff.trans ((legΨS_polynomial c z).trans ?_))
  exact (congrArg (legκ c) (blocks_zero_ε_X _ _ _)).trans
    (congrArg (integralInput (QBase.period c) Gaussian.algebra)
      ((stage_label _ _ _).trans hi₀))

local notation "test₀" => periodTest c gaussianEquations Gaussian.algebra gaussianBaseEquiv ⦋0⦌

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. The completed Taylor image
of the toric Gaussian root on the `0`-th period block is `qTestLift` of `z`. -/
private theorem legΦ_gaussianToricZ (hl : l.val = 3) :
    legΦ c gaussianToricZ = qTestLift c hl (test₀) gaussZ := by
  let g : GaussA →+* periodObj l c.C c.ε c.roots D₀ := (legΦ c).comp
    ((gaussianUnitSubst.app ⦋0⦌).hom.toRingHom.comp
      (EtaleSection.stageSection Gaussian.algebra gaussianAlgebra_etale gaussianUnitStage))
  have hg : g = qTestLift c hl (test₀) := by
    refine qTestLift_unique c hl (test₀) g fun x => ?_
    suffices h : (Ideal.Quotient.mk (periodIdeal c D₀)).comp g =
        (qPointHom (.period c) (R := Gaussian.algebra) (E := (test₀).obj)
          (test₀).val).toRingHom.comp (integralInput (.period c) Gaussian.algebra) from
      RingHom.congr_fun h x
    apply AdjoinRoot.ringHom_ext
    · apply IsLocalization.ringHom_ext (.powers (((2 : ℕ+) : ℕ) : ℤ))
      exact RingHom.ext_int _ _
    · exact (periodResidue c D₀ Gaussian.algebra gaussianBaseEquiv).eq_symm_apply.mpr
        (legΨS_stageSection c)
  exact RingHom.congr_fun hg gaussZ

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. The cone-leg condition for
the unit: the chain-level evaluation of the toric unit is the zeroth leg of `gaussianBlockCone 1`. -/
theorem rightEvalLeg_one (hl : l.val = 3) :
    RightEvalLeg c hl 1 1 (one_horizontal gaussianToric) := by
  unfold RightEvalLeg
  exact (rightEvalChain_zero_val c gaussianEquations 1 (one_horizontal gaussianToric)).trans
    (((map_one (legΦ c)).trans (map_one (qTestLift c hl (test₀))).symm).trans
      (gaussianBlockCone_zero_one c hl 1).symm)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. The cone-leg condition for
the Gaussian root: the chain-level evaluation of the toric root `gaussianToricZ` is the zeroth leg
of `gaussianBlockCone z`. -/
theorem rightEvalLeg_gaussZ (hl : l.val = 3) :
    RightEvalLeg c hl gaussZ gaussianToricZ gaussianToricZ_horizontal := by
  unfold RightEvalLeg
  exact (rightEvalChain_zero_val c gaussianEquations gaussianToricZ
    gaussianToricZ_horizontal).trans ((legΦ_gaussianToricZ c hl).trans
      (gaussianBlockCone_zero_one c hl gaussZ).symm)

end Residue

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance legsPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

section TaylorQ

variable (d : PeriodData 2 three)

local instance legsW : CommRing d.W := PeriodData.instCommRingW d

/-- The canonical period pair `instPeriodPairCyclo`, pinned for the cyclotomic data at `p = 3`. -/
local instance legsPeriodPair : PeriodPair (cyclo d) := instPeriodPairCyclo (cyclo d)

local notation "T₃" => Localization.Away d.μ

attribute [local instance] chosenSmallEnvelopes

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104; BS Theorem 17.2. `taylorQ`
sends the localized degree-0 classes of the unit cocycle and of `gaussianZeroZ` to one common
scalar `w₂` (namely `rightEvalScalarW d`) times the q-site classes of `1` and `z`. -/
theorem gaussian_right_eval_taylorQ
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra
      (framePolynomial (QBase.period (cyclo d)) Gaussian.frame)]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra
      (framePolynomial (QBase.period (cyclo d)) Gaussian.frame))] :
    ∃ w₂ : d.W,
      ((ProperBetaMaster.localized d 0).map ((taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
          (taylorDegZeroClass d ⟨PeriodLabels.taylorZeroOne Gaussian.algebra,
            PeriodLabels.taylorZeroOne_mem Gaussian.algebra⟩) =
        algebraMap d.W T₃ w₂ • ((ProperBetaMaster.localized d 0).map
          (qSiteMorph (cyclo d) rfl 1)).hom (qSiteUnitGen d) ∧
      ((ProperBetaMaster.localized d 0).map ((taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
          (taylorDegZeroClass d gaussianZeroZ) =
        algebraMap d.W T₃ w₂ • ((ProperBetaMaster.localized d 0).map
          (qSiteMorph (cyclo d) rfl gaussZ)).hom (qSiteUnitGen d) :=
  ⟨rightEvalScalarW d, gaussian_right_eval_taylorQ_of_legs d (rightEvalLeg_one (cyclo d) rfl)
    (rightEvalLeg_gaussZ (cyclo d) rfl)⟩

end TaylorQ



end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
