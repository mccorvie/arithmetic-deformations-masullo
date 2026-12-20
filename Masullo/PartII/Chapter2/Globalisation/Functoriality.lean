module

public import Masullo.PartII.Chapter2.Globalisation.CrystallineDiagram
public import Masullo.PartII.Chapter2.Globalisation.Forms
import Masullo.PartII.Chapter2.Globalisation.Functoriality_Imports
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Flat
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality.EstimateFlat
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedFibre
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedComparison
import Mathlib.Algebra.Homology.Linear
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-! # Naturality, products and the diagonal in Theorem II.2.3.2.1 (pp. 166–167)

Complete, Part II, Theorem II.2.3.2.1, pp. 166–167. The equivalences (II.2.3.2.1)

`C_{H_A,V}(R) ⊗^L_A A₀ → C_{H_A}(R) ⊗^L_A A₀ → RΓ((Spec R/A₀)_cris, 𝒪_cris) → Ω^•_{R/A₀}`

'preserve products on cohomology and are compatible with the substitutions between the polynomial
presentations'. The statement `fac_classical_natural` is about the diagrams on all smooth
`A₀`-algebras (`reducedAffine`, `crystallineDiagram`, `formsDiagram`) and on their presentations
(`reducedPresentations`); isomorphisms of these functors contain the compatibility with every
substitution. The products are the actual ones: `presentationCup` is the cup product of normalized
cochains, `affineCup` the one it induces on the colimit over the generating sets, `crystallineCup`
the cup product of crystalline cochains and `wedgeCup` the wedge product.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct Simplicial

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

section PrincipalReduction

open HomologicalComplex CochainComplex.DerivedExtensionScalars
open scoped Pointwise

variable {S : Type u} [CommRing S] (I : Ideal S) (c : S)

local notation "q" => Ideal.Quotient.mk I
local notation "emb" => ComplexShape.embeddingUpNat

private def sw341_12_scalarAdjunction := ModuleCat.extendRestrictScalarsAdj.{u + 1,u,u} q

private def sw341_12_extendComplex :=
  let : (ModuleCat.extendScalars.{u,u,u + 1} q).Additive :=
    (sw341_12_scalarAdjunction I).left_adjoint_additive
  (ModuleCat.extendScalars.{u,u,u + 1} q).mapHomologicalComplex (ComplexShape.up ℤ)

private def sw341_12_restrictComplex :=
  (ModuleCat.restrictScalars.{u + 1,u,u} q).mapHomologicalComplex (ComplexShape.up ℤ)

local notation "E" => sw341_12_extendComplex I
local notation "U" => sw341_12_restrictComplex I
local notation "η" => Adjunction.unit (sw341_12_scalarAdjunction I)

private def sw341_12_reductionUnit (K : CochainComplex (ModuleCat.{u + 1} S) ℤ) :
    K ⟶ (U).obj ((E).obj K) where
  f i := by
    dsimp only [sw341_12_restrictComplex, sw341_12_extendComplex, Functor.mapHomologicalComplex_obj_X]
    exact (η).app (K.X i)
  comm' i j _ := by
    dsimp only [sw341_12_restrictComplex, sw341_12_extendComplex, Functor.mapHomologicalComplex_obj_d]
    exact ((η).naturality (K.d i j)).symm

private theorem sw341_12_reductionShortExact (hI : I = Ideal.span {c})
    (K : CochainComplex (ModuleCat.{u + 1} S) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) c) :
    ∃ w : (c • 𝟙 K) ≫ sw341_12_reductionUnit I K = 0,
      (ShortComplex.mk (c • 𝟙 K) (sw341_12_reductionUnit I K) w).ShortExact := by
  have hex (i : ℤ) : Function.Exact (fun x : K.X i => c • x) ((η).app (K.X i)) ∧
      Function.Surjective ((η).app (K.X i)) := by
    let e := TensorProduct.quotTensorEquivQuotSMul (K.X i) I
    have he (x : K.X i) : e ((η).app (K.X i) x) = Submodule.Quotient.mk x :=
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
    constructor
    · intro x
      refine (show _ ↔ e ((η).app (K.X i) x) = 0 from e.map_eq_zero_iff.symm).trans ?_
      rw [he, Submodule.Quotient.mk_eq_zero, hI,
        Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
      simp only [Submodule.mem_top, true_and, Set.mem_range]
    · intro y
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
      exact ⟨x, e.injective ((he x).trans hx)⟩
  have w : (c • 𝟙 K) ≫ sw341_12_reductionUnit I K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (η).app (K.X i) (c • x) = 0
    exact ((hex i).1 (c • x)).mpr ⟨x, rfl⟩
  refine ⟨w, shortExact_of_degreewise_shortExact _ fun i => ?_⟩
  apply ModuleCat.shortComplex_shortExact
  · exact (hex i).1
  · exact hK i
  · exact (hex i).2

-- This is the principal quotient comparison in the universe of crystalline sections.
private theorem sw341_12_principalComparison (hI : I = Ideal.span {c}) (hc : IsRegular c)
    (K : CochainComplex (ModuleCat.{u + 1} S) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) c) :
    IsIso ((totalDerivedExtensionScalars.{u,u,u + 1} q).comparison.app K) := by
  let L := totalDerivedExtensionScalars.{u,u,u + 1} q
  obtain ⟨P, f, hP, hflat, hf, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u + 1} K
  have hreg (i : ℤ) : IsSMulRegular (P.X i) c :=
    let := hflat i
    Module.Flat.isSMulRegular_of_isRegular hc
  obtain ⟨wP, sP⟩ := sw341_12_reductionShortExact I c hI P hreg
  obtain ⟨wK, sK⟩ := sw341_12_reductionShortExact I c hI K hK
  let a : ShortComplex.mk _ _ wP ⟶ ShortComplex.mk _ _ wK :=
    { τ₁ := f
      τ₂ := f
      τ₃ := (U).map ((E).map f)
      comm₁₂ := by
        change f ≫ (c • 𝟙 K) = (c • 𝟙 P) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext i : 1
        simpa only [comp_f, sw341_12_reductionUnit, sw341_12_restrictComplex,
          sw341_12_extendComplex, Functor.mapHomologicalComplex_map_f, Functor.id_map,
          Functor.comp_map, Functor.mapHomologicalComplex_obj_X, id_eq] using
          (η).naturality (f.f i) }
  have hQ : IsIso (DerivedCategory.Q.map f) := inferInstance
  have hred : QuasiIso ((E).map f) := by
    apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars.{u + 1,u,u} q)).mp
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
      (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map sP sK a)
        (DerivedCategory.triangleOfSES_distinguished sP)
        (DerivedCategory.triangleOfSES_distinguished sK) hQ hQ)
  have : IsIso (L.comparison.app P) := L.comparison_isIso_of_kFlat P hP
  have : (ModuleCat.extendScalars.{u,u,u + 1} q).IsLeftAdjoint :=
    (sw341_12_scalarAdjunction I).isLeftAdjoint
  have : IsIso ((extensionOfScalarsComplexGeneral.{u,u + 1,u} q).map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (by
      simpa only [sw341_12_extendComplex] using hred)
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f) := L.functor.map_isIso _
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f ≫ L.comparison.app K) := by
    rw [L.comparison.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ L.functor).map f) _

private theorem sw341_12_cochainReductionRegular (hI : I = Ideal.span {c})
    (hc : IsRegular c) (K : CochainComplex (ModuleCat.{u + 1} S) ℕ)
    (hK : ∀ n, IsSMulRegular (K.X n) c) : IsIso (cochainReduction q K) := by
  have h (i : ℤ) : IsSMulRegular ((K.extend emb).X i) c := by
    by_cases hi : ∃ n, (emb).f n = i
    · obtain ⟨n, hn⟩ := hi
      exact ((K.extendXIso emb hn).toLinearEquiv.isSMulRegular_congr c).mpr (hK n)
    · have := ModuleCat.subsingleton_of_isZero (K.isZero_extend_X emb i (fun n e => hi ⟨n, e⟩))
      exact fun _ _ _ => Subsingleton.elim _ _
  rw [cochainReduction]
  exact IsIso.comp_isIso' (sw341_12_principalComparison I c hI hc (K.extend emb) h)
    (Functor.map_isIso DerivedCategory.Q (Iso.inv _))

private theorem sw341_12_cochainReductionBijective {T : Type u} [CommRing T] (f : S →+* T)
    (hf : Function.Bijective f) (K : CochainComplex (ModuleCat.{u + 1} S) ℕ) :
    IsIso (cochainReduction f K) := by
  let F := ModuleCat.extendScalars.{u,u,u + 1} f
  let L := totalDerivedExtensionScalars.{u,u,u + 1} f
  let e := RingEquiv.ofBijective f hf
  let adj := ModuleCat.extendRestrictScalarsAdj.{u + 1,u,u} f
  have : (ModuleCat.restrictScalars.{u + 1,u,u} f).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
  have : F.IsEquivalence := adj.isEquivalence_left_of_isEquivalence_right
  have : (ModuleCat.extendScalars.{u,u,u + 1} f).IsLeftAdjoint := adj.isLeftAdjoint
  have : F.Additive := adj.left_adjoint_additive
  have hF : (HomologicalComplex.quasiIso (ModuleCat.{u + 1} S) (.up ℤ)).IsInvertedBy
      (extensionOfScalarsComplexGeneral.{u,u + 1,u} f) := by
    intro X Y g hg
    have : QuasiIso g := hg
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (HomologicalComplex.quasiIso_map_of_preservesHomology g F)
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts L.functor L.comparison hF
  rw [cochainReduction]
  refine IsIso.comp_isIso' (NatIso.isIso_app_of_isIso L.comparison (K.extend emb)) ?_
  let e := mapHomologicalComplexExtendIso F K emb
  exact (DerivedCategory.Q.mapIso e).isIso_inv

end PrincipalReduction

section PresentationLevels

open ADIV.AllOrders (Normalized)

private def sw341_12_polynomialPresentation (V : Presentation (A ⧸ G.I)) (n : ℕ) :
    ADIV.AllOrders.Presentation G V.R.ring (V.Variables n) where
  finite := inferInstanceAs (Finite (Fin (n + 1) × V.V))
  gen i := i.2.val
  adjoin := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
    intro y
    obtain ⟨x, hx⟩ := V.generates y
    refine ⟨MvPolynomial.rename (fun v : V.V => ((0, v) : V.Variables n)) x, ?_⟩
    exact (MvPolynomial.eval₂Hom_rename (algebraMap (A ⧸ G.I) V.R.ring)
      (fun v : V.V => ((0, v) : V.Variables n)) (fun i => i.2.val) x).trans hx
  smooth := V.R.property

private theorem sw341_12_levelTransition (V : Presentation (A ⧸ G.I)) (a : SimplexCategory)
    {r s : ℕ+} (h : s ≤ r) (z : ADIV.AllOrders.adams N (V.Variables a.len) k (V.kernel a.len)) :
    (Presentation.levelMap N k (𝟙 V) (𝟙 a) h).hom (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ z := by
  rw [Presentation.levelMap_mk]
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  exact RingHom.congr_fun (Normalized.renameLocalization_id (N := N)
    (σ := V.Variables a.len)) z.val

private theorem sw341_12_completedRegular (V : Presentation (A ⧸ G.I)) (a : SimplexCategory)
    (h : A) (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h}) :
    IsSMulRegular (((Presentation.completedAlgebras N k).obj V).obj a) h := by
  let P := sw341_12_polynomialPresentation V a.len
  let J := N.factorialLevel k (V.ideal_le_kernel a.len)
  have hJ (t : ℕ+) : P.weighted N k t.val = J t := P.weighted_eq_factorialLevel N k t
  let D := (Functor.curry.obj (Presentation.levels N k)).obj (V, a)
  have : PreservesLimitsOfShape ℕ+ᵒᵈ (forget (CommAlgCat.{u} A)) :=
    inferInstanceAs (PreservesLimitsOfShape ℕ+ᵒᵈ
      ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat.{u}))
  change IsSMulRegular (↑(limit D)) h
  intro x y hxy
  refine Concrete.limit_ext D x y fun r => ?_
  let s := OrderDual.toDual (OrderDual.ofDual r + 1)
  let g : s ⟶ r := homOfLE (show OrderDual.ofDual r ≤ OrderDual.ofDual s from
    Nat.le_succ _)
  have hcomp (w : ↑(limit D)) : (D.map g).hom ((limit.π D s).hom w) = (limit.π D r).hom w :=
    ConcreteCategory.congr_hom (limit.w D g) w
  let πs : ↑(limit D) →ₐ[A] (_ ⧸ J (OrderDual.ofDual s)) := (limit.π D s).hom
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (πs (x - y))
  have hzero : h • (x - y) = 0 := by rw [smul_sub]; exact sub_eq_zero.mpr hxy
  have hscalar : Ideal.Quotient.mk (J (OrderDual.ofDual s)) (algebraMap A _ h) =
      πs (algebraMap A _ h) := (πs.commutes h).symm
  have hs : Ideal.Quotient.mk (J (OrderDual.ofDual s)) (algebraMap A _ h * z) = 0 := by
    rw [map_mul, hscalar, hz, ← map_mul, ← Algebra.smul_def, hzero, map_zero]
  have hw : algebraMap A _ h * z ∈ P.weighted N k (OrderDual.ofDual r).val.succ := by
    exact (hJ (OrderDual.ofDual s)).symm ▸ Ideal.Quotient.eq_zero_iff_mem.mp hs
  have hk := P.fac_colon_h_mem N k h hh hI (OrderDual.ofDual r).val 1
    (OrderDual.ofDual r).pos le_rfl z (by rw [pow_one]; exact hw)
  have hzr : Ideal.Quotient.mk (J (OrderDual.ofDual r)) z = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((hJ (OrderDual.ofDual r)) ▸ hk)
  change (limit.π D r).hom x = (limit.π D r).hom y
  apply sub_eq_zero.mp
  rw [← map_sub (limit.π D r).hom, ← hcomp]
  change (D.map g).hom (πs (x - y)) = 0
  rw [← hz]
  exact (sw341_12_levelTransition N k V a (leOfHom g) z).trans hzr

end PresentationLevels

/-! ### Products on the reductions -/

section Products

variable (V : Presentation (A ⧸ G.I))

/-- The complex `C_{H_A,V}(R)` of a presentation, in the universe of the crystalline sections. -/
@[expose] def liftedPresentation : CochainComplex (ModuleCat.{u + 1} A) ℕ :=
  ((ModuleCat.uliftFunctor.{u + 1, u} A).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    ((presentationCochains N k).asFunctor.obj V)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The cup product of normalized cochains on
`C_{H_A,V}(R) = Tot(D^•_V)`. -/
@[expose] def presentationProduct : CochainProduct (liftedPresentation N k V) :=
  (normalizedProduct (Presentation.completedAlgebras N k) V).lift

/-- Paper: Complete Theorem II.2.3.2.1, p. 166. The canonical map from the derived reduction
`C_{H_A,V}(R) ⊗^L_A A₀` to the ordinary one, the complex `C_{H_A,V}(R) ⊗_A A₀`. -/
@[expose] def presentationReduction : (reducedPresentations N k).obj V ⟶
    representedBy.obj ((extendCochains (Ideal.Quotient.mk G.I)).obj (liftedPresentation N k V)) :=
  cochainReduction (Ideal.Quotient.mk G.I) (liftedPresentation N k V)

/-- Paper: Complete Theorem II.2.3.2.1, p. 166. The ideal `I` is zero or generated by an element
which is regular on the completed rings `D^a_V`, so the derived reduction of `C_{H_A,V}(R)` is the
ordinary one. -/
theorem presentationReduction_isIso (_hc : G.IsICrystalline) :
    IsIso (presentationReduction N k V) := by
  rw [presentationReduction]
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · apply sw341_12_cochainReductionBijective
    exact ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.mk_ker.trans hI),
        Ideal.Quotient.mk_surjective⟩
  · refine sw341_12_cochainReductionRegular G.I h hI (isLeftRegular_iff_isRegular.mp hh) _ ?_
    intro n x y hxy
    exact ULift.ext (Subtype.ext (sw341_12_completedRegular N k V ⦋n⦌ h hh hI
      (congrArg (fun z : (liftedPresentation N k V).X n => z.down.val) hxy)))

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. The product on the cohomology of
`C_{H_A,V}(R) ⊗^L_A A₀`: the cup product of normalized cochains modulo `I`. -/
@[expose] def presentationCup (hc : G.IsICrystalline) :
    CohomologyProduct ((reducedPresentations N k).obj V) :=
  CohomologyProduct.transport (presentationReduction N k V) (presentationReduction_isIso N k V hc)
    ((presentationProduct N k V).extend (Ideal.Quotient.mk G.I)).cup

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. The product on the cohomology of
`C_{H_A}(R) ⊗^L_A A₀`, `C_{H_A}(R) = colim_V C_{H_A,V}(R)`: two classes come from a common
generating set `V`, and are multiplied there. -/
@[expose] def affineCup (hc : G.IsICrystalline) (R : SmoothAlgebra (A ⧸ G.I)) :
    CohomologyProduct ((reducedAffine N k).obj R) :=
  CohomologyProduct.image
    (ι := {V : Finset R.ring // Function.Surjective
      (MvPolynomial.eval₂Hom (algebraMap (A ⧸ G.I) R.ring) (Subtype.val : V → R.ring))})
    (fun V => (reducedPresentations N k).obj ⟨R, V.1, V.2⟩)
    (fun V => (reducedUnit N k).app ⟨R, V.1, V.2⟩)
    (fun V => presentationCup N k ⟨R, V.1, V.2⟩ hc)

end Products

/-! ### Evaluation on the diagonal -/

section Diagonal

variable (V : Presentation (A ⧸ G.I))

/-- The projection `D⁰_V → B⁰_{V,1}`. -/
@[expose] def firstLevel :
    ((Presentation.completedAlgebras N k).obj V).obj ⦋0⦌ ⟶ V.Level N k 0 1 :=
  limit.π ((Functor.curry.obj (Presentation.levels N k)).obj (V, ⦋0⦌)) (OrderDual.toDual 1)

/-- The evaluation on the diagonal `(A[T_v]/K)_ℚ → R_ℚ`, `T_v ↦ v`. -/
@[expose] def rationalEvaluation :
    ℚ ⊗[ℤ] (MvPolynomial (V.Variables 0) A ⧸ V.kernel 0 ^ ((1 : ℕ+) : ℕ)) →+* ℚ ⊗[ℤ] V.R.ring :=
  (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ)
    (Ideal.Quotient.lift (V.kernel 0 ^ ((1 : ℕ+) : ℕ)) (V.evaluation 0)
      (fun _ hx => (pow_one (V.kernel 0)).le hx)).toIntAlgHom).toRingHom

section

open ADIV.AllOrders (envelopeHom_exists isDPMorphism_botDPRing rationalJet rationalJet_apply)

local notation "Pol" => MvPolynomial (V.Variables 0) A
local notation "F" => ADIV.AllOrders.adams N (V.Variables 0) k (V.kernel 0)

private theorem sw341_12_fractionEvaluation :
    ∃ f : F →+* V.R.ring, ∀ x : Pol, f (algebraMap Pol F x) = V.evaluation 0 x := by
  let P := sw341_12_polynomialPresentation V 0
  let T := Crystalline.botDPRing V.R.ring
  let b : MvPolynomial (V.Variables 0) (A ⧸ G.I) →+* T := P.baseEval
  obtain ⟨ρ⟩ := P.exists_reduction N k
  obtain ⟨g, hg, -⟩ := envelopeHom_exists P.pdEnvelope T b
    (Ideal.map_le_iff_le_comap.mpr le_rfl) (isDPMorphism_botDPRing T _)
  refine ⟨g.comp ρ.hom, fun x => ?_⟩
  change g (ρ.hom (algebraMap Pol (ADIV.AllOrders.adams N (V.Variables 0) k P.K) x)) = _
  exact (congrArg g (ρ.base x)).trans ((RingHom.congr_fun hg _).trans (P.baseEval_map x))

private theorem sw341_12_fractionEvaluation_rational (f : F →+* V.R.ring)
    (hf : ∀ x : Pol, f (algebraMap Pol F x) = V.evaluation 0 x) (z : F) :
    (1 : ℚ) ⊗ₜ[ℤ] f z = rationalEvaluation V (N.evaluateJet (V.ideal_le_kernel 0) 1 z.val) := by
  let S := Algebra.algebraMapSubmonoid Pol N.denoms
  let j := N.evaluateJet (V.ideal_le_kernel 0) 1
  let e := rationalEvaluation V
  let i : V.R.ring →+* ℚ ⊗[ℤ] V.R.ring := Algebra.TensorProduct.includeRight.toRingHom
  let g := (e.comp j).comp (F).val.toRingHom
  have hpoly (x : Pol) : g (algebraMap Pol F x) = i (f (algebraMap Pol F x)) := by
    change e (j (algebraMap Pol (Localization S) x)) = i (f (algebraMap Pol F x))
    rw [N.evaluateJet_algebraMap, rationalJet_apply, hf]
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj S z.val
  have hz : z * algebraMap Pol F s.val = algebraMap Pol F a := Subtype.ext hs
  have hu : IsUnit (g (algebraMap Pol F s.val)) := by
    change IsUnit (e (j (algebraMap Pol (Localization S) s.val)))
    rw [N.evaluateJet_algebraMap]
    exact (N.rationalJet_isUnit (V.ideal_le_kernel 0) 1 s).map e
  change i (f z) = g z
  apply hu.mul_right_cancel
  calc
    i (f z) * g (algebraMap Pol F s.val) = i (f (z * algebraMap Pol F s.val)) := by
      rw [hpoly s.val, map_mul, map_mul]
    _ = g (algebraMap Pol F a) := by rw [hz, hpoly]
    _ = g z * g (algebraMap Pol F s.val) := by rw [← map_mul, hz]

end

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. Evaluation on the diagonal: there is exactly one
ring homomorphism `D⁰_V → R` which on a fraction `z` of the Adams algebra is the value of `z` at
`T_v = v`, computed in `R_ℚ` (`evaluateJet` at order one). Here `R ⊆ R_ℚ`, since `A₀` is flat over
`ℤ` and `R` is smooth over `A₀`; the values of the Adams fractions on the diagonal are in `R`, by
the congruences `d_{p^a} ≡ p` and `φ_p(f) ≡ f^p`. -/
theorem exists_diagonalEvaluation :
    ∃! δ : ((Presentation.completedAlgebras N k).obj V).obj ⦋0⦌ →+* V.R.ring,
      (∀ a : A, δ (algebraMap A _ a) =
        algebraMap (A ⧸ G.I) V.R.ring (Ideal.Quotient.mk G.I a)) ∧
      ∀ (x : ((Presentation.completedAlgebras N k).obj V).obj ⦋0⦌)
        (z : ADIV.AllOrders.adams N (V.Variables 0) k (V.kernel 0)),
        (firstLevel N k V).hom x = Ideal.Quotient.mk _ z →
          (1 : ℚ) ⊗ₜ[ℤ] δ x =
            rationalEvaluation V (N.evaluateJet (V.ideal_le_kernel 0) 1 z.val) := by
  let P := sw341_12_polynomialPresentation V 0
  let : Algebra.Smooth (A ⧸ G.I) V.R.ring := P.smooth
  let : Module.Flat ℤ (A ⧸ G.I) := N.flat
  let : Module.Flat ℤ V.R.ring := Module.Flat.trans ℤ (A ⧸ G.I) V.R.ring
  have hinj := Module.Flat.tensorProduct_mk_injective ℤ V.R.ring ℚ
  obtain ⟨f, hf⟩ := sw341_12_fractionEvaluation N k V
  have hr := sw341_12_fractionEvaluation_rational N k V f hf
  let J := N.factorialLevel k (V.ideal_le_kernel 0) 1
  have hJ : J = N.orderIdeal k (V.ideal_le_kernel 0) 1 := by
    dsimp only [J]
    rw [ADIV.AllOrders.Normalized.factorialLevel_def, ADIV.AllOrders.factorialIdeal,
      PNat.one_coe, Finset.Icc_eq_empty_of_lt (by decide : (1 : ℕ) < 2), Finset.prod_empty,
      Ideal.one_eq_top, Ideal.map_top, Ideal.top_mul]
  let f₁ := Ideal.Quotient.lift J f fun z hz => by
    have hz' := (ADIV.AllOrders.Normalized.mem_orderIdeal_iff N k (V.ideal_le_kernel 0) 1 z).mp
      (hJ ▸ hz)
    apply hinj
    change (1 : ℚ) ⊗ₜ[ℤ] f z = (1 : ℚ) ⊗ₜ[ℤ] (0 : V.R.ring)
    rw [hr, hz', map_zero, TensorProduct.tmul_zero]
  let δ : ((Presentation.completedAlgebras N k).obj V).obj ⦋0⦌ →+* V.R.ring :=
    f₁.comp (firstLevel N k V).hom.toRingHom
  refine ⟨δ, ⟨?_, ?_⟩, ?_⟩
  · intro a
    change f₁ ((firstLevel N k V).hom (algebraMap A _ a)) = _
    rw [(firstLevel N k V).hom.commutes]
    change f (algebraMap A _ a) = _
    rw [IsScalarTower.algebraMap_apply A (MvPolynomial (V.Variables 0) A), hf,
      Presentation.evaluation, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply]
  · intro x z hz
    change (1 : ℚ) ⊗ₜ[ℤ] f₁ ((firstLevel N k V).hom x) = _
    rw [hz, Ideal.Quotient.lift_mk]
    exact hr z
  · intro d hd
    ext x
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective ((firstLevel N k V).hom x)
    exact hinj ((hd.2 x z hz.symm).trans (by
      change _ = (1 : ℚ) ⊗ₜ[ℤ] f₁ ((firstLevel N k V).hom x)
      rw [← hz, Ideal.Quotient.lift_mk, hr]))

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. Evaluation on the diagonal `D⁰_V → R`,
`T_v ↦ v`. -/
@[expose] def diagonalEvaluation :
    ((Presentation.completedAlgebras N k).obj V).obj ⦋0⦌ →+* V.R.ring :=
  (exists_diagonalEvaluation N k V).choose

/-- Evaluation on the diagonal is a map of `A`-algebras. -/
theorem diagonalEvaluation_algebraMap (a : A) :
    diagonalEvaluation N k V (algebraMap A _ a) =
      algebraMap (A ⧸ G.I) V.R.ring (Ideal.Quotient.mk G.I a) :=
  (exists_diagonalEvaluation N k V).choose_spec.1.1 a

/-- Evaluation on the diagonal is `A`-linear. -/
theorem diagonalEvaluation_smul (a : A)
    (x : ((Presentation.completedAlgebras N k).obj V).obj ⦋0⦌) :
    diagonalEvaluation N k V (a • x) = Ideal.Quotient.mk G.I a • diagonalEvaluation N k V x := by
  rw [Algebra.smul_def, map_mul, diagonalEvaluation_algebraMap, ← Algebra.smul_def]

/-- Evaluation on the diagonal, on cochains of degree zero of `C_{H_A,V}(R)`. -/
@[expose] def diagonalCochain : (liftedPresentation N k V).X 0 ⟶
    (ModuleCat.restrictScalars (Ideal.Quotient.mk G.I)).obj (liftedRing V.R.ring) :=
  ModuleCat.ofHom (X := (liftedPresentation N k V).X 0)
    (Y := (ModuleCat.restrictScalars (Ideal.Quotient.mk G.I)).obj (liftedRing V.R.ring))
    { toFun := fun x => ULift.up (diagonalEvaluation N k V x.down.val)
      map_add' := fun x y => congrArg ULift.up
        (map_add (diagonalEvaluation N k V) x.down.val y.down.val)
      map_smul' := fun a x => congrArg ULift.up (diagonalEvaluation_smul N k V a x.down.val) }

/-- Evaluation on the diagonal, on cochains of degree zero of `C_{H_A,V}(R) ⊗_A A₀`. -/
@[expose] def reducedDiagonal :
    ((extendCochains (Ideal.Quotient.mk G.I)).obj (liftedPresentation N k V)).X 0 ⟶
      liftedRing V.R.ring :=
  ((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} (Ideal.Quotient.mk G.I)).homEquiv _ _).symm
    (diagonalCochain N k V)

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. Evaluation on the diagonal
`H⁰(C_{H_A,V}(R) ⊗^L_A A₀) → R`. -/
@[expose] def diagonalFunctions :
    (cohomologyAt 0).obj ((reducedPresentations N k).obj V) ⟶ liftedRing V.R.ring :=
  (cohomologyAt 0).map (presentationReduction N k V) ≫ zerothCocycle _ ≫ reducedDiagonal N k V

end Diagonal

section PrimeRegularity

open ADIV.AllOrders (Normalized)
open scoped Pointwise

private def sw341_12_completionFamily (V : Presentation (A ⧸ G.I)) (a : SimplexCategory) :
    let P := sw341_12_polynomialPresentation V a.len
    letI := ADIV.FactorialLimit.limitAlgebra (P.system N k) A
    (((Presentation.completedAlgebras N k).obj V).obj a) ≃ₐ[A] (P.system N k).limit := by
  let P := sw341_12_polynomialPresentation V a.len
  let S := P.system N k
  let D := (Functor.curry.obj (Presentation.levels N k)).obj (V, a)
  let r (n : ℕ) := OrderDual.toDual n.succPNat
  let := ADIV.FactorialLimit.limitAlgebra S A
  have : PreservesLimitsOfShape ℕ+ᵒᵈ (forget (CommAlgCat.{u} A)) :=
    inferInstanceAs (PreservesLimitsOfShape ℕ+ᵒᵈ
      ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat.{u}))
  let e (n : ℕ) : D.obj (r n) ≃ₐ[A] (_ ⧸ S.level n) :=
    (Ideal.quotientEquivAlgOfEq A (P.weighted_eq_factorialLevel N k n.succPNat)).symm
  have hmap (m n : ℕ) (g : r m ⟶ r n) (x : D.obj (r m)) :
      e n ((D.map g).hom x) = Ideal.Quotient.factor (S.anti (Nat.le_of_succ_le_succ (leOfHom g)))
        (e m x) := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [show (D.map g).hom (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ z from
      sw341_12_levelTransition N k V a (leOfHom g) z]
    rfl
  let π (n : ℕ) := (e n).toAlgHom.comp (limit.π D (r n)).hom
  let f : ↑(limit D) →ₐ[A] S.limit :=
    { toFun := fun x => ⟨fun n => π n x, TauCeti.mem_ringTowerLimit.mpr fun n => by
        let g : r (n + 1) ⟶ r n := homOfLE (show r (n + 1) ≤ r n from Nat.le_succ _)
        refine (hmap (n + 1) n g _).symm.trans (congrArg (e n) ?_)
        exact ConcreteCategory.congr_hom (limit.w D g) x⟩
      map_zero' := Subtype.ext (funext fun n => map_zero (π n))
      map_one' := Subtype.ext (funext fun n => map_one (π n))
      map_add' x y := Subtype.ext (funext fun n => map_add (π n) x y)
      map_mul' x y := Subtype.ext (funext fun n => map_mul (π n) x y)
      commutes' c := Subtype.ext (funext fun n => (π n).commutes c) }
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    refine Concrete.limit_ext D x y ?_
    rintro ⟨_ | n, hn⟩
    · exact False.elim (Nat.lt_irrefl _ hn)
    · exact (e n).injective (congrArg (fun z : S.limit => z.val n) hxy)
  · intro x
    let w : ∀ j, (D ⋙ forget (CommAlgCat.{u} A)).obj j := by
      rintro ⟨_ | n, hn⟩
      · exact False.elim (Nat.lt_irrefl _ hn)
      · exact (e n).symm (x.val n)
    have hw : w ∈ (D ⋙ forget (CommAlgCat.{u} A)).sections := by
      rintro ⟨_ | m, hm⟩ ⟨_ | n, hn⟩ g
      · exact False.elim (Nat.lt_irrefl _ hm)
      · exact False.elim (Nat.lt_irrefl _ hm)
      · exact False.elim (Nat.lt_irrefl _ hn)
      · apply (e n).injective
        let g' : r m ⟶ r n := g
        change e n ((D.map g').hom ((e m).symm (x.val m))) = e n ((e n).symm (x.val n))
        refine (hmap m n g' _).trans ?_
        rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        exact S.compat x (Nat.le_of_succ_le_succ (leOfHom g'))
    let t := isLimitOfPreserves (forget (CommAlgCat.{u} A)) (limit.isLimit D)
    let y := (Types.isLimitEquivSections t).symm ⟨w, hw⟩
    refine ⟨y, Subtype.ext (funext fun n => ?_)⟩
    have hy : (limit.π D (r n)).hom y = (e n).symm (x.val n) :=
      Types.isLimitEquivSections_symm_apply t ⟨w, hw⟩ (r n)
    change e n ((limit.π D (r n)).hom y) = x.val n
    rw [hy, AlgEquiv.apply_symm_apply]

private theorem sw341_12_primeRegularOfFlatInt (M : Type*) [AddCommGroup M] [Module.Flat ℤ M]
    (p : Nat.Primes) : IsSMulRegular M p.val := by
  have h := Module.Flat.isSMulRegular_of_isRegular (M := M)
    (IsRegular.of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero))
  exact fun x y hxy => h (by simpa only [natCast_zsmul] using hxy)

private theorem sw341_12_pdLimitRegular {R : Type u} [CommRing R] [Module.Flat ℤ R]
    {J : Ideal R} (γ : DividedPowers J) (p : Nat.Primes) :
    IsSMulRegular (pdSystem γ).limit p.val := by
  have hp : IsLeftRegular (p.val : R) := isLeftRegular_natCast.mpr
    (sw341_12_primeRegularOfFlatInt R p)
  let F : System R := ⟨γ.pdFiltration, γ.pdFiltration_antitone⟩
  have h := F.factorial.regular (p.val : R) hp (F.factorial_shrinks p.val p.property.pos)
  rw [map_natCast] at h
  exact isLeftRegular_natCast.mp (show IsLeftRegular (p.val : F.factorial.limit) from h)

private theorem sw341_12_tensorPrimeRegular (hc : G.IsICrystalline)
    (V : Presentation (A ⧸ G.I)) (a : SimplexCategory) (p : Nat.Primes) :
    IsSMulRegular ((A ⧸ G.I) ⊗[A] (((Presentation.completedAlgebras N k).obj V).obj a)) p.val := by
  let P := sw341_12_polynomialPresentation V a.len
  let := ADIV.FactorialLimit.limitAlgebra (P.system N k) A
  let := P.pdLimitAlgebra
  let : Module.Flat ℤ P.pdEnvelope.object := (ADIV.AllOrders.PrimeReduction.presentation_flat P N).1
  obtain ⟨ρ⟩ := P.exists_reduction N k
  let e := ((sw341_12_completionFamily N k V a).toLinearEquiv.lTensor (A ⧸ G.I)).toAddEquiv
  let d := (ρ.tensorComparison hc).toLinearEquiv.toAddEquiv
  exact ((e.trans d).toNatLinearEquiv.isSMulRegular_congr p.val).mpr
    (sw341_12_pdLimitRegular P.pdEnvelope.object.dividedPowers p)

private theorem sw341_12_tensorSubmoduleInjective {M : Type*} {T : Type*}
    [AddCommGroup M] [AddCommGroup T] [Module A M] [Module A T] (f : M →ₗ[A] T)
    (hs : ∀ x, f x ∈ G.I • (⊤ : Submodule A T) → x ∈ G.I • (⊤ : Submodule A M)) :
    Function.Injective (f.lTensor (A ⧸ G.I)) := by
  intro x y hxy
  apply sub_eq_zero.mp
  obtain ⟨w, hw⟩ := TensorProduct.exists_one_tmul_eq G.I (x - y)
  rw [← hw]
  have hz : (1 : A ⧸ G.I) ⊗ₜ[A] f w = 0 := by
    rw [← LinearMap.lTensor_tmul, hw, map_sub, hxy, sub_self]
  have hm := congrArg (TensorProduct.quotTensorEquivQuotSMul T G.I) hz
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero, Submodule.Quotient.mk_eq_zero] at hm
  apply (TensorProduct.quotTensorEquivQuotSMul M G.I).injective
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero, Submodule.Quotient.mk_eq_zero]
  exact hs w hm

private theorem sw341_12_normalized_saturated (V : Presentation (A ⧸ G.I)) (n : ℕ)
    (h : A) (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h})
    (z : ((Presentation.completedAlgebras N k ⋙ cosimplicialModule).obj V).obj ⦋n⦌)
    (hz : h • z ∈ ADIII.cosimplicialNormSubmodule
      ((Presentation.completedAlgebras N k ⋙ cosimplicialModule).obj V) n) :
    z ∈ ADIII.cosimplicialNormSubmodule
      ((Presentation.completedAlgebras N k ⋙ cosimplicialModule).obj V) n := by
  let C := (Presentation.completedAlgebras N k ⋙ cosimplicialModule).obj V
  cases n with
  | zero => exact Submodule.mem_top (R := A) (M := C.obj ⦋0⦌)
  | succ n =>
    apply (Foundations.ChartSite.mem_cosimplicialNormSubmodule_succ C n z).mpr
    intro i
    have hi := (Foundations.ChartSite.mem_cosimplicialNormSubmodule_succ C n (h • z)).mp hz i
    have hzero : h • (C.map (SimplexCategory.σ i)).hom z = h • (0 : C.obj ⦋n⦌) :=
      ((map_smul (C.map (SimplexCategory.σ i)).hom h z).symm.trans hi).trans (smul_zero h).symm
    exact sw341_12_completedRegular N k V ⦋n⦌ h hh hI hzero

private theorem sw341_12_reducedTermRegular (hc : G.IsICrystalline)
    (V : Presentation (A ⧸ G.I)) (p : Nat.Primes) (n : ℕ) :
    IsSMulRegular (((extendCochains (Ideal.Quotient.mk G.I)).obj
      (liftedPresentation N k V)).X n) (p.val : A ⧸ G.I) := by
  let M := (liftedPresentation N k V).X n
  let T := ((Presentation.completedAlgebras N k).obj V).obj ⦋n⦌
  let f : M →ₗ[A] T :=
    { toFun := fun x => x.down.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun _ _ h => ULift.ext (Subtype.ext h)
  have he : Function.Injective (f.lTensor (A ⧸ G.I)) := by
    apply sw341_12_tensorSubmoduleInjective
    intro x hx
    rcases N.principal with hI | ⟨h, hh, hI⟩
    · rw [hI, ← Ideal.zero_eq_bot, zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot] at hx ⊢
      exact hf (hx.trans (map_zero f).symm)
    · rw [hI, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hx ⊢
      obtain ⟨y, -, hy⟩ := hx
      have hy' := sw341_12_normalized_saturated N k V n h hh hI y
        (hy.symm ▸ x.down.property)
      refine ⟨ULift.up ⟨y, hy'⟩, Submodule.mem_top, hf ?_⟩
      exact (map_smul f h _).trans hy
  intro x y hxy
  apply he
  apply sw341_12_tensorPrimeRegular N k hc V ⦋n⦌ p
  have hxy' : p.val • x = p.val • y := by
    simpa only [Nat.cast_smul_eq_nsmul] using hxy
  exact (map_nsmul (f.lTensor (A ⧸ G.I)) p.val x).symm.trans
    ((congrArg (f.lTensor (A ⧸ G.I)) hxy').trans (map_nsmul (f.lTensor (A ⧸ G.I)) p.val y))

end PrimeRegularity

/-! ### Reduction modulo a prime -/

section ModPrime

variable (G) in
/-- The reduction `A₀ → A₀/p`. -/
@[expose] def residueMap (p : Nat.Primes) :
    A ⧸ G.I →+* (A ⧸ G.I) ⧸ Ideal.span {((p.val : ℕ) : A ⧸ G.I)} :=
  Ideal.Quotient.mk _

variable (p : Nat.Primes)

/-- Paper: Complete Theorem II.2.3.2.1, p. 167 (the proof). The canonical map from the derived
reduction of `C_{H_A,V}(R)` along `A → A₀ → A₀/p` to the ordinary one. -/
@[expose] def presentationReductionMod (V : Presentation (A ⧸ G.I)) :
    (liftedBaseChange (residueMap G p)).obj ((reducedPresentations N k).obj V) ⟶
      representedBy.obj ((extendCochains (residueMap G p)).obj
        ((extendCochains (Ideal.Quotient.mk G.I)).obj (liftedPresentation N k V))) :=
  (liftedBaseChange (residueMap G p)).map (presentationReduction N k V) ≫
    cochainReduction (residueMap G p) _

/-- Paper: Complete Theorem II.2.3.2.1, p. 167 (the proof). The complexes `C_{H_A,V}(R) ⊗_A A₀` have
no `p`-torsion, so their derived reduction modulo `p` is the ordinary one. -/
theorem presentationReductionMod_isIso (_hc : G.IsICrystalline) (V : Presentation (A ⧸ G.I)) :
    IsIso (presentationReductionMod N k p V) := by
  let : Module.Flat ℤ (A ⧸ G.I) := N.flat
  have hp : IsRegular (p.val : A ⧸ G.I) := isRegular_natCast.mpr
    (sw341_12_primeRegularOfFlatInt (A ⧸ G.I) p)
  rw [presentationReductionMod]
  have := presentationReduction_isIso N k V _hc
  exact IsIso.comp_isIso'
    ((liftedBaseChange (residueMap G p)).map_isIso _)
    (sw341_12_cochainReductionRegular _ _ rfl hp _
      (sw341_12_reducedTermRegular N k _hc V p))

/-- The product on the cohomology of `C_{H_A,V}(R) ⊗^L_A A₀/p`: the cup product of normalized
cochains modulo `I` and `p`. -/
@[expose] def presentationCupMod (hc : G.IsICrystalline) (V : Presentation (A ⧸ G.I)) :
    CohomologyProduct
      ((liftedBaseChange (residueMap G p)).obj ((reducedPresentations N k).obj V)) :=
  CohomologyProduct.transport (presentationReductionMod N k p V)
    (presentationReductionMod_isIso N k p hc V)
    (((presentationProduct N k V).extend (Ideal.Quotient.mk G.I)).extend (residueMap G p)).cup

/-- The canonical map from the derived reduction of `Ω^•_{R/A₀}` modulo `p` to the ordinary one. -/
@[expose] def formsReductionMod (R : SmoothAlgebra (A ⧸ G.I)) :
    (liftedBaseChange (residueMap G p)).obj ((formsDiagram (A ⧸ G.I)).obj R) ⟶
      representedBy.obj ((extendCochains (residueMap G p)).obj (liftedForms.obj R.ring)) :=
  cochainReduction (residueMap G p) _

include N in
/-- The modules of forms of a smooth algebra are flat and `A₀` has no `p`-torsion, so the derived
reduction of the de Rham complex modulo `p` is the ordinary one. -/
theorem formsReductionMod_isIso (R : SmoothAlgebra (A ⧸ G.I)) :
    IsIso (formsReductionMod p R) := by
  let B := A ⧸ G.I
  let : Module.Flat ℤ B := N.flat
  have hp : IsRegular (p.val : B) := isRegular_natCast.mpr (sw341_12_primeRegularOfFlatInt B p)
  rw [formsReductionMod]
  refine sw341_12_cochainReductionRegular _ _ rfl hp _ ?_
  intro n
  let : Algebra.Smooth B R.ring := R.property
  let D := ⋀[R.ring]^n (KaehlerDifferential B R.ring)
  have : Module.Projective R.ring D := exteriorPower.instProjective n
  have : Module.Flat R.ring D := Module.Flat.of_projective
  have : Module.Flat B D := Module.Flat.trans B R.ring D
  have h := Module.Flat.isSMulRegular_of_isRegular (M := D) hp
  exact fun x y hxy => ULift.ext (h (congrArg ULift.down hxy))

/-- The wedge product on the cohomology of `Ω^•_{R/A₀} ⊗^L A₀/p`. -/
@[expose] def wedgeCupMod (R : SmoothAlgebra (A ⧸ G.I)) :
    CohomologyProduct ((liftedBaseChange (residueMap G p)).obj ((formsDiagram (A ⧸ G.I)).obj R)) :=
  CohomologyProduct.transport (formsReductionMod p R) (formsReductionMod_isIso N p R)
    ((wedgeProduct R.ring).lift.extend (residueMap G p)).cup

/-- Evaluation on the diagonal modulo `p`, `H⁰(C_{H_A,V}(R) ⊗^L_A A₀/p) → R/p`. -/
@[expose] def diagonalFunctionsMod (V : Presentation (A ⧸ G.I)) :
    (cohomologyAt 0).obj ((liftedBaseChange (residueMap G p)).obj
      ((reducedPresentations N k).obj V)) ⟶
        (ModuleCat.extendScalars (residueMap G p)).obj (liftedRing V.R.ring) :=
  (cohomologyAt 0).map (presentationReductionMod N k p V) ≫ zerothCocycle _ ≫
    (ModuleCat.extendScalars (residueMap G p)).map (reducedDiagonal N k V)

/-- The inclusion `H⁰(Ω^•_{R/A₀} ⊗^L A₀/p) → R/p` of the closed forms of degree zero. -/
@[expose] def closedFunctionsMod (R : SmoothAlgebra (A ⧸ G.I)) :
    (cohomologyAt 0).obj ((liftedBaseChange (residueMap G p)).obj
      ((formsDiagram (A ⧸ G.I)).obj R)) ⟶
        (ModuleCat.extendScalars (residueMap G p)).obj (liftedRing R.ring) :=
  (cohomologyAt 0).map (formsReductionMod p R) ≫ zerothCocycle _ ≫
    (ModuleCat.extendScalars (residueMap G p)).map (zeroForms R.ring)

end ModPrime

/-! ### The filtered colimit of presentations

At a fixed smooth algebra the finite generating sets form a final subcategory of the
comma category computing the left Kan extension. We take the colimit of complexes
before passing to the derived category. Exactness is used twice, to retain regularity
of the generator of the base ideal and to compute homology after reduction.
-/

section UnitComparison

open HomologicalComplex CochainComplex.DerivedExtensionScalars

private def sw2049_sets {B : Type u} [CommRing B] (R : SmoothAlgebra B) :=
  {V : Finset R.ring // Function.Surjective
    (MvPolynomial.eval₂Hom (algebraMap B R.ring) (Subtype.val : V → R.ring))}

private instance sw2049_setsPreorder {B : Type u} [CommRing B] (R : SmoothAlgebra B) :
    Preorder (sw2049_sets R) := inferInstanceAs (Preorder {V : Finset R.ring //
      Function.Surjective (MvPolynomial.eval₂Hom (algebraMap B R.ring)
        (Subtype.val : V → R.ring))})

private theorem sw2049_generates_mono {B : Type u} [CommRing B] {R : SmoothAlgebra B}
    {V W : Finset R.ring} (h : V ⊆ W)
    (hV : Function.Surjective
      (MvPolynomial.eval₂Hom (algebraMap B R.ring) (Subtype.val : V → R.ring))) :
    Function.Surjective
      (MvPolynomial.eval₂Hom (algebraMap B R.ring) (Subtype.val : W → R.ring)) := by
  intro y
  obtain ⟨x, rfl⟩ := hV y
  refine ⟨MvPolynomial.rename (fun v : V => (⟨v.1, h v.2⟩ : W)) x, ?_⟩
  exact MvPolynomial.eval₂Hom_rename _ _ _ _

private theorem sw2049_setsFiltered {B : Type u} [CommRing B] (R : SmoothAlgebra B) :
    IsFiltered (sw2049_sets R) := by
  classical
  have : Nonempty (sw2049_sets R) := by
    obtain ⟨C, h⟩ := Presentation.exists_presentation R
    cases C with
    | mk R' V hV =>
      change R' = R at h
      subst R'
      exact ⟨⟨V, hV⟩⟩
  have : IsDirectedOrder (sw2049_sets R) :=
    ⟨fun V W => ⟨⟨V.1 ∪ W.1, sw2049_generates_mono Finset.subset_union_left V.2⟩,
      Finset.subset_union_left, Finset.subset_union_right⟩⟩
  infer_instance

private def sw2049_toPresentation {B : Type u} [CommRing B] (R : SmoothAlgebra B) :
    sw2049_sets R ⥤ Presentation B where
  obj V := ⟨R, V.1, V.2⟩
  map h := ⟨𝟙 R, fun _ hv => leOfHom h hv⟩
  map_id _ := Presentation.Hom.ext rfl
  map_comp _ _ := Presentation.Hom.ext (Category.id_comp _).symm

private def sw2049_inclusion {B : Type u} [CommRing B] (R : SmoothAlgebra B) :
    sw2049_sets R ⥤ CostructuredArrow (Presentation.projection B) R where
  obj V := CostructuredArrow.mk (Y := (sw2049_toPresentation R).obj V) (𝟙 R)
  map h := CostructuredArrow.homMk ((sw2049_toPresentation R).map h) (Category.comp_id _)
  map_id V := CostructuredArrow.hom_ext _ _ ((sw2049_toPresentation R).map_id V)
  map_comp g h := CostructuredArrow.hom_ext _ _ ((sw2049_toPresentation R).map_comp g h)

private theorem sw2049_inclusionFinal {B : Type u} [CommRing B] (R : SmoothAlgebra B) :
    (sw2049_inclusion R).Final := by
  classical
  have := sw2049_setsFiltered R
  refine Functor.final_of_exists_of_isFiltered _ (fun d => ?_) (fun {d V} s t => ?_)
  · obtain ⟨W⟩ := (sw2049_setsFiltered R).nonempty
    let U : sw2049_sets R := ⟨W.1 ∪ d.left.V.image (SmoothAlgebra.map d.hom),
      sw2049_generates_mono Finset.subset_union_left W.2⟩
    let a : d.left ⟶ (sw2049_toPresentation R).obj U :=
      ⟨d.hom, fun _ hv => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)⟩
    exact ⟨U, ⟨CostructuredArrow.homMk a (Category.comp_id d.hom)⟩⟩
  · have he : s = t := CostructuredArrow.hom_ext _ _
      (Presentation.Hom.ext ((Category.comp_id _).symm.trans
        ((CostructuredArrow.w s).trans ((CostructuredArrow.w t).symm.trans (Category.comp_id _)))))
    exact ⟨V, 𝟙 V, by rw [he]⟩

private def sw2049_cocone (R : SmoothAlgebra (A ⧸ G.I)) :
    Cocone (sw2049_toPresentation R ⋙ (presentationCochains N k).asFunctor) where
  pt := (smoothCochains N k).asFunctor.obj R
  ι :=
    { app := fun V => (presentationToSmooth N k).app ((sw2049_toPresentation R).obj V)
      naturality := fun V W h => by
        have e := (presentationToSmooth N k).naturality ((sw2049_toPresentation R).map h)
        change _ ≫ _ = _ ≫ (smoothCochains N k).asFunctor.map (𝟙 R) at e
        erw [CategoryTheory.Functor.map_id, Category.comp_id] at e
        exact e.trans (Category.comp_id _).symm }

-- Identify the actual unit maps with the legs of the colimit, degree by degree.
private theorem sw2049_coconeIsColimit (R : SmoothAlgebra (A ⧸ G.I)) :
    Nonempty (IsColimit (sw2049_cocone N k R)) := by
  have := sw2049_inclusionFinal R
  refine ⟨HomologicalComplex.isColimitOfEval _ _ (fun n => ?_)⟩
  let D := (presentationCochains N k).X n
  let L := Presentation.projection (A ⧸ G.I)
  let E := Functor.LeftExtension.mk (L.lan.obj D) (L.lanUnit.app D)
  have h : IsColimit (E.coconeAt R) :=
    Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _ (L.lanUnit.app D) R
  refine IsColimit.ofIsoColimit
    ((Functor.Final.isColimitWhiskerEquiv (sw2049_inclusion R) _).symm h)
    (Cocone.ext (Iso.refl _) (fun V => ?_))
  change ((L.lanUnit.app D).app ((sw2049_toPresentation R).obj V) ≫
    (L.lan.obj D).map (𝟙 R)) ≫ 𝟙 _ = ((L.lanAdjunction (ModuleCat.{u} A)).unit.app D).app _
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Functor.lanAdjunction_unit]

private theorem sw2049_regular_colimit {S : Type u} [CommRing S]
    {J : Type u} [Category.{u} J] [IsFiltered J]
    {D : J ⥤ ModuleCat.{u + 1} S} {C : Cocone D} (hC : IsColimit C) (c : S)
    (h : ∀ j, IsSMulRegular (D.obj j) c) : IsSMulRegular C.pt c := by
  let a : D ⟶ D := c • 𝟙 D
  have (j : J) : Mono (a.app j) := (ModuleCat.mono_iff_injective _).mpr (h j)
  have : Mono a := NatTrans.mono_of_mono_app _
  have : HasExactColimitsOfShape J (ModuleCat.{u + 1} S) :=
    HasExactColimitsOfShape.domain_of_functor J
      (forget₂ (ModuleCat.{u + 1} S) AddCommGrpCat.{u + 1})
  have hm : Mono (c • 𝟙 C.pt) :=
    colim.map_mono' a hC hC _ fun j => by
      change C.ι.app j ≫ (c • 𝟙 C.pt) = (c • 𝟙 (D.obj j)) ≫ C.ι.app j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact ((C.ι.app j).hom.map_smul c x).symm
  exact (ModuleCat.mono_iff_injective _).mp hm

-- The lifted modules have the same underlying groups as the lifted abelian groups.
private theorem sw2049_ulift_preserves {S : Type u} [CommRing S]
    {J : Type u} [Category.{u} J] :
    PreservesColimitsOfShape J (ModuleCat.uliftFunctor.{u + 1, u} S) := by
  have : PreservesColimitsOfShape J (ModuleCat.uliftFunctor.{u + 1, u} S ⋙
      forget₂ (ModuleCat.{u + 1} S) AddCommGrpCat.{u + 1}) :=
    inferInstanceAs (PreservesColimitsOfShape J
      (forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}))
  exact preservesColimitsOfShape_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{u + 1} S) AddCommGrpCat.{u + 1})

private theorem sw2049_qis_leg {S : Type u} [CommRing S]
    {J : Type u} [Category.{u} J] [IsFiltered J]
    {D : J ⥤ CochainComplex (ModuleCat.{u + 1} S) ℕ} {C : Cocone D}
    (hC : IsColimit C) (h : ∀ (i j : J) (g : i ⟶ j), QuasiIso (D.map g)) (j : J) :
    QuasiIso (C.ι.app j) := by
  rw [quasiIso_iff]
  intro n
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u + 1} S) (ComplexShape.up ℕ) n
  have : HasExactColimitsOfShape J (ModuleCat.{u + 1} S) :=
    HasExactColimitsOfShape.domain_of_functor J
      (forget₂ (ModuleCat.{u + 1} S) AddCommGrpCat.{u + 1})
  have : PreservesColimitsOfShape J H :=
    Stacks.HomologyColimit.preservesColimitsOfShape_homologyFunctor _ _
  have hc := isColimitOfPreserves H hC
  have hev : (D ⋙ H).IsEventuallyConstantFrom j := by
    intro i g
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (h _ _ g) n)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact hev.isIso_ι_of_isColimit hc

private theorem sw2049_Q_map_isIso {S : Type u} [CommRing S]
    {K L : CochainComplex (ModuleCat.{u + 1} S) ℕ} (f : K ⟶ L) :
    IsIso (representedBy.map f) ↔ QuasiIso f := by
  change IsIso (DerivedCategory.Q.map (extendMap f ComplexShape.embeddingUpNat)) ↔ _
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_extendMap_iff]

-- Compare the two orders of extension (of scalars and of the grading) before applying Q.
private theorem sw2049_reduction_natural {S T : Type u} [CommRing S] [CommRing T]
    (g : S →+* T) {K L : CochainComplex (ModuleCat.{u + 1} S) ℕ} (f : K ⟶ L) :
    (liftedBaseChange g).map (representedBy.map f) ≫ cochainReduction g L =
      cochainReduction g K ≫ representedBy.map ((extendCochains g).map f) := by
  let D := totalDerivedExtensionScalars.{u, u, u + 1} g
  let E : ModuleCat.{u + 1} S ⥤ ModuleCat.{u + 1} T := ModuleCat.extendScalars g
  have : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} g).isLeftAdjoint
  let emb := ComplexShape.embeddingUpNat
  let m := extendMap f emb
  let a := (mapHomologicalComplexExtendIso E L emb).inv
  let b := (mapHomologicalComplexExtendIso E K emb).inv
  let F := E.mapHomologicalComplex (ComplexShape.up ℤ)
  let p := extendMap ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map f) emb
  have h : F.map m ≫ a = b ≫ p :=
    mapHomologicalComplexExtendIso_inv_naturality E K f emb
  let α : DerivedCategory.Q ⋙ D.functor ⟶ F ⋙ DerivedCategory.Q := D.comparison
  have hn : D.functor.map (DerivedCategory.Q.map m) ≫ α.app (L.extend emb) =
      α.app (K.extend emb) ≫ DerivedCategory.Q.map (F.map m) :=
    α.naturality m
  change D.functor.map (DerivedCategory.Q.map m) ≫
    (α.app (L.extend emb) ≫ DerivedCategory.Q.map a) =
    (α.app (K.extend emb) ≫ DerivedCategory.Q.map b) ≫ DerivedCategory.Q.map p
  rw [← Category.assoc, hn, Category.assoc, ← CategoryTheory.Functor.map_comp, h,
    DerivedCategory.Q.map_comp b p, Category.assoc]

private theorem sw2049_reduced_map_quasiIso {S T : Type u} [CommRing S] [CommRing T]
    (g : S →+* T) {K L : CochainComplex (ModuleCat.{u + 1} S) ℕ} (f : K ⟶ L)
    (hK : IsIso (cochainReduction g K)) (hL : IsIso (cochainReduction g L))
    (h : IsIso ((liftedBaseChange g).map (representedBy.map f))) :
    QuasiIso ((extendCochains g).map f) := by
  apply (sw2049_Q_map_isIso _).mp
  have hz : IsIso (cochainReduction g K ≫ representedBy.map ((extendCochains g).map f)) := by
    rw [← sw2049_reduction_natural]
    infer_instance
  exact IsIso.of_isIso_comp_left (cochainReduction g K) _

private theorem sw2049_derived_map_isIso {S T : Type u} [CommRing S] [CommRing T]
    (g : S →+* T) {K L : CochainComplex (ModuleCat.{u + 1} S) ℕ} (f : K ⟶ L)
    (hK : IsIso (cochainReduction g K)) (hL : IsIso (cochainReduction g L))
    (h : QuasiIso ((extendCochains g).map f)) :
    IsIso ((liftedBaseChange g).map (representedBy.map f)) := by
  have := (sw2049_Q_map_isIso _).mpr h
  have hz : IsIso ((liftedBaseChange g).map (representedBy.map f) ≫ cochainReduction g L) := by
    rw [sw2049_reduction_natural]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (cochainReduction g L)

-- The principal quotient comparison also applies to the affine colimit complex.
private theorem sw2049_affine_reduction (R : SmoothAlgebra (A ⧸ G.I)) :
    IsIso (cochainReduction (Ideal.Quotient.mk G.I)
      (((ModuleCat.uliftFunctor.{u + 1, u} A).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((smoothCochains N k).asFunctor.obj R))) := by
  let J := sw2049_sets R
  have : IsFiltered J := sw2049_setsFiltered R
  let U := (ModuleCat.uliftFunctor.{u + 1, u} A).mapHomologicalComplex (ComplexShape.up ℕ)
  let L := U.mapCocone (sw2049_cocone N k R)
  have : PreservesColimitsOfShape J (ModuleCat.uliftFunctor.{u + 1, u} A) :=
    sw2049_ulift_preserves
  obtain ⟨hC⟩ := sw2049_coconeIsColimit N k R
  have hL : IsColimit L := isColimitOfPreserves U hC
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · apply sw341_12_cochainReductionBijective
    exact ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.mk_ker.trans hI),
        Ideal.Quotient.mk_surjective⟩
  · apply sw341_12_cochainReductionRegular G.I h hI (isLeftRegular_iff_isRegular.mp hh)
    intro n
    let H := HomologicalComplex.eval (ModuleCat.{u + 1} A) (ComplexShape.up ℕ) n
    have hE := isColimitOfPreserves H hL
    refine sw2049_regular_colimit hE h (fun j => ?_)
    let V := (sw2049_toPresentation R).obj j
    change IsSMulRegular ((liftedPresentation N k V).X n) h
    intro x y hxy
    exact ULift.ext (Subtype.ext (sw341_12_completedRegular N k V ⦋n⦌ h hh hI
      (congrArg (fun z : (liftedPresentation N k V).X n => z.down.val) hxy)))

private theorem sw2049_reduced_unit (hc : G.IsICrystalline)
    (hm : ∀ (V W : Presentation (A ⧸ G.I)) (g : V ⟶ W),
      IsIso g.base → IsIso ((reducedPresentations N k).map g))
    (V : Presentation (A ⧸ G.I)) : IsIso ((reducedUnit N k).app V) := by
  cases V with
  | mk R W hW =>
    let J := sw2049_sets R
    let j : J := ⟨W, hW⟩
    have : IsFiltered J := sw2049_setsFiltered R
    let C := sw2049_cocone N k R
    let U := (ModuleCat.uliftFunctor.{u + 1, u} A).mapHomologicalComplex (ComplexShape.up ℕ)
    let E := extendCochains (Ideal.Quotient.mk G.I)
    let L := U.mapCocone C
    have : PreservesColimitsOfShape J (ModuleCat.uliftFunctor.{u + 1, u} A) :=
      sw2049_ulift_preserves
    have : (ModuleCat.extendScalars.{u, u, u + 1} (Ideal.Quotient.mk G.I)).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} (Ideal.Quotient.mk G.I)).isLeftAdjoint
    have : PreservesColimitsOfShape J E := by
      dsimp only [E, extendCochains]
      infer_instance
    obtain ⟨hC⟩ := sw2049_coconeIsColimit N k R
    have hL : IsColimit L := isColimitOfPreserves U hC
    have hM : IsColimit (E.mapCocone L) := isColimitOfPreserves E hL
    have hreduced (v : J) : IsIso (cochainReduction (Ideal.Quotient.mk G.I)
        ((sw2049_toPresentation R ⋙ (presentationCochains N k).asFunctor ⋙ U).obj v)) :=
      presentationReduction_isIso N k ((sw2049_toPresentation R).obj v) hc
    have htrans (v w : J) (g : v ⟶ w) :
        QuasiIso ((sw2049_toPresentation R ⋙ (presentationCochains N k).asFunctor ⋙ U ⋙ E).map g) := by
      let f := (sw2049_toPresentation R).map g
      have hf := hm _ _ f (show IsIso (𝟙 R) from inferInstance)
      exact sw2049_reduced_map_quasiIso _ (U.map ((presentationCochains N k).asFunctor.map f))
        (hreduced v) (hreduced w) hf
    have hq := sw2049_qis_leg hM htrans j
    exact sw2049_derived_map_isIso _ (L.ι.app j) (hreduced j)
      (sw2049_affine_reduction N k R) hq

/-- The filtered-colimit step of Complete II.2.3.2.1, p. 167. Invertibility of the
unit is equivalent to invariance under substitutions over isomorphisms of smooth algebras. -/
private theorem sw2069_reducedUnit_isIso_iff (hc : G.IsICrystalline) :
    (∀ V, IsIso ((reducedUnit N k).app V)) ↔
      ∀ (V W : Presentation (A ⧸ G.I)) (g : V ⟶ W),
        IsIso g.base → IsIso ((reducedPresentations N k).map g) := by
  refine ⟨?_, sw2049_reduced_unit N k hc⟩
  intro hu V W g hg
  have : IsIso ((Presentation.projection (A ⧸ G.I) ⋙ reducedAffine N k).map g) :=
    (reducedAffine N k).map_isIso g.base
  have : IsIso ((reducedPresentations N k).map g ≫ (reducedUnit N k).app W) := by
    rw [(reducedUnit N k).naturality]
    exact IsIso.comp_isIso' (hu V) inferInstance
  have := hu W
  exact IsIso.of_isIso_comp_right _ ((reducedUnit N k).app W)

end UnitComparison

section UnitProducts

open FactorialNerve

private theorem presentationReduction_natural {V W : Presentation (A ⧸ G.I)} (g : V ⟶ W) :
    (reducedPresentations N k).map g ≫ presentationReduction N k W =
      presentationReduction N k V ≫ representedBy.map ((reduced N k).map g) :=
  sw2049_reduction_natural (Ideal.Quotient.mk G.I)
    (((ModuleCat.uliftFunctor.{u+1,u} A).mapHomologicalComplex (ComplexShape.up ℕ)).map
      ((presentationCochains N k).asFunctor.map g))

private theorem presentationReduction_cup (hc : G.IsICrystalline)
    (V : Presentation (A ⧸ G.I)) :
    PreservesCup (presentationReduction N k V) (presentationCup N k V hc)
      ((presentationProduct N k V).extend (Ideal.Quotient.mk G.I)).cup :=
  CohomologyProduct.preservesCup_transport _ (presentationReduction_isIso N k V hc) _

private theorem presentation_map_cup (hc : G.IsICrystalline)
    {V W : Presentation (A ⧸ G.I)} (g : V ⟶ W) :
    PreservesCup ((reducedPresentations N k).map g)
      (presentationCup N k V hc) (presentationCup N k W hc) := by
  have := presentationReduction_isIso N k W hc
  apply cup_cancel (presentationReduction_cup N k hc W)
  rw [presentationReduction_natural]
  exact cup_comp (presentationReduction_cup N k hc V)
    (cup_of_mul (mul_mod G.I (normalized_mul (Presentation.completedAlgebras N k) g)))

end UnitProducts

section OrdinaryComparison

open FactorialNerve
local notation "B" => A ⧸ G.I
local notation "q" => Ideal.Quotient.mk G.I
local notation "P" => Presentation.projection (A ⧸ G.I)
local notation "K" => FactorialNerve.reduced N k

private theorem zero_square {S : Type u} [CommRing S] {X Y : DerivedCategory (ModuleCat.{u+1} S)}
    {C D : CochainComplex (ModuleCat.{u+1} S) ℕ} {Z : ModuleCat.{u+1} S}
    (a : X ⟶ Y) (b : X ⟶ representedBy.obj C) (c : Y ⟶ representedBy.obj D)
    (d : C ⟶ D) (he : a ≫ c = b ≫ representedBy.map d)
    (p : C.X 0 ⟶ Z) (r : D.X 0 ⟶ Z) (hd : d.f 0 ≫ r = p) :
    (cohomologyAt 0).map a ≫ (cohomologyAt 0).map c ≫ zerothCocycle D ≫ r =
      (cohomologyAt 0).map b ≫ zerothCocycle C ≫ p := by
  rw [← Category.assoc, ← Functor.map_comp, he, Functor.map_comp, Category.assoc,
    ← Category.assoc _ (zerothCocycle _), zero_natural, Category.assoc, hd]

private theorem cup_square {S : Type u} [CommRing S] {X Y Z T : DerivedCategory (ModuleCat.{u+1} S)}
    (a : X ⟶ Y) (b : X ⟶ Z) (c : Y ⟶ T) (d : Z ⟶ T) (he : a ≫ c = b ≫ d)
    (hb : IsIso b) (hc : IsIso c) {p : CohomologyProduct Z} {r : CohomologyProduct T}
    (h : PreservesCup d p r) :
    PreservesCup a (p.transport b hb) (r.transport c hc) := by
  apply cup_cancel (CohomologyProduct.preservesCup_transport c hc r)
  rw [he]
  exact cup_comp (CohomologyProduct.preservesCup_transport b hb p) h

private theorem paste_square {C : Type*} [Category* C] {X Y Z X' Y' Z' : C}
    {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (h : x ≫ f' = f ≫ y) (i : y ≫ g' = g ≫ z) :
    x ≫ f' ≫ g' = (f ≫ g) ≫ z := by rw [← Category.assoc, h, Category.assoc, i, Category.assoc]

private def derivedComparison (D : SmoothAlgebra B ⥤ CochainComplex (ModuleCat.{u+1} B) ℕ)
    (v : ∀ V : Presentation B, (K).obj V ⟶ D.obj V.R)
    (hq : ∀ V, QuasiIso (v V))
    (hn : ∀ {V W : Presentation B} (g : V ⟶ W),
      representedBy.map ((K).map g) ≫ representedBy.map (v W) =
        representedBy.map (v V) ≫ representedBy.map (D.map g.base))
    (hc : G.IsICrystalline) :
    reducedPresentations N k ≅ (P) ⋙ D ⋙ representedBy :=
  NatIso.ofComponents (fun V =>
    have : IsIso (presentationReduction N k V ≫ representedBy.map (v V)) :=
      IsIso.comp_isIso' (presentationReduction_isIso N k V hc)
        ((sw2049_Q_map_isIso _).mpr (hq V))
    @asIso _ _ _ _ _ this) (by
      intro V W g
      exact paste_square (presentationReduction_natural N k g) (hn g))

private theorem ordinary_diagonal (V : Presentation B)
    (v : (K).obj V ⟶ liftedForms.obj V.R.ring)
    (hd : v.f 0 ≫ zeroForms V.R.ring = reducedDiagonal N k V) :
    (cohomologyAt 0).map (presentationReduction N k V ≫ representedBy.map v) ≫
      closedFunctions V.R = diagonalFunctions N k V := by
  have h := zero_square (presentationReduction N k V ≫ representedBy.map v)
    (presentationReduction N k V) (𝟙 (representedBy.obj (liftedForms.obj V.R.ring))) v
    (Category.comp_id _) (reducedDiagonal N k V) (zeroForms V.R.ring) hd
  rw [(cohomologyAt 0).map_id, Category.id_comp] at h
  exact h

private theorem ordinary_mod (hc : G.IsICrystalline) (p : Nat.Primes) (V : Presentation B)
    (v : (K).obj V ⟶ liftedForms.obj V.R.ring)
    (hm : FactorialNerve.Multiplicative v ((presentationProduct N k V).extend q)
      (wedgeProduct V.R.ring).lift)
    (hd : v.f 0 ≫ zeroForms V.R.ring = reducedDiagonal N k V) :
    let a := (liftedBaseChange (residueMap G p)).map
      (presentationReduction N k V ≫ representedBy.map v)
    PreservesCup a (presentationCupMod N k p hc V) (wedgeCupMod N p V.R) ∧
      (cohomologyAt 0).map a ≫ closedFunctionsMod p V.R = diagonalFunctionsMod N k p V := by
  intro a
  let g := residueMap G p
  let w := (extendCochains g).map v
  have he : a ≫ formsReductionMod p V.R = presentationReductionMod N k p V ≫ representedBy.map w := by
    exact (congrArg (· ≫ formsReductionMod p V.R)
      ((liftedBaseChange g).map_comp (presentationReduction N k V) (representedBy.map v))).trans
      ((Category.assoc _ _ _).trans ((congrArg
        ((liftedBaseChange g).map (presentationReduction N k V) ≫ ·)
        (sw2049_reduction_natural g v)).trans (Category.assoc _ _ _).symm))
  constructor
  · exact cup_square a (presentationReductionMod N k p V) (formsReductionMod p V.R)
      (representedBy.map w) he (presentationReductionMod_isIso N k p hc V)
      (formsReductionMod_isIso N p V.R)
      (cup_of_mul (mul_mod (Ideal.span {((p.val : ℕ) : B)}) hm))
  · have hd' : w.f 0 ≫ (ModuleCat.extendScalars g).map (zeroForms V.R.ring) =
        (ModuleCat.extendScalars g).map (reducedDiagonal N k V) :=
      ((ModuleCat.extendScalars g).map_comp (v.f 0) _).symm.trans
        (congrArg (ModuleCat.extendScalars g).map hd)
    exact zero_square a _ _ w he _ _ hd'


private theorem cup_left {S : Type u} [CommRing S]
    {X Y Z : DerivedCategory (ModuleCat.{u+1} S)}
    (a : X ⟶ Y) (ha : IsIso a) (b : Y ⟶ Z) (c : X ⟶ Z) (h : a ≫ b = c)
    (p : CohomologyProduct X) (r : CohomologyProduct Y) (t : CohomologyProduct Z)
    (hp : PreservesCup a p r) (ht : PreservesCup c p t) : PreservesCup b r t := by
  subst c
  intro i j x y
  obtain ⟨x', rfl⟩ := (ModuleCat.epi_iff_surjective ((cohomologyAt i).map a)).mp inferInstance x
  obtain ⟨y', rfl⟩ := (ModuleCat.epi_iff_surjective ((cohomologyAt j).map a)).mp inferInstance y
  rw [← hp i j x' y']
  simpa only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] using ht i j x' y'

private def presentationCrystalline (hc : G.IsICrystalline) :
    reducedPresentations N k ≅ (P) ⋙ crystallineDiagram B :=
  derivedComparison N k (SmoothAlgebra.toAlgebra B ⋙ thickeningAlgebras ⋙ algebraCochains)
    (toCrystalline N k hc) (toCrystalline_quasiIso N k hc) (toCrystalline_natural N k hc) hc

/-- The first assertion of II.2.3.2.1. Naturality of the crystalline
comparison makes the reduced diagram invert every substitution lying
over an isomorphism, whether or not its inverse preserves generators. -/
private theorem unit_isIso (hc : G.IsICrystalline) :
    ∀ V, IsIso ((reducedUnit N k).app V) := by
  apply (sw2069_reducedUnit_isIso_iff N k hc).mpr
  intro V W g hg
  let e := presentationCrystalline N k hc
  have h : IsIso (e.hom.app W) := (e.app W).isIso_hom
  have : IsIso ((reducedPresentations N k).map g ≫ e.hom.app W) := by
    rw [e.hom.naturality]
    exact IsIso.comp_isIso' (e.app V).isIso_hom ((crystallineDiagram B).map_isIso g.base)
  exact IsIso.of_isIso_comp_right _ (e.hom.app W)

/-- Compatibility with the affine cup product follows by passing two choices
of representatives to a common set of generators. -/
private theorem unit_cup (hc : G.IsICrystalline) (V : Presentation (A ⧸ G.I)) :
    PreservesCup ((reducedUnit N k).app V) (presentationCup N k V hc)
      (affineCup N k hc V.R) := by
  let J := sw2049_sets V.R
  let F := sw2049_toPresentation V.R
  have : IsFiltered J := sw2049_setsFiltered V.R
  refine image_leg (D := (reducedAffine N k).obj V.R) (F ⋙ reducedPresentations N k)
    (fun w => (reducedUnit N k).app (F.obj w))
    (fun w => presentationCup N k (F.obj w) hc)
    (fun w => unit_isIso N k hc (F.obj w)) ?_
    (fun _ _ f => presentation_map_cup N k hc (F.map f)) ⟨V.V, V.generates⟩
  intro v w f
  have h := (reducedUnit N k).naturality (F.map f)
  change _ = (reducedUnit N k).app (F.obj v) ≫ (reducedAffine N k).map (𝟙 V.R) at h
  let a : (reducedPresentations N k).obj (F.obj v) ⟶ (reducedAffine N k).obj V.R :=
    (reducedUnit N k).app (F.obj v)
  exact h.trans ((congrArg (a ≫ ·) ((reducedAffine N k).map_id V.R)).trans (Category.comp_id a))

private theorem presentationCrystalline_cup (hc : G.IsICrystalline) (V : Presentation B) :
    PreservesCup ((presentationCrystalline N k hc).hom.app V)
      (presentationCup N k V hc) (crystallineCup V.R) :=
  cup_comp (presentationReduction_cup N k hc V) (cup_of_mul (toCrystalline_mul N k hc V))

/-- The natural multiplicative crystalline comparison of II.2.3.2.1. -/
private theorem affine_crystalline (hc : G.IsICrystalline) :
    ∃ e : reducedAffine N k ≅ crystallineDiagram B,
      (∀ V, (reducedUnit N k).app V ≫ e.hom.app V.R = (presentationCrystalline N k hc).hom.app V) ∧
      ∀ R, PreservesCup (e.hom.app R) (affineCup N k hc R) (crystallineCup R) := by
  have hu := unit_isIso N k hc
  obtain ⟨e, he⟩ := descend_comparison (reducedUnit N k) hu (presentationCrystalline N k hc)
  refine ⟨e, he, ?_⟩
  intro R
  obtain ⟨V, rfl⟩ := Presentation.exists_presentation R
  exact cup_left _ (hu V) _ _ (he V) _ _ _ (unit_cup N k hc V) (presentationCrystalline_cup N k hc V)

end OrdinaryComparison

section FormsOnTheDiagonal

attribute [local instance] ADIV.AllOrders.Presentation.pdLimitAlgebra
open FactorialNerve
variable (V : Presentation (A ⧸ G.I))
local notation "B" => A ⧸ G.I
local notation "F" => ADIV.AllOrders.adams N (V.Variables 0) k (V.kernel 0)
local notation "Pol" => MvPolynomial (V.Variables 0) A
local notation "P" => chart V 0

private theorem aug_reduction (ρ : (P).Reduction N k) (z : F) :
    (1 : ℚ) ⊗ₜ[ℤ] aug V ((P).pdLevels.of (ρ.hom z)) =
      rationalEvaluation V (N.evaluateJet (V.ideal_le_kernel 0) 1 z.val) := by
  let f : F →+* V.R.ring := (aug V).toRingHom.comp ((P).pdLevels.of.comp ρ.hom)
  refine sw341_12_fractionEvaluation_rational N k V f (fun a => ?_) z
  change aug V ((P).pdLevels.of (ρ.hom (algebraMap Pol F a))) = _
  erw [ρ.base]
  let b := MvPolynomial.map (Ideal.Quotient.mk G.I) a
  exact (aug_apply V ((P).pdLevels.of ((P).pdEnvelope.algebraMap.toRingHom b)) b rfl).trans
    ((P).baseEval_map a)

private theorem aug_diagonal (x : ((Presentation.completedAlgebras N k).obj V).obj ⦋0⦌) :
    aug V (coordinates V 0 (specialize N k V ⦋0⦌ x)) = diagonalEvaluation N k V x := by
  let : Algebra.Smooth B V.R.ring := (P).smooth
  let : Module.Flat ℤ B := N.flat
  let : Module.Flat ℤ V.R.ring := Module.Flat.trans ℤ B V.R.ring
  obtain ⟨ρ,hρ⟩ := specialize_first N k V
  obtain ⟨z,hz,he⟩ := hρ x
  have h : aug V (coordinates V 0 (specialize N k V ⦋0⦌ x)) =
      aug V ((P).pdLevels.of (ρ.hom z)) := by
    obtain ⟨w,hw⟩ := represents_exists V ((P).pdLevels.of (ρ.hom z))
    exact (aug_apply V _ w (he.trans hw)).trans (aug_apply V _ w hw).symm
  rw [h]
  apply Module.Flat.tensorProduct_mk_injective ℤ V.R.ring ℚ
  exact (aug_reduction N k V ρ z).trans
    ((exists_diagonalEvaluation N k V).choose_spec.1.2 x z hz).symm

private theorem deRham_diagonal (hc : G.IsICrystalline) :
    (deRham N k hc V).f 0 ≫ zeroForms V.R.ring = reducedDiagonal N k V := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u+1,u,u} (Ideal.Quotient.mk G.I)
  apply (adj.homEquiv ((liftedPresentation N k V).X 0) (liftedRing V.R.ring)).injective
  change _ = adj.homEquiv _ _ ((adj.homEquiv _ _).symm (diagonalCochain N k V))
  rw [Equiv.apply_symm_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (deRham_zero N k hc V x.down).trans (congrArg ULift.up (aug_diagonal N k V x.down.val))

end FormsOnTheDiagonal

/-! ### The comparison

The specialization of normalized cochains factors through the completed
PD nerve (`FactorialNerve.comparison`). The companion modules give two
natural multiplicative quasi-isomorphisms out of these reduced cochains.

* `toCrystalline` evaluates on lifts in strings of thickenings. Bounded
  universal PD thickenings compute the cohomology of the resolution.
* `deRham` differentiates in the final vertex and merges it with the
  preceding one. On normalized cochains this sends cup to wedge.

We descend the first map along the colimit unit and the second along the
first. This identifies their composite on presentations with the explicit
de Rham comparison, including after derived reduction modulo a prime.
-/

open FactorialNerve in
/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167, with the naturality and the products. For an
`I`-crystalline normalized prism there are isomorphisms of functors of the smooth `A₀`-algebra `R`

`C_{H_A}(R) ⊗^L_A A₀ ≅ RΓ((Spec R/A₀)_cris, 𝒪_cris) ≅ Ω^•_{R/A₀}`

such that

1. the maps `C_{H_A,V}(R) ⊗^L_A A₀ → C_{H_A}(R) ⊗^L_A A₀` of (II.2.3.2.1) are isomorphisms; they are
   natural in all substitutions between presentations, being the components of `reducedUnit`;
2. these maps and the two isomorphisms preserve the products on cohomology, where the products are
   the cup products of normalized and of crystalline cochains and the wedge product;
3. on `H⁰` the composite `H⁰(C_{H_A,V}(R) ⊗^L_A A₀) → H⁰(Ω^•_{R/A₀}) ⊆ R` is evaluation on the
   diagonal;
4. for every prime `p` the derived reduction modulo `p` of the composite from `C_{H_A,V}(R)` to
   `Ω^•_{R/A₀}` again preserves products and is evaluation on the diagonal on `H⁰`.

Deviation: in 4 the product of the middle term, crystalline cohomology modulo `p`, is not mentioned:
the rings of the thickenings used in `crystallineDiagram` may have `p`-torsion, so that the derived
reduction of its cochains is not the ordinary one. The assertion is for the composite. -/
theorem fac_classical_natural (hc : G.IsICrystalline) :
    ∃ (e : reducedAffine N k ≅ crystallineDiagram (A ⧸ G.I))
      (d : crystallineDiagram (A ⧸ G.I) ≅ formsDiagram (A ⧸ G.I)),
      (∀ V, IsIso ((reducedUnit N k).app V)) ∧
      (∀ V, PreservesCup ((reducedUnit N k).app V) (presentationCup N k V hc)
        (affineCup N k hc V.R)) ∧
      (∀ R, PreservesCup (e.hom.app R) (affineCup N k hc R) (crystallineCup R)) ∧
      (∀ R, PreservesCup (d.hom.app R) (crystallineCup R) (wedgeCup R)) ∧
      (∀ V, (cohomologyAt 0).map ((reducedUnit N k).app V ≫ (e ≪≫ d).hom.app V.R) ≫
        closedFunctions V.R = diagonalFunctions N k V) ∧
      ∀ (p : Nat.Primes) (V : Presentation (A ⧸ G.I)),
        let a := (liftedBaseChange (residueMap G p)).map
          ((reducedUnit N k).app V ≫ (e ≪≫ d).hom.app V.R)
        PreservesCup a (presentationCupMod N k p hc V) (wedgeCupMod N p V.R) ∧
          (cohomologyAt 0).map a ≫ closedFunctionsMod p V.R = diagonalFunctionsMod N k p V := by
  let c := presentationCrystalline N k hc
  let f : reducedPresentations N k ≅ Presentation.projection (A ⧸ G.I) ⋙ formsDiagram (A ⧸ G.I) :=
    derivedComparison N k (SmoothAlgebra.toAlgebra (A ⧸ G.I) ⋙ liftedForms)
      (deRham N k hc) (deRham_quasiIso N k hc) (deRham_natural N k hc) hc
  have hu := unit_isIso N k hc
  obtain ⟨e, he, hcups⟩ := affine_crystalline N k hc
  obtain ⟨d, h⟩ := descend_comparison c.hom (fun V => (c.app V).isIso_hom) f
  have hf (V : Presentation (A ⧸ G.I)) :
      (reducedUnit N k).app V ≫ (e ≪≫ d).hom.app V.R = f.hom.app V := by
    exact (Category.assoc ((reducedUnit N k).app V) (e.hom.app V.R) (d.hom.app V.R)).symm.trans
      ((congrArg (· ≫ d.hom.app V.R) (he V)).trans (h V))
  refine ⟨e, d, hu, unit_cup N k hc, hcups, ?_, ?_, ?_⟩
  · intro R
    obtain ⟨V, rfl⟩ := Presentation.exists_presentation R
    exact cup_left _ (c.app V).isIso_hom _ _ (h V) _ _ _ (presentationCrystalline_cup N k hc V)
      (cup_comp (presentationReduction_cup N k hc V) (cup_of_mul (deRham_mul N k hc V)))
  · intro V
    rw [hf]
    exact ordinary_diagonal N k V (deRham N k hc V) (deRham_diagonal N k V hc)
  · intro p V
    rw [hf]
    exact ordinary_mod N k hc p V (deRham N k hc V) (deRham_mul N k hc V) (deRham_diagonal N k V hc)

end Masullo.PartII.Chapter2
