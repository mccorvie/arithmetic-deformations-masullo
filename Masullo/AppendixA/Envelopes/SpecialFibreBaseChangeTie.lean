module

public import Masullo.AppendixA.CoordinateChange.AffineChartFunctor
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Smooth.Flat

/-! Complete, Appendix A, Lemma A.2.2.5. Compare reduction over the polynomial base
with reduction over the completed base by tracking the completion unit on forms. -/

public section
noncomputable section

namespace Masullo.ADI

open CategoryTheory CochainComplex HomologicalComplex
open Masullo.ADII (h completedBaseAug)
open Masullo.ADII.ToricPresentation (hCompletion)
open scoped Classical Pointwise TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "ε" => Polynomial.evalRingHom (1 : ℤ)
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj ε)
local notation "ηh" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj completedBaseAug)
local notation "E" => ModuleCat.extendScalars ε
local notation "Eh" => ModuleCat.extendScalars completedBaseAug
local notation "H" => Functor.mapHomologicalComplex hCompletion (ComplexShape.up ℕ)
local notation "D" => DerivedExtensionScalars.totalDerivedExtensionScalars ε
local notation "Dh" => DerivedExtensionScalars.totalDerivedExtensionScalars completedBaseAug
local notation "emb" => ComplexShape.embeddingUpNat

namespace AffineChart

section Reduction

/-- The adjunction unit for a principal quotient presents the reduction modulo its generator. -/
private theorem sfbt343_unit {R : Type} [CommRing R] (f : R →+* ℤ) (t : R)
    (hk : RingHom.ker f = Ideal.span {t}) (M : ModuleCat.{0} R) :
    let j := (ModuleCat.extendRestrictScalarsAdj f).unit.app M
    Function.Surjective j ∧ ∀ x, j x = 0 ↔ ∃ y : M, t • y = x := by
  intro j
  let := f.toAlgebra
  let a : R →ₐ[R] ℤ := Algebra.ofId R ℤ
  have hs : Function.Surjective a := fun z ↦ ⟨z, map_intCast a z⟩
  let b := (Ideal.quotientKerAlgEquivOfSurjective hs).symm
  let e := (b.toLinearEquiv.rTensor M).trans
    (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker a))
  have he (x : M) : e (j x) = Submodule.Quotient.mk x := by
    change TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker a)
      ((b.toLinearEquiv.rTensor M) ((1 : ℤ) ⊗ₜ[R] x)) = _
    rw [LinearEquiv.rTensor_tmul, show b.toLinearEquiv (1 : ℤ) = 1 from map_one b,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  constructor
  · intro z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e z)
    exact ⟨x, e.injective ((he x).trans hx)⟩
  · intro x
    have hk' : RingHom.ker a = Ideal.span {t} := hk
    refine (e.map_eq_zero_iff (x := j x)).symm.trans ?_
    rw [he, Submodule.Quotient.mk_eq_zero, hk',
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and]

private theorem sfbt343_ker : RingHom.ker ε = Ih := by
  ext p
  erw [RingHom.mem_ker, Ideal.mem_span_singleton]
  exact Polynomial.dvd_iff_isRoot.symm

private theorem sfbt343_ker_hat :
    RingHom.ker completedBaseAug = Ideal.span {algebraMap S Sh h} := by
  let L := Ideal.Quotient.lift Ih ε (fun p hp ↦ RingHom.mem_ker.mp (sfbt343_ker.symm ▸ hp))
  have hL : Function.Injective L := by
    apply (RingHom.injective_iff_ker_eq_bot L).2
    ext u
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [RingHom.mem_ker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact (RingHom.mem_ker (f := ε)).symm.trans (Iff.of_eq
      (congrArg (fun J : Ideal S ↦ p ∈ J) sfbt343_ker))
  erw [show completedBaseAug = L.comp (AdicCompletion.evalOneₐ Ih).toRingHom from rfl,
    RingHom.ker_comp_of_injective _ hL,
    AdicCompletion.ker_evalOneₐ_eq_map Ih (Submodule.fg_span_singleton h),
    Ideal.map_span, Set.image_singleton]

/-- Reduction of the completion still presents the quotient of the original module by h. -/
private theorem sfbt343_hat_unit (M : ModuleCat.{0} S) :
    let j := ((ηh).app (hCompletion.obj M)).hom.toAddMonoidHom.comp
      (AdicCompletion.of Ih M).toAddMonoidHom
    Function.Surjective j ∧ ∀ x, j x = 0 ↔ ∃ y : M, h • y = x := by
  intro j
  obtain ⟨hs, hk⟩ := sfbt343_unit completedBaseAug _ sfbt343_ker_hat (hCompletion.obj M)
  have hzero (z : AdicCompletion Ih M) :
      (ηh).app (hCompletion.obj M) z = 0 ↔ AdicCompletion.eval Ih M 1 z = 0 := by
    refine (hk z).trans ?_
    erw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval
      (Submodule.fg_span_singleton h), pow_one, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and]
    exact exists_congr fun w ↦
      (congrArg (· = z) (algebraMap_smul Sh h (show AdicCompletion Ih M from w))).to_iff
  constructor
  · intro y
    obtain ⟨z, rfl⟩ := hs y
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (z.val 1)
    exact ⟨x, sub_eq_zero.mp ((map_sub ((ηh).app (hCompletion.obj M)).hom _ _).symm.trans
      ((hzero _).mpr (sub_eq_zero.mpr hx)))⟩
  · intro x
    refine (hzero (AdicCompletion.of Ih M x)).trans ?_
    erw [AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, pow_one,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and]


private theorem sfbt343_term (M : ModuleCat.{0} S) :
    ∃ e : (E).obj M ≅ (Eh).obj (hCompletion.obj M),
      ∀ x, e.hom ((η).app M x) = (ηh).app (hCompletion.obj M) (AdicCompletion.of Ih M x) := by
  let j := ((η).app M).hom.toAddMonoidHom
  let k := ((ηh).app (hCompletion.obj M)).hom.toAddMonoidHom.comp
    (AdicCompletion.of Ih M).toAddMonoidHom
  obtain ⟨hj, hj0⟩ := sfbt343_unit ε h sfbt343_ker M
  obtain ⟨hk, hk0⟩ := sfbt343_hat_unit M
  have he (x : M) : j x = 0 ↔ k x = 0 := (hj0 x).trans (hk0 x).symm
  let f := j.liftOfSurjective hj ⟨k, fun {x} ↦ (he x).mp⟩
  have hf (x : M) : f (j x) = k x := j.liftOfRightInverse_comp_apply _ _ _ x
  have hi : Function.Injective f := (injective_iff_map_eq_zero _).mpr fun y hy ↦ by
    obtain ⟨x, rfl⟩ := hj y
    exact (he x).mpr ((hf x).symm.trans hy)
  have hs : Function.Surjective f := fun z ↦ by
    obtain ⟨x, rfl⟩ := hk z
    exact ⟨j x, hf x⟩
  exact ⟨(AddEquiv.ofBijective f ⟨hi, hs⟩).toIntLinearEquiv.toModuleIso, hf⟩

/-- The cochain isomorphism is induced by the completion unit, before any comparison
with differential forms. -/
private theorem sfbt343_cochain (K : CochainComplex (ModuleCat.{0} S) ℕ) :
    ∃ e : ((E).mapHomologicalComplex (.up ℕ)).obj K ≅
        ((Eh).mapHomologicalComplex (.up ℕ)).obj ((H).obj K),
      ∀ r x, e.hom.f r ((η).app (K.X r) x) =
        (ηh).app (hCompletion.obj (K.X r)) (AdicCompletion.of Ih (K.X r) x) := by
  choose e he using fun r ↦ sfbt343_term (K.X r)
  refine ⟨HomologicalComplex.Hom.isoOfComponents e ?_, he⟩
  intro i j _
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (sfbt343_unit ε h sfbt343_ker (K.X i)).1 z
  have h₁ := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    ((η).naturality (K.d i j))) x
  have h₂ := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    ((ηh).naturality (hCompletion.map (K.d i j)))) (AdicCompletion.of Ih (K.X i) x)
  change (Eh).map (hCompletion.map (K.d i j)) ((e i).hom _) = _
  rw [he]
  exact h₂.symm.trans ((he j _).symm.trans (congrArg (e j).hom h₁))

end Reduction

section Comparisons

/-- The completed reduction is already invertible on cochains. This lets us recover
invertibility of the completed derived comparison from `specialFibre_isIso`. -/
private theorem sfbt343_reduction (X : AffineChart) : IsIso X.specialReduction := by
  let K := X.chart.complex
  have hi (r : ℕ) : IsIso (X.specialReduction.f r) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    obtain ⟨p, hs, hk, hp, -⟩ := X.chart.special_fibre_termwise
    let j := ((ηh).app (hCompletion.obj (K.X r))).hom.toAddMonoidHom.comp
      (AdicCompletion.of Ih (K.X r)).toAddMonoidHom
    let a := (X.specialReduction.f r).hom.toAddMonoidHom.comp j
    have ha (x : K.X r) : a x = p r x := by
      rw [← Finset.univ_sum_single
        (show (Fin r ↪o Fin X.dim) → AdicCompletion (hIdeal X.ring) X.ring from x)]
      refine (map_sum a _ _).trans ((Finset.sum_congr rfl fun J _ ↦ ?_).trans
        (map_sum (p r) _ _).symm)
      have hJ (b : AdicCompletion (hIdeal X.ring) X.ring) :
          (Pi.single J b : (Fin r ↪o Fin X.dim) → _) = fun I ↦ if I = J then b else 0 := by
        funext I
        by_cases hI : I = J <;> simp [hI]
      rw [hJ]
      exact (specialReduction_apply X r J _).trans (hp r J _).symm
    obtain ⟨hj, hj0⟩ := sfbt343_hat_unit (K.X r)
    constructor
    · refine (injective_iff_map_eq_zero (X.specialReduction.f r).hom).mpr fun z hz ↦ ?_
      obtain ⟨x, rfl⟩ := hj z
      obtain ⟨y, hy⟩ := (hk r x).mp ((ha x).symm.trans hz)
      refine (hj0 x).mpr ⟨y, Eq.trans ?_ hy.symm⟩
      funext i
      exact Algebra.smul_def h (y i)
    · intro z
      obtain ⟨x, hx⟩ := hs r z
      exact ⟨j x, (ha x).trans hx⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The S-complex is bounded above by the chart dimension and has flat terms. -/
private theorem sfbt343_comparison (X : AffineChart) :
    IsIso ((D).comparison.app (X.chart.complex.extend emb)) := by
  let K := X.chart.complex
  let B := AdicCompletion (hIdeal X.ring) X.ring
  have := X.chart.smooth
  have : IsNoetherianRing X.ring := Algebra.FiniteType.isNoetherianRing S X.ring
  have : Module.Flat S B := Module.Flat.trans S X.ring B
  have : CochainComplex.IsStrictlyLE (K.extend emb) (X.dim : ℤ) := by
    apply (CochainComplex.isStrictlyLE_iff _ _).mpr
    intro i hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    have : IsEmpty (Fin n ↪o Fin X.dim) := ⟨fun J ↦ by
      have hle := Fintype.card_le_of_injective J J.injective
      simp only [Fintype.card_fin] at hle
      omega⟩
    exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of S ((Fin n ↪o Fin X.dim) → B))).of_iso
      (K.extendXIso emb rfl)
  have (i : ℤ) : Module.Flat S ((K.extend emb).X i) := by
    by_cases hi : 0 ≤ i
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have : Module.Flat S (K.X n) := by
        change Module.Flat S ((Fin n ↪o Fin X.dim) → B)
        exact Module.Flat.trans S B _
      exact Module.Flat.of_linearEquiv (K.extendXIso emb (i := n) rfl).toLinearEquiv
    · have := ModuleCat.isZero_iff_subsingleton.mp (K.isZero_extend_X
        emb i (fun n hn ↦ hi (hn ▸ Int.natCast_nonneg n)))
      infer_instance
  exact (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} ε).comparison_isIso_of_kFlat
    _ (KFlat.kFlat_of_flat (K.extend emb) X.dim)

end Comparisons

section Derived

/-- Transfer a termwise comparison across the two derived-to-termwise maps. -/
private theorem sfbt343_square {C : Type*} [Category* C] {A B U V W : C}
    (a : A ⟶ U) (b : B ⟶ V) (e : U ⟶ V) (p : V ⟶ W) (g : B ⟶ W)
    (ha : IsIso a) (he : IsIso e) (hp : IsIso p) (hg : IsIso g) (eq : g = b ≫ p) :
    ∃ i : A ≅ B, i.hom ≫ b = a ≫ e ∧ i.hom ≫ g = a ≫ e ≫ p := by
  have : IsIso (b ≫ p) := eq ▸ hg
  have : IsIso b := IsIso.of_isIso_comp_right b p
  let i := asIso (a ≫ e) ≪≫ (asIso b).symm
  have hi : i.hom ≫ b = a ≫ e := by
    change ((a ≫ e) ≫ inv b) ≫ b = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact ⟨i, hi, by rw [eq, ← Category.assoc, hi, Category.assoc]⟩

end Derived

/-- Paper: Complete Lemma A.2.2.5, p. 460. The completion unit identifies reduction
over S with reduction over Ŝ. The derived isomorphism commutes with the two comparison
maps to termwise reduction and carries the special-fibre arrow to the one over S. -/
theorem specialFibre_baseChange (X : AffineChart) :
    let K := X.chart.complex
    let C := (H).obj K
    let a := (D).comparison.app (K.extend emb) ≫
      DerivedCategory.Q.map (mapHomologicalComplexExtendIso (E) K emb).inv
    let b := (Dh).comparison.app (C.extend emb) ≫
      DerivedCategory.Q.map (mapHomologicalComplexExtendIso (Eh) C emb).inv
    ∃ (e : ((E).mapHomologicalComplex (.up ℕ)).obj K ≅
          ((Eh).mapHomologicalComplex (.up ℕ)).obj C)
      (i : (D).functor.obj (DerivedCategory.Q.obj (K.extend emb)) ≅
          (Dh).functor.obj X.object),
      (∀ r x, e.hom.f r ((η).app (K.X r) x) =
        (ηh).app (hCompletion.obj (K.X r)) (AdicCompletion.of Ih (K.X r) x)) ∧
      i.hom ≫ b = a ≫ DerivedCategory.Q.map (extendMap e.hom emb) ∧
      i.hom ≫ X.specialFibre =
        a ≫ DerivedCategory.Q.map (extendMap (e.hom ≫ X.specialReduction) emb) := by
  intro K C a b
  obtain ⟨e, he⟩ := sfbt343_cochain K
  have ha : IsIso a := IsIso.comp_isIso' (sfbt343_comparison X)
    (DerivedCategory.Q.map_isIso (mapHomologicalComplexExtendIso (E) K emb).inv)
  have he' : IsIso (extendMap e.hom emb) :=
    inferInstanceAs (IsIso (((emb).extendFunctor _).map e.hom))
  have hp := sfbt343_reduction X
  have hp' : IsIso (extendMap X.specialReduction emb) :=
    inferInstanceAs (IsIso (((emb).extendFunctor _).map X.specialReduction))
  have eq : X.specialFibre = b ≫ DerivedCategory.Q.map (extendMap X.specialReduction emb) := by
    erw [specialFibre_def, Functor.map_comp, ← Category.assoc]
  obtain ⟨i, hi, hg⟩ := sfbt343_square a b (DerivedCategory.Q.map (extendMap e.hom emb))
    (DerivedCategory.Q.map (extendMap X.specialReduction emb)) X.specialFibre
    ha (by infer_instance) (by infer_instance) X.specialFibre_isIso eq
  refine ⟨e, i, he, hi, ?_⟩
  rw [extendMap_comp, Functor.map_comp]
  exact hg

/-- The comparison applies in particular to a chart with nonidentity scaling and
nonzero Jackson differential. -/
theorem specialFibre_baseChange_witness :
    ∃ X : AffineChart, ∃ j : Fin X.dim, X.chart.scaling j (X.chart.coord j) ≠ X.chart.coord j ∧
      X.chart.complex.d 0 1 ≠ 0 ∧
      Nonempty ((D).functor.obj (DerivedCategory.Q.obj (X.chart.complex.extend emb)) ≅
        (Dh).functor.obj X.object) := by
  obtain ⟨g, -, -, hs, -, -, -, hd⟩ := line_chart_witness
  let X : AffineChart := ⟨CommAlgCat.of S (MvPolynomial (Fin 1) S), 1, g⟩
  obtain ⟨_, i, _⟩ := X.specialFibre_baseChange
  exact ⟨X, (0 : Fin 1), hs, hd, ⟨i⟩⟩

end AffineChart

/-- Paper: Complete Lemma A.2.2.5, p. 460. For the Jackson complex itself, derived
extension along S → ℤ at q = 1 followed by reduction of the coordinate forms
`1 ⊗ b·dt_J ↦ b̄·dt̄_J` gives an isomorphism to the de Rham complex of B/hB over ℤ. -/
theorem Chart.specialFibre_overS_isIso {B : Type} [CommRing B] [Algebra S B] {d : ℕ}
    (g : Chart S B d) :
    let K := g.complex
    let T := B ⧸ hIdeal B
    ∃ p : ((E).mapHomologicalComplex (.up ℕ)).obj K ⟶ KaehlerDifferential.deRhamComplex ℤ T,
      (∀ r (J : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal B) B),
        p.f r ((η).app (K.X r) (fun I ↦ if I = J then b else 0)) =
          AdicCompletion.evalOneₐ (hIdeal B) b • exteriorPower.ιMulti T r fun j ↦
            KaehlerDifferential.D ℤ T (Ideal.Quotient.mk _ (g.map (MvPolynomial.X (J j))))) ∧
      IsIso ((D).comparison.app (K.extend emb) ≫ DerivedCategory.Q.map
        ((mapHomologicalComplexExtendIso (E) K emb).inv ≫ extendMap p emb) :
          (D).functor.obj (DerivedCategory.Q.obj (K.extend emb)) ⟶
            DerivedCategory.Q.obj ((KaehlerDifferential.deRhamComplex ℤ T).extend emb)) := by
  intro K T
  let X : AffineChart := ⟨CommAlgCat.of S B, d, g⟩
  obtain ⟨e, i, he, -, hi⟩ := X.specialFibre_baseChange
  refine ⟨e.hom ≫ X.specialReduction, fun r J b ↦ ?_, ?_⟩
  · erw [HomologicalComplex.comp_f, ModuleCat.comp_apply, he]
    exact X.specialReduction_apply r J b
  · erw [Functor.map_comp, ← Category.assoc, ← hi]
    exact IsIso.comp_isIso' (Iso.isIso_hom i) X.specialFibre_isIso

end Masullo.ADI
