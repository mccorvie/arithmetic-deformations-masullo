module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Nakayama
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Diagrams
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Charts
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Affine
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Fubini
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Joint
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Lift
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Marked
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Exchange
import StacksFrontier.Homology.KFlat.Bifunctor

/-!
# Evaluation of the test cochains on the marked charts

Complete, Theorem II.3.7.1.2, pp. 202–204. The string cochains on all tests agree with those on
the free tests, by descent along faithfully flat covers and since every affine test is weakly
covered by the free tests. The free tests compare with the marked charts on each presentation
by the affine theorem. Then the reductions by a regular generator of the ideal and by the prime
follow, for every choice of Adams twist and every joint completion.
-/

public section
noncomputable section

namespace Masullo.ADIV.FibreEval

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2 (Chart exists_chart)
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge)

universe u v

section Reduction

variable {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}

open CochainComplex

private theorem cone_scalar (r : R) (f : K ⟶ L) (w : f ≫ (r • 𝟙 L) = (r • 𝟙 K) ≫ f) :
    mappingCone.map f f (r • 𝟙 K) (r • 𝟙 L) w = r • 𝟙 _ := by
  ext n : 1
  simp [mappingCone.ext_from_iff _ (n+1) n rfl, mappingCone.map,
    Linear.comp_smul, Linear.smul_comp]

private theorem scalarReduction_quasiIso (r : R) (f : K ⟶ L) (h : QuasiIso f) :
    QuasiIso (scalarReduction r f) := by
  have w : f ≫ (r • 𝟙 L) = (r • 𝟙 K) ≫ f := by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  have hc := (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone f).mp h
  have hr : QuasiIso (r • 𝟙 (mappingCone f)) := ⟨fun n => by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hc n)).isIso
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hc n)) _⟩
  have ha := (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).mp hr
  rw [← cone_scalar r f w] at ha
  exact (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone (scalarReduction r f)).mpr
    fun n => (ha n).of_iso (FiniteFixed.exchangeIso f f _ _ w)

/-- A quasi-isomorphism induces one from the derived reduction of its source to the ordinary
quotient of its target by a scalar regular on the target. -/
theorem quotientEvaluation_quasiIso (r : R) (f : K ⟶ L) (h : QuasiIso f)
    (hr : ∀ n, IsSMulRegular (L.X n) r) : QuasiIso (quotientEvaluation r f) := by
  have : Mono (r • 𝟙 L) := HomologicalComplex.mono_of_mono_f _ fun n =>
    (ModuleCat.mono_iff_injective _).mpr (hr n)
  let S := ShortComplex.mk _ _ (cokernel.condition (r • 𝟙 L))
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have h₁ := mappingCone.quasiIso_descShortComplex hs
  have h₂ := scalarReduction_quasiIso r f h
  exact quasiIso_comp (scalarReduction r f) (mappingCone.descShortComplex S)

private theorem cokernel_regular (L : CochainComplex (ModuleCat.{v} R) ℤ) (r s : R) (n : ℤ)
    (h : ∀ y z : L.X n, s • y = r • z → ∃ w, y = r • w) :
    IsSMulRegular ((cokernel (r • 𝟙 L)).X n) s := by
  let g := (r • 𝟙 L).f n
  let e := (PreservesCokernel.iso (HomologicalComplex.eval (ModuleCat.{v} R) (.up ℤ) n)
    (r • 𝟙 L) ≪≫ ModuleCat.cokernelIsoRangeQuotient g).toLinearEquiv
  refine (e.isSMulRegular_congr s).mpr ?_
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem (LinearMap.range g.hom) s).mpr
  rintro y ⟨z, hz⟩
  obtain ⟨w, hw⟩ := h y z hz.symm
  exact ⟨w, hw.symm⟩

private theorem regular_extend (K : CochainComplex (ModuleCat.{v} R) ℕ)
    (r : R) (hK : ∀ n, IsSMulRegular (K.X n) r) (j : ℤ) :
    IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X j) r := by
  let e := ComplexShape.embeddingUpNat
  by_cases hj : ∃ n, e.f n = j
  · obtain ⟨n, hn⟩ := hj
    let t := (K.extendXIso e hn).toLinearEquiv
    exact fun x y eq => t.injective (hK n ((map_smul t r x).symm.trans
      ((congrArg t eq).trans (map_smul t r y))))
  · have : Subsingleton ((K.extend e).X j) := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X e j (fun n eq => hj ⟨n, eq⟩))
    exact fun _ _ _ => Subsingleton.elim ..

private theorem pair_extend (K : CochainComplex (ModuleCat.{v} R) ℕ) (r s : R)
    (hK : ∀ (n) (y z : K.X n), s • y = r • z → ∃ w, y = r • w) (j : ℤ)
    (y z : (K.extend ComplexShape.embeddingUpNat).X j) (h : s • y = r • z) :
    ∃ w, y = r • w := by
  let e := ComplexShape.embeddingUpNat
  by_cases hj : ∃ n, e.f n = j
  · obtain ⟨n, hn⟩ := hj
    let t := (K.extendXIso e hn).toLinearEquiv
    obtain ⟨w, hw⟩ := hK n (t y) (t z) ((map_smul t s y).symm.trans
      ((congrArg t h).trans (map_smul t r z)))
    exact ⟨t.symm w, t.injective (by rw [map_smul, t.apply_symm_apply, hw])⟩
  · have : Subsingleton ((K.extend e).X j) := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X e j (fun n eq => hj ⟨n, eq⟩))
    exact ⟨0, Subsingleton.elim ..⟩

end Reduction

section Evaluation

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)

section Bridge

local notation "L" => jointOfBridge N
local notation "Q" => JointCompletion.normalization L
local notation "𝔹" => CompletedBase (JointCompletion.prism L) p
local notation "E" => PrismTest.rings (JointCompletion.structureMap L f) Q p
local notation "𝒱" => PrismTest.rings (JointCompletion.structureMap L f) Q p ⋙ modules 𝔹 ⋙ raiseModules 𝔹

/-- String cochains on all tests agree with those on the free tests. -/
private theorem free_quasiIso (F : FreeTests f ((L).structureMap f) Q p) :
    QuasiIso (Masullo.ADIV.FibreEval.pullComplex (B := ULift.{u+1} 𝔹) F.functor
      (𝟙 (F.functor ⋙ 𝒱))) := by
  choose c hc using fun (t t' : PrismTest ((L).structureMap f) Q p) (g : t ⟶ t')
    (hg : flatCover ((L).structureMap f) Q p g) => exists_fibrePowers g hg
  refine pull_quasiIso flatCover_isCovering (fun {t t'} g hg => c t t' g hg) F.functor (𝒱)
    (fun {t t'} g hg => hc t t' g hg (ULift.{u+1} 𝔹) (𝒱) (fun S => AddEquiv.ulift)
      fun _ _ => rfl) fun t => ?_
  obtain ⟨t', g, U, hg, ⟨e⟩⟩ := exists_affine_cover t
  obtain ⟨C, rfl⟩ := exists_chart (f := f) U
  exact ⟨t', g, hg, F.contracts e⟩

private theorem string_bijective (n : ℕ) :
    Function.Bijective fun σ : Fin (n+1) ⥤ Charts f × SimplexCategory =>
      σ ⋙ (Charts.forget f).prod (𝟭 SimplexCategory) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun σ => { obj := fun i => (Charts.up (σ.obj i).1, (σ.obj i).2)
                map := fun φ => (Charts.homUp (σ.map φ).1, (σ.map φ).2)
                map_id := fun i => Prod.ext (Charts.hom_ext ((Prod.ext_iff.mp (σ.map_id i)).1))
                  ((Prod.ext_iff.mp (σ.map_id i)).2)
                map_comp := fun φ ψ => Prod.ext
                  (Charts.hom_ext ((Prod.ext_iff.mp (σ.map_comp φ ψ)).1))
                  ((Prod.ext_iff.mp (σ.map_comp φ ψ)).2) },
      fun _ => rfl, fun _ => rfl⟩

private theorem bridge_evaluation (M : MarkedCharts f N k p L) :
    QuasiIso ((testCochains 𝔹).map (evaluateStrings (E) M.test)) := by
  obtain ⟨F, τ, hτ⟩ := exists_free_comparison f N k p M
  let Φ := (Charts.forget f).prod (𝟭 SimplexCategory)
  refine evaluateStrings_quasiIso (E) M.test Φ (string_bijective f) ?_
  have h₁ := free_quasiIso f N p F
  have h₂ : QuasiIso (Masullo.Roos.complexFunctor.map (Functor.whiskerRight τ (𝒱))) :=
    quasiIso_product _ fun v => raiseModules_quasiIso _ (hτ v)
  obtain ⟨h⟩ := pullComplex_homotopy (𝒱) τ
  have hc : pullComplex F.functor (Functor.whiskerRight τ (𝒱)) =
      pullComplex F.functor (𝟙 (F.functor ⋙ 𝒱)) ≫
        Masullo.Roos.complexFunctor.map (Functor.whiskerRight τ (𝒱)) := by
    ext n : 1
    rfl
  have h₃ : QuasiIso (pullComplex F.functor (Functor.whiskerRight τ (𝒱))) := by
    rw [hc]
    exact quasiIso_comp _ _
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).mpr ?_⟩
  rw [← h.homologyMap_eq n]
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp (h₃.quasiIsoAt n)

end Bridge

variable (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "D" => PrismTest.rings (JointCompletion.structureMap J f) J.normalization p
local notation "ℭ" => Chart f
local notation "P(" i ")" => MvPolynomial
  (Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))) A
local notation "c" => RingHom.comp (toCompletedBase J.prism p) (algebraMap A Â)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Evaluation of the string cochains of all tests on
any diagram of marked charts is a quasi-isomorphism, for every choice of Adams twist and every
joint completion. -/
theorem marked_evaluation_quasiIso (M : MarkedCharts f N k p J) :
    QuasiIso ((testCochains B).map (evaluateStrings (D) M.test)) := by
  obtain rfl := joint_unique J
  exact bridge_evaluation f N k p M

variable (M : MarkedCharts f N k p J)

private theorem regular_marked (x : A) (hx : IsLeftRegular x) (i : ℭ × SimplexCategory) :
    IsSMulRegular ((M.test.obj i).ring) ((c) x) := by
  let e := M.ring i
  have he : e.symm (algebraMap B (M.test.obj i).ring ((c) x)) = _ :=
    (congrArg e.symm ((M.base i x).symm.trans
      (M.poly_eq i (algebraMap A P(i) x)))).trans (e.symm_apply_apply _)
  intro y z h
  change (c) x • y = (c) x • z at h
  rw [Algebra.smul_def, Algebra.smul_def] at h
  have h' := congrArg e.symm h
  rw [map_mul, map_mul, he] at h'
  exact e.symm.injective (jointAdams_regular_base f N k p i x hx h')

private theorem pair_marked (x : A) (hx : IsLeftRegular x)
    (hI : G.I = Ideal.span {x}) (i : ℭ × SimplexCategory)
    (y z : (M.test.obj i).ring) (h : (p.val : B) • y = (c) x • z) :
    ∃ w, y = (c) x • w := by
  let e := M.ring i
  have he : e.symm (algebraMap B (M.test.obj i).ring ((c) x)) = _ :=
    (congrArg e.symm ((M.base i x).symm.trans
      (M.poly_eq i (algebraMap A P(i) x)))).trans (e.symm_apply_apply _)
  rw [Algebra.smul_def, Algebra.smul_def] at h
  have h' := congrArg e.symm h
  rw [map_mul, map_mul, map_natCast, map_natCast, he] at h'
  obtain ⟨w, hw⟩ := jointAdams_pair f N k p i x hx hI (e.symm y) (e.symm z) h'
  refine ⟨e w, e.symm.injective ?_⟩
  rw [Algebra.smul_def, map_mul, he, e.symm_apply_apply]
  exact hw

private theorem regular_cochains (x : A) (hx : IsLeftRegular x) (n : ℤ) :
    IsSMulRegular (((testCochains B).obj (replacement (M.test ⋙ D))).X n) ((c) x) := by
  refine regular_extend (AlgebraicTopology.AlternatingCofaceMapComplex.obj
    (replacement (M.test ⋙ D) ⋙ (forget₂ (CommAlgCat B) (AlgCat B) ⋙
      forget₂ (AlgCat B) (ModuleCat B)))) _ (fun a y z h => ?_) n
  exact funext fun s => regular_marked f N k p J M x hx (s.obj (Fin.last a)) (congrFun h s)

private theorem pair_cochains (x : A) (hx : IsLeftRegular x) (hI : G.I = Ideal.span {x}) (n : ℤ)
    (y z : ((testCochains B).obj (replacement (M.test ⋙ D))).X n)
    (h : (p.val : B) • y = (c) x • z) : ∃ w, y = (c) x • w := by
  refine pair_extend (AlgebraicTopology.AlternatingCofaceMapComplex.obj
    (replacement (M.test ⋙ D) ⋙ (forget₂ (CommAlgCat B) (AlgCat B) ⋙
      forget₂ (AlgCat B) (ModuleCat B)))) _ _ (fun a y z h => ?_) n y z h
  choose w hw using fun s : Fin (a + 1) ⥤ ℭ × SimplexCategory =>
    pair_marked f N k p J M x hx hI (s.obj (Fin.last a)) (y s) (z s) (congrFun h s)
  exact ⟨w, funext hw⟩

include N in
omit [Smooth f] in
private theorem regular_prime : IsLeftRegular (p.val : A) := by
  have := N.torsionFree
  rw [isLeftRegular_iff_right_eq_zero_of_mul]
  intro y hy
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (Int.natCast_ne_zero.mpr p.property.ne_zero)).mp
    (by simpa only [zsmul_eq_mul, Int.cast_natCast] using hy)

/-- Paper: Complete Theorem II.3.7.1.2, pp. 203–204. Evaluation from the derived closed fibre of
the full test cochains to the ordinary closed fibre of the marked cochains is a
quasi-isomorphism. Reduce by a regular generator of `I` when present, then by `p`. The diagram of
marked charts, the choice of Adams twist and the joint completion are arbitrary. -/
theorem marked_fibre_evaluation (M : MarkedCharts f N k p J) :
    (G.I = ⊥ → QuasiIso (quotientEvaluation (p.val : B)
      ((testCochains B).map (evaluateStrings (D) M.test)))) ∧
    ∀ x : A, IsLeftRegular x → G.I = Ideal.span {x} →
      QuasiIso (quotientEvaluation (p.val : B) (quotientEvaluation ((c) x)
        ((testCochains B).map (evaluateStrings (D) M.test)))) := by
  have ht := marked_evaluation_quasiIso f N k p J M
  refine ⟨fun _ => quotientEvaluation_quasiIso _ _ ht fun n => ?_, fun x hx hI =>
    quotientEvaluation_quasiIso _ _
      (quotientEvaluation_quasiIso _ _ ht (regular_cochains f N k p J M x hx)) fun n =>
        cokernel_regular _ _ _ n (pair_cochains f N k p J M x hx hI n)⟩
  have h := regular_cochains f N k p J M _ (regular_prime N p) n
  rwa [map_natCast] at h

end Evaluation

end Masullo.ADIV.FibreEval
