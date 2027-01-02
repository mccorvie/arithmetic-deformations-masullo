module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift_Algebra
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift_Chart
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.OpenMap
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Sheafy
import TauCeti.RingTheory.Huber.TensorProduct.Finite.Etale
import TauCeti.RingTheory.Huber.ModuleTopology.EtaleCancellation
import TauCeti.RingTheory.Huber.ModuleTopology.FiniteEtale
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support
import Mathlib.RingTheory.Ideal.IdempotentFG
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StablySheafy
import TauCeti.RingTheory.Huber.LocalizationTopology.FiniteType
import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Approximation of integral functions on étale spaces

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. Let `W` be étale over a locally
noetherian analytic space `X` in which the prime `p` is invertible.

* `exists_strong_chart`: the chart of `W` at a point, with strongly noetherian rings.
* `exists_model`: an integral function `f` on `W` is, near a given point, congruent modulo `p` to the pullback
  of a function `β` on a space `B` which is finite étale over an open affinoid subspace `L` of `X`. One can
  choose `β` such that `α β ^ k - γ` is a unit on all of `B`, where `α`, `γ` are given functions on `X` and `α` is
  a unit.

The second point gives the finite étale coverings defined by roots of `β` over all of `B`, so that they are
finite étale over an open subspace of `X` and belong to the étale site of `X`. No statement on the
composition of arbitrary étale maps is used.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.ValuationSpectrum
open TauCeti.PreAdicSpace (IsOpenImmersion)
open Masullo.Foundations.PrismaticSite.ProEtale Masullo.Foundations.PrismaticSite.AnalyticSite
open AnalyticCoker
open Masullo.Foundations.PrismaticSite.AOmega (adicPlus)
variable {X : AdicSpace.{0}}

theorem finiteChart_strong {A B : TateChart.{0}} {f : B.space ⟶ A.space} (hf : FiniteChart f)
    [IsStronglyNoetherian A.R] : IsStronglyNoetherian B.R :=
  (Pair.Hom.IsFiniteEtale.isFinite
      hf).isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian

theorem chart_noetherian (A : TateChart.{0}) [IsStronglyNoetherian A.R] :
    A.space.IsLocallyNoetherianAnalytic :=
  AdicSpace.IsLocallyNoetherianAnalytic.of_iso
    (AdicSpace.ofPairIsoOfPresentation A.pair A.sheaf A.sheaf.exists_compatible_isSheaf.choose
      A.sheaf.exists_compatible_isSheaf.choose_spec.1)
    (.spa _ _ A.pair.isRingOfIntegralElements.isPowerBounded_of_mem _)

/-- A strongly noetherian affinoid neighbourhood in a locally noetherian analytic space. -/
private theorem neighborhood (hX : X.IsLocallyNoetherianAnalytic) (x : X.obj) :
    ∃ (A : TateChart.{0}) (i : A.space ⟶ X), IsStronglyNoetherian A.R ∧ IsOpenImmersion i.hom ∧
      x ∈ Set.range i.hom.base := by
  obtain ⟨W, hW, hxW, _⟩ := Opens.isBasis_iff_nbhd.mp
    hX.isBasis_stronglyNoetherianAffinoidOpens (U := ⊤) (Opens.mem_top x)
  obtain ⟨R, _, _, _, _, _, _, _, _, T, P, hP, ⟨e⟩⟩ :=
    (PreAdicSpace.isStronglyNoetherianAffinoid_iff _).mp ((PreAdicSpace.mem_propOpens_iff _).mp hW)
  have hR : IsStablySheafyRing.{0,0} R := isStablySheafyRing_of_isStronglyNoetherian
  have hT := hR.isSheafyRing.isSheafyForEveryPresentation T.isRingOfIntegralElements
  let A : TateChart.{0} := { R := R, pair := T, sheaf := hT }
  let E : A.space ≅ X.restrict W := (ofPairIsoOfPresentation T hT P hP) ≪≫
    ObjectProperty.isoMk PreAdicSpace.isAdic e.symm
  refine ⟨A, E.hom ≫ X.ofRestrict W, inferInstanceAs (IsStronglyNoetherian R), inferInstance,
    E.inv.hom.base ⟨x, hxW⟩, ?_⟩
  refine Eq.trans (congrArg (fun k : X.restrict W ⟶ X ↦ k.hom.base ⟨x, hxW⟩)
    (E.inv_hom_id_assoc (X.ofRestrict W))) (ofRestrict_base_apply X W _)

/-- Paper: Sch1 §3. The chart of an étale space at a point. A neighbourhood of the point is a rational
subspace of a space which is finite étale over an open affinoid subspace of the base. All the rings are
strongly noetherian. -/
theorem exists_strong_chart (hX : X.IsLocallyNoetherianAnalytic) (W : AnalyticEtale X)
    (y : ((AnalyticEtale.toAdic X).obj W).obj) :
    ∃ (L B C : TateChart.{0}) (u : L.space ⟶ X) (q : B.space ⟶ L.space) (i : C.space ⟶ B.space)
      (ι : C.space ⟶ (AnalyticEtale.toAdic X).obj W) (z : C.space.obj),
      IsStronglyNoetherian L.R ∧ IsStronglyNoetherian B.R ∧ IsStronglyNoetherian C.R ∧
      IsOpenImmersion u.hom ∧ FiniteChart q ∧ IsOpenImmersion i.hom ∧ DenseLocalization i ∧
      ι.hom.base z = y ∧ i ≫ q ≫ u = ι ≫ W.π := by
  obtain ⟨c⟩ := W.etale.exists_affinoid_factorization y
  let A : TateChart.{0} := { R := c.data.Target, pair := c.data.targetPair, sheaf := c.data.isSheafyTarget }
  let E : TateChart.{0} := { R := c.data.Source, pair := c.data.sourcePair, sheaf := c.data.isSheafySource }
  let g : E.space ⟶ A.space := comapOfPair A.sheaf E.sheaf c.data.pairHom
  have hg : FiniteChart g := by
    change (ofPairHomEquiv A.sheaf E.sheaf (comapOfPair A.sheaf E.sheaf c.data.pairHom)).IsFiniteEtale
    rw [ofPairHomEquiv_comapOfPair]
    exact c.data.isFiniteEtale
  let j : c.U ⟶ E.space := c.j
  let a : A.space ⟶ X := c.i
  have hj : IsOpenImmersion j.hom := c.isOpenImmersion_j
  have ha : IsOpenImmersion a.hom := c.isOpenImmersion_i
  have fac : c.u ≫ W.π = j ≫ g ≫ a := c.fac
  obtain ⟨y', hy'⟩ : y ∈ Set.range c.u.hom.base := c.mem
  have hA : A.space.IsLocallyNoetherianAnalytic := hX.of_isOpenImmersion a
  obtain ⟨L, l, hL, hl, x, hx⟩ := neighborhood hA ((j ≫ g).hom.base y')
  obtain ⟨B, q, r, sq, hq⟩ := affinoidFiniteEtale_of_chart hg L hL l
  have hB : IsStronglyNoetherian B.R := finiteChart_strong hq
  obtain ⟨z, hz, hz'⟩ := exists_pullback_point sq (chart_noetherian L)
    (.of_isFiniteEtale hg.geom) x (j.hom.base y') (hx.trans (comp_hom_base_apply _ _ _))
  have ho : IsOpen (r.hom.base ⁻¹' Set.range j.hom.base) :=
    j.hom.isOpenEmbedding.isOpen_range.preimage r.hom.base.hom.continuous
  obtain ⟨C, i, hC, hi, hd, ⟨w, hw⟩, hr⟩ := exists_rational z ho ⟨y', hz'.symm⟩
  have hir : Set.range (i ≫ r).hom.base ⊆ Set.range j.hom.base := by
    rintro _ ⟨v, rfl⟩
    rw [comp_hom_base_apply]
    exact hr ⟨v, rfl⟩
  let m := liftOfIsOpenImmersion j (i ≫ r) hir
  have hm : m ≫ j = i ≫ r := liftOfIsOpenImmersion_fac _ _ _
  refine ⟨L, B, C, l ≫ a, q, i, m ≫ c.u, w, hL, hB, hC, inferInstance, hq, hi, hd, ?_, ?_⟩
  · have e : m.hom.base w = y' := by
      apply j.hom.isOpenEmbedding.injective
      rw [← comp_hom_base_apply, hm, comp_hom_base_apply, hw, hz']
    rw [comp_hom_base_apply, e, hy']
  · rw [Category.assoc, fac, ← Category.assoc m, hm, Category.assoc, ← Category.assoc r, ← sq.w,
      Category.assoc]

section Pull

/-- The pullback of a function on the base to the ring of an affinoid chart over the base. -/
@[expose] def chartPull (T : TateChart.{0}) (t : T.space ⟶ X) : globalFunctions.obj (op X) →+* T.R :=
  (chartFunctions T).hom.hom.comp (globalFunctions.map t.op).hom

theorem chartEval_pull {T : TateChart.{0}} (t : T.space ⟶ X) {Y : AdicSpace.{0}} (r : Y ⟶ T.space)
    (a : globalFunctions.obj (op X)) :
    chartEval T r (chartPull T t a) = (globalFunctions.map (r ≫ t).op).hom a := by
  refine (congrArg (globalFunctions.map r.op).hom
    (ConcreteCategory.congr_hom (chartFunctions T).hom_inv_id _)).trans ?_
  exact (ConcreteCategory.congr_hom (globalFunctions.map_comp t.op r.op) a).symm

theorem chartEval_injective (T : TateChart.{0}) : Function.Injective (chartEval T (𝟙 _)) := by
  intro a b h
  have e (a : T.R) : chartEval T (𝟙 _) a = (chartFunctions T).inv.hom a :=
    ConcreteCategory.congr_hom (globalFunctions.map_id _) _
  rw [e, e] at h
  exact (chartFunctions T).symm.commRingCatIsoToRingEquiv.injective h

theorem ringMap_pull {T T' : TateChart.{0}} (t : T.space ⟶ X) (s : T'.space ⟶ T.space)
    (a : globalFunctions.obj (op X)) : ringMap s (chartPull T t a) = chartPull T' (s ≫ t) a := by
  apply chartEval_injective
  rw [← chartEval_chart, chartEval_pull, chartEval_pull, Category.assoc]

theorem ringMap_comp_apply {A B C : TateChart.{0}} (f : C.space ⟶ B.space) (g : B.space ⟶ A.space)
    (a : A.R) : ringMap (f ≫ g) a = ringMap f (ringMap g a) := by
  apply chartEval_injective
  rw [← chartEval_chart, ← chartEval_chart, ← chartEval_chart, Category.assoc]

end Pull

section Model

/-- In the ring of a rational subspace an element is, up to `p` times an integral element, a fraction of two
elements of the ring of the ambient space. -/
private theorem exists_fraction {B C : TateChart.{0}} {i : C.space ⟶ B.space} (hi : DenseLocalization i)
    {p : ℕ} (hp : IsUnit (p : C.R)) (a : C.R) :
    ∃ (s b : B.R) (h : C.R), h ∈ C.pair.plus ∧ IsUnit (ringMap i s) ∧
      ringMap i s * (a - p * h) = ringMap i b := by
  obtain ⟨s, e, he, hs⟩ := hi
  have hs (x : B.R) : e (algebraMap B.R (Localization.Away s) x) = ringMap i x :=
    DFunLike.congr_fun hs x
  obtain ⟨v, hv⟩ := hp.exists_right_inv
  have ho : IsOpen {z : C.R | v * (a - z) ∈ C.pair.plus} :=
    C.pair.isRingOfIntegralElements.isOpen.preimage (by fun_prop)
  obtain ⟨z, hz⟩ := he.exists_mem_open ho ⟨a, by
    rw [Set.mem_ofPred_eq, sub_self, mul_zero]
    exact zero_mem _⟩
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj s z
  refine ⟨s ^ n, b, v * (a - e z), hz, ?_, ?_⟩
  · rw [map_pow, ← hs]
    exact ((IsLocalization.Away.algebraMap_isUnit s).map e).pow n
  · have h := congrArg e hb
    rw [map_mul, map_pow, hs, hs] at h
    rw [map_pow, ← h, ← mul_assoc, hv, one_mul, sub_sub_cancel, mul_comm]

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **Approximation by functions on
a finite étale chart.** Let `f` be an integral function on a space `W` étale over `X`, let `y` be a point
of `W`, and let `α`, `γ` be functions on `X` with `α` a unit. There are an open affinoid subspace `L` of `X`, a
space `B` finite étale over `L`, a function `β` on `B` and an étale neighbourhood `V` of `y` with a map to `B` over
`X`, such that `α β ^ k - γ` is a unit on `B` and `f - β` is divisible by `p` in the integral functions on `V`. -/
theorem exists_model (hX : X.IsLocallyNoetherianAnalytic) {p : ℕ} (hp : p ≠ 0)
    (hu : ∀ m : ℕ, m ≠ 0 → IsUnit (m : globalFunctions.obj (op X))) (W : AnalyticEtale X)
    (f : globalFunctions.obj (op ((AnalyticEtale.toAdic X).obj W)))
    (y : ((AnalyticEtale.toAdic X).obj W).obj) {α : globalFunctions.obj (op X)} (hα : IsUnit α)
    (γ : globalFunctions.obj (op X)) {k : ℕ} (hk : k ≠ 0) :
    ∃ (L B : TateChart.{0}) (u : L.space ⟶ X) (q : B.space ⟶ L.space) (β : B.R) (V : AnalyticEtale X)
      (g : V ⟶ W) (r : (AnalyticEtale.toAdic X).obj V ⟶ B.space),
      IsStronglyNoetherian L.R ∧ IsOpenImmersion u.hom ∧ FiniteChart q ∧
      y ∈ Set.range ((AnalyticEtale.toAdic X).map g).hom.base ∧ r ≫ q ≫ u = V.π ∧
      IsUnit (chartPull B (q ≫ u) α * β ^ k - chartPull B (q ≫ u) γ) ∧
      ∃ h : adicPlus.obj (op ((AnalyticEtale.toAdic X).obj V)),
        (globalFunctions.map ((AnalyticEtale.toAdic X).map g).op).hom f = chartEval B r β + p * plusVal _ h := by
  have hun (T : TateChart.{0}) (t : T.space ⟶ X) (m : ℕ) (hm : m ≠ 0) : IsUnit (m : T.R) := by
    have h := (hu m hm).map (chartPull T t)
    rwa [map_natCast] at h
  obtain ⟨L₀, B₀, C, u₀, q₀, i, ι, z, hL₀, hB₀, hC, hu₀, hq₀, hi, hd, hz, hw⟩ := exists_strong_chart hX W y
  obtain ⟨a, ha⟩ := exists_chartEval C ((globalFunctions.map ι.op).hom f)
  obtain ⟨s, b, h₁, hh₁, hs, hb⟩ := exists_fraction hd (hun C (ι ≫ W.π) p hp) a
  let φ := ringMap i
  let y₀ := i.hom.base z
  let x₀ := q₀.hom.base y₀
  let _ : Algebra L₀.R B₀.R := (ringMap q₀).toAlgebra
  have _ : Module.Finite L₀.R B₀.R := Pair.Hom.IsFiniteEtale.finite hq₀
  have hs₀ : s ∉ (pointAt B₀ y₀).val.supp := fun h ↦ by
    have h' : s ∈ (pointAt C z).val.supp.comap (ringMap i) := (pointAt_supp i z).symm ▸ h
    exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem (pointAt C z).val.supp h' hs)
  obtain ⟨t, β₀, ht, htβ⟩ := exists_multiple (pointAt L₀ x₀).val.supp (pointAt B₀ y₀).val.supp
    (pointAt_supp q₀ y₀) hs₀
  obtain ⟨m, s', hs', hE⟩ := exists_shift (pointAt L₀ x₀).val.supp (hun L₀ u₀) hp ht
    (hα.map (chartPull B₀ (q₀ ≫ u₀))) (β₀ * b) (chartPull B₀ (q₀ ≫ u₀) γ) hk
  obtain ⟨L, l, hL, hl, ⟨x, hx⟩, hls⟩ := exists_invert x₀ (t := t * s') fun h ↦
    ((inferInstance : (pointAt L₀ x₀).val.supp.IsPrime).mem_or_mem h).elim ht hs'
  rw [map_mul] at hls
  obtain ⟨B, q, v, sq, hq⟩ := affinoidFiniteEtale_of_chart hq₀ L hL l
  have hv (c : L₀.R) : ringMap v (ringMap q₀ c) = ringMap q (ringMap l c) := by
    rw [← ringMap_comp_apply, ← ringMap_comp_apply, sq.w]
  have hvt : IsUnit (ringMap v (ringMap q₀ t)) := by
    rw [hv]
    exact (isUnit_of_mul_isUnit_left hls).map _
  have hvs : IsUnit (ringMap v (ringMap q₀ s')) := by
    rw [hv]
    exact (isUnit_of_mul_isUnit_right hls).map _
  obtain ⟨t', ht'⟩ := hvt.exists_right_inv
  let β : B.R := ringMap v (β₀ * b) * t' + m * p
  have hunit : IsUnit (chartPull B (q ≫ l ≫ u₀) α * β ^ k - chartPull B (q ≫ l ≫ u₀) γ) := by
    have hp' (c : globalFunctions.obj (op X)) :
        ringMap v (chartPull B₀ (q₀ ≫ u₀) c) = chartPull B (q ≫ l ≫ u₀) c := by
      rw [ringMap_pull, ← Category.assoc, ← sq.w, Category.assoc]
    have h := isUnit_of_dvd_unit (map_dvd (ringMap v) hE) hvs
    refine isUnit_of_mul_isUnit_left (y := ringMap v (ringMap q₀ t) ^ k) ?_
    have e : β * ringMap v (ringMap q₀ t) =
        ringMap v (β₀ * b) + m * (p * ringMap v (ringMap q₀ t)) := by
      linear_combination ringMap v (β₀ * b) * ht'
    rw [sub_mul, mul_assoc, ← mul_pow, e, ← hp', ← hp']
    have e' : ringMap q₀ t = algebraMap L₀.R B₀.R t := rfl
    rw [← e'] at h
    simp only [map_sub, map_mul, map_pow, map_add, map_natCast] at h ⊢
    exact h
  have ho : IsOpen ((i ≫ q₀).hom.base ⁻¹' Set.range l.hom.base) :=
    l.hom.isOpenEmbedding.isOpen_range.preimage (i ≫ q₀).hom.base.hom.continuous
  obtain ⟨C₂, c₂, hC₂, hc₂, -, ⟨w₂, hw₂⟩, hr⟩ := exists_rational z ho
    ⟨x, hx.trans (comp_hom_base_apply _ _ _).symm⟩
  have hir : Set.range (c₂ ≫ i ≫ q₀).hom.base ⊆ Set.range l.hom.base := by
    rintro _ ⟨v, rfl⟩
    rw [comp_hom_base_apply]
    exact hr ⟨v, rfl⟩
  let l₂ := liftOfIsOpenImmersion l (c₂ ≫ i ≫ q₀) hir
  have hl₂ : l₂ ≫ l = c₂ ≫ i ≫ q₀ := liftOfIsOpenImmersion_fac _ _ _
  let r₂ := sq.lift l₂ (c₂ ≫ i) (by rw [hl₂, Category.assoc])
  have hr₂ : r₂ ≫ q = l₂ := sq.lift_fst _ _ _
  have hr₂' : r₂ ≫ v = c₂ ≫ i := sq.lift_snd _ _ _
  have hrv (c : B₀.R) : ringMap r₂ (ringMap v c) = ringMap c₂ (ringMap i c) := by
    rw [← ringMap_comp_apply, ← ringMap_comp_apply, hr₂']
  obtain ⟨S, hS⟩ := (hs.map (ringMap c₂)).exists_right_inv
  obtain ⟨π, hπ⟩ := (hun C₂ (c₂ ≫ ι ≫ W.π) p hp).exists_right_inv
  let T := ringMap r₂ t'
  have hT : ringMap c₂ (ringMap i (ringMap q₀ t)) * T = 1 := by
    rw [← hrv, ← map_mul, ht', map_one]
  let δ : C₂.R := ringMap c₂ (ringMap i ((algebraMap L₀.R B₀.R t - β₀ * s) * b)) * (π * S * T)
  have hδ : δ ∈ (pointAt C₂ w₂).val.supp := by
    refine Ideal.mul_mem_right _ _ ?_
    have h₁ : ringMap i ((algebraMap L₀.R B₀.R t - β₀ * s) * b) ∈ (pointAt C z).val.supp := by
      have h : (algebraMap L₀.R B₀.R t - β₀ * s) * b ∈ (pointAt C z).val.supp.comap (ringMap i) := by
        rw [pointAt_supp]
        exact Ideal.mul_mem_right _ _ htβ
      exact h
    have h₂ : ringMap i ((algebraMap L₀.R B₀.R t - β₀ * s) * b) ∈
        (pointAt C₂ w₂).val.supp.comap (ringMap c₂) := by
      rw [pointAt_supp, hw₂]
      exact h₁
    exact h₂
  have key : ringMap c₂ a = ringMap r₂ β + p * (ringMap c₂ h₁ - m + δ) := by
    have hb' := congrArg (ringMap c₂) hb
    rw [map_mul, map_sub, map_mul, map_natCast] at hb'
    have e₁ : ringMap r₂ β = ringMap c₂ (ringMap i β₀) * ringMap c₂ (ringMap i b) * T + m * p := by
      rw [map_add, map_mul, hrv, map_mul, map_mul, map_mul, map_natCast, map_natCast]
    have e₂ : δ = (ringMap c₂ (ringMap i (ringMap q₀ t)) -
        ringMap c₂ (ringMap i β₀) * ringMap c₂ (ringMap i s)) * ringMap c₂ (ringMap i b) * (π * S * T) := by
      have e' : algebraMap L₀.R B₀.R t = ringMap q₀ t := rfl
      simp only [δ, map_mul, map_sub, e']
    rw [e₁, e₂]
    generalize ringMap c₂ (ringMap i (ringMap q₀ t)) = t₂ at hT ⊢
    generalize ringMap c₂ (ringMap i β₀) = β₂
    generalize ringMap c₂ (ringMap i s) = s₂ at hS hb' ⊢
    generalize ringMap c₂ (ringMap i b) = b₂ at hb' ⊢
    linear_combination (-(ringMap c₂ a) + p * ringMap c₂ h₁) * hS + S * hb' -
      (t₂ - β₂ * s₂) * b₂ * S * T * hπ - b₂ * S * hT + β₂ * b₂ * T * hS
  obtain ⟨C₃, c₃, hC₃, hc₃, ⟨w₃, hw₃⟩, hδ'⟩ := exists_integral w₂ hδ
  have het : IsEtaleLocalDescription ((c₃ ≫ c₂ ≫ i) ≫ q₀ ≫ u₀) :=
    ((IsEtaleLocalDescription.of_isFiniteEtale hq₀.geom).comp_isOpenImmersion u₀
      hX.isAnalytic).isOpenImmersion_comp _
  let V : AnalyticEtale X := AnalyticEtale.mk ((c₃ ≫ c₂ ≫ i) ≫ q₀ ≫ u₀) het
  let g : V ⟶ W := AnalyticEtale.homMk (c₃ ≫ c₂ ≫ ι) (by
    change (c₃ ≫ c₂ ≫ ι) ≫ W.π = (c₃ ≫ c₂ ≫ i) ≫ q₀ ≫ u₀
    simp only [Category.assoc, hw])
  have hmem : chartEval C₃ (𝟙 _) (ringMap c₃ (ringMap c₂ h₁ - m + δ)) ∈ C₃.space.obj.plusSubring ⊤ := by
    have hplus {T T' : TateChart.{0}} (a : T'.space ⟶ T.space) {c : T.R} (hc : c ∈ T.pair.plus) :
        ringMap a c ∈ T'.pair.plus := mem_of_chartEval _ (by
      rw [← chartEval_chart]
      exact chartEval_mem _ hc)
    refine chartEval_mem _ ?_
    rw [map_add, map_sub, map_natCast]
    exact add_mem (sub_mem (hplus _ (hplus _ hh₁)) (natCast_mem _ _)) hδ'
  refine ⟨L, B, l ≫ u₀, q, β, V, g, c₃ ≫ r₂, hL, inferInstance, hq, ⟨w₃, ?_⟩, ?_, hunit, ⟨_, hmem⟩, ?_⟩
  · change (c₃ ≫ c₂ ≫ ι).hom.base w₃ = y
    rw [comp_hom_base_apply, comp_hom_base_apply, hw₃, hw₂, hz]
  · change (c₃ ≫ r₂) ≫ q ≫ l ≫ u₀ = (c₃ ≫ c₂ ≫ i) ≫ q₀ ≫ u₀
    rw [Category.assoc, ← Category.assoc r₂, hr₂, ← Category.assoc l₂, hl₂]
    simp only [Category.assoc]
  · have e₁ : (globalFunctions.map (c₃ ≫ c₂ ≫ ι).op).hom f =
        chartEval C₃ (𝟙 _) (ringMap c₃ (ringMap c₂ a)) := by
      rw [← ringMap_comp_apply, ← chartEval_chart, Category.id_comp,
        ← Category.comp_id (c₃ ≫ c₂), chartEval_comp, ha, ← Category.assoc]
      exact ConcreteCategory.congr_hom (globalFunctions.map_comp ι.op (c₃ ≫ c₂).op) f
    have e₂ : chartEval B (c₃ ≫ r₂) β = chartEval C₃ (𝟙 _) (ringMap c₃ (ringMap r₂ β)) := by
      rw [← ringMap_comp_apply, ← chartEval_chart, Category.id_comp]
    refine e₁.trans ?_
    rw [key, map_add, map_add, map_mul, map_mul, map_natCast, map_natCast]
    exact congrArg (· + _) e₂.symm

end Model

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
