module

public import Masullo.PartIV.Chapter1.LocalCompletionComparison_Orbits
import Masullo.PartIV.Chapter1.LocalCompletionComparison_GenericDescent_Imports

/-! Descent of compatible geometric pieces on the full generic test site,
including scalar arrows. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion.GenericDescent

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory Topology
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
local notation "K" => D.w.w.adicCompletion H
local notation "L" => AlgebraicClosure K

variable {A : ClosureData D} {U W : X M (Zη D).base} {Z : X M (ZC A).base}

private theorem point_one (V : X M (Zη D).base) :
    V.pt = (translate D 1 V.toIntegralLocalTest).pt := by
  obtain ⟨f, ha, hf⟩ := (arrow_laws (Q := Zη D) V).1
  have h := f.point
  rwa [ha, hf, PuncturedTowerPoint.map_id] at h

private structure Extension (A : ClosureData D) (U : X M (Zη D).base) where
  Z : X M (ZC A).base
  a : Arrow (Zη D) U ((cToη A).onTest Z)
  one : a.a = 1
  point : U.pt.map a.φ = Z.pt
  closed : IsClosedEmbedding a.φ.toRingHom
  dense : ∀ P : Subring Z.test.carrier, IsClosed (P : Set Z.test.carrier) →
    (∀ x, a.φ.toRingHom x ∈ P) → (∀ y, Z.coeff (A.emb y) ∈ P) → ∀ z, z ∈ P
  extend : ∀ (V : UniformTateTest (𝓞 H)) (f : U.test ⟶ V) (k : L →+* V.carrier),
    k.comp (algebraMap K L) = f.toRingHom.comp U.coeff →
    ∃ g : Z.test ⟶ V, a.φ ≫ g = f ∧ g.toRingHom.comp (Z.coeff.comp A.emb) = k

private theorem extension_exists (A : ClosureData D) (U : X M (Zη D).base) :
    Nonempty (Extension A U) := by
  obtain ⟨T, i, j, hc, hp, he, hi, hd, hl⟩ := complete_test A U
  let Z : X M (ZC A).base :=
    { test := T
      pt := U.pt.map i
      toV := i.toRingHom.comp U.toV
      continuous_toV := i.continuous_toRingHom.comp U.continuous_toV
      map_plus := fun b ↦ i.map_mem_plus _ (U.map_plus b)
      commutes := (congrArg i.toRingHom.comp U.commutes).trans i.commutes
      coeff := j
      cont := hc
      bounded := hp
      comm := by
        apply RingHom.ext
        intro x
        exact (RingHom.congr_fun he _).trans (congrArg i.toRingHom (RingHom.congr_fun U.comm x)) }
  exact ⟨Z, ⟨1, Subgroup.mem_top _, i, he.symm, point_one ((cToη A).onTest Z)⟩,
    rfl, rfl, hi, hd, hl⟩

private theorem factor (E : Extension A U) (b : Arrow (Zη D) U ((cToη A).onTest Z)) :
    ∃ g : Arrow (ZC A) E.Z Z, E.a.a * g.a = b.a ∧ E.a.φ ≫ g.φ = b.φ := by
  obtain ⟨f, hf, hk⟩ := E.extend Z.test b.φ (Z.coeff.comp A.emb) (by
    exact RingHom.ext fun r ↦ (congrArg Z.coeff (RingHom.congr_fun A.extendsK r)).trans
      (RingHom.congr_fun b.coeff r).symm)
  have hc : f.toRingHom.comp E.Z.coeff = Z.coeff := by
    let φ : A.C →+* Z.test.carrier := f.toRingHom.comp E.Z.coeff
    let ψ : A.C →+* Z.test.carrier := Z.coeff
    exact RingHom.coe_inj (A.dense.equalizer (show Continuous φ from
      f.continuous_toRingHom.comp E.Z.cont) (show Continuous ψ from Z.cont)
      (funext fun y ↦ RingHom.congr_fun hk y))
  refine ⟨⟨b.a, Subgroup.mem_top _, f, hc, ?_⟩, (congrArg (· * b.a) E.one).trans (one_mul _), hf⟩
  exact (congrArg (PuncturedTowerPoint.map f) E.point.symm).trans
    ((PuncturedTowerPoint.map_comp E.a.φ f U.pt).symm.trans
      ((congrArg (fun h : U.test ⟶ Z.test ↦ U.pt.map h) hf).trans b.point))

private theorem automorphism (E : Extension A U) (σ : Gal(L/K)) :
    ∃ g : Arrow (Zη D) ((cToη A).onTest E.Z) ((cToη A).onTest E.Z), g.a = 1 ∧ E.a.φ ≫ g.φ = E.a.φ ∧
      ∀ x, g.φ.toRingHom (E.Z.coeff (A.emb x)) = E.Z.coeff (A.emb (σ x)) := by
  let j : L →+* E.Z.test.carrier := E.Z.coeff.comp A.emb
  have hj (r : K) : j (algebraMap K L r) = ((cToη A).onTest E.Z).coeff r :=
    congrArg E.Z.coeff (RingHom.congr_fun A.extendsK r)
  obtain ⟨f, hf, hk⟩ := E.extend E.Z.test E.a.φ (j.comp σ.toRingHom)
    (RingHom.ext fun r ↦ (congrArg j (σ.commutes r)).trans
      ((hj r).trans (RingHom.congr_fun E.a.coeff r).symm))
  refine ⟨⟨1, Subgroup.mem_top _, f, ?_, ?_⟩, rfl, hf, RingHom.congr_fun hk⟩
  · exact RingHom.ext fun r ↦ (congrArg f.toRingHom (hj r).symm).trans
      ((RingHom.congr_fun hk (algebraMap K L r)).trans
        ((congrArg j (σ.commutes r)).trans (hj r)))
  · refine Eq.trans ?_ (point_one ((cToη A).onTest E.Z))
    change E.Z.pt.map f = E.Z.pt
    exact (congrArg (PuncturedTowerPoint.map f) E.point.symm).trans
      ((PuncturedTowerPoint.map_comp E.a.φ f U.pt).symm.trans
        ((congrArg (fun h : U.test ⟶ E.Z.test ↦ U.pt.map h) hf).trans E.point))

variable (Y : Cover M (Zη D))

private theorem pull_base (a : Arrow (Zη D) U W) (r : U.test.carrier) :
    Y.pull a (algebraMap U.test.carrier _ r) =
      algebraMap W.test.carrier (Y.alg W).obj (a.φ.toRingHom r) := by
  let _ := a.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian a
  rw [← he]
  calc
    _ = e ((r • (1 : W.test.carrier)) ⊗ₜ[U.test.carrier] 1) :=
      congrArg e ((congrArg ((1 : W.test.carrier) ⊗ₜ[U.test.carrier] ·)
        (Algebra.algebraMap_eq_smul_one r)).trans (TensorProduct.tmul_smul _ _ _))
    _ = _ := by
      rw [Algebra.smul_def, mul_one]
      exact e.commutes (a.φ.toRingHom r)

local instance coeffAlg (V : X M (Zη D).base) : Algebra K (Y.alg V).obj :=
  ((algebraMap V.test.carrier (Y.alg V).obj).comp V.coeff).toAlgebra

private def pull (a : Arrow (Zη D) U W) : (Y.alg U).obj →ₐ[K] (Y.alg W).obj :=
  { Y.pull a with
    commutes' := fun r ↦ (pull_base Y a (U.coeff r)).trans
      (congrArg (algebraMap W.test.carrier _) (RingHom.congr_fun a.coeff r)) }

private def coeff (Z : X M (ZC A).base) : L →ₐ[K] (Y.alg ((cToη A).onTest Z)).obj :=
  { (algebraMap ((cToη A).onTest Z).test.carrier (Y.alg ((cToη A).onTest Z)).obj).comp (Z.coeff.comp A.emb) with
    commutes' := fun r ↦ congrArg (fun x ↦ algebraMap ((cToη A).onTest Z).test.carrier _ (Z.coeff x))
      (RingHom.congr_fun A.extendsK r) }

private def evaluate (a : Arrow (Zη D) U ((cToη A).onTest Z)) :
    (Y.alg U).obj ⊗[K] L →ₐ[K] (Y.alg ((cToη A).onTest Z)).obj := combine (pull Y a) (coeff Y Z)

private theorem eval_pure (a : Arrow (Zη D) U ((cToη A).onTest Z)) (x : (Y.alg U).obj) (y : L) :
    evaluate Y a (x ⊗ₜ[K] y) =
      Y.pull a x * algebraMap ((cToη A).onTest Z).test.carrier _ (Z.coeff (A.emb y)) :=
  combine_tmul (pull Y a) (coeff Y Z) x y

private theorem finite_lift (E : Extension A U) :
    Function.Injective (evaluate Y E.a) ∧
      ∀ d : (Y.alg ((cToη A).onTest E.Z)).obj, IsIdempotentElem d →
        ∃ z, evaluate Y E.a z = d ∧ ∀ f : L →ₗ[K] K, IsIntegral K (slice (Y.alg U).obj f z) := by
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap H K).injective
  let _ := E.a.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian E.a
  refine algebraic_lift ((cToη A).onTest E.Z).test (pull Y E.a) (coeff Y E.Z)
    (E.Z.coeff.comp A.emb) (fun _ ↦ rfl) E.dense e he E.closed ?_
  intro σ
  obtain ⟨b, hb, hf, hk⟩ := automorphism E σ
  refine ⟨b.φ.toRingHom, Y.pull b, b.φ.continuous_toRingHom, pull_base Y b, ?_, ?_⟩
  · have ht := Y.descent.composition E.a b E.a (by rw [hb, mul_one]) hf.symm
    exact fun x ↦ (RingHom.congr_fun ht x).symm
  · intro y
    exact (pull_base Y b _).trans (congrArg (algebraMap _ _) (hk y))

variable (d : (((cToη A).restrict M).obj Y).Piece)

private theorem evaluate_factor (E : Extension A U) (b : Arrow (Zη D) U ((cToη A).onTest Z))
    (z : (Y.alg U).obj ⊗[K] L) (hz : evaluate Y E.a z = d.e E.Z) :
    evaluate Y b z = d.e Z := by
  obtain ⟨g, ha, hf⟩ := factor E b
  let f := (cToη A).onArrow g
  have h : Y.pull b = (Y.pull f).comp (Y.pull E.a) :=
    Y.descent.composition _ _ _ ha.symm hf.symm
  suffices ∀ w, evaluate Y b w = Y.pull f (evaluate Y E.a w) by
    rw [this, hz]
    exact d.natural g
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul x y =>
    rw [eval_pure, eval_pure, h, RingHom.comp_apply, map_mul]
    exact congrArg (Y.pull f (Y.pull E.a x) * ·) ((pull_base Y f (E.Z.coeff (A.emb y))).trans
      (congrArg (algebraMap _ _) (RingHom.congr_fun g.coeff (A.emb y)))).symm
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

-- The uniqueness is taken with respect to all arrows out of U. In
-- particular the comparison can be applied after a scalar pullback.
private theorem lift_test (U : X M (Zη D).base) :
    ∃ z : (Y.alg U).obj ⊗[K] L,
      (∀ f : L →ₗ[K] K, IsIntegral K (slice (Y.alg U).obj f z)) ∧
      (∀ (Z : X M (ZC A).base) (a : Arrow (Zη D) U ((cToη A).onTest Z)),
        evaluate Y a z = d.e Z) ∧
      ∀ z', (∀ (Z : X M (ZC A).base) (a : Arrow (Zη D) U ((cToη A).onTest Z)),
        evaluate Y a z' = d.e Z) → z' = z := by
  obtain ⟨E⟩ := extension_exists A U
  obtain ⟨hi, hl⟩ := finite_lift Y E
  obtain ⟨z, hz, hf⟩ := hl _ (d.idem E.Z)
  exact ⟨z, hf, fun _ a ↦ evaluate_factor Y d E a z hz,
    fun _ ht ↦ hi ((ht E.Z E.a).trans hz.symm)⟩

private theorem eval_transport (a : Arrow (Zη D) U W)
    (b : Arrow (Zη D) W ((cToη A).onTest Z))
    (z : (Y.alg U).obj ⊗[K] L)
    (hz : ∀ (Z : X M (ZC A).base) (a : Arrow (Zη D) U ((cToη A).onTest Z)),
      evaluate Y a z = d.e Z) :
    evaluate Y b (Algebra.TensorProduct.map (pull Y a) (AlgHom.id K L) z) = d.e Z := by
  obtain ⟨r, hr, hf⟩ := (arrow_laws (Q := Zη D) U).2 a b
  have h := Y.descent.composition a b r hr hf
  rw [← hz Z r]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, eval_pure, eval_pure, h]
    rfl
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

private theorem slice_transport (a : Arrow (Zη D) U W)
    (z : (Y.alg U).obj ⊗[K] L) (f : L →ₗ[K] K) :
    Y.pull a (slice (Y.alg U).obj f z) = slice (Y.alg W).obj f
      (Algebra.TensorProduct.map (pull Y a) (AlgHom.id K L) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, slice_tmul, slice_tmul, AlgHom.id_apply]
    exact map_smul (pull Y a) (f y) x
  | add _ _ hx hy => simp only [map_add, hx, hy]

section

private theorem decompose {K₀ L₀ R ι : Type*} [Field K₀] [Field L₀] [Algebra K₀ L₀]
    [CommRing R] [Algebra K₀ R] (b : Module.Basis ι K₀ L₀) (z : R ⊗[K₀] L₀) :
    ∃ S : Finset ι, ∀ T : Finset ι, S ⊆ T →
      z = ∑ i ∈ T, slice R (b.coord i) z ⊗ₜ[K₀] b i := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    refine ⟨(b.repr y).support, fun T hT ↦ ?_⟩
    simp only [slice_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    have hy : ∑ i ∈ T, b.coord i y • b i = y := by
      refine Eq.trans ?_ (b.linearCombination_repr y)
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      exact (Finset.sum_subset hT fun i _ hi ↦ by
        rw [show b.coord i y = 0 from Finsupp.notMem_support_iff.mp hi, zero_smul]).symm
    rw [hy]
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨T, hT⟩ := hy
    refine ⟨S ∪ T, fun R h ↦ ?_⟩
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (hS R (Finset.subset_union_left.trans h))
      (hT R (Finset.subset_union_right.trans h))

end

private theorem distinguish (q : Point M (ZC A)) (x y : (q.over (cToη A)).fiber.obj Y)
    (z : (Y.alg ((cToη A).onTest q.x)).obj ⊗[K] L)
    (hz : ∀ a : Arrow (Zη D) ((cToη A).onTest q.x) ((cToη A).onTest q.x),
      evaluate Y a z = d.e q.x)
    (h : q.value (((cToη A).restrict M).obj Y) x (d.e q.x) ≠
      q.value (((cToη A).restrict M).obj Y) y (d.e q.x)) :
    ∃ f : L →ₗ[K] K, (q.over (cToη A)).value Y x (slice _ f z) ≠
      (q.over (cToη A)).value Y y (slice _ f z) := by
  let U := (cToη A).onTest q.x
  let _ : Algebra U.test.carrier q.Ω := q.alg
  let r : (Y.alg U).obj →ₐ[U.test.carrier] q.Ω := x
  let s : (Y.alg U).obj →ₐ[U.test.carrier] q.Ω := y
  obtain ⟨a, ha, hf⟩ := (arrow_laws (Q := Zη D) U).1
  have hid := Y.descent.identity a ha hf
  let b := Module.Free.chooseBasis K L
  obtain ⟨S, hS⟩ := decompose b z
  by_contra! hn
  apply h
  change r (d.e q.x) = s (d.e q.x)
  rw [← hz a, hS S (Finset.Subset.refl _), map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [eval_pure, hid, RingHom.id_apply, map_mul, map_mul]
  exact congrArg₂ (· * ·) (show r (slice _ (b.coord t) z) = s (slice _ (b.coord t) z) from hn _)
    ((r.commutes _).trans (s.commutes _).symm)

/-- Paper: Complete IV.1.6.3, p. 392. A geometric piece distinguishing two
sheets gives a compatible arithmetic function integral over K on each test.
The same linear functional is used on every band, regardless of the
finite subextension needed there. -/
theorem separating_family (q : Point M (ZC A)) (x y : (q.over (cToη A)).fiber.obj Y)
    (h : q.value (((cToη A).restrict M).obj Y) x (d.e q.x) ≠
      q.value (((cToη A).restrict M).obj Y) y (d.e q.x)) :
    ∃ s : ∀ U, (Y.alg U).obj,
      (∀ {U W} (a : Arrow (Zη D) U W), Y.pull a (s U) = s W) ∧
      (∀ U, ((algebraMap U.test.carrier _).comp U.coeff).IsIntegralElem (s U)) ∧
      (q.over (cToη A)).value Y x (s ((cToη A).onTest q.x)) ≠
        (q.over (cToη A)).value Y y (s ((cToη A).onTest q.x)) := by
  choose z hi he hu using lift_test Y d
  obtain ⟨f, hf⟩ := distinguish Y d q x y _ (he _ q.x) h
  refine ⟨fun U ↦ slice _ f (z U), ?_, fun U ↦ hi U f, hf⟩
  intro U W a
  rw [slice_transport Y a]
  exact congrArg (slice (Y.alg W).obj f)
    (hu W _ fun _ b ↦ eval_transport Y d a b _ (he U))

end Masullo.PartIV.Chapter1.LocalCompletion.GenericDescent
