module

public import Masullo.PartIV.Chapter1.IntermediateQuotientCovers
import Masullo.PartIV.Chapter1.IntermediateQuotientGroups_Rigid_Imports

/-! Complete IV.1.8.3, p. 399. Agreement on connected unit-stable charts.

One fixed chart detects the discrepancy between the two unit actions.
Restriction to it detects maps from every larger chart by étale rigidity.
The neighbourhood on which the identity extends may vary with the chart.
-/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient.Spread

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory LocalCompletion
open Filter Topology
open scoped TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
  {B : Base D}

local notation "E" => D.v.adicCompletion F
local notation "Test" => X M B
local notation "Full" => LocalCompletion.Arrow (Presentation.mk B ⊤)
local notation "Disc" => LocalCompletion.Arrow (Zv B)
local notation "Γ₀" => D.denseScalars.comap D.units.subtype

/-- A connected affinoid with a continuous unit action. Maps from its ring
are determined by the target test and the scalar. -/
structure Chart (M : IntegralModel c) (B : Base D) where
  U : X M B
  domain : IsDomain U.test.carrier
  uniq : ∀ {W : X M B} (f h : LocalCompletion.Arrow (Presentation.mk B ⊤) U W), f.a = h.a → f.φ = h.φ
  act : D.units → LocalCompletion.Arrow (Presentation.mk B ⊤) U U
  label : ∀ a, (act a).a = a.val
  cont : ∀ x, Continuous (fun a ↦ (act a).φ.toRingHom x)

/-- Two tests admit a common chart, with a prescribed global ratio
between the two scalar labels. -/
@[expose] def Cofinal (M : IntegralModel c) (B : Base D) : Prop :=
  ∀ (U V : X M B) (a : Eˣ), a ∈ D.denseScalars →
    ∃ (C : Chart M B) (j : LocalCompletion.Arrow (Zv B) C.U U)
      (k : LocalCompletion.Arrow (Zv B) C.U V), j.a = k.a * a

namespace Chart

variable (C : Chart M B) (Y : W M B)

private theorem one : (C.act 1).φ = 𝟙 C.U.test := by
  obtain ⟨j, hj, he⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) C.U).1
  exact (C.uniq _ j ((C.label 1).trans hj.symm)).trans he

private theorem mul (a b) : (C.act (a * b)).φ = (C.act a).φ ≫ (C.act b).φ := by
  obtain ⟨j, hj, he⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) _).2 (C.act a) (C.act b)
  exact (C.uniq _ j (by rw [C.label, hj, C.label, C.label]; rfl)).trans he

/-- The given action of the global units on this chart. -/
@[expose] def arrow (u : Γ₀) : Disc C.U C.U :=
  ⟨u.val.val, u.property, (C.act u.val).φ, (C.act u.val).coeff,
    by rw [← C.label u.val]; exact (C.act u.val).point⟩

/-- Arrows from a chart over a given global label coincide. -/
private theorem ext {V : Test} (f h : Disc C.U V) (e : f.a = h.a) : f = h := by
  have he : f.φ = h.φ := C.uniq ((denseMap B).onArrow f) ((denseMap B).onArrow h) e
  cases f
  cases h
  cases e
  cases he
  rfl

/-- Functoriality on a chart only needs the identity of the labels. -/
theorem comp {U V : Test} (f : Disc C.U U) (h : Disc U V) (j : Disc C.U V)
    (e : j.a = f.a * h.a) : Y.pull j = (Y.pull h).comp (Y.pull f) := by
  obtain ⟨l, hl, hl'⟩ := (arrow_laws (Q := Zv B) _).2 f h
  rw [C.ext j l (e.trans hl.symm)]
  exact Y.composition f h l hl hl'

private theorem arrow_one : Y.pull (C.arrow 1) = RingHom.id _ :=
  Y.identity _ rfl C.one

private theorem arrow_mul (a b : Γ₀) :
    Y.pull (C.arrow (a * b)) = (Y.pull (C.arrow b)).comp (Y.pull (C.arrow a)) :=
  C.comp Y _ _ _ rfl

end Chart

section

variable {U V : X M B} (Y : W M B)

/-- Semilinearity of discrete pullback. -/
private theorem pull_smul (f : Disc U V) (r : U.test.carrier) (x : (Y.alg U).obj) :
    Y.pull f (r • x) = f.φ.toRingHom r • Y.pull f x := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.cartesian f
  rw [← he, ← he, ← map_smul]
  calc
    _ = e ((r • (1 : V.test.carrier)) ⊗ₜ[U.test.carrier] x) :=
      congrArg e (TensorProduct.tmul_smul _ _ _)
    _ = _ := by rw [Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl

/-- Induction on sections after base change. -/
theorem pull_induction (f : Disc U V) {p : (Y.alg V).obj → Prop}
    (ha : ∀ x y, p x → p y → p (x + y))
    (ht : ∀ (r : V.test.carrier) x, p (r • Y.pull f x)) (z : (Y.alg V).obj) : p z := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.cartesian f
  obtain ⟨w, rfl⟩ := e.surjective z
  induction w using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul r x =>
    have h := ht r x
    rwa [← he, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h

/-- Pullback along a fixed discrete arrow is continuous. -/
theorem pull_continuous (f : Disc U V) :
    let := moduleTopology U.test.carrier (Y.alg U).obj
    let := moduleTopology V.test.carrier (Y.alg V).obj
    Continuous (Y.pull f) := by
  let := moduleTopology U.test.carrier (Y.alg U).obj
  let := moduleTopology V.test.carrier (Y.alg V).obj
  have := IsModuleTopology.toContinuousAdd V.test.carrier (Y.alg V).obj
  let l : (Y.alg U).obj →ₛₗ[f.φ.toRingHom] (Y.alg V).obj :=
    ⟨(Y.pull f).toAddMonoidHom, pull_smul Y f⟩
  exact IsModuleTopology.continuous_of_linearMapₛₗ f.φ.continuous_toRingHom l

/-- The map on scalars of a discrete pullback is the given test map. -/
theorem pull_base (f : Disc U V) (r : U.test.carrier) :
    Y.pull f (algebraMap U.test.carrier (Y.alg U).obj r) =
      algebraMap V.test.carrier (Y.alg V).obj (f.φ.toRingHom r) := by
  rw [Algebra.algebraMap_eq_smul_one, pull_smul, map_one, Algebra.algebraMap_eq_smul_one]

end

section

open Huber
open scoped Pointwise
variable {L : Type} [TopologicalSpace L]

/-- Pointwise continuity of a family of bounded maps implies joint continuity.
Near any parameter one small unit works for the entire neighbourhood. -/
private theorem vary_test {R : Type} [CommRing R] {S T : UniformTateTest R}
    (f : L → (S ⟶ T)) (hf : ∀ b, Continuous (fun a ↦ (f a).toRingHom b))
    (x : L → S.carrier) (hx : Continuous x) :
    Continuous (fun a ↦ (f a).toRingHom (x a)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hd : Tendsto (fun b ↦ (f b).toRingHom (x b - x a)) (nhds a) (nhds 0) := by
    intro s hs
    rw [Filter.mem_map]
    obtain ⟨V', hv, hm⟩ := isBounded_iff.mp
      (IsUniform.isBounded_powerBoundedSubring (A := T.carrier)) s hs
    obtain ⟨t, hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := S.carrier)
    have ht := hu.isUnit
    have hn := hu.isTopologicallyNilpotent
    obtain ⟨V'', hsub, ho, h0⟩ := mem_nhds_iff.mp hv
    obtain ⟨n, hn'⟩ := ((hn.map (f a).continuous_toRingHom).eventually_mem
      (ho.mem_nhds h0)).exists
    have hn'' : (f a).toRingHom (t ^ n) ∈ V'' := by rw [map_pow]; exact hn'
    have hz : (0 : S.carrier) ∈ (ht.unit ^ n) • (S.plus : Set S.carrier) :=
      ⟨0, S.plus.zero_mem, smul_zero _⟩
    have hlim := (hx.sub (continuous_const (y := x a))).tendsto a
    simp only [Pi.sub_apply, sub_self] at hlim
    filter_upwards [(hf _).continuousAt.preimage_mem_nhds (ho.mem_nhds hn''),
      hlim.eventually_mem ((S.isOpen_plus.smul _).mem_nhds hz)] with b hb hb'
    obtain ⟨y, hy, he⟩ := hb'
    have he' : t ^ n * y = x b - x a := he
    rw [Set.mem_preimage]
    rw [← he', map_mul]
    exact hm (Set.mul_mem_mul (hsub hb) (T.le_powerBounded ((f b).map_mem_plus _ hy)))
  have h := hd.add ((hf (x a)).tendsto a)
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun b ↦ by rw [map_sub, sub_add_cancel])

private theorem vary (U : UniformTateTest (𝓞 H)) (A : CommAlgCat.FiniteEtale.{0} U.carrier)
    (s : L → (U ⟶ U)) (hs : ∀ r, Continuous fun z ↦ (s z).toRingHom r)
    (p : L → A.obj →+* A.obj) (h : ∀ z r, p z (algebraMap U.carrier A.obj r) =
      algebraMap U.carrier A.obj ((s z).toRingHom r))
    (hc : ∀ x, letI := moduleTopology U.carrier A.obj
               Continuous (fun z ↦ p z x)) (f : L → A.obj)
    (hf : letI := moduleTopology U.carrier A.obj
          Continuous f) :
    letI := moduleTopology U.carrier A.obj
    Continuous (fun z ↦ p z (f z)) := by
  let := moduleTopology U.carrier A.obj
  have := IsModuleTopology.toContinuousAdd U.carrier A.obj
  have : Module.FinitePresentation U.carrier A.obj := .of_finite_of_finitePresentation _ _
  have : Module.Projective U.carrier A.obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, r, j, _, _, hj⟩ := Module.Finite.exists_comp_eq_id_of_projective U.carrier A.obj
  let b (i : Fin n) : C(L, U.carrier) := ⟨fun a ↦ j (f a) i,
    (continuous_apply i).comp ((IsModuleTopology.continuous_of_linearMap j).comp hf)⟩
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    (vary_test s hs _ (b i).continuous).smul (hc (r (Pi.single i 1)))).congr fun a ↦ ?_
  have he : ∑ i, b i a • Pi.single i (1 : U.carrier) = j (f a) := by
    ext t
    simp [Finset.sum_apply, Pi.single_apply, b]
  calc
    _ = p a (r (∑ i, b i a • Pi.single i (1 : U.carrier))) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Algebra.smul_def, Algebra.smul_def, map_mul, h]
      rfl
    _ = _ := by rw [he]; exact congrArg (p a) (LinearMap.congr_fun hj (f a))

end

namespace Chart

variable (C : Chart M B) (Y : W M B)

private structure Lift (C : Chart M B) (Y : W M B) where
  G : OpenSubgroup D.units
  op : D.units → (Y.alg C.U).obj →+* (Y.alg C.U).obj
  cont : ∀ x, letI := moduleTopology C.U.test.carrier (Y.alg C.U).obj
              Continuous fun u ↦ op u x
  one : op 1 = RingHom.id _
  base : ∀ u ∈ G, ∀ b, op u (algebraMap C.U.test.carrier (Y.alg C.U).obj b) =
    algebraMap C.U.test.carrier (Y.alg C.U).obj ((C.act u).φ.toRingHom b)
  mul : ∀ u ∈ G, ∀ v ∈ G, op (u * v) = (op v).comp (op u)

variable [CompactSpace D.units] [TotallyDisconnectedSpace D.units]

private theorem small {s : Set D.units} (h : s ∈ 𝓝 1) :
    ∃ U : OpenSubgroup D.units, (U : Set D.units) ⊆ s := by
  obtain ⟨t, ht, ho, h1⟩ := mem_nhds_iff.mp h
  obtain ⟨U, hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  exact ⟨U.toOpenSubgroup, hu.trans ht⟩

private theorem lift : Nonempty (Lift C Y) := by
  obtain ⟨p, h1, hc, hb⟩ := lift_identity (1 : D.units) C.U.test (Y.alg C.U)
    (fun a ↦ (C.act a).φ.toRingHom) C.cont (by rw [C.one]; rfl)
  obtain ⟨U, hU⟩ := small hb
  have : CompactSpace U := isCompact_iff_compactSpace.mp U.isClosed.isCompact
  let L := U × U
  let := moduleTopology C.U.test.carrier (Y.alg C.U).obj
  let f (z : L) := p (z.1.val * z.2.val)
  let g (z : L) := (p z.2.val).comp (p z.1.val)
  have hcompare : ∀ᶠ z in 𝓝 (1 : L), f z = g z := by
    apply Spread.unique (A := C.U.test.carrier) (1 : L) C.U.test (Y.alg C.U) f g
    · exact fun x ↦ (hc x).comp ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd))
    · intro x
      exact vary C.U.test (Y.alg C.U) (fun z : L ↦ (C.act z.2.val).φ)
        (fun b ↦ (C.cont b).comp (continuous_subtypeVal.comp continuous_snd)) (fun z ↦ p z.2.val)
        (fun z ↦ hU z.2.property) (fun y ↦ (hc y).comp (continuous_subtypeVal.comp continuous_snd))
        (fun z ↦ p z.1.val x) ((hc x).comp (continuous_subtypeVal.comp continuous_fst))
    · refine Eventually.of_forall fun z b ↦ ?_
      dsimp only [f, g, RingHom.comp_apply]
      rw [hU (U.mul_mem z.1.property z.2.property) b, hU z.1.property b, hU z.2.property _,
        C.mul]
      rfl
    · show p (1 * 1) = (p 1).comp (p 1)
      rw [one_mul, h1]; rfl
  rw [show (1 : L) = ((1, 1) : U × U) from rfl, nhds_prod_eq] at hcompare
  obtain ⟨s, hs, t, ht, he⟩ := eventually_prod_iff.mp hcompare
  obtain ⟨G, hG⟩ := small (U.isOpen.isOpenMap_subtypeVal.image_mem_nhds (x := 1) (inter_mem hs ht))
  have hmem : (G : Set D.units) ⊆ U := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := hG hu
    exact v.property
  refine ⟨⟨G, p, hc, h1, fun _ hu ↦ hU (hmem hu), ?_⟩⟩
  intro u hu v hv
  obtain ⟨a, ha, rfl⟩ := hG hu
  obtain ⟨b, hb', rfl⟩ := hG hv
  exact he ha.1 hb'.2

end Chart

section

open Algebra.FormallyUnramified

-- A connected test detects equality on every nonempty specialization.
-- This is the idempotent argument of LocalCompletionRestriction.
/-- On an integral band a finite flat module with zero closed fibre has
rank zero everywhere, by comparison with the generic point. -/
private theorem band_subsingleton {R S L : Type} [CommRing R] [IsDomain R] [CommRing S]
    [Nontrivial S] [Algebra R S] [AddCommGroup L] [Module R L] [Module.Finite R L]
    [Module.Flat R L] [Subsingleton (S ⊗[R] L)] : Subsingleton L := by
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum S))
  have h := congrFun (Module.rankAtStalk_eq_zero_of_subsingleton (R := S) (M := S ⊗[R] L)) q
  rw [Module.rankAtStalk_baseChange, Pi.zero_apply] at h
  apply (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R) (M := L)).mp
  funext p
  let o : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  have ho (r : PrimeSpectrum R) : o ≤ r := (bot_le : (⊥ : Ideal R) ≤ r.asIdeal)
  exact (Module.rankAtStalk_eq_of_le_of_finite_of_flat L (ho p)).symm.trans
    ((Module.rankAtStalk_eq_of_le_of_finite_of_flat L (ho _)).trans h)

/-- The complement of the equalizer of two étale algebra maps is
cut out by an idempotent. Its fibre detects whether it is empty. -/
private theorem band_idempotent {R S A : Type} [CommRing R] [IsDomain R] [CommRing S]
    [Nontrivial S] [Algebra R S] [CommRing A] [Algebra R A] [Algebra.Etale R A]
    [Module.Finite R A] {e : A} (he : IsIdempotentElem e)
    (hz : (1 ⊗ₜ[R] e : S ⊗[R] A) = 0) : e = 0 := by
  let I : Ideal A := Ideal.span {1 - e}
  let L := A ⧸ I
  have : IsLocalization.Away e L :=
    IsLocalization.away_of_isIdempotentElem he Ideal.mk_ker Ideal.Quotient.mk_surjective
  have : Algebra.Etale A L := Algebra.Etale.of_isLocalizationAway e
  have : Algebra.Etale R L := Algebra.Etale.comp R A L
  let q : A →ₐ[R] L := Ideal.Quotient.mkₐ R I
  have : Module.Finite R L := Module.Finite.of_surjective q.toLinearMap
    (Ideal.Quotient.mkₐ_surjective R I)
  have hq : q e = 1 := by
    have h : q (1 - e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)
    rwa [map_sub, map_one, sub_eq_zero, eq_comm] at h
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id R S) q) hz
  rw [Algebra.TensorProduct.map_tmul, map_one, hq, ← Algebra.TensorProduct.one_def, map_zero] at h
  have : Subsingleton (S ⊗[R] L) := subsingleton_of_zero_eq_one h.symm
  have : Subsingleton L := band_subsingleton (R := R) (S := S)
  have hI : 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _ : q 1 = 0)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hI
  have hy := congrArg (e * ·) hx
  rwa [mul_one, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul] at hy

private theorem finite_field_homs {k A C : Type*} [Field k] [CommRing A] [CommRing C]
    [Algebra k A] [Algebra k C] [Module.Finite k A] [Module.Finite k C] [Algebra.Etale k C] :
    Finite (A →ₐ[k] C) := by
  have : IsArtinianRing C := IsArtinianRing.of_finite k _
  have : IsReduced C := Algebra.FormallyUnramified.isReduced_of_field k _
  let e := (IsArtinianRing.equivPi C).restrictScalars k
  let p (m : MaximalSpectrum C) := (Pi.evalAlgHom k _ m).comp e.toAlgHom
  have : ∀ m : MaximalSpectrum C, Finite (A →ₐ[k] C ⧸ m.asIdeal) := fun m ↦ by
    let := Ideal.Quotient.field m.asIdeal
    infer_instance
  exact Finite.of_injective (fun f : A →ₐ[k] C ↦ fun m ↦ (p m).comp f)
    fun _ _ h ↦ AlgHom.ext fun x ↦ e.injective
      (funext fun m ↦ AlgHom.congr_fun (congrFun h m) x)

private theorem detect {R S A P : Type} [CommRing R] [IsDomain R] [CommRing S] [Nontrivial S]
    [Algebra R S] [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    [CommRing P] [Algebra R P] [Algebra.Etale R P]
    (f g : P →ₐ[R] A) (h : ∀ x, (1 ⊗ₜ[R] f x : S ⊗[R] A) = 1 ⊗ₜ[R] g x) : f = g := by
  let j : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  have e : j.comp f = j.comp g := AlgHom.ext h
  apply equalizerIdempotent_eq_one_iff.mp
  apply Eq.symm
  apply sub_eq_zero.mp
  apply band_idempotent (R := R) (S := S) (isIdempotentElem_equalizerIdempotent f g).one_sub
  show j (1 - equalizerIdempotent f g) = 0
  rw [map_sub, map_one, map_equalizerIdempotent, e, equalizerIdempotent_self, sub_self]

private theorem end_finite {R A : Type} [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A] :
    Finite (A →ₐ[R] A) := by
  let K := FractionRing R
  let Z := K ⊗[R] A
  let v (f : A →ₐ[R] A) : Z →ₐ[K] Z := Algebra.TensorProduct.map (AlgHom.id K K) f
  have : Finite (Z →ₐ[K] Z) := finite_field_homs
  exact Finite.of_injective v fun f g e ↦ detect (S := K) f g fun y ↦
    AlgHom.congr_fun e (1 ⊗ₜ[R] y)

end

section

variable {G J P : Type} [CommGroup G] [CommGroup J] [CommRing P]

-- The agreement subgroup is the stabilizer of the identity for the two
-- actions. The discrepancy need not be a homomorphism.
private theorem finite_stabilizer (p q : J → P →+* P)
    (hp : p 1 = RingHom.id _) (hq : q 1 = RingHom.id _)
    (hpm : ∀ a b, p (a * b) = (p b).comp (p a))
    (hqm : ∀ a b, q (a * b) = (q b).comp (q a))
    (hf : (Set.range fun a ↦ (p a).comp (q a⁻¹)).Finite) :
    ∃ S : Subgroup J, S.FiniteIndex ∧ ∀ a ∈ S, p a = q a := by
  have inv (a : J) (h : p a = q a) : p a⁻¹ = q a⁻¹ := by
    have he : (p a).comp (p a⁻¹) = RingHom.id _ := by rw [← hpm, inv_mul_cancel, hp]
    calc
      _ = (q a⁻¹).comp ((p a).comp (p a⁻¹)) := by
        rw [← RingHom.comp_assoc, h, ← hqm, mul_inv_cancel, hq]; rfl
      _ = _ := by rw [he]; rfl
  let S : Subgroup J :=
    { carrier := {a | p a = q a}
      one_mem' := hp.trans hq.symm
      mul_mem' := fun {a b} ha hb ↦ (hpm a b).trans
        ((congrArg₂ RingHom.comp (show p b = q b from hb) (show p a = q a from ha)).trans
          (hqm a b).symm)
      inv_mem' := fun {a} ha ↦ inv a ha }
  let r (a : J) := (p a).comp (q a⁻¹)
  let f (z : J ⧸ S) : Set.range r := ⟨r z.out, z.out, rfl⟩
  have hi (a b : J) (h : r a = r b) : a / b ∈ S := by
    have hw (c) : (r c).comp (q c) = p c := by
      rw [show r c = (p c).comp (q c⁻¹) from rfl, RingHom.comp_assoc, ← hqm, mul_inv_cancel, hq]
      rfl
    have he : p a = (p b).comp (q (a / b)) := by
      rw [← hw a, h, div_eq_mul_inv, hqm]
      rfl
    show p (a / b) = q (a / b)
    rw [div_eq_mul_inv, hpm, he, ← RingHom.comp_assoc, ← hpm, mul_inv_cancel, hp]
    rw [div_eq_mul_inv, RingHom.id_comp]
  have : Finite (Set.range r) := hf
  have : Finite (J ⧸ S) := Finite.of_injective f fun a b h ↦ by
    have hz := (QuotientGroup.eq_iff_div_mem (N := S) (x := a.out) (y := b.out)).mpr
      (hi _ _ (congrArg Subtype.val h))
    exact a.out_eq.symm.trans (hz.trans b.out_eq)
  exact ⟨S, Subgroup.finiteIndex_of_finite_quotient, fun _ h ↦ h⟩

end

namespace Chart

variable {C T : Chart M B} {Y : W M B}

-- Restrict the discrete and lifted actions to their common domain.
-- Their discrepancy is an algebra endomorphism over the identity.
private theorem level (p : Lift C Y) :
    ∃ Δ : Subgroup Γ₀, Δ.FiniteIndex ∧
      ∀ a ∈ Δ, Y.pull (C.arrow a) = p.op a.val := by
  let J := p.G.toSubgroup.comap (Γ₀).subtype
  let ρ (a : J) := Y.pull (C.arrow a.val)
  let τ (a : J) := p.op a.val.val
  have hf : (Set.range fun a ↦ (ρ a).comp (τ a⁻¹)).Finite := by
    have := C.domain
    have : Finite ((Y.alg C.U).obj →ₐ[C.U.test.carrier] (Y.alg C.U).obj) := end_finite
    refine (Set.finite_range (fun l : (Y.alg C.U).obj →ₐ[C.U.test.carrier] (Y.alg C.U).obj ↦
      l.toRingHom)).subset ?_
    rintro _ ⟨u, rfl⟩
    refine ⟨{ toRingHom := (ρ u).comp (τ u⁻¹), commutes' := fun b ↦ ?_ }, rfl⟩
    show Y.pull (C.arrow u.val) (p.op u.val.val⁻¹ (algebraMap C.U.test.carrier (Y.alg C.U).obj b)) = _
    rw [p.base _ (p.G.inv_mem (show u.val.val ∈ p.G from u.property)), pull_base]
    have he := C.mul u.val.val⁻¹ u.val.val
    rw [inv_mul_cancel, C.one] at he
    exact congrArg (algebraMap C.U.test.carrier (Y.alg C.U).obj)
      (congrArg (fun l : C.U.test ⟶ C.U.test ↦ l.toRingHom b) he.symm)
  obtain ⟨S, hS, he⟩ := finite_stabilizer ρ τ (C.arrow_one Y) p.one
    (fun a b ↦ C.arrow_mul Y a.val b.val)
    (fun a b ↦ p.mul _ a.property _ b.property) hf
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  have : p.G.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨S.map J.subtype, ⟨by rw [Subgroup.index_map_subtype]
                               exact mul_ne_zero S.index_ne_zero J.index_ne_zero⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact he a ha

private theorem square (f : Disc C.U T.U) (u : D.units) :
    (C.act u).φ ≫ f.φ = f.φ ≫ (T.act u).φ := by
  let j := (denseMap B).onArrow f
  obtain ⟨a, ha, h⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) _).2 (C.act u) j
  obtain ⟨b, hb, k⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) _).2 j (T.act u)
  exact h.symm.trans ((C.uniq a b (by rw [ha, hb, C.label, T.label, mul_comm])).trans k)

private theorem nearby_square (p : Lift C Y) (q : Lift T Y) (f : Disc C.U T.U) :
    ∀ᶠ u in 𝓝 (1 : D.units), (Y.pull f).comp (p.op u) = (q.op u).comp (Y.pull f) := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  have : TotallyDisconnectedSpace Eˣ :=
    Units.isEmbedding_val₀.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let := moduleTopology C.U.test.carrier (Y.alg C.U).obj
  let := moduleTopology T.U.test.carrier (Y.alg T.U).obj
  apply Spread.unique (A := C.U.test.carrier) 1 T.U.test (Y.alg T.U)
    (fun u ↦ (Y.pull f).comp (p.op u)) (fun u ↦ (q.op u).comp (Y.pull f))
  · exact fun x ↦ (pull_continuous Y f).comp (p.cont x)
  · exact fun x ↦ q.cont _
  · filter_upwards [p.G.isOpen.mem_nhds p.G.one_mem, q.G.isOpen.mem_nhds q.G.one_mem] with u hu hv b
    rw [RingHom.comp_apply, RingHom.comp_apply, p.base _ hu, pull_base, pull_base, q.base _ hv]
    exact congrArg (algebraMap T.U.test.carrier (Y.alg T.U).obj)
      (congrArg (fun l : C.U.test ⟶ T.U.test ↦ l.toRingHom b) (square f u))
  · rw [p.one, q.one, RingHom.comp_id, RingHom.id_comp]

private theorem detect_end (f : Disc C.U T.U) (h : (Y.alg C.U).obj →ₐ[C.U.test.carrier] (Y.alg C.U).obj)
    (he : ∀ x, Y.pull f (h x) = Y.pull f x) : h = AlgHom.id _ _ := by
  have := C.domain
  have := T.domain
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, hh⟩ := Y.cartesian f
  exact detect (S := T.U.test.carrier) h _ fun x ↦ e.injective
    ((hh _).trans ((he x).trans (hh _).symm))

-- The two operators on C agree after pullback to T. Cancel one
-- operator to apply rigidity to a map over the identity of the base.
private theorem propagate (p : Lift C Y) (q : Lift T Y) (f : Disc C.U T.U)
    (a : Γ₀) (ha : a.val ∈ p.G)
    (hs : (Y.pull f).comp (p.op a.val) = (q.op a.val).comp (Y.pull f))
    (hq : Y.pull (T.arrow a) = q.op a.val) :
    Y.pull (C.arrow a) = p.op a.val := by
  have hh : (Y.pull f).comp (Y.pull (C.arrow a)) = (Y.pull (T.arrow a)).comp (Y.pull f) := by
    obtain ⟨j, hj, _⟩ := (arrow_laws (Q := Zv B) _).2 (C.arrow a) f
    exact (C.comp Y _ _ _ hj).symm.trans (C.comp Y _ _ _ (hj.trans (mul_comm _ _)))
  let w := (Y.pull (C.arrow a)).comp (p.op a.val⁻¹)
  have hw (b) : w (algebraMap C.U.test.carrier (Y.alg C.U).obj b) =
      algebraMap C.U.test.carrier (Y.alg C.U).obj b := by
    dsimp only [w, RingHom.comp_apply]
    rw [p.base _ (p.G.inv_mem ha), pull_base]
    have he := C.mul a.val⁻¹ a.val
    rw [inv_mul_cancel, C.one] at he
    exact congrArg (algebraMap C.U.test.carrier (Y.alg C.U).obj)
      (congrArg (fun l : C.U.test ⟶ C.U.test ↦ l.toRingHom b) he.symm)
  let l : (Y.alg C.U).obj →ₐ[C.U.test.carrier] (Y.alg C.U).obj :=
    { toRingHom := w, commutes' := hw }
  have h : (Y.pull f).comp w = Y.pull f := by
    rw [show w = (Y.pull (C.arrow a)).comp (p.op a.val⁻¹) from rfl,
      ← RingHom.comp_assoc, hh, hq, ← hs, RingHom.comp_assoc,
      ← p.mul _ (p.G.inv_mem ha) _ ha, inv_mul_cancel, p.one, RingHom.comp_id]
  have hl : w = RingHom.id _ :=
    congrArg AlgHom.toRingHom (detect_end f l (RingHom.congr_fun h))
  have hh' := congrArg (fun t ↦ RingHom.comp t (p.op a.val)) hl
  dsimp only [w] at hh'
  rw [RingHom.comp_assoc, ← p.mul _ ha _ (p.G.inv_mem ha), mul_inv_cancel, p.one,
    RingHom.comp_id, RingHom.id_comp] at hh'
  exact hh'

end Chart

private theorem finiteEtale_t2 {A : Type} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] (T : CommAlgCat.FiniteEtale.{0} A) :
    letI := moduleTopology A T.obj
    T2Space T.obj := by
  let := moduleTopology A T.obj
  have : Module.FinitePresentation A T.obj := .of_finite_of_finitePresentation _ _
  have : Module.Projective A T.obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨_, _, j, _, hj, _⟩ := Module.Finite.exists_comp_eq_id_of_projective A T.obj
  exact .of_injective_continuous hj (IsModuleTopology.continuous_of_linearMap j)

section

variable {G J P : Type} [CommGroup G] [CommGroup J] [CommRing P]
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P] [T2Space P]

-- Translate the local extension to every coset. The translates coincide
-- on their overlaps because they agree on a dense set there.
private theorem glue (j : J →* G) (hd : DenseRange j) (ρ : J → P →+* P)
    (hm : ∀ a b, ρ (a * b) = (ρ b).comp (ρ a)) (τ : G → P →+* P)
    (hc : ∀ x, Continuous fun a ↦ τ a x)
    (ha : ∀ᶠ a in 𝓝 (1 : G), ∀ b, j b = a → ρ b = τ a) :
    ∃ q : G → P →+* P, (∀ b, q (j b) = ρ b) ∧ ∀ x, Continuous fun a ↦ q a x := by
  obtain ⟨U, hU, ho, h1⟩ := mem_nhds_iff.mp ha
  let s (b : J) := {a : G | a / j b ∈ U}
  let f (b : J) (a : G) := (τ (a / j b)).comp (ρ b)
  have hs (b) : IsOpen (s b) := ho.preimage (continuous_id.div' continuous_const)
  have hf (b x) : Continuous fun a ↦ f b a x :=
    (hc (ρ b x)).comp (continuous_id.div' continuous_const)
  have he (b d) (h : j d ∈ s b) : f b (j d) = ρ d := by
    dsimp only [f]
    rw [← hU h (d / b) (map_div j d b), ← hm, mul_div_cancel]
  have he' (b c a) (hb : a ∈ s b) (hd' : a ∈ s c) (x) : f b a x = f c a x := by
    by_contra hn
    have hn' := (isClosed_eq (hf b x) (hf c x)).isOpen_compl.mem_nhds (x := a) hn
    obtain ⟨d, h, k, l⟩ := hd.mem_nhds (inter_mem hn'
      (inter_mem ((hs b).mem_nhds hb) ((hs c).mem_nhds hd')))
    exact h (RingHom.congr_fun ((he b d k).trans (he c d l).symm) x)
  have hex (a : G) : ∃ b, a ∈ s b :=
    hd.exists_mem_open (ho.preimage (continuous_const.div' continuous_id)) ⟨a, by
      change a / a ∈ U
      rwa [div_self']⟩
  choose b hb using hex
  refine ⟨fun a ↦ f (b a) a, fun d ↦ he _ _ (hb _), fun x ↦ continuous_iff_continuousAt.mpr ?_⟩
  intro a
  exact (hf (b a) x).continuousAt.congr_of_eventuallyEq
    (((hs (b a)).eventually_mem (hb a)).mono fun y hy ↦ he' (b y) _ _ (hb y) hy x)

end

/-- The closure inside the compact unit group of the agreement subgroup. -/
@[expose] def localUnits (Δ : Subgroup Γ₀) : Subgroup D.units :=
  (Δ.map (Γ₀).subtype).topologicalClosure

/-- The dense map to this closure. -/
@[expose] def into (Δ : Subgroup Γ₀) : Δ →* localUnits Δ :=
  ((Γ₀).subtype.comp Δ.subtype).codRestrict _ fun a ↦
    (Δ.map (Γ₀).subtype).le_topologicalClosure (Subgroup.mem_map_of_mem _ a.property)

private theorem into_dense (Δ : Subgroup Γ₀) : DenseRange (into Δ) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  apply closure_mono
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨⟨b, hb⟩, rfl⟩

/-- Continuous operators extending the given pullbacks on a chart. -/
structure Action (Δ : Subgroup Γ₀) (C : Chart M B) (Y : W M B) where
  op : localUnits Δ → (Y.alg C.U).obj →+* (Y.alg C.U).obj
  cont : ∀ x, letI := moduleTopology C.U.test.carrier (Y.alg C.U).obj
              Continuous fun a ↦ op a x
  agrees : ∀ a, op (into Δ a) = Y.pull (C.arrow a.val)

/-- One finite-index subgroup suffices for all charts mapping to T. -/
theorem actions (T : Chart M B) (Y : W M B) :
    ∃ Δ : Subgroup Γ₀, Δ.FiniteIndex ∧
      ∀ C : Chart M B, Nonempty (Disc C.U T.U) → Nonempty (Action Δ C Y) := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  have : TotallyDisconnectedSpace Eˣ :=
    Units.isEmbedding_val₀.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨q⟩ := T.lift Y
  obtain ⟨Δ, hΔ, hag⟩ := Chart.level q
  refine ⟨Δ, hΔ, ?_⟩
  rintro C ⟨f⟩
  obtain ⟨p⟩ := C.lift Y
  let := moduleTopology C.U.test.carrier (Y.alg C.U).obj
  have := finiteEtale_t2 (Y.alg C.U)
  suffices ∀ᶠ a in 𝓝 (1 : localUnits Δ), ∀ b, into Δ b = a →
      Y.pull (C.arrow b.val) = p.op a.val by
    obtain ⟨r, hr, hc⟩ := glue (into Δ) (into_dense Δ) (fun b ↦ Y.pull (C.arrow b.val))
      (fun a b ↦ C.arrow_mul Y a.val b.val) (fun a ↦ p.op a.val)
      (fun x ↦ (p.cont x).comp continuous_subtypeVal) this
    exact ⟨⟨r, hc, hr⟩⟩
  have he := (p.G.isOpen.eventually_mem p.G.one_mem).and (Chart.nearby_square p q f)
  have ht : Tendsto (fun a : localUnits Δ ↦ a.val) (𝓝 1) (𝓝 1) := continuous_subtypeVal.tendsto _
  filter_upwards [ht.eventually he] with a ha b h
  subst a
  exact Chart.propagate p q f b.val ha.1 ha.2 (hag _ b.property)

namespace Action

variable {Δ : Subgroup (D.denseScalars.comap D.units.subtype)} {C T : Chart M B}
  {Y : W M B} (p : Action Δ C Y)

/-- The operators act on the base by the chart action. -/
theorem base (a : localUnits Δ) (r : C.U.test.carrier) :
    p.op a (algebraMap C.U.test.carrier (Y.alg C.U).obj r) =
      algebraMap C.U.test.carrier (Y.alg C.U).obj ((C.act a.val).φ.toRingHom r) := by
  let := moduleTopology C.U.test.carrier (Y.alg C.U).obj
  have := finiteEtale_t2 (Y.alg C.U)
  have := IsModuleTopology.toContinuousAdd C.U.test.carrier (Y.alg C.U).obj
  have hc := IsModuleTopology.continuous_of_linearMap
    (Algebra.linearMap C.U.test.carrier (Y.alg C.U).obj)
  refine (into_dense Δ).induction_on a (isClosed_eq (p.cont _)
    (hc.comp ((C.cont r).comp continuous_subtypeVal))) fun b ↦ ?_
  rw [p.agrees, pull_base]
  rfl

/-- The cocycle extends by density in each variable. -/
theorem mul (a b : localUnits Δ) : p.op (a * b) = (p.op b).comp (p.op a) := by
  let := moduleTopology C.U.test.carrier (Y.alg C.U).obj
  have := finiteEtale_t2 (Y.alg C.U)
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply]
  refine (into_dense Δ).induction_on b (isClosed_eq
    ((p.cont x).comp (continuous_const.mul continuous_id)) (p.cont (p.op a x))) fun d ↦ ?_
  rw [p.agrees d]
  refine (into_dense Δ).induction_on a (isClosed_eq
    ((p.cont x).comp (continuous_id.mul continuous_const))
    ((pull_continuous Y (C.arrow d.val)).comp (p.cont x))) fun e ↦ ?_
  rw [← map_mul, p.agrees, p.agrees]
  exact RingHom.congr_fun (C.arrow_mul Y e.val d.val) x

/-- The extensions commute with every discrete restriction between charts. -/
theorem natural (q : Action Δ T Y) (f : Disc C.U T.U) (a : localUnits Δ) :
    (Y.pull f).comp (p.op a) = (q.op a).comp (Y.pull f) := by
  let := moduleTopology C.U.test.carrier (Y.alg C.U).obj
  let := moduleTopology T.U.test.carrier (Y.alg T.U).obj
  have := finiteEtale_t2 (Y.alg T.U)
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply]
  refine (into_dense Δ).induction_on a (isClosed_eq
    ((pull_continuous Y f).comp (p.cont x)) (q.cont _)) fun b ↦ ?_
  rw [p.agrees, q.agrees]
  obtain ⟨j, hj, _⟩ := (arrow_laws (Q := Zv B) _).2 (C.arrow b.val) f
  exact RingHom.congr_fun ((C.comp Y _ _ _ hj).symm.trans
    (C.comp Y f (T.arrow b.val) j (hj.trans (mul_comm _ _)))) x

end Action

end Masullo.PartIV.Chapter1.IntermediateQuotient.Spread
