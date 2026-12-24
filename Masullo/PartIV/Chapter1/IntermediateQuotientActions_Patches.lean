module

public import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Bands
import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Patches_Imports

/-! Complete IV.1.8.2–3, pp. 398–399. Comparing two covers on annular patches. -/

public section

noncomputable section
namespace Masullo.PartIV.Chapter1.IntermediateQuotient.ComparisonBands

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open scoped TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
  {B : Base D} {a : Generator D} {t : TowerParameter D.w M}

section Pull

variable {T Y : Cover M (cyclic a B)} {W Z : X M B}

/-- A comparison of the two section algebras induces one along any cyclic arrow. -/
theorem induced (f : Arrow (cyclic a B) W Z)
    (e : (Y.alg W).obj ≃ₐ[W.test.carrier] (T.alg W).obj) :
    ∃ d : (Y.alg Z).obj ≃ₐ[Z.test.carrier] (T.alg Z).obj, ∀ x, d (Y.pull f x) = T.pull f (e x) := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨b, hb⟩ := Y.descent.cartesian f
  obtain ⟨c, hc⟩ := T.descent.cartesian f
  refine ⟨b.symm.trans ((Algebra.TensorProduct.congr
    (AlgEquiv.refl : Z.test.carrier ≃ₐ[Z.test.carrier] Z.test.carrier) e).trans c), fun x ↦ ?_⟩
  rw [AlgEquiv.trans_apply, ← hb, AlgEquiv.symm_apply_apply, AlgEquiv.trans_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  exact hc (e x)

/-- A cyclic pullback is semilinear on sections. -/
private theorem pull_smul (T : Cover M (cyclic a B)) (f : Arrow (cyclic a B) W Z)
    (r : W.test.carrier) (x : (T.alg W).obj) :
    T.pull f (r • x) = f.φ.toRingHom r • T.pull f x := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := T.descent.cartesian f
  rw [← he, ← he, ← map_smul]
  calc
    _ = e ((r • (1 : Z.test.carrier)) ⊗ₜ[W.test.carrier] x) := congrArg e (TensorProduct.tmul_smul _ _ _)
    _ = _ := by rw [Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl

/-- On a cartesian pullback it suffices to check equality on pulled-back sections. -/
theorem pull_ext (Y : Cover M (cyclic a B)) (f : Arrow (cyclic a B) W Z)
    {A : Type} [CommRing A] {φ ψ : (Y.alg Z).obj →+* A}
    (h : ∀ x, φ (Y.pull f x) = ψ (Y.pull f x))
    (hb : ∀ r : Z.test.carrier, φ (algebraMap _ _ r) = ψ (algebraMap _ _ r)) :
    ∀ x, φ x = ψ x := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨b, hb'⟩ := Y.descent.cartesian f
  intro x
  obtain ⟨w,rfl⟩ := b.surjective x
  induction w using TensorProduct.inductionOn with
  | tmul r x =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, hb', Algebra.smul_def, map_mul, map_mul, hb, h]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Pullback on the cover algebra restricts to the given map on its base ring. -/
theorem pull_base (T : Cover M (cyclic a B)) (f : Arrow (cyclic a B) W Z)
    (r : W.test.carrier) : T.pull f (algebraMap _ _ r) = algebraMap _ _ (f.φ.toRingHom r) := by
  simpa only [Algebra.smul_def, map_one, mul_one] using pull_smul T f r 1

end Pull

section Gluing

variable {T Y : Cover M (cyclic a B)} {W Z V : X M B}

private def Compatible (f : Arrow (cyclic a B) W Z)
    (e : (Y.alg W).obj ≃ₐ[W.test.carrier] (T.alg W).obj)
    (d : (Y.alg Z).obj ≃ₐ[Z.test.carrier] (T.alg Z).obj) : Prop :=
  ∀ x, d (Y.pull f x) = T.pull f (e x)

private theorem compatible_comp {e : (Y.alg W).obj ≃ₐ[W.test.carrier] (T.alg W).obj}
    {d : (Y.alg Z).obj ≃ₐ[Z.test.carrier] (T.alg Z).obj}
    {b : (Y.alg V).obj ≃ₐ[V.test.carrier] (T.alg V).obj}
    {f : Arrow (cyclic a B) W Z} {h : Arrow (cyclic a B) Z V}
    (hf : Compatible (Y := Y) (T := T) f e d) (hh : Compatible (Y := Y) (T := T) h d b)
    {j : Arrow (cyclic a B) W V} (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) :
    Compatible (Y := Y) (T := T) j e b := by
  intro x
  rw [Y.descent.composition f h j ha hφ, T.descent.composition f h j ha hφ,
    RingHom.comp_apply, RingHom.comp_apply, hh _, hf _]

private theorem compatible_unique {e : (Y.alg W).obj ≃ₐ[W.test.carrier] (T.alg W).obj}
    {d b : (Y.alg Z).obj ≃ₐ[Z.test.carrier] (T.alg Z).obj}
    {f : Arrow (cyclic a B) W Z} (hd : Compatible (Y := Y) (T := T) f e d)
    (hb : Compatible (Y := Y) (T := T) f e b) : d = b :=
  AlgEquiv.ext (pull_ext Y f (φ := d.toRingEquiv.toRingHom) (ψ := b.toRingEquiv.toRingHom)
    (fun x ↦ (hd x).trans (hb x).symm) (fun r ↦ (d.commutes r).trans (b.commutes r).symm))

private theorem diagram_patch (K : Diagram a t B)
    (e : (Y.alg K.large).obj ≃ₐ[K.large.test.carrier] (T.alg K.large).obj)
    (d : (Y.alg K.band).obj ≃ₐ[K.band.test.carrier] (T.alg K.band).obj)
    (hl : Compatible (Y := Y) (T := T) K.left e d)
    (hr : Compatible (Y := Y) (T := T) K.right e d) (U : Patch a t B) :
    ∃ b : (Y.alg U.test).obj ≃ₐ[U.test.test.carrier] (T.alg U.test).obj,
      ∀ f : Arrow (cyclic a B) K.band U.test, Compatible (Y := Y) (T := T) f d b := by
  choose b hb using fun f : Arrow (cyclic a B) K.band U.test ↦ induced (Y := Y) (T := T) f d
  have he (f h : Arrow (cyclic a B) K.band U.test) (ha : h.a = a.localScalar * f.a) :
      b f = b h := by
    obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := cyclic a B) _).2 K.right f
    obtain ⟨i, hi, hi'⟩ := (arrow_laws (Q := cyclic a B) _).2 K.left h
    have hij : i = j := unique_label a K.unique (by rw [hi, hj, K.one, K.gen, one_mul, ha])
    subst i
    exact compatible_unique (compatible_comp hr (hb f) hj hj') (compatible_comp hl (hb h) hi hi')
  obtain ⟨f⟩ := K.reach U
  exact ⟨b f, fun h ↦ (K.induction _ b he f h).symm ▸ hb h⟩

private theorem patch_naturality (K : Diagram a t B)
    (d : (Y.alg K.band).obj ≃ₐ[K.band.test.carrier] (T.alg K.band).obj)
    (b : ∀ U : Patch a t B, (Y.alg U.test).obj ≃ₐ[U.test.test.carrier] (T.alg U.test).obj)
    (hb : ∀ (U : Patch a t B) (f : Arrow (cyclic a B) K.band U.test),
      Compatible (Y := Y) (T := T) f d (b U))
    {U V : Patch a t B} (h : Arrow (cyclic a B) U.test V.test) :
    Compatible (Y := Y) (T := T) h (b U) (b V) := by
  obtain ⟨f⟩ := K.reach U
  obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := cyclic a B) _).2 f h
  obtain ⟨c,hc⟩ := induced (Y := Y) (T := T) h (b U)
  have he : c = b V := compatible_unique (compatible_comp (hb U f) hc hj hj') (hb V j)
  exact he ▸ hc

/-- Agreement for the two arrows of the diagram gives compatible isomorphisms on
every patch, independent of the choice of arrow from the fundamental band. -/
theorem on_patches (K : Diagram a t B)
    (e : (Y.alg K.large).obj ≃ₐ[K.large.test.carrier] (T.alg K.large).obj)
    (d : (Y.alg K.band).obj ≃ₐ[K.band.test.carrier] (T.alg K.band).obj)
    (hl : ∀ x, d (Y.pull K.left x) = T.pull K.left (e x))
    (hr : ∀ x, d (Y.pull K.right x) = T.pull K.right (e x)) :
    ∃ b : ∀ U : Patch a t B, (Y.alg U.test).obj ≃ₐ[U.test.test.carrier] (T.alg U.test).obj,
      (∀ (U V : Patch a t B) (h : Arrow (cyclic a B) U.test V.test) x,
        b V (Y.pull h x) = T.pull h (b U x)) ∧
      ∀ (U : Patch a t B) (f : Arrow (cyclic a B) K.band U.test) x,
        b U (Y.pull f x) = T.pull f (d x) := by
  choose b hb using diagram_patch (T := T) (Y := Y) K e d hl hr
  exact ⟨b, fun U V h ↦ patch_naturality (T := T) (Y := Y) K d b hb (U := U) (V := V) h, hb⟩

end Gluing

section Detection

open Algebra.FormallyUnramified TauCeti.ValuationSpectrum

-- As in the agreement argument in IntermediateQuotientActions, a nonzero
-- idempotent survives at a valuation of the corresponding closed summand.
private theorem idempotent_visible {U : X M B} {e : U.test.carrier}
    (he : IsIdempotentElem e) (hne : e ≠ 0) : ∃ x : spa U.test.plus, e ∉ supp x.val := by
  let I : Ideal U.test.carrier := Ideal.span {1 - e}
  have hI : ∀ r, r ∈ I ↔ e * r = 0 := by
    intro r
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      rw [← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul]
    · intro hz
      exact ⟨r, by rw [sub_mul, one_mul, hz, sub_zero]⟩
  have hc : IsClosed (I : Set U.test.carrier) := by
    have heq : (I : Set U.test.carrier) = (fun r ↦ e * r) ⁻¹' {0} :=
      Set.ext hI
    rw [heq]
    exact isClosed_singleton.preimage (continuous_const.mul continuous_id)
  have hp : TauCeti.Huber.IsRingOfIntegralElements U.test.plus :=
    ⟨U.test.isOpen_plus, U.test.isIntegrallyClosedIn_plus, U.test.le_powerBounded⟩
  have hq : (spa (U.test.plus.map (Ideal.Quotient.mk I))).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hempty
    have hh := (spa_eq_empty_iff_one_mem_closure_zero (TauCeti.Huber.Pair.quotient ⟨_, hp⟩ I).plus
      (TauCeti.Huber.Pair.quotient ⟨_, hp⟩ I).isRingOfIntegralElements).mp
      (by rwa [TauCeti.Huber.Pair.quotient_plus, spa_integralClosure])
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.mk_mem_closure_zero_iff,
      hc.closure_eq] at hh
    exact hne ((mul_one e).symm.trans ((hI 1).mp hh))
  obtain ⟨x, hx⟩ := hq
  have hmap (r : U.test.carrier) (hr : r ∈ U.test.plus) :
      Ideal.Quotient.mk I r ∈ U.test.plus.map (Ideal.Quotient.mk I) :=
    Subring.mem_map.mpr ⟨r, hr, rfl⟩
  let j := spaComap (Ideal.Quotient.mk I) continuous_quotient_mk' U.test.plus
    (U.test.plus.map (Ideal.Quotient.mk I)) hmap
  let z := j ⟨x, hx⟩
  have hz : z ∈ Subtype.val ⁻¹' {v : TauCeti.ValuationSpectrum U.test.carrier | I ≤ v.supp} :=
    range_spaComap_quotientMk I U.test.plus ▸ Set.mem_range_self (f := j) ⟨x, hx⟩
  refine ⟨z, fun h ↦ ?_⟩
  have hm : 1 - e ∈ supp z.val := hz (Ideal.mem_span_singleton_self (1 - e))
  have h' := (supp z.val).add_mem hm h
  rw [sub_add_cancel] at h'
  exact (inferInstance : (supp z.val).IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr h')

-- A finite projective module on a connected band vanishes if it vanishes
-- at one prime. The adic points see all clopen subsets of the prime spectrum.
private theorem zero_of_rank_zero {W : X M B} [ConnectedSpace (spa W.test.plus)]
    (P : Type) [AddCommGroup P] [Module W.test.carrier P]
    [Module.Flat W.test.carrier P] [Module.FinitePresentation W.test.carrier P]
    (z : spa W.test.plus) (hz : Module.rankAtStalk P (suppFun z.val) = 0) : Subsingleton P := by
  have hc := (Module.isLocallyConstant_rankAtStalk (R := W.test.carrier) (M := P)).isClopen_fiber 0
  have hall := (hc.preimage (continuous_suppFun.comp
    (continuous_subtypeVal (p := fun x ↦ x ∈ spa W.test.plus)))).eq_univ ⟨z, hz⟩
  apply (Module.rankAtStalk_eq_zero_iff_subsingleton (R := W.test.carrier)).mp
  funext p
  by_contra hp
  obtain ⟨e, he, hW⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hc.compl
  have hne : e ≠ 0 := fun h ↦ (show p ∈ (PrimeSpectrum.basicOpen e : Set _) from hW ▸ hp)
    (h.symm ▸ p.asIdeal.zero_mem)
  obtain ⟨x, hx⟩ := idempotent_visible (U := W) he hne
  have hx' : suppFun x.val ∈ (PrimeSpectrum.basicOpen e : Set _) := by
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, suppFun_asIdeal]
    exact hx
  rw [← hW] at hx'
  exact hx' (show x ∈ _ from hall.symm ▸ Set.mem_univ x)

private theorem zero_after_pull {R S A C : Type} [CommRing R] [CommRing S]
    [CommRing A] [CommRing C] [Algebra R A] [Algebra R S] [Algebra S C]
    (b : S ⊗[R] A ≃ₐ[S] C) (d : A) (hd : b (1 ⊗ₜ d) = 1) :
    Subsingleton (S ⊗[R] (A ⧸ Ideal.span {d})) := by
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R := R) S A S (Ideal.span {d})
  apply subsingleton_of_zero_eq_one
  apply e.injective
  rw [map_zero, map_one, eq_comm]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have h : (1 ⊗ₜ[R] d : S ⊗[R] A) = 1 := b.injective (hd.trans (map_one b).symm)
  rw [← h]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self d)

private theorem idempotent_of_pull {W Z : X M B} [ConnectedSpace (spa W.test.plus)]
    (T : Cover M (cyclic a B)) (j : Arrow (cyclic a B) W Z) (z : spa Z.test.plus)
    (d : (T.alg W).obj) (hd : IsIdempotentElem d) (hj : T.pull j d = 1) : d = 1 := by
  let A := (T.alg W).obj
  let P := A ⧸ Ideal.span {d}
  have : IsLocalization.Away (1 - d) P :=
    IsLocalization.away_of_isIdempotentElem hd.one_sub
      (by
        change RingHom.ker (Ideal.Quotient.mk (Ideal.span {d})) = Ideal.span {1 - (1 - d)}
        rw [sub_sub_cancel]
        exact Ideal.mk_ker)
      Ideal.Quotient.mk_surjective
  have : Algebra.Etale A P := Algebra.Etale.of_isLocalizationAway (1 - d)
  have : Algebra.Etale W.test.carrier P := Algebra.Etale.comp W.test.carrier A P
  have : Module.FinitePresentation W.test.carrier P :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  let := j.φ.toRingHom.toAlgebra
  obtain ⟨b,hb⟩ := T.descent.cartesian j
  have : Subsingleton (Z.test.carrier ⊗[W.test.carrier] P) :=
    zero_after_pull b d ((hb d).trans hj)
  have hr := congrFun (Module.rankAtStalk_eq_zero_of_subsingleton
    (R := Z.test.carrier) (M := Z.test.carrier ⊗[W.test.carrier] P)) (suppFun z.val)
  rw [Module.rankAtStalk_baseChange] at hr
  have : Subsingleton P := zero_of_rank_zero (W := W) P (AtlasTools.testComap j.φ z)
    ((congrArg (Module.rankAtStalk P) (suppFun_comap j.φ.toRingHom z.val)).trans hr)
  have h : (Ideal.Quotient.mk (Ideal.span {d})) 1 = 0 := Subsingleton.elim _ _
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hh := congrArg (d * ·) hw
  rw [← mul_assoc, hd.eq, mul_one] at hh
  exact hh.trans hw.symm

/-- Two maps into the cover algebra of a connected band agree as soon as
they agree after restriction to a test with a point. -/
theorem detect {W Z : X M B} [ConnectedSpace (spa W.test.plus)]
    (T : Cover M (cyclic a B)) (j : Arrow (cyclic a B) W Z) (z : spa Z.test.plus)
    {R P : Type} [CommRing R] [CommRing P] [Algebra R P] [Algebra.Etale R P]
    (r : R →+* W.test.carrier) (f h : P →+* (T.alg W).obj)
    (hf : ∀ x, f (algebraMap _ _ x) = algebraMap _ _ (r x))
    (hh : ∀ x, h (algebraMap _ _ x) = algebraMap _ _ (r x))
    (he : ∀ x, T.pull j (f x) = T.pull j (h x)) : ∀ x, f x = h x := by
  let : Algebra R (T.alg W).obj := ((algebraMap _ _).comp r).toAlgebra
  let : Algebra R (T.alg Z).obj := ((T.pull j).comp (algebraMap R (T.alg W).obj)).toAlgebra
  let k : (T.alg W).obj →ₐ[R] (T.alg Z).obj := { T.pull j with commutes' := fun _ ↦ rfl }
  let f' : P →ₐ[R] (T.alg W).obj := { f with commutes' := hf }
  let h' : P →ₐ[R] (T.alg W).obj := { h with commutes' := hh }
  suffices f' = h' from AlgHom.congr_fun this
  rw [← equalizerIdempotent_eq_one_iff]
  apply idempotent_of_pull T j z _ (isIdempotentElem_equalizerIdempotent f' h')
  change k (equalizerIdempotent f' h') = 1
  rw [map_equalizerIdempotent, equalizerIdempotent_eq_one_iff]
  exact AlgHom.ext he

end Detection

end Masullo.PartIV.Chapter1.IntermediateQuotient.ComparisonBands
