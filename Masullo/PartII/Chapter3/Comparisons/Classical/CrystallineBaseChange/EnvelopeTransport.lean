module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.Envelope
public import StacksFrontier.AlgebraicGeometry.Crystalline.EnvelopeFunctoriality
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.PresentationMorphism07Q9

/-! Completed divided power envelopes along an isomorphism of affine crystalline situations. -/

public section

noncomputable section

open CategoryTheory Crystalline MvPolynomial DividedPowers

universe u

namespace Masullo.ADIV.PrimeComparison.EnvelopeTransport

variable {s t : AffineCrystallineSituation.{u, u}} {ι : Type u}

/-- A morphism of situations together with presentations in the same variables which it matches. -/
structure Matched (σ : AffineCrystallineSituation.Hom s t)
    (f : MvPolynomial ι s.A →ₐ[s.A] s.C) (g : MvPolynomial ι t.A →ₐ[t.A] t.C) : Prop where
  prime : s.p = t.p
  coords (i : ι) : g (X i) = σ.target (f (X i))

section Map

variable {σ : AffineCrystallineSituation.Hom s t}
  {f : MvPolynomial ι s.A →ₐ[s.A] s.C} {g : MvPolynomial ι t.A →ₐ[t.A] t.C}

theorem matched_square (h : Matched σ f g) : g.toRingHom.comp (MvPolynomial.map σ.base.toRingHom) =
    σ.target.comp f.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change g (MvPolynomial.map _ (C a)) = σ.target (f (C a))
    rw [map_C, ← algebraMap_eq, ← algebraMap_eq, g.commutes, f.commutes]
    exact (RingHom.congr_fun σ.commutes a).symm
  · intro i
    change g (MvPolynomial.map _ (X i)) = σ.target (f (X i))
    rw [map_X, h.coords]

/-- The induced map of envelopes, before completion. -/
private def envMap (h : Matched σ f g) (n : ℕ) :
    DPMorphism (tensorPowerEnvelope s f n).object.dividedPowers
      (tensorPowerEnvelope t g n).object.dividedPowers :=
  tensorPowerEnvelopeMapOver σ f g (MvPolynomial.map σ.base.toRingHom) (matched_square h) n

private theorem envMap_poly (h : Matched σ f g) (n : ℕ) (q : MvPolynomial (Fin (n + 1) × ι) s.A) :
    (envMap h n).toRingHom ((tensorPowerEnvelope s f n).algebraMap.toRingHom q) =
      (tensorPowerEnvelope t g n).algebraMap.toRingHom (MvPolynomial.map σ.base.toRingHom q) := by
  refine (tensorPowerEnvelopeMapOver_polynomial σ f g _ (matched_square h) n q).trans
    (congrArg _ (RingHom.congr_fun (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_) q))
  · exact (tensorPowerRingHom_C σ _ n a).trans (map_C _ _).symm
  · rw [map_X]
    simp [tensorPowerRingHom, mvPolynomialCoprojection]

private theorem le_completion (h : Matched σ f g) (n : ℕ) :
    Ideal.map (envMap h n).toRingHom (pAdicIdeal (A := (tensorPowerEnvelope s f n).object) s.p) ≤
      pAdicIdeal (A := (tensorPowerEnvelope t g n).object) t.p :=
  h.prime ▸ map_pAdicIdeal_le s.p (envMap h n).toRingHom

/-- The induced map of completed envelopes. -/
def completedMap (h : Matched σ f g) (hf : Function.Surjective f) (hg : Function.Surjective g) (n : ℕ) :
    pAdicCompletedTensorPowerEnvelope s f hf n →+* pAdicCompletedTensorPowerEnvelope t g hg n :=
  adicCompletionRingMap (envMap h n).toRingHom (le_completion h n)

theorem completedMap_poly (h : Matched σ f g) (hf : Function.Surjective f) (hg : Function.Surjective g) (n : ℕ)
    (q : MvPolynomial (Fin (n + 1) × ι) s.A) :
    completedMap h hf hg n (tensorPowerEnvelopeMap s f hf n q) =
      tensorPowerEnvelopeMap t g hg n (MvPolynomial.map σ.base.toRingHom q) :=
  (adicCompletionRingMap_of _ (le_completion h n) _).trans
    (congrArg (AdicCompletion.of _ _) (envMap_poly h n q))

theorem completedMap_scalar (h : Matched σ f g) (hf : Function.Surjective f) (hg : Function.Surjective g) (n : ℕ)
    (a : s.A) : completedMap h hf hg n (algebraMap s.A _ a) = algebraMap t.A _ (σ.base a) := by
  have h₁ : tensorPowerEnvelopeMap s f hf n (C a) = algebraMap s.A _ a :=
    congrArg (algebraMap (tensorPowerEnvelope s f n).object _)
      (RingHom.congr_fun (tensorPowerEnvelope s f n).algebraMap_comp a)
  have h₂ : tensorPowerEnvelopeMap t g hg n (C (σ.base a)) = algebraMap t.A _ (σ.base a) :=
    congrArg (algebraMap (tensorPowerEnvelope t g n).object _)
      (RingHom.congr_fun (tensorPowerEnvelope t g n).algebraMap_comp (σ.base a))
  exact (congrArg _ h₁.symm).trans ((completedMap_poly h hf hg n (C a)).trans
    ((congrArg _ (map_C _ _)).trans h₂))

private theorem completion_comp {R T U : Type*} [CommRing R] [CommRing T] [CommRing U] {p q r : ℕ}
    (e₁ : p = q) (e₂ : q = r) (a : R →+* T) (b : T →+* U)
    (ha : Ideal.map a (pAdicIdeal (A := R) p) ≤ pAdicIdeal (A := T) q)
    (hb : Ideal.map b (pAdicIdeal (A := T) q) ≤ pAdicIdeal (A := U) r)
    (hc : Ideal.map (b.comp a) (pAdicIdeal (A := R) p) ≤ pAdicIdeal (A := U) r) :
    (adicCompletionRingMap b hb).comp (adicCompletionRingMap a ha) =
      adicCompletionRingMap (b.comp a) hc := by
  subst e₁ e₂
  exact (adicCompletionRingMap_comp p a b).symm

private theorem completion_congr {R T : Type*} [CommRing R] [CommRing T] {I : Ideal R}
    {J : Ideal T} {a b : R →+* T} (e : a = b) (ha : I.map a ≤ J) (hb : I.map b ≤ J) :
    adicCompletionRingMap a ha = adicCompletionRingMap b hb := by
  subst e
  rfl

/-- The maps of completed envelopes commute with the cosimplicial structure maps. -/
theorem completedMap_natural (h : Matched σ f g) (hf : Function.Surjective f) (hg : Function.Surjective g)
    {n m : SimplexCategory} (φ : n ⟶ m) (x : pAdicCompletedTensorPowerEnvelope s f hf n.len) :
    completedMap h hf hg m.len (((cosimplicialEnvelopeRing s f hf).map φ).hom x) =
      ((cosimplicialEnvelopeRing t g hg).map φ).hom (completedMap h hf hg n.len x) := by
  have e : (envMap h m.len).toRingHom.comp (envelopeReindex s f φ).val.toRingHom =
      (envelopeReindex t g φ).val.toRingHom.comp (envMap h n.len).toRingHom := by
    ext y
    exact DFunLike.congr_fun (tensorPowerEnvelopeMapOver_comp_envelopeReindex σ f g _
      (matched_square h) φ) y
  have h₁ := (map_pAdicIdeal_le s.p ((envMap h m.len).toRingHom.comp
    (envelopeReindex s f φ).val.toRingHom)).trans
      (le_of_eq (congrArg (fun p ↦ pAdicIdeal (A := (tensorPowerEnvelope t g m.len).object) p) h.prime))
  have h₂ := e ▸ h₁
  exact RingHom.congr_fun ((completion_comp rfl h.prime _ _ _ (le_completion h m.len) h₁).trans
    ((completion_congr e h₁ h₂).trans
      (completion_comp h.prime rfl _ _ (le_completion h n.len) _ h₂).symm)) x

end Map

section Inverse

variable {σ : AffineCrystallineSituation.Hom s t} {τ : AffineCrystallineSituation.Hom t s}
  {f : MvPolynomial ι s.A →ₐ[s.A] s.C} {g : MvPolynomial ι t.A →ₐ[t.A] t.C}

private theorem envMap_inverse (h : Matched σ f g) (k : Matched τ g f)
    (hb : ∀ a, τ.base (σ.base a) = a) (n : ℕ) :
    (envMap k n).toRingHom.comp (envMap h n).toRingHom = RingHom.id _ := by
  let E := tensorPowerEnvelope s f n
  have hp (q : MvPolynomial (Fin (n + 1) × ι) s.A) :
      ((envMap k n).comp (envMap h n)).toRingHom (E.algebraMap.toRingHom q) =
        E.algebraMap.toRingHom q := by
    refine (congrArg (envMap k n).toRingHom (envMap_poly h n q)).trans
      ((envMap_poly k n _).trans (congrArg E.algebraMap.toRingHom ?_))
    rw [MvPolynomial.map_map]
    exact (congrArg (fun r ↦ MvPolynomial.map r q)
      (show τ.base.toRingHom.comp σ.base.toRingHom = RingHom.id _ from RingHom.ext hb)).trans
        (MvPolynomial.map_id q)
  have e : (envMap k n).comp (envMap h n) = DPMorphism.id _ := by
    refine envelopeHom_ext E E.object _ _ ?_ (RingHom.ext hp)
    apply DPMorphism.ext
    funext a
    have ha : E.algebraMap.toRingHom (C a) = E.structureMap a :=
      RingHom.congr_fun E.algebraMap_comp a
    exact (congrArg _ ha.symm).trans ((hp (C a)).trans ha)
  ext y
  exact DFunLike.congr_fun e y

theorem completedMap_inverse (h : Matched σ f g) (k : Matched τ g f)
    (hb : ∀ a, τ.base (σ.base a) = a)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (n : ℕ)
    (x : pAdicCompletedTensorPowerEnvelope s f hf n) :
    completedMap k hg hf n (completedMap h hf hg n x) = x := by
  have h₁ := (map_pAdicIdeal_le s.p ((envMap k n).toRingHom.comp (envMap h n).toRingHom))
  exact RingHom.congr_fun ((completion_comp h.prime k.prime _ _ (le_completion h n)
    (le_completion k n) h₁).trans ((completion_congr (envMap_inverse h k hb n) h₁
      (map_pAdicIdeal_le s.p _)).trans (adicCompletionRingMap_id s.p))) x

/-- An isomorphism of situations induces isomorphisms of completed envelopes. -/
@[expose] def completedEquiv (h : Matched σ f g) (k : Matched τ g f)
    (hb : ∀ a, τ.base (σ.base a) = a) (hc : ∀ a, σ.base (τ.base a) = a)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (n : ℕ) :
    pAdicCompletedTensorPowerEnvelope s f hf n ≃+* pAdicCompletedTensorPowerEnvelope t g hg n :=
  RingEquiv.ofRingHom (completedMap h hf hg n) (completedMap k hg hf n)
    (RingHom.ext (completedMap_inverse k h hc hg hf n))
    (RingHom.ext (completedMap_inverse h k hb hf hg n))

theorem completedEquiv_apply (h : Matched σ f g) (k : Matched τ g f)
    (hb : ∀ a, τ.base (σ.base a) = a) (hc : ∀ a, σ.base (τ.base a) = a)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (n : ℕ)
    (x : pAdicCompletedTensorPowerEnvelope s f hf n) :
    completedEquiv h k hb hc hf hg n x = completedMap h hf hg n x := by
  rfl

end Inverse

end Masullo.ADIV.PrimeComparison.EnvelopeTransport
