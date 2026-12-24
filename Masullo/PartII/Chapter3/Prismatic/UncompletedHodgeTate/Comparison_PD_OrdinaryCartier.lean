module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Alternate
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_PD_OrdinaryCartier_Imports

/-! Complete Theorem II.3.1.3.1, p. 175. The ordinary de Rham
calculation used in the special fibre of the PD comparison. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
open CategoryTheory HomologicalComplex KaehlerDifferential exteriorPower
open scoped TensorProduct ChangeOfRings

section RelativeCartier
open Masullo.ADIV.PrimeComparison HodgeTateCartier HodgeTateSmoothCartier HodgeTateForms
open MvPolynomial

/-- The power homomorphism for a ring killed by the prime, including the zero ring. -/
private def cartierPower {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
    (h : (p : R) = 0) : R →+* R where
  toFun a := a ^ p
  map_zero' := zero_pow hp.out.ne_zero
  map_one' := one_pow _
  map_mul' _ _ := mul_pow ..
  map_add' a b := by
    obtain ⟨c, hc⟩ := exists_add_pow_prime_eq hp.out a b
    rwa [h, zero_mul, zero_mul, zero_mul, add_zero] at hc

section
variable {S L Z : Type} [CommRing S] [CommRing L] [CommRing Z]
    [Algebra S L] [Algebra S Z] (p : ℕ) [Fact p.Prime]

-- A root algebra over the relative Frobenius source has nilpotent evaluation
-- kernel. Smooth lifting recovers its coefficient ring.
private theorem relative_coeff_injective [Algebra.Smooth S L]
    (hZ : (p : Z) = 0) (g : L →+* Z) (h : Z →ₐ[S] L)
    (hg : ∀ l, h (g l) = l ^ p) (hgh : ∀ z, g (h z) = z ^ p)
    (hgs : ∀ s : S, g (algebraMap S L s) = algebraMap S Z (s ^ p))
    (hgen : ∀ (D : Subring Z), (∀ s : S, algebraMap S Z s ∈ D) →
      (∀ l, g l ∈ D) → D = ⊤) :
    Function.Injective h := by
  classical
  obtain ⟨n, F, hF⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType S L)
  let x : Fin n → L := fun j => F (X j)
  have hx : Algebra.adjoin S (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
    have hh : MvPolynomial.aeval x = F := MvPolynomial.algHom_ext fun j => MvPolynomial.aeval_X x j
    rw [hh]
    exact hF
  let y : Fin n → Z := g ∘ x
  let U := MvPolynomial (Fin n) Z ⧸ rootIdeal p y
  let b := algebraMap Z U
  let ρ (j : Fin n) : U := Ideal.Quotient.mk (rootIdeal p y) (X j)
  obtain ⟨r, hrb, hrx⟩ := HodgeTateForms.substitute p y h.toRingHom x (fun j => (hg (x j)).symm)
  let r' : U →ₐ[S] L :=
    { toRingHom := r, commutes' := fun s => by
        rw [IsScalarTower.algebraMap_apply S Z U]
        exact (hrb (algebraMap S Z s)).trans (h.commutes s) }
  have hr : Function.Surjective r' := by
    rw [← AlgHom.range_eq_top, ← top_le_iff, ← hx]
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact ⟨ρ j, hrx j⟩
  have hU : (p : U) = 0 := (map_natCast b p).symm.trans (by rw [hZ, map_zero])
  have hpw (u : U) : u ^ p = b (g (r u)) := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective u
    induction z using MvPolynomial.induction_on with
    | C z =>
      change b z ^ p = b (g (r (b z)))
      rw [hrb]
      change b z ^ p = b (g (h z))
      rw [hgh, map_pow]
    | add z w hz hw =>
      rw [map_add]
      change cartierPower p hU (_ + _) = _
      rw [map_add]
      rw [show cartierPower p hU (Ideal.Quotient.mk (rootIdeal p y) z) = (Ideal.Quotient.mk (rootIdeal p y) z)^p from rfl,
        show cartierPower p hU (Ideal.Quotient.mk (rootIdeal p y) w) = (Ideal.Quotient.mk (rootIdeal p y) w)^p from rfl,
        hz, hw, r.map_add, g.map_add, b.map_add]
    | mul_X z j hz =>
      rw [map_mul, mul_pow, hz, ← map_pow (Ideal.Quotient.mk _) _ p,
        rootBasis_mk_X_pow, map_mul, hrx, map_mul, map_mul]
      rfl
  have hy : Algebra.adjoin S (Set.range y) = ⊤ := by
    apply top_unique
    intro z _
    have hs : (Algebra.adjoin S (Set.range y)).toSubring = ⊤ := by
      apply hgen _ (fun s => Subalgebra.algebraMap_mem _ s)
      intro l
      have hl : l ∈ Algebra.adjoin S (Set.range x) := by rw [hx]; trivial
      induction hl using Algebra.adjoin_induction with
      | mem l hl =>
        obtain ⟨j,rfl⟩ := hl
        exact Algebra.subset_adjoin ⟨j,rfl⟩
      | algebraMap s =>
        rw [hgs]
        exact Subalgebra.algebraMap_mem _ (s ^ p)
      | add l m _ _ hl hm => rw [map_add]; exact Subalgebra.add_mem _ hl hm
      | mul l m _ _ hl hm => rw [map_mul]; exact Subalgebra.mul_mem _ hl hm
    change z ∈ (Algebra.adjoin S (Set.range y)).toSubring
    rw [hs]
    trivial
  have hftZ : Algebra.FiniteType S Z := ⟨⟨Finset.image y Finset.univ, by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hy⟩⟩
  have hftU : Algebra.FiniteType S U := Algebra.FiniteType.trans hftZ (inferInstance : Algebra.FiniteType Z U)
  have hfg : (RingHom.ker r'.toRingHom).FG := by
    obtain ⟨m, H, hH⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hftU
    have hker := Algebra.FinitePresentation.ker_fg_of_mvPolynomial (r'.comp H) (hr.comp hH)
    have hh : ((RingHom.ker r'.toRingHom).comap H.toRingHom).FG := hker
    have hh' := hh.map H.toRingHom
    rwa [Ideal.map_comap_of_surjective H.toRingHom hH] at hh'
  have hn : IsNilpotent (RingHom.ker r'.toRingHom) := by
    apply hfg.isNilpotent_iff_le_nilradical.mpr
    intro u hu
    have he : r u = 0 := RingHom.mem_ker.mp hu
    exact ⟨p, by rw [hpw, he, map_zero, map_zero]; exact Ideal.zero_mem _⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id S L) r' hr hn
  have hs (l : L) : r (s l) = l := Algebra.FormallySmooth.liftOfSurjective_apply _ _ hr hn l
  have hsg (l : L) : s (h (g l)) = b (g l) := by
    rw [hg, map_pow, hpw, hs]
  have hsa (c : S) : s (h (algebraMap S Z c)) = b (algebraMap S Z c) := by
    rw [h.commutes, s.commutes, IsScalarTower.algebraMap_apply S Z U]
  let D := (s.toRingHom.comp h.toRingHom).eqLocus b
  have hD : D = ⊤ := hgen D hsa hsg
  have hfix (z : Z) : s (h z) = b z := by
    have hz : z ∈ D := by rw [hD]; trivial
    exact hz
  exact fun u v huv => algebraMap_rootIdeal_injective p y
    ((hfix u).symm.trans ((congrArg s huv).trans (hfix v)))
end

section
variable {S C L : Type} [CommRing S] [CommRing C] [CommRing L]
    [Algebra S C] [Algebra S L] (p : ℕ) [Fact p.Prime]
local notation "Z" => C ⊗[S] L

/-- Injectivity of the relative Frobenius on the tensor product of a smooth
algebra with the base via Frobenius. -/
private theorem relativeTensor_injective [Algebra.Smooth S L]
    (hS : (p : S) = 0) (e : C ≃+* S)
    (hc : ∀ s : S, e (algebraMap S C s) = s ^ p) :
    ∃ h : Z →+* L, Function.Injective h ∧
      ∀ c l, h (c ⊗ₜ[S] l) = e c • l ^ p := by
  let g : L →+* Z := (Algebra.TensorProduct.includeRight (R := S) (A := C) (B := L)).toRingHom
  let a : C →+* Z := Algebra.TensorProduct.includeLeftRingHom
  have hL : (p : L) = 0 := (map_natCast (algebraMap S L) p).symm.trans (by rw [hS, map_zero])
  have hZ : (p : Z) = 0 := (map_natCast g p).symm.trans (by rw [hL, map_zero])
  let h : Z →+* L :=
    (Algebra.TensorProduct.lid S L).toRingHom.comp
      (Algebra.TensorProduct.mapRingHom (cartierPower p hS) e.toRingHom (cartierPower p hL)
        (by ext s; exact hc s)
        (by ext s; exact (map_pow (algebraMap S L) s p).symm))
  have ht (c : C) (l : L) : h (c ⊗ₜ[S] l) = e c • l ^ p := by
    change (Algebra.TensorProduct.lid S L) (Algebra.TensorProduct.mapRingHom _ _ _ _ _ _) = _
    rw [Algebra.TensorProduct.mapRingHom_tmul, Algebra.TensorProduct.lid_tmul]
    rfl
  have hg (l : L) : h (g l) = l ^ p := by
    change h (1 ⊗ₜ[S] l) = _
    rw [ht, map_one, one_smul]
  have ha (c : C) : h (a c) = algebraMap S L (e c) := by
    change h (c ⊗ₜ[S] 1) = _
    rw [ht, one_pow, Algebra.smul_def, mul_one]
  have hgs (s : S) : g (algebraMap S L s) = a (e.symm (s ^ p)) := by
    change (1 : C) ⊗ₜ[S] algebraMap S L s = _
    calc
      _ = (s • (1 : C)) ⊗ₜ[S] (1 : L) := by
        rw [TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
      _ = _ := by
        rw [Algebra.smul_def, mul_one]
        change (algebraMap S C s) ⊗ₜ[S] (1 : L) = e.symm (s ^ p) ⊗ₜ[S] (1 : L)
        exact congrArg (fun c : C => c ⊗ₜ[S] (1 : L))
          (e.injective (by rw [hc, e.apply_symm_apply]))
  have hgh (z : Z) : g (h z) = z ^ p := by
    induction z using TensorProduct.inductionOn with
    | tmul c l =>
      rw [ht, Algebra.smul_def, map_mul, map_pow, hgs]
      -- Keep the power of the whole tensor explicit.
      have he : e.symm (e c ^ p) = c ^ p := by rw [map_pow, e.symm_apply_apply]
      rw [he]
      change ((c ^ p) ⊗ₜ[S] (1 : L)) * (1 ⊗ₜ[S] l) ^ p = (c ⊗ₜ[S] l) ^ p
      rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
        one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add u v hu hv =>
      rw [map_add, map_add, hu, hv]
      exact ((cartierPower p hZ).map_add u v).symm
  let a0 : S →+* Z := a.comp e.symm.toRingHom
  let aZ : Algebra S Z := a0.toAlgebra
  let h' : @AlgHom S Z L _ _ _ aZ inferInstance :=
    { toRingHom := h, commutes' := fun s => by
        change h (a (e.symm s)) = algebraMap S L s
        rw [ha, e.apply_symm_apply] }
  have hgen (D : Subring Z) (hD : ∀ s, a0 s ∈ D) (hD' : ∀ l, g l ∈ D) : D = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => exact D.add_mem hu hv
    | tmul c l =>
      have hca := hD (e c)
      change a (e.symm (e c)) ∈ D at hca
      rw [e.symm_apply_apply] at hca
      have he : c ⊗ₜ[S] l = a c * g l := by
        change _ = (c ⊗ₜ[S] 1) * ((1 : C) ⊗ₜ[S] l)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [he]
      exact D.mul_mem hca (hD' l)
  exact ⟨h, @relative_coeff_injective S L Z _ _ _ _ aZ p _ _ hZ g h' hg hgh hgs hgen, ht⟩
end

section
variable {S C L I : Type} [CommRing S] [CommRing C] [CommRing L]
    [Algebra S C] [Algebra S L] [Fintype I]

private theorem tensorPi_reader_injective
    (G : (C ⊗[S] (I → L)) →+ (I → L))
    (h : (C ⊗[S] L) →+* L) (hh : Function.Injective h)
    (hG : ∀ c v i, G (c ⊗ₜ[S] v) i = h (c ⊗ₜ[S] v i)) :
    Function.Injective G := by
  classical
  let E := TensorProduct.piRight S C C (fun _ : I => L)
  have he (z : C ⊗[S] (I → L)) (i : I) : G z i = h (E z i) := by
    induction z using TensorProduct.inductionOn with
    | tmul c v =>
      rw [show E (c ⊗ₜ[S] v) i = c ⊗ₜ[S] v i from rfl]
      exact hG c v i
    | add u v hu hv =>
      rw [map_add, Pi.add_apply, map_add, Pi.add_apply, map_add, hu, hv]
  intro u v huv
  apply E.injective
  funext i
  exact hh ((he u i).symm.trans ((congrFun huv i).trans (he v i)))
end

section
variable {S C L : Type} [CommRing S] [CommRing C] [CommRing L]
    [Algebra S L] [Algebra C L] [Algebra.Smooth S L]
    (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I]
    (f : S →+* C)
local notation "M" => ModuleCat.of S (I → L)
local notation "N" => ModuleCat.of C (I → L)

/-- Coordinatewise relative Frobenius on a finite product of copies of the
smooth algebra, expressed using extension of scalars. -/
private theorem relativePi_reader (hS : (p : S) = 0) (e : C ≃+* S)
    (hf : ∀ s, e (f s) = s ^ p)
    (he : ∀ c, algebraMap C L c = algebraMap S L (e c)) :
    ∃ G : ((ModuleCat.extendScalars f).obj M) →ₗ[C] (I → L),
      Function.Injective G ∧ ∀ v : M, G ((1 : C) ⊗ₜ[S,f] v) = fun i => v i ^ p := by
  have hL : (p : L) = 0 := (map_natCast (algebraMap S L) p).symm.trans (by rw [hS, map_zero])
  let g : M ⟶ (ModuleCat.restrictScalars f).obj N :=
    ModuleCat.ofHom (X := M) (Y := (ModuleCat.restrictScalars f).obj N)
      { toFun := fun v i => v i ^ p
        map_add' := fun v w => funext fun i => (cartierPower p hL).map_add (v i) (w i)
        map_smul' := fun a v => by
          funext i
          change (a • v i)^p = (f a) • (v i ^ p)
          rw [Algebra.smul_def, mul_pow, ← map_pow (algebraMap S L), Algebra.smul_def,
            he, hf] }
  let adj := ModuleCat.extendRestrictScalarsAdj f
  let G := (adj.homEquiv M N).symm g
  have h1 (v : M) : G ((1 : C) ⊗ₜ[S,f] v) = fun i => v i ^ p := by
    have h := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply G v
    change (adj.homEquiv M N G).hom v = _ at h
    rw [show adj.homEquiv M N G = g from (adj.homEquiv M N).apply_symm_apply g] at h
    exact h.symm
  refine ⟨G.hom, ?_, h1⟩
  have hG (c : C) (v : M) : G (c ⊗ₜ[S,f] v) = fun i => (e c) • v i ^ p := by
    have hh := (congrArg G.hom (ModuleCat.ExtendScalars.smul_tmul f c 1 v)).symm.trans
      (G.hom.map_smul c ((1 : C) ⊗ₜ[S,f] v))
    have heq : G.hom (c ⊗ₜ[S,f] v) = c • G.hom ((1 : C) ⊗ₜ[S,f] v) :=
      (congrArg (fun t : C => G.hom (t ⊗ₜ[S,f] v)) (mul_one c).symm).trans hh
    refine heq.trans ?_
    rw [show G.hom ((1 : C) ⊗ₜ[S,f] v) = _ from h1 v]
    funext i
    change c • (v i ^ p) = (e c) • (v i ^ p)
    rw [Algebra.smul_def, Algebra.smul_def, he]
  let aC : Algebra S C := f.toAlgebra
  obtain ⟨h,hh,ht⟩ := @relativeTensor_injective S C L _ _ _ aC _ p _ _ hS e hf
  exact @tensorPi_reader_injective S C L I _ _ _ aC _ _ G.hom.toAddMonoidHom h hh
    (fun c v i => (congrFun (hG c v) i).trans (ht c (v i)).symm)
end

section
variable {B S C L I : Type} [CommRing B] [CommRing S] [CommRing C]
    [CommRing L] [Algebra S L] [Algebra C L]
    (p : ℕ) (q : B →+* S) (f : S →+* C)
    (M : ModuleCat.{0} B) (N : ModuleCat.{0} S)
    (E : (ModuleCat.extendScalars q).obj M ≅ N)
    (H : N →ₗ[S] (I → L)) (J : (I → L) →ₗ[S] N)
local notation "P" => ModuleCat.of S (I → L)

/-- Extend a split coefficient map along Frobenius after the initial
base change. Its composite with the relative Frobenius is injective. -/
private theorem transport_reader (hJ : Function.LeftInverse J H)
    (G : (ModuleCat.extendScalars f).obj P →ₗ[C] (I → L))
    (hG : Function.Injective G)
    (hg : ∀ v : P, G ((1 : C) ⊗ₜ[S,f] v) = fun i => v i ^ p) :
    ∃ A : ((ModuleCat.extendScalars (f.comp q)).obj M) →ₗ[C] (I → L),
      Function.Injective A ∧
      ∀ w : M, A ((1 : C) ⊗ₜ[B,f.comp q] w) = fun i => H (E.hom ((1 : S) ⊗ₜ[B,q] w)) i ^ p := by
  let ext := ModuleCat.extendScalars f
  let e := (ModuleCat.extendScalarsComp q f).app M ≪≫ ext.mapIso E
  let H' : N ⟶ P := ModuleCat.ofHom H
  let J' : P ⟶ N := ModuleCat.ofHom J
  have hHJ : H' ≫ J' = 𝟙 N := ModuleCat.hom_ext (LinearMap.ext hJ)
  have hh : Function.Injective (ext.map H') := by
    apply (show Function.LeftInverse (ext.map J') (ext.map H') from fun v => ?_).injective
    have h : ext.map H' ≫ ext.map J' = 𝟙 _ :=
      (ext.map_comp H' J').symm.trans ((congrArg ext.map hHJ).trans (ext.map_id N))
    exact ConcreteCategory.congr_hom h v
  let A := G.comp ((ext.map H').hom.comp e.hom.hom)
  refine ⟨A, hG.comp (hh.comp ((ModuleCat.mono_iff_injective e.hom).mp inferInstance)), ?_⟩
  intro w
  change G ((ext.map H') (ext.map E.hom ((ModuleCat.extendScalarsComp q f).hom.app M
    ((1 : C) ⊗ₜ[B,f.comp q] w)))) = _
  refine (congrArg (fun z => G (ext.map H' (ext.map E.hom z)))
    (ModuleCat.extendScalarsComp_hom_app_one_tmul q f M w)).trans ?_
  refine (congrArg (fun z => G (ext.map H' z))
    (ModuleCat.ExtendScalars.map_tmul f E.hom 1 ((1 : S) ⊗ₜ[B,q] w))).trans ?_
  exact (congrArg G (ModuleCat.ExtendScalars.map_tmul f H' 1
    (E.hom ((1 : S) ⊗ₜ[B,q] w)))).trans (hg _)
end

local notation "Ω(" S "," L "," n ")" => ⋀[L]^n (KaehlerDifferential S L)
local notation "U(" p "," y ")" => MvPolynomial _ _ ⧸ rootIdeal p y
local notation "X(" p "," y "," i ")" => Ideal.Quotient.mk (rootIdeal p y) (MvPolynomial.X i)

-- The residue calculation below adapts the proof over the prime field in
-- PartI/Chapter3/HodgeTate/PrimePowerRoots/ClassicalCartier.lean. The
-- coefficient map before Frobenius retains a linear left inverse, so it
-- remains injective even when the base is imperfect or nonreduced.
section Read

variable {Z L W : Type} [CommRing Z] [CommRing L] [LinearOrder W] [Fintype W]
    (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
local notation "U" => U(p,y)
local notation "b" => algebraMap Z U
local notation "z" => (0 : W → L)
local notation "T" => U(p,z)
local notation "c" => algebraMap L T

-- Translate each root by a nilpotent variable at the chosen point.
private theorem translate (hz : (p : Z) = 0) (hl : (p : L) = 0) (r : U →+* L)
    (e : T →+* L) (hb : ∀ a : L, e (c a) = a)
    (hx : ∀ i, e (X(p,z,i)) = 0) :
    ∃ f : U →+* T, (∀ a, f (b a) = c (r (b a))) ∧ (∀ a, e (f a) = r a) ∧
      ∀ i a, e (partials p z hl i (f a)) = r (partials p y hz i a) := by
  let v i := c (r (X(p,y,i))) + X(p,z,i)
  have hv (i) : v i ^ p = c (r (b (y i))) := by
    rw [truncated_pow p hl e hb hx, show e (v i) = r (X(p,y,i)) by
      rw [show v i = _ from rfl, map_add, hb, hx, add_zero], ← map_pow, ← map_pow,
      rootBasis_mk_X_pow]
  obtain ⟨f,hf,hv'⟩ := substitute p y ((c).comp (r.comp (b))) v hv
  have hc (a) : f (b a) = c (r (b a)) := hf a
  have he : e.comp f = r := by
    apply root_ext p y
    · intro a
      rw [RingHom.comp_apply, hc, hb]
    · intro i
      rw [RingHom.comp_apply, hv', show v i = _ from rfl, map_add, hb, hx, add_zero]
  have h (a) : e (f a) = r a := RingHom.congr_fun he a
  refine ⟨f,hc,h,fun i a => ?_⟩
  have hi (k) : e (partials p z hl i (f (X(p,y,k)))) =
      r (partials p y hz i (X(p,y,k))) := by
    rw [hv', show v k = _ from rfl, map_add, Derivation.map_algebraMap, zero_add,
      partials_apply, partials_apply]
    simp only [apply_ite e, apply_ite r, map_one, map_zero]
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction w using MvPolynomial.induction_on with
  | C a =>
    change e (partials p z hl i (f (b a))) = r (partials p y hz i (b a))
    rw [hc, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero, map_zero]
  | add g k hg hk =>
    rw [(Ideal.Quotient.mk _).map_add, f.map_add, (partials p z hl i).map_add,
      (partials p y hz i).map_add, e.map_add, r.map_add, hg, hk]
  | mul_X g k hg =>
    rw [(Ideal.Quotient.mk _).map_mul, f.map_mul, Derivation.leibniz,
      Derivation.leibniz, e.map_add, r.map_add]
    simp only [smul_eq_mul, e.map_mul, r.map_mul, h, hg, hi]


private theorem root_read (hz : (p : Z) = 0) (hl : (p : L) = 0) (r : U →+* L) (n : ℕ) :
    ∃ g : Ω(Z,U,n+1) →+ (Set.powersetCard W (n+1) → L),
      (∀ w, g (deRhamDifferential n w) = 0) ∧
      (∀ a : Z, ∀ w, g (a • w) = r (b a) • g w) ∧
      ∀ v : Fin (n+1) → U,
        g (ιMulti U (n+1) (fun i => v i ^ (p-1) • D Z U (v i))) =
          fun s => r (minors (partials p y hz) v s) ^ p := by
  obtain ⟨e, hb, hx⟩ := substitute p z (RingHom.id L) (0 : W → L)
    (fun _ => zero_pow hp.out.ne_zero)
  obtain ⟨f,hf,he,hd⟩ := translate p y hz hl r e hb hx
  have hf' (a : Z) : D L T (f (b a)) = 0 := by rw [hf, Derivation.map_algebraMap]
  let h := mapForms Z L f hf'
  let g := (residueAt p z (n+1)).toAddMonoidHom.comp
    ((wedgeCoefficients p z hl (n+1)).toAddEquiv.toAddMonoidHom.comp (h (n+1)))
  have hg (w) : g w = residueAt p z (n+1) (wedgeCoefficients p z hl (n+1)
      (mapForms Z L f hf' (n+1) w)) := rfl
  refine ⟨g, fun w => ?_, fun a w => ?_, fun v => ?_⟩
  · rw [hg, mapForms_d, ← formDTo_succ p z hl, wedgeCoefficients_formDTo]
    exact residueAt_dTo p z _ hl (partials_apply p z hl) _ _
  · rw [hg, hg, ← IsScalarTower.algebraMap_smul U a w, mapForms_smul, hf, map_smul,
      IsScalarTower.algebraMap_smul, map_smul]
  · rw [hg, mapForms_wedge]
    simp only [map_pow]
    rw [residue_functions p hl e hb hx (fun i => f (v i))]
    funext s
    rw [Module.Basis.equivFun_apply, exteriorPower.basis_repr_apply,
      exteriorPower.ιMultiDual_apply_ιMulti]
    let ρ := (cartierPower p hl).comp r
    change _ = ρ (minors (partials p y hz) v s)
    rw [minors, RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Module.Basis.coord_apply, Pi.basisFun_repr, hd, ρ, RingHom.comp_apply]
    rfl

private theorem read_basis (hz : (p : Z) = 0) (r : U →+* L) (n : ℕ)
    (g : Ω(Z,U,n+1) →+ (Set.powersetCard W (n+1) → L))
    (hs : ∀ a : Z, ∀ w, g (a • w) = r (b a) • g w)
    (hv : ∀ v : Fin (n+1) → U,
        g (ιMulti U (n+1) (fun i => v i ^ (p-1) • D Z U (v i))) =
          fun s => r (minors (partials p y hz) v s) ^ p)
    (a : Set.powersetCard W (n+1) → Z) :
    g (cartierForm p y (n+1) a) = fun s => r (b (a s)) := by
  let u := fun i => X(p,y,i)
  have key (s : Set.powersetCard W (n+1)) :
      g (ιMulti_family U (n+1) (fun i => u i ^ (p-1) • D Z U (u i)) s) =
        Pi.single s 1 := by
    let v := fun i => u (Set.powersetCard.ofFinEmbEquiv.symm s i)
    have he : minors (partials p y hz) v = Pi.single s 1 := by
      rw [← wedgeCoefficients_exact p y _ hz (partials_apply p y hz)]
      exact wedgeCoefficients_dx p y hz _ s
    refine (hv v).trans ?_
    rw [he]
    funext t
    simp only [Pi.single_apply, apply_ite r, map_one, map_zero, ite_pow, one_pow,
      zero_pow hp.out.ne_zero]
  rw [cartierForm, map_sum]
  dsimp only [u] at key
  simp only [hs, key]
  funext s
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro t _ hts
    rw [Pi.smul_apply, Pi.single_eq_of_ne hts.symm, smul_zero]

private theorem read_exact (hz : (p : Z) = 0) (hl : (p : L) = 0) (r : U →+* L)
    (hr : Function.Injective (r.comp (b))) (n : ℕ) :
    ∃ g : Ω(Z,U,n+1) →+ (Set.powersetCard W (n+1) → L),
      (∀ w, deRhamDifferential (n+1) w = 0 →
        (g w = 0 ↔ ∃ η, w = deRhamDifferential n η)) ∧
      (∀ a : Z, ∀ w, g (a • w) = r (b a) • g w) ∧
      ∀ a : Z, ∀ v : Fin (n+1) → U,
        g (a • ιMulti U (n+1) (fun i => v i ^ (p-1) • D Z U (v i))) =
          fun s => r (b a) * r (minors (partials p y hz) v s) ^ p := by
  obtain ⟨g,hg,hs,hv⟩ := root_read p y hz hl r n
  refine ⟨g, fun w hw => ⟨fun h => ?_, ?_⟩, hs, fun a v => ?_⟩
  · have hw' := (congrArg (fun d : Ω(Z,U,n+1) →ₗ[Z] Ω(Z,U,n+2) => d w)
      (formDTo_succ p y hz (n+1))).trans hw
    obtain ⟨a, ⟨η,hη⟩, _⟩ := root_integrate_forms p y _ hz (partials_apply p y hz) _ w hw'
    rw [formDTo_succ] at hη
    rw [hη, map_add, hg, zero_add, read_basis p y hz r n g hs hv] at h
    have ha (s) : a s = 0 := hr ((congrFun h s).trans (map_zero _).symm)
    exact ⟨η, by simpa only [cartierForm, ha, zero_smul, Finset.sum_const_zero, add_zero] using hη⟩
  · rintro ⟨η,rfl⟩
    exact hg η
  · rw [hs, hv]
    rfl

end Read

section Smooth
variable (S : Type) {L : Type} [CommRing S] [CommRing L] [Algebra S L]
private def basic (m : ℕ) (a : L) (v : Fin m → L) : Ω(S,L,m) :=
  a • ιMulti L m (fun i => D S L (v i))

private def cartier (p m : ℕ) (a : L) (v : Fin m → L) : Ω(S,L,m) :=
  a ^ p • ιMulti L m (fun i => v i ^ (p-1) • D S L (v i))

/-- Split coefficient coordinates before Frobenius and a residue map on
closed forms after Frobenius. The two maps agree on Cartier symbols. -/
private theorem readers_succ {Z W : Type} [CommRing Z] [Algebra S Z]
    [LinearOrder W] [Fintype W] (p : ℕ) [Fact p.Prime]
    (hs : (p : S) = 0) (x : W → L) (y : W → Z) (P : RootRetract S p x y) (n : ℕ) :
    ∃ H : Ω(S,L,n+1) →ₗ[S] (Set.powersetCard W (n+1) → L),
      ∃ J : (Set.powersetCard W (n+1) → L) →ₗ[S] Ω(S,L,n+1),
      ∃ G : Ω(S,L,n+1) →ₗ[S] (Set.powersetCard W (n+1) → L),
      Function.LeftInverse J H ∧
      (∀ w, deRhamDifferential (n+1) w = 0 →
        (G w = 0 ↔ ∃ η, w = deRhamDifferential n η)) ∧
      ∀ a v, G (cartier S p (n+1) a v) = fun s => H (basic S (n+1) a v) s ^ p := by
  let U := U(p,y)
  have hl : (p : L) = 0 := (map_natCast (algebraMap S L) p).symm.trans (by rw [hs, map_zero])
  have hσ (s) : D Z U (P.s.toRingHom (algebraMap S L s)) = 0 := by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, P.s.commutes,
      IsScalarTower.algebraMap_apply S Z U, Derivation.map_algebraMap]
  have hr := root_constants p y hs P.generate P.r
  let σ := mapForms S Z P.s.toRingHom hσ
  let ρ := mapForms Z S P.r.toRingHom hr
  let c := wedgeCoefficients p y P.char (n+1)
  obtain ⟨g,hg,hgs,hv⟩ := read_exact p y P.char hl P.r.toRingHom P.r_coeff_injective n
  let H : Ω(S,L,n+1) →ₗ[S] (Set.powersetCard W (n+1) → L) :=
    { toFun := fun w s => P.r (c (σ (n+1) w) s)
      map_add' := by intros; ext; simp only [map_add, Pi.add_apply]
      map_smul' := fun a w => by
        funext i
        change P.r (c (σ (n+1) (a • w)) i) = a • P.r (c (σ (n+1) w) i)
        rw [← algebraMap_smul L a w, mapForms_smul, map_smul, Pi.smul_apply,
          smul_eq_mul, map_mul]
        rw [show P.r (P.s.toRingHom (algebraMap S L a)) = algebraMap S L a from P.r_s _,
          Algebra.smul_def] }
  let E := (rootKaehlerBasis p y P.char).exteriorPower (n+1)
  let J : (Set.powersetCard W (n+1) → L) →ₗ[S] Ω(S,L,n+1) :=
    { toFun := fun w => ∑ i, w i • ρ (n+1) (E i)
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum,
        RingHom.id_apply] }
  let G : Ω(S,L,n+1) →ₗ[S] (Set.powersetCard W (n+1) → L) :=
    { toFun := fun w => g (σ (n+1) w)
      map_add' := by intros; rw [map_add, map_add]
      map_smul' := fun a w => by
        change g (σ (n+1) (a • w)) = a • g (σ (n+1) w)
        rw [← algebraMap_smul L a w, mapForms_smul,
          show P.s.toRingHom (algebraMap S L a) = algebraMap S U a from P.s.commutes a,
          IsScalarTower.algebraMap_apply S Z U,
          IsScalarTower.algebraMap_smul, hgs, ← IsScalarTower.algebraMap_apply S Z U,
          show P.r.toRingHom (algebraMap S U a) = algebraMap S L a from P.r.commutes a]
        exact algebraMap_smul L a (g (σ (n+1) w)) }
  have hH (w s) : H w s = P.r (c (σ (n+1) w) s) := rfl
  have hG (w) : G w = g (σ (n+1) w) := rfl
  refine ⟨H, J, G, fun w => ?_, fun w hw => ?_, ?_⟩
  · change ∑ i, H w i • ρ (n+1) (E i) = w
    calc
      _ = ρ (n+1) (∑ i, E.repr (σ (n+1) w) i • E i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mapForms_smul, hH]
        exact congrArg (fun a => P.r a • ρ (n+1) (E i)) (wedgeCoefficients_apply p y P.char _ _ i)
      _ = ρ (n+1) (σ (n+1) w) := congrArg (ρ (n+1)) (E.sum_repr _)
      _ = w := mapForms_retract S Z _ _ hσ hr P.r_s _ w
  · have h : deRhamDifferential (n+1) (σ (n+1) w) = 0 := by
      rw [← mapForms_d, hw, map_zero]
    rw [hG, hg _ h]
    constructor
    · rintro ⟨η,hη⟩
      exact ⟨ρ n η, (mapForms_retract S Z _ _ hσ hr P.r_s _ w).symm.trans
        ((congrArg (ρ (n+1)) hη).trans (mapForms_d ..))⟩
    · rintro ⟨η,rfl⟩
      exact ⟨σ n η, mapForms_d ..⟩
  · intro a v
    have h (w : Fin (n+1) → L) :
        σ (n+1) (ιMulti L (n+1) (fun i => D S L (w i))) =
          ιMulti U (n+1) (fun i => D Z U (P.s (w i))) := by
      simpa only [one_smul, map_one, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using!
        mapForms_wedge S Z P.s.toRingHom hσ (n+1) (fun _ => 1) w
    have hg' := hv (P.g a) (fun i => P.s (v i))
    have ht : P.s.toRingHom (a ^ p) = algebraMap Z U (P.g a) := P.s_pow a
    rw [hG, cartier, mapForms_smul, ht, IsScalarTower.algebraMap_smul, mapForms_wedge]
    simp only [map_pow, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    refine hg'.trans ?_
    funext i
    rw [hH, basic, mapForms_smul, h, map_smul, Pi.smul_apply, smul_eq_mul, map_mul,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, show P.r (P.s.toRingHom a) = a from P.r_s a,
      mul_pow, P.r_g]
    exact congrArg (fun l : Set.powersetCard W (n+1) → U => a ^ p * P.r (l i) ^ p)
      (wedgeCoefficients_exact p y _ P.char (partials_apply p y P.char)
        (fun j => P.s (v j))).symm

local notation "K" => deRhamComplex S L
/-- The coefficient and residue maps in every degree, including degree zero
where the incoming differential vanishes. -/
private theorem relative_readers [Algebra.Smooth S L] (p : ℕ) [Fact p.Prime]
    (hs : (p : S) = 0) (m : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (H : Ω(S,L,m) →ₗ[S] (I → L))
      (J : (I → L) →ₗ[S] Ω(S,L,m)) (G : Ω(S,L,m) →ₗ[S] (I → L)),
      Function.LeftInverse J H ∧
      (∀ w, deRhamDifferential m w = 0 →
        (G w = 0 ↔ ∃ η, w = (show ↥(Ω(S,L,m)) from ((K).d (m-1) m).hom η))) ∧
      ∀ a v, G (cartier S p m a v) = fun s => H (basic S m a v) s ^ p := by
  cases m with
  | zero =>
    let u := zeroEquiv L Ω[L⁄S]
    let H : Ω(S,L,0) →ₗ[S] (Unit → L) :=
      { toFun := fun w _ => u w
        map_add' := by intros; ext; simp only [map_add, Pi.add_apply]
        map_smul' := fun a w => by funext i; exact (u.restrictScalars S).map_smul a w }
    let J : (Unit → L) →ₗ[S] Ω(S,L,0) :=
      (u.symm.restrictScalars S).toLinearMap.comp (LinearMap.proj ())
    refine ⟨Unit, inferInstance, H, J, H, fun w => u.symm_apply_apply w,
      fun w _ => ?_, fun a v => ?_⟩
    · rw [(K).shape (0-1) 0 (by simp)]
      constructor
      · intro h
        exact ⟨0, u.injective ((congrFun h ()).trans (map_zero u).symm)⟩
      · rintro ⟨η, rfl⟩
        exact map_zero H
    · funext i
      change u _ = u _ ^ p
      simp only [u, cartier, basic, map_smul, zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  | succ n =>
    obtain ⟨m,F,hF⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
      (inferInstance : Algebra.FiniteType S L)
    let x : Fin m → L := fun j => F (X j)
    have hx : Algebra.adjoin S (Set.range x) = ⊤ := by
      rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
      have hh : MvPolynomial.aeval x = F := MvPolynomial.algHom_ext fun j => MvPolynomial.aeval_X x j
      rw [hh]
      exact hF
    obtain ⟨Z, _, _, y, ⟨P⟩⟩ := exists_root_retract S p x hs hx
    obtain ⟨H,J,G,hH,hG,h⟩ := readers_succ S p hs x y P n
    refine ⟨_, inferInstance, H,J,G,hH,fun w hw => ?_,h⟩
    erw [deRhamComplex_d (A := S) (B := L) n]
    exact hG w hw
end Smooth

end RelativeCartier

section

variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]
    (p : ℕ) (f : B →+* B ⧸ Ideal.span {(p : B)})
local notation "k" => B ⧸ Ideal.span {(p : B)}
local notation "q" => Ideal.Quotient.mk (Ideal.span {(p : B)})
local notation "DC" => deRhamComplex B Q
local notation "Y" => Functor.obj (Functor.mapHomologicalComplex (ModuleCat.extendScalars q)
  (ComplexShape.up ℕ)) DC
local notation:max "Src" i:arg => ModuleCat.carrier (Functor.obj (ModuleCat.extendScalars f) (HomologicalComplex.X DC i))

private def ordinarySource (i : ℕ) (w : Q × (Fin i → Q)) : Src i :=
  (1 : k) ⊗ₜ[B,f] (w.1 • ιMulti Q i (fun j => D B Q (w.2 j)))

private def ordinaryWord (i : ℕ) (w : Q × (Fin i → Q)) : (Y).X i :=
  (1 : k) ⊗ₜ[B,q] (w.1^p • ιMulti Q i (fun j => w.2 j^(p-1) • D B Q (w.2 j)))

private def ordinaryLinearSource (i : ℕ) : (Q × (Fin i → Q) →₀ k) →ₗ[k] Src i :=
  Finsupp.linearCombination _ (ordinarySource p f i)

private def ordinaryLinearTarget (i : ℕ) : (Q × (Fin i → Q) →₀ k) →ₗ[k] (Y).opcycles i :=
  ((Y).pOpcycles i).hom.comp (Finsupp.linearCombination _ (ordinaryWord p i))

private theorem extendScalars_span {R S : Type} [CommRing R] [CommRing S]
    (g : R →+* S) {M : ModuleCat.{0} R} {W : Type} (v : W → M)
    (hv : Submodule.span R (Set.range v) = ⊤) :
    let v' : W → ModuleCat.carrier ((ModuleCat.extendScalars g).obj M) :=
      fun w => (1 : S) ⊗ₜ[R,g] v w
    Submodule.span S (Set.range v') = ⊤ := by
  let N := (ModuleCat.extendScalars g).obj M
  let v' : W → N := fun w => (1 : S) ⊗ₜ[R,g] v w
  let P : Submodule S N := Submodule.span S (Set.range v')
  let A := ModuleCat.of S (N ⧸ P)
  let qM : N ⟶ A := ConcreteCategory.ofHom (C := ModuleCat S) (X := N) («Y» := A) P.mkQ
  let adj := ModuleCat.extendRestrictScalarsAdj g
  have hq : qM = 0 := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    have h : (adj.homEquiv M A qM).hom = 0 := by
      apply LinearMap.ext_on hv
      rintro _ ⟨w,rfl⟩
      rw [LinearMap.zero_apply]
      have hzero : P.mkQ (v' w) = 0 :=
        (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span ⟨w,rfl⟩)
      exact (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply qM (v w)).trans hzero
    exact DFunLike.congr_fun h m
  apply top_unique
  intro z _
  exact (Submodule.Quotient.mk_eq_zero P).mp (ConcreteCategory.congr_hom hq z)

private theorem ordinarySource_surjective (i : ℕ) :
    Function.Surjective (ordinaryLinearSource (Q := Q) p f i) := by
  rw [ordinaryLinearSource, ← span_range_eq_top_iff_surjective_finsuppLinearCombination]
  let v : Q × (Fin i → Q) → (DC).X i :=
    fun w => w.1 • ιMulti Q i (fun j => D B Q (w.2 j))
  have h : Set.range v = Set.range (fun w : Fin (i+1) → Q =>
      w 0 • ιMulti Q i (fun j => D B Q (w j.succ))) := by
    ext w
    constructor
    · rintro ⟨⟨b,w⟩,rfl⟩
      exact ⟨Fin.cons b w, by simp only [v, Fin.cons_zero, Fin.cons_succ]⟩
    · rintro ⟨w,rfl⟩
      exact ⟨(w 0, Fin.tail w), rfl⟩
  have hv : Submodule.span B (Set.range v) = ⊤ := by
    rw [h]
    exact Crystalline.span_range_smul_ιMulti_eq_top
      (R := B) (D B Q) (span_range_derivation B Q) i
  exact extendScalars_span f v hv

attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "T" => k ⊗[B] Q
local notation:max "Ψ" i:arg => mapTower (S := T) i (KaehlerDifferential.map B k Q T)

private theorem ordinary_change_spec :
    (∀ i, IsBaseChange k ((Ψ i).restrictScalars B)) ∧
    ∀ (i : ℕ) (ω : ⋀[Q]^i Ω[Q⁄B]), Ψ (i+1) (deRhamDifferential i ω) =
      deRhamDifferential (A := k) i (Ψ i ω) :=
  isBaseChange_exteriorPower_and_deRhamDifferential_comm
    (A := B) (A' := k) (B := Q) (B' := T) (fun i => Ψ i) (fun i => mapTower_ιMulti i _)

private def ordinaryChange (i : ℕ) : (Y).X i ≃ₗ[k] ⋀[T]^i Ω[T⁄k] :=
  ((ordinary_change_spec (Q := Q) (B := B) p).1 i).equiv

private theorem ordinaryChange_mk (i : ℕ) (w : (DC).X i) :
    ordinaryChange p i ((1 : k) ⊗ₜ[B,q] w) = Ψ i w := by
  exact (IsBaseChange.equiv_tmul ((ordinary_change_spec (Q := Q) (B := B) p).1 i) 1 w).trans
    (one_smul _ _)

private theorem ordinaryChange_d (i : ℕ) (w : (Y).X i) :
    ordinaryChange p (i+1) ((Y).d i (i+1) w) =
      deRhamDifferential (A := k) i (ordinaryChange p i w) := by
  let e (i : ℕ) := ordinaryChange (Q := Q) (B := B) p i
  have he : ModuleCat.ofHom ((e (i+1)).toLinearMap.comp ((Y).d i (i+1)).hom) =
      ModuleCat.ofHom ((deRhamDifferential (A := k) i).comp (e i).toLinearMap) := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change e (i+1) (((ModuleCat.extendScalars q).map ((DC).d i (i+1))) ((1 : k) ⊗ₜ[B,q] x)) =
      deRhamDifferential (A := k) i (e i ((1 : k) ⊗ₜ[B,q] x))
    refine (congrArg (e (i+1)) (ModuleCat.ExtendScalars.map_tmul q ((DC).d i (i+1)) 1 x)).trans ?_
    refine (ordinaryChange_mk p (i+1) _).trans ?_
    refine (congrArg (Ψ (i+1)) (ConcreteCategory.congr_hom
      (deRhamComplex_d (A := B) (B := Q) i) x)).trans ?_
    refine ((ordinary_change_spec (Q := Q) (B := B) p).2 i x).trans ?_
    exact congrArg (deRhamDifferential (A := k) i) (ordinaryChange_mk p i x).symm
  exact ConcreteCategory.congr_hom he w

private theorem ordinaryChange_word (i : ℕ) (w : Q × (Fin i → Q)) :
    ordinaryChange p i (ordinaryWord p i w) =
      (algebraMap Q T w.1)^p • ιMulti T i
        (fun j => (algebraMap Q T (w.2 j))^(p-1) • D k T (algebraMap Q T (w.2 j))) := by
  refine (ordinaryChange_mk p i _).trans ?_
  rw [map_smul, mapTower_ιMulti, ← algebraMap_smul T, map_pow]
  apply congrArg (_ • ·)
  apply congrArg (ιMulti T i)
  funext j
  rw [map_smul, map_D, ← algebraMap_smul T, map_pow]

private theorem ordinaryQuotient_surjective : Function.Surjective (algebraMap Q T) :=
  Algebra.TensorProduct.includeRight_surjective Q Ideal.Quotient.mk_surjective

private theorem ordinary_p_zero : (p : k) = 0 :=
  (map_natCast q p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))

open Masullo.ADIV.PrimeComparison.HodgeTateSmoothCartier
open Masullo.ADIV.PrimeComparison.HodgeTateCartier

private theorem ordinaryWord_closed (i : ℕ) (w : Q × (Fin i → Q)) :
    (Y).d i (i+1) (ordinaryWord p i w) = 0 := by
  apply (ordinaryChange p (i+1)).injective
  rw [ordinaryChange_d, map_zero, ordinaryChange_word]
  have h := cartierSymbol_closed k p (algebraMap Q T) (ordinary_p_zero (B := B) p) i
    (1, [w.1], w.2)
  simpa only [cartierSymbol, map_one, List.map_singleton, List.prod_singleton, one_mul] using h

private theorem ordinaryChange_boundary (i : ℕ) (w : (Y).X (i-1)) :
    ordinaryChange p i ((Y).d (i-1) i w) =
      (deRhamComplex k T).d (i-1) i (ordinaryChange p (i-1) w) := by
  cases i with
  | zero =>
    rw [(Y).shape 0 0 (by simp), (deRhamComplex k T).shape 0 0 (by simp)]
    change ordinaryChange p 0 (0 : (Y).X 0) = 0
    exact map_zero _
  | succ i =>
    change ordinaryChange p (i+1) ((Y).d i (i+1) w) =
      (deRhamComplex k T).d i (i+1) (ordinaryChange p i w)
    exact (ordinaryChange_d p i w).trans
      (ConcreteCategory.congr_hom (deRhamComplex_d (A := k) (B := T) i)
        (ordinaryChange p i w)).symm

private theorem ordinary_symbol_lift {W : Type} (x : W → T) (u : W → Q)
    (hu : ∀ w, algebraMap Q T (u w) = x w) (i : ℕ) (s : k × List W × (Fin i → W)) :
    cartierSymbol k p x i s =
      s.1 • ordinaryChange p i (ordinaryWord p i ((s.2.1.map u).prod, u ∘ s.2.2)) := by
  rw [ordinaryChange_word, cartierSymbol, ← algebraMap_smul T s.1, smul_smul]
  change (algebraMap k T s.1 * _ : T) • _ =
    (algebraMap k T s.1 * (algebraMap Q T (s.2.1.map u).prod)^p) • _
  have h₁ : algebraMap Q T (s.2.1.map u).prod = (s.2.1.map x).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (congrArg (fun v => s.2.1.map v) (funext hu))
  have h₂ : (s.2.1.map (fun w => x w ^ p)).prod = (s.2.1.map x).prod ^ p := by
    induction s.2.1 with
    | nil => simp only [List.map_nil, List.prod_nil, one_pow]
    | cons w l ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_pow, ih]
  rw [h₁, h₂]
  congr 1
  congr 1
  funext j
  change x (s.2.2 j) ^ (p-1) • D k T (x (s.2.2 j)) =
    (algebraMap Q T (u (s.2.2 j)))^(p-1) • D k T (algebraMap Q T (u (s.2.2 j)))
  rw [hu]

/-- After reduction, the smooth algebra is a retract of a root algebra.
The ordinary Cartier integration on that root algebra gives a finite
sum of the displayed ordered words modulo a boundary. -/
private theorem ordinary_closed_span [Algebra.Smooth B Q] [Fact p.Prime]
    (i : ℕ) (z : (Y).X i) (hz : (Y).d i (i+1) z = 0) :
    ∃ a : (Q × (Fin i → Q) →₀ k), ∃ b : (Y).X (i-1),
      z = Finsupp.linearCombination k (ordinaryWord p i) a + (Y).d (i-1) i b := by
  have : Algebra.Smooth k T := inferInstance
  have hn : Algebra.FiniteType k T := inferInstance
  obtain ⟨n,g,hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hn
  let x : Fin n → T := fun j => g (MvPolynomial.X j)
  have hx : Algebra.adjoin k (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
    have h : MvPolynomial.aeval x = g := MvPolynomial.algHom_ext fun j => MvPolynomial.aeval_X x j
    rw [h]
    exact hg
  obtain ⟨Z, _, _, y, ⟨P⟩⟩ := exists_root_retract k p x (ordinary_p_zero (B := B) p) hx
  have hclosed : deRhamDifferential (A := k) i (ordinaryChange p i z) = 0 := by
    rw [← ordinaryChange_d, hz, map_zero]
  obtain ⟨l, b, h⟩ := spans_of_root_retract p x y (ordinary_p_zero (B := B) p) P.generate
    P.r P.s P.r_s P.r_X i (ordinaryChange p i z) hclosed
  choose u hu using fun j => ordinaryQuotient_surjective (B := B) (Q := Q) p (x j)
  let a (s : k × List (Fin n) × (Fin i → Fin n)) :=
    Finsupp.single ((s.2.1.map u).prod, u ∘ s.2.2) s.1
  refine ⟨(l.map a).sum, (ordinaryChange p (i-1)).symm b, ?_⟩
  apply (ordinaryChange p i).injective
  rw [map_add, ordinaryChange_boundary, LinearEquiv.apply_symm_apply, h]
  congr 1
  clear h
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, map_zero]
  | cons s l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, map_add, ← ih]
    simp only [a, Finsupp.linearCombination_single, map_smul]
    exact congrArg (· + (l.map (cartierSymbol k p x i)).sum)
      (ordinary_symbol_lift p x u hu i s)

open CategoryTheory.Limits

private theorem ordinaryTarget_closed (i : ℕ) :
    ModuleCat.ofHom (ordinaryLinearTarget (Q := Q) (B := B) p i) ≫
      (Y).fromOpcycles i (i+1) = 0 := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro w c
  change (Y).fromOpcycles i (i+1)
    ((Y).pOpcycles i (Finsupp.linearCombination k (ordinaryWord p i) (Finsupp.single w c))) = 0
  rw [Finsupp.linearCombination_single, map_smul, map_smul]
  have h := ConcreteCategory.congr_hom ((Y).p_fromOpcycles i (i+1)) (ordinaryWord p i w)
  rw [ordinaryWord_closed p i w] at h
  have he : (Y).fromOpcycles i (i+1) ((Y).pOpcycles i (ordinaryWord p i w)) = 0 := h
  rw [he, smul_zero]

/-- The ordered Cartier words give a surjection onto ordinary de Rham
cohomology. The class map is constructed from their closed representatives. -/
private theorem ordinaryTarget_classes [Algebra.Smooth B Q] [Fact p.Prime] (i : ℕ) :
    ∃ g : (Q × (Fin i → Q) →₀ k) →ₗ[k] (Y).homology i,
      Function.Surjective g ∧
      ∀ a, (Y).homologyι i (g a) = ordinaryLinearTarget p i a := by
  obtain ⟨g,hg⟩ := KernelFork.IsLimit.lift' ((Y).homologyIsKernel i (i+1)
    ((ComplexShape.up ℕ).next_eq' (by rfl : (ComplexShape.up ℕ).Rel i (i+1))))
    (ModuleCat.ofHom (ordinaryLinearTarget (Q := Q) (B := B) p i)) (ordinaryTarget_closed p i)
  have h (a : Q × (Fin i → Q) →₀ k) : (Y).homologyι i (g a) = ordinaryLinearTarget p i a :=
    ConcreteCategory.congr_hom hg a
  refine ⟨g.hom, ?_, h⟩
  intro c
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((Y).homologyπ i)).mp inferInstance c
  have hz : (Y).d i (i+1) ((Y).iCycles i z) = 0 :=
    ConcreteCategory.congr_hom ((Y).iCycles_d i (i+1)) z
  obtain ⟨a,b,ha⟩ := ordinary_closed_span p i ((Y).iCycles i z) hz
  refine ⟨a, (ModuleCat.mono_iff_injective ((Y).homologyι i)).mp inferInstance ?_⟩
  refine (h a).trans ?_
  have hb : (Y).pOpcycles i ((Y).d (i-1) i b) = 0 :=
    ConcreteCategory.congr_hom ((Y).d_pOpcycles (i-1) i) b
  have he := congrArg ((Y).pOpcycles i) ha
  rw [map_add, hb, add_zero] at he
  exact he.symm.trans (ConcreteCategory.congr_hom ((Y).homology_π_ι i) z).symm

/-- Paper: Complete Theorem II.3.1.3.1, p. 175, equation (II.3.1.3.2).
For ordinary smooth forms, the linear relations between the Frobenius
scalar extensions of the ordered words are exactly the cochain boundary
relations between their Cartier representatives modulo p. -/
private theorem ordinary_cartier_relations [Algebra.Smooth B Q] [Fact p.Prime]
    (hf : ∀ b, f b = q b ^ p) (i : ℕ) :
    LinearMap.ker (ordinaryLinearSource (Q := Q) p f i) =
      LinearMap.ker (ordinaryLinearTarget (Q := Q) (B := B) p i) := by
  let φ := cartierPower p (ordinary_p_zero (B := B) p)
  have hf' : f = φ.comp q := RingHom.ext hf
  subst f
  have : Algebra.Smooth k T := inferInstance
  obtain ⟨I, _, H, J, G, hJ, hG, hsymbol⟩ := relative_readers k (L := T) p
    (ordinary_p_zero (B := B) p) i
  obtain ⟨F, hF, hF1⟩ := relativePi_reader (S := k) (C := k) (L := T) p I φ
    (ordinary_p_zero (B := B) p) (RingEquiv.refl k) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨A, hA, hA1⟩ := transport_reader p q φ ((DC).X i)
    (ModuleCat.of k (⋀[T]^i Ω[T⁄k])) (ordinaryChange p i).toModuleIso H J hJ F hF hF1
  have hword (w : Q × (Fin i → Q)) :
      A (ordinarySource p (φ.comp q) i w) = G (ordinaryChange p i (ordinaryWord p i w)) := by
    refine (hA1 (w.1 • ιMulti Q i (fun j => D B Q (w.2 j)))).trans ?_
    rw [ordinaryChange_word]
    have hs : ordinaryChange p i ((1 : k) ⊗ₜ[B,q]
        (w.1 • ιMulti Q i (fun j => D B Q (w.2 j)))) =
        basic k i (algebraMap Q T w.1) (fun j => algebraMap Q T (w.2 j)) := by
      refine (ordinaryChange_mk p i (w.1 • ιMulti Q i (fun j => D B Q (w.2 j)))).trans ?_
      rw [basic, map_smul, mapTower_ιMulti, ← algebraMap_smul T]
      apply congrArg (_ • ·)
      apply congrArg (ιMulti T i)
      funext j
      exact map_D B k Q T (w.2 j)
    change (fun s => H (ordinaryChange p i ((1 : k) ⊗ₜ[B,q]
        (w.1 • ιMulti Q i (fun j => D B Q (w.2 j))))) s ^ p) =
      G (cartier k p i (algebraMap Q T w.1) (fun j => algebraMap Q T (w.2 j)))
    rw [hs, hsymbol]
  let Lw := Finsupp.linearCombination k (ordinaryWord (Q := Q) (B := B) p i)
  let Ls := ordinaryLinearSource (Q := Q) p (φ.comp q) i
  have hl : A.comp Ls = G.comp ((ordinaryChange p i).toLinearMap.comp Lw) := by
    apply Finsupp.lhom_ext
    intro w c
    simp only [Ls, Lw, ordinaryLinearSource, LinearMap.comp_apply, Finsupp.linearCombination_single,
      map_smul, hword, LinearEquiv.coe_toLinearMap]
  ext a
  simp only [LinearMap.mem_ker]
  let z := Lw a
  have hAz : A (Ls a) = G (ordinaryChange p i z) := DFunLike.congr_fun hl a
  have hz : (Y).d i (i+1) z = 0 := by
    have h := ConcreteCategory.congr_hom (ordinaryTarget_closed (Q := Q) (B := B) p i) a
    change (Y).fromOpcycles i (i+1) ((Y).pOpcycles i z) = 0 at h
    exact (ConcreteCategory.congr_hom ((Y).p_fromOpcycles i (i+1)) z).symm.trans h
  have hz' : deRhamDifferential i (ordinaryChange p i z) = 0 := by
    rw [← ordinaryChange_d, hz, map_zero]
  have hb : G (ordinaryChange p i z) = 0 ↔ ∃ b, z = (Y).d (i-1) i b := by
    rw [hG _ hz']
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨(ordinaryChange p (i-1)).symm b, (ordinaryChange p i).injective ?_⟩
      refine hb.trans ?_
      exact (congrArg ((deRhamComplex k T).d (i-1) i)
        ((ordinaryChange p (i-1)).apply_symm_apply b).symm).trans
          (ordinaryChange_boundary p i _).symm
    · rintro ⟨b,hb⟩
      exact ⟨ordinaryChange p (i-1) b, (congrArg (ordinaryChange p i) hb).trans
        (ordinaryChange_boundary p i b)⟩
  have ht : (Y).pOpcycles i z = 0 ↔ ∃ b, z = (Y).d (i-1) i b := by
    let sc := ShortComplex.mk _ _ ((Y).d_pOpcycles (i-1) i)
    have hprev : (ComplexShape.up ℕ).prev i = i-1 := by cases i <;> simp
    have he : Function.Exact ((Y).d (i-1) i).hom ((Y).pOpcycles i).hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (sc.exact_of_g_is_cokernel ((Y).opcyclesIsCokernel (i-1) i hprev))
    exact (he z).trans ⟨fun ⟨b,hb⟩ => ⟨b,hb.symm⟩, fun ⟨b,hb⟩ => ⟨b,hb.symm⟩⟩
  change Ls a = 0 ↔ (Y).pOpcycles i z = 0
  rw [← ht] at hb
  rw [← hb, ← hAz]
  exact (map_eq_zero_iff A hA).symm


/-- Paper: Complete Theorem II.3.1.3.1, p. 175, equation (II.3.1.3.2).
The ordinary de Rham calculation for a smooth algebra over a ring, after
reducing the complex modulo p and extending the forms along Frobenius.
The comparison takes the function-weighted ordered wedges to the
classical inverse Cartier classes. -/
private theorem ordinary_cartier_from_relations [Algebra.Smooth B Q] [Fact p.Prime]
    (hf : ∀ b, f b = q b ^ p) (i : ℕ) :
    ∃ c : Src i ≃ₗ[k] (Y).homology i,
      ∀ (b : Q) (v : Fin i → Q),
        Represented Y i (ordinaryWord p i (b,v)) (c (ordinarySource (Q := Q) p f i (b,v))) := by
  let a := ordinaryLinearSource (Q := Q) p f i
  obtain ⟨g,hg,hg'⟩ := ordinaryTarget_classes (Q := Q) (B := B) p i
  have hker : LinearMap.ker a = LinearMap.ker g := by
    rw [ordinary_cartier_relations (Q := Q) p f hf i]
    ext x
    simp only [LinearMap.mem_ker, ← hg']
    constructor
    · intro h
      apply (ModuleCat.mono_iff_injective ((Y).homologyι i)).mp inferInstance
      exact h.trans (map_zero _).symm
    · intro h
      rw [h, map_zero]
  let e₁ := a.quotKerEquivOfSurjective (ordinarySource_surjective (Q := Q) p f i)
  let e₂ := g.quotKerEquivOfSurjective hg
  let e := e₁.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans e₂)
  refine ⟨e, fun b v => ?_⟩
  let w := (b,v)
  let x := Finsupp.single w (1 : k)
  have hx : a x = ordinarySource (Q := Q) p f i w := by
    rw [show a x = Finsupp.linearCombination k (ordinarySource (Q := Q) p f i) x from rfl,
      show x = Finsupp.single w (1 : k) from rfl, Finsupp.linearCombination_single, one_smul]
  have he : e (a x) = g x := by
    change e₂ ((Submodule.quotEquivOfEq _ _ hker) (e₁.symm (a x))) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
  change (Y).homologyι i (e (ordinarySource (Q := Q) p f i w)) = (Y).pOpcycles i (ordinaryWord p i w)
  rw [← hx, he, hg']
  change (Y).pOpcycles i (Finsupp.linearCombination k (ordinaryWord p i) x) = _
  rw [show x = Finsupp.single w (1 : k) from rfl, Finsupp.linearCombination_single, one_smul]


end

/-- Paper: Complete Theorem II.3.1.3.1, p. 175, equation (II.3.1.3.2).
The ordinary inverse Cartier comparison, stated over the integral lift
and transported along reduction modulo p. -/
theorem ordinaryCartierOrdered {B Q : Type} [CommRing B] [CommRing Q]
    [Algebra B Q] [Algebra.Smooth B Q] (l : Nat.Primes)
    (f : B →+* B ⧸ Ideal.span {(l.val : B)})
    (hf : ∀ b, f b = Ideal.Quotient.mk (Ideal.span {(l.val : B)}) b ^ l.val)
    (i : ℕ) :
    let Y := (Functor.mapHomologicalComplex
      (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {(l.val : B)})))
      (.up ℕ)).obj (deRhamComplex B Q)
    ∃ c : (ModuleCat.extendScalars f).obj ((deRhamComplex B Q).X i) ≅ Y.homology i,
      ∀ (b : Q) (v : Fin i → Q),
        Represented Y i ((1 : B ⧸ Ideal.span {(l.val : B)}) ⊗ₜ[B,Ideal.Quotient.mk _]
          (b^l.val • exteriorPower.ιMulti Q i (fun k =>
            v k ^ (l.val-1) • KaehlerDifferential.D B Q (v k))))
          (c.hom ((1 : B ⧸ Ideal.span {(l.val : B)}) ⊗ₜ[B,f]
            (b • exteriorPower.ιMulti Q i (fun k => KaehlerDifferential.D B Q (v k))))) := by
  let : Fact l.val.Prime := ⟨l.property⟩
  obtain ⟨e,he⟩ := ordinary_cartier_from_relations (Q := Q) l.val f hf i
  exact ⟨e.toModuleIso, he⟩

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
