module

public import StacksFrontier.RingTheory.DeRham.Complex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.ClassicalCartier_Imports

/-! Complete Theorem I.3.1.4.1, p. 80. Inverse Cartier over the prime field.

Pull forms to a root algebra by a smooth section. After translating the
roots to zero, residue extracts the Frobenius powers of the minors of
the original form. Integration on the root algebra detects exactness,
and evaluation on the smooth algebra recovers the original form. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower.Symbols.ClassicalCartier

open Masullo.ADIV.PrimeComparison HodgeTateCartier HodgeTateSmoothCartier HodgeTateForms
open KaehlerDifferential exteriorPower MvPolynomial

local notation "Ω(" S "," L "," n ")" => ⋀[L]^n (KaehlerDifferential S L)
local notation "U(" p "," y ")" => MvPolynomial _ _ ⧸ rootIdeal p y
local notation "X(" p "," y "," i ")" => Ideal.Quotient.mk (rootIdeal p y) (MvPolynomial.X i)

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
  | add g k hg hk => rw [map_add, map_add, map_add, map_add, map_add, map_add, hg, hk]
  | mul_X g k hg =>
    rw [map_mul, map_mul, Derivation.leibniz, Derivation.leibniz, map_add, map_add]
    simp only [smul_eq_mul, map_mul, h, hg, hi]

variable [CharP L p]

private theorem root_read (hz : (p : Z) = 0) (r : U →+* L) (n : ℕ) :
    ∃ g : Ω(Z,U,n+1) →+ (Set.powersetCard W (n+1) → L),
      (∀ w, g (deRhamDifferential n w) = 0) ∧
      (∀ a : Z, ∀ w, g (a • w) = r (b a) • g w) ∧
      ∀ v : Fin (n+1) → U,
        g (ιMulti U (n+1) (fun i => v i ^ (p-1) • D Z U (v i))) =
          fun s => r (minors (partials p y hz) v s) ^ p := by
  have hl := CharP.cast_eq_zero L p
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
    let ρ := (frobenius L p).comp r
    change _ = ρ (minors (partials p y hz) v s)
    rw [minors, RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Module.Basis.coord_apply, Pi.basisFun_repr, hd, ρ, RingHom.comp_apply, frobenius_def]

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

private theorem read_exact (hz : (p : Z) = 0) (r : U →+* L)
    (hr : Function.Injective (r.comp (b))) (n : ℕ) :
    ∃ g : Ω(Z,U,n+1) →+ (Set.powersetCard W (n+1) → L),
      (∀ w, deRhamDifferential (n+1) w = 0 →
        (g w = 0 ↔ ∃ η, w = deRhamDifferential n η)) ∧
      ∀ a : Z, ∀ v : Fin (n+1) → U,
        g (a • ιMulti U (n+1) (fun i => v i ^ (p-1) • D Z U (v i))) =
          fun s => r (b a) * r (minors (partials p y hz) v s) ^ p := by
  obtain ⟨g,hg,hs,hv⟩ := root_read p y hz r n
  refine ⟨g, fun w hw => ⟨fun h => ?_, ?_⟩, fun a v => ?_⟩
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

private theorem zero_of_coeff {S : Type} [CommRing S] [Algebra S L] (hz : (p : Z) = 0)
    (r : U →+* L) (hr : ∀ a, D S L (r (b a)) = 0) (m : ℕ)
    (w : Ω(Z,U,m)) (hw : ∀ i, r (wedgeCoefficients p y hz m w i) = 0) :
    mapForms Z S r hr m w = 0 := by
  let a := (rootKaehlerBasis p y hz).exteriorPower m
  have h (i) : r (a.repr w i) = 0 := by
    rw [← show wedgeCoefficients p y hz m w i = a.repr w i from
      wedgeCoefficients_apply p y hz m w i]
    exact hw i
  rw [← a.sum_repr w, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [mapForms_smul, h, zero_smul]

end Read

section Smooth

variable (S : Type) {L : Type} [CommRing S] [CommRing L] [Algebra S L]

private def basic (m : ℕ) (a : L) (v : Fin m → L) : Ω(S,L,m) :=
  a • ιMulti L m (fun i => D S L (v i))

/-- The Cartier representative of an elementary form, with the coefficient
and the entries of the wedge allowed to be arbitrary residue classes. -/
@[expose] def cartier (p m : ℕ) (a : L) (v : Fin m → L) : Ω(S,L,m) :=
  a ^ p • ιMulti L m (fun i => v i ^ (p-1) • D S L (v i))

private theorem cartier_closed (p : ℕ) (hp : (p : S) = 0) (m : ℕ) (a : L)
    (v : Fin m → L) : deRhamDifferential m (cartier S p m a v) = 0 := by
  simpa only [cartierSymbol, cartier, id_eq, map_one, one_mul, List.map_singleton,
    List.prod_singleton] using cartierSymbol_closed S p (id : L → L) hp m (1,[a],v)

-- Compare the two sets of coordinates, before and after Cartier.
private theorem readers_succ {Z W : Type} [CommRing Z] [Algebra S Z]
    [LinearOrder W] [Fintype W] (p : ℕ) [Fact p.Prime] [CharP L p] [IsReduced L]
    (hs : (p : S) = 0) (x : W → L) (y : W → Z) (P : RootRetract S p x y) (n : ℕ) :
    ∃ f g : Ω(S,L,n+1) →+ (Set.powersetCard W (n+1) → L),
      Function.Injective f ∧
      (∀ w, deRhamDifferential (n+1) w = 0 →
        (g w = 0 ↔ ∃ η, w = deRhamDifferential n η)) ∧
      ∀ a v, g (cartier S p (n+1) a v) = f (basic S (n+1) a v) := by
  let U := U(p,y)
  have hσ (s) : D Z U (P.s.toRingHom (algebraMap S L s)) = 0 := by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, P.s.commutes,
      IsScalarTower.algebraMap_apply S Z U, Derivation.map_algebraMap]
  have hr := root_constants p y hs P.generate P.r
  let σ := mapForms S Z P.s.toRingHom hσ
  let c := wedgeCoefficients p y P.char (n+1)
  obtain ⟨g,hg,hv⟩ := read_exact p y P.char P.r.toRingHom P.r_coeff_injective n
  let f : Ω(S,L,n+1) →+ (Set.powersetCard W (n+1) → L) :=
    { toFun := fun w s => frobenius L p (P.r (c (σ (n+1) w) s))
      map_zero' := by ext; simp only [map_zero, Pi.zero_apply]
      map_add' := by intros; ext; simp only [map_add, Pi.add_apply] }
  have hf (w s) : f w s = P.r (c (σ (n+1) w) s) ^ p := rfl
  refine ⟨f, g.comp (σ (n+1)), (injective_iff_map_eq_zero _).mpr ?_, fun w hw => ?_, ?_⟩
  · intro w hw
    have ha (s) : P.r (c (σ (n+1) w) s) = 0 :=
      frobenius_inj L p ((hf w s).symm.trans
        ((congrFun hw s).trans (map_zero (frobenius L p)).symm))
    exact (mapForms_retract S Z _ _ hσ hr P.r_s _ w).symm.trans
      (zero_of_coeff p y P.char P.r.toRingHom hr _ _ ha)
  · have h : deRhamDifferential (n+1) (σ (n+1) w) = 0 := by
      rw [← mapForms_d, hw, map_zero]
    rw [AddMonoidHom.comp_apply, hg _ h]
    constructor
    · rintro ⟨η,hη⟩
      exact ⟨mapForms Z S P.r.toRingHom hr n η,
        (mapForms_retract S Z _ _ hσ hr P.r_s _ w).symm.trans
          ((congrArg (mapForms Z S P.r.toRingHom hr _) hη).trans (mapForms_d ..))⟩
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
    rw [AddMonoidHom.comp_apply, cartier, mapForms_smul, ht, IsScalarTower.algebraMap_smul,
      mapForms_wedge]
    simp only [map_pow, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    refine hg'.trans ?_
    funext i
    rw [hf, basic, mapForms_smul, h, map_smul, Pi.smul_apply, smul_eq_mul, map_mul,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, show P.r (P.s.toRingHom a) = a from P.r_s a, mul_pow, P.r_g]
    exact congrArg (fun l : Set.powersetCard W (n+1) → U => a ^ p * P.r (l i) ^ p)
      (wedgeCoefficients_exact p y _ P.char (partials_apply p y P.char)
        (fun j => P.s (v j))).symm

end Smooth

open CategoryTheory HomologicalComplex

section PrimeField
variable (p : ℕ) [hp : Fact p.Prime] (L : Type) [CommRing L] [Algebra (ZMod p) L]
local notation "k" => ZMod p
local notation "K" => deRhamComplex k L
local notation "X" m:arg => Ω(k,L,m)

private theorem readers [Algebra.Smooth k L] [CharP L p] (m : ℕ) :
    ∃ (I : Type) (f g : (X m) →+ (I → L)), Function.Injective f ∧
      (∀ w, deRhamDifferential m w = 0 →
        (g w = 0 ↔ ∃ η, w = (show ↥(X m) from ((K).d (m-1) m).hom η))) ∧
      ∀ a v, g (cartier k p m a v) = f (basic k m a v) := by
  have := TauCeti.isReduced_of_smooth k L
  cases m with
  | zero =>
    let u := zeroEquiv L Ω[L⁄k]
    let g : (X 0) →+ (Unit → L) :=
      { toFun := fun w _ => u w
        map_zero' := by ext; simp only [map_zero, Pi.zero_apply]
        map_add' := by intros; ext; simp only [map_add, Pi.add_apply] }
    let f : (X 0) →+ (Unit → L) :=
      { toFun := fun w _ => frobenius L p (u w)
        map_zero' := by ext; simp only [map_zero, Pi.zero_apply]
        map_add' := by intros; ext; simp only [map_add, Pi.add_apply] }
    refine ⟨Unit, f,g,fun a b h => u.injective (frobenius_inj L p (congrFun h ())),
      fun w _ => ?_, fun a v => ?_⟩
    · rw [(K).shape (0-1) 0 (by simp)]
      constructor
      · intro h
        exact ⟨0, u.injective ((congrFun h ()).trans (map_zero u).symm)⟩
      · rintro ⟨η, rfl⟩
        exact map_zero _
    · funext i
      change u _ = frobenius L p (u _)
      simp only [u, cartier, basic, map_smul, zeroEquiv_ιMulti, smul_eq_mul, mul_one,
        frobenius_def]
  | succ n =>
    obtain ⟨V,hV⟩ := (inferInstance : Algebra.FiniteType k L).out
    let e := Fintype.equivFin V
    let : LinearOrder V := LinearOrder.lift' e e.injective
    let x := fun i : V => i.val
    have hx : Algebra.adjoin k (Set.range x) = ⊤ := by
      have he : Set.range x = ↑V := Set.ext fun i =>
        ⟨fun ⟨j,hj⟩ => hj ▸ j.property, fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
      rwa [he]
    obtain ⟨Z, _, _, y, ⟨P⟩⟩ := exists_root_retract k p x (CharP.cast_eq_zero _ _) hx
    obtain ⟨f,g,hf,hg,h⟩ := readers_succ k p (CharP.cast_eq_zero _ _) x y P n
    refine ⟨_,f,g,hf,fun w hw => ?_,h⟩
    erw [deRhamComplex_d (A := k) (B := L) n]
    exact hg w hw

private theorem spans [Algebra.Smooth k L] (m : ℕ) (w : X m)
    (hw : deRhamDifferential m w = 0) :
    ∃ (l : List (L × (Fin m → L))) (η : (K).X (m-1)),
      w = (l.map (fun t => cartier k p m t.1 t.2)).sum +
        (show ↥(X m) from ((K).d (m-1) m).hom η) := by
  obtain ⟨V,hV⟩ := (inferInstance : Algebra.FiniteType k L).out
  let x := fun i : V => i.val
  have hx : Algebra.adjoin k (Set.range x) = ⊤ := by
    have he : Set.range x = ↑V := Set.ext fun i =>
      ⟨fun ⟨j,hj⟩ => hj ▸ j.property, fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
    rwa [he]
  obtain ⟨Z, _, _, y, ⟨P⟩⟩ := exists_root_retract k p x (CharP.cast_eq_zero _ _) hx
  obtain ⟨l,η,hη⟩ := spans_of_root_retract p x y (CharP.cast_eq_zero _ _) P.generate
    P.r P.s P.r_s P.r_X m w hw
  let a (t : k × List V × (Fin m → V)) :=
    (algebraMap k L t.1 * (t.2.1.map x).prod, x ∘ t.2.2)
  refine ⟨l.map a, η, ?_⟩
  rw [hη, List.map_map]
  apply congrArg (· + _)
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  have hprod (l : List V) : (l.map x).prod ^ p = (l.map (fun i => x i ^ p)).prod := by
    induction l with
    | nil => rw [List.map_nil, List.prod_nil, one_pow, List.map_nil, List.prod_nil]
    | cons i l ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_pow, ih]
  simp only [a, cartier, cartierSymbol, Function.comp_def, mul_pow, ← map_pow,
    ZMod.pow_card, hprod]

private theorem boundary {R : Type} [CommRing R] (Y : CochainComplex (ModuleCat.{0} R) ℕ)
    (m : ℕ) (z : Y.cycles m) :
    Y.homologyπ m z = 0 ↔ ∃ η, Y.iCycles m z = Y.d (m-1) m η := by
  let C := ShortComplex.mk (Y.toCycles (m-1) m) (Y.homologyπ m)
    (Y.toCycles_comp_homologyπ (m-1) m)
  have h : C.Exact := ShortComplex.exact_of_g_is_cokernel C (Y.homologyIsCokernel _ _
    (by cases m with
        | zero => simp
        | succ n => exact (ComplexShape.up ℕ).prev_eq' (by simp)))
  constructor
  · intro hz
    obtain ⟨η,hη⟩ := (ShortComplex.moduleCat_exact_iff C).mp h z hz
    exact ⟨η, (congrArg (Y.iCycles m) hη.symm).trans (ConcreteCategory.congr_hom
      (Y.toCycles_i (m-1) m) η)⟩
  · rintro ⟨η,hη⟩
    have hz : z = Y.toCycles (m-1) m η :=
      (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (Y.iCycles m))
        (hη.trans (ConcreteCategory.congr_hom (Y.toCycles_i (m-1) m) η).symm)
    rw [hz]
    exact ConcreteCategory.congr_hom (Y.toCycles_comp_homologyπ (m-1) m) η

private theorem closed (m : ℕ) (z : (K).cycles m) :
    deRhamDifferential m ((K).iCycles m z) = 0 := by
  have h : (K).d m (m+1) ((K).iCycles m z) = 0 :=
    ConcreteCategory.congr_hom ((K).iCycles_d m (m+1)) z
  rw [deRhamComplex_d] at h
  exact h

private theorem realize (m : ℕ) (a : L) (v : Fin m → L) :
    ∃ z : (K).cycles m, (K).iCycles m z = cartier k p m a v := by
  have h : (K).d m (m+1) (cartier k p m a v) = 0 := by
    rw [deRhamComplex_d]
    exact cartier_closed k p (CharP.cast_eq_zero _ _) m a v
  exact ⟨(K).cyclesMk (i := m) _ (m+1) ((ComplexShape.up ℕ).next_eq' (by simp)) h,
    (K).i_cyclesMk ..⟩

private theorem descend {M N B : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup B]
    [Module k M] [Module k N] [Module k B] (q : M →ₗ[k] N) (g : M →ₗ[k] B)
    (hq : Function.Surjective q) (he : ∀ x, g x = 0 ↔ q x = 0) :
    ∃ h : N →ₗ[k] B, Function.Injective h ∧ ∀ x, h (q x) = g x := by
  have h : LinearMap.ker q ≤ LinearMap.ker g := fun x hx => (he x).mpr hx
  let f := ((LinearMap.ker q).liftQ g h).comp (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  have hf (x) : f (q x) = g x := by
    change (LinearMap.ker q).liftQ g h ((q.quotKerEquivOfSurjective hq).symm (q x)) = _
    rw [q.quotKerEquivOfSurjective_symm_apply hq x]
    rfl
  refine ⟨f, (injective_iff_map_eq_zero f).mpr ?_, hf⟩
  intro y hy
  obtain ⟨x,rfl⟩ := hq y
  exact (he x).mp ((hf x).symm.trans hy)

private theorem compare [Algebra.Smooth k L] (m : ℕ) {I : Type}
    (f g : (X m) →+ (I → L)) (hf : Function.Injective f)
    (hg : ∀ w, deRhamDifferential m w = 0 →
      (g w = 0 ↔ ∃ η, w = (show ↥(X m) from ((K).d (m-1) m).hom η)))
    (hc : ∀ a v, g (cartier k p m a v) = f (basic k m a v)) :
    ∃ e : (K).X m ≅ (K).homology m, ∀ a v, ∃ z : (K).cycles m,
      (K).iCycles m z = cartier k p m a v ∧ e.hom (basic k m a v) = (K).homologyπ m z := by
  let F := f.toZModLinearMap p
  let G := g.toZModLinearMap p
  have he (z : (K).cycles m) : G ((K).iCycles m z) = 0 ↔ (K).homologyπ m z = 0 :=
    (hg _ (closed p L m z)).trans (boundary _ _ z).symm
  obtain ⟨u,hu,hu'⟩ := descend p ((K).homologyπ m).hom (G.comp ((K).iCycles m).hom)
    ((ModuleCat.epi_iff_surjective _).mp inferInstance) he
  have eq (a v) : ∃ z : (K).cycles m, (K).iCycles m z = cartier k p m a v ∧
      u ((K).homologyπ m z) = F (basic k m a v) := by
    obtain ⟨z,hz⟩ := realize p L m a v
    exact ⟨z,hz,(hu' z).trans ((congrArg G hz).trans (hc _ _))⟩
  have range : LinearMap.range F = LinearMap.range u := by
    apply le_antisymm
    · rw [LinearMap.range_le_iff_comap]
      apply top_unique
      rw [← Crystalline.span_range_smul_ιMulti_eq_top (R := k) (D k L)
        (span_range_derivation k L) m, Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      obtain ⟨z,_,hz⟩ := eq (b 0) (fun i => b i.succ)
      exact ⟨_,hz⟩
    · rintro _ ⟨v,rfl⟩
      obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((K).homologyπ m)).mp inferInstance v
      rw [hu']
      obtain ⟨l,η,hη⟩ := spans p L m _ (closed p L m z)
      have hd : g ((K).d (m-1) m η) = 0 := by
        apply (hg _ ?_).mpr ⟨η,rfl⟩
        have h : (K).d m (m+1) ((K).d (m-1) m η) = 0 :=
          ConcreteCategory.congr_hom ((K).d_comp_d (m-1) m (m+1)) η
        rw [deRhamComplex_d] at h
        exact h
      refine ⟨(l.map (fun t => basic k m t.1 t.2)).sum, ?_⟩
      change f _ = g ((K).iCycles m z)
      rw [hη, map_add, hd, add_zero, map_list_sum, map_list_sum, List.map_map, List.map_map]
      simp only [Function.comp_def, hc]
  let h := LinearEquiv.ofInjective u hu
  let e := ((LinearEquiv.ofInjective F hf).trans (LinearEquiv.ofEq _ _ range)).trans h.symm
  refine ⟨e.toModuleIso, fun a v => ?_⟩
  obtain ⟨z,hz,hz'⟩ := eq a v
  refine ⟨z,hz,?_⟩
  apply h.injective
  change h (h.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext hz'.symm

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. Inverse Cartier for a smooth
algebra over the prime field, on arbitrary products of exact forms. -/
theorem comparison [Algebra.Smooth k L] (m : ℕ) :
    ∃ e : (K).X m ≅ (K).homology m, ∀ a v, ∃ z : (K).cycles m,
      (K).iCycles m z = cartier k p m a v ∧
      e.hom (a • ιMulti L m (fun i => D k L (v i))) = (K).homologyπ m z := by
  rcases subsingleton_or_nontrivial L with h|h
  · have : Subsingleton (X m) := Module.subsingleton L _
    refine compare p L m (I := Unit) 0 0 (fun _ _ _ => Subsingleton.elim ..)
      (fun w _ => ⟨fun _ => ⟨0, Subsingleton.elim ..⟩, fun _ => rfl⟩) (fun _ _ => rfl)
  have : CharP L p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    ((map_natCast (algebraMap k L) p).symm.trans (by rw [CharP.cast_eq_zero, map_zero]))
  obtain ⟨_,f,g,hf,hg,hc⟩ := readers p L m
  exact compare p L m f g hf hg hc

end PrimeField
end Masullo.ADII.Hab.PrimePower.Symbols.ClassicalCartier
