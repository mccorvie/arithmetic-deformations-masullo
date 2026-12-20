module

public import Masullo.AppendixA.Envelopes.Hyperbola
public import Masullo.AppendixA.Envelopes.StandardEtale
public import Masullo.AppendixA.CoordinateChange.OrderedFamilies
public import Masullo.AppendixA.SmallEtale.NonaffineDescent
public import Masullo.AppendixA.SmallEtale.TranspositionHomotopy
import Masullo.AppendixA.CoordinateChange.SpecialFibreResiduals_Imports
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! Complete, Appendix A.

ADI v1 §3. Independence of étale coordinates and affine functoriality. -/

public section
noncomputable section
namespace Masullo.ADI
open CochainComplex CategoryTheory
open scoped Classical TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

namespace Graph
section
open Masullo.ADII (h jacksonPolynomial jacksonShift)
open scoped Pointwise
local notation "ε" => Polynomial.evalRingHom (1 : ℤ)
local notation "T[" n "]" => (P[n] ⧸ hIdeal P[n])
local notation "dr[" n "]" => KaehlerDifferential.deRhamComplex ℤ T[n]
local notation "U[" n "]" => AdicCompletion (hIdeal P[n]) P[n]
local notation "C[" n "]" => Chart.complex (identityChart n)

/-- The extension-of-scalars unit at evaluation at one is the quotient by multiplication by h. -/
private theorem sfr329_unit (M : ModuleCat.{0} S) :
    let j := (ModuleCat.extendRestrictScalarsAdj.{0,0,0} ε).unit.app M
    Function.Exact (fun x : M ↦ h • x) j.hom ∧ Function.Surjective j.hom := by
  let : Algebra S ℤ := RingHom.toAlgebra ε
  let j := (ModuleCat.extendRestrictScalarsAdj.{0,0,0} ε).unit.app M
  let a : S →ₐ[S] ℤ := Algebra.ofId S ℤ
  have ha : Function.Surjective a := fun z ↦ ⟨Polynomial.C z, by exact Polynomial.eval_C⟩
  have hker : RingHom.ker a = Ideal.span {h} := by
    change RingHom.ker ε = _
    rw [Polynomial.ker_evalRingHom, h, map_one]
  let e := Ideal.quotientKerAlgEquivOfSurjective ha
  let E := (e.toLinearEquiv.rTensor M).symm.trans
    (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker a))
  have hj (x : M) : E (j.hom x) = Submodule.Quotient.mk x := by
    rw [show j.hom x = (1 : ℤ) ⊗ₜ[S] x from ModuleCat.extendRestrictScalarsAdj_unit_app_apply ε M x]
    change TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker a)
      ((e.toLinearEquiv.symm.rTensor M) ((1 : ℤ) ⊗ₜ[S] x)) = _
    rw [LinearEquiv.rTensor_tmul, show e.toLinearEquiv.symm (1 : ℤ) = 1 from map_one e.symm,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have hz : j.hom x = 0 ↔ E (j.hom x) = 0 :=
      ⟨fun h0 ↦ (congrArg E h0).trans E.map_zero, fun h0 ↦ E.injective (h0.trans E.map_zero.symm)⟩
    change j.hom x = 0 ↔ ∃ z : M, h • z = x
    rw [hz, hj, Submodule.Quotient.mk_eq_zero, hker,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨z, _, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, Submodule.mem_top, hz⟩⟩
  · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (E y)
    exact ⟨x, E.injective ((hj x).trans hx)⟩

private theorem sfr329_term_iso (M : ModuleCat.{0} S) (N : ModuleCat.{0} ℤ)
    (p : M →+ N) (hs : Function.Surjective p) (hk : ∀ x, p x = 0 ↔ ∃ y, x = h • y) :
    ∃ e : (ModuleCat.extendScalars ε).obj M ≅ N,
      ∀ x, e.hom ((ModuleCat.extendRestrictScalarsAdj ε).unit.app M x) = p x := by
  let E := (ModuleCat.extendScalars ε).obj M
  let j : M →+ E := ((ModuleCat.extendRestrictScalarsAdj ε).unit.app M).hom.toAddMonoidHom
  have hj : Function.Surjective j := (sfr329_unit M).2
  have he (x : M) : j x = 0 ↔ p x = 0 := by
    change ((ModuleCat.extendRestrictScalarsAdj ε).unit.app M).hom x = 0 ↔ _
    rw [(sfr329_unit M).1 x, hk]
    exact exists_congr fun _ ↦ eq_comm
  let f := j.liftOfSurjective hj ⟨p, fun {x} ↦ (he x).mp⟩
  have hf (x : M) : f (j x) = p x := j.liftOfRightInverse_comp_apply _ _ _ x
  have hinj : Function.Injective f := (injective_iff_map_eq_zero _).mpr (fun x hx ↦ by
    obtain ⟨t, rfl⟩ := hj x
    exact (he t).mpr ((hf t).symm.trans hx))
  have hsur : Function.Surjective f := fun x ↦ by
    obtain ⟨t, rfl⟩ := hs x
    exact ⟨j t, hf t⟩
  exact ⟨(AddEquiv.ofBijective f ⟨hinj, hsur⟩).toIntLinearEquiv.toModuleIso, hf⟩

private theorem sfr329_complex_iso (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (L : CochainComplex (ModuleCat.{0} ℤ) ℕ)
    (p : ∀ r, K.X r →+ L.X r) (hs : ∀ r, Function.Surjective (p r))
    (hk : ∀ r x, p r x = 0 ↔ ∃ y, x = h • y)
    (hd : ∀ r x, p (r + 1) (K.d r (r + 1) x) = L.d r (r + 1) (p r x)) :
    ∃ e : ((ModuleCat.extendScalars ε).mapHomologicalComplex (.up ℕ)).obj K ≅ L,
      ∀ r x, e.hom.f r ((ModuleCat.extendRestrictScalarsAdj ε).unit.app (K.X r) x) = p r x := by
  let A := ModuleCat.extendRestrictScalarsAdj.{0} ε
  choose e he using fun r ↦ sfr329_term_iso (K.X r) (L.X r) (p r) (hs r) (hk r)
  refine ⟨HomologicalComplex.Hom.isoOfComponents e ?_, he⟩
  rintro i j hij
  obtain rfl : i + 1 = j := hij
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (sfr329_unit (K.X i)).2 x
  have hn := ModuleCat.hom_ext_iff.mp (A.unit.naturality (K.d i (i + 1)))
  have hn' := LinearMap.congr_fun hn y
  change (L.d i (i + 1)) ((e i).hom _) = _
  rw [he]
  apply (hd i y).symm.trans
  exact (he _ _).symm.trans (congrArg (e (i + 1)).hom hn')

/-- There are no coordinate wedges above degree d. In the remaining degrees the
terms are finite free over the completion, which is flat over the smooth base algebra. -/
private theorem sfr329_chart_kFlat {B : Type} [CommRing B] [Algebra S B] {d : ℕ} (g : Chart S B d) :
    CochainComplex.KFlat.{0,0} (g.complex.extend ComplexShape.embeddingUpNat) := by
  let K := g.complex.extend ComplexShape.embeddingUpNat
  let H := AdicCompletion (hIdeal B) B
  have := g.smooth
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing S B
  have : Module.Flat S H := Module.Flat.trans S B H
  have : CochainComplex.IsStrictlyLE K (d : ℤ) := by
    apply (CochainComplex.isStrictlyLE_iff _ _).mpr
    intro j hj
    have hpos : 0 ≤ j := by omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    have : IsEmpty (Fin n ↪o Fin d) := ⟨fun J ↦ by
      have hle := Fintype.card_le_of_injective J J.injective
      simp only [Fintype.card_fin] at hle
      omega⟩
    exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of S ((Fin n ↪o Fin d) → H))).of_iso
      (g.complex.extendXIso ComplexShape.embeddingUpNat rfl)
  have hflat (n : ℕ) : Module.Flat S (g.complex.X n) := by
    change Module.Flat S ((Fin n ↪o Fin d) → H)
    exact Module.Flat.trans S H _
  have (i : ℤ) : Module.Flat S (K.X i) := by
    by_cases hi : 0 ≤ i
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      let := hflat n
      exact Module.Flat.of_linearEquiv (g.complex.extendXIso ComplexShape.embeddingUpNat
        (i := n) rfl).toLinearEquiv
    · have := ModuleCat.isZero_iff_subsingleton.mp (g.complex.isZero_extend_X
        ComplexShape.embeddingUpNat i (fun n hn ↦ hi (hn ▸ Int.natCast_nonneg n)))
      infer_instance
  exact KFlat.kFlat_of_flat K d

local notation "E" => ModuleCat.extendScalars ε
local notation "F" => CategoryTheory.Functor.mapHomologicalComplex (E) (ComplexShape.up ℕ)
local notation "D" => DerivedExtensionScalars.totalDerivedExtensionScalars ε
local notation "emb" => ComplexShape.embeddingUpNat
local notation "η" => CategoryTheory.Adjunction.unit (ModuleCat.extendRestrictScalarsAdj ε)

private theorem sfr329_exists (n : ℕ) :
    ∃ e : (F).obj C[n] ≅ dr[n],
      ∀ r (J : Fin r ↪o Fin n) (b : U[n]),
        e.hom.f r ((η).app (C[n].X r) (fun I ↦ if I = J then b else 0)) =
          AdicCompletion.evalOneₐ (hIdeal P[n]) b • exteriorPower.ιMulti T[n] r
            (fun j ↦ KaehlerDifferential.D ℤ _ (Ideal.Quotient.mk _ (MvPolynomial.X (J j) : P[n]))) := by
  obtain ⟨p, hs, hk, hf, hd⟩ := (identityChart n).special_fibre_termwise
  obtain ⟨e, he⟩ := sfr329_complex_iso C[n] dr[n] p hs
    (fun r x ↦ (hk r x).trans (exists_congr fun y ↦ by
      rw [show algebraMap S U[n] h • y = h • y from
        funext fun j ↦ (Algebra.smul_def h (y j)).symm]
      rfl)) (fun r x ↦ by
      simp only [Chart.complex, KaehlerDifferential.deRhamComplex, CochainComplex.of_d]
      exact hd r x)
  refine ⟨e, fun r J b ↦ (he r _).trans ?_⟩
  have hJ := hf r J b
  simp only [identityChart_map, AlgHom.id_apply] at hJ
  exact hJ

/-- Paper: Complete Lemma A.2.2.5, p. 460. Termwise specialization of the polynomial
chart along ℤ[q] → ℤ at q = 1, in the standard coordinates. -/
def specialReduction (n : ℕ) : (F).obj C[n] ≅ dr[n] := (sfr329_exists n).choose

/-- Paper: Complete Lemma A.2.2.5, p. 460. The class of b dX_J goes to b̄ dX̄_J. -/
theorem specialReduction_apply (n r : ℕ) (J : Fin r ↪o Fin n) (b : U[n]) :
    (specialReduction n).hom.f r ((η).app (C[n].X r) (fun I ↦ if I = J then b else 0)) =
      AdicCompletion.evalOneₐ (hIdeal P[n]) b • exteriorPower.ιMulti T[n] r
        (fun j ↦ KaehlerDifferential.D ℤ _ (Ideal.Quotient.mk _ (MvPolynomial.X (J j) : P[n]))) :=
  (sfr329_exists n).choose_spec r J b

/-- Paper: Complete Lemma A.3.2.4, p. 470. The comparison over S first passes from
derived to termwise reduction, then specializes the standard coordinate wedges. -/
def specialFibre (n : ℕ) :
    (D).functor.obj (DerivedCategory.Q.obj (C[n].extend emb)) ≅
      DerivedCategory.Q.obj (dr[n].extend emb) :=
  have := (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} ε).comparison_isIso_of_kFlat
    _ (sfr329_chart_kFlat (identityChart n))
  asIso ((D).comparison.app _) ≪≫ DerivedCategory.Q.mapIso
    ((HomologicalComplex.mapHomologicalComplexExtendIso (E) C[n] emb).symm ≪≫
      ((emb).extendFunctor _).mapIso (specialReduction n))

/-- Paper: Complete Lemma A.3.2.4, p. 470. The forward arrow uses the canonical
derived comparison and the coordinate formula of `specialReduction_apply`. -/
theorem specialFibre_def (n : ℕ) :
    (specialFibre n).hom = (D).comparison.app (C[n].extend emb) ≫
      DerivedCategory.Q.map ((HomologicalComplex.mapHomologicalComplexExtendIso (E) C[n] emb).inv ≫
        HomologicalComplex.extendMap (specialReduction n).hom emb) := by rfl

/-- The termwise map in `specialFibre` preserves the nonzero unit, even for zero variables. -/
theorem specialReduction_unit_witness (n : ℕ) :
    let J : Fin 0 ↪o Fin n := OrderEmbedding.ofIsEmpty
    let z := exteriorPower.zeroEquiv T[n] (Ω[T[n]⁄ℤ])
      ((specialReduction n).hom.f 0 ((η).app (C[n].X 0)
        (fun I ↦ if I = J then (1 : U[n]) else 0)))
    z = 1 ∧ z ≠ 0 := by
  intro J z
  have hz : z = 1 := by
    dsimp only [z]
    erw [specialReduction_apply, map_one, one_smul, exteriorPower.zeroEquiv_ιMulti]
  let ev₀ : P[n] →ₐ[S] S := MvPolynomial.aeval (fun _ ↦ (0 : S))
  let ev := (ε).comp ev₀.toRingHom
  have hh : hIdeal P[n] ≤ RingHom.ker ev := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change (ε) (ev₀ (algebraMap S P[n] h)) = 0
    simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coe_evalRingHom,
      h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  let l := Ideal.Quotient.lift (hIdeal P[n]) ev hh
  refine ⟨hz, fun h0 ↦ one_ne_zero (α := ℤ) ?_⟩
  exact (map_one l).symm.trans ((congrArg l (hz.symm.trans h0)).trans (map_zero l))

private theorem sfr329_flat (n r : ℕ) : Module.Flat ℤ (dr[n].X r) := by
  let : Algebra S ℤ := (ε).toAlgebra
  have : Module.Flat S U[n] := Module.Flat.trans S P[n] _
  have : Module.Flat S (C[n].X r) := by
    change Module.Flat S ((Fin r ↪o Fin n) → U[n])
    exact Module.Flat.trans S U[n] _
  have : Module.Flat ℤ (((F).obj C[n]).X r) := Module.Flat.baseChange S ℤ (C[n].X r)
  exact Module.Flat.of_linearEquiv (M := ((F).obj C[n]).X r) ((HomologicalComplex.eval _ _ r).mapIso
    (specialReduction n)).toLinearEquiv.symm

private theorem sfr329_inj (n : ℕ) :
    Function.Injective (algebraMap T[n] (T[n] ⊗[ℤ] ℚ)) := by
  let : Algebra S ℤ := (ε).toAlgebra
  obtain ⟨e, -⟩ := sfr329_term_iso (ModuleCat.of S P[n]) (ModuleCat.of ℤ T[n])
    (Ideal.Quotient.mk (hIdeal P[n])).toAddMonoidHom Ideal.Quotient.mk_surjective (fun x ↦ by
      change Ideal.Quotient.mk (hIdeal P[n]) x = 0 ↔ ∃ y : P[n], x = h • y
      rw [Ideal.Quotient.eq_zero_iff_mem, hIdeal, Ideal.mem_span_singleton]
      exact exists_congr fun y ↦ by rw [Algebra.smul_def])
  have : Module.Flat ℤ ((E).obj (ModuleCat.of S P[n])) := Module.Flat.baseChange S ℤ P[n]
  have : Module.Flat ℤ T[n] := Module.Flat.of_linearEquiv e.toLinearEquiv.symm
  exact Algebra.TensorProduct.includeLeft_injective («S» := ℤ)
    (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)

variable {d e : ℕ} (a : Fin e → P[d])
local notation "A" => P[d+e]
local notation "H" => AdicCompletion (hIdeal A) (span a)
local notation "inc" => AdicCompletion.of (hIdeal A) (span a)
local notation "π" => Ideal.Quotient.mk (hIdeal A)
local notation "ι" => algebraMap T[d] (T[d] ⊗[ℤ] ℚ)

-- Projection onto the constant summand of the divided-power contraction.
-- Use the rational embedding only to check integrality on each mixed symbol.
private theorem sfr329_coeff (u : T[d+e] →+* T[d])
    (hu : ∀ p, u ((π) p) = Ideal.Quotient.mk _ (augment a p)) :
    ∃ c : H →+ T[d], (∀ x, c (h • x) = 0) ∧
      ∀ p, c (inc (polynomial a p)) = u ((π) p) := by
  obtain ⟨ρ, sm, hk, hr, hb⟩ := special_fibre a
  let g := Algebra.TensorProduct.map u.toIntAlgHom (AlgHom.id ℤ ℚ)
  have hg (x : T[d+e]) : g (x ⊗ₜ[ℤ] (1 : ℚ)) = (ι) (u x) := rfl
  have hγ (j : Fin e) (m : ℕ) :
      g (rationalGamma m ((π) (equation a j) ⊗ₜ[ℤ] (1 : ℚ))) =
        if m = 0 then 1 else 0 := by
    have hz : augment a (equation a j) = 0 := by
      change equation a j ∈ RingHom.ker (augment a).toRingHom
      rw [ker_augment]
      exact Ideal.subset_span ⟨j, rfl⟩
    rw [rationalGamma, map_mul, map_pow, hg, hu, hz, map_zero, map_zero]
    split_ifs with hm
    · rw [hm, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, inv_one, hg, map_one, map_one]
    · rw [zero_pow hm, zero_mul]
  have hf (x : H) : ∃ y, (ι) y = g (ρ x) := by
    have hx := Set.mem_range_self (f := ρ) x
    rw [hr] at hx
    refine Submodule.span_induction (p := fun z _ ↦ ∃ y, (ι) y = g z) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨ν, rfl⟩
      refine ⟨∏ j, if ν j = 0 then 1 else 0, ?_⟩
      simp only [map_prod, hγ, apply_ite (ι), map_one, map_zero]
    · exact ⟨0, by rw [map_zero, map_zero]⟩
    · rintro _ _ _ _ ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨x+y, by rw [map_add, hx, hy, map_add]⟩
    · rintro b z _ ⟨y, hy⟩
      refine ⟨u b * y, ?_⟩
      rw [map_mul, hy, Algebra.smul_def, map_mul]
      rfl
  choose c hc using hf
  have hi := sfr329_inj d
  refine ⟨AddMonoidHom.mk' c (fun x y ↦ hi (by rw [hc, map_add, map_add, map_add, hc, hc])),
    fun x ↦ hi ?_, fun p ↦ hi ?_⟩
  · change (ι) (c _) = _
    rw [hc, (hk _).mpr ⟨x, (IsScalarTower.algebraMap_smul A h x).symm⟩, map_zero, map_zero]
  · have hp : polynomial a p = p • basisVector a (fun _ ↦ 0) := by
      apply Subtype.ext
      simp only [polynomial, Submodule.coe_smul, basisVector, mixed, symbol,
        Presentation.power_zero, Finset.prod_const_one, Algebra.smul_def, mul_one]
    change (ι) (c _) = _
    rw [hc, hp, map_smul, sm, hb, Algebra.smul_def, map_mul, map_prod]
    simp only [hγ, ↓reduceIte, Finset.prod_const_one, mul_one]
    rfl

private theorem sfr329_lift (M : ModuleCat.{0} S) (N : ModuleCat.{0} ℤ)
    (p : M →+ N) (hp : ∀ x, p (h • x) = 0) :
    ∃ f : (E).obj M ⟶ N, ∀ x, f ((η).app M x) = p x := by
  let j : M →+ (E).obj M := ((η).app M).hom.toAddMonoidHom
  have hj : Function.Surjective j := (sfr329_unit M).2
  have hk : j.ker ≤ p.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := ((sfr329_unit M).1 x).mp hx
    exact hp y
  let f := j.liftOfSurjective hj ⟨p, hk⟩
  have hf (x : M) : f (j x) = p x := j.liftOfRightInverse_comp_apply _ _ _ x
  exact ⟨ModuleCat.ofHom (show (E).obj M →ₗ[ℤ] N from
    { f with
      map_smul' := fun n x ↦
        (congrArg f (int_smul_eq_zsmul ((E).obj M).isModule n x)).trans
          ((map_zsmul f n x).trans (int_smul_eq_zsmul N.isModule n (f x)).symm) }),
    hf⟩

private theorem sfr329_terms (u : T[d+e] →+* T[d])
    (hu : ∀ p, u ((π) p) = Ideal.Quotient.mk _ (augment a p)) (r : ℕ) :
    ∃ f : (E).obj ((complex a).X r) ⟶ dr[d].X r,
      ∀ (J : Fin r ↪o Fin (d+e)) (p : A),
        f ((η).app ((complex a).X r) (fun I ↦ if I = J then inc (polynomial a p) else 0)) =
          u ((π) p) • exteriorPower.ιMulti T[d] r
            (fun j ↦ KaehlerDifferential.D ℤ _ (u ((π) (MvPolynomial.X (J j))))) := by
  obtain ⟨c, hz, hc⟩ := sfr329_coeff a u hu
  let w := fun J : Fin r ↪o Fin (d+e) ↦ exteriorPower.ιMulti T[d] r
    (fun j ↦ KaehlerDifferential.D ℤ _ (u ((π) (MvPolynomial.X (J j)))))
  let p : ((Fin r ↪o Fin (d+e)) → H) →+ ⋀[T[d]]^r (Ω[T[d]⁄ℤ]) :=
    AddMonoidHom.mk' (fun x ↦ ∑ J, c (x J) • w J) (fun x y ↦ by
      simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib])
  have hp (x) : p (h • x) = 0 := by
    change ∑ J, c (h • x J) • w J = 0
    simp only [hz, zero_smul, Finset.sum_const_zero]
  obtain ⟨f, hf⟩ := sfr329_lift ((complex a).X r) (dr[d].X r) p hp
  refine ⟨f, fun J b ↦ (hf _).trans ?_⟩
  change ∑ K, c (if K = J then inc (polynomial a b) else 0) • w K = u ((π) b) • w J
  rw [Finset.sum_eq_single J, ite_eq_left rfl, hc]
  · intro K _ hK
    rw [ite_eq_right hK, map_zero, zero_smul]
  · exact fun hJ ↦ (hJ (Finset.mem_univ J)).elim

section
variable {R M : Type} [CommRing R] [Algebra S R] [AddCommGroup M] [Module R M]
  [Module S M] [IsScalarTower S R M]

private theorem sfr329_approximate (x : AdicCompletion (hIdeal R) M) :
    ∃ z : M, ∃ y, x = AdicCompletion.of (hIdeal R) M z + h • y := by
  obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval (hIdeal R) M 1 x)
  have hI : (hIdeal R).FG := Submodule.fg_span_singleton _
  have hx : x - AdicCompletion.of (hIdeal R) M z ∈
      (hIdeal R) ^ 1 • (⊤ : Submodule R (AdicCompletion (hIdeal R) M)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub,
      AdicCompletion.eval_of, hz, sub_self]
  rw [pow_one] at hx
  change _ ∈ (Ideal.span {algebraMap S R h} : Ideal R) •
    (⊤ : Submodule R (AdicCompletion (hIdeal R) M)) at hx
  rw [Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hx
  obtain ⟨y, _, hy⟩ := hx
  exact ⟨z, y, by rw [← IsScalarTower.algebraMap_smul R, hy, add_sub_cancel]⟩

-- For a flat target it is enough to test polynomial wedges. Modulo h every
-- coefficient lifts from the span, and its denominator specializes to a
-- nonzero integer, which acts injectively on the target.
private theorem sfr329_ext {ι' : Type} [Fintype ι'] {N : ModuleCat.{0} ℤ} [Module.Flat ℤ N]
    {B : Type} (b : B → M) (hb : ∀ z : M, ∃ t : S, (ε) t ≠ 0 ∧ ∃ p, t • z = b p)
    (f g : (E).obj (ModuleCat.of S (ι' → AdicCompletion (hIdeal R) M)) ⟶ N)
    (he : ∀ (J : ι') (p : B),
      let x := (η).app (ModuleCat.of S (ι' → AdicCompletion (hIdeal R) M))
        (fun I ↦ if I = J then AdicCompletion.of (hIdeal R) M (b p) else 0)
      f x = g x) : f = g := by
  let V := ModuleCat.of S (ι' → AdicCompletion (hIdeal R) M)
  let j : V →+ (E).obj V := ((η).app V).hom.toAddMonoidHom
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (sfr329_unit V).2 x
  change f.hom (j y) = g.hom (j y)
  rw [← Finset.univ_sum_single (show ι' → AdicCompletion (hIdeal R) M from y)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  obtain ⟨z, v, hv⟩ := sfr329_approximate (y J)
  have hj (w : V) : j (h • w) = 0 := ((sfr329_unit V).1 _).mpr ⟨w, rfl⟩
  have hj' (t : S) (w : V) : j (t • w) = (ε) t • j w :=
    map_smul ((η).app V).hom t w
  rw [hv, Pi.single_add, Pi.single_smul, map_add, hj, add_zero]
  obtain ⟨t, ht, p, hp⟩ := hb z
  apply Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero ht)
  dsimp only
  rw [← f.hom.map_smul, ← g.hom.map_smul]
  refine (congrArg f.hom (hj' t _).symm).trans (Eq.trans ?_ (congrArg g.hom (hj' t _)))
  rw [← Pi.single_smul, ← IsScalarTower.algebraMap_smul R,
    ← map_smul, IsScalarTower.algebraMap_smul, hp]
  have hs (w : AdicCompletion (hIdeal R) M) :
      Pi.single J w = fun I ↦ if I = J then w else 0 := by
    funext I
    by_cases hi : I = J <;> simp [hi]
  rw [hs]
  exact he J p
end

private theorem sfr329_den (z : span a) :
    ∃ t : S, (ε) t ≠ 0 ∧ ∃ p, t • z = polynomial a p := by
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.mk'_surjective (scalarDenoms A) z.val
  have hd : ∃ t : S, (ε) t ≠ 0 ∧ algebraMap S A t = s.val := by
    refine Submonoid.closure_induction (motive := fun y _ ↦ ∃ t : S, (ε) t ≠ 0 ∧
      algebraMap S A t = y) ?_ ?_ ?_ s.property
    · rintro _ ⟨n, rfl⟩
      exact ⟨ADII.qInt (n+1), by rw [Polynomial.coe_evalRingHom, qInt_eval_one]; positivity, rfl⟩
    · exact ⟨1, by rw [map_one]; exact one_ne_zero, map_one _⟩
    · rintro _ _ _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      exact ⟨u*v, by rw [map_mul]; exact mul_ne_zero hu hv, map_mul _ _ _⟩
  obtain ⟨t, ht, he⟩ := hd
  refine ⟨t, ht, p, Subtype.ext ?_⟩
  rw [← IsScalarTower.algebraMap_smul A, he, Submodule.coe_smul, Algebra.smul_def,
    ← hs, mul_comm, IsLocalization.mk'_spec]
  rfl

section
variable {B : Type} [CommRing B] [Algebra S B] {N : ℕ}
private theorem sfr329_shift_X (j k : Fin N) :
    jacksonShift j (MvPolynomial.X k : P[N]) =
      if k = j then MvPolynomial.C Polynomial.X * MvPolynomial.X k else MvPolynomial.X k :=
  MvPolynomial.aeval_X _ _

private theorem sfr329_chart_scaling_alg {n : ℕ} (g : Chart S B n) (i : Fin n) (p : P[n]) :
    g.scaling i (algebraMap B (AdicCompletion (hIdeal B) B) (g.map p)) =
      algebraMap B _ (g.map (Masullo.ADII.jacksonShift i p)) := by
  have key : ((g.scaling i).toAlgHom.comp
      ((IsScalarTower.toAlgHom S B (AdicCompletion (hIdeal B) B)).comp g.map)) =
      (IsScalarTower.toAlgHom S B _).comp (g.map.comp (Masullo.ADII.jacksonShift i)) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom,
      sfr329_shift_X]
    have hc := (g.scaling_spec i).2.2.2 j
    simp only [Chart.coord] at hc
    rw [hc]
    split_ifs
    · rw [map_mul, map_mul, MvPolynomial.algHom_C, ← IsScalarTower.algebraMap_apply]
    · rfl
  exact AlgHom.congr_fun key p

private theorem sfr329_chart_jackson_alg {n : ℕ} (g : Chart S B n) (i : Fin n) (p : P[n]) :
    g.jackson i (algebraMap B (AdicCompletion (hIdeal B) B) (g.map p)) =
      algebraMap B _ (g.map (jacksonPolynomial i p)) := by
  refine (g.existsUnique_difference i _).unique (g.jackson_spec i _) ?_
  rw [sfr329_chart_scaling_alg, ← map_sub, ← map_sub, ← Masullo.ADII.jacksonPolynomial_difference,
    map_mul, map_mul, map_mul, map_mul, MvPolynomial.algHom_C, ← IsScalarTower.algebraMap_apply,
    Chart.coord]

end

local notation "α" => algebraMap A U[d+e]

private theorem sfr329_chart_d (r : ℕ) (x : (Fin r ↪o Fin (d+e)) → A) :
    C[d+e].d r (r+1) (fun J ↦ (α) (x J)) =
      fun I ↦ (α) (ADII.jacksonDifferential jacksonPolynomial r x I) := by
  have hd : C[d+e].d r (r+1) = ModuleCat.ofHom ((identityChart (d+e)).differential r) :=
    CochainComplex.of_d (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin (d+e)) → U[d+e]))
      (fun b ↦ ModuleCat.ofHom ((identityChart (d+e)).differential b)) r
  rw [hd]
  funext I
  change (identityChart (d+e)).differential r (fun J ↦ (α) (x J)) I = _
  simp only [Chart.differential_apply, ADII.jacksonDifferential,
    LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := sfr329_chart_jackson_alg (identityChart (d+e)) (I j) (x (j.succAboveOrderEmb.trans I))
  rw [identityChart_map, AlgHom.id_apply, AlgHom.id_apply] at hj
  rw [hj, ← Int.cast_smul_eq_zsmul S, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem sfr329_graph_d (r : ℕ) (x : (Fin r ↪o Fin (d+e)) → A) :
    (complex a).d r (r+1) (fun J ↦ inc (polynomial a (x J))) =
      fun I ↦ inc (polynomial a (ADII.jacksonDifferential jacksonPolynomial r x I)) := by
  have hd : (complex a).d r (r+1) =
      ModuleCat.ofHom (ADII.jacksonDifferential (partialOp a) r) :=
    CochainComplex.of_d (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin (d+e)) → H))
      (fun b ↦ ModuleCat.ofHom (ADII.jacksonDifferential (partialOp a) b)) r
  let b : A →+ H := AddMonoidHom.mk' (fun p ↦ inc (polynomial a p)) (fun p q ↦ by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (map_add (algebraMap A _) p q)))
  rw [hd]
  funext I
  change ADII.jacksonDifferential (partialOp a) r _ I =
    b (ADII.jacksonDifferential jacksonPolynomial r x I)
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (_ • ·) ?_
  rw [partialOp_of]
  apply congrArg (inc)
  apply Subtype.ext
  exact (congrArg (localPartial (I j)) (IsLocalization.mk'_one _ _).symm).trans
    ((localPartial_fraction _ _ _).trans (IsLocalization.mk'_one _ _))

private theorem sfr329_sum {J M : Type} [Fintype J] [AddCommGroup M] [Module S M]
    {N : ModuleCat.{0} ℤ} (f : (E).obj (ModuleCat.of S (J → M)) ⟶ N) (x : J → M) :
    f ((η).app (ModuleCat.of S (J → M)) x) =
      ∑ j, f ((η).app (ModuleCat.of S (J → M)) (fun i ↦ if i = j then x j else 0)) := by
  let p := f.hom.toAddMonoidHom.comp (((η).app (ModuleCat.of S (J → M))).hom.toAddMonoidHom)
  refine (congrArg p (Finset.univ_sum_single x).symm).trans ((map_sum p _ _).trans ?_)
  refine Finset.sum_congr rfl fun j _ ↦ congrArg p ?_
  funext i
  by_cases hi : i = j <;> simp [hi]

private theorem sfr329_ordinary {n : ℕ} (u : T[n] →+* T[d]) (r : ℕ)
    (J : Fin r ↪o Fin n) (p : P[n]) :
    ((specialReduction n).hom ≫ EtaleSite.ordinaryMap u).f r
      ((η).app (C[n].X r) (fun I ↦ if I = J then algebraMap P[n] U[n] p else 0)) =
      u (Ideal.Quotient.mk _ p) • exteriorPower.ιMulti T[d] r
        (fun j ↦ KaehlerDifferential.D ℤ _ (u (Ideal.Quotient.mk _ (MvPolynomial.X (J j))))) := by
  refine (congrArg ((EtaleSite.ordinaryMap u).f r)
    (specialReduction_apply n r J (algebraMap P[n] U[n] p))).trans ?_
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AdicCompletion.evalOneₐ_of]
  exact EtaleSite.ordinaryMap_apply u r _ (fun j ↦ Ideal.Quotient.mk _ (MvPolynomial.X (J j)))

private theorem sfr329_natural {M N : ModuleCat.{0} S} (f : M ⟶ N) (x : M) :
    (E).map f ((η).app M x) = (η).app N (f x) :=
  (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp ((η).naturality f)) x).symm

private theorem sfr329_ambient (u : T[d+e] →+* T[d]) (r : ℕ)
    (f : (E).obj ((complex a).X r) ⟶ dr[d].X r)
    (hf : ∀ (J : Fin r ↪o Fin (d+e)) (p : A),
      f ((η).app ((complex a).X r) (fun I ↦ if I = J then inc (polynomial a p) else 0)) =
        u ((π) p) • exteriorPower.ιMulti T[d] r
          (fun j ↦ KaehlerDifferential.D ℤ _ (u ((π) (MvPolynomial.X (J j))))))
    (x : (Fin r ↪o Fin (d+e)) → A) :
    f ((η).app ((complex a).X r) (fun J ↦ inc (polynomial a (x J)))) =
      ((specialReduction (d+e)).hom ≫ EtaleSite.ordinaryMap u).f r
        ((η).app (C[d+e].X r) (fun J ↦ (α) (x J))) := by
  let g := ((specialReduction (d+e)).hom ≫ EtaleSite.ordinaryMap u).f r
  refine (sfr329_sum f (fun J ↦ inc (polynomial a (x J)))).trans (Eq.trans ?_
    (sfr329_sum g (fun J ↦ (α) (x J))).symm)
  exact Finset.sum_congr rfl fun J _ ↦ (hf J _).trans (sfr329_ordinary u r J _).symm

-- On polynomial forms both differentials come from the same Jackson
-- differential. After restriction the latter is the ordinary differential
-- by the chart comparison and naturality of the de Rham complex.
private theorem sfr329_restrict (u : T[d+e] →+* T[d])
    (hu : ∀ p, u ((π) p) = Ideal.Quotient.mk _ (augment a p)) :
    ∃ f : (F).obj (complex a) ⟶ dr[d],
      ∀ r (J : Fin r ↪o Fin (d+e)) (p : A),
        f.f r ((η).app ((complex a).X r) (fun I ↦ if I = J then inc (polynomial a p) else 0)) =
          u ((π) p) • exteriorPower.ιMulti T[d] r
            (fun j ↦ KaehlerDifferential.D ℤ _ (u ((π) (MvPolynomial.X (J j))))) := by
  choose f hf using sfr329_terms a u hu
  refine ⟨⟨f, ?_⟩, hf⟩
  intro r s hrs
  obtain rfl : r + 1 = s := hrs
  have := sfr329_flat d (r+1)
  apply sfr329_ext (R := A) (ι' := Fin r ↪o Fin (d+e)) (N := dr[d].X (r+1))
    (polynomial a) (sfr329_den a)
  intro J p
  let x := fun I ↦ if I = J then p else 0
  have hx : (fun I ↦ if I = J then inc (polynomial a p) else 0) =
      fun I ↦ inc (polynomial a (x I)) := by
    have hz : polynomial a 0 = 0 := Subtype.ext (map_zero (algebraMap A _))
    funext I
    simp only [x, apply_ite (polynomial a), hz, apply_ite (inc), map_zero]
  let g := (specialReduction (d+e)).hom ≫ EtaleSite.ordinaryMap u
  let y := fun J ↦ (α) (x J)
  dsimp only
  rw [hx]
  change dr[d].d r (r+1) (f r ((η).app ((complex a).X r) (fun I ↦ inc (polynomial a (x I))))) =
    f (r+1) ((E).map ((complex a).d r (r+1)) ((η).app ((complex a).X r) (fun I ↦ inc (polynomial a (x I)))))
  erw [sfr329_natural, sfr329_graph_d, sfr329_ambient a u r _ (hf r),
    sfr329_ambient a u (r+1) _ (hf (r+1))]
  have hcomm := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (g.comm r (r+1)))
    ((η).app (C[d+e].X r) y)
  refine hcomm.trans (congrArg (g.f (r+1)) ?_)
  exact (sfr329_natural (C[d+e].d r (r+1)) y).trans
    (congrArg ((η).app _) (sfr329_chart_d r x))

private theorem sfr329_factor {n : ℕ} (v : Fin n ↪o Fin (d+e))
    (i : C[n] ⟶ complex a) (hi : IsFactor a v i)
    (u : T[d+e] →+* T[d]) (w : T[n] →+* T[d])
    (hw : ∀ p : P[n], u ((π) (MvPolynomial.rename v p)) = w (Ideal.Quotient.mk _ p))
    (f : (F).obj (complex a) ⟶ dr[d])
    (hf : ∀ r (J : Fin r ↪o Fin (d+e)) (p : A),
      f.f r ((η).app ((complex a).X r) (fun I ↦ if I = J then inc (polynomial a p) else 0)) =
        u ((π) p) • exteriorPower.ιMulti T[d] r
          (fun j ↦ KaehlerDifferential.D ℤ _ (u ((π) (MvPolynomial.X (J j))))))
    (g : (F).obj C[n] ⟶ dr[d])
    (hg : ∀ r (J : Fin r ↪o Fin n) (p : P[n]),
      g.f r ((η).app (C[n].X r) (fun I ↦ if I = J then algebraMap P[n] U[n] p else 0)) =
        w (Ideal.Quotient.mk _ p) • exteriorPower.ιMulti T[d] r
          (fun j ↦ KaehlerDifferential.D ℤ _ (w (Ideal.Quotient.mk _ (MvPolynomial.X (J j)))))) :
    (F).map i ≫ f = g := by
  apply HomologicalComplex.hom_ext
  intro r
  have := sfr329_flat d r
  apply sfr329_ext (R := P[n]) (ι' := Fin r ↪o Fin n) (N := dr[d].X r)
    (id : P[n] → P[n]) (fun z ↦ ⟨1, by rw [map_one]; exact one_ne_zero, z, one_smul _ _⟩)
  intro J p
  have hp : AdicCompletion.of (hIdeal P[n]) P[n] (id p) = algebraMap P[n] U[n] p := by
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, id_eq]
  dsimp only
  rw [hp]
  refine (congrArg (f.f r) (sfr329_natural (i.f r) _)).trans ?_
  rw [hi, hf, hw]
  refine Eq.trans ?_ (hg r J p).symm
  have hx (j : Fin n) : u ((π) (MvPolynomial.X (v j))) =
      w (Ideal.Quotient.mk _ (MvPolynomial.X j)) := by
    rw [← hw, MvPolynomial.rename_X]
  simp only [RelEmbedding.trans_apply, hx]
  rfl

-- The quasi-isomorphism underlying pullback_comp_iX uses the one-variable
-- contraction in Graphs/JacksonMaps/QuasiIso. Thus it suffices to identify
-- its special-fibre inverse by postcomposing both inclusions with restriction.
private theorem sfr329_blocks (w : T[e] →+* T[d])
    (hw : ∀ p, w (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (substitution a p)) :
    ∃ f : (F).obj (complex a) ⟶ dr[d],
      (F).map (iX a) ≫ f = (specialReduction d).hom ∧
      (F).map (iY a) ≫ f = (specialReduction e).hom ≫ EtaleSite.ordinaryMap w := by
  let X : AffineChart := ⟨CommAlgCat.of S A, d+e, identityChart (d+e)⟩
  let Y : AffineChart := ⟨CommAlgCat.of S P[d], d, identityChart d⟩
  obtain ⟨u, hu⟩ := (EtaleSite.exists_fibreMap (X := X) (Y := Y) (augment a)).exists
  have hu' (p : A) : u ((π) p) = Ideal.Quotient.mk (hIdeal P[d]) (augment a p) := hu p
  obtain ⟨f, hf⟩ := sfr329_restrict a u hu'
  refine ⟨f, sfr329_factor a _ _ (factors_spec a).1 u (RingHom.id _) ?_ f hf _ ?_,
    sfr329_factor a _ _ (factors_spec a).2 u w ?_ f hf _ (sfr329_ordinary w)⟩
  · intro p
    exact (hu' _).trans (congrArg (Ideal.Quotient.mk _) (AlgHom.congr_fun (augment_factors a).1 p))
  · intro r J p
    refine (specialReduction_apply d r J _).trans ?_
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalOneₐ_of]
    rfl
  · intro p
    exact (hu' _).trans ((congrArg (Ideal.Quotient.mk _)
      (AlgHom.congr_fun (augment_factors a).2 p)).trans (hw p).symm)

open HomologicalComplex

private theorem sfr329_square {K L : CochainComplex (ModuleCat.{0} S) ℕ}
    {N : CochainComplex (ModuleCat.{0} ℤ) ℕ} (i : K ⟶ L) (f : (F).obj L ⟶ N) :
    (D).functor.map (DerivedCategory.Q.map (extendMap i emb)) ≫
      (D).comparison.app (L.extend emb) ≫ DerivedCategory.Q.map
        ((mapHomologicalComplexExtendIso (E) L emb).inv ≫ extendMap f emb) =
    (D).comparison.app (K.extend emb) ≫ DerivedCategory.Q.map
        ((mapHomologicalComplexExtendIso (E) K emb).inv ≫ extendMap ((F).map i ≫ f) emb) := by
  have hn : (D).functor.map (DerivedCategory.Q.map (extendMap i emb)) ≫
      (D).comparison.app (L.extend emb) = (D).comparison.app (K.extend emb) ≫
        DerivedCategory.Q.map (((E).mapHomologicalComplex (.up ℤ)).map (extendMap i emb)) :=
    (D).comparison.naturality _
  erw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp, ← Category.assoc,
    mapHomologicalComplexExtendIso_inv_naturality, Category.assoc, extendMap_comp]

private theorem sfr329_pullback (w : T[e] →+* T[d])
    (hw : ∀ p, w (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (substitution a p)) :
    (D).functor.map (pullback a) ≫ (specialFibre d).hom =
      (specialFibre e).hom ≫ DerivedCategory.Q.map (extendMap (EtaleSite.ordinaryMap w) emb) := by
  obtain ⟨f, hx, hy⟩ := sfr329_blocks a w hw
  have hX := sfr329_square (iX a) f
  have hY := sfr329_square (iY a) f
  rw [hx, ← specialFibre_def] at hX
  erw [← hX, ← Category.assoc, ← Functor.map_comp, pullback_comp_iX a, hY, hy,
    specialFibre_def e, extendMap_comp, Category.assoc, ← Functor.map_comp, Category.assoc]
  rfl

end
end Graph

/-- Paper: Complete Lemma A.3.2.4, p. 470. Every polynomial graph roof specializes to
ordinary pullback under the fixed comparisons `Graph.specialFibre`, including for
noninvertible substitutions. The comparisons send 1 ⊗ b dX_J to b̄ dX̄_J.
Deviation: as in `Graph.pullback`, the roof is taken over S, forgetting the completed
base action. The derived comparison uses evaluation at q = 1 on S. -/
theorem Graph.pullback_special_fibre :
    let red := (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
      (Polynomial.evalRingHom (1 : ℤ))).functor
    ∀ (n k : ℕ) (a : Fin k → P[n]),
      let X : AffineChart := ⟨CommAlgCat.of S P[k], k, Graph.identityChart k⟩
      let Y : AffineChart := ⟨CommAlgCat.of S P[n], n, Graph.identityChart n⟩
      let u := (EtaleSite.exists_fibreMap (X := X) (Y := Y) (Graph.substitution a)).exists.choose
      red.map (Graph.pullback a) ≫ (Graph.specialFibre n).hom =
        (Graph.specialFibre k).hom ≫ DerivedCategory.Q.map
          (HomologicalComplex.extendMap (EtaleSite.ordinaryMap u) ComplexShape.embeddingUpNat) := by
  intro red n k a X Y u
  exact Graph.sfr329_pullback a u
    (EtaleSite.exists_fibreMap (X := X) (Y := Y) (Graph.substitution a)).exists.choose_spec

section

open scoped Pointwise

private theorem w354_21_mixed_specialization {A R : Type*}
    [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : Presentation A R) (hr : U.RegularEquations) :
    let E := U.classicalEnvelope
    let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A))
    ∃ ρ : AdicCompletion (hIdeal A) U.mixedSpan →+ E.object,
      Function.Surjective ρ ∧ (∀ b z, ρ (b • z) = red b * ρ z) ∧
      (∀ z, ρ z = 0 ↔ ∃ y, z = (algebraMap S A ADII.h) • y) ∧
      ∀ ν, ρ (AdicCompletion.of (hIdeal A) _ (U.generator ν)) =
        ∏ j, E.object.dividedPowers.dpow (ν j) (red (U.equation j)) := by
  intro E red
  let hA := algebraMap S A ADII.h
  let V := (Fin U.arity → ℕ) →₀ A
  let D := U.mixedSpan
  let N := hA • (⊤ : Submodule A V) ⊔ U.relations
  let M := hA • (⊤ : Submodule A D)
  let N₁ := (hA ^ 1) • (⊤ : Submodule A V) ⊔ U.relations
  let M₁ := (hA ^ 1) • (⊤ : Submodule A D)
  have hN₁ : N₁ = N := by simp only [N₁, N, pow_one]
  have hM₁ : M₁ = M := by simp only [M₁, M, pow_one]
  have hmod : ∃ m : (V ⧸ N₁) ≃ₗ[A] (D ⧸ M₁),
      ∀ v, m (N₁.mkQ v) = M₁.mkQ (U.realize v) := U.relations_mod hr 1
  rw [hN₁, hM₁] at hmod
  obtain ⟨m, hm⟩ := hmod
  obtain ⟨c, hc, -⟩ := U.relations_classical hr
  let Q := (hIdeal A) ^ 1 • (⊤ : Submodule A D)
  have hQ : Q = M := by
    simp only [Q, M, pow_one, hIdeal, Submodule.ideal_span_singleton_smul, hA]
  let ev := AdicCompletion.eval (hIdeal A) D 1
  let l := (Submodule.quotEquivOfEq Q M hQ).trans m.symm
  let ρ := c.toAddMonoidHom.comp (l.toLinearMap.comp ev).toAddMonoidHom
  have he (v : V) : ρ (AdicCompletion.of (hIdeal A) D (U.realize v)) = c (N.mkQ v) := by
    change c (m.symm (Submodule.quotEquivOfEq Q M hQ (ev _))) = _
    rw [AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
      ← Submodule.mkQ_apply, ← hm, LinearEquiv.symm_apply_apply]
  refine ⟨ρ, c.surjective.comp (l.surjective.comp (AdicCompletion.eval_surjective _ _ _)), ?_, ?_, ?_⟩
  · intro b z
    have hs (v : V) : c (N.mkQ (b • v)) = red b * c (N.mkQ v) := by
      induction v using Finsupp.induction_linear with
      | zero => rw [smul_zero, map_zero, map_zero, mul_zero]
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, map_add, map_add, mul_add]
      | single ν x =>
        rw [Finsupp.smul_single, smul_eq_mul, hc, hc, ← mul_assoc]
        exact congrArg (· * _) (map_mul red b x)
    obtain ⟨v, hv⟩ := (Submodule.mkQ_surjective N) (l (ev z))
    change c (l (ev (b • z))) = red b * c (l (ev z))
    rw [map_smul, map_smul, ← hv, ← map_smul]
    exact hs v
  · intro z
    have hfg : (hIdeal A).FG := Submodule.fg_span_singleton _
    change c (l (ev z)) = 0 ↔ _
    rw [map_eq_zero_iff _ c.injective, map_eq_zero_iff _ l.injective,
      ← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval hfg]
    change z ∈ (hIdeal A) ^ 1 • (⊤ : Submodule A (AdicCompletion (hIdeal A) D)) ↔ _
    rw [pow_one]
    change z ∈ (Ideal.span {hA} : Ideal A) •
      (⊤ : Submodule A (AdicCompletion (hIdeal A) D)) ↔ _
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, eq_comm]
    rfl
  · intro ν
    rw [← one_smul A (U.generator ν), ← Finsupp.linearCombination_single,
      ← Presentation.realize, he, hc, map_one (Ideal.Quotient.mk (hIdeal A)),
      map_one U.classicalEnvelope.algebraMap.toRingHom, one_mul]
    rfl

end

section

open Graph


/-- Paper: Complete Proposition A.3.1.7, p. 467. The ordinary PD envelope itself is the special
fibre of the h-completed graph coefficients. The map on mixed symbols uses its
divided powers and the kernel consists precisely of the h-multiples. -/
theorem Graph.special_fibre_pd {d e : ℕ} (a : Fin e → P[d]) :
    let A := P[d+e]
    let E := (Graph.presentation a).classicalEnvelope
    let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A))
    ∃ ρ : AdicCompletion (hIdeal A) (Graph.span a) →+ E.object,
      Function.Surjective ρ ∧ (∀ b : A, ∀ z, ρ (b • z) = red b * ρ z) ∧
      (∀ z, ρ z = 0 ↔ ∃ y, z = (algebraMap S A ADII.h) • y) ∧
      ∀ ν, ρ (AdicCompletion.of (hIdeal A) _ (Graph.basisVector a ν)) =
        ∏ j, E.object.dividedPowers.dpow (ν j) (red (Graph.equation a j)) := by
  intro A E red
  let U := presentation a
  have hlist : List.ofFn U.equation = List.ofFn (equation a) := (presentation_spec a).2.1
  have hlen : U.arity = e := by
    simpa only [List.length_ofFn] using congrArg List.length hlist
  let i := finCongr hlen
  have hi (j : Fin U.arity) : U.equation j = equation a (i j) := by
    have hj := List.getElem_of_eq hlist (i := j.val) (by rw [List.length_ofFn]; exact j.isLt)
    rw [List.getElem_ofFn, List.getElem_ofFn] at hj
    exact (congrArg U.equation (Fin.ext rfl)).trans
      (hj.trans (congrArg (equation a) (Fin.ext rfl)))
  have hm (ν : Fin e → ℕ) : U.mixed (ν ∘ i) = mixed a ν := by
    simp only [Presentation.mixed, mixed, symbol, Function.comp_apply, hi]
    exact i.prod_comp (fun j ↦ symbol a j (ν j))
  have hspan : span a = U.mixedSpan := by
    rw [span, Presentation.mixedSpan]
    congr 1
    apply Set.Subset.antisymm
    · rintro _ ⟨ν, rfl⟩
      exact ⟨ν ∘ i, hm ν⟩
    · rintro _ ⟨ν, rfl⟩
      refine ⟨ν ∘ i.symm, ?_⟩
      rw [← hm]
      simp only [Function.comp_def, Equiv.symm_apply_apply]
  let l := LinearEquiv.ofEq _ _ hspan
  let L := (AdicCompletion.congr (hIdeal A) l).restrictScalars A
  have hl (ν : Fin e → ℕ) : l (basisVector a ν) = U.generator (ν ∘ i) :=
    Subtype.ext (hm ν).symm
  have hr : U.RegularEquations := by
    rw [Presentation.RegularEquations, hlist]
    exact regular_equations a
  obtain ⟨ρ, hs, hsmul, hk, hb⟩ := w354_21_mixed_specialization U hr
  refine ⟨ρ.comp L.toLinearMap.toAddMonoidHom, hs.comp L.surjective, ?_, ?_, ?_⟩
  · intro b z
    change ρ (L (b • z)) = red b * ρ (L z)
    rw [map_smul, hsmul]
  · intro z
    change ρ (L z) = 0 ↔ _
    rw [hk]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨w, rfl⟩ := L.surjective y
      exact ⟨w, L.injective (hy.trans (map_smul L _ _).symm)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨L y, map_smul L _ _⟩
  · intro ν
    change ρ (AdicCompletion.map (hIdeal A) l.toLinearMap (AdicCompletion.of _ _ _)) = _
    rw [AdicCompletion.map_of]
    change ρ (AdicCompletion.of (hIdeal A) _ (l (basisVector a ν))) = _
    refine (congrArg (fun x ↦ ρ (AdicCompletion.of (hIdeal A) _ x)) (hl ν)).trans ?_
    refine (hb (ν ∘ i)).trans ?_
    let g := fun j ↦ E.object.dividedPowers.dpow (ν j) (red (equation a j))
    refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans (i.prod_comp g)
    exact congrArg (fun x ↦ E.object.dividedPowers.dpow (ν (i j)) (red x)) (hi j)

end

section

open TauCeti

private theorem ts_lambda_two_add {R : Type*} [CommRing R] (Λ : PreLambdaStructure R) (u v : R) :
    Λ.lambda 2 (u + v) = Λ.lambda 2 u + u * v + Λ.lambda 2 v := by
  rw [Λ.lambda_add]
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Λ.lambda_zero, Λ.lambda_one, one_mul, mul_one]
  ring

private theorem ts_jackson_monomial (m : Fin 1 →₀ ℕ) (c : S) :
    ADII.jacksonPolynomial 0 (MvPolynomial.monomial m c) =
      ADII.qInt (m 0) • MvPolynomial.monomial (m - Finsupp.single 0 1) c := by
  exact Finsupp.lsum_single S (fun d : Fin 1 →₀ ℕ =>
    ADII.qInt (d 0) • MvPolynomial.monomial (d - Finsupp.single 0 1)) m c

private theorem ts_qInt_two : ADII.qInt 2 = 1 + Polynomial.X := by
  simp only [ADII.qInt_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    zero_add]

end

/-- Paper: Complete Example A.3.2.3, p. 469. The integral quadratic numerator and the discrepancy
in differentiating a translated square. These use the ordinary toric structures on
both polynomial factors. -/
theorem Graph.translation_square :
    let t : P[1] := MvPolynomial.X 0
    let a : Fin 1 → P[1] := fun _ ↦ t+1
    let f := Graph.equation a 0
    let x := Graph.left 1 1 t
    let loc := algebraMap P[2] (Localization (scalarDenoms P[2]))
    let hA : P[2] := MvPolynomial.C ADII.h
    loc (MvPolynomial.C (1+Polynomial.X)) * Graph.symbol a 0 2 =
      loc (f^2-hA*(x+1)*f-hA*x) ∧
      (MvPolynomial.C (ADII.qInt 2) * (t+1)) - ADII.jacksonPolynomial 0 ((t+1)^2) =
        MvPolynomial.C ADII.h := by
  intro t a f x loc hA
  refine ⟨?_, ?_⟩
  · let U := Graph.presentation a
    let Y : P[1 + 1] := MvPolynomial.X (Fin.natAdd 1 0)
    have hx : x = MvPolynomial.X (Fin.castAdd 1 0) := by
      simp only [x, t, Graph.left, MvPolynomial.rename_X]
    have hf : f = Y + (-x + -1) := by
      simp only [f, Graph.equation, Y, x, map_add, map_one, a]
      ring
    have hker : f ∈ RingHom.ker U.ε.toRingHom := by
      rw [(Graph.presentation_spec a).1, Graph.ker_augment]
      exact Ideal.subset_span ⟨0, rfl⟩
    have hp := U.power_two f hker
    have hlx : U.lambda.IsLine x := hx ▸ (Graph.presentation_spec a).2.2 _
    have hlY : U.lambda.IsLine Y := (Graph.presentation_spec a).2.2 _
    have hl2 : U.lambda.lambda 2 f = x ^ 2 + x + 1 - Y * (x + 1) := by
      rw [hf, ts_lambda_two_add, ts_lambda_two_add, hlY.lambda_eq_zero le_rfl, hlx.lambda_neg,
        U.special.isLine_one.lambda_neg]
      ring
    rw [← ts_qInt_two, Graph.symbol, ← MvPolynomial.algebraMap_eq]
    refine hp.trans (congrArg _ ?_)
    rw [hl2, MvPolynomial.algebraMap_eq, hf]
    ring
  · have hsq : (t + 1) ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) 1 +
        MvPolynomial.monomial (Finsupp.single 0 1) 2 + MvPolynomial.monomial 0 1 := by
      rw [← MvPolynomial.C_apply, ← MvPolynomial.X_pow_eq_monomial,
        ← MvPolynomial.C_mul_X_eq_monomial]
      simp only [t, map_ofNat, map_one]
      ring
    rw [hsq, map_add, map_add, ts_jackson_monomial, ts_jackson_monomial, ts_jackson_monomial]
    simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply, zero_tsub,
      ← Finsupp.single_tsub]
    have h0 : ADII.qInt 0 = 0 := by
      simp only [ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty]
    have h1 : ADII.qInt 1 = 1 := by
      simp only [ADII.qInt_eq_sum, Finset.sum_range_one, pow_zero]
    rw [h0, h1, zero_smul, add_zero, one_smul, show (2:ℕ) - 1 = 1 from rfl,
      MvPolynomial.smul_monomial, ← MvPolynomial.C_mul_X_eq_monomial, Nat.sub_self,
      Finsupp.single_zero, ← MvPolynomial.C_apply, ts_qInt_two, ADII.h]
    simp only [t, smul_eq_mul, mul_one, map_add, map_one, map_sub, map_ofNat]
    ring

namespace FramedPresentation
section
open HomologicalComplex
open ADII (h completedBaseAug)
open ADII.ToricPresentation (hCompletion)

local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "ε" => Polynomial.evalRingHom (1 : ℤ)
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj ε)
local notation "ηh" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj completedBaseAug)
local notation "E" => ModuleCat.extendScalars ε
local notation "F" => Functor.mapHomologicalComplex (E) (ComplexShape.up ℕ)
local notation "G" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars ε) (ComplexShape.up ℕ)
local notation "Eh" => ModuleCat.extendScalars completedBaseAug
local notation "H" => Functor.mapHomologicalComplex hCompletion (ComplexShape.up ℕ)

/-- The completion unit followed by reduction kills h, so factors through ordinary reduction. -/
private theorem sfr_completion_term (M : ModuleCat.{0} S) :
    ∃ f : (E).obj M ⟶ (Eh).obj (hCompletion.obj M),
      ∀ x, f ((η).app M x) = (ηh).app (hCompletion.obj M) (AdicCompletion.of Ih M x) := by
  let u := (ηh).app (hCompletion.obj M)
  let p := u.hom.toAddMonoidHom.comp (AdicCompletion.of Ih M).toAddMonoidHom
  have hh : completedBaseAug (algebraMap S Sh h) = 0 := by
    rw [← RingHom.mem_ker, ADII.Descent.specialFibre_quotient.2]
    exact Ideal.subset_span (Set.mem_singleton _)
  refine Graph.sfr329_lift M _ p fun x ↦ ?_
  change u.hom (AdicCompletion.of Ih M (h • x)) = 0
  rw [map_smul, ← IsScalarTower.algebraMap_smul Sh]
  let N := (Eh).obj (hCompletion.obj M)
  refine (map_smul u.hom _ _).trans ?_
  refine (ModuleCat.restrictScalars.smul_def completedBaseAug _ (M := N) _).trans ?_
  rw [hh]
  exact N.isModule.zero_smul _

private theorem sfr_completion (K : CochainComplex (ModuleCat.{0} S) ℕ) :
    ∃ f : (F).obj K ⟶ ((Eh).mapHomologicalComplex (.up ℕ)).obj ((H).obj K),
      ∀ r x, f.f r ((η).app (K.X r) x) =
        (ηh).app (hCompletion.obj (K.X r)) (AdicCompletion.of Ih (K.X r) x) := by
  choose f hf using fun r ↦ sfr_completion_term (K.X r)
  refine ⟨⟨f, ?_⟩, hf⟩
  intro i j _
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (Graph.sfr329_unit (K.X i)).2 z
  have hn := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    ((ηh).naturality (hCompletion.map (K.d i j)))) (AdicCompletion.of Ih (K.X i) x)
  change (Eh).map (hCompletion.map (K.d i j)) (f i ((η).app _ x)) =
    f j ((E).map (K.d i j) ((η).app _ x))
  rw [hf, Graph.sfr329_natural, hf]
  exact hn.symm

private def sfr_unit (K : CochainComplex (ModuleCat.{0} S) ℕ) :
    K ⟶ (G).obj ((F).obj K) where
  f i := (η).app (K.X i)
  comm' i j _ := ((η).naturality (K.d i j)).symm

private theorem sfr_exact (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (hK : ∀ i, IsSMulRegular (K.X i) h) :
    ∃ w : (h • 𝟙 K) ≫ sfr_unit K = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  have w : (h • 𝟙 K) ≫ sfr_unit K = 0 := by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
      ((Graph.sfr329_unit (K.X i)).1 _).mpr ⟨x, rfl⟩)
  refine ⟨w, shortExact_of_degreewise_shortExact _ fun i ↦ ?_⟩
  obtain ⟨hex, hs⟩ := Graph.sfr329_unit (K.X i)
  exact ModuleCat.shortComplex_shortExact _ hex (hK i) hs

/-- Compare the short exact sequences for multiplication by h. -/
private theorem sfr_reduce {K L : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : K ⟶ L) (hf : QuasiIso f) (hK : ∀ i, IsSMulRegular (K.X i) h)
    (hL : ∀ i, IsSMulRegular (L.X i) h) : QuasiIso ((F).map f) := by
  obtain ⟨wK, sK⟩ := sfr_exact K hK
  obtain ⟨wL, sL⟩ := sfr_exact L hL
  let a : ShortComplex.mk _ _ wK ⟶ ShortComplex.mk _ _ wL :=
    { τ₁ := f
      τ₂ := f
      τ₃ := (G).map ((F).map f)
      comm₁₂ := by
        change f ≫ (h • 𝟙 L) = (h • 𝟙 K) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext i : 1
        exact ((η).naturality (f.f i)).symm }
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars ε)).mp
  exact HomologySequence.quasiIso_τ₃ a sK sL hf hf

variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}
local notation "R₀" => R ⧸ hIdeal R
local notation "ρ" => Ideal.Quotient.mk (hIdeal R)
local notation "Rhat" => AdicCompletion (hIdeal R) R
local notation "Ω₀" => KaehlerDifferential.deRhamComplex ℤ R₀

private theorem sfr_reduce_j (T : FramedPresentation g) : QuasiIso ((F).map T.j) := by
  apply sfr_reduce _ T.quasiIso_j
  · intro r
    have := g.smooth
    have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing S R
    have : Module.Flat S Rhat := Module.Flat.trans S R _
    change IsSMulRegular ((Fin r ↪o Fin d) → Rhat) h
    exact IsSMulRegular.pi fun _ ↦ Module.Flat.isSMulRegular_of_isRegular
      (IsRegular.of_ne_zero (Polynomial.X_sub_C_ne_zero 1))
  · intro r
    exact (isSMulRegular_algebraMap_iff P[T.vars]
      (M := (Fin r ↪o Fin T.vars) → T.data.completedModule)).mp
        (IsSMulRegular.pi fun _ ↦ T.data.completed_regular T.regular)

/-- The chart formula determines an isomorphism in each degree. -/
private theorem sfr_chart_iso (u : (F).obj g.complex ⟶ Ω₀)
    (hu : ∀ r (J : Fin r ↪o Fin d) (b : Rhat),
      u.f r ((η).app (g.complex.X r) (fun I ↦ if I = J then b else 0)) =
        AdicCompletion.evalOneₐ (hIdeal R) b • exteriorPower.ιMulti R₀ r
          (fun j ↦ KaehlerDifferential.D ℤ _ (ρ (g.map (MvPolynomial.X (J j)))))) :
    IsIso u := by
  obtain ⟨p, hs, hk, hb, -⟩ := g.special_fibre_termwise
  have hi (r : ℕ) : IsIso (u.f r) := by
    obtain ⟨e, he⟩ := Graph.sfr329_term_iso (g.complex.X r) ((Ω₀).X r) (p r) (hs r)
      (fun x ↦ (hk r x).trans (exists_congr fun y ↦ by
        rw [show algebraMap S Rhat h • y = h • y from
          funext fun j ↦ (Algebra.smul_def h (y j)).symm]
        rfl))
    have huf : u.f r = e.hom := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      obtain ⟨x, rfl⟩ := (Graph.sfr329_unit (g.complex.X r)).2 z
      let y : (Fin r ↪o Fin d) → Rhat := x
      refine (Graph.sfr329_sum (u.f r) y).trans (Eq.trans ?_ (Graph.sfr329_sum e.hom y).symm)
      exact Finset.sum_congr rfl fun J _ ↦ (hu r J _).trans ((he _).trans (hb r J _)).symm
    rw [huf]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components u

/-- At precision (1,1) every coefficient has a polynomial representative,
since both the augmentation and reduction modulo h are surjective. -/
private theorem sfr_coeff_smul (T : FramedPresentation g)
    (e : (T.data.mixedSpan ⧸ T.data.level 1 1) ≃+ R₀)
    (he : ∀ p : P[T.vars], e ((T.coeff p).val 0) = ρ (T.data.ε p))
    (a : P[T.vars]) (y : T.data.mixedSpan ⧸ T.data.level 1 1) :
    e (a • y) = ρ (T.data.ε a) * e y := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e y)
  obtain ⟨p, rfl⟩ := T.data.onto x
  have hp : (T.data.level 1 1).mkQ (p • T.data.generator 0) = y :=
    e.injective ((he p).trans hx)
  rw [← hp, ← map_smul, ← mul_smul]
  change e ((T.coeff (a * p)).val 0) = ρ (T.data.ε a) * e ((T.coeff p).val 0)
  rw [he, he, map_mul, map_mul]

/-- The ordinary ideal acts trivially on the first quotient of the envelope. -/
private theorem sfr_coeff_congr (T : FramedPresentation g)
    (e : (T.data.mixedSpan ⧸ T.data.level 1 1) ≃+ R₀)
    (he : ∀ p : P[T.vars], e ((T.coeff p).val 0) = ρ (T.data.ε p))
    (x : AdicCompletion T.ordinaryIdeal P[T.vars]) (p : P[T.vars])
    (hx : AdicCompletion.evalOneₐ T.ordinaryIdeal x = Ideal.Quotient.mk T.ordinaryIdeal p) :
    e ((T.coeffMap x).val 0) = ρ (T.data.ε p) := by
  let A := P[T.vars]
  let I := T.ordinaryIdeal
  let B := AdicCompletion I A
  let f := (ρ).comp T.data.ε.toRingHom
  have hf : I ≤ RingHom.ker f := by
    change hIdeal A ⊔ RingHom.ker T.data.ε.toRingHom ≤ RingHom.ker f
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact sup_le (Ideal.map_le_iff_le_comap.mp T.data.map_hIdeal.le)
      (fun q hq ↦ Ideal.mem_comap.mpr ((RingHom.mem_ker.mp hq).symm ▸ Ideal.zero_mem _))
  let l : B →+ R₀ := e.toAddMonoidHom.comp ((LinearMap.proj 0).comp
    (T.data.completedModule.subtype.comp T.coeffMap)).toAddMonoidHom
  have hy : x - algebraMap A B p ∈ I • (⊤ : Submodule A B) := by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
      ← AdicCompletion.ker_evalOneₐ_eq_map I (IsNoetherian.noetherian I)]
    apply RingHom.mem_ker.mpr
    change AdicCompletion.evalOneₐ I (x - algebraMap A B p) = 0
    rw [map_sub, AlgHom.commutes]
    exact sub_eq_zero.mpr hx
  have hz : l (x - algebraMap A B p) = 0 := by
    refine Submodule.smul_induction_on (p := fun z : B ↦ l z = 0) hy
      (fun q hq z _ ↦ ?_) (fun a b ha hb ↦ (map_add l a b).trans (by rw [ha, hb, add_zero]))
    change e ((T.coeffMap (q • z)).val 0) = 0
    rw [map_smul]
    change e (q • (T.coeffMap z).val 0) = 0
    have hq' : ρ (T.data.ε q) = 0 := RingHom.mem_ker.mp (hf hq)
    rw [sfr_coeff_smul T e he, hq', zero_mul]
  rw [map_sub, sub_eq_zero] at hz
  refine hz.trans ?_
  change e ((T.coeffMap (algebraMap A B p)).val 0) = _
  rw [T.ordinary_maps_spec.1, he]

private theorem sfr_coeff_section (T : FramedPresentation g)
    (e : (T.data.mixedSpan ⧸ T.data.level 1 1) ≃+ R₀)
    (he : ∀ p : P[T.vars], e ((T.coeff p).val 0) = ρ (T.data.ε p))
    (b : Rhat) :
    e ((T.coeffMap (T.sectionMap b)).val 0) = AdicCompletion.evalOneₐ (hIdeal R) b := by
  obtain ⟨x, y, hy⟩ := Graph.sfr329_approximate b
  obtain ⟨p, rfl⟩ := T.data.onto x
  let I := T.ordinaryIdeal
  let A := P[T.vars]
  have hz : AdicCompletion.evalOneₐ I (h • T.sectionMap y) = 0 := by
    rw [← IsScalarTower.algebraMap_smul A, map_smul, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr
        (show algebraMap S A h ∈ I from Ideal.mem_sup_left
          (Ideal.subset_span (Set.mem_singleton _))), zero_mul]
  have hπ : AdicCompletion.evalOneₐ (hIdeal R) (h • y) = 0 := by
    rw [← IsScalarTower.algebraMap_smul R, map_smul, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr
        (show algebraMap S R h ∈ hIdeal R from Ideal.subset_span (Set.mem_singleton _)), zero_mul]
  have hs : AdicCompletion.evalOneₐ I (T.sectionMap b) = Ideal.Quotient.mk I p := by
    rw [hy, map_add, map_smul, map_add, hz, add_zero]
    exact T.sectionMap_spec.2 p
  rw [sfr_coeff_congr T e he (T.sectionMap b) p hs, hy, map_add, hπ, add_zero,
    AdicCompletion.evalOneₐ_of]

private theorem sfr_wedge_expansion {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {r n : ℕ} (v : Fin r → Fin n) (ω : Fin n → M) (a : A) :
    (∑ I : Fin r ↪o Fin n, ((Matrix.of fun s t : Fin r ↦ if I s = v t then (1 : A) else 0).det * a) •
      exteriorPower.ιMulti A r (ω ∘ I)) = a • exteriorPower.ιMulti A r (ω ∘ v) := by
  let b := Pi.basisFun A (Fin n)
  let B := (b.exteriorPower r).reindex Set.powersetCard.ofFinEmbEquiv.symm
  let L := b.constr A ω
  let w := exteriorPower.ιMulti A r (b ∘ v)
  have hmap (y : Fin r → Fin n) :
      exteriorPower.map r L (exteriorPower.ιMulti A r (b ∘ y)) =
        exteriorPower.ιMulti A r (ω ∘ y) := by
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    funext j
    exact b.constr_basis A ω (y j)
  have hB (I : Fin r ↪o Fin n) : B I = exteriorPower.ιMulti A r (b ∘ I) := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply]
    change exteriorPower.ιMulti A r (b ∘ Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofFinEmbEquiv I)) = _
    rw [Equiv.symm_apply_apply]
  have hcoeff (I : Fin r ↪o Fin n) :
      B.repr w I = (Matrix.of fun s t : Fin r ↦ if I s = v t then (1 : A) else 0).det := by
    rw [Module.Basis.repr_reindex_apply, exteriorPower.basis_repr_apply,
      exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
    congr 1
    ext i j
    change b.repr (b (v j)) (Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofFinEmbEquiv I) i) = _
    rw [Equiv.symm_apply_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Matrix.of_apply, eq_comm]
  have hsum := congrArg (exteriorPower.map r L) (B.sum_repr w)
  rw [map_sum, hmap v] at hsum
  rw [← hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [map_smul, hB, hmap, hcoeff, smul_smul, mul_comm]

/-- The minors in the definition of the section put the chart differentials
back into their original order, even for a non-monotone coordinate embedding. -/
private theorem sfr_section (T : FramedPresentation g)
    (e : (T.data.mixedSpan ⧸ T.data.level 1 1) ≃+ R₀)
    (he' : ∀ p : P[T.vars], e ((T.coeff p).val 0) = ρ (T.data.ε p))
    (r : ℕ) (J : Fin r ↪o Fin d) (b : Rhat) :
    let z : g.complex.X r := fun I ↦ if I = J then b else 0
    (∑ I, e ((T.j.f r z I).val 0) • exteriorPower.ιMulti R₀ r
      (fun i ↦ KaehlerDifferential.D ℤ _ (ρ (T.data.ε (MvPolynomial.X (I i)))))) =
      AdicCompletion.evalOneₐ (hIdeal R) b • exteriorPower.ιMulti R₀ r
        (fun j ↦ KaehlerDifferential.D ℤ _ (ρ (g.map (MvPolynomial.X (J j))))) := by
  intro z
  have hj (I : Fin r ↪o Fin T.vars) :
      (T.j.f r z) I = (Matrix.of fun s t : Fin r ↦
        if I s = T.coord (J t) then (1 : S) else 0).det • T.coeffMap (T.sectionMap b) := by
    rw [FramedPresentation.j, HomologicalComplex.comp_f, ModuleCat.comp_apply,
      T.ordinary_maps_spec.2.2, T.ell_apply]
    exact (T.coeffMap.restrictScalars S).map_smul _ _
  let a := AdicCompletion.evalOneₐ (hIdeal R) b
  let ω := fun i : Fin T.vars ↦ KaehlerDifferential.D ℤ _ (ρ (T.data.ε (MvPolynomial.X i)))
  have hcoeff (I : Fin r ↪o Fin T.vars) :
      e (((T.j.f r) z I).val 0) =
        (Matrix.of fun s t : Fin r ↦ if I s = T.coord (J t) then (1 : R ⧸ hIdeal R) else 0).det * a := by
    let c := (Matrix.of fun s t : Fin r ↦ if I s = T.coord (J t) then (1 : S) else 0).det
    have hs (y : T.data.mixedSpan ⧸ T.data.level 1 1) :
        e (c • y) = algebraMap S R₀ c * e y := by
      rw [← algebraMap_smul P[T.vars],
        sfr_coeff_smul T e he', AlgHom.commutes,
        IsScalarTower.algebraMap_apply S R R₀]
      rfl
    rw [hj I]
    change e (c • (T.coeffMap (T.sectionMap b)).val 0) = _
    rw [hs, sfr_coeff_section T e he']
    have hdet : algebraMap S R₀ c =
        (Matrix.of fun s t : Fin r ↦ if I s = T.coord (J t) then (1 : R ⧸ hIdeal R) else 0).det := by
      dsimp only [c]
      rw [RingHom.map_det]
      congr 1
      ext s t
      change algebraMap S R₀ (if I s = T.coord (J t) then 1 else 0) =
        if I s = T.coord (J t) then 1 else 0
      split_ifs <;> simp only [map_one, map_zero]
    rw [hdet]
  have hcoord (i : Fin d) : T.data.ε (MvPolynomial.X (T.coord i)) = g.map (MvPolynomial.X i) := by
    have h := AlgHom.congr_fun T.extendsChart (MvPolynomial.X i)
    rw [AlgHom.comp_apply, MvPolynomial.rename_X] at h
    exact h
  change (∑ I, e (((T.j.f r) z I).val 0) • exteriorPower.ιMulti _ r (ω ∘ I)) =
    a • exteriorPower.ιMulti _ r (fun j ↦ KaehlerDifferential.D ℤ _ (ρ (g.map (MvPolynomial.X (J j)))))
  simp only [hcoeff, ← hcoord]
  exact sfr_wedge_expansion (T.coord ∘ J) ω a

private theorem sfr_symbol (T : FramedPresentation g)
    (e : (T.data.mixedSpan ⧸ T.data.level 1 1) ≃+ R₀)
    (he : ∀ (p : P[T.vars]) (ν : Fin T.data.arity → ℕ),
      e ((T.data.level 1 1).mkQ (p • T.data.generator ν)) = if ν = 0 then ρ (T.data.ε p) else 0)
    (r : ℕ) (J : Fin r ↪o Fin T.vars) (p : P[T.vars]) (ν : Fin T.data.arity → ℕ) :
    let z : T.complex.X r := fun I ↦ if I = J then p • T.data.toCompleted (T.data.generator ν) else 0
    (∑ I, e ((z I).val 0) • exteriorPower.ιMulti R₀ r
      (fun i ↦ KaehlerDifferential.D ℤ _ (ρ (T.data.ε (MvPolynomial.X (I i)))))) =
      if ν = 0 then ρ (T.data.ε p) • exteriorPower.ιMulti R₀ r
        (fun j ↦ KaehlerDifferential.D ℤ _ (ρ (T.data.ε (MvPolynomial.X (J j))))) else 0 := by
  intro z
  rw [Finset.sum_eq_single J]
  · have hz : z J = T.data.toCompleted (p • T.data.generator ν) := by
      rw [map_smul]
      exact ite_eq_left rfl
    rw [hz]
    have hp : e ((T.data.toCompleted (p • T.data.generator ν)).val 0) =
        if ν = 0 then ρ (T.data.ε p) else 0 := he p ν
    rw [hp]
    split_ifs <;> simp only [zero_smul]
  · intro I _ hI
    have hz : (z I).val 0 = 0 := by
      rw [show z I = 0 from ite_eq_right hI]
      rfl
    rw [hz, map_zero, zero_smul]
  · exact fun hJ ↦ (hJ (Finset.mem_univ J)).elim

end
end FramedPresentation

/-- Paper: Complete Proposition A.3.4.3, p. 486 (proof: "For a singleton `ϵ_g` is the reduction of
`c_g`", `c_g = j_g⁻¹`, and "`ϵ_E ū^E_g = c̄_g`"), and Proposition A.3.4.6, p. 488 ("On the derived
special fibre `j₂⁻¹` is restriction to `R₂/hR₂`. After `k₂` this restriction is ordinary evaluation of
coefficients and differentials"); the framed presentation is that of Lemma A.3.4.2, p. 484.
On the ordinary special fibre the inverse of the section `j_g : q-Ω_{R,g} → K_g` is restriction to the
closed subscheme: there is a quasi-isomorphism `f = j̄⁻¹ : K_g ⊗_S ℤ → Ω^•_{R₀/ℤ}` (`q ↦ 1`) that
* kills all mixed symbols of positive degree and sends the ambient exterior generators to their
  residual differentials in `R/hR` (the last clause), and
* is the inverse of the reduction of the section on the chart complex: `F(j) ≫ f` is the canonical
  identification `q-Ω_{R,g} ⊗_S ℤ ≃ Ω^•_{R₀/ℤ}` of Lemma A.2.2.5 (`special_fibre_termwise`), which sends
  `b·dt_J` to `b̄·dt̄_J` (the middle clause, stated on the generators `b·dt_J` of every degree, so that
  it determines `F(j) ≫ f` as a map of complexes of `ℤ`-modules).
Deviation: the extension of scalars along `q ↦ 1` is termwise (the terms of `K_g` and of the chart
complex are `h`-torsion free, so this computes the derived reduction of Complete §A.3.4); the printed
statement leaves the identification of `F(j) ≫ f` with the canonical one implicit in
"under the usual identifications". -/
theorem FramedPresentation.special_restriction {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    {g : Chart S R d} (T : FramedPresentation g) :
    let q := Polynomial.evalRingHom (1 : ℤ)
    letI : Algebra S ℤ := q.toAlgebra
    let F := (ModuleCat.extendScalars q).mapHomologicalComplex (.up ℕ)
    let dr := KaehlerDifferential.deRhamComplex ℤ (R ⧸ hIdeal R)
    let red := Ideal.Quotient.mk (hIdeal R)
    ∃ f : F.obj T.complex ⟶ dr, QuasiIso f ∧ QuasiIso (F.map T.j ≫ f) ∧
      (∀ r (J : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R),
        let z : g.complex.X r := fun I ↦ if I = J then b else 0
        f.f r ((F.map T.j).f r ((1 : ℤ) ⊗ₜ[S] z)) =
          AdicCompletion.evalOneₐ (hIdeal R) b • exteriorPower.ιMulti (R ⧸ hIdeal R) r
            (fun j ↦ KaehlerDifferential.D ℤ _ (red (g.map (MvPolynomial.X (J j)))))) ∧
      ∀ r (J : Fin r ↪o Fin T.vars) (p : P[T.vars]) (ν : Fin T.data.arity → ℕ),
        let z : T.complex.X r := fun I ↦ if I = J then p • T.data.toCompleted (T.data.generator ν) else 0
        f.f r ((1 : ℤ) ⊗ₜ[S] z) =
          if ν = 0 then red (T.data.ε p) • exteriorPower.ιMulti (R ⧸ hIdeal R) r
            (fun j ↦ KaehlerDifferential.D ℤ _ (red (T.data.ε (MvPolynomial.X (J j))))) else 0 := by
  intro q F dr red
  let : Algebra S ℤ := q.toAlgebra
  obtain ⟨v, hv⟩ := FramedPresentation.sfr_completion T.complex
  obtain ⟨w, ⟨e, he, hw⟩, -⟩ := T.existsUnique_augmentedRestriction
  let f : F.obj T.complex ⟶ dr := v ≫ w
  have hj (r : ℕ) (J : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) :
      let z : g.complex.X r := fun I ↦ if I = J then b else 0
      f.f r ((F.map T.j).f r ((1 : ℤ) ⊗ₜ[S] z)) =
        AdicCompletion.evalOneₐ (hIdeal R) b • exteriorPower.ιMulti (R ⧸ hIdeal R) r
          (fun j ↦ KaehlerDifferential.D ℤ _ (red (g.map (MvPolynomial.X (J j))))) := by
    intro z
    refine (congrArg (f.f r) (Graph.sfr329_natural (T.j.f r) z)).trans ?_
    refine (congrArg (w.f r) (hv r _)).trans ((hw r _).trans ?_)
    exact T.sfr_section e (fun p ↦ (he p 0).trans (ite_eq_left rfl)) r J b
  have hi : IsIso (F.map T.j ≫ f) := FramedPresentation.sfr_chart_iso _ hj
  have hq : QuasiIso (F.map T.j) := T.sfr_reduce_j
  have hc : QuasiIso (F.map T.j ≫ f) := inferInstance
  refine ⟨f, (quasiIso_iff_comp_left (F.map T.j) f).mp hc, hc, hj, ?_⟩
  intro r J p ν z
  exact (congrArg (w.f r) (hv r z)).trans ((hw r z).trans (T.sfr_symbol e he r J p ν))

/-- Paper: Complete Proposition A.3.4.3, p. 486 (proof: "For a singleton `ϵ_g` is the reduction of `c_g`"), with
Lemma A.2.2.5, p. 460. The identification `AffineChart.specialFibre` used in
`AffineChart.special_fibre_natural` is the reduction of the section `j_g` followed by the restriction
`f` of `special_restriction`: on the class of every form `z` of the chart complex, the map
`F(j) ≫ f` has the value of `AffineChart.specialReduction`, whose derived image is `specialFibre`. -/
theorem FramedPresentation.specialReduction_eq_section {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    {g : Chart S R d} (T : FramedPresentation g) :
    let q := Polynomial.evalRingHom (1 : ℤ)
    letI : Algebra S ℤ := q.toAlgebra
    let F := (ModuleCat.extendScalars q).mapHomologicalComplex (.up ℕ)
    let X : AffineChart := ⟨CommAlgCat.of S R, d, g⟩
    ∃ f : F.obj T.complex ⟶ KaehlerDifferential.deRhamComplex ℤ (R ⧸ hIdeal R),
      QuasiIso f ∧ QuasiIso (F.map T.j ≫ f) ∧
      ∀ r (z : g.complex.X r), f.f r ((F.map T.j).f r ((1 : ℤ) ⊗ₜ[S] z)) =
        (AffineChart.specialReduction X).f r
          ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} ADII.completedBaseAug).unit.app _
            (AdicCompletion.of (Ideal.span (Set.singleton ADII.h)) (g.complex.X r) z)) := by
  intro q F X
  let : Algebra S ℤ := q.toAlgebra
  obtain ⟨f, hf, hj, hs, -⟩ := T.special_restriction
  refine ⟨f, hf, hj, fun r z ↦ ?_⟩
  let a₁ : g.complex.X r →+ ⋀[R ⧸ hIdeal R]^r (Ω[R ⧸ hIdeal R⁄ℤ]) :=
    AddMonoidHom.mk' (fun z ↦ f.f r ((F.map T.j).f r ((1 : ℤ) ⊗ₜ[S] z))) fun x y ↦
      (congrArg (fun w ↦ f.f r ((F.map T.j).f r w)) (TensorProduct.tmul_add (1 : ℤ) x y)).trans
        ((congrArg (f.f r) (map_add ((F.map T.j).f r).hom _ _)).trans (map_add (f.f r).hom _ _))
  let u := (ModuleCat.extendRestrictScalarsAdj.{0,0,0} ADII.completedBaseAug).unit.app
    (ADII.ToricPresentation.hCompletion.obj (g.complex.X r))
  let o := AdicCompletion.of (Ideal.span (Set.singleton ADII.h)) (g.complex.X r)
  let p := (AffineChart.specialReduction X).f r
  let a₂ : g.complex.X r →+ ⋀[R ⧸ hIdeal R]^r (Ω[R ⧸ hIdeal R⁄ℤ]) :=
    AddMonoidHom.mk' (fun z ↦ p (u (o z))) fun x y ↦
      (congrArg (fun w ↦ p (u w)) (map_add o x y)).trans
        ((congrArg p (map_add u.hom _ _)).trans (map_add p.hom _ _))
  have h (J : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) :
      a₁ (Pi.single J b) = a₂ (Pi.single J b) := by
    have hb : (Pi.single J b : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R) =
        fun I ↦ if I = J then b else 0 := by
      funext I
      by_cases hI : I = J <;> simp [hI]
    rw [hb]
    exact (hs r J b).trans (AffineChart.specialReduction_apply X r J b).symm
  change a₁ z = a₂ z
  rw [← Finset.univ_sum_single (show (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R from z)]
  exact (map_sum a₁ _ _).trans
    ((Finset.sum_congr rfl fun J _ ↦ h J _).trans (map_sum a₂ _ _).symm)

section
local notation "Ih" => Ideal.span (Set.singleton ADII.h)

private theorem haw_h_not_mem : ADII.h ∉ (Ih) ^ 2 := by
  intro hm
  have hsq : (Ih) ^ 2 = Ideal.span {ADII.h ^ 2} := Ideal.span_singleton_pow ADII.h 2
  rw [hsq, Ideal.mem_span_singleton] at hm
  have hne : ADII.h ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hnu : ¬ IsUnit ADII.h := Polynomial.not_isUnit_X_sub_C 1
  obtain ⟨c, hc⟩ := hm
  have h1 : ADII.h * (ADII.h * c) = ADII.h * 1 := by rw [← mul_assoc, ← pow_two, ← hc, mul_one]
  exact hnu (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hne h1))

private theorem haw_smul_of_ne_zero {M : Type*} [AddCommGroup M] [Module S M]
    (φ : M →ₗ[S] S ⧸ (Ih) ^ 2) (m : M) (hm : φ m = 1) :
    algebraMap S (AdicCompletion (Ih) S) ADII.h • AdicCompletion.of (Ih) M m ≠ 0 := by
  intro h0
  rw [algebraMap_smul, ← map_smul] at h0
  have h1 := congrArg (AdicCompletion.eval (Ih) M 2) h0
  rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  have h2 : φ (ADII.h • m) = 0 := by
    refine Submodule.smul_induction_on h1 (fun r hr n _ ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_mul]
    · rw [map_add, hx, hy, add_zero]
  rw [map_smul, hm, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem] at h2
  exact haw_h_not_mem h2

end


/-- Paper: Complete Proposition A.3.5.3, p. 498. On the polynomial line multiplication by h
on the chart sheaf is nonzero and its cone computes the ordinary de Rham fibre. -/
theorem EtaleSite.h_action_witness :
    let A := MvPolynomial (Fin 1) S
    let X : AffineChart := ⟨CommAlgCat.of S A,1,Graph.identityChart 1⟩
    let emb := ComplexShape.embeddingUpNat
    ∃ (Ω : EtaleSite.OrdinaryForms (EtaleSite.fibre X)) (L : EtaleSite.AugmentedChart X Ω),
      let K := L.object.left.extend emb
      ∃ (u : K ⟶ K) (p : mappingCone u ⟶ Ω.complex.extend emb),
        EtaleSite.IsHAction K u ∧ u ≠ 0 ∧ QuasiIso p ∧
          mappingCone.inr u ≫ p = HomologicalComplex.extendMap L.object.hom emb := by
  intro A X emb
  obtain ⟨Ω⟩ := EtaleSite.ordinaryForms_nonempty (EtaleSite.fibre X)
  obtain ⟨L, -, t, p, ht, hp, hcomm⟩ := EtaleSite.sheaf_derived_fibre X Ω
  refine ⟨Ω, L, t, p, ht, ?_, hp, hcomm⟩
  rintro rfl
  let V := AlgebraicGeometry.Scheme.Etale.mk (𝟙 (EtaleSite.fibre X))
  let i := L.object.left.extendXIso emb (i' := 0) (i := 0) rfl
  let y0 : (ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj
      X.chart.complex |>.X 0 := AdicCompletion.of _ _ (fun _ ↦ 1)
  let y : (L.object.left.X 0).obj.obj (Opposite.op V) := L.atGlobal.hom.f 0 y0
  have h1 := ht 0 V (i.inv.hom.app (Opposite.op V) y)
  simp only [HomologicalComplex.zero_f, ObjectProperty.zero_hom, Limits.zero_app,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h1
  have hii : ∀ z, i.hom.hom.app (Opposite.op V) (i.inv.hom.app (Opposite.op V) z) = z := by
    intro z
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← ObjectProperty.FullSubcategory.comp_hom, i.inv_hom_id]
    rfl
  have h2 := congrArg (i.hom.hom.app (Opposite.op V)) h1
  rw [map_zero, map_smul, hii] at h2
  have h3 : L.atGlobal.hom.f 0
      (algebraMap S (AdicCompletion (Ideal.span (Set.singleton ADII.h)) S) ADII.h • y0) = 0 := by
    rw [map_smul]; exact h2.symm
  have h4 := congrArg (L.atGlobal.inv.f 0) h3
  have hGi : L.atGlobal.hom ≫ L.atGlobal.inv = 𝟙 _ := Iso.hom_inv_id _
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, hGi, HomologicalComplex.id_f,
    ConcreteCategory.id_apply, map_zero] at h4
  have hle : (hIdeal A) ^ 2 ≤ ((Ideal.span (Set.singleton ADII.h)) ^ 2).comap
      (MvPolynomial.aeval (fun _ ↦ (0 : S)) : A →ₐ[S] S) := by
    rw [hIdeal, Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Ideal.mem_comap, map_pow, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact Ideal.pow_mem_pow (Ideal.subset_span rfl) 2
  let ψ := (Ideal.quotientMapₐ ((Ideal.span (Set.singleton ADII.h)) ^ 2)
    (MvPolynomial.aeval (fun _ ↦ (0 : S)) : A →ₐ[S] S) hle).comp
      ((AdicCompletion.evalₐ (hIdeal A) 2).restrictScalars S)
  let φ : ((Fin 0 ↪o Fin 1) → AdicCompletion (hIdeal A) A) →ₗ[S] _ := ψ.toLinearMap ∘ₗ
    LinearMap.proj (φ := fun _ ↦ AdicCompletion (hIdeal A) A)
      (OrderEmbedding.ofIsEmpty : Fin 0 ↪o Fin 1)
  exact haw_smul_of_ne_zero φ _ (map_one ψ) h4

end Masullo.ADI
