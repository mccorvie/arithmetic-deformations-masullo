module

public import Masullo.AppendixA.Preparations.JacksonComplex
public import Masullo.AppendixA.Derived.CompletionModel
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.Double
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Data.ZMod.Basic
public import StacksFrontier.RingTheory.DeRham.Basic
import Masullo.AppendixA.Preparations.AffineLine_Imports

/-! Complete, Appendix A.

ADI v1, §2.2. Derived specialization, factor inclusions and the affine line. -/

public section
noncomputable section
namespace Masullo.ADI
open Masullo.ADII CategoryTheory Limits CochainComplex
open scoped DirectSum Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
universe u

namespace Chart

section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {d r : ℕ}

private noncomputable instance tupleFintype (d r : ℕ) : Fintype (Fin r ↪o Fin d) :=
  letI := Finite.of_injective (fun J : Fin r ↪o Fin d ↦ (J : Fin r → Fin d))
    (fun _ _ h ↦ RelEmbedding.ext (congrFun h))
  Fintype.ofFinite _

/-- The exterior basis, indexed by increasing tuples in the order used by the chart. -/
private def wedgeBasis (b : Module.Basis (Fin d) R M) (r : ℕ) :=
  (b.exteriorPower r).reindex Set.powersetCard.ofFinEmbEquiv.symm

private theorem wedgeBasis_apply (b : Module.Basis (Fin d) R M) (J : Fin r ↪o Fin d) :
    wedgeBasis b r J = exteriorPower.ιMulti R r (b ∘ J) := by
  rw [wedgeBasis, Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply]
  change exteriorPower.ιMulti R r (b ∘ Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.ofFinEmbEquiv J)) = _
  rw [Equiv.symm_apply_apply]

private theorem wedgeBasis_repr (b : Module.Basis (Fin d) R M) (J : Fin r ↪o Fin d)
    (x : Fin r → M) :
    (wedgeBasis b r).repr (exteriorPower.ιMulti R r x) J =
      (Matrix.of fun i j ↦ b.repr (x j) (J i)).det := by
  rw [wedgeBasis, Module.Basis.repr_reindex_apply]
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  change b.repr (x j) (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofFinEmbEquiv J) i) = _
  rw [Equiv.symm_apply_apply]
  rfl

private def tupleMinor (R : Type*) [CommRing R] {d r : ℕ} (K : Fin r ↪o Fin d)
    (x : Fin r → Fin d) : R :=
  (Matrix.of fun i j ↦ if K i = x j then (1 : R) else 0).det

private theorem wedgeBasis_repr_tuple (b : Module.Basis (Fin d) R M) (K : Fin r ↪o Fin d)
    (x : Fin r → Fin d) :
    (wedgeBasis b r).repr (exteriorPower.ιMulti R r (b ∘ x)) K = tupleMinor R K x := by
  simp only [wedgeBasis_repr, Function.comp_apply, Module.Basis.repr_self,
    Finsupp.single_apply, tupleMinor, eq_comm]

private theorem tupleMinor_ordered (K J : Fin r ↪o Fin d) :
    tupleMinor R K J = if K = J then 1 else 0 := by
  let b := Pi.basisFun R (Fin d)
  rw [← wedgeBasis_repr_tuple b, ← wedgeBasis_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  split_ifs <;> simp_all

private theorem tupleMinor_cons (K : Fin (r + 1) ↪o Fin d) (i : Fin d) (x : Fin r → Fin d) :
    tupleMinor R K (Fin.cons i x) =
      ∑ a, (-1 : R) ^ a.val * (if K a = i then 1 else 0) *
        tupleMinor R (a.succAboveOrderEmb.trans K) x := by
  apply (Matrix.det_succ_column_zero _).trans
  congr 1

/-- Expand the relabelled wedge in the intermediate exterior basis. -/
private theorem tupleMinor_comp {e : ℕ} (v : Fin d → Fin e) (K : Fin r ↪o Fin e)
    (x : Fin r → Fin d) :
    tupleMinor R K (v ∘ x) =
      ∑ L : Fin r ↪o Fin d, tupleMinor R K (v ∘ L) * tupleMinor R L x := by
  let b := Pi.basisFun R (Fin d)
  let c := Pi.basisFun R (Fin e)
  let f := b.constr R (c ∘ v)
  have hf (z : Fin r → Fin d) : exteriorPower.map r f (exteriorPower.ιMulti R r (b ∘ z)) =
      exteriorPower.ιMulti R r (c ∘ v ∘ z) := by
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    funext j
    exact b.constr_basis R _ _
  rw [← wedgeBasis_repr_tuple c, ← hf, ← (wedgeBasis b r).sum_repr
    (exteriorPower.ιMulti R r (b ∘ x)), map_sum, map_sum, Finset.sum_apply']
  apply Finset.sum_congr rfl
  intro L _
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, wedgeBasis_repr_tuple,
    wedgeBasis_apply, hf, wedgeBasis_repr_tuple, mul_comm]

end

section

variable {B : Type*} [CommRing B] [Algebra S B] {d : ℕ}
local notation "H" => AdicCompletion (hIdeal B) B
local notation "T" => B ⧸ hIdeal B
local notation "ρ" => AdicCompletion.evalOneₐ (hIdeal B)

private theorem fibre_kernel (b : H) :
    ρ b = 0 ↔ ∃ y : H, b = h • y := by
  change b ∈ RingHom.ker (AdicCompletion.evalOneₐ (hIdeal B)).toRingHom ↔ _
  rw [AdicCompletion.ker_evalOneₐ_eq_map (hIdeal B) (show (hIdeal B).FG from Submodule.fg_span_singleton _)]
  change b ∈ (Ideal.span {algebraMap S B h}).map _ ↔ _
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton,
    ← IsScalarTower.algebraMap_apply S B H]
  exact exists_congr fun _ ↦ by rw [Algebra.smul_def]

private theorem fibre_scalar (s : S) :
    algebraMap S T s = (s.eval 1 : ℤ) := by
  have hq : algebraMap S T h = 0 := by
    rw [IsScalarTower.algebraMap_apply S B T]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have he : algebraMap S T = (Int.castRingHom T).comp (Polynomial.evalRingHom (1 : ℤ)) := by
    apply Polynomial.ringHom_ext
    · intro z
      rw [show Polynomial.C z = (z : S) from (map_intCast (Polynomial.C : ℤ →+* S) z), map_intCast, map_intCast]
    · simpa [h, map_sub, sub_eq_zero] using hq
  exact RingHom.congr_fun he s

/-- Reduction turns the twisted product rule into the ordinary Leibniz rule. -/
private theorem fibre_derivation (g : Chart S B d) (i : Fin d) :
    ∃ δ : Derivation ℤ T T, ∀ b : H, δ (ρ b) = ρ (g.jackson i b) := by
  let p := (AdicCompletion.evalOneₐ (hIdeal B)).toRingHom.toAddMonoidHom
  let D := p.comp (g.jackson i).toAddMonoidHom
  have hk : p.ker ≤ D.ker := by
    intro b hb
    obtain ⟨y, rfl⟩ := (fibre_kernel b).mp hb
    change ρ (g.jackson i (h • y)) = 0
    rw [map_smul]
    exact (fibre_kernel _).mpr ⟨_, rfl⟩
  have hp : Function.Surjective p := AdicCompletion.evalOneₐ_surjective _
  let δ := p.liftOfSurjective hp ⟨D, hk⟩
  have he (b : H) : δ (ρ b) = ρ (g.jackson i b) :=
    p.liftOfRightInverse_comp_apply _ _ _ b
  refine ⟨Derivation.mk' δ.toIntLinearMap ?_, he⟩
  intro a b
  obtain ⟨x, rfl⟩ := AdicCompletion.evalOneₐ_surjective (hIdeal B) a
  obtain ⟨y, rfl⟩ := AdicCompletion.evalOneₐ_surjective (hIdeal B) b
  change δ (ρ x * ρ y) = ρ x * δ (ρ y) + ρ y * δ (ρ x)
  rw [← map_mul, he, he, he, g.jackson_mul, map_add, map_mul, map_mul,
    (g.scaling_spec i).2.2.1]
  ring

/-- The étale coordinate basis upstairs spans after passage to the special fibre. -/
private theorem fibre_span (g : Chart S B d) :
    ⊤ ≤ Submodule.span T (Set.range fun j ↦ KaehlerDifferential.D ℤ T
      (Ideal.Quotient.mk (hIdeal B) (g.map (MvPolynomial.X j)))) := by
  let Q := MvPolynomial (Fin d) S
  let : Algebra Q B := g.map.toRingHom.toAlgebra
  let : IsScalarTower S Q B := IsScalarTower.of_algHom g.map
  let : Algebra.Etale Q B := g.etale.toAlgebra
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S Q B
  let b := ((KaehlerDifferential.mvPolynomialBasis S (Fin d)).baseChange B).map e
  have hb (j : Fin d) : b j = KaehlerDifferential.D S B (g.map (MvPolynomial.X j)) := by
    apply e.symm.injective
    simp only [b, Module.Basis.map_apply, e.symm_apply_apply, Module.Basis.baseChange_apply,
      KaehlerDifferential.mvPolynomialBasis_apply, e]
    exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap
      S Q B (MvPolynomial.X j)).symm
  let : Algebra S ℤ := (Polynomial.evalRingHom (1 : ℤ)).toAlgebra
  let : IsScalarTower S ℤ T := IsScalarTower.of_algebraMap_eq (fibre_scalar (B := B))
  rw [← KaehlerDifferential.span_range_derivation ℤ T, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  change KaehlerDifferential.D ℤ T (algebraMap B T z) ∈ _
  rw [← KaehlerDifferential.map_D S ℤ B T, ← b.sum_repr (KaehlerDifferential.D S B z), map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul, hb, KaehlerDifferential.map_D]
  exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The reduced Jackson derivations are dual to the special-fibre coordinate differentials. -/
private theorem fibre_basis (g : Chart S B d) :
    ∃ b : Module.Basis (Fin d) T Ω[T⁄ℤ],
      (∀ j, b j = KaehlerDifferential.D ℤ T (Ideal.Quotient.mk (hIdeal B)
        (g.map (MvPolynomial.X j)))) ∧
      ∀ i x, b.repr (KaehlerDifferential.D ℤ T (ρ x)) i = ρ (g.jackson i x) := by
  choose δ hδ using fibre_derivation g
  let v (j : Fin d) := KaehlerDifferential.D ℤ T (Ideal.Quotient.mk (hIdeal B)
    (g.map (MvPolynomial.X j)))
  let f (j : Fin d) := (δ j).liftKaehlerDifferential
  have hv (i j : Fin d) : f i (v j) = if i = j then 1 else 0 := by
    rw [show f i (v j) = δ i (ρ (g.coord j)) from
      Derivation.liftKaehlerDifferential_comp_D _ _, hδ, g.jackson_coord]
    split_ifs <;> simp
  have hli := LinearIndependent.of_pairwise_dual_eq_zero_one v f
    (fun i j hij ↦ (hv i j).trans (ite_eq_right hij)) (fun i ↦ (hv i i).trans (ite_eq_left rfl))
  let b := Module.Basis.mk hli (fibre_span g)
  refine ⟨b, fun j ↦ Module.Basis.mk_apply .., fun i x ↦ ?_⟩
  have he : b.coord i = f i := by
    apply b.ext
    intro j
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      show b j = v j from Module.Basis.mk_apply .., hv]
    split_ifs <;> simp_all
  exact (LinearMap.congr_fun he _).trans
    ((Derivation.liftKaehlerDifferential_comp_D _ _).trans (hδ i x))

end

section

variable {B : Type*} [CommRing B] [Algebra S B] {d : ℕ}
local notation "H" => AdicCompletion (hIdeal B) B
local notation "T" => B ⧸ hIdeal B
local notation "ρ" => AdicCompletion.evalOneₐ (hIdeal B)
private def fibreForms (b : Module.Basis (Fin d) T Ω[T⁄ℤ]) (r : ℕ) :
    ((Fin r ↪o Fin d) → H) →+ ⋀[T]^r Ω[T⁄ℤ] :=
  (wedgeBasis b r).equivFun.symm.toLinearMap.toAddMonoidHom.comp
    (AddMonoidHom.pi fun J ↦ (AdicCompletion.evalOneₐ (hIdeal B)).toRingHom.toAddMonoidHom.comp (Pi.evalAddMonoidHom _ J))

private theorem fibreForms_repr (b : Module.Basis (Fin d) T Ω[T⁄ℤ]) (r : ℕ)
    (ω : (Fin r ↪o Fin d) → H) (J : Fin r ↪o Fin d) :
    (wedgeBasis b r).repr (fibreForms b r ω) J = ρ (ω J) :=
  congrFun ((wedgeBasis b r).equivFun.apply_symm_apply _) J

private theorem fibreForms_single (b : Module.Basis (Fin d) T Ω[T⁄ℤ]) (r : ℕ)
    (J : Fin r ↪o Fin d) (x : H) :
    fibreForms b r (Pi.single J x) = ρ x • exteriorPower.ιMulti T r (b ∘ J) := by
  apply (wedgeBasis b r).repr.injective
  ext K
  rw [fibreForms_repr, ← wedgeBasis_apply, map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-- On a coordinate wedge with one coefficient, the first column of the de Rham
determinant gives the Jackson derivatives with their alternating signs. -/
private theorem fibreForms_d_single (g : Chart S B d) (b : Module.Basis (Fin d) T Ω[T⁄ℤ])
    (hb : ∀ j, b j = KaehlerDifferential.D ℤ T (Ideal.Quotient.mk _ (g.map (MvPolynomial.X j))))
    (hδ : ∀ i x, b.repr (KaehlerDifferential.D ℤ T (ρ x)) i = ρ (g.jackson i x))
    (r : ℕ) (J : Fin r ↪o Fin d) (x : H) :
    fibreForms b (r + 1) (g.differential r (Pi.single J x)) =
      KaehlerDifferential.deRhamDifferential (A := ℤ) r (fibreForms b r (Pi.single J x)) := by
  let t (i : Fin d) := Ideal.Quotient.mk (hIdeal B) (g.map (MvPolynomial.X i))
  let w : Fin (r + 1) → T := Fin.cons (ρ x) (t ∘ J)
  have hd := KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := ℤ) r w
  have he : (fun j ↦ KaehlerDifferential.D ℤ T (w j.succ)) = b ∘ J :=
    funext fun j ↦ (hb (J j)).symm
  rw [he, show w 0 = ρ x from rfl] at hd
  rw [fibreForms_single, hd]
  apply (wedgeBasis b _).repr.injective
  ext K
  rw [fibreForms_repr, wedgeBasis_repr, g.differential_apply, map_sum, Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro a _
  have hm : ((Matrix.of fun i j ↦ b.repr (KaehlerDifferential.D ℤ T (w j)) (K i)).submatrix
      a.succAbove Fin.succ).det = tupleMinor T (a.succAboveOrderEmb.trans K) J := by
    congr 1
    ext k l
    change b.repr (KaehlerDifferential.D ℤ T (t (J l))) (K (a.succAbove k)) = _
    rw [← hb, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm, Matrix.of_apply]
  rw [hm, tupleMinor_ordered, Matrix.of_apply, show w 0 = ρ x from rfl, hδ, Pi.single_apply]
  have hs (c : S) (y : H) : ρ (c • y) = c.eval 1 • ρ y := by
    rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply S B H,
      AlgHom.commutes, ← IsScalarTower.algebraMap_apply S B T, fibre_scalar, zsmul_eq_mul]
  rw [hs]
  split_ifs <;> simp [zsmul_eq_mul]

end

/-- Paper: Complete Lemma A.2.2.5, p. 460. Reduction modulo h identifies each term of the Jackson
complex with the Kähler r-forms of B/hB over ℤ, sends b·dt_J to b̄·dt̄_J, has kernel
exactly h·(forms), and intertwines the Jackson differential with the de Rham differential.
Since h is regular on every term, this termwise quotient computes the derived reduction. -/
theorem special_fibre_termwise {B : Type*} [CommRing B] [Algebra S B] {d : ℕ}
    (g : Chart S B d) :
    let T := B ⧸ hIdeal B
    let H := AdicCompletion (hIdeal B) B
    let ρ : H →+* T := (AdicCompletion.evalOneₐ (hIdeal B)).toRingHom
    ∃ φ : ∀ r : ℕ, ((Fin r ↪o Fin d) → H) →+ ⋀[T]^r (Ω[T⁄ℤ]),
      (∀ r, Function.Surjective (φ r)) ∧
      (∀ r ω, φ r ω = 0 ↔ ∃ η : (Fin r ↪o Fin d) → H, ω = algebraMap S H h • η) ∧
      (∀ r (J : Fin r ↪o Fin d) b, φ r (fun J' ↦ if J' = J then b else 0) =
        ρ b • exteriorPower.ιMulti T r fun j ↦
          KaehlerDifferential.D ℤ T (Ideal.Quotient.mk (hIdeal B) (g.map (MvPolynomial.X (J j))))) ∧
      ∀ r ω, φ (r + 1) (g.differential r ω) =
        KaehlerDifferential.deRhamDifferential (A := ℤ) (B := T) r (φ r ω) := by
  obtain ⟨b, hb, hδ⟩ := fibre_basis g
  refine ⟨fibreForms b, fun r y ↦ ?_, fun r ω ↦ ?_, fun r J x ↦ ?_, fun r ω ↦ ?_⟩
  · choose f hf using fun J ↦ AdicCompletion.evalOneₐ_surjective (hIdeal B)
      ((wedgeBasis b r).repr y J)
    exact ⟨f, (wedgeBasis b r).repr.injective (Finsupp.ext fun J ↦
      (fibreForms_repr b r f J).trans (hf J))⟩
  · constructor
    · intro hz
      have hk J : AdicCompletion.evalOneₐ (hIdeal B) (ω J) = 0 := by
        rw [← fibreForms_repr b r ω J, hz, (wedgeBasis b r).repr.map_zero, Finsupp.zero_apply]
      choose η hη using fun J ↦ (fibre_kernel _).mp (hk J)
      exact ⟨η, funext fun J ↦ (hη J).trans (Algebra.smul_def _ _)⟩
    · rintro ⟨η, rfl⟩
      apply (wedgeBasis b r).repr.injective
      ext J
      rw [fibreForms_repr, (wedgeBasis b r).repr.map_zero, Finsupp.zero_apply]
      exact (fibre_kernel _).mpr ⟨η J, (Algebra.smul_def _ _).symm⟩
  · calc
      _ = fibreForms b r (Pi.single J x) := by
        apply congrArg (fibreForms b r)
        funext j
        by_cases hj : j = J <;> simp [hj]
      _ = _ := by
        rw [fibreForms_single]
        simp only [Function.comp_def, hb]
        rfl
  · rw [← Finset.univ_sum_single ω]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun J _ ↦ fibreForms_d_single g b hb hδ r J (ω J)

section

open scoped TensorProduct Pointwise
local notation "ε" => Polynomial.evalRingHom (1 : ℤ)

/-- The extension-of-scalars unit at evaluation at one is the quotient by multiplication by h. -/
private theorem specialization_unit (M : ModuleCat.{u} S) :
    let j := (ModuleCat.extendRestrictScalarsAdj.{u,0,0} ε).unit.app M
    Function.Exact (fun x : M ↦ h • x) j.hom ∧ Function.Surjective j.hom := by
  let : Algebra S ℤ := RingHom.toAlgebra ε
  let j := (ModuleCat.extendRestrictScalarsAdj.{u,0,0} ε).unit.app M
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

private theorem specialization_term_iso (M : ModuleCat.{u} S) (N : ModuleCat.{u} ℤ)
    (p : M →+ N) (hs : Function.Surjective p) (hk : ∀ x, p x = 0 ↔ ∃ y, x = h • y) :
    ∃ e : (ModuleCat.extendScalars ε).obj M ≅ N,
      ∀ x, e.hom ((ModuleCat.extendRestrictScalarsAdj ε).unit.app M x) = p x := by
  let E := (ModuleCat.extendScalars ε).obj M
  let j : M →+ E := ((ModuleCat.extendRestrictScalarsAdj ε).unit.app M).hom.toAddMonoidHom
  have hj : Function.Surjective j := (specialization_unit M).2
  have he (x : M) : j x = 0 ↔ p x = 0 := by
    change ((ModuleCat.extendRestrictScalarsAdj ε).unit.app M).hom x = 0 ↔ _
    rw [(specialization_unit M).1 x, hk]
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

private theorem specialization_complex_iso (K : CochainComplex (ModuleCat.{u} S) ℕ)
    (L : CochainComplex (ModuleCat.{u} ℤ) ℕ)
    (p : ∀ r, K.X r →+ L.X r) (hs : ∀ r, Function.Surjective (p r))
    (hk : ∀ r x, p r x = 0 ↔ ∃ y, x = h • y)
    (hd : ∀ r x, p (r + 1) (K.d r (r + 1) x) = L.d r (r + 1) (p r x)) :
    Nonempty (((ModuleCat.extendScalars ε).mapHomologicalComplex (.up ℕ)).obj K ≅ L) := by
  let A := ModuleCat.extendRestrictScalarsAdj.{u} ε
  choose e he using fun r ↦ specialization_term_iso (K.X r) (L.X r) (p r) (hs r) (hk r)
  refine ⟨HomologicalComplex.Hom.isoOfComponents e ?_⟩
  rintro i j hij
  obtain rfl : i + 1 = j := hij
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (specialization_unit (K.X i)).2 x
  have hn := ModuleCat.hom_ext_iff.mp (A.unit.naturality (K.d i (i + 1)))
  have hn' := LinearMap.congr_fun hn y
  change (L.d i (i + 1)) ((e i).hom _) = _
  rw [he]
  apply (hd i y).symm.trans
  exact (he _ _).symm.trans (congrArg (e (i + 1)).hom hn')

/-- There are no coordinate wedges above degree d. In the remaining degrees the
terms are finite free over the completion, which is flat over the smooth base algebra. -/
private theorem chart_kFlat {B : Type u} [CommRing B] [Algebra S B] {d : ℕ} (g : Chart S B d) :
    CochainComplex.KFlat.{0,u} (g.complex.extend ComplexShape.embeddingUpNat) := by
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

end

/-- Paper: Complete Lemma A.2.2.5, p. 460. Derived scalar extension at q=1 identifies the
Jackson complex with the ordinary Kähler de Rham complex of B/hB over ℤ.
This is the abstract corollary of `special_fibre_termwise` in the derived category. -/
theorem derived_special_fibre {B : Type u} [CommRing B] [Algebra S B] {d : ℕ}
    (g : Chart S B d) :
    let T := B ⧸ hIdeal B
    let ΩdR := CochainComplex.of (fun r : ℕ ↦ ModuleCat.of ℤ (⋀[T]^r (Ω[T⁄ℤ])))
      (fun r ↦ ModuleCat.ofHom (KaehlerDifferential.deRhamDifferential (A := ℤ) (B := T) r))
      (fun r ↦ ModuleCat.hom_ext (KaehlerDifferential.deRhamDifferential_comp_deRhamDifferential r))
    let F := (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,u}
      (Polynomial.evalRingHom (1 : ℤ))).functor
    Nonempty (F.obj (DerivedCategory.Q.obj (g.complex.extend ComplexShape.embeddingUpNat)) ≅
      DerivedCategory.Q.obj (ΩdR.extend ComplexShape.embeddingUpNat)) := by
  let T := B ⧸ hIdeal B
  let N := fun r : ℕ ↦ ModuleCat.of ℤ (⋀[T]^r (Ω[T⁄ℤ]))
  let dR := fun r ↦ ModuleCat.ofHom (KaehlerDifferential.deRhamDifferential (A := ℤ) (B := T) r)
  let L := CochainComplex.of N dR
    (fun r ↦ ModuleCat.hom_ext (KaehlerDifferential.deRhamDifferential_comp_deRhamDifferential r))
  let E := ModuleCat.extendScalars.{0,0,u} (Polynomial.evalRingHom (1 : ℤ))
  let D := DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,u} (Polynomial.evalRingHom (1 : ℤ))
  let emb := ComplexShape.embeddingUpNat
  obtain ⟨p, hs, hk, _, hd⟩ := g.special_fibre_termwise
  obtain ⟨e⟩ := specialization_complex_iso g.complex L p hs
    (fun r x ↦ (hk r x).trans (exists_congr fun y ↦ by
      rw [show (algebraMap S (AdicCompletion (hIdeal B) B)) h • y = h • y from
        funext fun j ↦ (Algebra.smul_def h (y j)).symm]
      rfl)) (fun r x ↦ by
      change p (r + 1) (g.complex.d r (r + 1) x) = CochainComplex.of.d N dR r (r + 1) (p r x)
      rw [CochainComplex.of_d N dR r]
      simp only [complex, CochainComplex.of, CochainComplex.of_d]
      exact hd r x)
  have := D.comparison_isIso_of_kFlat _ (chart_kFlat g)
  exact ⟨asIso (D.comparison.app _) ≪≫ DerivedCategory.Q.mapIso
    ((HomologicalComplex.mapHomologicalComplexExtendIso E g.complex emb).symm ≪≫
      (emb.extendFunctor _).mapIso e)⟩

section
variable {C B D : Type*} [CommRing C] [Algebra S C] [CommRing B] [CommRing D]
  [Algebra C B] [Algebra C D] [Algebra S B] [Algebra S D] {d e r : ℕ}
local notation "H" => AdicCompletion (hIdeal B) B
local notation "H'" => AdicCompletion (hIdeal D) D

private theorem jackson_factor (g : Chart C B d) (g' : Chart C D e) (v : Fin d ↪ Fin e)
    (f : H →ₐ[C] H') (hc : ∀ i, f (g.coord i) = g'.coord (v i))
    (hs : ∀ i b, f (g.scaling i b) = g'.scaling (v i) (f b)) (i : Fin d) (b : H) :
    f (g.jackson i b) = g'.jackson (v i) (f b) := by
  have := g.tower
  have := g'.tower
  have : IsScalarTower S C H := IsScalarTower.to₁₂₄ S C B H
  have : IsScalarTower S C H' := IsScalarTower.to₁₂₄ S C D H'
  apply (g'.existsUnique_difference (v i) (f b)).unique _ (g'.jackson_spec _ _)
  have eqn := congrArg f (g.jackson_spec i b)
  simpa only [map_mul, map_sub, hc, hs, ← IsScalarTower.algebraMap_apply, AlgHom.map_algebraMap]
    using eqn

/-- Laplace expansion with the derivative coefficients collected by coordinate. -/
private theorem minor_gradient {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (K : Fin (r + 1) ↪o Fin e) (v : Fin d → Fin e) (x : Fin r → Fin e) (z : Fin d → N) :
    ∑ i, tupleMinor R K (Fin.cons (v i) x) • z i =
      ∑ a, (-1 : R) ^ a.val • tupleMinor R (a.succAboveOrderEmb.trans K) x •
        (∑ i, if K a = v i then z i else 0) := by
  simp only [tupleMinor_cons, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [mul_smul]

private theorem differential_single (g : Chart C B d) (J : Fin r ↪o Fin d) (b : H)
    (K : Fin (r + 1) ↪o Fin d) :
    g.differential r (Pi.single J b) K =
      ∑ i, tupleMinor C K (Fin.cons i J) • g.jackson i b := by
  refine Eq.trans ?_ (minor_gradient (R := C) K id J (fun i ↦ g.jackson i b)).symm
  rw [g.differential_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [id_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true, tupleMinor_ordered,
    Pi.single_apply]
  split_ifs <;> simp

private def factorTerm (v : Fin d ↪ Fin e) (f : H →ₐ[C] H') (r : ℕ) :
    ((Fin r ↪o Fin d) → H) →ₗ[C] ((Fin r ↪o Fin e) → H') :=
  LinearMap.pi fun K ↦ ∑ J : Fin r ↪o Fin d,
    tupleMinor C K (v ∘ J) • f.toLinearMap.comp (LinearMap.proj J)

private theorem factorTerm_apply (v : Fin d ↪ Fin e) (f : H →ₐ[C] H') (ω : (Fin r ↪o Fin d) → H)
    (K : Fin r ↪o Fin e) :
    factorTerm v f r ω K = ∑ J : Fin r ↪o Fin d, tupleMinor C K (v ∘ J) • f (ω J) := by
  simp only [factorTerm, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, AlgHom.toLinearMap_apply]

private theorem factorTerm_single (v : Fin d ↪ Fin e) (f : H →ₐ[C] H') (J : Fin r ↪o Fin d)
    (K : Fin r ↪o Fin e) (b : H) :
    factorTerm v f r (Pi.single J b) K = tupleMinor C K (v ∘ J) • f b := by
  rw [factorTerm_apply, Finset.sum_eq_single J]
  · rw [Pi.single_eq_same]
  · intro L _ hL
    rw [Pi.single_eq_of_ne hL, map_zero, smul_zero]
  · simp

private theorem factorTerm_comm_single (g : Chart C B d) (g' : Chart C D e) (v : Fin d ↪ Fin e)
    (f : H →ₐ[C] H') (hf : ∀ k b, g'.jackson k (f b) =
      ∑ i, if k = v i then f (g.jackson i b) else 0) (J : Fin r ↪o Fin d) (b : H)
    (K : Fin (r + 1) ↪o Fin e) :
    factorTerm v f (r + 1) (g.differential r (Pi.single J b)) K =
      g'.differential r (factorTerm v f r (Pi.single J b)) K := by
  rw [factorTerm_apply, g'.differential_apply]
  simp only [differential_single, map_sum, map_smul, factorTerm_single, hf]
  conv_lhs => simp only [Finset.smul_sum]
  rw [Finset.sum_comm, ← minor_gradient (R := C) K v (v ∘ J) (fun i ↦ f (g.jackson i b))]
  apply Finset.sum_congr rfl
  intro i _
  have eqn : Fin.cons (v i) (v ∘ J) = v ∘ Fin.cons i J := by
    funext j
    exact Fin.cases rfl (fun _ ↦ rfl) j
  rw [eqn, tupleMinor_comp v K, Finset.sum_smul]
  simp only [mul_smul]

end

/-- Paper: Complete §A.2.2 after Lemma A.2.2.5, p. 460. An inclusion of distinct parameters
induces the cochain map on coordinate wedges. The determinant accounts for a
permutation of the retained indices and is zero on the other basis coefficients. -/
theorem factor_map {C : Type*} {B D : Type u} [CommRing C] [Algebra S C] [CommRing B] [CommRing D]
    [Algebra C B] [Algebra C D] [Algebra S B] [Algebra S D] {d e : ℕ}
    (g : Chart C B d) (g' : Chart C D e) (v : Fin d ↪ Fin e)
    (f : AdicCompletion (hIdeal B) B →ₐ[C] AdicCompletion (hIdeal D) D)
    (_hcoord : ∀ i, f (g.coord i) = g'.coord (v i))
    (_hscale : ∀ i b, f (g.scaling i b) = g'.scaling (v i) (f b))
    (_hother : ∀ j, j ∉ Set.range v → ∀ b, g'.jackson j (f b) = 0) :
    ∃ F : g.complex ⟶ g'.complex, ∀ (r : ℕ) (J : Fin r ↪o Fin d) (K : Fin r ↪o Fin e) b,
      F.f r (fun J' ↦ if J' = J then b else 0) K =
        (Matrix.of (fun a b' : Fin r ↦ if K a = v (J b') then (1 : C) else 0)).det • f b :=
  by
    have hf (k : Fin e) (b) : g'.jackson k (f b) =
        ∑ i, if k = v i then f (g.jackson i b) else 0 := by
      by_cases hk : k ∈ Set.range v
      · obtain ⟨i, rfl⟩ := hk
        simp only [EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        exact (jackson_factor g g' v f _hcoord _hscale i b).symm
      · rw [_hother k hk]
        exact (Finset.sum_eq_zero fun i _ ↦ ite_eq_right (fun h ↦ hk ⟨i, h.symm⟩)).symm
    let F : g.complex ⟶ g'.complex := CochainComplex.ofHom
      (fun r ↦ ModuleCat.ofHom (factorTerm v f r)) (fun r ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro ω
        simp only [complex, CochainComplex.of, CochainComplex.of_d]
        change factorTerm v f _ (g.differential r ω) = g'.differential r (factorTerm v f r ω)
        rw [← Finset.univ_sum_single ω]
        simp only [map_sum]
        apply Finset.sum_congr rfl
        intro J _
        exact funext fun K ↦ factorTerm_comm_single g g' v f hf J (ω J) K)
    refine ⟨F, fun r J K b ↦ ?_⟩
    change factorTerm v f r _ K = _
    refine Eq.trans ?_ (factorTerm_single v f J K b)
    exact congrArg (fun ω ↦ factorTerm v f r ω K) (by
      funext j
      by_cases hj : j = J <;> simp [hj])

section

local notation "Poly(" d ")" => MvPolynomial (Fin d) S
local notation "Comp(" d ")" => AdicCompletion (hIdeal (Poly(d))) (Poly(d))

private def polynomialChart (d : ℕ) : Chart S (Poly(d)) d where
  tower := inferInstance
  flatBase := inferInstance
  smooth := { }
  map := AlgHom.id _ _
  etale := RingHom.Etale.of_bijective Function.bijective_id

private theorem map_hIdeal {A B : Type*} [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
    (f : A →ₐ[S] B) : (hIdeal A).map f = hIdeal B := by
  rw [hIdeal, hIdeal, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun t : B ↦ Ideal.span {t}) (f.commutes h)

private def completeAlgebraMap {A B : Type*} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (f : A →ₐ[S] B) :
    AdicCompletion (hIdeal A) A →ₐ[S] AdicCompletion (hIdeal B) B :=
  AdicCompletion.mapₐ f (Ideal.map_le_iff_le_comap.mp (map_hIdeal f).le)

private theorem completeAlgebraMap_of {A B : Type*} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (f : A →ₐ[S] B) (p : A) :
    completeAlgebraMap f (AdicCompletion.of _ _ p) = AdicCompletion.of _ _ (f p) :=
  AdicCompletion.mapₐ_of f _ p

private theorem completeAlgebraMap_comp {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
    [Algebra S A] [Algebra S B] [Algebra S D] (f : A →ₐ[S] B) (f' : B →ₐ[S] D) :
    (completeAlgebraMap f').comp (completeAlgebraMap f) =
      completeAlgebraMap (f'.comp f) :=
  AdicCompletion.mapₐ_comp f' _ f _

private theorem completeAlgebraMap_eval_mk {A B : Type*} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (f : A →ₐ[S] B) (n : ℕ)
    (z : AdicCompletion (hIdeal A) A) (p : A)
    (hp : AdicCompletion.evalₐ (hIdeal A) n z = Ideal.Quotient.mk _ p) :
    AdicCompletion.evalₐ (hIdeal B) n (completeAlgebraMap f z) = Ideal.Quotient.mk _ (f p) := by
  rw [completeAlgebraMap, AdicCompletion.evalₐ_mapₐ, hp]
  rfl

private def polynomialScaling {d : ℕ} (i : Fin d) : Poly(d) →ₐ[S] Poly(d) :=
  MvPolynomial.aeval fun j ↦
    if j = i then MvPolynomial.C (Polynomial.X : S) * MvPolynomial.X j else MvPolynomial.X j

private theorem polynomialScaling_X {d : ℕ} (i j : Fin d) :
    polynomialScaling i (MvPolynomial.X j) =
      if j = i then MvPolynomial.C (Polynomial.X : S) * MvPolynomial.X j else MvPolynomial.X j :=
  MvPolynomial.aeval_X _ _

private theorem polynomialChart_scaling {d : ℕ} (i : Fin d) :
    ((polynomialChart d).scaling i).toAlgHom = completeAlgebraMap (polynomialScaling i) := by
  have he :
      ((polynomialChart d).scaling i).toAlgHom.comp
          (IsScalarTower.toAlgHom S (Poly(d)) (Comp(d))) =
        (IsScalarTower.toAlgHom S (Poly(d)) (Comp(d))).comp (polynomialScaling i) := by
    apply MvPolynomial.algHom_ext
    intro j
    have hj := ((polynomialChart d).scaling_spec i).2.2.2 j
    rw [AlgHom.comp_apply, AlgHom.comp_apply, polynomialScaling_X]
    by_cases hij : j = i
    · rw [ite_eq_left hij, map_mul, IsScalarTower.coe_toAlgHom', ← MvPolynomial.algebraMap_eq]
      have hX : algebraMap Poly(d) Comp(d) (algebraMap S Poly(d) Polynomial.X) =
          algebraMap S Comp(d) Polynomial.X :=
        (IsScalarTower.algebraMap_apply S Poly(d) Comp(d) Polynomial.X).symm
      rw [hX]
      rw [ite_eq_left hij] at hj
      exact hj
    · rw [ite_eq_right hij]
      rw [ite_eq_right hij] at hj
      exact hj
  have hI : (hIdeal Poly(d)).FG := Submodule.fg_span_singleton _
  have hmap : (hIdeal Poly(d)).map (algebraMap Poly(d) Comp(d)) = hIdeal Comp(d) :=
    map_hIdeal (IsScalarTower.toAlgHom S Poly(d) Comp(d))
  have : IsAdicComplete (hIdeal Comp(d)) Comp(d) := by
    rw [← hmap, IsAdicComplete.map_algebraMap_iff]
    exact AdicCompletion.isAdicComplete hI
  have hle (f : Comp(d) →ₐ[S] Comp(d)) :
      (hIdeal Poly(d)).map (algebraMap Poly(d) Comp(d)) ≤ (hIdeal Comp(d)).comap f := by
    rw [hmap]
    exact Ideal.map_le_iff_le_comap.mp (map_hIdeal f).le
  apply AlgHom.toRingHom_injective
  apply AdicCompletion.ringHom_ext (J := hIdeal Comp(d)) hI
    (hle ((polynomialChart d).scaling i).toAlgHom) (hle (completeAlgebraMap (polynomialScaling i)))
  exact RingHom.ext fun p ↦
    (DFunLike.congr_fun he p).trans (completeAlgebraMap_of (polynomialScaling i) p).symm

end

/-- Paper: Complete §A.2.2 after Lemma A.2.2.5, p. 460. The inclusion of the first polynomial
factor in the plane witnesses all the hypotheses, with a nonconstant retained
coordinate and a second Jackson operator annihilating the whole image. -/
theorem factor_inclusion_witness :
    let B := MvPolynomial (Fin 1) S
    let D := MvPolynomial (Fin 2) S
    ∃ (g : Chart S B 1) (g' : Chart S D 2)
      (f : AdicCompletion (hIdeal B) B →ₐ[S] AdicCompletion (hIdeal D) D),
      g.map = AlgHom.id S B ∧ g'.map = AlgHom.id S D ∧
      f (g.coord 0) = g'.coord 0 ∧ (∀ b, f (g.scaling 0 b) = g'.scaling 0 (f b)) ∧
      (∀ b, g'.jackson 1 (f b) = 0) ∧ g'.jackson 0 (f (g.coord 0)) ≠ 0 := by
  let B := MvPolynomial (Fin 1) S
  let D := MvPolynomial (Fin 2) S
  let inc : B →ₐ[S] D := MvPolynomial.rename (fun _ : Fin 1 ↦ (0 : Fin 2))
  let f := completeAlgebraMap inc
  have hcoord : f ((polynomialChart 1).coord 0) = (polynomialChart 2).coord 0 := by
    have hi : inc (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.rename_X _ _
    have hm := completeAlgebraMap_of inc (MvPolynomial.X 0)
    rw [hi] at hm
    exact hm
  have hscale : inc.comp (polynomialScaling (0 : Fin 1)) =
      (polynomialScaling (0 : Fin 2)).comp inc := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hi : inc (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.rename_X _ _
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hi, polynomialScaling_X, polynomialScaling_X,
      ite_eq_left rfl, ite_eq_left rfl, map_mul, hi, MvPolynomial.algHom_C]
    rfl
  have hfixed : (polynomialScaling (1 : Fin 2)).comp inc = inc := by
    apply MvPolynomial.algHom_ext
    intro i
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, polynomialScaling_X, ite_eq_right h01, inc]
  refine ⟨polynomialChart 1, polynomialChart 2, f, rfl, rfl, hcoord, ?_, ?_, ?_⟩
  · intro b
    have he : f.comp ((polynomialChart 1).scaling 0).toAlgHom =
        ((polynomialChart 2).scaling 0).toAlgHom.comp f := by
      rw [polynomialChart_scaling, polynomialChart_scaling]
      exact (completeAlgebraMap_comp _ _).trans
        ((congrArg completeAlgebraMap hscale).trans (completeAlgebraMap_comp _ _).symm)
    exact DFunLike.congr_fun he b
  · intro b
    have he : ((polynomialChart 2).scaling 1).toAlgHom.comp f = f := by
      rw [polynomialChart_scaling]
      exact (completeAlgebraMap_comp _ _).trans (congrArg completeAlgebraMap hfixed)
    apply ((polynomialChart 2).existsUnique_difference 1 (f b)).unique
      ((polynomialChart 2).jackson_spec 1 _)
    have hb : (polynomialChart 2).scaling 1 (f b) = f b := DFunLike.congr_fun he b
    rw [hb, sub_self, mul_zero]
  · rw [hcoord, (polynomialChart 2).jackson_coord 0 0, ite_eq_left rfl]
    let ev : D →+* ℤ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ 0)
    have hh : ev (algebraMap S D h) = 0 := by
      show ev (MvPolynomial.C h) = 0
      rw [show ev (MvPolynomial.C h) = (Polynomial.evalRingHom 1) h from
        MvPolynomial.eval₂Hom_C _ _ _]
      simp only [h, map_sub, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_X, sub_self]
    let red := Ideal.Quotient.lift (hIdeal D) ev (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul, hh, zero_mul])
    exact fun hz ↦ (one_ne_zero : (1 : ℤ) ≠ 0) (by
      simpa only [map_one, map_zero] using congrArg (red.comp (AdicCompletion.evalOneₐ _).toRingHom) hz)

section
variable {B : Type*} [CommRing B] [Algebra S B] {d : ℕ}

private theorem jackson_pow_succ (g : Chart S B d) (i : Fin d) (n : ℕ) :
    g.jackson i (g.coord i ^ (n + 1)) = qInt (n + 1) • g.coord i ^ n := by
  let A := AdicCompletion (hIdeal B) B
  let t : A := g.coord i
  have hq : h * qInt (n + 1) = Polynomial.X ^ (n + 1) - 1 := by
    rw [mul_comm, qInt_eq_sum, h, geom_sum_mul]
  apply (g.existsUnique_difference i (t ^ (n + 1))).unique (g.jackson_spec i _)
  rw [map_pow, (g.scaling_spec i).2.2.2 i, ite_eq_left rfl, mul_pow, ← sub_one_mul]
  have hm := congrArg (algebraMap S A) hq
  simp only [map_mul, map_sub, map_pow, map_one] at hm
  rw [Algebra.smul_def, ← hm, pow_succ']
  ac_rfl

private theorem jackson_pow_other (g : Chart S B d) {i j : Fin d} (hji : j ≠ i) (n : ℕ) :
    g.jackson i (g.coord j ^ n) = 0 := by
  apply (g.existsUnique_difference i (g.coord j ^ n)).unique (g.jackson_spec i _)
  rw [map_pow, (g.scaling_spec i).2.2.2 j, ite_eq_right hji, sub_self, mul_zero]

private theorem scaling_pow_other (g : Chart S B d) {i j : Fin d} (hji : j ≠ i) (n : ℕ) :
    g.scaling i (g.coord j ^ n) = g.coord j ^ n := by
  rw [map_pow, (g.scaling_spec i).2.2.2 j, ite_eq_right hji]
end

/-- Paper: Complete Lemma A.2.2.5, p. 460. In positive weight (a,b) the second differential
in the order dx,dy has coefficients −[b] and [a]. -/
theorem two_variable_square {B : Type*} [CommRing B] [Algebra S B] (g : Chart S B 2)
    {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b) (r s : S) :
    let x := g.coord 0
    let y := g.coord 1
    let ω := fun J : Fin 1 ↪o Fin 2 ↦ if J 0 = 0 then r • (x ^ (a - 1) * y ^ b)
      else s • (x ^ a * y ^ (b - 1))
    g.differential 1 ω ((OrderIso.refl _).toOrderEmbedding) =
      (-qInt b * r + qInt a * s) • (x ^ (a - 1) * y ^ (b - 1)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt _ha)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt _hb)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := h01.symm
  dsimp only [Nat.succ_sub_one]
  rw [g.differential_apply, Fin.sum_univ_two]
  have hd₀ : ((0 : Fin 2).succAboveOrderEmb.trans
      (OrderIso.refl (Fin 2)).toOrderEmbedding) 0 = 1 := rfl
  have hd₁ : ((1 : Fin 2).succAboveOrderEmb.trans
      (OrderIso.refl (Fin 2)).toOrderEmbedding) 0 = 0 := rfl
  have hj (i : Fin 2) : (OrderIso.refl (Fin 2)).toOrderEmbedding i = i := rfl
  simp only [hd₀, hd₁, hj, ite_eq_right h10, ite_true, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, one_smul, neg_smul, map_smul]
  simp only [g.jackson_mul, jackson_pow_other g h10, jackson_pow_other g h01,
    scaling_pow_other g h10, zero_mul, mul_zero, add_zero, zero_add,
    jackson_pow_succ, smul_mul_assoc, mul_smul_comm, smul_smul, ← neg_smul, ← add_smul]
  congr 1
  ring

end Chart

namespace Line
local notation "P" => MvPolynomial (Fin 1) S
local notation:max "Smod" m:arg => S ⧸ (hIdeal S) ^ (m + 1)
local notation:max "weightIdeal" m:arg n:arg => (hIdeal S ^ (m + 1) ⊔ Ideal.span {qInt (n + 1)})
local notation:max "weights" m:arg => (⨁ n : ℕ, S ⧸ weightIdeal m n)

/-- Paper: Complete Example A.2.2.6, p. 461. The Jackson operator on a positive monomial
with a scalar coefficient, before projection to finite precision. -/
theorem derivative_monomial (g : Chart S P 1) (_hg : g.map = AlgHom.id S P)
    (n : ℕ) (b : S) :
    g.jackson 0 (b • g.coord 0 ^ (n + 1)) = (qInt (n + 1) * b) • g.coord 0 ^ n := by
  rw [map_smul, Chart.jackson_pow_succ, smul_smul, mul_comm b]

section

local notation "H" => AdicCompletion (hIdeal P) P
local notation "I(" m ")" => hIdeal S ^ (m + 1)
local notation "J(" m ")" => hIdeal P ^ (m + 1)
local notation "π(" m ")" => Ideal.Quotient.mk (I(m))

private theorem truncIdeal_eq (m : ℕ) :
    J(m) = (I(m)).map (MvPolynomial.C : S →+* P) := by
  rw [Ideal.map_pow, hIdeal, hIdeal, Ideal.map_span, Set.image_singleton,
    Algebra.algebraMap_self, RingHom.id_apply]
  rfl

private def polynomialTrunc (m : ℕ) : (P ⧸ J(m)) ≃ₐ[S] Polynomial (Smod m) :=
  ((Ideal.quotientEquivAlgOfEq S (truncIdeal_eq m)).trans
    (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin 1) (I(m))).symm).trans
    ((MvPolynomial.uniqueAlgEquiv (Smod m) (Fin 1)).restrictScalars S)

private def lineEval (m : ℕ) : H →ₐ[S] Polynomial (Smod m) :=
  (polynomialTrunc m).toAlgHom.comp ((AdicCompletion.evalₐ (hIdeal P) (m + 1)).restrictScalars S)

private theorem lineEval_surjective (m : ℕ) : Function.Surjective (lineEval m) :=
  (polynomialTrunc m).surjective.comp (AdicCompletion.surjective_evalₐ _ _)

private theorem lineEval_coord (g : Chart S P 1) (hg : g.map = AlgHom.id S P) (m : ℕ) :
    lineEval m (g.coord 0) = Polynomial.X := by
  rw [Chart.coord, hg, AlgHom.id_apply, lineEval, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply]
  have hev : AdicCompletion.evalₐ (hIdeal P) (m + 1) (algebraMap P H (MvPolynomial.X 0)) =
      Ideal.Quotient.mk _ (MvPolynomial.X 0) := AdicCompletion.evalₐ_of _ _ _
  rw [hev]
  have ht : (polynomialTrunc m) (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = Polynomial.X := by
    have hvar : (MvPolynomial.quotientEquivQuotientMvPolynomial (I(m)))
        (MvPolynomial.X (0 : Fin 1)) = Ideal.Quotient.mk _ (MvPolynomial.X 0) :=
      MvPolynomial.eval₂_X _ _ _
    simp only [polynomialTrunc, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
      ← hvar, AlgEquiv.symm_apply_apply, AlgEquiv.restrictScalars_apply,
      MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X]
  exact ht

private theorem lineEval_ker (m : ℕ) (z : H) :
    lineEval m z = 0 ↔ ∃ y : H, z = h ^ (m + 1) • y := by
  have he : lineEval m z = 0 ↔ z ∈ RingHom.ker (AdicCompletion.evalₐ (hIdeal P) (m + 1)) :=
    map_eq_zero_iff (polynomialTrunc m) (polynomialTrunc m).injective
  rw [he]
  have hI : hIdeal P = Ideal.span {algebraMap S P h} := rfl
  rw [AdicCompletion.ker_evalₐ_eq_map_powTC (I := hIdeal P)
    (Submodule.fg_span_singleton _) (m + 1), Ideal.map_pow,
    congrArg (fun I : Ideal P ↦ I.map (algebraMap P H)) hI, Ideal.map_span, Set.image_singleton,
    ← IsScalarTower.algebraMap_apply S P H, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← map_pow]
  exact exists_congr (fun _ ↦ by rw [Algebra.smul_def])

private def finiteDifferential (m : ℕ) : Polynomial (Smod m) →ₗ[Smod m] Polynomial (Smod m) :=
  (Polynomial.basisMonomials (Smod m)).constr (Smod m) (fun
    | 0 => 0
    | n + 1 => Polynomial.monomial n (π(m) (qInt (n + 1))))

private theorem finiteDifferential_monomial (m n : ℕ) (b : Smod m) :
    finiteDifferential m (Polynomial.monomial n b) =
      match n with
      | 0 => 0
      | k + 1 => Polynomial.monomial k (π(m) (qInt (k + 1)) * b) := by
  have hmon : Polynomial.monomial n b = b • (Polynomial.basisMonomials (Smod m)) n := by
    rw [Polynomial.coe_basisMonomials, ← map_smul, smul_eq_mul, mul_one]
  rw [hmon, map_smul, finiteDifferential, Module.Basis.constr_basis]
  cases n with
  | zero => exact smul_zero _
  | succ n => rw [← map_smul, smul_eq_mul, mul_comm]

private theorem lineEval_jackson (g : Chart S P 1) (hg : g.map = AlgHom.id S P) (m : ℕ)
    (z : H) : lineEval m (g.jackson 0 z) = finiteDifferential m (lineEval m z) := by
  let poly : Polynomial S →ₐ[S] H := (IsScalarTower.toAlgHom S P H).comp
    (MvPolynomial.uniqueAlgEquiv S (Fin 1)).symm.toAlgHom
  have hp0 (b : S) : poly (Polynomial.C b) = algebraMap S H b := poly.commutes b
  have hp1 : poly Polynomial.X = g.coord 0 := by
    rw [Chart.coord, hg, AlgHom.id_apply]
    simp only [poly, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.uniqueAlgEquiv_symm_apply,
      Polynomial.eval₂_X, IsScalarTower.coe_toAlgHom']
    rfl
  have hp (p : Polynomial S) :
      lineEval m (g.jackson 0 (poly p)) = finiteDifferential m (lineEval m (poly p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n b =>
      have hpx : poly (Polynomial.monomial n b) = b • g.coord 0 ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hp0, hp1, Algebra.smul_def]
      have hmono (s : S) (k : ℕ) : lineEval m (s • g.coord 0 ^ k) =
          Polynomial.monomial k (π(m) s) := by
        rw [Algebra.smul_def, map_mul, (lineEval m).commutes, map_pow, lineEval_coord g hg]
        exact Polynomial.C_mul_X_pow_eq_monomial
      rw [hpx, hmono, finiteDifferential_monomial]
      cases n with
      | zero =>
        have hj : g.jackson 0 1 = 0 := by
          apply (g.existsUnique_difference 0 1).unique (g.jackson_spec 0 1)
          rw [map_one, sub_self, mul_zero]
        simp only [pow_zero, map_smul (g.jackson 0), hj, smul_zero, map_zero]
      | succ n =>
        rw [derivative_monomial g hg, hmono, map_mul]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal P) (m + 1) z)
  obtain ⟨p, hp'⟩ := (MvPolynomial.uniqueAlgEquiv S (Fin 1)).symm.surjective a
  have hred : lineEval m (poly p) = lineEval m z := by
    have hev : AdicCompletion.evalₐ (hIdeal P) (m + 1) (algebraMap P H a) =
        Ideal.Quotient.mk _ a := AdicCompletion.evalₐ_of _ _ _
    simp only [poly, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom, hp',
      lineEval, AlgHom.restrictScalars_apply, hev, ha]
  obtain ⟨y, hy⟩ := (lineEval_ker m (z - poly p)).mp (by rw [map_sub, hred, sub_self])
  have hj : lineEval m (g.jackson 0 (z - poly p)) = 0 := by
    rw [hy, map_smul]
    exact (lineEval_ker m _).mpr ⟨_, rfl⟩
  rw [map_sub, map_sub, sub_eq_zero] at hj
  rw [hj, hp, hred]


private def lineTupleZero : Fin 0 ↪o Fin 1 := Fin.castLEOrderEmb (Nat.zero_le 1)

private def lineTupleOne : Fin 1 ↪o Fin 1 := (OrderIso.refl _).toOrderEmbedding

private def lineDegreeZero (g : Chart S P 1) : g.complex.X 0 ≅ ModuleCat.of S H :=
  letI : Unique (Fin 0 ↪o Fin 1) :=
    ⟨⟨lineTupleZero⟩, fun _J ↦ RelEmbedding.ext fun i ↦ Fin.elim0 i⟩
  (LinearEquiv.funUnique (Fin 0 ↪o Fin 1) S H).toModuleIso

private def lineDegreeOne (g : Chart S P 1) : g.complex.X 1 ≅ ModuleCat.of S H :=
  letI : Unique (Fin 1 ↪o Fin 1) :=
    ⟨⟨lineTupleOne⟩, fun _J ↦ RelEmbedding.ext fun _ ↦ Subsingleton.elim _ _⟩
  (LinearEquiv.funUnique (Fin 1 ↪o Fin 1) S H).toModuleIso

private theorem lineDifferential (g : Chart S P 1) :
    g.complex.d 0 1 ≫ (lineDegreeOne g).hom =
      (lineDegreeZero g).hom ≫ ModuleCat.ofHom (g.jackson 0) := by
  have hd : g.complex.d 0 1 = ModuleCat.ofHom (g.differential 0) :=
    CochainComplex.of_d (fun r : ℕ ↦ ModuleCat.of S ((Fin r ↪o Fin 1) → H))
      (fun r ↦ ModuleCat.ofHom (g.differential r)) 0
  rw [hd]
  have happ (ω : (Fin 0 ↪o Fin 1) → H) :
      g.differential 0 ω lineTupleOne = g.jackson 0 (ω lineTupleZero) := by
    rw [Chart.differential_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
    congr 2
    exact RelEmbedding.ext fun i ↦ Fin.elim0 i
  exact ModuleCat.hom_ext (LinearMap.ext (fun ω ↦ happ ω))

private def lineTerm₀ (g : Chart S P 1) : (g.complex.extend ComplexShape.embeddingUpNat).X 0 ≅ ModuleCat.of S H :=
  g.complex.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl ≪≫ lineDegreeZero g

private def lineTerm₁ (g : Chart S P 1) : (g.complex.extend ComplexShape.embeddingUpNat).X 1 ≅ ModuleCat.of S H :=
  g.complex.extendXIso ComplexShape.embeddingUpNat (i := 1) rfl ≪≫ lineDegreeOne g

private theorem lineTerm_d (g : Chart S P 1) :
    (g.complex.extend ComplexShape.embeddingUpNat).d 0 1 ≫ (lineTerm₁ g).hom = (lineTerm₀ g).hom ≫ ModuleCat.ofHom (g.jackson 0) := by
  have hd : (g.complex.extend ComplexShape.embeddingUpNat).d 0 1 =
      (g.complex.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).hom ≫
        g.complex.d 0 1 ≫ (g.complex.extendXIso ComplexShape.embeddingUpNat (i := 1) rfl).inv :=
    HomologicalComplex.extend_d_eq _ _ rfl rfl
  simp only [hd, lineTerm₀, lineTerm₁, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc,
    lineDifferential]

private theorem lineTerm_isZero (g : Chart S P 1) (j : ℤ) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    IsZero ((g.complex.extend ComplexShape.embeddingUpNat).X j) := by
  by_cases he : ∃ r : ℕ, ComplexShape.embeddingUpNat.f r = j
  · obtain ⟨r, rfl⟩ := he
    have hr : 1 < r := by
      have h0' : (r : ℤ) ≠ 0 := h0
      have h1' : (r : ℤ) ≠ 1 := h1
      omega
    have : IsEmpty (Fin r ↪o Fin 1) := ⟨fun K ↦ by
      have hk := Fintype.card_le_of_injective K K.injective
      simp only [Fintype.card_fin] at hk
      omega⟩
    exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of S ((Fin r ↪o Fin 1) → H))).of_iso
      (g.complex.extendXIso ComplexShape.embeddingUpNat rfl)
  · exact g.complex.isZero_extend_X _ _ (fun r hr ↦ he ⟨r, hr⟩)

private theorem lineFlatCompletion : Module.Flat S H := by
  let : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing S P
  exact Module.Flat.trans S P H

private theorem lineFlatComplex (g : Chart S P 1) (i : ℤ) :
    Module.Flat S ((g.complex.extend ComplexShape.embeddingUpNat).X i) := by
  let K := g.complex.extend ComplexShape.embeddingUpNat
  let : Module.Flat S H := lineFlatCompletion
  by_cases hi : i = 0
  · subst i
    exact Module.Flat.of_linearEquiv
      ((g.complex.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl) ≪≫ lineDegreeZero g).toLinearEquiv
  by_cases hj : i = 1
  · subst i
    exact Module.Flat.of_linearEquiv
      ((g.complex.extendXIso ComplexShape.embeddingUpNat (i := 1) rfl) ≪≫ lineDegreeOne g).toLinearEquiv
  have : Subsingleton (K.X i) := ModuleCat.isZero_iff_subsingleton.mp (lineTerm_isZero g i hi hj)
  infer_instance

private theorem lineEval_ker_eq (m : ℕ) :
    LinearMap.ker (lineEval m).toLinearMap = I(m) • (⊤ : Submodule S H) := by
  open scoped Pointwise in
  ext z
  have hi : I(m) = Ideal.span {h ^ (m + 1)} := by
    rw [hIdeal, Algebra.algebraMap_self, RingHom.id_apply, Ideal.span_singleton_pow]
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, lineEval_ker, hi,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, eq_comm]

open scoped TensorProduct ChangeOfRings in
private def lineTensorIso (m : ℕ) :
    (ModuleCat.extendScalars π(m)).obj (ModuleCat.of S H) ≅
      ModuleCat.of (Smod m) (Polynomial (Smod m)) := by
  let e := TensorProduct.quotTensorEquivQuotSMul H (I(m)) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (lineEval_ker_eq m).symm ≪≫ₗ
    (lineEval m).toLinearMap.quotKerEquivOfSurjective (lineEval_surjective m)
  let f := (lineEval m).toLinearMap.liftBaseChange (Smod m)
  have he : ∀ z, f z = e z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul a z =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [LinearMap.liftBaseChange_tmul]
      have heq := TensorProduct.quotTensorEquivQuotSMul_mk_tmul (I(m)) a z
      simp only [e, LinearEquiv.trans_apply, heq, Submodule.quotEquivOfEq_mk]
      have hmk : (lineEval m).toLinearMap.quotKerEquivOfSurjective (lineEval_surjective m)
          (Submodule.Quotient.mk (a • z)) = (lineEval m).toLinearMap (a • z) :=
        LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _
      rw [hmk, map_smul]
      rfl
  exact (LinearEquiv.ofBijective f ((funext he).symm ▸ e.bijective)).toModuleIso

open scoped ChangeOfRings in
private theorem lineTensorIso_naturality (g : Chart S P 1) (hg : g.map = AlgHom.id S P)
    (m : ℕ) :
    (ModuleCat.extendScalars π(m)).map (ModuleCat.ofHom (g.jackson 0)) ≫ (lineTensorIso m).hom =
      (lineTensorIso m).hom ≫ ModuleCat.ofHom (finiteDifferential m) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  show (1 : Smod m) • lineEval m (g.jackson 0 z) =
    finiteDifferential m ((1 : Smod m) • lineEval m z)
  simpa only [one_smul] using lineEval_jackson g hg m z


end

/-- Paper: Complete Example A.2.2.6, p. 461. At precision h^(m+1) the actual derived
extension of scalars is the two-term polynomial complex. The displayed differential
kills constants and is diagonal from weight n+1 to the monomial tⁿdt. -/
theorem finite_complex (g : Chart S P 1) (_hg : g.map = AlgHom.id S P) (m : ℕ) :
    let T := Smod m
    let π := Ideal.Quotient.mk (hIdeal S ^ (m + 1))
    let F := (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} π).functor
    ∃ D : Polynomial T →ₗ[T] Polynomial T,
      (∀ b, D (Polynomial.C b) = 0) ∧
      (∀ n b, D (Polynomial.monomial (n + 1) b) = Polynomial.monomial n (π (qInt (n + 1)) * b)) ∧
      Nonempty (F.obj (DerivedCategory.Q.obj (g.complex.extend ComplexShape.embeddingUpNat)) ≅
        DerivedCategory.Q.obj (HomologicalComplex.double (ModuleCat.ofHom D)
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl))) := by
  let K := g.complex.extend ComplexShape.embeddingUpNat
  let E := ModuleCat.extendScalars (Ideal.Quotient.mk (hIdeal S ^ (m + 1)))
  let L := (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let Δ := HomologicalComplex.double (ModuleCat.ofHom (finiteDifferential m))
    (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
  let e₀ : K.X 0 ≅ ModuleCat.of S (AdicCompletion (hIdeal P) P) := lineTerm₀ g
  let e₁ : K.X 1 ≅ ModuleCat.of S (AdicCompletion (hIdeal P) P) := lineTerm₁ g
  have h01 : (0 : ℤ) ≠ 1 := by decide
  have hd : K.d 0 1 ≫ e₁.hom = e₀.hom ≫ ModuleCat.ofHom (g.jackson 0) := lineTerm_d g
  let U := DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
    (Ideal.Quotient.mk (hIdeal S ^ (m + 1)))
  let : CochainComplex.IsStrictlyLE K 1 := (CochainComplex.isStrictlyLE_iff K 1).mpr
    (fun i hi ↦ lineTerm_isZero g i (by omega) (by omega))
  let (i : ℤ) : Module.Flat S (K.X i) := lineFlatComplex g i
  have := U.comparison_isIso_of_kFlat K (CochainComplex.KFlat.kFlat_of_flat K 1)
  refine ⟨finiteDifferential m, ?_, fun n b ↦ finiteDifferential_monomial m (n + 1) b, ?_⟩
  · intro b
    rw [← Polynomial.monomial_zero_left, finiteDifferential_monomial]
  have hz (j : ℤ) (hj₀ : j ≠ 0) (hj₁ : j ≠ 1) : IsZero (L.X j) :=
    E.map_isZero (lineTerm_isZero g j hj₀ hj₁)
  let a₀ : Δ.X 0 ≅ L.X 0 := HomologicalComplex.doubleXIso₀ _ _ ≪≫
    (lineTensorIso m).symm ≪≫ (E.mapIso e₀).symm
  let a₁ : Δ.X 1 ≅ L.X 1 := HomologicalComplex.doubleXIso₁ _ _ h01 ≪≫
    (lineTensorIso m).symm ≪≫ (E.mapIso e₁).symm
  let a (j : ℤ) : Δ.X j ≅ L.X j :=
    if hj₀ : j = 0 then eqToIso (congrArg Δ.X hj₀) ≪≫ a₀ ≪≫ eqToIso (congrArg L.X hj₀.symm)
    else if hj₁ : j = 1 then eqToIso (congrArg Δ.X hj₁) ≪≫ a₁ ≪≫ eqToIso (congrArg L.X hj₁.symm)
    else (HomologicalComplex.isZero_double_X _ _ j hj₀ hj₁).iso (hz j hj₀ hj₁)
  refine ⟨asIso (U.comparison.app K) ≪≫ DerivedCategory.Q.mapIso
    (HomologicalComplex.Hom.isoOfComponents a ?_).symm⟩
  intro i j hij
  by_cases hi : i = 0
  · subst i
    have hj : j = 1 := hij.symm
    clear hij
    subst j
    have hmap : E.map (K.d 0 1) ≫ E.map e₁.hom =
        E.map e₀.hom ≫ E.map (ModuleCat.ofHom (g.jackson 0)) := by
      rw [← Functor.map_comp, ← Functor.map_comp, hd]
    simp only [a, dite_eq_left rfl, dite_eq_right h01.symm, eqToIso_refl, Iso.refl_trans, Iso.trans_refl,
      a₀, a₁, Iso.trans_hom, Iso.symm_hom, Δ, HomologicalComplex.double_d _ _ h01,
      Category.assoc, Iso.inv_hom_id_assoc]
    simp only [← cancel_mono (E.mapIso e₁).hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rw [show L.d 0 1 = E.map (K.d 0 1) from rfl, Functor.mapIso_hom, hmap,
      ← Functor.mapIso_hom, Iso.inv_hom_id_assoc, ← cancel_mono (lineTensorIso m).hom]
    have hs : E.map (ModuleCat.ofHom (g.jackson 0)) ≫ (lineTensorIso m).hom =
        (lineTensorIso m).hom ≫ ModuleCat.ofHom (finiteDifferential m) :=
      lineTensorIso_naturality g _hg m
    simp only [Category.assoc, hs, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  · by_cases hi₁ : i = 1
    · subst i
      have hje : j = 2 := hij.symm
      clear hij
      subst j
      exact (hz 2 (by decide) (by decide)).eq_of_tgt _ _
    · exact (HomologicalComplex.isZero_double_X _ _ i hi hi₁).eq_of_src _ _

section

private theorem evalOne_qInt (n : ℕ) :
    Polynomial.evalRingHom (1 : ℤ) (qInt n) = (n : ℤ) := by
  simp only [qInt_eq_sum, map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private theorem ker_evalOne : RingHom.ker (Polynomial.evalRingHom (1 : ℤ)) = hIdeal S := by
  rw [Polynomial.ker_evalRingHom, hIdeal, Algebra.algebraMap_self, RingHom.id_apply, map_one, h]

private theorem h_ne_zero : (h : S) ≠ 0 := by
  simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)

private theorem h_pow_dvd_of_qInt_mul (n k : ℕ) (f : S)
    (hf : h ^ k ∣ qInt (n + 1) * f) : h ^ k ∣ f := by
  induction k generalizing f with
  | zero => simp only [pow_zero, one_dvd]
  | succ k ih =>
    let ev := Polynomial.evalRingHom (1 : ℤ)
    have hh : ev h = 0 := by simp only [ev, h, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_one, sub_self]
    obtain ⟨z, hz⟩ := hf
    have hf₀ : ev f = 0 := by
      have he := congrArg ev hz
      rw [map_mul, evalOne_qInt, map_mul, map_pow, hh, zero_pow (Nat.succ_ne_zero _),
        zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)
    have hdiv : h ∣ f := by
      apply Ideal.mem_span_singleton.mp
      rw [← show hIdeal S = Ideal.span {h} by
        rw [hIdeal, Algebra.algebraMap_self, RingHom.id_apply], ← ker_evalOne]
      exact hf₀
    obtain ⟨w, rfl⟩ := hdiv
    have hzw : qInt (n + 1) * w = h ^ k * z := by
      apply mul_left_cancel₀ h_ne_zero
      calc
        h * (qInt (n + 1) * w) = qInt (n + 1) * (h * w) := by ac_rfl
        _ = h ^ (k + 1) * z := hz
        _ = h * (h ^ k * z) := by rw [pow_succ', mul_assoc]
    rw [pow_succ']
    exact mul_dvd_mul_left h (ih w ⟨z, hzw⟩)

end

/-- Paper: Complete Example A.2.2.6, p. 461. Every positive q-integer acts injectively at every
positive precision. -/
theorem regular_qInt (n m : ℕ) : IsSMulRegular (Smod m) (qInt (n + 1)) := by
  let I := hIdeal S ^ (m + 1)
  let F : Smod m →ₗ[S] Smod m := qInt (n + 1) • LinearMap.id
  show Function.Injective F
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hI : hIdeal S ^ (m + 1) = Ideal.span {h ^ (m + 1)} := by
    rw [hIdeal, Algebra.algebraMap_self, RingHom.id_apply, Ideal.span_singleton_pow]
  have hx' : qInt (n + 1) • Ideal.Quotient.mk I f = 0 := hx
  have hmul : Ideal.Quotient.mk (hIdeal S ^ (m + 1)) (qInt (n + 1) * f) = 0 := by
    simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul] using hx'
  rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton] at hmul ⊢
  exact h_pow_dvd_of_qInt_mul n (m + 1) f hmul

section

private theorem diagonal_coeff (m : ℕ) (D : Polynomial (Smod m) →ₗ[Smod m] Polynomial (Smod m))
    (hC : ∀ b, D (Polynomial.C b) = 0)
    (hD : ∀ n b, D (Polynomial.monomial (n + 1) b) =
      Polynomial.monomial n (Ideal.Quotient.mk _ (qInt (n + 1)) * b))
    (p : Polynomial (Smod m)) (n : ℕ) :
    (D p).coeff n = Ideal.Quotient.mk _ (qInt (n + 1)) * p.coeff (n + 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial k b =>
    cases k with
    | zero => simp only [Polynomial.monomial_zero_left, hC, Polynomial.coeff_zero,
        Polynomial.coeff_C_succ, mul_zero]
    | succ k =>
      simp only [hD, Polynomial.coeff_monomial_apply, Nat.succ.injEq]
      by_cases he : k = n
      · subst k
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right he, ite_eq_right he, mul_zero]

private theorem diagonal_eq_C_of_zero (m : ℕ)
    (D : Polynomial (Smod m) →ₗ[Smod m] Polynomial (Smod m))
    (hC : ∀ b, D (Polynomial.C b) = 0)
    (hD : ∀ n b, D (Polynomial.monomial (n + 1) b) =
      Polynomial.monomial n (Ideal.Quotient.mk _ (qInt (n + 1)) * b))
    (p : Polynomial (Smod m)) (hp : D p = 0) :
    p = Polynomial.C (p.coeff 0) := by
  ext n
  cases n with
  | zero => rw [Polynomial.coeff_C_zero]
  | succ n =>
    have he := diagonal_coeff m D hC hD p n
    rw [hp, Polynomial.coeff_zero] at he
    rw [Polynomial.coeff_C_succ]
    apply regular_qInt n m
    exact he.symm.trans (smul_zero _).symm

private def diagonalKernelEquiv (m : ℕ)
    (D : Polynomial (Smod m) →ₗ[Smod m] Polynomial (Smod m))
    (hC : ∀ b, D (Polynomial.C b) = 0)
    (hD : ∀ n b, D (Polynomial.monomial (n + 1) b) =
      Polynomial.monomial n (Ideal.Quotient.mk _ (qInt (n + 1)) * b)) :
    LinearMap.ker D ≃ₗ[Smod m] Smod m where
  toFun x := x.val.coeff 0
  invFun b := ⟨Polynomial.C b, hC b⟩
  left_inv p := Subtype.ext (diagonal_eq_C_of_zero m D hC hD p.val p.property).symm
  right_inv b := Polynomial.coeff_C_zero (a := b)
  map_add' x y := Polynomial.coeff_add x.val y.val 0
  map_smul' a x := AddMonoidAlgebra.coeff_smul_apply a x.val 0

private def homologyZeroIsoKernel {R : Type*} [CommRing R]
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat R) c) {i j k : ι}
    (hi : c.prev j = i) (hk : c.next j = k) (hz : K.d i j = 0)
    {U V : ModuleCat R} (e₂ : K.X j ≅ U) (e₃ : K.X k ≅ V)
    (d : U ⟶ V) (hd : K.d j k ≫ e₃.hom = e₂.hom ≫ d) :
    K.homology j ≅ ModuleCat.of R (LinearMap.ker d.hom) :=
  (K.isoHomologyπ i j hi hz).symm ≪≫ (limit.isoLimitCone ⟨_, K.cyclesIsKernel j k hk⟩).symm ≪≫
    kernel.mapIso _ _ e₂ e₃ hd ≪≫ ModuleCat.kernelIsoKer d

end

/-- Paper: Complete Example A.2.2.6, p. 461. The constants are precisely H⁰ at each precision. -/
theorem finite_H0 (g : Chart S P 1) (_hg : g.map = AlgHom.id S P) (m : ℕ) :
    let K := g.complex.extend ComplexShape.embeddingUpNat
    Nonempty (((Derived.stage K m).homology 0) ≃ₗ[S] Smod m) := by
  let T := Smod m
  let K := g.complex.extend ComplexShape.embeddingUpNat
  let π := Ideal.Quotient.mk (hIdeal S ^ (m + 1))
  let R := ModuleCat.restrictScalars π
  obtain ⟨D, hC, hD, ⟨e⟩⟩ := finite_complex g _hg m
  obtain ⟨s⟩ := Derived.stage_iso_derivedTensor K m
  let δ := ModuleCat.ofHom D
  let rel : (ComplexShape.up ℤ).Rel 0 1 := rfl
  let L := HomologicalComplex.double δ rel
  have h01 : (0 : ℤ) ≠ 1 := by decide
  let e₂ : L.X 0 ≅ ModuleCat.of T (Polynomial T) := HomologicalComplex.doubleXIso₀ δ rel
  let e₃ : L.X 1 ≅ ModuleCat.of T (Polynomial T) := HomologicalComplex.doubleXIso₁ δ rel h01
  have hL : L.d (-1) 0 = 0 := HomologicalComplex.double_d_eq_zero₀ _ _ _ _ (by decide)
  have hd : L.d 0 1 ≫ e₃.hom = e₂.hom ≫ δ := by
    have he : L.d 0 1 = e₂.hom ≫ δ ≫ e₃.inv := HomologicalComplex.double_d _ _ h01
    rw [he, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let he := homologyZeroIsoKernel L (i := -1) (j := 0) (k := 1)
    ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl))
    ((ComplexShape.up ℤ).next_eq' rel) hL e₂ e₃ δ hd ≪≫ (diagonalKernelEquiv m D hC hD).toModuleIso
  let a := (DerivedCategory.homologyFunctorFactors (ModuleCat S) 0).app (Derived.stage K m)
  let b := (DerivedCategory.homologyFunctor (ModuleCat S) 0).mapIso
    (s ≪≫ R.mapDerivedCategory.mapIso e)
  let c := (R.mapDerivedCategoryHomologyIso 0).app (DerivedCategory.Q.obj L)
  let d := R.mapIso ((DerivedCategory.homologyFunctorFactors (ModuleCat T) 0).app L ≪≫ he)
  exact ⟨(a.symm ≪≫ b ≪≫ c ≪≫ d).toLinearEquiv⟩

/-- Paper: Complete Example A.2.2.6, p. 461. The coefficient of weight n+1 is reduced
by the quotient map as the precision decreases from h^(m+2) to h^(m+1). -/
theorem weightIdeal_le (m n : ℕ) : weightIdeal (m + 1) n ≤ weightIdeal m n :=
  sup_le_sup (Ideal.pow_le_pow_right (Nat.le_succ (m + 1))) le_rfl

/-- Paper: Complete Example A.2.2.6, p. 461. The tower has a direct sum over positive weights
at each precision, with componentwise quotient maps as transitions. -/
@[expose] def weightTower : ℕᵒᵖ ⥤ ModuleCat S :=
  Functor.ofOpSequence (X := fun m ↦ ModuleCat.of S (weights m))
    (fun m ↦ ModuleCat.ofHom (DirectSum.lmap fun n ↦
      (Ideal.Quotient.factorₐ S (weightIdeal_le m n)).toLinearMap))

section

local notation "H" => AdicCompletion (hIdeal P) P
local notation "I(" m ")" => hIdeal S ^ (m + 1)
local notation "π(" m ")" => Ideal.Quotient.mk (I(m))

private def weightCoeff (m n : ℕ) : Smod m →ₐ[S] (S ⧸ weightIdeal m n) :=
  Ideal.Quotient.factorₐ S le_sup_left

private def weightProjection (m : ℕ) : Polynomial (Smod m) →ₗ[S] weights m :=
  (DirectSum.lmap fun n ↦ (weightCoeff m n).toLinearMap).comp
    (((Polynomial.basisMonomials (Smod m)).repr ≪≫ₗ
      finsuppLEquivDirectSum (Smod m) (Smod m) ℕ).restrictScalars S).toLinearMap

private theorem weightProjection_apply (m : ℕ) (p : Polynomial (Smod m)) (n : ℕ) :
    weightProjection m p n = weightCoeff m n (p.coeff n) := by
  rw [weightProjection, LinearMap.comp_apply, DirectSum.lmap_apply]
  rfl

private theorem weightProjection_surjective (m : ℕ) : Function.Surjective (weightProjection m) :=
  ((DirectSum.lmap_surjective (fun n ↦ (weightCoeff m n).toLinearMap)).mpr
    (fun n ↦ Ideal.Quotient.factor_surjective
      (show I(m) ≤ weightIdeal m n from le_sup_left))).comp (LinearEquiv.surjective _)

private theorem weightCoeff_eq_zero_iff (m n : ℕ) (x : Smod m) :
    weightCoeff m n x = 0 ↔ ∃ b : Smod m, x = π(m) (qInt (n + 1)) * b := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hval : weightCoeff m n (π(m) x) = Ideal.Quotient.mk (weightIdeal m n) x := rfl
  rw [hval, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hx
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
    refine ⟨π(m) b, ?_⟩
    rw [← huv, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add, map_mul]
  · rintro ⟨b, hb⟩
    have hq : weightCoeff m n (π(m) (qInt (n + 1))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        ((show Ideal.span {qInt (n + 1)} ≤ weightIdeal m n from le_sup_right)
          (Ideal.subset_span (Set.mem_singleton _)))
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hval, hb, map_mul, hq, zero_mul]

private theorem weightProjection_eq_zero_iff (m : ℕ) (p : Polynomial (Smod m)) :
    weightProjection m p = 0 ↔ ∃ q, finiteDifferential m q = p := by
  have hD0 (b : Smod m) : finiteDifferential m (Polynomial.C b) = 0 := by
    rw [← Polynomial.monomial_zero_left, finiteDifferential_monomial]
  have hcoef := diagonal_coeff m (finiteDifferential m) hD0
    (fun n b ↦ finiteDifferential_monomial m (n + 1) b)
  constructor
  · intro hp
    have h : ∀ n, ∃ b : Smod m, p.coeff n = π(m) (qInt (n + 1)) * b := by
      intro n
      apply (weightCoeff_eq_zero_iff m n _).mp
      rw [← weightProjection_apply, hp, DirectSum.zero_apply]
    choose b hb using h
    refine ⟨∑ n ∈ p.support, Polynomial.monomial (n + 1) (b n), ?_⟩
    rw [map_sum]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    show (∑ j ∈ p.support, finiteDifferential m (Polynomial.monomial (j + 1) (b j))).coeff n =
      p.coeff n
    simp only [finiteDifferential_monomial, ← hb, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single n]
    · exact Polynomial.coeff_monomial_same _ _
    · intro j _ hj
      exact Polynomial.coeff_monomial_of_ne (p.coeff j) (Ne.symm hj)
    · intro hn
      rw [Polynomial.notMem_support_iff.mp hn, map_zero]
      rfl
  · rintro ⟨q, rfl⟩
    apply DFinsupp.ext
    intro n
    rw [DirectSum.zero_apply, weightProjection_apply, hcoef]
    exact (weightCoeff_eq_zero_iff m n _).mpr ⟨_, rfl⟩

private def weightReduction (m : ℕ) : H →ₗ[S] weights m :=
  (weightProjection m).comp (lineEval m).toLinearMap

private theorem weightReduction_surjective (m : ℕ) : Function.Surjective (weightReduction m) :=
  (weightProjection_surjective m).comp (lineEval_surjective m)

private theorem weightReduction_eq_zero_iff (g : Chart S P 1) (hg : g.map = AlgHom.id S P)
    (m : ℕ) (z : H) :
    weightReduction m z = 0 ↔ ∃ v w : H, z = h ^ (m + 1) • v + g.jackson 0 w := by
  have he : weightReduction m z = weightProjection m (lineEval m z) := rfl
  rw [he, weightProjection_eq_zero_iff]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨w, rfl⟩ := lineEval_surjective m q
    have hh : lineEval m (z - g.jackson 0 w) = 0 := by
      rw [map_sub, lineEval_jackson g hg, hq, sub_self]
    obtain ⟨v, hv⟩ := (lineEval_ker m _).mp hh
    exact ⟨v, w, eq_add_of_sub_eq hv⟩
  · rintro ⟨v, w, rfl⟩
    have hv := (lineEval_ker m (h ^ (m + 1) • v)).mpr ⟨v, rfl⟩
    exact ⟨lineEval m w, by rw [map_add, hv, zero_add, lineEval_jackson g hg]⟩

private theorem lineEval_of (m : ℕ) (p : P) :
    lineEval m (AdicCompletion.of (hIdeal P) P p) =
      Polynomial.mapAlgHom (Ideal.Quotient.mkₐ S (I(m))) (MvPolynomial.uniqueAlgEquiv S (Fin 1) p) := by
  have hm : (lineEval m).comp (IsScalarTower.toAlgHom S P H) =
      (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ S (I(m)))).comp
        (MvPolynomial.uniqueAlgEquiv S (Fin 1)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    have hX : (MvPolynomial.uniqueAlgEquiv S (Fin 1)).toAlgHom (MvPolynomial.X 0) = Polynomial.X :=
      MvPolynomial.eval₂_X _ _ _
    rw [hX, Polynomial.coe_mapAlgHom, Polynomial.map_X]
    exact lineEval_coord (Chart.polynomialChart 1) rfl m
  exact DFunLike.congr_fun hm p

private def polynomialStep (m : ℕ) : Polynomial (Smod (m + 1)) →ₐ[S] Polynomial (Smod m) :=
  Polynomial.mapAlgHom (Ideal.Quotient.factorₐ S (Ideal.pow_le_pow_right (Nat.le_succ (m + 1))))

private theorem lineEval_step (m : ℕ) (z : H) :
    polynomialStep m (lineEval (m + 1) z) = lineEval m z := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal P) (m + 2) z)
  have he₁ : AdicCompletion.evalₐ (hIdeal P) (m + 2) (AdicCompletion.of _ _ p) =
      AdicCompletion.evalₐ (hIdeal P) (m + 2) z := (AdicCompletion.evalₐ_of _ _ _).trans hp
  have he₀ : AdicCompletion.evalₐ (hIdeal P) (m + 1) (AdicCompletion.of _ _ p) =
      AdicCompletion.evalₐ (hIdeal P) (m + 1) z := by
    rw [← AdicCompletion.factor_evalₐTC (I := hIdeal P) (Nat.le_succ (m + 1)) z,
      ← AdicCompletion.factor_evalₐTC (I := hIdeal P) (Nat.le_succ (m + 1)) (AdicCompletion.of _ _ p), he₁]
  have hr₁ : lineEval (m + 1) z = lineEval (m + 1) (AdicCompletion.of _ _ p) :=
    congrArg (polynomialTrunc (m + 1)) he₁.symm
  have hr₀ : lineEval m z = lineEval m (AdicCompletion.of _ _ p) :=
    congrArg (polynomialTrunc m) he₀.symm
  rw [hr₁, hr₀, lineEval_of, lineEval_of]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  show (polynomialStep m (Polynomial.mapAlgHom _ (MvPolynomial.uniqueAlgEquiv S (Fin 1) p))).coeff n =
    (Polynomial.mapAlgHom _ (MvPolynomial.uniqueAlgEquiv S (Fin 1) p)).coeff n
  rw [polynomialStep, Polynomial.coeff_mapAlgHom_apply, Polynomial.coeff_mapAlgHom_apply,
    Polynomial.coeff_mapAlgHom_apply]
  rfl

private theorem weightReduction_step (m : ℕ) (z : H) :
    weightTower.map (homOfLE (Nat.le_succ m)).op (weightReduction (m + 1) z) =
      weightReduction m z := by
  have hstep : weightTower.map (homOfLE (Nat.le_succ m)).op =
      ModuleCat.ofHom (DirectSum.lmap fun n ↦
        (Ideal.Quotient.factorₐ S (weightIdeal_le m n)).toLinearMap) :=
    Functor.ofOpSequence_map_homOfLE_succ _ _
  rw [hstep]
  apply DFinsupp.ext
  intro n
  show DirectSum.lmap (fun i ↦ (Ideal.Quotient.factorₐ S (weightIdeal_le m i)).toLinearMap)
      (weightProjection (m + 1) (lineEval (m + 1) z)) n =
    weightProjection m (lineEval m z) n
  rw [DirectSum.lmap_apply, weightProjection_apply, weightProjection_apply, ← lineEval_step m z,
    polynomialStep, Polynomial.coeff_mapAlgHom_apply]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((lineEval (m + 1) z).coeff n)
  rw [← ha]
  rfl

end

section

local notation "H" => AdicCompletion (hIdeal P) P
local notation "K(" g ")" => HomologicalComplex.extend (Chart.complex g) ComplexShape.embeddingUpNat
local notation "μ(" g "," m ")" => (h ^ (m + 1) • 𝟙 (K(g)))
local notation "L(" g "," m ")" => mappingCone (μ(g,m))

private theorem lineStageTwoZero (g : Chart S P 1) (m : ℕ) : IsZero ((L(g,m)).X 2) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply mappingCone.ext_from (μ(g,m)) 3 2 rfl
  · exact (lineTerm_isZero g 3 (by decide) (by decide)).eq_of_src _ _
  · exact (lineTerm_isZero g 2 (by decide) (by decide)).eq_of_src _ _

private def lineStageTerm (g : Chart S P 1) (m : ℕ) : (K(g)).X 1 ≅ (L(g,m)).X 1 where
  hom := (mappingCone.inr (μ(g,m))).f 1
  inv := (mappingCone.snd (μ(g,m))).v 1 1 (add_zero _)
  hom_inv_id := mappingCone.inr_f_snd_v _ _
  inv_hom_id := by
    have he := mappingCone.id_X (μ(g,m)) 1 2 rfl
    rw [(lineTerm_isZero g 2 (by decide) (by decide)).eq_of_tgt
      ((mappingCone.fst (μ(g,m))).val.v 1 2 rfl) 0, zero_comp, zero_add] at he
    exact he

private def lineStageReduction (g : Chart S P 1) (m : ℕ) :
    (L(g,m)).X 1 ⟶ ModuleCat.of S (weights m) :=
  (lineStageTerm g m).inv ≫ (lineTerm₁ g).hom ≫ ModuleCat.ofHom (weightReduction m)

private theorem lineStage_d_inl (g : Chart S P 1) (m : ℕ) :
    (mappingCone.inl (μ(g,m))).v 1 0 (by decide) ≫ (L(g,m)).d 0 1 =
      h ^ (m + 1) • (lineStageTerm g m).hom := by
  have he := mappingCone.inl_v_d (μ(g,m)) 1 0 2 (by decide) (by decide)
  rw [(lineTerm_isZero g 2 (by decide) (by decide)).eq_of_tgt ((K(g)).d 1 2) 0,
    zero_comp, sub_zero] at he
  simpa only [lineStageTerm, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
    CategoryTheory.Linear.smul_comp, Category.id_comp] using he

private theorem lineStage_d_inr (g : Chart S P 1) (m : ℕ) :
    (mappingCone.inr (μ(g,m))).f 0 ≫ (L(g,m)).d 0 1 =
      (K(g)).d 0 1 ≫ (lineStageTerm g m).hom :=
  mappingCone.inr_f_d _ _ _

private theorem lineStageReduction_comp (g : Chart S P 1) (hg : g.map = AlgHom.id S P) (m : ℕ) :
    (L(g,m)).d 0 1 ≫ lineStageReduction g m = 0 := by
  apply mappingCone.ext_from (μ(g,m)) 1 0 rfl
  · rw [← Category.assoc, lineStage_d_inl, lineStageReduction, CategoryTheory.Linear.smul_comp,
      Iso.hom_inv_id_assoc, comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    show h ^ (m + 1) • weightReduction m ((lineTerm₁ g).hom x) = 0
    rw [← (weightReduction m).map_smul]
    exact (weightReduction_eq_zero_iff g hg m _).mpr ⟨(lineTerm₁ g).hom x, 0,
      by rw [map_zero, add_zero]⟩
  · rw [← Category.assoc, lineStage_d_inr, lineStageReduction, Category.assoc,
      Iso.hom_inv_id_assoc, ← Category.assoc, lineTerm_d, Category.assoc, comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    show weightReduction m (g.jackson 0 ((lineTerm₀ g).hom x)) = 0
    exact (weightReduction_eq_zero_iff g hg m _).mpr ⟨0, (lineTerm₀ g).hom x,
      by rw [smul_zero, zero_add]⟩

private theorem lineStageShortComplex_exact (g : Chart S P 1) (hg : g.map = AlgHom.id S P) (m : ℕ) :
    (ShortComplex.mk ((L(g,m)).d 0 1) (lineStageReduction g m)
      (lineStageReduction_comp g hg m)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro z hz
  let e := (lineStageTerm g m).symm ≪≫ lineTerm₁ g
  obtain ⟨v, w, he⟩ := (weightReduction_eq_zero_iff g hg m (e.hom z)).mp hz
  let i := (mappingCone.inl (μ(g,m))).v 1 0 (by decide)
  let j := (mappingCone.inr (μ(g,m))).f 0
  let d := (L(g,m)).d 0 1
  refine ⟨i ((lineTerm₁ g).inv v) + j ((lineTerm₀ g).inv w), ?_⟩
  have hi : i ≫ d ≫ e.hom = h ^ (m + 1) • (lineTerm₁ g).hom := by
    rw [← Category.assoc, lineStage_d_inl, CategoryTheory.Linear.smul_comp]
    simp only [e, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  have hj : j ≫ d ≫ e.hom = (lineTerm₀ g).hom ≫ ModuleCat.ofHom (g.jackson 0) := by
    rw [← Category.assoc, lineStage_d_inr, Category.assoc]
    simpa only [e, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc] using lineTerm_d g
  have hi' : e.hom (d (i ((lineTerm₁ g).inv v))) = h ^ (m + 1) • v := by
    calc
      _ = (h ^ (m + 1) • (lineTerm₁ g).hom) ((lineTerm₁ g).inv v) :=
        congr($(hi) ((lineTerm₁ g).inv v))
      _ = _ := congrArg ((h ^ (m + 1)) • ·) ((lineTerm₁ g).inv_hom_id_apply v)
  have hj' : e.hom (d (j ((lineTerm₀ g).inv w))) = g.jackson 0 w := by
    calc
      _ = ((lineTerm₀ g).hom ≫ ModuleCat.ofHom (g.jackson 0)) ((lineTerm₀ g).inv w) :=
        congr($(hj) ((lineTerm₀ g).inv w))
      _ = _ := congrArg (g.jackson 0) ((lineTerm₀ g).inv_hom_id_apply w)
  apply e.toLinearEquiv.injective
  show e.hom (d (i ((lineTerm₁ g).inv v) + j ((lineTerm₀ g).inv w))) = e.hom z
  rw [map_add, map_add, hi', hj', he]

private def lineStageHomologyToOpcycles (g : Chart S P 1) (m : ℕ) :
    (L(g,m)).homology 1 ≅ (L(g,m)).opcycles 1 :=
  (L(g,m)).isoHomologyι 1 2
    ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 1 2 from rfl))
    ((lineStageTwoZero g m).eq_of_tgt _ _)

private def lineStageOpcyclesIso (g : Chart S P 1) (hg : g.map = AlgHom.id S P) (m : ℕ) :
    (L(g,m)).opcycles (1 : ℤ) ≅ weightTower.obj ⟨m⟩ := by
  let L := L(g,m)
  let R := lineStageReduction g m
  have hR : Function.Surjective R := (weightReduction_surjective m).comp
    (((lineStageTerm g m).symm ≪≫ lineTerm₁ g).toLinearEquiv.surjective)
  have : Epi (lineStageReduction g m) := (ModuleCat.epi_iff_surjective R).mpr hR
  have hprev : (ComplexShape.up ℤ).prev 1 = 0 :=
    (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
  exact (L.opcyclesIsCokernel 0 1 hprev).coconePointUniqueUpToIso
    (lineStageShortComplex_exact g hg m).gIsCokernel

@[reassoc]
private theorem lineStageOpcyclesIso_hom (g : Chart S P 1) (hg : g.map = AlgHom.id S P) (m : ℕ) :
    (L(g,m)).pOpcycles 1 ≫ (lineStageOpcyclesIso g hg m).hom = lineStageReduction g m := by
  rw [lineStageOpcyclesIso]
  have hprev : (ComplexShape.up ℤ).prev 1 = 0 :=
    (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
  have : Epi (lineStageReduction g m) := (ModuleCat.epi_iff_surjective _).mpr
    ((weightReduction_surjective m).comp (((lineStageTerm g m).symm ≪≫
      lineTerm₁ g).toLinearEquiv.surjective))
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    ((L(g,m)).opcyclesIsCokernel 0 1 hprev) (lineStageShortComplex_exact g hg m).gIsCokernel
    WalkingParallelPair.one

private def lineStageStep (g : Chart S P 1) (m : ℕ) : L(g,m + 1) ⟶ L(g,m) :=
  Derived.step (K(g)) m

private theorem lineStageReduction_step (g : Chart S P 1) (m : ℕ) :
    (lineStageStep g m).f 1 ≫ lineStageReduction g m =
      lineStageReduction g (m + 1) ≫ weightTower.map (homOfLE (Nat.le_succ m)).op := by
  let τ : ModuleCat.of S (weights (m + 1)) ⟶ ModuleCat.of S (weights m) :=
    weightTower.map (homOfLE (Nat.le_succ m)).op
  show (lineStageStep g m).f 1 ≫ lineStageReduction g m = lineStageReduction g (m + 1) ≫ τ
  have hmap : mappingCone.inr (μ(g,m + 1)) ≫ lineStageStep g m =
      mappingCone.inr (μ(g,m)) := by
    simp only [lineStageStep, Derived.step, mappingCone.map, Category.id_comp]
    exact mappingCone.inr_desc _ _ _ _
  have hmap₁ : (lineStageTerm g (m + 1)).hom ≫ (lineStageStep g m).f 1 =
      (lineStageTerm g m).hom :=
    congr($(hmap).f 1)
  rw [← cancel_epi (lineStageTerm g (m + 1)).hom, ← Category.assoc, hmap₁,
    lineStageReduction, lineStageReduction, Iso.hom_inv_id_assoc, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ (weightReduction_step m ((lineTerm₁ g).hom x)).symm)

end

/-- Paper: Complete Example A.2.2.6, p. 461. H¹ at finite precision identifies with the
direct sum of S/(h^(m+1),[n+1]q), compatibly with all transitions. -/
theorem finite_H1 (g : Chart S P 1) (_hg : g.map = AlgHom.id S P) :
    let K := g.complex.extend ComplexShape.embeddingUpNat
    ∃ e : ∀ m, (Derived.stage K m).homology (1 : ℤ) ≅ weightTower.obj ⟨m⟩, ∀ m,
      HomologicalComplex.homologyMap (Derived.step K m) 1 ≫ (e m).hom =
        (e (m + 1)).hom ≫ weightTower.map (homOfLE (Nat.le_succ m)).op := by
  refine ⟨fun m ↦ lineStageHomologyToOpcycles g m ≪≫ lineStageOpcyclesIso g _hg m, fun m ↦ ?_⟩
  show HomologicalComplex.homologyMap (lineStageStep g m) 1 ≫
    (lineStageHomologyToOpcycles g m ≪≫ lineStageOpcyclesIso g _hg m).hom =
      (lineStageHomologyToOpcycles g (m + 1) ≪≫ lineStageOpcyclesIso g _hg (m + 1)).hom ≫
        weightTower.map (homOfLE (Nat.le_succ m)).op
  simp only [Iso.trans_hom, ← Category.assoc]
  rw [show (lineStageHomologyToOpcycles g m).hom = (mappingCone
    (h ^ (m + 1) • 𝟙 (g.complex.extend ComplexShape.embeddingUpNat))).homologyι 1 from rfl,
    HomologicalComplex.homologyι_naturality]
  simp only [Category.assoc]
  congr 1
  rw [← cancel_epi ((mappingCone (h ^ (m + 2) • 𝟙
      (g.complex.extend ComplexShape.embeddingUpNat))).pOpcycles 1),
    HomologicalComplex.p_opcyclesMap_assoc, lineStageOpcyclesIso_hom,
    lineStageOpcyclesIso_hom_assoc]
  exact lineStageReduction_step g m

section

open Derived

variable (K : CochainComplex (ModuleCat.{u} S) ℤ)
local notation "μ(" m ")" => (h ^ (m + 1) • 𝟙 K)

/-- In degree i, a finite stage consists of a shifted and an unshifted copy of K. -/
private def stageCoords (i : ℤ) (m : ℕ) :
    (stage K m).X i ≃ₗ[S] K.X (i + 1) × K.X i := by
  let f := (mappingCone.fst μ(m)).val.v i (i + 1) rfl
  let s := (mappingCone.snd μ(m)).v i i (add_zero i)
  let l := (mappingCone.inl μ(m)).v (i + 1) i (by omega)
  let r := (mappingCone.inr μ(m)).f i
  exact
    { f.hom.prod s.hom with
      invFun := fun x ↦ l x.1 + r x.2
      left_inv := fun x ↦ congr($(mappingCone.id_X μ(m) i (i + 1) rfl) x)
      right_inv := fun (a, b) ↦ by
        apply Prod.ext
        · change f (l a + r b) = a
          rw [map_add]
          exact (congrArg₂ (· + ·) (congr($(mappingCone.inl_v_fst_v μ(m) _ _ rfl) a))
            (congr($(mappingCone.inr_f_fst_v μ(m) _ _ rfl) b))).trans (add_zero a)
        · change s (l a + r b) = b
          rw [map_add]
          exact (congrArg₂ (· + ·) (congr($(mappingCone.inl_v_snd_v μ(m) _ _ (by omega)) a))
            (congr($(mappingCone.inr_f_snd_v μ(m) i) b))).trans (zero_add b) }

private def productCoords (i : ℤ) :
    (∏ᶜ stage K).X i ≃ₗ[S] (ℕ → K.X (i + 1) × K.X i) :=
  let E := HomologicalComplex.eval (ModuleCat.{u} S) (.up ℤ) i
  ((asIso (piComparison E (stage K)) ≪≫ ModuleCat.piIsoPi _).toLinearEquiv).trans
    (LinearEquiv.piCongrRight (stageCoords K i))

private theorem productCoords_apply (i : ℤ) (x : (∏ᶜ stage K).X i) (m : ℕ) :
    productCoords K i x m = stageCoords K i m ((Pi.π (stage K) m).f i x) := by
  apply congrArg (stageCoords K i m)
  let E := HomologicalComplex.eval (ModuleCat.{u} S) (.up ℤ) i
  exact congr($(piComparison_comp_π E (stage K) m) x)

private theorem productCoords_augment (i : ℤ) (x : K.X i) (m : ℕ) :
    productCoords K i ((augment K).f i x) m = (0, x) := by
  rw [productCoords_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, augment_π]
  exact Prod.ext (congr($(mappingCone.inr_f_fst_v μ(m) i _ rfl) x))
    (congr($(mappingCone.inr_f_snd_v μ(m) i) x))

private theorem stageCoords_step (i : ℤ) (m : ℕ) (x : (stage K (m + 1)).X i) :
    stageCoords K i m ((step K m).f i x) =
      (h • (stageCoords K i (m + 1) x).1, (stageCoords K i (m + 1) x).2) :=
  Prod.ext (congr($(mappingCone.map_f_fst_v _ _ _ _ (step_square K m) i) x))
    (congr($(mappingCone.map_f_snd_v _ _ _ _ (step_square K m) i) x))

private theorem productCoords_difference (i : ℤ) (x : (∏ᶜ stage K).X i) (m : ℕ) :
    let a := productCoords K i x
    productCoords K i ((oneMinusShift K).f i x) m =
      (a m) - (h • (a (m + 1)).1, (a (m + 1)).2) := by
  dsimp only
  rw [productCoords_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, oneMinusShift_π]
  change stageCoords K i m (_ - (step K m).f i _) = _
  rw [map_sub, stageCoords_step, productCoords_apply, productCoords_apply]
  rfl

end

section

open Derived

/-- The difference map on the two sequences is surjective. Its kernel consists
of the constant sequences on the unshifted summand. -/
private theorem difference_shortExact {M N Y : ModuleCat.{u} S}
    (a : N ⟶ Y) (d : Y ⟶ Y) (w : a ≫ d = 0)
    (e : Y ≃ₗ[S] (ℕ → M × N))
    (ha : ∀ x m, e (a x) m = (0, x))
    (hd : ∀ x m, e (d x) m = e x m - (h • (e x (m + 1)).1, (e x (m + 1)).2))
    (ht : Function.Bijective (TauCeti.telescope M h)) :
    (ShortComplex.mk a d w).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro x
    constructor
    · intro hx
      have he (m : ℕ) := hd x m
      change d x = 0 at hx
      simp only [hx, map_zero, Pi.zero_apply] at he
      have hfirst : TauCeti.telescope M h (fun m ↦ (e x m).1) = 0 :=
        funext fun m ↦ (TauCeti.telescope_apply h _ m).trans (congrArg Prod.fst (he m)).symm
      have hzero := ht.1 (hfirst.trans (map_zero (TauCeti.telescope M h)).symm)
      have hconst (m : ℕ) : (e x m).2 = (e x 0).2 := by
        induction m with
        | zero => rfl
        | succ m ih => exact (sub_eq_zero.mp (congrArg Prod.snd (he m)).symm).symm.trans ih
      refine ⟨(e x 0).2, e.injective (funext fun m ↦ ?_)⟩
      exact (ha _ m).trans (Prod.ext (congrFun hzero m).symm (hconst m).symm)
    · rintro ⟨y, rfl⟩
      exact congr($(w) y)
  · intro x y hxy
    exact congrArg Prod.snd ((ha x 0).symm.trans
      ((congrArg (fun z ↦ e z 0) hxy).trans (ha y 0)))
  · intro y
    obtain ⟨p, hp⟩ := ht.2 (fun m ↦ (e y m).1)
    obtain ⟨q, hq⟩ := Stacks.InverseSystem.surjective_pi_sub_shift
      (M := fun _ ↦ N) (fun _ ↦ id) (fun _ ↦ Function.surjective_id) (fun m ↦ (e y m).2)
    refine ⟨e.symm (fun m ↦ (p m, q m)), e.injective (funext fun m ↦ ?_)⟩
    rw [hd, e.apply_symm_apply]
    exact Prod.ext ((TauCeti.telescope_apply h p m).symm.trans (congrFun hp m)) (congrFun hq m)

private theorem complete_of_telescope (K : CochainComplex (ModuleCat.{u} S) ℤ)
    (ht : ∀ i, Function.Bijective (TauCeti.telescope (K.X i) h)) :
    Complete K := by
  let seq := ShortComplex.mk (augment K) (oneMinusShift K) (augment_comp K)
  have hs : seq.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    exact difference_shortExact _ _ _ (productCoords K i)
      (productCoords_augment K i) (productCoords_difference K i) (ht _)
  have hmap : completionMap K = mappingCocone.liftShortComplex seq := rfl
  rw [Complete, hmap, DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact mappingCocone.quasiIso_lift_of_shortExact («S» := seq) hs

end

/-- Paper: Complete Example A.2.2.6, p. 461. The Jackson complex of the line is the
derived inverse limit of its finite-precision complexes via the canonical map. -/
theorem complete (g : Chart S P 1) (_hg : g.map = AlgHom.id S P) :
    Derived.Complete (g.complex.extend ComplexShape.embeddingUpNat) := by
  let K := g.complex.extend ComplexShape.embeddingUpNat
  let I := Ideal.span {h}
  let H := AdicCompletion (hIdeal P) P
  have hm : I.map (algebraMap S P) = hIdeal P := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hc : IsAdicComplete I H := by
    apply (IsAdicComplete.map_algebraMap_iff («S» := P) I H).mp
    rw [hm]
    exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have hH := TauCeti.IsDerivedComplete.of_isAdicComplete (I := I) (M := H)
  have hh : h ∈ I := Ideal.subset_span (Set.mem_singleton _)
  apply complete_of_telescope K
  intro i
  by_cases h₀ : i = 0
  · subst i
    exact (hH.of_linearEquiv (lineTerm₀ g).symm.toLinearEquiv).bijective hh
  by_cases h₁ : i = 1
  · subst i
    exact (hH.of_linearEquiv (lineTerm₁ g).symm.toLinearEquiv).bijective hh
  have : Subsingleton (K.X i) :=
    ModuleCat.isZero_iff_subsingleton.mp (lineTerm_isZero g i h₀ h₁)
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩

section

local notation "H" => AdicCompletion (hIdeal P) P
local notation "Hbase" => AdicCompletion (hIdeal S) S

private def lineConst : P →ₐ[S] S := MvPolynomial.aeval (fun _ ↦ 0)

private def lineIncludeCompletion : Hbase →ₐ[S] H := Chart.completeAlgebraMap (Algebra.ofId S P)

private def lineConstCompletion : H →ₐ[S] Hbase := Chart.completeAlgebraMap lineConst

private theorem lineInclude_leftInverse :
    Function.LeftInverse lineConstCompletion lineIncludeCompletion := by
  intro z
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal S) n z)
  have hi := Chart.completeAlgebraMap_eval_mk (Algebra.ofId S P) n z p hp.symm
  have hc := Chart.completeAlgebraMap_eval_mk lineConst n (lineIncludeCompletion z) _ hi
  refine hc.trans ?_
  rw [show lineConst ((Algebra.ofId S P) p) = p from
    (lineConst.commutes p).trans (Algebra.algebraMap_self_apply p), hp]

private theorem lineEval_include (m : ℕ) (z : Hbase) :
    lineEval m (lineIncludeCompletion z) =
      Polynomial.C (AdicCompletion.evalₐ (hIdeal S) (m + 1) z) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal S) (m + 1) z)
  have he := Chart.completeAlgebraMap_eval_mk (Algebra.ofId S P) (m + 1) z p hp.symm
  have he' : AdicCompletion.evalₐ (hIdeal P) (m + 1) (lineIncludeCompletion z) =
      algebraMap S (P ⧸ hIdeal P ^ (m + 1)) p := he
  have hcomm : (polynomialTrunc m).toAlgHom (algebraMap S (P ⧸ hIdeal P ^ (m + 1)) p) =
      Polynomial.C (Ideal.Quotient.mk (hIdeal S ^ (m + 1)) p) :=
    (polynomialTrunc m).commutes p
  simp only [lineEval, AlgHom.comp_apply, AlgHom.restrictScalars_apply, he', hcomm, hp]

private theorem lineEval_const (m : ℕ) (z : H) :
    AdicCompletion.evalₐ (hIdeal S) (m + 1) (lineConstCompletion z) = (lineEval m z).coeff 0 := by
  let I := hIdeal S ^ (m + 1)
  let J := hIdeal P ^ (m + 1)
  let e := polynomialTrunc m
  have hcomp : (Ideal.Quotient.mkₐ S I).comp lineConst =
      ((Polynomial.aeval (0 : Smod m)).restrictScalars S).comp
        (e.toAlgHom.comp (Ideal.Quotient.mkₐ S J)) := by
    apply MvPolynomial.algHom_ext
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have heX : e.toAlgHom (Ideal.Quotient.mk J (MvPolynomial.X 0)) = Polynomial.X := by
      have heval : AdicCompletion.evalₐ (hIdeal P) (m + 1) ((Chart.polynomialChart 1).coord 0) =
          Ideal.Quotient.mk J (MvPolynomial.X 0) := AdicCompletion.evalₐ_of _ _ _
      have hh := lineEval_coord (Chart.polynomialChart 1) rfl m
      simpa only [e, lineEval, AlgHom.comp_apply, AlgHom.restrictScalars_apply, heval] using hh
    simp only [AlgHom.comp_apply, lineConst, MvPolynomial.aeval_X, map_zero, AlgHom.restrictScalars_apply]
    have harg : e.toAlgHom ((Ideal.Quotient.mkₐ S J) (MvPolynomial.X 0)) = Polynomial.X := heX
    rw [harg, Polynomial.aeval_X]
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal P) (m + 1) z)
  have hc := Chart.completeAlgebraMap_eval_mk lineConst (m + 1) z p hp.symm
  have hleft : AdicCompletion.evalₐ (hIdeal S) (m + 1) (lineConstCompletion z) =
      ((Ideal.Quotient.mkₐ S I).comp lineConst) p := hc
  rw [hleft, hcomp, Polynomial.coeff_zero_eq_aeval_zero]
  have hr : e ((Ideal.Quotient.mkₐ S J) p) = lineEval m z := congrArg e hp
  exact congrArg (Polynomial.aeval (0 : Smod m)) hr

private theorem lineEval_ext {x y : H} (he : ∀ m, lineEval m x = lineEval m y) : x = y := by
  apply AdicCompletion.ext_evalₐ
  intro n
  have h : AdicCompletion.evalₐ (hIdeal P) (n + 1) x =
      AdicCompletion.evalₐ (hIdeal P) (n + 1) y := (polynomialTrunc n).injective (he n)
  rw [← AdicCompletion.factor_evalₐTC (I := hIdeal P) (Nat.le_succ n) x,
    ← AdicCompletion.factor_evalₐTC (I := hIdeal P) (Nat.le_succ n) y, h]

private theorem jackson_eq_zero_iff_constant (g : Chart S P 1) (hg : g.map = AlgHom.id S P)
    (x : H) : g.jackson 0 x = 0 ↔ lineIncludeCompletion (lineConstCompletion x) = x := by
  constructor
  · intro hx
    apply lineEval_ext
    intro m
    have hD0 (b : Smod m) : finiteDifferential m (Polynomial.C b) = 0 := by
      rw [← Polynomial.monomial_zero_left, finiteDifferential_monomial]
    have hker := diagonal_eq_C_of_zero m (finiteDifferential m) hD0
      (fun n b ↦ finiteDifferential_monomial m (n + 1) b) (lineEval m x)
      (by rw [← lineEval_jackson g hg, hx, map_zero])
    rw [lineEval_include, lineEval_const, ← hker]
  · intro hx
    apply lineEval_ext
    intro m
    rw [lineEval_jackson g hg, ← hx, lineEval_include, map_zero, ← Polynomial.monomial_zero_left,
      finiteDifferential_monomial]

private def jacksonKernelEquiv (g : Chart S P 1) (hg : g.map = AlgHom.id S P) :
    LinearMap.ker (g.jackson 0) ≃ₗ[S] Hbase where
  toFun x := lineConstCompletion x.val
  invFun t := ⟨lineIncludeCompletion t, (jackson_eq_zero_iff_constant g hg _).mpr
    (congrArg lineIncludeCompletion (lineInclude_leftInverse t))⟩
  left_inv x := Subtype.ext ((jackson_eq_zero_iff_constant g hg x.val).mp x.property)
  right_inv := lineInclude_leftInverse
  map_add' x y := map_add lineConstCompletion x.val y.val
  map_smul' a x := map_smul lineConstCompletion a x.val

end

/-- Paper: Complete Example A.2.2.6, p. 461. The completed H⁰ is the h-adic completion of S. -/
theorem H0 (g : Chart S P 1) (_hg : g.map = AlgHom.id S P) :
    Nonempty ((g.complex.homology 0) ≃ₗ[S] AdicCompletion (hIdeal S) S) := by
  have hprev : (ComplexShape.up ℕ).prev 0 = 0 :=
    (ComplexShape.up ℕ).prev_eq_self' 0 (fun n hn ↦ by
      have hn' : n + 1 = 0 := hn
      omega)
  have hnext : (ComplexShape.up ℕ).next 0 = 1 :=
    (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
  have hzero : g.complex.d 0 0 = 0 := g.complex.shape _ _ (by decide)
  exact ⟨(homologyZeroIsoKernel g.complex hprev hnext hzero (lineDegreeZero g) (lineDegreeOne g)
    (ModuleCat.ofHom (g.jackson 0)) (lineDifferential g)).toLinearEquiv.trans
    (jacksonKernelEquiv g _hg)⟩

section

local notation "H" => AdicCompletion (hIdeal P) P
local notation "I(" m ")" => hIdeal S ^ (m + 1)

private theorem lineEval_lift (p : ∀ m, Polynomial (Smod m))
    (hp : ∀ m, polynomialStep m (p (m + 1)) = p m) : ∃ z : H, ∀ m, lineEval m z = p m := by
  have hl : ∀ m, ∃ a : P, (polynomialTrunc m) (Ideal.Quotient.mk _ a) = p m := fun m ↦
    ((polynomialTrunc m).surjective.comp Ideal.Quotient.mk_surjective) (p m)
  choose a ha using hl
  let b : ℕ → P
    | 0 => 0
    | n + 1 => a n
  have hb (m : ℕ) : lineEval m (AdicCompletion.of _ _ (b (m + 1))) = p m := by
    have he : AdicCompletion.evalₐ (hIdeal P) (m + 1) (AdicCompletion.of _ _ (b (m + 1))) =
        Ideal.Quotient.mk _ (a m) := AdicCompletion.evalₐ_of _ _ _
    exact (congrArg (polynomialTrunc m) he).trans (ha m)
  let c := AdicCompletion.AdicCauchySequence.mk (hIdeal P) P b (fun n ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    cases n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact (show b 0 - b 1 ∈ (⊤ : Ideal P) from Submodule.mem_top)
    | succ n =>
      have he : lineEval n (AdicCompletion.of _ _ (b (n + 1))) =
          lineEval n (AdicCompletion.of _ _ (b (n + 2))) := by
        rw [hb, ← lineEval_step, hb, hp]
      have hmk : Ideal.Quotient.mk (hIdeal P ^ (n + 1)) (b (n + 1)) =
          Ideal.Quotient.mk (hIdeal P ^ (n + 1)) (b (n + 2)) := by
        have he' : AdicCompletion.evalₐ (hIdeal P) (n + 1) (AdicCompletion.of _ _ (b (n + 1))) =
            AdicCompletion.evalₐ (hIdeal P) (n + 1) (AdicCompletion.of _ _ (b (n + 2))) :=
          (polynomialTrunc n).injective he
        simpa only [AdicCompletion.evalₐ_of] using he'
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hmk)
  refine ⟨AdicCompletion.mk _ _ c, fun m ↦ ?_⟩
  exact (congrArg (polynomialTrunc m) (AdicCompletion.evalₐ_mk _ _ _)).trans (ha m)

private theorem polynomialStep_surjective (m : ℕ) : Function.Surjective (polynomialStep m) := by
  intro p
  obtain ⟨z, rfl⟩ := lineEval_surjective m p
  exact ⟨_, lineEval_step m z⟩

private theorem polynomialStep_differential (g : Chart S P 1) (hg : g.map = AlgHom.id S P)
    (m : ℕ) (p : Polynomial (Smod (m + 1))) :
    polynomialStep m (finiteDifferential (m + 1) p) = finiteDifferential m (polynomialStep m p) := by
  obtain ⟨z, rfl⟩ := lineEval_surjective (m + 1) p
  rw [← lineEval_jackson g hg, lineEval_step, lineEval_step, lineEval_jackson g hg]

private theorem polynomialStep_weight (m : ℕ) (p : Polynomial (Smod (m + 1))) :
    weightTower.map (homOfLE (Nat.le_succ m)).op (weightProjection (m + 1) p) =
      weightProjection m (polynomialStep m p) := by
  obtain ⟨z, rfl⟩ := lineEval_surjective (m + 1) p
  rw [lineEval_step]
  exact weightReduction_step m z

private theorem weightReduction_lift (g : Chart S P 1) (hg : g.map = AlgHom.id S P)
    (y : ∀ m : ℕ, weights m)
    (hy : ∀ m, weightTower.map (homOfLE (Nat.le_succ m)).op (y (m + 1)) = y m) :
    ∃ z : H, ∀ m, weightReduction m z = y m := by
  have hs (m : ℕ) (p : Polynomial (Smod m)) (hp : weightProjection m p = y m) :
      ∃ q : Polynomial (Smod (m + 1)),
        weightProjection (m + 1) q = y (m + 1) ∧ polynomialStep m q = p := by
    obtain ⟨r, hr⟩ := weightProjection_surjective (m + 1) (y (m + 1))
    have hz : weightProjection m (polynomialStep m r - p) = 0 := by
      rw [map_sub, ← polynomialStep_weight, hr, hp, hy, sub_self]
    obtain ⟨a, ha⟩ := (weightProjection_eq_zero_iff m _).mp hz
    obtain ⟨b, hb⟩ := polynomialStep_surjective m a
    refine ⟨r - finiteDifferential (m + 1) b, ?_, ?_⟩
    · rw [map_sub, hr, (weightProjection_eq_zero_iff (m + 1) _).mpr ⟨b, rfl⟩, sub_zero]
    · rw [map_sub, polynomialStep_differential g hg, hb, ha, sub_sub_cancel]
  let f := Nat.rec (motive := fun m ↦ {p : Polynomial (Smod m) // weightProjection m p = y m})
    ⟨(weightProjection_surjective 0 (y 0)).choose,
      (weightProjection_surjective 0 (y 0)).choose_spec⟩
    (fun m p ↦ ⟨(hs m p.val p.property).choose, (hs m p.val p.property).choose_spec.1⟩)
  obtain ⟨z, hz⟩ := lineEval_lift (fun m ↦ (f m).val) (fun m ↦
    (hs m (f m).val (f m).property).choose_spec.2)
  exact ⟨z, fun m ↦ (congrArg (weightProjection m) (hz m)).trans (f m).property⟩

private theorem lineFiniteDifferential_C (m : ℕ) (b : Smod m) :
    finiteDifferential m (Polynomial.C b) = 0 := by
  rw [← Polynomial.monomial_zero_left, finiteDifferential_monomial]

private theorem weightReduction_joint_kernel (g : Chart S P 1) (hg : g.map = AlgHom.id S P)
    (z : H) (hz : ∀ m, weightReduction m z = 0) : ∃ w : H, g.jackson 0 w = z := by
  have hl (m : ℕ) : ∃ q, finiteDifferential m q = lineEval m z ∧ q.coeff 0 = 0 := by
    obtain ⟨p, hp⟩ := (weightProjection_eq_zero_iff m (lineEval m z)).mp (hz m)
    refine ⟨p - Polynomial.C (p.coeff 0), ?_, ?_⟩
    · rw [map_sub, hp, lineFiniteDifferential_C, sub_zero]
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
  choose q hq using hl
  have hcompat (m : ℕ) : polynomialStep m (q (m + 1)) = q m := by
    let d := polynomialStep m (q (m + 1)) - q m
    have hd : finiteDifferential m d = 0 := by
      rw [map_sub, ← polynomialStep_differential g hg, (hq _).1, (hq _).1, lineEval_step, sub_self]
    have hc : d.coeff 0 = 0 := by
      simp only [d, polynomialStep, Polynomial.coeff_sub, Polynomial.coeff_mapAlgHom_apply,
        (hq _).2, map_zero, sub_zero]
    have he := diagonal_eq_C_of_zero m (finiteDifferential m) (lineFiniteDifferential_C m)
      (fun n b ↦ finiteDifferential_monomial m (n + 1) b) d hd
    rw [hc, map_zero] at he
    exact sub_eq_zero.mp he
  obtain ⟨w, hw⟩ := lineEval_lift q hcompat
  refine ⟨w, lineEval_ext fun m ↦ ?_⟩
  rw [lineEval_jackson g hg, hw, (hq _).1]

private def lineWeightLimitMap : ModuleCat.of S H ⟶ limit weightTower :=
  limit.lift _ ⟨_, NatTrans.ofOpSequence (fun m ↦ ModuleCat.ofHom (weightReduction m)) (fun m ↦ by
    show 𝟙 (ModuleCat.of S H) ≫ ModuleCat.ofHom (weightReduction m) = _
    rw [Category.id_comp]
    exact ModuleCat.hom_ext (LinearMap.ext fun z ↦ (weightReduction_step m z).symm))⟩

private theorem lineWeightLimitMap_proj (m : ℕ) :
    lineWeightLimitMap ≫ limit.π weightTower ⟨m⟩ = ModuleCat.ofHom (weightReduction m) :=
  limit.lift_π _ _

private theorem lineWeightLimitMap_surjective (g : Chart S P 1) (hg : g.map = AlgHom.id S P) :
    Function.Surjective lineWeightLimitMap := by
  intro y
  let ys (m : ℕ) := limit.π weightTower ⟨m⟩ y
  have hys (m : ℕ) :
      weightTower.map (homOfLE (Nat.le_succ m)).op (ys (m + 1)) = ys m :=
    congr($(limit.w weightTower (homOfLE (Nat.le_succ m)).op) y)
  obtain ⟨z, hz⟩ := weightReduction_lift g hg ys hys
  refine ⟨z, Concrete.limit_ext _ _ _ fun j ↦ ?_⟩
  exact (congr($(lineWeightLimitMap_proj j.unop) z)).trans (hz j.unop)

private theorem lineWeightLimitMap_ker (g : Chart S P 1) (hg : g.map = AlgHom.id S P) :
    LinearMap.ker lineWeightLimitMap.hom = LinearMap.range (g.jackson 0) := by
  ext z
  constructor
  · intro hz
    apply weightReduction_joint_kernel g hg z
    intro m
    have he : lineWeightLimitMap z = 0 := hz
    have hp := congr($(lineWeightLimitMap_proj m) z)
    rw [ModuleCat.comp_apply, he, map_zero] at hp
    exact hp.symm
  · rintro ⟨w, rfl⟩
    show lineWeightLimitMap (g.jackson 0 w) = 0
    apply Concrete.limit_ext weightTower
    intro j
    have h := congr($(lineWeightLimitMap_proj j.unop) (g.jackson 0 w))
    rw [ModuleCat.comp_apply] at h
    rw [h, map_zero]
    exact (weightReduction_eq_zero_iff g hg j.unop _).mpr ⟨0, w, by rw [smul_zero, zero_add]⟩

end

/-- Paper: Complete Example A.2.2.6, p. 461. Completed H¹ is the inverse limit of the
finite-precision direct sums. -/
theorem H1 (g : Chart S P 1) (_hg : g.map = AlgHom.id S P) :
    Nonempty (g.complex.homology 1 ≅ limit weightTower) := by
  have hprev : (ComplexShape.up ℕ).prev 1 = 0 :=
    (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
  have hnext : (ComplexShape.up ℕ).next 1 = 2 :=
    (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl)
  have hzero : IsZero (g.complex.X 2) := by
    have : IsEmpty (Fin 2 ↪o Fin 1) := ⟨fun J ↦ by
      have h := Fintype.card_le_of_injective J J.injective
      simp only [Fintype.card_fin] at h
      omega⟩
    exact ModuleCat.isZero_of_subsingleton
      (ModuleCat.of S ((Fin 2 ↪o Fin 1) → AdicCompletion (hIdeal P) P))
  let i := g.complex.isoHomologyι 1 2 hnext (hzero.eq_of_tgt _ _)
  let e := (colimit.isoColimitCocone ⟨_, g.complex.opcyclesIsCokernel 0 1 hprev⟩).symm ≪≫
    cokernel.mapIso (g.complex.d 0 1) (ModuleCat.ofHom (g.jackson 0)) (lineDegreeZero g)
      (lineDegreeOne g) (lineDifferential g) ≪≫ ModuleCat.cokernelIsoRangeQuotient _
  let f := Submodule.quotEquivOfEq _ _ (lineWeightLimitMap_ker g _hg).symm ≪≫ₗ
    lineWeightLimitMap.hom.quotKerEquivOfSurjective (lineWeightLimitMap_surjective g _hg)
  exact ⟨i ≪≫ e ≪≫ f.toModuleIso⟩

/-- Paper: Complete Example A.2.2.6, p. 461. At h=0 the weight n+1 contributes ℤ/(n+1);
q evaluates to 1 under this identification. -/
theorem special_weight (n : ℕ) :
    ∃ e : (S ⧸ weightIdeal 0 n) ≃+* ZMod (n + 1),
      ∀ f : S, e (Ideal.Quotient.mk _ f) = (f.eval 1 : ℤ) := by
  let ev := Polynomial.evalRingHom (1 : ℤ)
  let F := (Int.castRingHom (ZMod (n + 1))).comp ev
  have hsurj : Function.Surjective F := by
    intro x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    refine ⟨Polynomial.C a, ?_⟩
    simp only [F, ev, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rfl
  have hker : weightIdeal 0 n = RingHom.ker F := by
    rw [pow_one]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [← ker_evalOne]
        intro p hp
        have hp' : ev p = 0 := hp
        rw [RingHom.mem_ker, RingHom.comp_apply, hp', map_zero]
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply]
        have he : ev (qInt (n + 1)) = (n + 1 : ℕ) := evalOne_qInt _
        rw [he]
        change (((n + 1 : ℕ) : ℤ) : ZMod (n + 1)) = 0
        rw [Int.cast_natCast, ZMod.natCast_self]
    · intro p hp
      have hdiv : ((n + 1 : ℕ) : ℤ) ∣ ev p :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hp
      obtain ⟨a, ha⟩ := hdiv
      have hdiff : p - qInt (n + 1) * Polynomial.C a ∈ hIdeal S := by
        rw [← ker_evalOne, RingHom.mem_ker, map_sub, map_mul, evalOne_qInt]
        exact sub_eq_zero.mpr (ha.trans (by simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]))
      exact Submodule.mem_sup.mpr ⟨_, hdiff, _, Ideal.mem_span_singleton.mpr ⟨Polynomial.C a, rfl⟩,
        sub_add_cancel p _⟩
  refine ⟨(Ideal.quotEquivOfEq hker).trans (F.quotientKerEquivOfSurjective hsurj), fun f ↦ ?_⟩
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- Paper: Complete Example A.2.2.6, p. 461. The weight-two class survives and is killed
by two in the first stage, and lifts from the next stage of the weight tower. -/
theorem weight_two_witness : ∃ x : weightTower.obj ⟨1⟩,
    let y := weightTower.map (homOfLE (Nat.zero_le 1)).op x
    y ≠ 0 ∧ (2 : S) • y = 0 := by
  let W (m n : ℕ) := S ⧸ weightIdeal m n
  refine ⟨DirectSum.of (W 1) 1 1, ?_⟩
  have hstep : weightTower.map (homOfLE (Nat.zero_le 1)).op (DirectSum.of (W 1) 1 1) =
      DirectSum.of (W 0) 1 1 := by
    change DirectSum.lmap (fun n ↦
      (Ideal.Quotient.factorₐ S (weightIdeal_le 0 n)).toLinearMap) (DirectSum.of (W 1) 1 1) = _
    rw [DirectSum.lmap_of]
    have hm : (Ideal.Quotient.factorₐ S (weightIdeal_le 0 1)).toLinearMap (1 : W 1 1) = 1 :=
      map_one (Ideal.Quotient.factorₐ S (weightIdeal_le 0 1))
    exact congrArg (DirectSum.of (W 0) 1) hm
  dsimp only
  rw [hstep]
  obtain ⟨e, he⟩ := special_weight 1
  have hnonzero : (1 : W 0 1) ≠ 0 := fun heq ↦
    (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa only [map_one, map_zero] using congrArg e heq)
  refine ⟨?_, ?_⟩
  · intro hzero
    apply hnonzero
    exact DirectSum.of_injective (β := W 0) 1
      (hzero.trans (map_zero (DirectSum.of (W 0) 1)).symm)
  · show (2 : S) • (DirectSum.of (W 0) 1 1 : ⨁ n, W 0 n) = 0
    rw [← DirectSum.of_smul]
    suffices htwo : (2 : S) • (1 : W 0 1) = 0 by
      rw [htwo, map_zero]
    apply e.injective
    rw [map_zero]
    have hmk : (2 : S) • (1 : W 0 1) = Ideal.Quotient.mk (weightIdeal 0 1) 2 := by
      rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
    rw [hmk, he]
    norm_num
    exact ZMod.natCast_self 2

end Line
end Masullo.ADI
