module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.LocalPeriodComparison
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.PeriodCoverLimits
public import Masullo.PartI.Chapter3.Periods.ScalarComparison.FiniteCoverDescent
public import Masullo.PartI.Chapter3.Periods.Analytic.VerySmallCover
public import Mathlib.RingTheory.Smooth.StandardSmooth
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.GlobalPeriodComparison_Imports

/-!
# The algebraic period comparison and finite open descent

Complete, Theorem I.3.5.3.1, p. 102. Use a standard smooth presentation of the constant
lift. First localize the ambient polynomial algebra where the kernel has
relatively regular equations.
Then present this localization by one extra variable. The inverse
equation goes first, so the remaining equations need only be regular
in the localization. This works on every fibre, including empty opens.

The split retraction of Stacks Tag 07CH extends the comparison from these
presentations to every smooth algebra. This argument is independent of
descent. Both functors then have the same coherent finite-cover model
by exact change of coefficients on the completed crystalline resolution.
The projections, refinements and Mayer–Vietoris triangles are computed
on that resolution.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze.ToricNerve
open RingTheory.Sequence MvPolynomial
open scoped TensorProduct

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

section Inverse

variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]

private theorem regular_prepend (f : A →+* B) (hf : Function.Surjective f)
    {a : A} (hk : RingHom.ker f = Ideal.span {a}) (ha : IsSMulRegular A a)
    (xs : List A) (hr : IsWeaklyRegular B (xs.map f)) :
    IsWeaklyRegular A (a :: xs) := by
  change IsWeaklyRegular A ([a] ++ xs)
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
  refine ⟨ha, ?_⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_singleton, ← hk,
    ← isWeaklyRegular_map_algebraMap_iff (A ⧸ RingHom.ker f)]
  let e := RingHom.quotientKerEquivOfSurjective hf
  apply (regular_equiv e _).mpr
  rw [List.map_map]
  exact hr

private theorem generates_prepend (f : A →+* B) (hf : Function.Surjective f)
    {a : A} (hk : RingHom.ker f = Ideal.span {a}) (xs : List A)
    (g : B →+* D) (he : Ideal.ofList (xs.map f) = RingHom.ker g) :
    Ideal.ofList (a :: xs) = RingHom.ker (g.comp f) := by
  change _ = (RingHom.ker g).comap f
  rw [Ideal.ofList_cons, ← he, ← Ideal.map_ofList, Ideal.comap_map_of_surjective f hf,
    ← hk, sup_comm]
  rfl

private def invEq (a : A) : MvPolynomial (Fin 1) A := C a * X 0 - 1

private theorem invEq_image (a : A) :
    uniqueAlgEquiv A (Fin 1) (invEq a) = Polynomial.C a * Polynomial.X - 1 := by
  rw [invEq, map_sub, map_mul, map_one, uniqueAlgEquiv_apply, uniqueAlgEquiv_apply,
    eval₂_C, eval₂_X]

private theorem invEq_regular (a : A) :
    IsSMulRegular (MvPolynomial (Fin 1) A) (invEq a) := by
  have hreg : _root_.IsRegular (Polynomial.C a * Polynomial.X - 1) := by
    apply isRegular_iff_mem_nonZeroDivisors.mpr
    apply Polynomial.mem_nonZeroDivisors_of_coeff_mem 0
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, AddMonoidAlgebra.coeff_one_zero, zero_sub]
    exact isUnit_one.neg.mem_nonZeroDivisors
  intro x y hxy
  apply (uniqueAlgEquiv A (Fin 1)).injective
  apply hreg.left
  simpa only [smul_eq_mul, map_mul, invEq_image] using congrArg (uniqueAlgEquiv A (Fin 1)) hxy

private theorem invEq_fibre [Algebra S A] (K : Type) [CommRing K] [Algebra S K] (a : A) :
    IsSMulRegular (K ⊗[S] MvPolynomial (Fin 1) A) ((1 : K) ⊗ₜ[S] invEq a) := by
  let f := Algebra.TensorProduct.includeRight (R := S) (A := K) (B := A)
  let e := rTensorAlgEquiv (R := S) («S» := K) (N := A) (σ := Fin 1)
  have hm (x : MvPolynomial (Fin 1) A) : e ((1 : K) ⊗ₜ[S] x) = map f.toRingHom x := by
    ext d
    rw [coeff_rTensorAlgEquiv_tmul, coeff_map]
    rfl
  have he : e ((1 : K) ⊗ₜ[S] invEq a) = invEq (f a) := by
    rw [hm, invEq, map_sub, map_mul, map_C, map_X, map_one]
    rfl
  intro x y hxy
  apply e.injective
  apply invEq_regular (f a)
  simpa only [smul_eq_mul, map_mul, he] using congrArg e hxy

private theorem inverse_quotient (a : A) :
    ∃ f : MvPolynomial (Fin 1) A →ₐ[A] Localization.Away a,
      Function.Surjective f ∧ RingHom.ker f = Ideal.span {invEq a} := by
  let e := uniqueAlgEquiv A (Fin 1)
  let i := (Localization.awayEquivAdjoin a).symm
  let p := Polynomial.C a * Polynomial.X - 1
  let q : Polynomial A →ₐ[A] AdjoinRoot p :=
    { AdjoinRoot.mk p with commutes' := fun _ => rfl }
  refine ⟨i.toAlgHom.comp (q.comp e.toAlgHom),
    i.surjective.comp (AdjoinRoot.mk_surjective.comp e.surjective), ?_⟩
  change RingHom.ker (i.toRingEquiv.toRingHom.comp ((AdjoinRoot.mk p).comp e.toRingHom)) = _
  rw [RingHom.ker_comp_of_injective _ (f := i.toRingEquiv.toRingHom) i.injective]
  change (RingHom.ker (AdjoinRoot.mk p)).comap e.toRingHom = _
  have he : e.toRingHom (invEq a) = p := invEq_image a
  rw [AdjoinRoot.ker_mk, ← he, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective e.toRingHom e.surjective,
    show Ideal.comap e.toRingHom ⊥ = ⊥ from
      (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective, sup_bot_eq]

private theorem relative_prepend [Algebra S A] [Algebra S B]
    (f : MvPolynomial (Fin 1) A →ₐ[S] B) (hf : Function.Surjective f)
    {a : A} (hk : RingHom.ker f = Ideal.span {invEq a})
    (xs : List (MvPolynomial (Fin 1) A)) (hr : RelativelyRegular B (xs.map f)) :
    RelativelyRegular _ (invEq a :: xs) := by
  refine ⟨regular_prepend f.toRingHom hf hk (invEq_regular a) xs hr.1, fun t => ?_⟩
  let K := t.asIdeal.ResidueField
  let F := Algebra.TensorProduct.map (AlgHom.id S K) f
  have hs : Function.Surjective F :=
    Algebra.TensorProduct.map_surjective _ _ Function.surjective_id hf
  have he : RingHom.ker F = Ideal.span {(1 : K) ⊗ₜ[S] invEq a} := by
    rw [show F = Algebra.TensorProduct.map (AlgHom.id S K) f from rfl,
      Algebra.TensorProduct.lTensor_ker f hf, hk, Ideal.map_span, Set.image_singleton]
    rfl
  rw [List.map_cons]
  refine regular_prepend F.toRingHom hs he (invEq_fibre K a) _ ?_
  have hm (x : MvPolynomial (Fin 1) A) : F.toRingHom ((1 : K) ⊗ₜ[S] x) = (1 : K) ⊗ₜ[S] f x := rfl
  simpa only [List.map_map, Function.comp_def, hm,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply] using hr.2 t

end Inverse

section GraphCoordinates

variable {n m : ℕ}

private def graphRel (t : Fin m → P[n]) (i : Fin m) : MvPolynomial (Fin n) P[m] :=
  map (algebraMap S P[m]) (t i) - C (X i)

private theorem graph_ker (t : Fin m → P[n]) [Algebra P[m] P[n]]
    [IsScalarTower S P[m] P[n]] (ht : ∀ i, algebraMap P[m] P[n] (X i) = t i) :
    Ideal.span (Set.range (graphRel t)) =
      RingHom.ker (aeval X : MvPolynomial (Fin n) P[m] →ₐ[P[m]] P[n]) := by
  let I := Ideal.span (Set.range (graphRel t))
  let q := Ideal.Quotient.mk I
  let u : MvPolynomial (Fin n) P[m] →ₐ[P[m]] P[n] := aeval X
  let v : P[n] →+* MvPolynomial (Fin n) P[m] := map (algebraMap S P[m])
  have huv (x : P[n]) : u (v x) = x :=
    (aeval_map_algebraMap P[m] X x).trans (aeval_X_left_apply x)
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    change u (v (t i) - C (X i)) = 0
    rw [map_sub, huv, show u (C (X i)) = t i from (aeval_C _ _).trans (ht i), sub_self]
  · have hc : q.comp C = (q.comp v).comp (algebraMap P[m] P[n]) := by
      apply MvPolynomial.ringHom_ext
      · intro s
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
        change _ = q (map (algebraMap S P[m]) (algebraMap P[m] P[n] (algebraMap S P[m] s)))
        rw [← IsScalarTower.algebraMap_apply, algebraMap_eq, algebraMap_eq, map_C]
      · intro i
        rw [RingHom.comp_apply, RingHom.comp_apply, ht, RingHom.comp_apply]
        symm
        apply Ideal.Quotient.eq.mpr
        exact Ideal.subset_span (show _ ∈ Set.range (graphRel t) from ⟨i, rfl⟩)
    have he : q = (q.comp v).comp u.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro x
        rw [RingHom.comp_apply, show u.toRingHom (C x) = _ from aeval_C X x]
        exact DFunLike.congr_fun hc x
      · intro i
        rw [RingHom.comp_apply, show u.toRingHom (X i) = X i from aeval_X X i,
          RingHom.comp_apply, show v (X i) = X i from map_X _ _]
    intro x hx
    change u.toRingHom x = 0 at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    rw [he, RingHom.comp_apply, hx, map_zero]

private def graphPres (t : Fin m → P[n]) [Algebra P[m] P[n]]
    [IsScalarTower S P[m] P[n]] (ht : ∀ i, algebraMap P[m] P[n] (X i) = t i)
    (j : Fin m → Fin n) (hj : Function.Injective j) :
    Algebra.PreSubmersivePresentation P[m] P[n] (Fin n) (Fin m) where
  val := X
  σ' := map (algebraMap S P[m])
  aeval_val_σ' x := (aeval_map_algebraMap P[m] X x).trans (aeval_X_left_apply x)
  algebra := (aeval (R := P[m]) (X (R := S) : Fin n → P[n])).toAlgebra
  algebraMap_eq := rfl
  relation := graphRel t
  span_range_relation_eq_ker := graph_ker t ht
  map := j
  map_inj := hj

private theorem graph_jacobian (t : Fin m → P[n]) [Algebra P[m] P[n]]
    [IsScalarTower S P[m] P[n]] (ht : ∀ i, algebraMap P[m] P[n] (X i) = t i)
    (j : Fin m → Fin n) (hj : Function.Injective j) :
    (graphPres t ht j hj).jacobian =
      (Matrix.of fun i k => pderiv (j i) (t k)).det := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    Algebra.Generators.algebraMap_apply, AlgHom.map_det]
  congr 1
  ext i k : 1
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change (aeval X : MvPolynomial (Fin n) P[m] →ₐ[P[m]] P[n])
    (pderiv (j i) (graphRel t k)) = pderiv (j i) (t k)
  rw [graphRel, map_sub, pderiv_C, sub_zero, pderiv_map, aeval_map_algebraMap, aeval_X_left_apply]

private theorem graph_flat (t : Fin m → P[n]) (j : Fin m → Fin n) (hj : Function.Injective j) :
    let d := (Matrix.of fun i k => pderiv (j i) (t k)).det
    (aeval (R := S) (fun i => algebraMap P[n] (Localization.Away d) (t i))).toRingHom.Flat := by
  intro d
  let : Algebra P[m] P[n] := (aeval (R := S) t).toRingHom.toAlgebra
  have : IsScalarTower S P[m] P[n] :=
    IsScalarTower.of_algebraMap_eq fun x => ((aeval (R := S) t).commutes x).symm
  let G := graphPres t (fun i => aeval_X t i) j hj
  have hd : G.jacobian = d := graph_jacobian t _ j hj
  let L := Localization.Away d
  let W := Algebra.PreSubmersivePresentation.localizationAway L d
  have hu : IsUnit (W.comp G).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      hd, Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit d).mul
      ((Algebra.PreSubmersivePresentation.localizationAway_jacobian («S» := L) d).symm ▸
        IsLocalization.Away.algebraMap_isUnit d)
  have hstd := (Algebra.SubmersivePresentation.mk (W.comp G) hu).isStandardSmooth
  have he : (aeval (R := S) (fun i => algebraMap P[n] L (t i))).toRingHom = algebraMap P[m] L := by
    apply MvPolynomial.ringHom_ext
    · intro s
      exact (aeval_C _ _).trans (IsScalarTower.algebraMap_apply S P[m] L s)
    · intro i
      rw [IsScalarTower.algebraMap_apply P[m] P[n] L]
      exact (aeval_X _ _).trans (congrArg (algebraMap P[n] L) (aeval_X t i).symm)
  rw [he]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

end GraphCoordinates

section StandardPresentation

variable {A B : Type} [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]

private theorem relative_coordinates {m : ℕ} (t : Fin m → A)
    (hf : (aeval (R := S) t).toRingHom.Flat) :
    RelativelyRegular A (List.ofFn t) := by
  have reg {K D : Type} [CommRing K] [CommRing D] (u : MvPolynomial (Fin m) K →+* D)
      (hu : u.Flat) : IsWeaklyRegular D (List.ofFn fun i => u (X i)) := by
    let := u.toAlgebra
    have : Module.Flat (MvPolynomial (Fin m) K) D := hu
    have hX := isWeaklyRegular_ofFn_aeval_X_of_monic m
      (fun _ => Polynomial.X (R := K)) (fun _ => Polynomial.monic_X)
    simpa only [Polynomial.aeval_X, List.map_ofFn, Function.comp_def,
      RingHom.algebraMap_toAlgebra] using hX.of_flat («S» := D)
  let f := aeval (R := S) t
  have he (i : Fin m) : f.toRingHom (X i) = t i := aeval_X _ _
  refine ⟨by simpa only [he, show (aeval (R := S) t) = f from rfl] using reg f.toRingHom hf,
    fun s => ?_⟩
  let K := s.asIdeal.ResidueField
  let e := (algebraTensorAlgEquiv (σ := Fin m) S K).symm
  let F := Algebra.TensorProduct.lTensor («S» := K) K f
  have hF : (F.toRingHom.comp e.toRingHom).Flat :=
    (RingHom.Flat.of_bijective e.bijective).comp (RingHom.Flat.lTensor K hf)
  have hx (i : Fin m) : (F.toRingHom.comp e.toRingHom) (X i) = (1 : K) ⊗ₜ[S] t i := by
    change F (e _) = _
    rw [show e (X i) = 1 ⊗ₜ[S] X i from algebraTensorAlgEquiv_symm_X S K i, ← he i]
    rfl
  simpa only [hx, List.map_ofFn, Function.comp_def, Algebra.TensorProduct.includeRight_apply]
    using reg (F.toRingHom.comp e.toRingHom) hF

private theorem transport_regular (u : A ≃ₐ[S] B) (xs : List A)
    (hx : RelativelyRegular _ xs) : RelativelyRegular _ (xs.map u) := by
  refine ⟨(regular_equiv u.toRingEquiv xs).mp hx.1, fun t => ?_⟩
  let K := t.asIdeal.ResidueField
  let w := Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := K)) u
  simpa only [List.map_map, Function.comp_def, AlgEquiv.coe_toRingEquiv,
    Algebra.TensorProduct.includeRight_apply, w, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_refl, id_eq] using (regular_equiv w.toRingEquiv _).mp (hx.2 t)

private theorem present_regular (s : Algebra.Smooth S B) {n : ℕ} (e : A ≃ₐ[S] P[n])
    (u : A →ₐ[S] B) (hu : Function.Surjective u)
    (xs : List A) (he : Ideal.ofList xs = RingHom.ker u.toRingHom) (hr : RelativelyRegular A xs) :
    ∃ U : ToricPresentation n B, Nonempty (Equations U) := by
  obtain ⟨U, hU⟩ := ToricPresentation.exists_of_eval s (u.comp e.symm.toAlgHom)
    (hu.comp e.symm.surjective)
  refine ⟨U, ⟨⟨xs.map e, ?_, transport_regular e xs hr⟩⟩⟩
  have hv : U.ε.toRingHom.comp e.toRingHom = u.toRingHom := by
    rw [hU]
    exact RingHom.ext fun x => congrArg u (e.symm_apply_apply x)
  change Ideal.ofList (xs.map e.toRingHom) = RingHom.ker U.ε.toRingHom
  rw [← Ideal.map_ofList, he, ← hv, ← RingHom.comap_ker,
    Ideal.map_comap_of_surjective e.toRingHom e.surjective]

private theorem present_away (s : Algebra.Smooth S B) {n : ℕ} (a : P[n])
    (u : Localization.Away a →ₐ[S] B) (hu : Function.Surjective u)
    (xs : List (Localization.Away a)) (he : Ideal.ofList xs = RingHom.ker u.toRingHom)
    (hr : RelativelyRegular _ xs) :
    ∃ U : ToricPresentation (1 + n) B, Nonempty (Equations U) := by
  let e := (sumAlgEquiv S (Fin 1) (Fin n)).symm.trans (renameEquiv S finSumFinEquiv)
  obtain ⟨g, hg, hk⟩ := inverse_quotient a
  let f := g.restrictScalars S
  obtain ⟨ys, rfl⟩ := List.map_surjective_iff.mpr (show Function.Surjective f from hg) xs
  exact present_regular s e (u.comp f) (hu.comp hg) (invEq a :: ys)
    (generates_prepend f.toRingHom hg hk ys u.toRingHom he) (relative_prepend f hg hk ys hr)

private theorem standard_away {n m : ℕ} (P₀ : Algebra.SubmersivePresentation S B (Fin n) (Fin m)) :
    ∃ U : ToricPresentation (1 + n) B, Nonempty (Equations U) := by
  let d : P[n] := (Matrix.of fun i k => pderiv (P₀.map i) (P₀.relation k)).det
  let f : P[n] →ₐ[S] B := aeval P₀.val
  have hu : IsUnit (f d) := by
    have he : P₀.jacobiMatrix = Matrix.of fun i k => pderiv (P₀.map i) (P₀.relation k) :=
      Matrix.ext P₀.jacobiMatrix_apply
    have h := P₀.jacobian_isUnit
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      Algebra.Generators.algebraMap_apply, he] at h
    exact h
  have hloc : IsLocalization.Away (f d) B :=
    IsLocalization.away_of_isUnit_of_bijective B hu Function.bijective_id
  let u := IsLocalization.Away.mapₐ (Localization.Away d) B f d
  have hf : Function.Surjective f := fun x => ⟨P₀.σ' x, P₀.aeval_val_σ' x⟩
  have hs : Function.Surjective u := IsLocalization.Away.mapₐ_surjective_of_surjective d hf
  let t : Fin m → Localization.Away d := fun i => algebraMap P[n] _ (P₀.relation i)
  have hstd := P₀.isStandardSmooth
  refine present_away inferInstance d u hs (List.ofFn t) ?_
    (relative_coordinates t (graph_flat P₀.relation P₀.map P₀.map_inj))
  have hk : RingHom.ker u.toRingHom =
      (RingHom.ker f.toRingHom).map (algebraMap P[n] (Localization.Away d)) :=
    IsLocalization.ker_map B f.toRingHom (Submonoid.map_powers f.toRingHom d)
  have hrel : Ideal.span (Set.range P₀.relation) = RingHom.ker f.toRingHom :=
    P₀.span_range_relation_eq_ker.trans P₀.ker_eq_ker_aeval_val
  rw [hk, ← hrel, Ideal.map_span, ← Set.range_comp, Ideal.ofList]
  congr 1
  ext x
  exact List.mem_ofFn

end StandardPresentation

section Basis

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Over a standard smooth
algebra the constant lift is standard smooth. Invert a Jacobian minor
in the ambient algebra, where the relations are flat coordinates, and
put the inverse equation first in the enlarged polynomial presentation. -/
theorem periodBasis_of_standardSmooth (A : SmoothZ) (hs : Algebra.IsStandardSmooth ℤ A.obj) :
    ∃ B : PeriodBasis, B.A = A := by
  classical
  have hstd : Algebra.IsStandardSmooth S (S ⊗[ℤ] A.obj) := inferInstance
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := hstd.out
  obtain ⟨U, ⟨q⟩⟩ := standard_away
    (P.reindex (Finite.equivFin ι).symm (Finite.equivFin σ).symm)
  exact ⟨⟨A, _, _, U, q, Affine.fiberEquiv A⟩, rfl⟩

private theorem standard_int {B : Type} [CommRing B] (a : Algebra ℤ B)
    (hs : @Algebra.IsStandardSmooth ℤ B _ _ a) :
    @Algebra.IsStandardSmooth ℤ B _ _ (Ring.toIntAlgebra B) := by
  rwa [Subsingleton.elim a (Ring.toIntAlgebra B)] at hs

/-- Principal refinements of standard smooth charts are again standard smooth
and therefore have regular lifts. The open may be empty. -/
theorem periodBasis_principal (A : SmoothZ) (hs : Algebra.IsStandardSmooth ℤ A.obj) (x : A.obj) :
    Algebra.IsStandardSmooth ℤ (smoothPrincipal A x).obj ∧
      ∃ B : PeriodBasis, B.A = smoothPrincipal A x := by
  have h : Algebra.IsStandardSmooth A.obj (Localization.Away x) :=
    Algebra.IsStandardSmooth.localization_away x
  have ht : Algebra.IsStandardSmooth ℤ (smoothPrincipal A x).obj :=
    standard_int _ (Algebra.IsStandardSmooth.trans ℤ A.obj (Localization.Away x))
  exact ⟨ht, periodBasis_of_standardSmooth _ ht⟩

private theorem standard_multiple {A : Type} [CommRing A] (x y : A)
    (hs : Algebra.IsStandardSmooth ℤ (Localization.Away x)) :
    Algebra.IsStandardSmooth ℤ (Localization.Away (x * y)) := by
  let L := Localization.Away x
  let a := algebraMap A L y
  have ha : Algebra.IsStandardSmooth L (Localization.Away a) :=
    Algebra.IsStandardSmooth.localization_away a
  have hstd := Algebra.IsStandardSmooth.trans ℤ L (Localization.Away a)
  let e := IsLocalization.algEquiv (Submonoid.powers (x * y)) (Localization.Away a)
    (Localization.Away (x * y))
  exact Algebra.IsStandardSmooth.of_algEquiv (e.restrictScalars ℤ)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. A finite distinguished cover
with regular lifts on every principal refinement, in particular on each
nonempty finite intersection. For the zero ring the cover can be empty. -/
theorem exists_periodBasis_cover (A : SmoothZ) :
    ∃ s : Finset A.obj, Ideal.span (s : Set A.obj) = ⊤ ∧
      ∀ f ∈ s, ∀ g : A.obj, f ∣ g →
        Algebra.IsStandardSmooth ℤ (smoothPrincipal A g).obj ∧
          ∃ B : PeriodBasis, B.A = smoothPrincipal A g := by
  have : Algebra.Smooth ℤ A.obj := A.property
  obtain ⟨t, ht, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth ℤ A.obj
  obtain ⟨s, hs, htop⟩ := (Ideal.span_eq_top_iff_finite t).mp ht
  refine ⟨s, htop, ?_⟩
  rintro f hf _ ⟨y, rfl⟩
  have h : Algebra.IsStandardSmooth ℤ (smoothPrincipal A (f * y)).obj :=
    standard_int _ (standard_multiple f y (hstd f (hs hf)))
  exact ⟨h, periodBasis_of_standardSmooth _ h⟩

/-- The standard smooth retraction of Stacks Tag 07CH admits a period
presentation. It supplies split descent for arbitrary maps of smooth rings. -/
theorem periodBasis_retract (A : SmoothZ) :
    ∃ B : PeriodBasis, Nonempty (Retract A B.A) := by
  have : Algebra.Smooth ℤ A.obj := A.property
  obtain ⟨R, hR, hAR, hZR, hT, hS, hs, r, hr⟩ :=
    Stacks.Smoothing.exists_smooth_isStandardSmooth_retraction ℤ A.obj
  have hsm : @Algebra.Smooth ℤ _ R _ (Ring.toIntAlgebra R) := by
    rw [Subsingleton.elim (Ring.toIntAlgebra R) hZR]
    infer_instance
  let L : SmoothZ := ⟨CommRingCat.of R, hsm⟩
  obtain ⟨B, hB⟩ := periodBasis_of_standardSmooth L (standard_int hZR hs)
  refine ⟨B, ?_⟩
  rw [hB]
  refine ⟨⟨ObjectProperty.homMk (CommRingCat.ofHom (algebraMap A.obj R)),
    ObjectProperty.homMk (CommRingCat.ofHom r), ?_⟩⟩
  exact ObjectProperty.hom_ext _ (CommRingCat.hom_ext hr)

end Basis

section SplitDescent

variable {D : Type*} [Category* D] {F G : SmoothZ ⥤ D}

/-- Descend the components through the split idempotents. For a map of
retracts use its composite with the projection and inclusion to get a
single map on the basis, where all maps are allowed. -/
private theorem descend_iso (v : ∀ B : PeriodBasis, F.obj B.A ≅ G.obj B.A)
    (hv : ∀ (B C : PeriodBasis) (f : B.A ⟶ C.A),
      F.map f ≫ (v C).hom = (v B).hom ≫ G.map f) :
    ∃ e : F ≅ G, ∀ B : PeriodBasis, e.app B.A = v B := by
  choose b hb using periodBasis_retract
  let r (X : SmoothZ) : Retract X (b X).A := (hb X).some
  let a (X : SmoothZ) := F.map (r X).i ≫ (v (b X)).hom ≫ G.map (r X).r
  have nat {X Y : SmoothZ} (f : X ⟶ Y) : F.map f ≫ a Y = a X ≫ G.map f := by
    let g := (r X).r ≫ f ≫ (r Y).i
    have hF : F.map (r X).i ≫ F.map g = F.map f ≫ F.map (r Y).i := by
      rw [← F.map_comp, show (r X).i ≫ g = f ≫ (r Y).i from
        (r X).retract_assoc _, F.map_comp]
    have hG : G.map g ≫ G.map (r Y).r = G.map (r X).r ≫ G.map f := by
      rw [← G.map_comp, show g ≫ (r Y).r = (r X).r ≫ f by
        dsimp only [g]
        rw [Category.assoc, Category.assoc, (r Y).retract, Category.comp_id],
        G.map_comp]
    dsimp only [a]
    rw [← Category.assoc, ← hF, Category.assoc, ← Category.assoc (F.map g), hv,
      Category.assoc, hG, Category.assoc, Category.assoc]
  let η : F ⟶ G := ⟨a, fun _ _ f => nat f⟩
  have he (B : PeriodBasis) : η.app B.A = (v B).hom := by
    dsimp only [η, a]
    rw [← Category.assoc, hv, Category.assoc, ← G.map_comp, Retract.retract,
      G.map_id, Category.comp_id]
  have hi (X : SmoothZ) : IsIso (η.app X) := by
    apply MorphismProperty.of_retract (P := MorphismProperty.isomorphisms D)
      (η.retractArrowApp (r X))
    rw [he]
    exact (v (b X)).isIso_hom
  have : IsIso η := NatIso.isIso_of_isIso_app η
  exact ⟨asIso η, fun B => Iso.ext (he B)⟩

private theorem basis_ext (a b : F ⟶ G) (he : ∀ B : PeriodBasis, a.app B.A = b.app B.A) :
    a = b := by
  ext X
  obtain ⟨B, ⟨r⟩⟩ := periodBasis_retract X
  have h := a.naturality r.i
  rw [he B, b.naturality] at h
  have k := congrArg (· ≫ G.map r.r) h
  symm
  rwa [Category.assoc, Category.assoc, ← G.map_comp, r.retract, G.map_id,
    Category.comp_id, Category.comp_id] at k

end SplitDescent

attribute [local instance] HasDerivedCategory.standard
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

section Pair

open TauCeti Masullo.ADII.Scholze
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- The prism ideal and the map out of the Taylor base are forced by
the q-PD and parameter conditions. This allows arbitrary instances of
the period pair to use the comparison constructed with the canonical one. -/
theorem periodPair_unique (s t : PeriodPair c) : s = t := by
  have : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
  have : IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic
  obtain ⟨P, b, u, hu, hP, -, -⟩ := s
  obtain ⟨Q, d, v, hv, hQ, -, -⟩ := t
  have he : P = Q := Prism.ext (hP.prismIdeal.trans hQ.prismIdeal.symm)
  subst Q
  have huv : u = v := ObjectProperty.hom_ext _ (Prism.Hom.ext
    ((periodPadicBase_unique p.val c.C c.ε c.roots _ hu).trans
      (periodPadicBase_unique p.val c.C c.ε c.roots _ hv).symm))
  subst v
  rfl

end Pair

private theorem period_extension :
    ∃ e : taylorOverPeriod c ≅ qSections (.period c),
      ∀ B : PeriodBasis, e.app B.A = (localPeriod c).app B := by
  apply descend_iso (F := taylorOverPeriod c) (G := qSections (.period c)) (fun B => (localPeriod c).app B)
  intro B C f
  let g : B ⟶ C := periodBasisFullyFaithful.preimage f
  have hg : periodBasisForget.map g = f := periodBasisFullyFaithful.map_preimage f
  have hn := (localPeriod c).hom.naturality g
  change (taylorOverPeriod c).map (periodBasisForget.map g) ≫ (localPeriod c).hom.app C =
    (localPeriod c).hom.app B ≫ (qSections (.period c)).map (periodBasisForget.map g) at hn
  rwa [hg] at hn

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The additive algebraic
period comparison on all smooth integral algebras. A split extension
through standard smooth algebras permits the use of the regular block
comparison without any choice of a global regular list on the input. -/
def taylorQ [s : PeriodPair c] : taylorOverPeriod c ≅ qSections (.period c) := by
  rw [periodPair_unique c s (instPeriodPairCyclo c)]
  exact (period_extension c).choose

/-- On each labelled lift this is the original component, with the
canonical instance used by the local comparison. -/
theorem taylorQ_app (B : PeriodBasis) :
    (taylorQ c).app B.A = (localPeriod c).app B :=
  (period_extension c).choose_spec B

/-- No other natural comparison can agree on every regular lift. -/
theorem taylorQ_unique (e : taylorOverPeriod c ≅ qSections (.period c))
    (he : ∀ B : PeriodBasis, e.app B.A = (localPeriod c).app B) : e = taylorQ c := by
  apply Iso.ext
  exact basis_ext _ _ fun B => congrArg Iso.hom ((he B).trans (taylorQ_app c B).symm)

/-- Restriction to the explicit `periodEnvelopes` nerve agrees with the period block
calculation without quoting BS Lemma 16.10(2) (additive, Batch 437). -/
theorem taylorQ_restrict_period (X : PeriodBasis) :
    (taylorQ c).hom.app X.A ≫
      @smallRes _ _ (.period c) X.A (present c X.q X.A X.φ) (periodEnvelopes c X.q X.A X.φ) =
      (labelledComparison c X.q X.A X.φ).hom ≫ (periodLabelledN c X.q X.A X.φ).hom := by
  rw [show (taylorQ c).hom.app X.A = (periodLabelledIso c X.q X.A X.φ).hom from
    congrArg Iso.hom ((taylorQ_app c X).trans (localPeriod_app_period c X))]
  exact periodLabelledIso_restrict c X.q X.A X.φ

attribute [local instance] chosenSmallEnvelopes

/-- Restriction to the original small envelope nerve agrees with the
labelled block calculation, even though the extension used retracts. -/
theorem taylorQ_restrict (X : PeriodBasis) :
    (taylorQ c).hom.app X.A ≫ smallRes (.period c) X.A (present c X.q X.A X.φ) =
      (labelledComparison c X.q X.A X.φ).hom ≫ (labelledN c X.q X.A X.φ).hom := by
  rw [show (taylorQ c).hom.app X.A = (localPeriod c).hom.app X from
    congrArg Iso.hom (taylorQ_app c X)]
  exact localPeriod_restrict c X

open CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti
open Masullo.ADII.Scholze Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization
  Hab.TaylorBaseChange Masullo.Complete.Crystals Masullo.Complete.Globalisation
  Masullo.Complete.CrystallineSite PairedSite TaylorGlobal Masullo.Complete.BettiLattices
open CochainComplex.DerivedExtensionScalars DerivedCompletion
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "DH" => DerivedCategory ModH
local notation "DP" => DerivedCategory (ModuleCat (QBase.ring (QBase.period c)) : Type 2)
local notation "QH" => DerivedCategory.Q (C := ModH)

section Scalars

-- Apply the universal property twice, first on the target of extension
-- of scalars and then on restriction back to the Habiro ring.
private theorem reflection_iso {B : Type} [CommRing B] {n : ℕ} (b : Fin n → B)
    {X Y : DerivedCategory (ModuleCat.{0} B)} (v : X ⟶ Y)
    (hv : ∀ Z, IsDerivedComplete (Ideal.span (Set.range b)) Z →
      Function.Bijective (fun a : Y ⟶ Z => v ≫ a)) :
    IsIso ((derivedCompletionFunctor B b).map v) := by
  let F := derivedCompletionFunctor B b
  let η := derivedCompletionUnit B b
  obtain ⟨hc, he⟩ := derivedCompletion_isReflection B b
  have test (Z) (hz : IsDerivedComplete (Ideal.span (Set.range b)) Z) :
      Function.Bijective (fun a : F.obj Y ⟶ Z => F.map v ≫ a) := by
    apply (Function.Bijective.of_comp_iff' (he X Z hz) _).mp
    have h : (fun a : F.obj Y ⟶ Z => η.app X ≫ F.map v ≫ a) = fun a => v ≫ η.app Y ≫ a :=
      funext fun a => by rw [← Category.assoc, ← η.naturality, Category.assoc]; rfl
    change Function.Bijective (fun a : F.obj Y ⟶ Z => η.app X ≫ F.map v ≫ a)
    rw [h]
    exact (hv Z hz).comp (he Y Z hz)
  obtain ⟨w, hw : F.map v ≫ _ = 𝟙 _⟩ := (test _ (hc X)).surjective (𝟙 _)
  refine ⟨w, hw, (test _ (hc Y)).injective ?_⟩
  change F.map v ≫ w ≫ F.map v = F.map v ≫ 𝟙 _
  rw [← Category.assoc, hw, Category.id_comp, Category.comp_id]

private theorem unit_iso {B : Type} [CommRing B] (g : Habiro →+* B) {n : ℕ} (b : Fin n → B)
    (hg : g (algebraMap S Habiro h) ∈ Ideal.span (Set.range b)) (K : DH) :
    IsIso ((derivedCompletionFunctor B b).map
      ((totalDerivedExtensionScalars.{0,0,0} g).functor.map (taylorCompletionUnit.app K))) := by
  apply reflection_iso
  intro Z hz
  let F := totalDerivedExtensionScalars.{0,0,0} g
  have hr : IsDerivedCompleteAt ((ModuleCat.restrictScalars g).mapDerivedCategory.obj Z)
      (algebraMap S Habiro h) :=
    (isIso_oneSubSmulShift_derived_restrictScalars_iff Habiro B g Z _).mpr (hz _ hg)
  let e := F.adjunction.homEquiv
  let u : K ⟶ taylorCompletionFunctor.obj K := taylorCompletionUnit.app K
  apply (Function.Bijective.of_comp_iff' (e K Z).bijective _).mp
  have he : (e K Z ∘ fun v => F.functor.map u ≫ v) =
      ((fun v => u ≫ v) ∘ e _ Z) := funext fun v => F.adjunction.homEquiv_naturality_left u v
  rw [he]
  exact (taylorCompletionUnit_bijective K hr).comp (e _ Z).bijective

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
local instance globalNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance globalComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]

/-- Completed change of coefficients on the coherent Habiro model. -/
@[expose] def periodChange : DH ⥤ DP :=
  (totalDerivedExtensionScalars.{0,0,0} ((PB).comp taylor)).functor ⋙
    derivedCompletionFunctor W PJ ⋙ (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory

private theorem parameter_mem :
    (PB).comp taylor (algebraMap S Habiro h) ∈ Ideal.span (Set.range PJ) := by
  rw [RingHom.comp_apply, taylor_algebraMap]
  change (PB) (algebraMap S _ (Polynomial.X - 1)) ∈ _
  rw [map_sub, map_one, map_sub, map_one, (periodBase_spec p.val c.C c.ε c.roots).1]
  change mu p.val c.C c.ε ∈ _
  rw [← xi_spec p.val c.C c.ε c.roots]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩)

private theorem period_unit_iso : IsIso (Functor.whiskerRight
    (Functor.whiskerLeft habiroCohomology taylorCompletionUnit) (periodChange c)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro A
  have := unit_iso _ _ (parameter_mem c) (habiroCohomology.obj A)
  exact @Functor.map_isIso _ _ _ _ _ _ (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory _ this

/-- The completed affine rule of finite-cover descent becomes the
Taylor period functor. The parameter maps to a multiple of ξ. -/
def periodTaylor : qOmega ⋙ periodChange c ≅ taylorOverPeriod c :=
  (@asIso _ _ _ _ _ (period_unit_iso c)).symm ≪≫ firstComparison c

end Scalars

open FiniteAffines
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

private def chartComparison (Y : SmSch) :
    Descent.chartRings Y ⋙ qOmega ≅ (etaleOmega coverModel Y).val ⋙ QH :=
  qOmegaEtIso Y ≪≫ NatIso.ofComponents (fun i =>
    @asIso _ _ _ _ ((QH).map ((etaleOmega coverModel Y).unit.app i))
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
        (qOmegaEt_unit Y (coverModel.model Y) i)))
    (fun a => (Functor.whiskerRight (etaleOmega coverModel Y).unit (QH)).naturality a)

private def onIntersections (Y : SmSch) (U : FiniteAffines Y.obj) :
    rings Y U ⋙ qOmega ≅ resolved coverModel Y U ⋙ QH :=
  Functor.isoWhiskerLeft (charts Y U) (chartComparison Y)

private theorem intersections_natural {X Y : SmSch} (f : X ⟶ Y)
    {U : FiniteAffines Y.obj} {V : FiniteAffines X.obj} (r : Refinement V U f.hom)
    (i : V.intersections) :
    qOmega.map ((r.ringMap f).app i) ≫ (onIntersections X V).hom.app i =
      (onIntersections Y U).hom.app (r.reindex.obj i) ≫
      (QH).map ((resolvedPull coverModel f r).app i) := by
  let a := (r.ringMap f).app i
  have hn := CoverDiagram.strictAffine.hom.naturality a
  have hu := resolvedPull_unit coverModel f r i
  change qOmega.map a ≫ CoverDiagram.strictAffine.hom.app _ ≫
    (QH).map ((etaleOmega coverModel X).unit.app ((charts X V).obj i)) =
    (CoverDiagram.strictAffine.hom.app _ ≫ (QH).map ((etaleOmega coverModel Y).unit.app
      ((charts Y U).obj (r.reindex.obj i)))) ≫ _
  rw [← Category.assoc, hn, Category.assoc]
  erw [Category.assoc (CoverDiagram.strictAffine.hom.app ((Descent.chartRings Y).obj _)),
    ← (QH).map_comp ((etaleOmega coverModel Y).unit.app _), hu,
    (QH).map_comp (taylorCompletionComplex.map _)]
  rfl

section Schemes
variable (Y : SmSch) (U : FiniteAffines Y.obj)

/-- The common coherent intersection model. Its arrows are induced by
chain maps of a simultaneous resolution, before changing coefficients. -/
@[expose] def periodDiagram : U.intersections ⥤ DP :=
  resolved coverModel Y U ⋙ QH ⋙ periodChange c

/-- All Taylor restrictions, including the arrows between intersections. -/
def taylorOnCover : rings Y U ⋙ taylorOverPeriod c ≅ periodDiagram c Y U :=
  Functor.isoWhiskerLeft _ (periodTaylor c).symm ≪≫
    Functor.isoWhiskerRight (onIntersections Y U) (periodChange c)

/-- All q-crystalline restrictions on the same resolution. -/
def qOnCover : rings Y U ⋙ qSections (.period c) ≅ periodDiagram c Y U :=
  Functor.isoWhiskerLeft _ (taylorQ c).symm ≪≫ taylorOnCover c Y U

/-- The extension acts as the identity on the common intersection model. -/
theorem taylorQ_cover :
    Functor.isoWhiskerLeft (rings Y U) (taylorQ c) ≪≫ qOnCover c Y U =
      taylorOnCover c Y U := by
  ext i
  exact (taylorQ c).hom_inv_id_app_assoc _ _

/-- Global sections of the completed site with period coefficients. -/
@[expose] def periodGlobal : DP :=
  (periodChange c).obj (DerivedCategory.Plus.ι.obj (completedSiteCohomology Y))

/-- Compute finite descent by the homotopy limit of the coherent model
and exact change of coefficients. -/
@[expose] def periodCover : DP :=
  (periodChange c).obj (CoverDiagram.homotopyLimit (coverHabiro coverModel Y U))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Finite affine descent over
any smooth scheme equipped with a finite affine cover. -/
def periodDescent : periodGlobal c Y ≅ periodCover c Y U :=
  (periodChange c).mapIso (habiroDescent coverComparison coverModel Y U)

/-- The simultaneous resolution computes the derived limit strictly. -/
def periodCoverModel :
    (periodChange c).obj ((QH).obj (limit (resolved coverModel Y U))) ≅ periodCover c Y U := by
  have hl := limitToLim_isIso (resolved coverModel Y U)
  have hu := limit_unit_isIso (lim : (U.intersections ⥤ ModH) ⥤ _)
    (resolution (zariskiOmega coverModel Y) U) (injective_resolution (zariskiOmega coverModel Y) U)
  have hh : IsIso (limitToDerivedLimit (resolved coverModel Y U)
      (FiniteAffines.bounded (zariskiOmega coverModel Y) U)) :=
    IsIso.comp_isIso' ((QH).map_isIso (limitToLim (resolved coverModel Y U)))
      (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Plus.ι _ hu)
  exact (periodChange c).mapIso (@asIso _ _ _ _ _ hh)

variable {Y U} {X : SmSch} {V : FiniteAffines X.obj} (f : X ⟶ Y) (r : Refinement V U f.hom)

/-- Pullback on the total complex by restriction and substitution. -/
@[expose] def periodCoverPull : periodCover c Y U ⟶ periodCover c X V :=
  (periodChange c).map (coverHabiroPull coverModel f r)

/-- Coherence across covers and across schemes. -/
theorem periodDescent_natural :
    (periodChange c).map (DerivedCategory.Plus.ι.map (completedPullback f)) ≫
        (periodDescent c X V).hom = (periodDescent c Y U).hom ≫ periodCoverPull c f r := by
  exact ((periodChange c).map_comp _ _).symm.trans
    ((congrArg (periodChange c).map (habiroDescent_natural coverComparison coverModel f r)).trans
      ((periodChange c).map_comp _ _))

/-- Coherence on individual intersections for Taylor sections. -/
theorem taylorOnCover_natural (i : V.intersections) :
    (taylorOverPeriod c).map ((r.ringMap f).app i) ≫ (taylorOnCover c X V).hom.app i =
      (taylorOnCover c Y U).hom.app (r.reindex.obj i) ≫
        (periodChange c).map ((QH).map ((resolvedPull coverModel f r).app i)) := by
  change _ ≫ (periodTaylor c).inv.app ((rings X V).obj i) ≫
    (periodChange c).map ((onIntersections X V).hom.app i) =
    ((periodTaylor c).inv.app ((rings Y U).obj (r.reindex.obj i)) ≫
    (periodChange c).map ((onIntersections Y U).hom.app (r.reindex.obj i))) ≫ _
  erw [← Category.assoc, (periodTaylor c).inv.naturality ((r.ringMap f).app i),
    Functor.comp_map, Category.assoc, ← Functor.map_comp, intersections_natural,
    Functor.map_comp, Category.assoc ((periodTaylor c).inv.app ((rings Y U).obj (r.reindex.obj i)))]
  rfl

/-- Coherence on individual intersections for q-crystalline sections. -/
theorem qOnCover_natural (i : V.intersections) :
    (qSections (.period c)).map ((r.ringMap f).app i) ≫ (qOnCover c X V).hom.app i =
      (qOnCover c Y U).hom.app (r.reindex.obj i) ≫
        (periodChange c).map ((QH).map ((resolvedPull coverModel f r).app i)) := by
  change _ ≫ (taylorQ c).inv.app ((rings X V).obj i) ≫ (taylorOnCover c X V).hom.app i =
    ((taylorQ c).inv.app ((rings Y U).obj (r.reindex.obj i)) ≫
      (taylorOnCover c Y U).hom.app (r.reindex.obj i)) ≫ _
  erw [← Category.assoc, (taylorQ c).inv.naturality ((r.ringMap f).app i),
    Category.assoc, taylorOnCover_natural, Category.assoc ((taylorQ c).inv.app ((rings Y U).obj (r.reindex.obj i)))]
  rfl

/-- The descent map with period coefficients is the image of Habiro descent. -/
theorem periodDescent_hom :
    (periodDescent c Y U).hom =
      (periodChange c).map (habiroDescent coverComparison coverModel Y U).hom := by
  rfl

end Schemes

section Affines

local notation "Sp(" A ")" => smoothSpec.obj (op A)
variable (A : SmoothZ) (U : FiniteAffines (Sp(A)).obj)

private def whole : (Sp(A)).obj.AffineEtale := Descent.affineBaseChart A

private def wholeMap (V : (Sp(A)).obj.AffineEtale) : V ⟶ whole A :=
  MorphismProperty.CostructuredArrow.homMk (Spec.preimage V.hom).op trivial
    ((Category.comp_id _).trans (Spec.map_preimage _))

private def wholeTerminal : IsTerminal (whole A) := by
  refine IsTerminal.ofUniqueHom (wholeMap A) ?_
  intro V m
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  apply Spec.map_injective
  exact ((Category.comp_id _).symm.trans
    (Masullo.Foundations.ChartSite.EtaleChart.affineEtale_w m)).trans (Spec.map_preimage _).symm

private def fromAffine : qOmega.obj A ≅ (etaleOmega coverModel Sp(A)).sections := by
  let L := etaleOmega coverModel Sp(A)
  have hp := isIso_π_of_isInitial (initialOpOfTerminal (wholeTerminal A)) L.val
  exact (chartComparison Sp(A)).app (op (whole A)) ≪≫ ((QH).mapIso (@asIso _ _ _ _ _ hp)).symm

/-- The restriction of the original coordinate ring to an intersection. -/
@[expose] def periodRestriction (i : U.intersections) : A ⟶ (rings Sp(A) U).obj i :=
  ObjectProperty.homMk (Spec.preimage ((charts Sp(A) U).obj i).unop.hom)

private theorem fromAffine_fac (i : U.intersections) :
    (fromAffine A).hom ≫ (QH).map (limit.π (etaleOmega coverModel Sp(A)).val
        ((charts Sp(A) U).obj i)) =
    qOmega.map (periodRestriction A U i) ≫ (onIntersections Sp(A) U).hom.app i := by
  let k := (wholeMap A ((charts Sp(A) U).obj i).unop).op
  have h := (chartComparison Sp(A)).hom.naturality k
  let L := etaleOmega coverModel Sp(A)
  have hp := isIso_π_of_isInitial (initialOpOfTerminal (wholeTerminal A)) L.val
  let e := (QH).mapIso (@asIso _ _ _ _ _ hp)
  change ((chartComparison Sp(A)).hom.app (op (whole A)) ≫ e.inv) ≫ _ =
    qOmega.map ((Descent.chartRings Sp(A)).map k) ≫ (chartComparison Sp(A)).hom.app _
  erw [h, Functor.comp_map, ← limit.w L.val k, (QH).map_comp,
    Category.assoc, Iso.inv_hom_id_assoc]

private def affineSite : qOmega.obj A ≅
    DerivedCategory.Plus.ι.obj (completedSiteCohomology Sp(A)) :=
  fromAffine A ≪≫ (@asIso _ _ _ _ _ (siteToOmega_isIso coverComparison coverModel Sp(A))).symm

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Descent of Taylor sections
on an arbitrary finite affine open cover of a smooth affine scheme. -/
def taylorDescent : (taylorOverPeriod c).obj A ≅ periodCover c Sp(A) U :=
  (periodTaylor c).symm.app A ≪≫ (periodChange c).mapIso (affineSite A) ≪≫
    periodDescent c Sp(A) U

/-- Descent for the pointed q-crystalline sections themselves, transported
by the independently established natural comparison on retracts. -/
def qDescent : (qSections (.period c)).obj A ≅ periodCover c Sp(A) U :=
  (taylorQ c).symm.app A ≪≫ taylorDescent c A U

/-- The two augmentations agree via the natural comparison. -/
theorem taylorQ_descent :
    (taylorQ c).app A ≪≫ qDescent c A U = taylorDescent c A U :=
  Iso.ext ((taylorQ c).hom_inv_id_app_assoc _ _)

end Affines

section Projections

local notation "Sp(" A ")" => smoothSpec.obj (op A)
variable (Y : SmSch) (U : FiniteAffines Y.obj)

/-- Projection from the total complex to a member of the diagram. -/
def periodProjection (i : U.intersections) : periodCover c Y U ⟶ (periodDiagram c Y U).obj i :=
  (periodCoverModel c Y U).inv ≫ (periodChange c).map ((QH).map (limit.π (resolved coverModel Y U) i))

private theorem habiro_fac :
    (habiroDescent coverComparison coverModel Y U).hom =
      siteToOmega coverComparison coverModel Y ≫
      (QH).map (limit.pre (etaleOmega coverModel Y).val (charts Y U)) ≫
      limitToDerivedLimit (resolved coverModel Y U) (FiniteAffines.bounded (zariskiOmega coverModel Y) U) := by
  change (siteToOmega coverComparison coverModel Y ≫
    (QH).map (limit.pre (etaleOmega coverModel Y).val (openChart Y).op)) ≫
    (QH).map (limit.pre (zariskiOmega coverModel Y).val (basis Y U)) ≫ _ = _
  erw [Category.assoc, ← Category.assoc ((QH).map _), ← (QH).map_comp, limit.pre_pre]
  rfl

private theorem period_fac (i : U.intersections) :
    (periodDescent c Y U).hom ≫ periodProjection c Y U i =
    (periodChange c).map (siteToOmega coverComparison coverModel Y ≫
      (QH).map (limit.π (etaleOmega coverModel Y).val ((charts Y U).obj i))) := by
  have h : (periodDescent c Y U).hom =
      (periodChange c).map (siteToOmega coverComparison coverModel Y) ≫
      (periodChange c).map ((QH).map (limit.pre (etaleOmega coverModel Y).val (charts Y U))) ≫
      (periodCoverModel c Y U).hom := by
    change (periodChange c).map (habiroDescent coverComparison coverModel Y U).hom = _
    erw [habiro_fac, Functor.map_comp, (periodChange c).map_comp ((QH).map (limit.pre _ _))]
    rfl
  erw [periodProjection, h, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← (periodChange c).map_comp ((QH).map (limit.pre _ _)), ← (QH).map_comp,
    limit.pre_π, ← (periodChange c).map_comp]
  rfl

variable (A : SmoothZ) (V : FiniteAffines (Sp(A)).obj)

/-- Every Taylor projection is the actual Zariski restriction. -/
theorem taylorDescent_restrict (i : V.intersections) :
    (taylorDescent c A V).hom ≫ periodProjection c Sp(A) V i =
    (taylorOverPeriod c).map (periodRestriction A V i) ≫ (taylorOnCover c Sp(A) V).hom.app i := by
  have h : (affineSite A).hom ≫ siteToOmega coverComparison coverModel Sp(A) =
      (fromAffine A).hom := by
    simp [affineSite]
  change ((periodTaylor c).inv.app A ≫ (periodChange c).map (affineSite A).hom ≫
      (periodDescent c Sp(A) V).hom) ≫ _ =
    _ ≫ (periodTaylor c).inv.app ((rings Sp(A) V).obj i) ≫
      (periodChange c).map ((onIntersections Sp(A) V).hom.app i)
  erw [Category.assoc, Category.assoc ((periodChange c).map (affineSite A).hom),
    period_fac, ← (periodChange c).map_comp ((affineSite A).hom), ← Category.assoc
    (affineSite A).hom, h, fromAffine_fac, (periodChange c).map_comp (qOmega.map _)]
  erw [← Category.assoc ((taylorOverPeriod c).map _), (periodTaylor c).inv.naturality,
    Functor.comp_map, Category.assoc ((periodTaylor c).inv.app A)]
  rfl

/-- Every projection on the q-crystalline side is induced by the
corresponding localization of the smooth algebra. -/
theorem qDescent_restrict (i : V.intersections) :
    (qDescent c A V).hom ≫ periodProjection c Sp(A) V i =
    (qSections (.period c)).map (periodRestriction A V i) ≫ (qOnCover c Sp(A) V).hom.app i := by
  change ((taylorQ c).inv.app A ≫ (taylorDescent c A V).hom) ≫ _ =
    _ ≫ (taylorQ c).inv.app ((rings Sp(A) V).obj i) ≫ (taylorOnCover c Sp(A) V).hom.app i
  rw [Category.assoc, taylorDescent_restrict]
  erw [← Category.assoc ((qSections _).map _), (taylorQ c).inv.naturality,
    Category.assoc ((taylorQ c).inv.app A)]

end Projections

section Exact

-- Corestrict completion and use the left adjoint of the triangulated
-- inclusion, as in StacksFrontier's CechReflectionTriangulated.
section
variable (A : Type) [CommRing A] {r : ℕ} (b : Fin r → A)
local notation "P₀" => Dualizing.derivedCompleteProperty A (Ideal.span (Set.range b))
local notation "T₀" => derivedCompletionFunctor A b

private theorem in_complete (K : DerivedCategory (ModuleCat.{0} A)) :
    (P₀) ((T₀).obj K) := (derivedCompletion_isReflection A b).1 K

private def completeAdj : (P₀).lift T₀ (in_complete A b) ⊣ (P₀).ι :=
  Dualizing.reflectionAdjunctionOfUniversal _ _ (derivedCompletionUnit A b)
    (in_complete A b) (derivedCompletion_isReflection A b).2

@[instance_reducible] private def periodCommShift : (T₀).CommShift ℤ :=
  letI := (completeAdj A b).leftAdjointCommShift ℤ
  show ((P₀).lift T₀ (in_complete A b) ⋙ (P₀).ι).CommShift ℤ from inferInstance

attribute [local instance] periodCommShift

private theorem periodTriangulated : (T₀).IsTriangulated :=
  letI := (completeAdj A b).leftAdjointCommShift ℤ
  letI := (completeAdj A b).commShift_of_rightAdjoint ℤ
  letI := (completeAdj A b).isTriangulated_leftAdjoint
  show ((P₀).lift T₀ (in_complete A b) ⋙ (P₀).ι).IsTriangulated from inferInstance
end

attribute [local instance] periodCommShift periodTriangulated

private theorem scalar_exact {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    {n : ℕ} (b : Fin n → B) :
    let F := (totalDerivedExtensionScalars.{0,0,0} g).functor ⋙
      derivedCompletionFunctor B b ⋙ (ModuleCat.uliftFunctor.{1,0} B).mapDerivedCategory
    ∃ _ : F.CommShift ℤ, F.IsTriangulated := by
  dsimp only
  exact ⟨inferInstance, inferInstance⟩
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic globalNonunit globalComplete
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)

/-- Exactness ensures that finite gluing triangles survive the completed
change of coefficients, including the universe lift to the small site. -/
theorem periodChange_exact :
    ∃ _ : (periodChange c).CommShift ℤ, (periodChange c).IsTriangulated :=
  scalar_exact ((periodBase p.val c.C c.ε c.roots).comp taylor)
    ![(p.val : W), xi p.val c.C c.ε c.roots]

end Exact

section Site

open CoverDiagram
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "RD(" N ")" => Functor.mapDerivedCategory
  (ModuleCat.restrictScalars (habiroToD N) : ModuleCat D(N) ⥤ ModH)
variable {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Base(N)) (hg : Smooth g) (U : FiniteAffines Y)

/-- Compare the D-linear homotopy limit with the period model by
the change-of-model isomorphism of the completed site. -/
def periodFromD :
    (periodChange c).obj ((RD(N)).obj (Rlim (coverSections g hg U))) ≅
      periodCover c (smoothScheme g hg) (asSmooth g hg U) :=
  (periodChange c).mapIso ((descentUnderlying g hg U).symm ≪≫
    habiroDescent coverComparison coverModel (smoothScheme g hg) (asSmooth g hg U))

/-- Compatibility with the specified D-linear site descent after its
scalar unit and restriction to the Habiro ring. -/
theorem periodDescent_siteDescent :
    (periodChange c).map (siteDUnit g hg ≫ (RD(N)).map (siteDescent g hg U).hom) ≫
      (periodFromD c g hg U).hom =
    (periodDescent c (smoothScheme g hg) (asSmooth g hg U)).hom := by
  rw [siteDescent_unit]
  exact ((periodChange c).map_comp _ _).symm.trans
    (congrArg (periodChange c).map ((descentUnderlying g hg U).hom_inv_id_assoc _))


private theorem compare_squares {C : Type*} [Category* C] {A B D A' B' D' : C}
    (i : A ≅ B) (j : A ≅ D) (i' : A' ≅ B') (j' : A' ≅ D')
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'}
    (h : a ≫ i'.hom = i.hom ≫ b) (k : a ≫ j'.hom = j.hom ≫ d) :
    b ≫ (i'.symm ≪≫ j').hom = (i.symm ≪≫ j).hom ≫ d := by
  apply (cancel_epi i.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← h, Iso.hom_inv_id,
    Category.id_comp]
  rw [Category.assoc a i'.hom i'.inv, Iso.hom_inv_id, Category.comp_id, k]

/-- The comparison with D-linear descent commutes with substitution on
the two simultaneous resolutions, including changes of covering. -/
theorem periodFromD_natural {X₁ Y₁ : Over Base(N)} (s : Smooth X₁.hom) (t : Smooth Y₁.hom)
    (f : X₁ ⟶ Y₁) {V : FiniteAffines X₁.left} {U : FiniteAffines Y₁.left}
    (r : Refinement V U f.left) :
    (periodChange c).map ((RD(N)).map (coverPullback s t f r)) ≫
        (periodFromD c X₁.hom s V).hom =
      (periodFromD c Y₁.hom t U).hom ≫
        periodCoverPull c (ObjectProperty.homMk f.left :
          smoothScheme X₁.hom s ⟶ smoothScheme Y₁.hom t) r := by
  let a : smoothScheme X₁.hom s ⟶ smoothScheme Y₁.hom t := ObjectProperty.homMk f.left
  have h := compare_squares (descentUnderlying Y₁.hom t U)
    (habiroDescent coverComparison coverModel _ (asSmooth Y₁.hom t U))
    (descentUnderlying X₁.hom s V)
    (habiroDescent coverComparison coverModel _ (asSmooth X₁.hom s V))
    (descentUnderlying_natural s t f r) (habiroDescent_natural coverComparison coverModel a r)
  exact ((periodChange c).map_comp _ _).symm.trans ((congrArg (periodChange c).map h).trans
    ((periodChange c).map_comp _ _))

end Site

section Gluing

open PeriodCoverLimits Pretriangulated
variable (Y : SmSch) (U : FiniteAffines Y.obj)

/-- Sections on a subdiagram closed under further intersections. -/
@[expose] def periodPiece (s : Set U.intersections) : DP :=
  (periodChange c).obj ((QH).obj (limit (incl s ⋙ resolved coverModel Y U)))

/-- The complete intersection poset gives precisely the model used in
both descent isomorphisms. -/
def periodPiece_all : periodCover c Y U ≅ periodPiece c Y U Set.univ :=
  (periodCoverModel c Y U).symm ≪≫ (periodChange c).mapIso
    ((QH).mapIso (@asIso _ _ _ _ _ (PeriodCoverLimits.all (resolved coverModel Y U))))

/-- On a principal upper subset gluing gives the corresponding value. -/
def periodPiece_first (i : U.intersections) :
    periodPiece c Y U (Set.Ici i) ≅ (periodDiagram c Y U).obj i :=
  (periodChange c).mapIso ((QH).mapIso
    (@asIso _ _ _ _ _ (PeriodCoverLimits.first (resolved coverModel Y U) i)))

/-- The empty diagram has zero total complex, also after changing coefficients. -/
theorem periodPiece_empty : IsZero (periodPiece c Y U ∅) := by
  obtain ⟨e, he⟩ := periodChange_exact c
  exact (periodChange c).map_isZero ((QH).map_isZero
    (PeriodCoverLimits.empty (resolved coverModel Y U)))

/-- The termwise injectivity needed here is injectivity of a diagram,
including its transition maps. -/
theorem periodResolution_injective (n : ℤ) :
    Injective (resolved coverModel Y U ⋙ HomologicalComplex.eval ModH (.up ℤ) n) :=
  injective_resolution (zariskiOmega coverModel Y) U n

/-- Mayer–Vietoris after the completed change of coefficients. For every
pair of upper subsets the three terms are sections on their union, the
direct sum of the two pieces and sections on their intersection. The
arrows are restriction and difference of restrictions. Together with the
empty and principal cases this computes gluing on finite unions. -/
theorem periodPiece_mayerVietoris :
    ∃ _ : (periodChange c).CommShift ℤ, ∀ {s t : Set U.intersections}
      (hs : IsUpperSet s) (ht : IsUpperSet t),
      (periodChange c).mapTriangle.obj (DerivedCategory.triangleOfSES
        (PeriodCoverLimits.shortExact (resolved coverModel Y U)
          (periodResolution_injective Y U) hs ht)) ∈ distinguishedTriangles := by
  obtain ⟨e, he⟩ := periodChange_exact c
  exact ⟨e, fun {_ _} hs ht => (periodChange c).map_distinguished _
    (DerivedCategory.triangleOfSES_distinguished _)⟩

end Gluing


section Distinguished

open PrimeSpectrum
local notation "Sp(" A ")" => smoothSpec.obj (op A)

private theorem basic_meet {R : Type} [CommRing R] {I : Type} [Finite I]
    (a : I → R) (s : Set I) :
    ∃ g : R, (⨅ i : s, basicOpen (a i)) = basicOpen g ∧ ∀ i ∈ s, a i ∣ g := by
  simp only [iInf_subtype]
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty => exact ⟨1, by simp [basicOpen_one], by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨g, hg, h⟩ := ih
    refine ⟨a i * g, ?_, ?_⟩
    · rw [iInf_insert, hg, basicOpen_mul]
    · intro j hj
      rcases Set.mem_insert_iff.mp hj with rfl | hjs
      · exact dvd_mul_right ..
      · exact dvd_mul_of_dvd_right (h j hjs) _

private theorem basic_standard (R : CommRingCat) (f : R)
    (h : @Algebra.IsStandardSmooth ℤ (Localization.Away f) _ _ (Ring.toIntAlgebra _)) :
    Algebra.IsStandardSmooth ℤ Γ(Spec R, basicOpen f) := by
  have h' : Algebra.IsStandardSmooth ℤ (Localization.Away f) := by
    exact (congrArg (fun a : Algebra ℤ (Localization.Away f) =>
      @Algebra.IsStandardSmooth ℤ (Localization.Away f) _ _ a)
      (Subsingleton.elim (Ring.toIntAlgebra _) inferInstance)).mp h
  let T := (Spec.structureSheaf R).obj.obj (op (basicOpen f))
  let e := IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) T
  exact Algebra.IsStandardSmooth.of_algEquiv (e.restrictScalars ℤ)

/-- The finite distinguished cover as an input to scheme descent. Its
actual chart rings on *all* nonempty families are standard smooth and
admit period presentations. This includes zero rings at empty opens. -/
theorem exists_periodBasis_affines (A : SmoothZ) :
    ∃ U : FiniteAffines (Sp(A)).obj,
      (∀ i, ∃ f : A.obj, U.opens i = basicOpen f) ∧
      ∀ i : U.intersections, Algebra.IsStandardSmooth ℤ ((rings Sp(A) U).obj i).obj ∧
        ∃ B : PeriodBasis, B.A = (rings Sp(A) U).obj i := by
  obtain ⟨s, hs, hstd⟩ := exists_periodBasis_cover A
  have hc (x : PrimeSpectrum A.obj) : ∃ f : s, x ∈ basicOpen f.val := by
    by_contra! hn
    have hle : Ideal.span (s : Set A.obj) ≤ x.asIdeal :=
      Ideal.span_le.mpr fun f hf => by simpa using hn ⟨f, hf⟩
    exact x.isPrime.ne_top (top_unique (hs ▸ hle))
  let U : FiniteAffines (Spec A.obj) := ⟨inferInstance, ↥s, fun i => basicOpen i.val,
    fun i => IsAffineOpen.Spec_basicOpen _, hc⟩
  refine ⟨U, fun i => ⟨i.val, rfl⟩, fun i => ?_⟩
  obtain ⟨g, hg, hd⟩ := basic_meet (fun j : ↥s => j.val) (i.val : Set ↥s)
  obtain ⟨j, hj⟩ := i.property
  have hm : U.meet i = basicOpen g := hg
  suffices h : Algebra.IsStandardSmooth ℤ Γ(Spec A.obj, U.meet i) from
    ⟨h, periodBasis_of_standardSmooth _ h⟩
  rw [hm]
  exact basic_standard A.obj g (hstd j.val j.property g (hd j hj)).1

end Distinguished

section Refinements

variable {X Y Z : SmSch} {U : FiniteAffines Y.obj} {V : FiniteAffines X.obj}
  {T : FiniteAffines Z.obj} (f : X ⟶ Y) (r : Refinement V U f.hom)

/-- The total pullback is independent of the choice of refinement. -/
theorem periodCoverPull_eq (s : Refinement V U f.hom) :
    periodCoverPull c f r = periodCoverPull c f s := by
  apply (cancel_epi (periodDescent c Y U).hom).mp
  rw [← periodDescent_natural, ← periodDescent_natural]

/-- Replacing a cover by a finer cover does not change its total complex. -/
theorem periodCoverPull_isIso {W : FiniteAffines Y.obj} (s : Refinement W U (𝟙 Y.obj)) :
    IsIso (periodCoverPull c (𝟙 Y) s) := by
  rw [← isIso_comp_left_iff (periodDescent c Y U).hom, ← periodDescent_natural,
    PairedSite.completedPullback_id]
  erw [DerivedCategory.Plus.ι.map_id, (periodChange c).map_id, Category.id_comp]
  exact (periodDescent c Y W).isIso_hom

/-- Pullback composes for maps between different schemes. -/
theorem periodCoverPull_comp (g : Y ⟶ Z) (s : Refinement U T g.hom) :
    periodCoverPull c (f ≫ g) (r.comp s) =
      periodCoverPull c g s ≫ periodCoverPull c f r := by
  apply (cancel_epi (periodDescent c Z T).hom).mp
  refine (periodDescent_natural c (f ≫ g) (r.comp s)).symm.trans ?_
  rw [PairedSite.completedPullback_comp, DerivedCategory.Plus.ι.map_comp,
    (periodChange c).map_comp (DerivedCategory.Plus.ι.map (completedPullback g))]
  erw [Category.assoc, periodDescent_natural c f r, ← Category.assoc,
    periodDescent_natural c g s, Category.assoc (periodDescent c Z T).hom]

/-- On every projection the total pullback is induced by the map of
intersection complexes. This also identifies the restrictions after a
change of covering with the Taylor and q-crystalline substitutions. -/
theorem periodProjection_natural (i : V.intersections) :
    periodCoverPull c f r ≫ periodProjection c X V i =
      periodProjection c Y U (r.reindex.obj i) ≫
        (periodChange c).map ((QH).map ((resolvedPull coverModel f r).app i)) := by
  let a := limit.pre (resolved coverModel Y U) r.reindex ≫ limMap (resolvedPull coverModel f r)
  have h : (periodCoverModel c Y U).hom ≫ periodCoverPull c f r =
      (periodChange c).map ((QH).map a) ≫ (periodCoverModel c X V).hom := by
    have e := CoverDiagram.naturality r.reindex (FiniteAffines.bounded (zariskiOmega coverModel Y) U)
      (FiniteAffines.bounded (zariskiOmega coverModel X) V) (resolvedPull coverModel f r)
    exact ((periodChange c).map_comp _ _).symm.trans ((congrArg (periodChange c).map e).trans
      ((periodChange c).map_comp _ _))
  have k : a ≫ limit.π (resolved coverModel X V) i =
      limit.π (resolved coverModel Y U) (r.reindex.obj i) ≫ (resolvedPull coverModel f r).app i := by
    unfold a
    rw [Category.assoc, limMap_π, limit.pre_π_assoc]
  apply (cancel_epi (periodCoverModel c Y U).hom).mp
  erw [← Category.assoc, h, Category.assoc, ← Category.assoc (periodCoverModel c Y U).hom]
  unfold periodProjection
  erw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  exact ((periodChange c).map_comp _ _).symm.trans ((congrArg (periodChange c).map
    (((QH).map_comp _ _).symm.trans ((congrArg (QH).map k).trans ((QH).map_comp _ _)))).trans
      ((periodChange c).map_comp _ _))

end Refinements

/-- Retain the actual smooth algebra in the conclusion of the regular
presentation calculation. In particular this applies to the constant
lift of a very small chart. -/
theorem regularPresentation_of_standardSmooth (B : Type) [CommRing B] [Algebra S B]
    (hs : Algebra.IsStandardSmooth S B) :
    ∃ (n : ℕ) (U : ToricPresentation n B), Nonempty (Equations U) := by
  classical
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := hs.out
  obtain ⟨U, hU⟩ := standard_away
    (P.reindex (Finite.equivFin ι).symm (Finite.equivFin σ).symm)
  exact ⟨_, U, hU⟩

end Masullo.Foundations.PrismaticSite
