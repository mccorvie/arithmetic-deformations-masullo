module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# A separating generator and simultaneous root assignments

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for the finite étale
splitting step. We use the product of the derivatives at the ordered roots as
the signed discriminant. On its unit locus, interpolation and faithfully flat
descent identify the algebra with the polynomial quotient. The coordinate
idempotents of that quotient give principal opens on which all chosen roots
are fixed simultaneously.
-/

public section
noncomputable section

open Polynomial TensorProduct
namespace Masullo.Foundations.PrismaticSite.AOmega.Andre.Generate

variable {R B W U : Type} [CommRing R] [CommRing B] [CommRing W] [CommRing U]
  [Algebra R B] [Algebra R W] [Algebra R U] {r : ℕ}

section Interpolation

variable {Q : U[X]} {a : Fin r → U}

private theorem root_eval (split : Q = ∏ i, (X - C (a i))) (i : Fin r) :
    Q.eval (a i) = 0 := by
  rw [split, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private theorem other_eval (a : Fin r → U) {i j : Fin r} (h : j ≠ i) :
    eval (a j) (∏ k ∈ Finset.univ.erase i, (X - C (a k))) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩) (by simp)

private theorem derivative_eval (split : Q = ∏ i, (X - C (a i))) (i : Fin r) :
    Q.derivative.eval (a i) = ∏ j ∈ Finset.univ.erase i, (a i - a j) := by
  rw [split, derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single_of_mem i
    (Finset.mem_univ i)]
  · simp only [derivative_X_sub_C, mul_one, eval_prod, eval_sub, eval_X, eval_C]
  · intro j _ h
    rw [eval_mul, other_eval a h.symm, zero_mul]

private theorem interpolate (sep : Pairwise fun i j => IsUnit (a i - a j))
    (v : Fin r → U) : ∃ p : U[X], ∀ i, p.eval (a i) = v i := by
  have hu (i : Fin r) : IsUnit (∏ j ∈ Finset.univ.erase i, (a i - a j)) :=
    IsUnit.prod_iff.mpr fun j hj => sep (Finset.mem_erase.mp hj).1.symm
  refine ⟨∑ i, C (v i * ↑(hu i).unit⁻¹) * ∏ j ∈ Finset.univ.erase i, (X - C (a j)), ?_⟩
  intro i
  rw [eval_finsetSum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, mul_assoc]
    exact (congrArg (v i * ·) (hu i).unit.inv_val).trans (mul_one _)
  · intro j _ h
    rw [eval_mul, other_eval a h.symm, mul_zero]

private theorem coord_mk (f : AdjoinRoot Q →ₐ[U] (Fin r → U))
    (hf : f (AdjoinRoot.root Q) = a) (p : U[X]) (i : Fin r) :
    f (AdjoinRoot.mk Q p) i = p.eval (a i) := by
  let g := (Pi.evalAlgHom U (fun _ : Fin r => U) i).comp f
  have hg : g (AdjoinRoot.root Q) = a i := congrFun hf i
  rw [← AdjoinRoot.aeval_eq]
  change g _ = _
  rw [← aeval_algHom_apply, hg, coe_aeval_eq_eval]

private theorem eval_bijective (split : Q = ∏ i, (X - C (a i)))
    (sep : Pairwise fun i j => IsUnit (a i - a j))
    (f : AdjoinRoot Q →ₐ[U] (Fin r → U)) (hf : f (AdjoinRoot.root Q) = a) :
    Function.Bijective f := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.mk_eq_zero, split]
    refine Fintype.prod_dvd_of_coprime
      (fun i j hij => isCoprime_X_sub_C_of_isUnit_sub (sep hij)) fun i => ?_
    apply dvd_iff_isRoot.mpr
    change p.eval (a i) = 0
    rw [← coord_mk f hf, hx, Pi.zero_apply]
  · intro v
    obtain ⟨p, hp⟩ := interpolate sep v
    exact ⟨AdjoinRoot.mk Q p, funext fun i => (coord_mk f hf p i).trans (hp i)⟩

private theorem eval_root (ha : Q = ∏ i, (X - C (a i))) :
    aeval a Q = 0 := by
  funext i
  let g := Pi.evalAlgHom U (fun _ : Fin r => U) i
  change g (aeval a Q) = 0
  rw [← aeval_algHom_apply, coe_aeval_eq_eval]
  exact root_eval ha i

private theorem crt (split : Q = ∏ i, (X - C (a i)))
    (sep : Pairwise fun i j => IsUnit (a i - a j)) :
    ∃ e : AdjoinRoot Q ≃ₐ[U] (Fin r → U), e (AdjoinRoot.root Q) = a := by
  let f := AdjoinRoot.liftAlgHom Q (Algebra.ofId U (Fin r → U)) a (eval_root split)
  have hf : f (AdjoinRoot.root Q) = a :=
    AdjoinRoot.liftAlgHom_root _ (Algebra.ofId U (Fin r → U)) a (eval_root split)
  exact ⟨AlgEquiv.ofBijective f (eval_bijective split sep f hf), hf⟩

end Interpolation

section Descent

private theorem adjoin_base (P : R[X]) :
    ∃ e : W ⊗[R] AdjoinRoot P ≃ₐ[W] AdjoinRoot (P.map (algebraMap R W)),
      e (1 ⊗ₜ[R] AdjoinRoot.root P) = AdjoinRoot.root _ := by
  let f := Algebra.TensorProduct.rid R W W
  let g : R →ₐ[R] W ⊗[R] R := Algebra.TensorProduct.includeRight
  have h : Associated ((P.map g.toRingHom).map f) (P.map (algebraMap R W)) := by
    apply Associated.of_eq
    rw [Polynomial.map_map]
    congr 1
    ext x
    change f (1 ⊗ₜ[R] x) = _
    simp [f, Algebra.smul_def]
  refine ⟨(AdjoinRoot.tensorAlgEquiv P _ rfl).trans (AdjoinRoot.mapAlgEquiv f _ _ h), ?_⟩
  rw [AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root]
  exact AdjoinRoot.map_root _ _ _ h.symm.dvd

private theorem descend [Module.FaithfullyFlat R W]
    {P : R[X]} {a : Fin r → W}
    (e : W ⊗[R] B ≃ₐ[W] (Fin r → W))
    (split : P.map (algebraMap R W) = ∏ i, (X - C (a i)))
    (sep : Pairwise fun i j => IsUnit (a i - a j))
    (f : AdjoinRoot P →ₐ[R] B) (hf : e (1 ⊗ₜ[R] f (AdjoinRoot.root P)) = a) :
    Function.Bijective f := by
  obtain ⟨c, hc⟩ := adjoin_base (W := W) P
  let g := Algebra.TensorProduct.map (AlgHom.id W W) f
  let t := e.toAlgHom.comp (g.comp c.symm.toAlgHom)
  have ht : t (AdjoinRoot.root _) = a := by
    rw [← hc]
    change e (g (c.symm (c _))) = a
    rw [c.symm_apply_apply]
    exact hf
  have hb := eval_bijective split sep t ht
  have hg : Function.Bijective g := by
    have he : ⇑g = e.symm ∘ t ∘ c := by
      funext x
      change g x = e.symm (e (g (c.symm (c x))))
      rw [c.symm_apply_apply, e.symm_apply_apply]
    rw [he]
    exact e.symm.bijective.comp (hb.comp c.bijective)
  exact (LinearMap.baseChange_bijective_iff R _ (A := W) (f := f.toLinearMap)).mp hg

private theorem sep_of_prod {a : Fin r → W}
    (h : IsUnit (∏ i, ∏ j ∈ Finset.univ.erase i, (a i - a j))) :
    Pairwise fun i j => IsUnit (a i - a j) := by
  intro i j hij
  exact IsUnit.prod_iff.mp (IsUnit.prod_iff.mp h i (Finset.mem_univ i)) j
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. A separating element generates the algebra.
The split polynomial and signed discriminant formulas suffice, even without a separate
degree or monicity hypothesis. -/
theorem lift_bijective [Module.FaithfullyFlat R W]
    {P : R[X]} {δ : R} {y : B} (hy : aeval y P = 0)
    (e : W ⊗[R] B ≃ₐ[W] (Fin r → W))
    (split : P.map (algebraMap R W) = ∏ i, (X - C (e (1 ⊗ₜ[R] y) i)))
    (disc : algebraMap R W δ =
      ∏ i, ∏ j ∈ Finset.univ.erase i, (e (1 ⊗ₜ[R] y) i - e (1 ⊗ₜ[R] y) j))
    (hδ : IsUnit δ) :
    Function.Bijective (AdjoinRoot.liftAlgHom P (Algebra.ofId R B) y hy) := by
  refine descend e split (sep_of_prod (disc ▸ hδ.map (algebraMap R W))) _ ?_
  exact congrArg (fun b => e (1 ⊗ₜ[R] b)) (AdjoinRoot.liftAlgHom_root P (Algebra.ofId R B) y hy)

end Descent

section Transport

variable {V : Type} [CommRing V] [Algebra R V] [Algebra W V] [Algebra U V]
  [IsScalarTower R W V] [IsScalarTower R U V]

private theorem transport {P : R[X]} {δ : R} {w : Fin r → W}
    (split : P.map (algebraMap R W) = ∏ i, (X - C (w i)))
    (disc : algebraMap R W δ = ∏ i, ∏ j ∈ Finset.univ.erase i, (w i - w j))
    (hδ : IsUnit (algebraMap R U δ)) :
    (P.map (algebraMap R U)).map (algebraMap U V) =
        ∏ i, (X - C (algebraMap W V (w i))) ∧
      Pairwise fun i j => IsUnit (algebraMap W V (w i) - algebraMap W V (w j)) := by
  constructor
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R U V,
      IsScalarTower.algebraMap_eq R W V, ← Polynomial.map_map, split]
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  · have h := hδ.map (algebraMap U V)
    rw [← IsScalarTower.algebraMap_apply R U V, IsScalarTower.algebraMap_apply R W V,
      disc] at h
    simp only [map_prod, map_sub] at h
    exact sep_of_prod h

private theorem transport_equiv (e : W ⊗[R] B ≃ₐ[W] (Fin r → W)) (y : B) :
    ∃ t : V ⊗[U] (U ⊗[R] B) ≃ₐ[V] (Fin r → V),
      t (1 ⊗ₜ[U] (1 ⊗ₜ[R] y)) = fun i => algebraMap W V (e (1 ⊗ₜ[R] y) i) := by
  refine ⟨(Algebra.TensorProduct.cancelBaseChange R U V V B).trans <|
    (Algebra.TensorProduct.cancelBaseChange R W V V B).symm.trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl : V ≃ₐ[V] V) e).trans <|
    Algebra.TensorProduct.piScalarRight W V V (Fin r), ?_⟩
  funext i
  simp only [AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_tmul, map_one,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.piScalarRight_tmul_apply, Algebra.smul_def, mul_one]

private theorem unit_mk {Q : V[X]} {w : Fin r → V}
    (split : Q = ∏ i, (X - C (w i)))
    (sep : Pairwise fun i j => IsUnit (w i - w j)) :
    IsUnit (AdjoinRoot.mk Q Q.derivative) := by
  obtain ⟨e, he⟩ := crt split sep
  apply isUnit_of_map_unit e
  apply Pi.isUnit_iff.mpr
  intro i
  change IsUnit (e.toAlgHom _ i)
  rw [coord_mk e.toAlgHom he, derivative_eval split]
  exact IsUnit.prod_iff.mpr fun j hj => sep (Finset.mem_erase.mp hj).1.symm

private theorem reflect_mk [Module.FaithfullyFlat U V] {Q : U[X]}
    (h : IsUnit (AdjoinRoot.mk (Q.map (algebraMap U V))
      (Q.derivative.map (algebraMap U V)))) :
    IsUnit (AdjoinRoot.mk Q Q.derivative) := by
  obtain ⟨c, hc⟩ := adjoin_base (W := V) Q
  apply isUnit_of_map_unit (algebraMap (AdjoinRoot Q) (AdjoinRoot Q ⊗[U] V))
  apply isUnit_of_map_unit (Algebra.TensorProduct.comm U (AdjoinRoot Q) V)
  apply isUnit_of_map_unit c
  let g : AdjoinRoot Q →ₐ[U] V ⊗[U] AdjoinRoot Q := Algebra.TensorProduct.includeRight
  change IsUnit (c (g (AdjoinRoot.mk Q Q.derivative)))
  rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
  change IsUnit ((c.restrictScalars U) (aeval (g (AdjoinRoot.root Q)) Q.derivative))
  rw [← aeval_algHom_apply]
  change IsUnit (aeval (c (1 ⊗ₜ[U] AdjoinRoot.root Q)) Q.derivative)
  rw [hc, AdjoinRoot.aeval_eq_of_algebra]
  exact h

end Transport

section Discriminant

variable [Module.FaithfullyFlat R W] {P : R[X]} {δ : R} {w : Fin r → W}

/-- Paper: Complete I.3.5.3.1, pp. 102–103. On the discriminant open the derivative
is a unit modulo the polynomial, whether or not the polynomial splits over the base. -/
theorem derivative_unit
    (split : P.map (algebraMap R W) = ∏ i, (X - C (w i)))
    (disc : algebraMap R W δ = ∏ i, ∏ j ∈ Finset.univ.erase i, (w i - w j))
    (hδ : IsUnit (algebraMap R U δ)) :
    IsUnit (AdjoinRoot.mk (P.map (algebraMap R U)) (P.derivative.map (algebraMap R U))) := by
  let := Algebra.TensorProduct.rightAlgebra (R := R) (A := U) (B := W)
  obtain ⟨ht, hs⟩ := transport (V := U ⊗[R] W) split disc hδ
  rw [← derivative_map]
  apply reflect_mk (V := U ⊗[R] W)
  rw [← derivative_map]
  exact unit_mk ht hs

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The derivative evaluates to a unit at
every root in the new base. -/
theorem derivative_unit_at_root
    (split : P.map (algebraMap R W) = ∏ i, (X - C (w i)))
    (disc : algebraMap R W δ = ∏ i, ∏ j ∈ Finset.univ.erase i, (w i - w j))
    (hδ : IsUnit (algebraMap R U δ)) {x : U} (hx : aeval x P = 0) :
    IsUnit (aeval x P.derivative) := by
  have hz : aeval x (P.map (algebraMap R U)) = 0 := (aeval_map_algebraMap U x P).trans hx
  let f := AdjoinRoot.liftAlgHom _ (Algebra.ofId U U) x hz
  have hf : f (AdjoinRoot.root _) = x :=
    AdjoinRoot.liftAlgHom_root _ (Algebra.ofId U U) x hz
  have h := (derivative_unit split disc hδ).map f
  rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, hf, aeval_map_algebraMap] at h
  exact h

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Every ordering of the linear factors
over the discriminant open has pairwise unit differences. -/
theorem root_differences
    (split : P.map (algebraMap R W) = ∏ i, (X - C (w i)))
    (disc : algebraMap R W δ = ∏ i, ∏ j ∈ Finset.univ.erase i, (w i - w j))
    (hδ : IsUnit (algebraMap R U δ)) {a : Fin r → U}
    (ha : P.map (algebraMap R U) = ∏ i, (X - C (a i))) :
    Pairwise fun i j => IsUnit (a i - a j) := by
  intro i j hij
  have hz : aeval (a i) P = 0 := by rw [← eval_map_algebraMap, root_eval ha]
  have h := derivative_unit_at_root split disc hδ hz
  rw [← eval_map_algebraMap, ← derivative_map, derivative_eval ha] at h
  exact IsUnit.prod_iff.mp h j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)

end Discriminant

section Splitting

variable [Module.FaithfullyFlat R W] {P : R[X]} {δ : R} {y : B} {a : Fin r → U}

/-- Paper: Complete I.3.5.3.1, pp. 102–103. A polynomial relation persists after
extension of scalars. -/
theorem tensor_root (U : Type) [CommRing U] [Algebra R U] (hy : aeval y P = 0) :
    aeval (1 ⊗ₜ[R] y : U ⊗[R] B) (P.map (algebraMap R U)) = 0 := by
  rw [aeval_map_algebraMap]
  let g : B →ₐ[R] U ⊗[R] B := Algebra.TensorProduct.includeRight
  change aeval (g y) P = 0
  rw [aeval_algHom_apply, hy, map_zero]

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The element generates after any
base change that makes its discriminant invertible. -/
theorem base_lift_bijective (hy : aeval y P = 0)
    (e : W ⊗[R] B ≃ₐ[W] (Fin r → W))
    (split : P.map (algebraMap R W) = ∏ i, (X - C (e (1 ⊗ₜ[R] y) i)))
    (disc : algebraMap R W δ =
      ∏ i, ∏ j ∈ Finset.univ.erase i, (e (1 ⊗ₜ[R] y) i - e (1 ⊗ₜ[R] y) j))
    (hδ : IsUnit (algebraMap R U δ)) :
    Function.Bijective (AdjoinRoot.liftAlgHom (P.map (algebraMap R U))
      (Algebra.ofId U (U ⊗[R] B)) (1 ⊗ₜ[R] y) (tensor_root U hy)) := by
  let := Algebra.TensorProduct.rightAlgebra (R := R) (A := U) (B := W)
  obtain ⟨ht, hs⟩ := transport (V := U ⊗[R] W) split disc hδ
  obtain ⟨t, he⟩ := transport_equiv (V := U ⊗[R] W) (U := U) e y
  refine descend t ht hs _ ?_
  exact (congrArg (fun b => t (1 ⊗ₜ[U] b)) (AdjoinRoot.liftAlgHom_root _
    (Algebra.ofId U (U ⊗[R] B)) (1 ⊗ₜ[R] y) (tensor_root U hy))).trans he

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Split by writing elements as polynomials
in the generator and evaluating them in the prescribed order of the roots. -/
def splitting (hy : aeval y P = 0)
    (e : W ⊗[R] B ≃ₐ[W] (Fin r → W))
    (split : P.map (algebraMap R W) = ∏ i, (X - C (e (1 ⊗ₜ[R] y) i)))
    (disc : algebraMap R W δ =
      ∏ i, ∏ j ∈ Finset.univ.erase i, (e (1 ⊗ₜ[R] y) i - e (1 ⊗ₜ[R] y) j))
    (hδ : IsUnit (algebraMap R U δ))
    (ha : P.map (algebraMap R U) = ∏ i, (X - C (a i))) :
    U ⊗[R] B ≃ₐ[U] (Fin r → U) :=
  (AlgEquiv.ofBijective _ (base_lift_bijective hy e split disc hδ)).symm.trans
    (AlgEquiv.ofBijective _ (eval_bijective ha (root_differences split disc hδ ha)
      (AdjoinRoot.liftAlgHom _ (Algebra.ofId U (Fin r → U)) a (eval_root ha))
      (AdjoinRoot.liftAlgHom_root _ (Algebra.ofId U (Fin r → U)) a (eval_root ha))))

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The ordered splitting sends the
chosen generator to the given vector of roots. -/
theorem splitting_apply (hy : aeval y P = 0)
    (e : W ⊗[R] B ≃ₐ[W] (Fin r → W))
    (split : P.map (algebraMap R W) = ∏ i, (X - C (e (1 ⊗ₜ[R] y) i)))
    (disc : algebraMap R W δ =
      ∏ i, ∏ j ∈ Finset.univ.erase i, (e (1 ⊗ₜ[R] y) i - e (1 ⊗ₜ[R] y) j))
    (hδ : IsUnit (algebraMap R U δ))
    (ha : P.map (algebraMap R U) = ∏ i, (X - C (a i))) :
    splitting hy e split disc hδ ha (1 ⊗ₜ[R] y) = a := by
  let c := AlgEquiv.ofBijective _ (base_lift_bijective hy e split disc hδ)
  have hc : c.symm (1 ⊗ₜ[R] y) = AdjoinRoot.root _ :=
    c.symm_apply_eq.mpr (AdjoinRoot.liftAlgHom_root _
      (Algebra.ofId U (U ⊗[R] B)) _ (tensor_root U hy)).symm
  let g := AdjoinRoot.liftAlgHom _ (Algebra.ofId U (Fin r → U)) a (eval_root ha)
  change g (c.symm (1 ⊗ₜ[R] y)) = a
  rw [hc]
  exact AdjoinRoot.liftAlgHom_root _ (Algebra.ofId U (Fin r → U)) a (eval_root ha)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The algebra splits over any base
where the polynomial factors into linear factors and the discriminant is a unit. -/
theorem nonempty_splitting (hy : aeval y P = 0)
    (e : W ⊗[R] B ≃ₐ[W] (Fin r → W))
    (split : P.map (algebraMap R W) = ∏ i, (X - C (e (1 ⊗ₜ[R] y) i)))
    (disc : algebraMap R W δ =
      ∏ i, ∏ j ∈ Finset.univ.erase i, (e (1 ⊗ₜ[R] y) i - e (1 ⊗ₜ[R] y) j))
    (hδ : IsUnit (algebraMap R U δ))
    (ha : P.map (algebraMap R U) = ∏ i, (X - C (a i))) :
    Nonempty (U ⊗[R] B ≃ₐ[U] (Fin r → U)) :=
  ⟨splitting hy e split disc hδ ha⟩

end Splitting

section Refinement

private theorem root_partition {Q : U[X]} {a : Fin r → U}
    (ha : Q = ∏ i, (X - C (a i))) (sep : Pairwise fun i j => IsUnit (a i - a j))
    {x : U} (hx : aeval x Q = 0) :
    ∃ d : Fin r → U, ∑ i, d i = 1 ∧
      ∀ i, IsIdempotentElem (d i) ∧ d i * x = d i * a i := by
  obtain ⟨c, hc⟩ := crt ha sep
  let f := (AdjoinRoot.liftAlgHom Q (Algebra.ofId U U) x hx).comp c.symm.toAlgHom
  have hf : f a = x := by
    rw [← hc, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, c.symm_apply_apply]
    exact AdjoinRoot.liftAlgHom_root _ (Algebra.ofId U U) x hx
  let p (i : Fin r) : Fin r → U := Pi.single i 1
  have hp : ∑ i, p i = 1 := by
    funext j
    simp [Finset.sum_apply, p, Pi.single_apply]
  refine ⟨fun i => f (p i), ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [← map_sum, hp, map_one]
  · apply IsIdempotentElem.map _ f
    change p i * p i = p i
    funext j
    by_cases hij : j = i <;> simp [p, hij]
  · have he : p i * a = p i * algebraMap U (Fin r → U) (a i) := by
      funext j
      by_cases hij : j = i <;> simp [p, hij]
    simpa only [map_mul, hf, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      using congrArg f he

private theorem refine_partition {I : Type} [Fintype I] (x : I → U) (a : I → Fin r → U)
    (h : ∀ t, ∃ d : Fin r → U, ∑ i, d i = 1 ∧
      ∀ i, IsIdempotentElem (d i) ∧ d i * x t = d i * a t i) :
    ∃ d : (I → Fin r) → U, Ideal.span (Set.range d) = ⊤ ∧
      ∀ k, IsIdempotentElem (d k) ∧ ∀ t,
        algebraMap U (Localization.Away (d k)) (x t) =
          algebraMap U (Localization.Away (d k)) (a t (k t)) := by
  classical
  choose p hp using h
  let d (k : I → Fin r) := ∏ t, p t (k t)
  have hd : ∑ k, d k = 1 := by
    dsimp only [d]
    rw [← Fintype.prod_sum p]
    exact Finset.prod_eq_one fun t _ => (hp t).1
  refine ⟨d, ?_, fun k => ⟨?_, ?_⟩⟩
  · apply (Ideal.eq_top_iff_one _).mpr
    rw [← hd]
    exact Ideal.sum_mem _ fun k _ => Ideal.subset_span (Set.mem_range_self k)
  · change d k * d k = d k
    dsimp only [d]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ => ((hp t).2 (k t)).1
  · intro t
    let f := algebraMap U (Localization.Away (d k))
    have hu : IsUnit (f (p t (k t))) := by
      have hunit : IsUnit (f (∏ s, p s (k s))) :=
        IsLocalization.Away.algebraMap_isUnit (d k)
      rw [map_prod] at hunit
      exact IsUnit.prod_iff.mp hunit t (Finset.mem_univ t)
    apply hu.mul_right_inj.mp
    rw [← map_mul, ← map_mul, ((hp t).2 (k t)).2]

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Simultaneously assign a root to each
coordinate of finitely many elements. The principal opens are indexed by all
assignments, with idempotent denominators, and may include empty opens. -/
theorem principal_refinement {L : Type} [Fintype L]
    (s : U ⊗[R] B ≃ₐ[U] (Fin r → U)) (z : L → U ⊗[R] B)
    {Q : L → U[X]} (hz : ∀ l, aeval (z l) (Q l) = 0)
    {a : L → Fin r → U} (ha : ∀ l, Q l = ∏ j, (X - C (a l j)))
    (sep : ∀ l, Pairwise fun i j => IsUnit (a l i - a l j)) :
    ∃ d : (L × Fin r → Fin r) → U, Ideal.span (Set.range d) = ⊤ ∧
      ∀ k, IsIdempotentElem (d k) ∧ ∀ l i,
        algebraMap U (Localization.Away (d k)) (s (z l) i) =
          algebraMap U (Localization.Away (d k)) (a l (k (l, i))) := by
  let x (t : L × Fin r) := s (z t.1) t.2
  have hx (t : L × Fin r) : aeval (x t) (Q t.1) = 0 := by
    let g := (Pi.evalAlgHom U (fun _ : Fin r => U) t.2).comp s.toAlgHom
    change aeval (g (z t.1)) _ = 0
    rw [aeval_algHom_apply, hz, map_zero]
  obtain ⟨d, hd, h⟩ := refine_partition x (fun t => a t.1)
    (fun t => root_partition (ha t.1) (sep t.1) (hx t))
  exact ⟨d, hd, fun k => ⟨(h k).1, fun l i => (h k).2 (l, i)⟩⟩

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Apply the simultaneous refinement
using just the splitting formulas over a faithfully flat algebra and the chosen
factorizations over the discriminant open. -/
theorem principal_refinement_of_discriminants [Module.FaithfullyFlat R W]
    {L : Type} [Fintype L]
    (s : U ⊗[R] B ≃ₐ[U] (Fin r → U)) (z : L → U ⊗[R] B)
    {P : L → R[X]} (hz : ∀ l, aeval (z l) (P l) = 0)
    {w : L → Fin r → W} {δ : L → R}
    (split : ∀ l, (P l).map (algebraMap R W) = ∏ i, (X - C (w l i)))
    (disc : ∀ l, algebraMap R W (δ l) = ∏ i, ∏ j ∈ Finset.univ.erase i, (w l i - w l j))
    (hδ : ∀ l, IsUnit (algebraMap R U (δ l))) {a : L → Fin r → U}
    (ha : ∀ l, (P l).map (algebraMap R U) = ∏ j, (X - C (a l j))) :
    ∃ d : (L × Fin r → Fin r) → U, Ideal.span (Set.range d) = ⊤ ∧
      ∀ k, IsIdempotentElem (d k) ∧ ∀ l i,
        algebraMap U (Localization.Away (d k)) (s (z l) i) =
          algebraMap U (Localization.Away (d k)) (a l (k (l, i))) := by
  refine principal_refinement s z (Q := fun l => (P l).map (algebraMap R U)) ?_ ha ?_
  · intro l
    rw [aeval_map_algebraMap, hz]
  · exact fun l => root_differences (split l) (disc l) (hδ l) (ha l)

end Refinement

end Masullo.Foundations.PrismaticSite.AOmega.Andre.Generate
