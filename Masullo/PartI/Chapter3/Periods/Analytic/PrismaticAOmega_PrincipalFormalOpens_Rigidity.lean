module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Chart
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Scalars
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Rigidity_Imports

/-!
# Rigidity of the affine generic fibres

Paper: Complete Theorem I.3.5.3.1, pp. 102–103. The generic fibres `affineGeneric c E` form a functor
on smooth `ℤ`-algebras. A natural family of endomorphisms which fixes the scalars `𝒪_C` is the
identity. The pullback `g` of the variable of the closed unit disc satisfies `g(pT) = p g(T)` and
`g(1) = 1`. This forces `g = T`, and every function of `E` is a pullback of `T`.

* `endomorphism_eq_id`: the rigidity statement.
* `smoothModelRigidIso_eq`: the comparison `smoothModelRigidIso` is given by the period chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens

section Polynomials

open Polynomial
open scoped TensorProduct

private theorem coprime_dvd {A : Type} [CommRing A] (q N j : ℕ) {a : A}
    (h : (q : A) ^ N ∣ a * ((q : A) ^ (j + 1) - 1)) : (q : A) ^ N ∣ a := by
  have hc : IsCoprime ((q : A) ^ N) ((q : A) ^ (j + 1) - 1) :=
    IsCoprime.pow_left ⟨(q : A) ^ j, -1, by ring⟩
  exact hc.dvd_of_dvd_mul_right h

/-- A polynomial `P` over a `q`-torsion-free ring with `P(qX) = qP(X)` and `P(1) = m` modulo powers of `q`
is congruent to `mX`. -/
private theorem polynomial_rigid {A : Type} [CommRing A] (q N m : ℕ) (hq : IsLeftRegular (q : A))
    (P : A[X]) (h₁ : C ((q : A) ^ (N + 1)) ∣ P.comp (C (q : A) * Polynomial.X) - C (q : A) * P)
    (h₂ : (q : A) ^ N ∣ P.eval 1 - m) : C ((q : A) ^ N) ∣ P - C (m : A) * Polynomial.X := by
  have hc (k : ℕ) : (q : A) ^ (N + 1) ∣ P.coeff k * (q : A) ^ k - q * P.coeff k := by
    have h := (C_dvd_iff_dvd_coeff _ _).mp h₁ k
    rwa [coeff_sub, comp_C_mul_X_coeff, coeff_C_mul] at h
  have hk (k : ℕ) (hk : k ≠ 1) : (q : A) ^ N ∣ P.coeff k := by
    rcases k with _ | _ | j
    · refine coprime_dvd q N 0 ((pow_dvd_pow _ N.le_succ).trans ?_)
      have h := hc 0
      rw [← dvd_neg] at h
      exact h.trans (dvd_of_eq (by ring))
    · exact absurd rfl hk
    · refine coprime_dvd q N j ?_
      obtain ⟨b, hb⟩ := hc (j + 2)
      exact ⟨b, hq (by linear_combination hb)⟩
  have hd : C ((q : A) ^ N) ∣ P - C (P.coeff 1) * Polynomial.X := by
    rw [C_dvd_iff_dvd_coeff]
    intro k
    rw [coeff_sub, coeff_C_mul, coeff_X]
    by_cases h : k = 1
    · subst h
      rw [ite_eq_left rfl, mul_one, sub_self]
      exact dvd_zero _
    · rw [ite_eq_right (Ne.symm h), mul_zero, sub_zero]
      exact hk k h
  have he : (q : A) ^ N ∣ P.coeff 1 - m := by
    obtain ⟨Q, hQ⟩ := hd
    have h := congrArg (eval 1) hQ
    rw [eval_sub, eval_mul, eval_C, eval_X, mul_one, eval_mul, eval_C] at h
    have : (q : A) ^ N ∣ P.eval 1 - P.coeff 1 := ⟨_, h⟩
    exact (dvd_sub h₂ this).trans (dvd_of_eq (by ring))
  have e : P - C (m : A) * Polynomial.X = (P - C (P.coeff 1) * Polynomial.X) + C (P.coeff 1 - m) * Polynomial.X := by
    rw [C_sub]
    ring
  rw [e]
  exact dvd_add hd ((map_dvd C he).mul_right Polynomial.X)

private theorem tensor_rigid (A : Type) [CommRing A] (q N m : ℕ) (hq : IsLeftRegular (q : A))
    (y : A ⊗[ℤ] ℤ[X]) (u : ℤ[X] →ₐ[ℤ] ℤ[X]) (hu : u Polynomial.X = (q : ℤ[X]) * Polynomial.X)
    (v : ℤ[X] →ₐ[ℤ] ℤ) (hv : v Polynomial.X = 1)
    (h₁ : (q : A ⊗[ℤ] ℤ[X]) ^ (N + 1) ∣ Algebra.TensorProduct.map (AlgHom.id A A) u y - q * y)
    (h₂ : (q : A ⊗[ℤ] ℤ) ^ N ∣ Algebra.TensorProduct.map (AlgHom.id A A) v y - m) :
    (q : A ⊗[ℤ] ℤ[X]) ^ N ∣
      y - (m : A ⊗[ℤ] ℤ[X]) * ((1 : A) ⊗ₜ[ℤ] (Polynomial.X : ℤ[X])) := by
  let e : A ⊗[ℤ] ℤ[X] ≃ₐ[A] A[X] := (polyEquivTensor' ℤ A).symm
  have he : e ((1 : A) ⊗ₜ[ℤ] (Polynomial.X : ℤ[X])) = Polynomial.X := by
    change (1 : A) • (Polynomial.X : ℤ[X]).map (algebraMap ℤ A) = Polynomial.X
    rw [one_smul, map_X]
  have heu : e (Algebra.TensorProduct.map (AlgHom.id A A) u y) = (e y).comp (C (q : A) * Polynomial.X) := by
    have h : e.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id A A) u) =
        (aeval (C (q : A) * Polynomial.X) : A[X] →ₐ[A] A[X]).comp e.toAlgHom := by
      apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
      apply Polynomial.algHom_ext
      change e ((1 : A) ⊗ₜ[ℤ] u Polynomial.X) = aeval (C (q : A) * Polynomial.X) (e ((1 : A) ⊗ₜ[ℤ] (Polynomial.X : ℤ[X])))
      rw [he, aeval_X, hu, ← nsmul_eq_mul, TensorProduct.tmul_smul, map_nsmul, he, nsmul_eq_mul,
        C_eq_natCast]
    exact DFunLike.congr_fun h y
  have hev : Algebra.TensorProduct.rid ℤ A A (Algebra.TensorProduct.map (AlgHom.id A A) v y) =
      (e y).eval 1 := by
    have h : (Algebra.TensorProduct.rid ℤ A A).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id A A) v) =
        (aeval (1 : A) : A[X] →ₐ[A] A).comp e.toAlgHom := by
      apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
      apply Polynomial.algHom_ext
      change Algebra.TensorProduct.rid ℤ A A ((1 : A) ⊗ₜ[ℤ] v Polynomial.X) =
        aeval (1 : A) (e ((1 : A) ⊗ₜ[ℤ] (Polynomial.X : ℤ[X])))
      rw [he, aeval_X, hv, Algebra.TensorProduct.rid_tmul, one_smul]
    exact DFunLike.congr_fun h y
  have hs (n : ℕ) (z : A ⊗[ℤ] ℤ[X]) : (q : A ⊗[ℤ] ℤ[X]) ^ n ∣ z ↔ C ((q : A) ^ n) ∣ e z := by
    rw [← map_dvd_iff e, map_pow, map_natCast, C_pow, C_eq_natCast]
  rw [hs, map_sub, map_mul, map_natCast, he, ← C_eq_natCast]
  refine polynomial_rigid q N m hq (e y) ?_ ?_
  · have h := (hs _ _).mp h₁
    rwa [map_sub, heu, map_mul, map_natCast e, ← C_eq_natCast] at h
  · have h := map_dvd (Algebra.TensorProduct.rid ℤ A A) h₂
    rwa [map_sub, hev, map_pow, map_natCast, map_natCast] at h
private theorem tmul_natCast_mul (A : Type) [CommRing A] (q : ℕ) (f : ℤ[X]) :
    (1 : A) ⊗ₜ[ℤ] ((q : ℤ[X]) * f) = (q : A ⊗[ℤ] ℤ[X]) * ((1 : A) ⊗ₜ[ℤ] f) := by
  rw [← nsmul_eq_mul, TensorProduct.tmul_smul, nsmul_eq_mul]

end Polynomials

section Conjugation

open CategoryTheory Opposite

variable {C : Type*} [Category* C] {X X' Y Y' : C}

private theorem conj_natural (φ ψ : X ≅ Y) (φ' ψ' : X' ≅ Y') (s : X' ⟶ X) (g : Y' ⟶ Y)
    (h₁ : s ≫ φ.hom = φ'.hom ≫ g) (h₂ : s ≫ ψ.hom = ψ'.hom ≫ g) :
    (ψ'.inv ≫ φ'.hom) ≫ g = g ≫ ψ.inv ≫ φ.hom := by
  have h : ψ'.inv ≫ s = g ≫ ψ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, ← h₁, ← Category.assoc, ← Category.assoc, h]

private theorem conj_scalars (F : Cᵒᵖ ⥤ CommRingCat.{0}) (φ ψ : X ≅ Y) {R : Type} [CommRing R]
    (a : R →+* F.obj (op Y)) (s : R →+* F.obj (op X))
    (h₁ : (F.map φ.hom.op).hom.comp a = s) (h₂ : (F.map ψ.hom.op).hom.comp a = s) :
    (F.map (ψ.inv ≫ φ.hom).op).hom.comp a = a := by
  rw [op_comp, F.map_comp, CommRingCat.hom_comp, RingHom.comp_assoc, h₁, ← h₂,
    ← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← F.map_comp, ← op_comp, Iso.inv_hom_id, op_id,
    F.map_id, CommRingCat.hom_id, RingHom.id_comp]

end Conjugation

section Completion

private theorem mem_span_pow {R : Type} [CommRing R] (q N : ℕ) (y : R) :
    y ∈ Ideal.span {(q : R)} ^ N ↔ (q : R) ^ N ∣ y := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]

private theorem mem_map_pow {R : Type} [CommRing R] (q N : ℕ)
    (x : AdicCompletion (Ideal.span {(q : R)}) R) :
    x ∈ (Ideal.span {(q : R)} ^ N).map (algebraMap R (AdicCompletion (Ideal.span {(q : R)}) R)) ↔
      (q : AdicCompletion (Ideal.span {(q : R)}) R) ^ N ∣ x := by
  rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast,
    Ideal.mem_span_singleton]

private theorem completion_approx {R : Type} [CommRing R] (q N : ℕ)
    (x : AdicCompletion (Ideal.span {(q : R)}) R) :
    ∃ y : R, (q : AdicCompletion (Ideal.span {(q : R)}) R) ^ N ∣ x - algebraMap R _ y := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (Ideal.span {(q : R)}) N x)
  refine ⟨y, (mem_map_pow q N _).mp ?_⟩
  rw [← AdicCompletion.ker_evalₐ_eq_map_powTC (Submodule.fg_span_singleton (q : R)) N,
    RingHom.mem_ker, map_sub, ← hy, sub_eq_zero]
  exact (AdicCompletion.evalₐ_of _ N y).symm

private theorem completion_dvd {R : Type} [CommRing R] (q N : ℕ) (y : R)
    (h : (q : AdicCompletion (Ideal.span {(q : R)}) R) ^ N ∣ algebraMap R _ y) :
    (q : R) ^ N ∣ y :=
  (mem_span_pow q N y).mp ((AdicCompletion.algebraMap_mem_map_pow_iff N).mp
    ((mem_map_pow q N _).mpr h))

end Completion

open CategoryTheory CategoryTheory.Limits Opposite TauCeti Huber
open Analytification AnalyticSite ProEtale PreAdicSpace AOmega.Specialization
open AOmega.GlobalComparison AOmega.TiltedCech affineGeneric
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]

local notation "O" => 𝒪[Cyclo.C c]
local notation "Raw" E:max =>
  O ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj (E : smoothZ.FullSubcategory))
local notation "Fib" E:max =>
  GenericRing l.val (CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E))
local notation "Model" E:max => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)

section Variable

/-- The affine line over `ℤ`. -/
private def line : smoothZ.FullSubcategory :=
  ⟨CommRingCat.of (Polynomial ℤ), (⟨inferInstance, inferInstance⟩ : Algebra.Smooth ℤ (Polynomial ℤ))⟩

/-- The point over `ℤ`. -/
private def pt : smoothZ.FullSubcategory :=
  ⟨CommRingCat.of ℤ, (inferInstance : Algebra.Smooth ℤ ℤ)⟩

/-- The map from the affine line given by a function. -/
private def lineMap (E : smoothZ.FullSubcategory) (r : E.obj) : line ⟶ E :=
  ObjectProperty.homMk (CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom E.obj) r))

private theorem lineMap_X (E : smoothZ.FullSubcategory) (r : E.obj) :
    (lineMap E r).hom.hom (Polynomial.X : Polynomial ℤ) = r :=
  Polynomial.eval₂_X _ _

private theorem modelMap_tensor {E B : smoothZ.FullSubcategory} (u : E ⟶ B)
    (v : E.obj →ₐ[ℤ] B.obj) (hv : ∀ x, v x = u.hom.hom x) (y : Raw E) :
    modelMap c u (modelTensor c E y) =
      modelTensor c B (Algebra.TensorProduct.map (AlgHom.id O O) v y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a x => rw [modelMap_tmul, Algebra.TensorProduct.map_tmul, hv]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private theorem integer_regular : IsLeftRegular (l.val : O) := by
  have h : (l.val : O) ≠ 0 := fun h => (Period.pseudo c).isUnit.ne_zero
    ((Subring.coe_natCast 𝒪[Cyclo.C c] l.val).symm.trans (congrArg Subtype.val h))
  exact fun _ _ => mul_left_cancel₀ h

private theorem model_approx (E : smoothZ.FullSubcategory) (N : ℕ) (x : Model E) :
    ∃ (y : Raw E) (w : Model E), x - modelTensor c E y = (l.val : Model E) ^ N * w := by
  obtain ⟨y, w, h⟩ := completion_approx (R := Raw E) l.val N x
  exact ⟨y, w, h⟩

private theorem model_dvd (E : smoothZ.FullSubcategory) (N : ℕ) (y : Raw E) (w : Model E)
    (h : modelTensor c E y = (l.val : Model E) ^ N * w) : (l.val : Raw E) ^ N ∣ y :=
  completion_dvd l.val N y ⟨w, h⟩

/-- The variable of the affine line over `𝒪_C`. -/
private def lineVar : Raw line := (1 : O) ⊗ₜ[ℤ] (Polynomial.X : Polynomial ℤ)

/-- A function on the completed affine line with `g(pT) = p g(T)` and `g(1) = m` is `mT`. -/
private theorem model_rigid (x : Model line) (m : ℕ)
    (h₁ : modelMap c (lineMap line ((l.val : Polynomial ℤ) * Polynomial.X)) x = l.val * x)
    (h₂ : modelMap c (lineMap pt (1 : ℤ)) x = m) :
    x = m * modelTensor c line (lineVar c) := by
  have hc := affineModel_complete c line
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := Ideal.span {(l.val : Model line)}) inferInstance _ fun N => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, mem_span_pow]
  obtain ⟨y, w, hw⟩ := model_approx c line (N + 1) x
  have hy : modelTensor c line y = x - (l.val : Model line) ^ (N + 1) * w := by rw [← hw]; ring
  let a := (lineMap line ((l.val : Polynomial ℤ) * Polynomial.X)).hom.hom.toIntAlgHom
  let b := (lineMap pt (1 : ℤ)).hom.hom.toIntAlgHom
  have ha := modelMap_tensor c (lineMap line ((l.val : Polynomial ℤ) * Polynomial.X)) a
    (fun _ => rfl) y
  have hb := modelMap_tensor c (lineMap pt (1 : ℤ)) b (fun _ => rfl) y
  have ha' : modelTensor c line (Algebra.TensorProduct.map (AlgHom.id O O) a y -
      (l.val : Raw line) * y) = (l.val : Model line) ^ (N + 1) * (l.val * w -
        modelMap c (lineMap line ((l.val : Polynomial ℤ) * Polynomial.X)) w) := by
    rw [map_sub, ← ha, map_mul, map_natCast, hy, map_sub, h₁, map_mul, map_pow, map_natCast]
    ring
  have hb' : modelTensor c pt (Algebra.TensorProduct.map (AlgHom.id O O) b y - (m : Raw pt)) =
      (l.val : Model pt) ^ N * (-(l.val * modelMap c (lineMap pt (1 : ℤ)) w)) := by
    rw [map_sub, ← hb, map_natCast, hy, map_sub, h₂, map_mul, map_pow, map_natCast]
    ring
  obtain ⟨t, ht⟩ := tensor_rigid O l.val N m (integer_regular c) y a (lineMap_X _ _) b
    (lineMap_X _ _) (model_dvd c line (N + 1) _ _ ha') (model_dvd c pt N _ _ hb')
  let t' : Raw line := t
  have ht' : modelTensor c line (y - (m : Raw line) * lineVar c) =
    modelTensor c line ((l.val : Raw line) ^ N * t') := congrArg (modelTensor c line) ht
  refine ⟨l.val * w + modelTensor c line t', ?_⟩
  rw [map_sub, hy, map_mul, map_natCast, map_mul, map_pow, map_natCast] at ht'
  linear_combination ht'

end Variable

section Pull

variable {E B : smoothZ.FullSubcategory}

/-- Pullback of functions along an endomorphism of the generic fibre. -/
private def pulled (α : affineGeneric c E ⟶ affineGeneric c E) :
    Pair.Hom (affinePair c E) (affinePair c E) :=
  Test.pull (B := Period.test c E) (C := Period.test c E) α

private theorem pulled_natural (u : E ⟶ B) (α : affineGeneric c E ⟶ affineGeneric c E)
    (β : affineGeneric c B ⟶ affineGeneric c B)
    (h : β ≫ affineGenericMap c u = affineGenericMap c u ≫ α) (x : (Period.test c E).R) :
    (pulled c β).toRingHom ((affineMap c u).toRingHom x) =
      (affineMap c u).toRingHom ((pulled c α).toRingHom x) := by
  have hu : Test.pull (B := Period.test c B) (C := Period.test c E) (affineGenericMap c u) =
      affineMap c u := Test.pull_map (B := Period.test c B) (C := Period.test c E) (affineMap c u)
  have h₁ := Test.pull_comp (B := Period.test c B) (C := Period.test c B) (D := Period.test c E)
    β (affineGenericMap c u)
  have h₂ := Test.pull_comp (B := Period.test c B) (C := Period.test c E) (D := Period.test c E)
    (affineGenericMap c u) α
  rw [hu] at h₁ h₂
  have h₃ := h₁.symm.trans ((congrArg (Test.pull (B := Period.test c B) (C := Period.test c E))
    h).trans h₂)
  have h₄ := congrArg Pair.Hom.toRingHom h₃
  exact DFunLike.congr_fun (((Pair.Hom.toRingHom_comp _ _).symm.trans h₄).trans
    (Pair.Hom.toRingHom_comp _ _)) x

/-- The coordinate functions of the bound-one chart are the functions of the integral model. -/
private theorem iso_inv_apply (f : Raw E) :
    (Test.pull (Period.coordinates c E).iso.inv).toRingHom
      ((Period.coordinates c E).P.point 0 (algebraMap (Raw E) (Period.coordinates c E).D f)) =
      coefficient c E (modelTensor c E f) := by
  let D := Period.coordinates c E
  have he := congrArg (fun u => (Test.pull D.iso.inv).toRingHom u) (D.iso_apply f)
  refine he.symm.trans ?_
  have e := Test.pull_comp D.iso.inv D.iso.hom
  rw [Iso.inv_hom_id] at e
  have ee := (congrArg Pair.Hom.toRingHom e.symm).trans (Test.pull_id (Period.test c E))
  rw [Pair.Hom.toRingHom_comp] at ee
  exact DFunLike.congr_fun ee (coefficient c E (modelTensor c E f))

private theorem base_apply (x : O) :
    (Test.pull (B := Period.test c E) (C := ground c.C) (affineGenericBase c E)).toRingHom x.val =
      coefficient c E (modelTensor c E (algebraMap O (Raw E) x)) := by
  let D := Period.coordinates c E
  have h := D.P.projection_apply (D.iso.inv ≫ D.P.incl 0) x.val
  rw [Presentation.functions_incl, ← D.M.scalar] at h
  exact h.trans (iso_inv_apply c _)

/-- An endomorphism fixing the integral scalars fixes the constant functions. -/
private theorem pulled_scalar (α : affineGeneric c E ⟶ affineGeneric c E)
    (h : (adicPlus.map α.op).hom.comp (affineGenericScalars c E) = affineGenericScalars c E)
    (x : O) : (pulled c α).toRingHom (coefficient c E (modelTensor c E (algebraMap O (Raw E) x))) =
      coefficient c E (modelTensor c E (algebraMap O (Raw E) x)) := by
  let s : (Period.test c E).R := (chartFunctions (affineChart c E)).hom
    (show (affineGeneric c E).obj.plusSubring ⊤ from affineGenericScalars c E x).val
  have hs : s = coefficient c E (modelTensor c E (algebraMap O (Raw E) x)) := by
    rw [← base_apply]
    have h₁ := TiltedCech.geometricCoordinate_eq c E x
    rw [TiltedCech.groundCoordinate_eq_val] at h₁
    refine Eq.trans ?_ h₁
    exact congrArg (fun t : O →+* adicPlus.obj (op (affineGeneric c E)) =>
      (chartFunctions (affineChart c E)).hom
        (show (affineGeneric c E).obj.plusSubring ⊤ from t x).val)
          (affineGenericScalars_coordinate c E)
  rw [← hs]
  have hn := chartFunctions_naturality (A := affineChart c E) (B := affineChart c E) (pulled c α)
  have e : AdicSpace.comapOfPair (affineChart c E).sheaf (affineChart c E).sheaf (pulled c α) = α :=
    Test.map_pull (B := Period.test c E) (C := Period.test c E) α
  rw [e] at hn
  have h₂ := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hn)
    (show (affineGeneric c E).obj.plusSubring ⊤ from affineGenericScalars c E x).val
  refine h₂.symm.trans (congrArg (chartFunctions (affineChart c E)).hom ?_)
  exact (adicPlus_val α (affineGenericScalars c E x)).symm.trans
    (congrArg Subtype.val (DFunLike.congr_fun h x))

end Pull

section Rigid

private theorem line_apply {E : smoothZ.FullSubcategory} (r : E.obj) :
    (affineMap c (lineMap E r)).toRingHom (coefficient c line (modelTensor c line (lineVar c))) =
      coefficient c E (modelTensor c E ((1 : O) ⊗ₜ[ℤ] r)) :=
  (affineMap_apply c (lineMap E r) (modelTensor c line (lineVar c))).trans
    ((congrArg (coefficient c E) (modelMap_tmul c (lineMap E r) (1 : O)
      (Polynomial.X : Polynomial ℤ))).trans (congrArg (fun t : E.obj =>
        coefficient c E (modelTensor c E ((1 : O) ⊗ₜ[ℤ] t))) (lineMap_X E r)))

/-- A natural family of endomorphisms fixes the coordinate of the closed unit disc. -/
private theorem pulled_line
    (α : ∀ E : smoothZ.FullSubcategory, affineGeneric c E ⟶ affineGeneric c E)
    (h : ∀ {E B : smoothZ.FullSubcategory} (u : E ⟶ B),
      α B ≫ affineGenericMap c u = affineGenericMap c u ≫ α E) :
    (pulled c (α line)).toRingHom (coefficient c line (modelTensor c line (lineVar c))) =
      coefficient c line (modelTensor c line (lineVar c)) := by
  let g := (pulled c (α line)).toRingHom (coefficient c line (modelTensor c line (lineVar c)))
  obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj (l.val : Model line) g
  have hn {E : smoothZ.FullSubcategory} (r : E.obj) :
      (affineMap c (lineMap E r)).toRingHom g =
        (pulled c (α E)).toRingHom (coefficient c E (modelTensor c E ((1 : O) ⊗ₜ[ℤ] r))) := by
    rw [← line_apply c r]
    exact (pulled_natural c (lineMap E r) (α line) (α E) (h _) _).symm
  have hc {E : smoothZ.FullSubcategory} (r : E.obj) :
      coefficient c E (modelMap c (lineMap E r) x) =
        (affineMap c (lineMap E r)).toRingHom g * (l.val : Fib E) ^ m := by
    rw [← affineMap_apply]
    refine (congrArg (affineMap c (lineMap E r)).toRingHom hx.symm).trans ?_
    rw [map_mul, map_pow, map_natCast, map_natCast]
  have h₁ : modelMap c (lineMap line ((l.val : Polynomial ℤ) * Polynomial.X)) x = l.val * x := by
    apply affineModel_injective c line
    refine (hc (E := line) ((l.val : Polynomial ℤ) * Polynomial.X)).trans ?_
    have hT : (1 : O) ⊗ₜ[ℤ] ((l.val : Polynomial ℤ) * Polynomial.X) =
        (l.val : Raw line) * lineVar c := tmul_natCast_mul O l.val Polynomial.X
    rw [hn, map_mul, map_natCast, ← hx, map_natCast]
    refine (congrArg (fun t : Raw line => (pulled c (α line)).toRingHom
      (coefficient c line (modelTensor c line t)) * (l.val : Fib line) ^ m) hT).trans ?_
    rw [map_mul, map_natCast, map_mul, map_natCast, map_mul, map_natCast]
    exact mul_assoc _ _ _
  have h₂ : modelMap c (lineMap pt (1 : ℤ)) x = ((l.val ^ m : ℕ) : Model pt) := by
    apply affineModel_injective c pt
    have hT : (1 : O) ⊗ₜ[ℤ] (1 : ℤ) = (1 : Raw pt) := rfl
    refine ((hc (E := pt) (1 : ℤ)).trans
      (congrArg (· * (l.val : Fib pt) ^ m) (hn (E := pt) (1 : ℤ)))).trans ?_
    rw [map_natCast, Nat.cast_pow]
    refine (congrArg (fun t : Raw pt => (pulled c (α pt)).toRingHom
      (coefficient c pt (modelTensor c pt t)) * (l.val : Fib pt) ^ m) hT).trans ?_
    rw [map_one, map_one, map_one, one_mul]
  have hr := congrArg (coefficient c line) (model_rigid c x (l.val ^ m) h₁ h₂)
  have hu : IsUnit ((l.val : Fib line) ^ m) :=
    (affinePair_pseudoUniformizer c line).isUnit.pow m
  apply hu.mul_right_cancel
  rw [map_mul, map_natCast, Nat.cast_pow] at hr
  rw [map_natCast] at hx
  exact (hx.trans hr).trans (mul_comm _ _)

/-- A natural family of endomorphisms fixing the scalars fixes the functions of the model. -/
private theorem pulled_tensor
    (α : ∀ E : smoothZ.FullSubcategory, affineGeneric c E ⟶ affineGeneric c E)
    (h : ∀ {E B : smoothZ.FullSubcategory} (u : E ⟶ B),
      α B ≫ affineGenericMap c u = affineGenericMap c u ≫ α E)
    (hs : ∀ E, (adicPlus.map (α E).op).hom.comp (affineGenericScalars c E) =
      affineGenericScalars c E) (E : smoothZ.FullSubcategory) (f : Raw E) :
    (pulled c (α E)).toRingHom (coefficient c E (modelTensor c E f)) =
      coefficient c E (modelTensor c E f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a r =>
    have ht : a ⊗ₜ[ℤ] r = algebraMap O (Raw E) a * ((1 : O) ⊗ₜ[ℤ] r) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one]
      rfl
    have hn := pulled_natural c (lineMap E r) (α line) (α E) (h _)
      (coefficient c line (modelTensor c line (lineVar c)))
    rw [pulled_line c α h, line_apply] at hn
    rw [ht, map_mul, map_mul, map_mul, pulled_scalar c (α E) (hs E), hn]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. A family of endomorphisms of the affine generic fibres
which is natural in the smooth algebra and fixes the scalars is the identity. -/
theorem endomorphism_eq_id
    (α : ∀ E : smoothZ.FullSubcategory, affineGeneric c E ⟶ affineGeneric c E)
    (h : ∀ {E B : smoothZ.FullSubcategory} (u : E ⟶ B),
      α B ≫ affineGenericMap c u = affineGenericMap c u ≫ α E)
    (hs : ∀ E, (adicPlus.map (α E).op).hom.comp (affineGenericScalars c E) =
      affineGenericScalars c E) (E : smoothZ.FullSubcategory) : α E = 𝟙 _ := by
  let D := Period.coordinates c E
  have hi : α E ≫ D.iso.inv = D.iso.inv := by
    apply D.P.eval_injective 0 (B := Period.test c E)
    apply IsLocalization.ringHom_ext (.powers (l.val : Raw E))
    refine RingHom.ext fun f => ?_
    have e := D.P.eval_comp 0 (B := Period.test c E) (C := Period.test c E) (α E) D.iso.inv
    refine (DFunLike.congr_fun e (algebraMap (Raw E) D.D f)).trans ?_
    change (pulled c (α E)).toRingHom ((Test.pull D.iso.inv).toRingHom
      (D.P.point 0 (algebraMap (Raw E) D.D f))) =
        (Test.pull D.iso.inv).toRingHom (D.P.point 0 (algebraMap (Raw E) D.D f))
    rw [iso_inv_apply]
    exact pulled_tensor c α h hs E f
  exact (cancel_mono D.iso.inv).mp (hi.trans (Category.id_comp _).symm)

end Rigid

/-- Paper: Complete I.3.5.3.1, p. 102. The comparison of the generic fibre of the smooth affine model
with the affinoid of the completed tensor product is given by the period chart. -/
theorem smoothModelRigidIso_eq (E : smoothZ.FullSubcategory) :
    smoothModelRigidIso c E = coordinateRigidIso c E := by
  have h := endomorphism_eq_id c
    (fun E => (coordinateRigidIso c E).inv ≫ (smoothModelRigidIso c E).hom)
    (fun {E B} u => conj_natural _ _ _ _ _ _ (smoothModelRigidIso_natural c u)
      (coordinateRigidIso_natural c u))
    (fun E => conj_scalars adicPlus _ _ _ _ (smoothModelRigidIso_scalars c E)
      (coordinateRigidIso_scalars c E)) E
  exact Iso.ext (((Iso.inv_comp_eq _).mp h).trans (Category.comp_id _))

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens
