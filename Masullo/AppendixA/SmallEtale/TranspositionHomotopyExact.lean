module

public import Masullo.AppendixA.SmallEtale.TranspositionHomotopy
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! The extension of the transposition homotopy on the small étale site. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite

open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical TensorProduct

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton Masullo.ADII.h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "siteSpec" => Scheme.AffineEtale.Spec
local notation "sectionsS[" Z "," W "]" =>
  Functor.obj (sheafSections (Scheme.smallEtaleTopology Z) (ModuleCat Sh)) (Opposite.op W) ⋙
    ModuleCat.restrictScalars (algebraMap S Sh)
local notation "evalS[" Z "," W "]" =>
  Functor.mapHomologicalComplex (sectionsS[Z, W]) (ComplexShape.up ℕ)

namespace AmbientLift

variable {X : AffineChart} {T : PolynomialPresentation X.ring}
  {W : (fibre X).Etale} (L : AmbientLift T W)

local notation "A" => P[T.vars]
local notation "Q[" n "]" => (T.data.mixedSpan ⧸ T.data.level (n + 1) (n + 1))
local notation "Qet[" n "]" => ((L.B ⊗[A] T.data.mixedSpan) ⧸ L.levelModule n)

/-- Paper: Complete Definition A.3.6.1, p. 500. The finite coefficient quotient of the
ambient lift identifies with the scalar extension of the finite quotient downstairs. -/
def finiteCoefficientIso (n : ℕ) : Qet[n] ≃ₗ[L.B] (L.B ⊗[A] Q[n]) :=
  (TensorProduct.AlgebraTensorModule.tensorQuotientEquiv L.B A L.B
    (T.data.level (n + 1) (n + 1))).symm

/-- An elementary tensor reduces by reducing its mixed coefficient. -/
theorem finiteCoefficientIso_apply (n : ℕ) (b : L.B) (v : T.data.mixedSpan) :
    L.finiteCoefficientIso n ((L.levelModule n).mkQ (b ⊗ₜ[A] v)) =
      b ⊗ₜ[A] ((T.data.level (n + 1) (n + 1)).mkQ v) := by rfl

end AmbientLift

section
variable {X : AffineChart} (T : FramedPresentation X.chart)
  (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
  {W : (fibre X).Etale} (L : AmbientLift T.toPolynomialPresentation W)
  (i j : Fin T.vars)

/-- Paper: Complete Lemma A.3.6.6, p. 502. A coefficient of the affine homotopy, reduced at any
finite output precision, is the extension of the corresponding coefficient of the polynomial
homotopy. The source and target use the same ordinary precision `r + 1` and the two operators
have the same order bound over the base `ℤ[q]`. Over either ring the commutators may be
tested on representatives in the ring before taking the ordinary quotient. -/
@[expose] def IsFiniteTranspositionProlongation
    (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (a b : ℕ) (D : L.ordinaryComplex.X a ⟶ (L.complex T.regular).X b) : Prop :=
  let A := P[T.vars]
  let H := AdicCompletion T.ordinaryIdeal A
  let B := L.B
  let 𝔟B := T.ordinaryIdeal.map L.polynomial
  ∀ (I : Fin a ↪o Fin T.vars) (J : Fin b ↪o Fin T.vars) (n : ℕ),
    let Q := T.data.mixedSpan ⧸ T.data.level (n + 1) (n + 1)
    let Qet := (B ⊗[A] T.data.mixedSpan) ⧸ L.levelModule n
    ∃ (r s : ℕ) (F : (A ⧸ T.ordinaryIdeal ^ (r + 1)) →ₗ[S] Q)
      (G : (B ⧸ 𝔟B ^ (r + 1)) →ₗ[S] Qet),
      (∀ (p : A), p ∈ T.ordinaryIdeal ^ (r + 1) → ∀ q : Q, p • q = 0) ∧
      (∀ (z : B), z ∈ 𝔟B ^ (r + 1) → ∀ q : Qet, z • q = 0) ∧
      F.IsDifferentialOperatorOfOrderLE A s ∧ G.IsDifferentialOperatorOfOrderLE B s ∧
      (∀ z : H, F (AdicCompletion.evalₐ T.ordinaryIdeal (r + 1) z) =
        ((T.transpositionHomotopy l i j hne hs).hom a b (fun K ↦ if K = I then z else 0) J).val n) ∧
      (∀ x, L.finiteCoefficientIso n (G (L.level r x)) = (1 : B) ⊗ₜ[A] F x) ∧
      ∀ z : B, G (Ideal.Quotient.mk _ z) = (D (fun K ↦ if K = I then z else 0) J).val n

/-- Paper: Complete Lemma A.3.6.6, p. 502. On a marked affine lift the endpoint maps are
induced by the lifted substitution and the coefficient inclusion. The homotopy between
these maps prolongs the finite reductions of the named polynomial homotopy. -/
structure AffineTranspositionProlongation
    (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) where
  substitution : L.B →ₐ[S] L.B
  onPolynomials : ∀ p, substitution (L.polynomial p) = L.polynomial (MvPolynomial.rename l.vars p)
  onResidues : ∀ z, Ideal.Quotient.mk (T.ordinaryIdeal.map L.polynomial) (substitution z) =
    Ideal.Quotient.mk _ z
  permutation : L.ordinaryComplex ⟶ L.ordinaryComplex
  permutation_apply : ∀ r (x : L.ordinaryComplex.X r) (J : Fin r ↪o Fin T.vars),
    permutation.f r x J = ∑ I : Fin r ↪o Fin T.vars,
      (Matrix.of fun u v : Fin r ↦ if J u = l.vars (I v) then (1 : S) else 0).det •
        substitution (x I)
  coefficient : L.ordinaryComplex ⟶ L.complex T.regular
  coefficient_apply : ∀ r (x : L.ordinaryComplex.X r) (J : Fin r ↪o Fin T.vars),
    coefficient.f r x J = L.elementary (x J) (T.data.generator 0)
  homotopy : Homotopy (permutation ≫ coefficient) coefficient
  finiteProlongation : ∀ a b, IsFiniteTranspositionProlongation T l L i j hne hs a b (homotopy.hom a b)

end

section
variable {X : AffineChart} (T : FramedPresentation X.chart)
  (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
  (i j : Fin T.vars)

/-- Paper: Complete Lemma A.3.6.6, p. 502. The source and target complexes, lifted maps and
homotopy on the small étale site of the special fibre. -/
structure TranspositionSheafMaps (X : AffineChart) where
  ordinary : CochainComplex (Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)) ℕ
  envelope : CochainComplex (Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)) ℕ
  permutation : ordinary ⟶ ordinary
  coefficient : ordinary ⟶ envelope
  homotopy : Homotopy (permutation ≫ coefficient) coefficient

/-- Paper: Complete Lemma A.3.6.6, p. 502. The comparison at the identity neighborhood
identifies both endpoint maps and the homotopy with their polynomial counterparts. -/
structure TranspositionGlobalComparison (M : TranspositionSheafMaps X)
    (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) where
  ordinary : evalS[fibre X, Scheme.Etale.mk (𝟙 (fibre X))].obj M.ordinary ≅ T.ordinaryComplex
  envelope : evalS[fibre X, Scheme.Etale.mk (𝟙 (fibre X))].obj M.envelope ≅ T.complex
  permutation_eq : evalS[fibre X, Scheme.Etale.mk (𝟙 (fibre X))].map M.permutation ≫ ordinary.hom =
    ordinary.hom ≫ l.map
  coefficient_eq : evalS[fibre X, Scheme.Etale.mk (𝟙 (fibre X))].map M.coefficient ≫ envelope.hom =
    ordinary.hom ≫ T.k
  homotopy_eq : ∀ a b,
    sectionsS[fibre X, Scheme.Etale.mk (𝟙 (fibre X))].map (M.homotopy.hom a b) ≫ envelope.hom.f b =
    ordinary.hom.f a ≫ (T.transpositionHomotopy l i j hne hs).hom a b

/-- Paper: Complete Lemma A.3.6.6, p. 502. On an affine neighborhood the section complexes,
maps and homotopy agree with those on the marked ambient lift. -/
structure TranspositionAffineComparison (M : TranspositionSheafMaps X)
    (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (V : (fibre X).AffineEtale)
    (L : AmbientLift T.toPolynomialPresentation ((siteSpec _).obj V)) where
  prolongation : AffineTranspositionProlongation T l L i j hne hs
  ordinary : L.ordinaryComplex ≅ evalS[fibre X, (siteSpec _).obj V].obj M.ordinary
  envelope : L.complex T.regular ≅ evalS[fibre X, (siteSpec _).obj V].obj M.envelope
  permutation_eq : ordinary.hom ≫ evalS[fibre X, (siteSpec _).obj V].map M.permutation =
    prolongation.permutation ≫ ordinary.hom
  coefficient_eq : ordinary.hom ≫ evalS[fibre X, (siteSpec _).obj V].map M.coefficient =
    prolongation.coefficient ≫ envelope.hom
  homotopy_eq : ∀ a b, ordinary.hom.f a ≫ sectionsS[fibre X, (siteSpec _).obj V].map (M.homotopy.hom a b) =
    prolongation.homotopy.hom a b ≫ envelope.hom.f b

/-- Paper: Complete Lemma A.3.6.6, p. 502. The restriction of the ordinary and envelope
complexes on affine objects is induced by the map between the marked lifts. -/
@[expose] def TranspositionAffineRestrictions (M : TranspositionSheafMaps X)
    (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (atAffine : ∀ V L, TranspositionAffineComparison T l i j M hne hs V L) : Prop :=
  ∀ (V W : (fibre X).AffineEtale) (u : V ⟶ W)
    (L : AmbientLift T.toPolynomialPresentation ((siteSpec _).obj W))
    (L' : AmbientLift T.toPolynomialPresentation ((siteSpec _).obj V)),
    ∃ (φ : L.B →ₐ[S] L'.B) (Φ : L.coefficients →ₗ[S] L'.coefficients),
      (∀ p, φ (L.polynomial p) = L'.polynomial p) ∧
      (∀ z, AmbientLift.residue V L' (φ z) = u.left.unop.hom (AmbientLift.residue W L z)) ∧
      IsCoefficientRestriction L L' φ Φ ∧
      (∀ r (x : L.ordinaryComplex.X r),
        (M.ordinary.X r).obj.map ((siteSpec _).map u).op ((atAffine W L).ordinary.hom.f r x) =
          (atAffine V L').ordinary.hom.f r (fun I ↦ φ (x I))) ∧
      ∀ r (x : (L.complex T.regular).X r),
        (M.envelope.X r).obj.map ((siteSpec _).map u).op ((atAffine W L).envelope.hom.f r x) =
          (atAffine V L').envelope.hom.f r (fun I ↦ Φ (x I))

/-- Paper: Complete Lemma A.3.6.6, p. 502. The homotopy of sheaves extends the polynomial
homotopy and commutes with restriction under the comparisons on the affine basis. -/
structure SheafTranspositionProlongation
    (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) where
  maps : TranspositionSheafMaps X
  atGlobal : TranspositionGlobalComparison T l i j maps hne hs
  atAffine : ∀ V L, TranspositionAffineComparison T l i j maps hne hs V L
  restricts : TranspositionAffineRestrictions T l i j maps hne hs atAffine

/-- Paper: Complete Lemma A.3.6.6, p. 502. The polynomial transposition homotopy extends to
a restriction-compatible homotopy between the extended endpoints on the small étale site
of `R/hR`, with its finite-order prolongation on every affine neighborhood. -/
theorem sheaf_transposition_prolongation (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) :
    Nonempty (SheafTranspositionProlongation T l i j hne hs) := by sorry

end

open scoped Pointwise

section WitnessValue

-- Evaluate the polynomial homotopy on one parameter differential and transport the value
-- through the finite prolongation identities.

variable {X : AffineChart} (T : FramedPresentation X.chart)
  (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
  {W : (fibre X).Etale} (L : AmbientLift T.toPolynomialPresentation W)
  (i j : Fin T.vars)

local notation "A" => P[T.vars]

private theorem w354_23_polynomial_value (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (I : Fin 1 ↪o Fin T.vars) (hI : I 0 = i) (J : Fin 0 ↪o Fin T.vars) :
    (T.transpositionHomotopy l i j hne hs).hom 1 0
      (fun K ↦ @ite _ (K = I) (Classical.propDecidable _) 1 0) J =
      T.coeff (MvPolynomial.X j - MvPolynomial.X i) := by
  have hv : Fin.cons i (J : Fin 0 → Fin T.vars) = I := by
    funext k
    exact Fin.cases (by rw [Fin.cons_zero, hI]) (fun t ↦ Fin.elim0 t) k
  have hvalue := ((T.transpositionHomotopy_spec l i j hne hs).1 0 0).2
    (J : Fin 0 → Fin T.vars) (fun k ↦ Fin.elim0 k) |>.1
  have hq : ADII.qInt 1 = 1 := by
    simp only [ADII.qInt_eq_sum, Finset.range_one, Finset.sum_singleton, pow_zero]
  have hd := T.dividedDifference_spec i j hne (T.aug_eq_of_swap l hs) 0
  simp only [Nat.zero_add, hq, one_smul, pow_one] at hd
  simp only [hv, MvPolynomial.monomial_zero', map_one, wedgeForm_orderEmb,
    Finsupp.erase_zero, Finsupp.zero_apply, pow_zero, mul_one, one_smul] at hvalue
  exact (congrFun hvalue J).trans ((ite_eq_left rfl).trans hd)

private theorem w354_23_affine_value (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (D : AffineTranspositionProlongation T l L i j hne hs)
    (I : Fin 1 ↪o Fin T.vars) (hI : I 0 = i) (J : Fin 0 ↪o Fin T.vars) :
    D.homotopy.hom 1 0 (fun K ↦ @ite _ (K = I) (Classical.propDecidable _) 1 0) J =
      L.elementary (L.polynomial (MvPolynomial.X j - MvPolynomial.X i)) (T.data.generator 0) := by
  apply Subtype.ext
  funext n
  obtain ⟨r, s, F, G, -, -, -, -, hF, hG, hD⟩ := D.finiteProlongation 1 0 I J n
  let p : A := MvPolynomial.X j - MvPolynomial.X i
  let v := T.data.generator (fun _ ↦ 0)
  let mQ := (T.data.level (n + 1) (n + 1)).mkQ
  have hx : F 1 = mQ (p • v) := by
    have h : F 1 = (T.coeff p).val n := by
      have h := (hF 1).trans (congrArg (fun x : T.data.completedModule ↦ x.val n)
        (w354_23_polynomial_value T l i j hne hs I hI J))
      simpa only [map_one] using h
    exact h.trans (by rfl)
  have he : L.finiteCoefficientIso n ((L.elementary (L.polynomial p) v).val n) =
      L.polynomial p ⊗ₜ[A] mQ v := L.finiteCoefficientIso_apply n (L.polynomial p) v
  refine (L.finiteCoefficientIso n).injective ?_
  calc
    _ = L.finiteCoefficientIso n (G (Ideal.Quotient.mk _ (1 : L.B))) :=
      congrArg (L.finiteCoefficientIso n) (hD 1).symm
    _ = (1 : L.B) ⊗ₜ[A] F 1 := by
      simpa only [map_one] using hG 1
    _ = L.polynomial p ⊗ₜ[A] mQ v := by
      rw [hx, map_smul, TensorProduct.tmul_smul]
      exact congrArg (· ⊗ₜ[A] mQ v) ((Algebra.smul_def p (1 : L.B)).trans (mul_one _))
    _ = _ := he.symm

end WitnessValue

section WitnessGeometry

-- The first variable in the polynomial splitting is the normal variable.

private def w354_23_line : AffineChart := ⟨CommAlgCat.of S P[1], 1, Graph.identityChart 1⟩

private def w354_23_x : Fin 2 := Fin.succ (0 : Fin 1)
private def w354_23_y : Fin 2 := 0

private def w354_23_e : P[2] := MvPolynomial.X w354_23_y - MvPolynomial.X w354_23_x

private def w354_23_aug : P[2] →ₐ[S] P[1] :=
  ((Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : P[1])).restrictScalars S).comp
    (MvPolynomial.finSuccEquiv S 1).toAlgHom

private theorem w354_23_aug_X (k : Fin 2) : w354_23_aug (MvPolynomial.X k) = MvPolynomial.X 0 := by
  rcases Fin.eq_zero_or_eq_succ k with hk | ⟨j, hk⟩
  · subst k
    simp only [w354_23_aug, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      AlgEquiv.coe_toAlgHom, MvPolynomial.finSuccEquiv_X_zero, Polynomial.aeval_X]
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    subst k
    simp only [w354_23_aug, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      AlgEquiv.coe_toAlgHom, MvPolynomial.finSuccEquiv_X_succ, Polynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]

private theorem w354_23_ker_aug : Ideal.span {w354_23_e} = RingHom.ker w354_23_aug.toRingHom := by
  let f := MvPolynomial.finSuccEquiv S 1
  have h₁ : f w354_23_e = Polynomial.X - Polynomial.C (MvPolynomial.X (0 : Fin 1)) := by
    simp only [w354_23_e, w354_23_y, w354_23_x, map_sub, MvPolynomial.finSuccEquiv_X_zero,
      MvPolynomial.finSuccEquiv_X_succ, f]
  have h₂ : w354_23_aug.toRingHom = (Polynomial.evalRingHom (MvPolynomial.X (0 : Fin 1))).comp
      f.toRingHom := by
    exact congrArg (fun g : Polynomial P[1] →+* P[1] ↦ g.comp f.toRingHom)
      (Polynomial.coe_aeval_eq_evalRingHom _)
  rw [h₂, ← RingHom.comap_ker, Polynomial.ker_evalRingHom, ← h₁, ← Set.image_singleton]
  change Ideal.span {w354_23_e} = Ideal.comap f.toRingHom
    (Ideal.span (f.toRingHom '' {w354_23_e}))
  rw [← Ideal.map_span]
  exact (Ideal.comap_map_of_bijective f.toRingHom f.bijective).symm

private theorem w354_23_aug_coord :
    w354_23_aug.comp (MvPolynomial.rename (fun _ : Fin 1 ↦ w354_23_x)) = AlgHom.id S P[1] := by
  apply MvPolynomial.algHom_ext
  intro k
  rw [AlgHom.comp_apply, MvPolynomial.rename_X, w354_23_aug_X, AlgHom.id_apply,
    Subsingleton.elim k 0]

private def w354_23_coord : Fin 1 ↪ Fin 2 :=
  ⟨fun _ ↦ w354_23_x, fun _ _ _ ↦ Subsingleton.elim _ _⟩

private def w354_23_aux : Fin 1 ≃ {j : Fin 2 // j ∉ Set.range w354_23_coord} where
  toFun _ := ⟨w354_23_y, fun h ↦ by
    obtain ⟨k, hk⟩ := h
    exact (show w354_23_x ≠ w354_23_y by decide) hk⟩
  invFun _ := 0
  left_inv k := Subsingleton.elim _ k
  right_inv k := by
    apply Subtype.ext
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · rfl
    · exact (hk ⟨0, rfl⟩).elim

private def w354_23_data : Presentation P[2] P[1] where
  lambda := (toric_polynomial (Fin 2)).choose
  special := (toric_polynomial (Fin 2)).choose_spec.1
  adams_q := fun _ hn ↦ (toric_polynomial (Fin 2)).choose_spec.2.1.adams_eq_pow hn
  flat := inferInstance
  finiteType := inferInstance
  smooth := inferInstance
  ε := w354_23_aug
  onto := fun x ↦ ⟨MvPolynomial.rename (fun _ : Fin 1 ↦ w354_23_x) x,
    AlgHom.congr_fun w354_23_aug_coord x⟩
  arity := 1
  equation := fun _ ↦ w354_23_e
  generates := by
    rw [Set.range_const]
    exact w354_23_ker_aug

private theorem w354_23_regular : w354_23_data.RegularEquations := by
  have hne : w354_23_e ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ (show w354_23_y ≠ w354_23_x by decide) (MvPolynomial.X_injective h))
  have hunit : ¬ IsUnit w354_23_e := by
    intro hu
    have h0 : w354_23_aug w354_23_e = 0 := by
      simp only [w354_23_e, map_sub, w354_23_aug_X, sub_self]
    exact not_isUnit_zero (h0 ▸ hu.map w354_23_aug)
  let : Nontrivial (QuotSMulTop w354_23_e P[2]) := by
    apply (Submodule.Quotient.nontrivial_iff).mpr
    change (w354_23_e • (⊤ : Submodule P[2] P[2])) ≠ ⊤
    rw [← Submodule.ideal_span_singleton_smul]
    exact show Ideal.span {w354_23_e} * ⊤ ≠ ⊤ by
      rw [Ideal.mul_top]
      exact Ideal.span_singleton_ne_top hunit
  show RingTheory.Sequence.IsRegular P[2] (List.ofFn (fun _ : Fin 1 ↦ w354_23_e))
  rw [List.ofFn_succ, List.ofFn_zero]
  apply RingTheory.Sequence.IsRegular.cons'
  · exact mul_right_injective₀ hne
  · exact RingTheory.Sequence.IsRegular.nil _ _

private def w354_23_frame : FramedPresentation w354_23_line.chart where
  vars := 2
  data := w354_23_data
  toric := (toric_polynomial (Fin 2)).choose_spec.2.2
  coord := w354_23_coord
  auxiliary := w354_23_aux
  extendsChart := w354_23_aug_coord.trans (Graph.identityChart_map 1).symm
  regular := w354_23_regular
  jacobian := by
    change IsUnit (Matrix.of (fun _ j : Fin 1 ↦
      w354_23_aug (MvPolynomial.pderiv (w354_23_aux j).val w354_23_e))).det
    rw [Matrix.det_fin_one, Matrix.of_apply]
    change IsUnit (w354_23_aug (MvPolynomial.pderiv w354_23_y w354_23_e))
    simp only [w354_23_e, map_sub, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (show w354_23_x ≠ w354_23_y by decide),
      sub_zero, map_one, isUnit_one]

private def w354_23_swap : ParameterLift w354_23_frame.toPolynomialPresentation
    w354_23_frame.toPolynomialPresentation (AlgHom.id S w354_23_line.ring) where
  vars := (Equiv.swap w354_23_x w354_23_y).toEmbedding
  «over» := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.id_apply]
    exact (w354_23_aug_X _).trans (w354_23_aug_X _).symm


local notation "R₀" => P[1] ⧸ hIdeal P[1]

private def w354_23_u : R₀ := Ideal.Quotient.mk _ (MvPolynomial.X 0)

private theorem w354_23_open_etale :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap R₀ (Localization.Away w354_23_u)))) := by
  have he : Algebra.Etale R₀ (Localization.Away w354_23_u) :=
    Algebra.Etale.of_isLocalizationAway w354_23_u
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr he)

private def w354_23_open : (fibre w354_23_line).AffineEtale :=
  @Scheme.AffineEtale.mk _ (CommRingCat.of (Localization.Away w354_23_u))
    (Spec.map (CommRingCat.ofHom (algebraMap R₀ (Localization.Away w354_23_u))))
    w354_23_open_etale

private theorem w354_23_residue_polynomial
    (L : AmbientLift w354_23_frame.toPolynomialPresentation
      ((Scheme.AffineEtale.Spec _).obj w354_23_open)) (p : P[2]) :
    AmbientLift.residue w354_23_open L (L.polynomial p) =
      algebraMap R₀ (Localization.Away w354_23_u) (Ideal.Quotient.mk _ (w354_23_aug p)) := by
  let f := algebraMap R₀ (Localization.Away w354_23_u)
  let g := @Spec.preimage _ w354_23_open.left.unop L.mark.hom
  have hmap : Spec.map (CommRingCat.ofHom L.residual ≫ g) = Spec.map (CommRingCat.ofHom f) := by
    rw [Spec.map_comp]
    have hg : Spec.map g = L.mark.hom := Spec.map_preimage L.mark.hom
    exact (congrArg (fun m ↦ m ≫ Spec.map (CommRingCat.ofHom L.residual)) hg).trans L.mark_over
  have he := congrArg CommRingCat.Hom.hom (Spec.map_injective hmap)
  have happ := DFunLike.congr_fun he (Ideal.Quotient.mk (hIdeal P[1]) (w354_23_aug p))
  change g.hom (L.residual _) = f _ at happ
  exact (congrArg g.hom (L.residual_spec p)).symm.trans happ

private theorem w354_23_unit (L : AmbientLift w354_23_frame.toPolynomialPresentation
      ((Scheme.AffineEtale.Spec _).obj w354_23_open)) :
    IsUnit (AmbientLift.residue w354_23_open L (L.polynomial (MvPolynomial.X w354_23_x))) := by
  have he := w354_23_residue_polynomial L (MvPolynomial.X w354_23_x)
  rw [w354_23_aug_X] at he
  have hu : IsUnit (algebraMap (P[1] ⧸ hIdeal P[1]) (Localization.Away w354_23_u)
      (Ideal.Quotient.mk (hIdeal P[1]) (MvPolynomial.X (0 : Fin 1)))) :=
    IsLocalization.Away.algebraMap_isUnit w354_23_u
  exact he.symm ▸ hu

end WitnessGeometry

section WitnessPoint

-- Lift the rational point x = 1 on the principal open to the dual numbers.

local notation "D" => DualNumber ℚ
local notation "e" => (DualNumber.eps : D)
local notation "R₀" => P[1] ⧸ hIdeal P[1]

private def w354_23_atOne (A : Type*) [CommRing A] : S →+* A :=
  Polynomial.eval₂RingHom (Int.castRingHom A) 1

private theorem w354_23_atOne_h (A : Type*) [CommRing A] :
    w354_23_atOne A ADII.h = 0 := by
  simp only [w354_23_atOne, ADII.h, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_one, sub_self]

private def w354_23_thickPoint : P[2] →+* D :=
  MvPolynomial.eval₂Hom (w354_23_atOne D) fun k ↦ if k = w354_23_y then 1 + e else 1

private theorem w354_23_thickPoint_equation : w354_23_thickPoint w354_23_e = e := by
  simp only [w354_23_thickPoint, w354_23_e, map_sub, MvPolynomial.eval₂Hom_X',
    ↓reduceIte, ite_eq_right (show w354_23_x ≠ w354_23_y by decide), add_sub_cancel_left]

private theorem w354_23_thickPoint_h : w354_23_thickPoint (algebraMap S P[2] ADII.h) = 0 := by
  rw [MvPolynomial.algebraMap_apply, w354_23_thickPoint, MvPolynomial.eval₂Hom_C, Algebra.algebraMap_self, RingHom.id_apply, w354_23_atOne_h]

private def w354_23_linePoint : P[1] →+* ℚ :=
  MvPolynomial.eval₂Hom (w354_23_atOne ℚ) fun _ ↦ 1

private theorem w354_23_linePoint_kills : hIdeal P[1] ≤ RingHom.ker w354_23_linePoint := by
  rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
  rw [MvPolynomial.algebraMap_apply, w354_23_linePoint, MvPolynomial.eval₂Hom_C, Algebra.algebraMap_self, RingHom.id_apply, w354_23_atOne_h]

private def w354_23_residuePoint : R₀ →+* ℚ :=
  Ideal.Quotient.lift _ w354_23_linePoint fun _ hp ↦ RingHom.mem_ker.mp (w354_23_linePoint_kills hp)

private theorem w354_23_residuePoint_unit : IsUnit (w354_23_residuePoint w354_23_u) := by
  change IsUnit (w354_23_linePoint (MvPolynomial.X (0 : Fin 1)))
  rw [w354_23_linePoint, MvPolynomial.eval₂Hom_X']
  exact isUnit_one

private def w354_23_openPoint : Localization.Away w354_23_u →+* ℚ :=
  IsLocalization.Away.lift w354_23_u w354_23_residuePoint_unit

private theorem w354_23_thickPoint_fst :
    (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp w354_23_thickPoint =
      w354_23_linePoint.comp w354_23_aug.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    have hc : w354_23_aug (MvPolynomial.C c) = MvPolynomial.C c := AlgHom.commutes _ _
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hc,
      w354_23_thickPoint, w354_23_linePoint, MvPolynomial.eval₂Hom_C]
    have he : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp (w354_23_atOne D) =
        w354_23_atOne ℚ := by
      apply Polynomial.ringHom_ext
      · intro n
        exact RingHom.congr_fun
          (RingHom.ext_int ((TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp (w354_23_atOne D) |>.comp Polynomial.C)
            ((w354_23_atOne ℚ).comp Polynomial.C)) n
      · simp only [RingHom.comp_apply, w354_23_atOne, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, map_one]
    exact RingHom.congr_fun he c
  · intro k
    simp only [RingHom.comp_apply, w354_23_thickPoint, MvPolynomial.eval₂Hom_X',
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w354_23_aug_X, w354_23_linePoint]
    split_ifs <;> simp

private def w354_23_ideal : Ideal P[2] := hIdeal P[2] ⊔ RingHom.ker w354_23_aug.toRingHom

private theorem w354_23_thickPoint_kills :
    w354_23_ideal ^ 2 ≤ RingHom.ker w354_23_thickPoint := by
  have hm : w354_23_ideal.map w354_23_thickPoint ≤ TrivSqZeroExt.kerIdeal ℚ ℚ := by
    rw [Ideal.map_le_iff_le_comap]
    change hIdeal P[2] ⊔ RingHom.ker w354_23_aug.toRingHom ≤
      Ideal.comap w354_23_thickPoint (TrivSqZeroExt.kerIdeal ℚ ℚ)
    change _ ≤ Ideal.comap w354_23_thickPoint (RingHom.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom)
    rw [RingHom.comap_ker, w354_23_thickPoint_fst, ← RingHom.comap_ker]
    refine sup_le ?_ (Ideal.ker_le_comap w354_23_aug.toRingHom)
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      MvPolynomial.algebraMap_apply, w354_23_linePoint, MvPolynomial.eval₂Hom_C, Algebra.algebraMap_self, RingHom.id_apply, w354_23_atOne_h]
  intro p hp
  have hp' := Ideal.mem_map_of_mem w354_23_thickPoint hp
  rw [Ideal.map_pow] at hp'
  exact RingHom.mem_ker.mpr (Ideal.mem_bot.mp ((pow_le_pow_left' hm 2).trans_eq
    (TrivSqZeroExt.kerIdeal_sq ℚ ℚ) hp'))

private theorem w354_23_thickPoint_extend
    (L : AmbientLift w354_23_frame.toPolynomialPresentation
      ((Scheme.AffineEtale.Spec _).obj w354_23_open)) :
    ∃ φ : L.B →+* D, ∀ p, φ (L.polynomial p) = w354_23_thickPoint p := by
  let J := w354_23_frame.ordinaryIdeal.map L.polynomial
  let f : (P[2] ⧸ w354_23_ideal ^ (1 + 1)) →+* D :=
    Ideal.Quotient.lift _ w354_23_thickPoint (fun _ hp ↦ RingHom.mem_ker.mp (w354_23_thickPoint_kills hp))
  let red : (L.B ⧸ J ^ (1 + 1)) →+* (L.B ⧸ J) :=
    Ideal.Quotient.factor (Ideal.pow_le_self (by decide : 1 + 1 ≠ 0))
  let mark := (@Spec.preimage _ w354_23_open.left.unop L.mark.hom).hom
  let g : (L.B ⧸ J ^ (1 + 1)) →+* ℚ := w354_23_openPoint.comp (mark.comp red)
  let u := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom
  have hcomm : g.comp (L.level 1) = u.comp f := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro p
    have hp : (L.level 1) (Ideal.Quotient.mk (w354_23_ideal ^ (1 + 1)) p) =
        Ideal.Quotient.mk (J ^ (1 + 1)) (L.polynomial p) := L.spec 1 p
    change g ((L.level 1) (Ideal.Quotient.mk (w354_23_ideal ^ (1 + 1)) p)) = u (f (Ideal.Quotient.mk _ p))
    calc
      _ = g (Ideal.Quotient.mk (J ^ (1 + 1)) (L.polynomial p)) := congrArg g hp
      _ = w354_23_openPoint (AmbientLift.residue w354_23_open L (L.polynomial p)) := by rfl
      _ = w354_23_openPoint (algebraMap R₀ _ (Ideal.Quotient.mk _ (w354_23_aug p))) :=
        congrArg w354_23_openPoint (w354_23_residue_polynomial L p)
      _ = w354_23_residuePoint (Ideal.Quotient.mk _ (w354_23_aug p)) :=
        IsLocalization.Away.lift_eq w354_23_u w354_23_residuePoint_unit _
      _ = _ := (RingHom.congr_fun w354_23_thickPoint_fst p).symm
  let : Algebra (P[2] ⧸ w354_23_ideal ^ (1 + 1)) (L.B ⧸ J ^ (1 + 1)) :=
    (L.level 1).toAlgebra
  let : Algebra (P[2] ⧸ w354_23_ideal ^ (1 + 1)) D := f.toAlgebra
  let : Algebra (P[2] ⧸ w354_23_ideal ^ (1 + 1)) ℚ := (u.comp f).toAlgebra
  have : Algebra.Etale (P[2] ⧸ w354_23_ideal ^ (1 + 1)) (L.B ⧸ J ^ (1 + 1)) :=
    L.etale 1
  let gₐ : (L.B ⧸ J ^ (1 + 1)) →ₐ[P[2] ⧸ w354_23_ideal ^ (1 + 1)] ℚ :=
    { g with commutes' := RingHom.congr_fun hcomm }
  let uₐ : D →ₐ[P[2] ⧸ w354_23_ideal ^ (1 + 1)] ℚ :=
    { u with commutes' := fun _ ↦ rfl }
  let ψ := Algebra.FormallySmooth.liftOfSurjective gₐ uₐ
    (fun x ↦ ⟨TrivSqZeroExt.inl x, TrivSqZeroExt.fst_inl ℚ x⟩)
    ⟨2, TrivSqZeroExt.kerIdeal_sq ℚ ℚ⟩
  refine ⟨ψ.toRingHom.comp (Ideal.Quotient.mk _), fun p ↦ ?_⟩
  change ψ (Ideal.Quotient.mk _ (L.polynomial p)) = w354_23_thickPoint p
  rw [← L.spec 1]
  exact ψ.commutes (Ideal.Quotient.mk _ p)

end WitnessPoint

section WitnessNonvanishing

-- Specialization sends every symbol of total degree at least two to zero at this point.

local notation "D" => DualNumber ℚ
local notation "e" => (DualNumber.eps : D)
local notation "A" => P[2]
local notation "Λ" => Localization (scalarDenoms A)

private def w354_23_reducedPoint : (A ⧸ hIdeal A) →ₐ[ℤ] D := by
  let q := Ideal.Quotient.lift (hIdeal A) w354_23_thickPoint (fun a ha ↦ by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ha
    rw [← hb, map_mul, w354_23_thickPoint_h, mul_zero])
  refine { toRingHom := q, commutes' := ?_ }
  intro n
  change q (algebraMap ℤ (A ⧸ hIdeal A) n) = algebraMap ℤ D n
  rw [eq_intCast, eq_intCast, map_intCast]

private def w354_23_rationalPoint : (A ⧸ hIdeal A) ⊗[ℤ] ℚ →ₐ[ℤ] D :=
  Algebra.TensorProduct.lift w354_23_reducedPoint (TrivSqZeroExt.inlAlgHom ℤ ℚ ℚ)
    (fun _ _ ↦ mul_comm _ _)

private def w354_23_mixedPoint : Λ →+* D :=
  w354_23_rationalPoint.toRingHom.comp ((specialize A).comp (algebraMap Λ _))

private theorem w354_23_rationalPoint_tmul (p : A) :
    w354_23_rationalPoint (Ideal.Quotient.mk (hIdeal A) p ⊗ₜ[ℤ] (1 : ℚ)) =
      w354_23_thickPoint p := by
  have he := Algebra.TensorProduct.lift_tmul w354_23_reducedPoint
    (TrivSqZeroExt.inlAlgHom ℤ ℚ ℚ) (fun _ _ ↦ mul_comm _ _)
    (Ideal.Quotient.mk (hIdeal A) p) (1 : ℚ)
  refine he.trans ?_
  rw [map_one, mul_one]
  rfl

private theorem w354_23_mixedPoint_polynomial (p : A) :
    w354_23_mixedPoint (algebraMap A Λ p) = w354_23_thickPoint p := by
  change w354_23_rationalPoint (specialize A (algebraMap Λ _ (algebraMap A Λ p))) = _
  rw [specialize_numerator, w354_23_rationalPoint_tmul]

private theorem w354_23_mixedPoint_tail (v : w354_23_data.mixedSpan) (hv : v ∈ w354_23_data.tail 2) :
    w354_23_mixedPoint v.val = 0 := by
  change v ∈ Submodule.span A (w354_23_data.generator '' {ν | 2 ≤ ∑ i, ν i}) at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨ν, hν, rfl⟩ := hv
    let μ : Fin 1 → ℕ := ν
    have hk : 2 ≤ μ 0 := (Fin.sum_univ_one μ) ▸ hν
    change w354_23_mixedPoint (∏ i : Fin 1,
      w354_23_data.power (μ i) (algebraMap A Λ w354_23_e)) = 0
    rw [Fin.prod_univ_one]
    change w354_23_rationalPoint (specialize A (algebraMap Λ _
      (w354_23_data.power (μ 0) (algebraMap A Λ w354_23_e)))) = 0
    have hmem : w354_23_e ∈ RingHom.ker w354_23_data.ε.toRingHom := w354_23_ker_aug ▸
      Ideal.subset_span (Set.mem_singleton w354_23_e)
    have hpow : e ^ μ 0 = 0 := pow_eq_zero_of_le hk (DualNumber.eps_pow_two (R := ℚ))
    rw [w354_23_data.specialize_power _ hmem, rationalGamma, map_mul, map_pow,
      w354_23_rationalPoint_tmul, w354_23_thickPoint_equation, hpow, zero_mul]
  | zero => exact map_zero w354_23_mixedPoint
  | add v w _ _ hv hw => rw [Submodule.coe_add, map_add, hv, hw, zero_add]
  | smul p v _ hv => rw [Submodule.coe_smul, Algebra.smul_def, map_mul, hv, mul_zero]

private theorem w354_23_mixedPoint_level (v : w354_23_data.mixedSpan) (hv : v ∈ w354_23_data.level 2 2) :
    w354_23_mixedPoint v.val = 0 := by
  change v ∈ (algebraMap S A ADII.h ^ 2) • (⊤ : Submodule A w354_23_data.mixedSpan) ⊔
    (algebraMap S A (ADII.d 2)) • w354_23_data.tail 2 at hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨x', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨y', hy', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  simp only [Submodule.coe_add, Submodule.coe_smul, Algebra.smul_def, map_add, map_mul,
    w354_23_mixedPoint_polynomial, map_pow, w354_23_thickPoint_h, zero_pow (by decide : 2 ≠ 0),
    w354_23_mixedPoint_tail y' hy', zero_mul, mul_zero, zero_add]

private theorem w354_23_nonzero
    (L : AmbientLift w354_23_frame.toPolynomialPresentation
      ((Scheme.AffineEtale.Spec _).obj w354_23_open)) :
    (L.elementary (L.polynomial w354_23_e) (w354_23_data.generator 0)).val 1 ≠ 0 := by
  obtain ⟨φ, hφ⟩ := w354_23_thickPoint_extend L
  let : Algebra A L.B := L.polynomial.toAlgebra
  let : Algebra L.B D := φ.toAlgebra
  let : Algebra A D := w354_23_thickPoint.toAlgebra
  have hTower : IsScalarTower A L.B D := IsScalarTower.of_algebraMap_eq fun p ↦ (hφ p).symm
  let f : w354_23_data.mixedSpan →ₗ[A] D :=
    { toFun := fun v ↦ w354_23_mixedPoint v.val
      map_add' := fun x y ↦ map_add w354_23_mixedPoint x.val y.val
      map_smul' := by
        intro p v
        rw [RingHom.id_apply, Submodule.coe_smul, Algebra.smul_def, map_mul,
          w354_23_mixedPoint_polynomial]
        rfl }
  let detector := f.liftBaseChange L.B
  have hker : L.levelModule 1 ≤ LinearMap.ker detector := by
    change (w354_23_data.level 2 2).baseChange L.B ≤ _
    rw [Submodule.baseChange_le_iff_le_comap]
    intro v hv
    change detector (1 ⊗ₜ[A] v) = 0
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    exact w354_23_mixedPoint_level v hv
  intro hz
  have h := hker ((Submodule.Quotient.mk_eq_zero (L.levelModule 1)).mp hz)
  change detector (L.polynomial w354_23_e ⊗ₜ[A] w354_23_data.generator 0) = 0 at h
  rw [LinearMap.liftBaseChange_tmul] at h
  change φ (L.polynomial w354_23_e) * w354_23_mixedPoint (w354_23_data.mixed 0) = 0 at h
  have hp : φ (L.polynomial w354_23_e) = e := (hφ w354_23_e).trans w354_23_thickPoint_equation
  have hv : w354_23_mixedPoint (w354_23_data.mixed 0) = 1 :=
    (congrArg w354_23_mixedPoint w354_23_data.mixed_zero).trans (map_one _)
  have he : e = 0 := (mul_one e).symm.trans ((congrArg₂ (· * ·) hp hv).symm.trans h)
  have hc := congrArg TrivSqZeroExt.snd he
  exact one_ne_zero (show (1 : ℚ) = 0 from hc)

end WitnessNonvanishing

/-- Paper: Complete Lemma A.3.6.6, p. 502. For the affine line with two ambient parameters
augmenting to its coordinate, the homotopy on the open where that coordinate is invertible
sends the first parameter differential to the difference of the parameters. This survives
in the finite envelope quotient at precision `(2, 2)`. -/
theorem sheaf_transposition_prolongation_witness :
    let R := P[1]
    let X : AffineChart := ⟨CommAlgCat.of S R, 1, Graph.identityChart 1⟩
    ∃ (T : FramedPresentation X.chart) (i j : Fin T.vars)
      (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S R))
      (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
      (E : SheafTranspositionProlongation T l i j hne hs)
      (V : (fibre X).AffineEtale)
      (L : AmbientLift T.toPolynomialPresentation ((siteSpec _).obj V))
      (I : Fin 1 ↪o Fin T.vars) (J : Fin 0 ↪o Fin T.vars),
      T.vars = 2 ∧ T.data.arity = 1 ∧
      T.data.ε (MvPolynomial.X i) = MvPolynomial.X 0 ∧
      (∀ k, T.data.equation k = MvPolynomial.X (R := S) j - MvPolynomial.X (R := S) i) ∧
      IsUnit (AmbientLift.residue V L (L.polynomial (MvPolynomial.X i))) ∧ I 0 = i ∧
      let D := (E.atAffine V L).prolongation.homotopy
      let v := L.elementary (L.polynomial (MvPolynomial.X (R := S) j - MvPolynomial.X (R := S) i))
        (T.data.generator 0)
      D.hom 1 0 (fun K ↦ if K = I then 1 else 0) J = v ∧ v.val 1 ≠ 0 := by
  let T := w354_23_frame
  let i := w354_23_x
  let j := w354_23_y
  let l := w354_23_swap
  have hne : i ≠ j := by decide
  have hs : ∀ k, l.vars k = Equiv.swap i j k := fun _ ↦ rfl
  obtain ⟨E⟩ := sheaf_transposition_prolongation T l i j hne hs
  let V := w354_23_open
  obtain ⟨L⟩ := exists_ambientLift T.toPolynomialPresentation V
  let I : Fin 1 ↪o Fin T.vars := OrderEmbedding.ofStrictMono (fun _ ↦ i)
    (fun a b hab ↦ False.elim ((ne_of_lt hab) (Subsingleton.elim a b)))
  let J : Fin 0 ↪o Fin T.vars := Fin.castLEOrderEmb (Nat.zero_le _)
  refine ⟨T, i, j, l, hne, hs, E, V, L, I, J, rfl, rfl, w354_23_aug_X i,
    fun _ ↦ rfl, w354_23_unit L, rfl, ?_, w354_23_nonzero L⟩
  have hvalue := w354_23_affine_value T l L i j hne hs (E.atAffine V L).prolongation I rfl J
  refine (congrArg (fun input : L.ordinaryComplex.X 1 ↦
    (E.atAffine V L).prolongation.homotopy.hom 1 0 input J) ?_).trans hvalue
  funext K
  by_cases h : K = I <;> simp only [h, ite_true, ite_false]

end Masullo.ADI.EtaleSite
