module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientForms_Tower
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisNerve

/-!
# The smooth presentation on a mixed chart

Complete II.3.5.2.2, p. 189. We work with one choice of section at one
base precision. The second factorial order in GB starts at one.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.AmbientForms

open AlgebraicGeometry CategoryTheory Limits Crystalline DividedPowers
open Masullo.PartII.Chapter2 SpecialDiagonal SmoothLift CrisNerve VerticalForms

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]

attribute [local instance] CrisNerve.finiteType

section

private theorem compatible {V B : DividedPowerRing.{u}}
    (q : DPMorphism V.dividedPowers B.dividedPowers) :
    DividedPowerRing.IsCompatible V B q.toRingHom := by
  unfold DividedPowerRing.IsCompatible
  rw [Ideal.add_eq_sup, sup_eq_left.mpr q.ideal_comp]
  exact ⟨B.dividedPowers, q.isDPMorphism, (DPMorphism.id _).isDPMorphism⟩

end

variable (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+) (s : ChartSection M.base a.len n)

local notation "Dn" => truncation (baseEnvelope M.base a.len) n
local notation "Amb" => chartAmbient M a.len n s

/-- Paper: Complete II.3.5.2.2, p. 189. The extended PD algebra, augmented by
`chartAmbientResidue`, as a GB crystalline object over the actual base. -/
@[expose] def ambientObject : Cris (base M a n) :=
  letI := (chartAmbientStructure M a.len n s).toRingHom.toAlgebra
  { B := Amb
    alg := (chartAmbientStructure M a.len n s).toRingHom.toAlgebra
    compatible := by exact compatible (chartAmbientStructure M a.len n s)
    augmentation := {
      __ := chartAmbientResidue M a.len n s
      commutes' := RingHom.congr_fun (chartAmbientResidue_structure M a.len n s) }
    surjective := chartAmbientResidue_surjective M a.len n s
    ker_eq := ker_chartAmbientResidue M a.len n s
    bounded := ⟨⟨n.val.factorial, Nat.factorial_pos _⟩, n, chartAmbient_order M a.len n s⟩ }

theorem ambientSmooth : Algebra.Smooth Dn (ambientObject M a n s).B :=
  (chartAmbient_smooth M a.len n s).toAlgebra

attribute [local instance] ambientSmooth

local notation "Z" => ambientObject M a n s

/-- Paper: GB Proposition 5.2.1, p. 28. The smooth algebra is the ambient
algebra itself, with the reduction to the functions of the étale chart. -/
@[expose] def T : CrystalPresentation (base M a n) := presentation Z

theorem T_apply (b : Amb) : (T M a n s).π b = chartAmbientResidue M a.len n s b := by rfl

theorem extended : (Z).B.ideal = (Dn).ideal.map (algebraMap Dn (Z).B) :=
  chartAmbient_ideal_eq M a.len n s

/-- The underlying PD ring is the relative PD envelope exhibited on the chart. -/
theorem ambientObject_envelope : (Z).B = (chartAmbientEnvelope M a.len n s).object :=
  (chartAmbientEnvelope_object M a.len n s).symm

/-- The order of the ambient envelope is the bound on the GB object. -/
theorem bound : Slot.Bound Z (n.val - 1) := by
  change order Amb (n.val - 1 + 1) = ⊥
  rw [Nat.sub_add_cancel n.pos]
  exact chartAmbient_order M a.len n s

/-- At every order at least `n` the GB tower has stabilized. -/
@[expose] def stage (i : ℕ) (hi : n.val ≤ i + 1) :
    Z ≅ (T M a n s).fiber i :=
  stable Z (extended M a n s) ((bound M a n s).mono (show n.val - 1 ≤ i by omega))

theorem stage_apply (i : ℕ) (hi : n.val ≤ i + 1) (x : Amb) :
    (stage M a n s i hi).hom.hom x = (T M a n s).parameterMap i x :=
  stable_apply Z _ _ x

/-- Paper: Complete II.3.5.2.2, p. 189. The actual affine limit is the
ordinary de Rham complex of the smooth lift over the fixed base precision. -/
@[expose] def iso : L (T M a n s) ≅ KaehlerDifferential.deRhamComplex Dn (Z).B :=
  comparison Z (extended M a n s) (bound M a n s)

/-- The compatible word of the smooth presentation. -/
@[expose] def family {k : ℕ} (b : Amb) (w : Fin k → Amb) : (L (T M a n s)).X k :=
  limitWord Z (extended M a n s) b w

theorem family_apply (i : ℕᵒᵖ) {k : ℕ} (b : Amb) (w : Fin k → Amb) :
    (limit.π ((T M a n s).factorialTower ⋙ D (base M a n)) i).f k (family M a n s b w) =
      word ((T M a n s).fiber i.unop) ((T M a n s).parameterMap i.unop b)
        ((T M a n s).parameterMap i.unop ∘ w) :=
  limitWord_apply Z _ i b w

theorem family_d {k : ℕ} (b : Amb) (w : Fin k → Amb) :
    (L (T M a n s)).d k (k+1) (family M a n s b w) = family M a n s 1 (Fin.cons b w) :=
  d_limitWord Z _ b w

theorem iso_apply {k : ℕ} (b : (Z).B) (w : Fin k → (Z).B) :
    (iso M a n s).hom.f k (family M a n s b w) =
      b • exteriorPower.ιMulti (Z).B k (fun i ↦ KaehlerDifferential.D Dn (Z).B (w i)) :=
  comparison_apply Z _ _ b w

/-- The linear degree-zero comparison with the ambient ring. -/
@[expose] def degreeZero : (L (T M a n s)).X 0 ≅ ModuleCat.of Dn (Z).B :=
  zero Z (extended M a n s) (bound M a n s)

theorem degreeZero_apply (b : Amb) (w : Fin 0 → Amb) :
    (degreeZero M a n s).hom (family M a n s b w) = b :=
  zero_apply Z _ _ b w

/-- The polynomial presentation of the same closed chart, with one copy of the labels. -/
@[expose] def polynomial : CrystalPresentation (base M a n) where
  P := MvPolynomial M.fibre.V Dn
  smooth := ⟨inferInstance, inferInstance⟩
  π := present M a n
  surjective := present_surjective M a n

/-- The chosen lifts of the labels come from the chart functions. -/
@[expose] def parameter (v : M.fibre.V) : Amb := chartAmbientFibre M a.len n s v.val

/-- The algebra map on one polynomial block. -/
@[expose] def evaluate : (polynomial M a n).P →ₐ[Dn] (T M a n s).P :=
  MvPolynomial.aeval (R := Dn) (S₁ := (Z).B) (parameter M a n s)

theorem evaluate_apply (v : M.fibre.V) :
    evaluate M a n s (MvPolynomial.X v) = parameter M a n s v :=
  MvPolynomial.aeval_X (R := Dn) (S₁ := (Z).B) (parameter M a n s) v

theorem evaluate_over : (T M a n s).π.comp (evaluate M a n s) = (polynomial M a n).π := by
  refine MvPolynomial.algHom_ext fun v ↦ ?_
  exact (congrArg (T M a n s).π (evaluate_apply M a n s v)).trans
    ((RingHom.congr_fun (chartAmbientResidue_fibre M a.len n s) v.val).trans
      (present_X M a n v).symm)

/-- The induced map of towers from polynomial parameters to the smooth lift. -/
@[expose] def evaluateTower :
    (polynomial M a n).factorialTower ⟶ (T M a n s).factorialTower :=
  CrystalPresentation.factorialTowerMap (evaluate M a n s) (evaluate_over M a n s)

theorem evaluateTower_apply (i : ℕᵒᵖ) (p : MvPolynomial M.fibre.V Dn) :
    ((evaluateTower M a n s).app i).hom ((polynomial M a n).parameterMap i.unop p) =
      (T M a n s).parameterMap i.unop (evaluate M a n s p) :=
  CrystalPresentation.factorialTowerMap_apply (evaluate M a n s) (evaluate_over M a n s) i p

/-- Evaluation acts on the actual vertical words at every factorial precision. -/
theorem evaluateTower_word (i : ℕᵒᵖ) {k : ℕ} (p : MvPolynomial M.fibre.V Dn)
    (w : Fin k → MvPolynomial M.fibre.V Dn) :
    ((D (base M a n)).map ((evaluateTower M a n s).app i)).f k
      (word ((polynomial M a n).fiber i.unop) ((polynomial M a n).parameterMap i.unop p)
        ((polynomial M a n).parameterMap i.unop ∘ w)) =
    word ((T M a n s).fiber i.unop) ((T M a n s).parameterMap i.unop (evaluate M a n s p))
      ((T M a n s).parameterMap i.unop ∘ evaluate M a n s ∘ w) := by
  refine (map_word ((evaluateTower M a n s).app i) _ _).trans ?_
  exact congrArg₂ (word ((T M a n s).fiber i.unop)) (evaluateTower_apply M a n s i p)
    (funext fun j ↦ evaluateTower_apply M a n s i (w j))

section

private theorem mapQuasiIso {V : DividedPowerRing.{u}} {S : CrisBase V}
    [Algebra.FiniteType V S.R] (P Q : CrystalPresentation S) (q : P.factorialTower ⟶ Q.factorialTower) :
    QuasiIso (lim.map (Functor.whiskerRight q (D S))) := by
  obtain ⟨_, _, ⟨a⟩, ⟨b⟩⟩ := P.framed_retract
  obtain ⟨_, _, ⟨c⟩, ⟨d⟩⟩ := Q.framed_retract
  exact VerticalForms.quasiIso a b c d q (Q.nonempty_factorialTower_hom P).some

end

/-- The map from completed polynomial forms to ordinary forms on the lift. -/
@[expose] def polynomialForms : L (polynomial M a n) ⟶ KaehlerDifferential.deRhamComplex Dn (Z).B :=
  lim.map (Functor.whiskerRight (evaluateTower M a n s) (D (base M a n))) ≫ (iso M a n s).hom

/-- Evaluation on a compatible family of polynomial words. -/
theorem polynomialForms_apply {k : ℕ} (p : MvPolynomial M.fibre.V Dn)
    (w : Fin k → MvPolynomial M.fibre.V Dn) :
    (polynomialForms M a n s).f k (parameterWord (polynomial M a n) p w) =
      (show (Z).B from evaluate M a n s p) • exteriorPower.ιMulti (Z).B k
        (fun i ↦ KaehlerDifferential.D Dn (Z).B (evaluate M a n s (w i))) :=
  (congrArg ((iso M a n s).hom.f k) (map_parameterWord Z (polynomial M a n)
    (extended M a n s) (evaluate M a n s) (evaluate_over M a n s) p w)).trans
    (iso_apply M a n s _ (evaluate M a n s ∘ w))

/-- Paper: Complete II.3.5.2.2, p. 189, and GB §4.3. Evaluation on the chosen
lifts is a quasi-isomorphism on the ordinary limits of the vertical complexes. -/
theorem polynomialForms_quasiIso : QuasiIso (polynomialForms M a n s) := by
  have := mapQuasiIso (polynomial M a n) (T M a n s) (evaluateTower M a n s)
  exact quasiIso_comp (hφ := this) (hφ' := quasiIso_of_isIso (iso M a n s).hom) _ _

end Masullo.PartII.Chapter3.EtaleMixed.AmbientForms
