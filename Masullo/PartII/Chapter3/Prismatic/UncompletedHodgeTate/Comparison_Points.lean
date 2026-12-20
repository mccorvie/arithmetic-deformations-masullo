module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Evaluation
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Coordinates

/-! Complete, Lemma II.3.1.2.1, pp. 173–174. On a lift of the smooth algebra,
substitute x + t y at each vertex. A degreewise calculation of the values
then gives the cosimplicial structure and the divided edge formula. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
open CategoryTheory AlgebraicTopology ADII.Hab ADII.Hab.TangentNerve
open ADII.Hab.PowerDescent ADII.ToricPresentation KaehlerDifferential
open scoped TensorProduct Simplicial ChangeOfRings

variable {V K D B : Type} [CommRing V] [CommRing K] [Algebra V K]
  [CommRing D] [CommRing B] [Algebra D B] {g : V →+* D} {t : V} {d : ℕ}
  (Z : PolynomialNerve V K d) (L : ChartLift B g t) (x : Fin d → L.U)

local notation "u" => algebraMap V (ChartLift.U L) t
local notation "index[" i "]" => Fin (((i)+1)*d)

/-- The block of values assigned to the variables at one point. -/
@[expose] def vertexValues (i : ℕ) (j : index[i]) := x (finProdFinEquiv.symm j).2

/-- Integral evaluations of a chart, before reducing the parameter. -/
structure Displacements where
  eval : ∀ (i : ℕ), (Fin (i+1) → Fin d → L.U) → Z.ring i →ₐ[V] L.U
  variable_value : ∀ i y (j : index[i]),
    eval i y ⟨MvPolynomial.X j,Z.hasX i j⟩ =
      x (finProdFinEquiv.symm j).2 + u * y (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  divided : ∀ i, DividedChart (Z.ring i) t (vertexValues L x i)

/-- Denominator clearing constructs every integral evaluation. -/
theorem displacements_exist (hi : Function.Injective (algebraMap V K))
    (hd : ∀ i, DividedChart (Z.ring i) t (vertexValues L x i)) :
    Nonempty (Displacements Z L x) := by
  choose a ha using fun i (y : Fin (i+1) → Fin d → L.U) =>
    (hd i).evaluate hi L.regular (fun j => y (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
  exact ⟨⟨a, ha, hd⟩⟩

namespace Displacements
variable {Z L x} (F : Displacements Z L x)

theorem eval_subst {i j : ℕ} (f : Fin (i+1) → Fin (j+1))
    (y : Fin (j+1) → Fin d → L.U) (z : Z.ring i) :
    F.eval j y (Z.subst f z) = F.eval i (y ∘ f) z := by
  suffices (F.eval j y).comp (Z.subst f) = F.eval i (y ∘ f) from DFunLike.congr_fun this z
  apply (F.divided i).ext L.regular
  intro k
  have he : Z.subst f ⟨MvPolynomial.X k,Z.hasX i k⟩ =
      ⟨MvPolynomial.X (blockIndex f k),Z.hasX j _⟩ := by
    apply Subtype.ext
    rw [PolynomialNerve.subst_val]
    exact MvPolynomial.rename_X _ _
  rw [AlgHom.comp_apply, he, F.variable_value, F.variable_value]
  simp only [blockIndex, Equiv.symm_apply_apply, Function.comp_apply]

/-- A single variable in degree zero. -/
@[expose] def variableAt (Z : PolynomialNerve V K d) (j : Fin d) : Z.ring 0 :=
  ⟨MvPolynomial.X (finProdFinEquiv (0,j)),Z.hasX _ _⟩

private theorem eval_vertex (j : Fin d) (y : Fin 1 → Fin d → L.U) :
    F.eval 0 y (variableAt Z j) = x j + u * y 0 j := by
  rw [variableAt, F.variable_value, Equiv.symm_apply_apply]

private theorem eval_divided (j : Fin d) (z : Z.ring 1) (hz : t • z = chartStep Z 0 (variableAt Z j))
    (y : Fin 2 → Fin d → L.U) :
    F.eval 1 y z = y 1 j - y 0 j := by
  apply L.regular
  beta_reduce
  rw [← (F.eval 1 y).commutes, ← map_mul, ← Algebra.smul_def, hz, chartStep, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, one_smul, ← sub_eq_add_neg,
    map_sub, F.eval_subst, F.eval_subst, F.eval_vertex, F.eval_vertex, add_sub_add_left_eq_sub,
    (F.eval 1 y).commutes, mul_sub]
  rfl

variable (v : Fin d → Ω[B⁄D])
local notation "T" => tangent B v
local notation "Q[" i "]" => ((Fin ((i)+1) → Fin d → B) ⧸ diagonal (T) i)
local notation "O[" i "]" => SymmetricAlgebra B (Module.Dual B Q[i])
/-- Identify the chart in degree i by the values of its functions on integral lifts. -/
structure Stage (i : ℕ) where
  coord : (ModuleCat.extendScalars g).obj (Z.modules.obj ⦋i⦌) ≃ₗ[D] O[i]
  formula : ∀ (y : Fin (i+1) → Fin d → L.U) (z : Z.ring i),
    value ((diagonal (T) i).mkQ (fun a b => L.reduce (y a b)))
      (coord ((1 : D) ⊗ₜ[V,g] z)) = L.reduce (F.eval i y z)

variable [Algebra ℚ B] [Module.Projective B Ω[B⁄D]] [Module.Finite B Ω[B⁄D]]

/-- Equality on all lifted displacements determines the polynomial on the quotient. -/
theorem point_ext (hv : Submodule.span B (Set.range v) = ⊤) (i : ℕ) {p q : O[i]}
    (h : ∀ y : Fin (i+1) → Fin d → L.U,
      value ((diagonal (T) i).mkQ (fun a b => L.reduce (y a b))) p =
      value ((diagonal (T) i).mkQ (fun a b => L.reduce (y a b))) q) : p = q := by
  obtain ⟨a,ha⟩ := tangent_split hv
  let := projective_quotient a ha i
  apply value_ext
  intro z
  obtain ⟨w,rfl⟩ := (diagonal (T) i).mkQ_surjective z
  choose y hy using fun a b => L.onto (w a b)
  have he : (fun a b => L.reduce (y a b)) = w := funext fun a => funext fun b => hy a b
  exact he ▸ h y


/-- Testing on the lifts suffices to prove naturality in all simplicial operators. -/
def chart (hv : Submodule.span B (Set.range v) = ⊤) (a : ∀ i, F.Stage v i) :
    TangentChart (R := D) (B := B) (Z.modules ⋙ ModuleCat.extendScalars g) v where
  coord i := (a i).coord
  naturality {i j} f z := by
    let b := ModuleCat.ofHom ((reindex (T) f.toOrderHom).toLinearMap.restrictScalars D)
    suffices (ModuleCat.extendScalars g).map (Z.modules.map f) ≫ (a j).coord.toModuleIso.hom =
        (a i).coord.toModuleIso.hom ≫ b from ConcreteCategory.congr_hom this z
    apply ModuleCat.ExtendScalars.hom_ext
    intro w
    change (a j).coord ((1 : D) ⊗ₜ[V,g] Z.subst f.toOrderHom (w : Z.ring i)) =
      reindex (T) f.toOrderHom ((a i).coord ((1 : D) ⊗ₜ[V,g] (w : Z.ring i)))
    apply point_ext (L := L) v hv j
    intro y
    erw [(a j).formula, F.eval_subst, value_reindex, select_mk]
    exact ((a i).formula (y ∘ f.toOrderHom) _).symm

/-- Multiplication and the reduced values of the labels and their first
differences follow from the same degreewise formula. -/
theorem chart_values (hv : Submodule.span B (Set.range v) = ⊤) (a : ∀ i, F.Stage v i) :
    let c := F.chart v hv a
    let f := onIntegral Z v g c
    (∀ (i : ℕ) (z w : Z.ring i), f i (z * w) = f i z * f i w) ∧
      f 0 1 = 1 ∧
      (∀ j, f 0 (variableAt Z j) = algebraMap B _ (L.reduce (x j))) ∧
      (∀ j (z : Z.ring 1), t • z = chartStep Z 0 (variableAt Z j) →
        f 1 z = coordinate (T) (0 : Fin 1) (LinearMap.proj j)) := by
  intro c f
  have he (i : ℕ) (y : Fin (i+1) → Fin d → L.U) (z : Z.ring i) :
      value ((diagonal (T) i).mkQ (fun a b => L.reduce (y a b))) (f i z) =
        L.reduce (F.eval i y z) := (a i).formula y z
  refine ⟨fun i z w => point_ext (L := L) v hv i fun y => ?_,
    point_ext (L := L) v hv 0 fun y => ?_,
    fun j => point_ext (L := L) v hv 0 fun y => ?_,
    fun j z hz => point_ext (L := L) v hv 1 fun y => ?_⟩
  · rw [he, map_mul (value _), he, he, map_mul, map_mul]
  · rw [he, map_one, map_one, map_one]
  · have ht : L.reduce (u) = 0 := (L.kernel _).mpr dvd_rfl
    rw [he, F.eval_vertex, map_add, map_mul, ht, zero_mul, add_zero, AlgHom.commutes]
    rfl
  · rw [he, F.eval_divided j z hz, map_sub, value_coordinate, difference_mk]
    rfl

end Displacements
end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
