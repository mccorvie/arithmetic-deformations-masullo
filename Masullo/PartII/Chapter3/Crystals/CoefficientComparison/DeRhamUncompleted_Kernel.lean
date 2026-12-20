module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Evaluation
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Substitutions
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Cartan

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.First
open AlgebraicGeometry CategoryTheory Opposite Masullo.PartII.Chapter2 CompletionBridge
open SimplexCategory Crystalline DividedPowers
open scoped Classical Simplicial TensorProduct
attribute [local instance] dpMorphismRingHomClass
universe u
open exteriorPower
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
local notation "R₀" => A ⧸ G.I
variable (T : EtaleStratified N f) (C : Chart f)
local notation "Env" => etalePDRing f (C,⦋0⦌)

local notation "V₀" => terms f N T C
local notation "K" p:arg => (V₀) ⊗[R₀] (⋀[R₀]^(p) (Chart.V C →₀ R₀))
local notation "wedge" v:arg => ιMulti R₀ _ ((fun j : Chart.V C => Finsupp.single j (1 : R₀)) ∘ v)

private theorem model (p : ℕ) :
    ∃ e : K p ≃ₗ[R₀] (((source f N).obj T).X p).obj C, ∀ x (v : Fin p → C.V),
      e (x ⊗ₜ[R₀] wedge v) = word f N T C p x v := by
  cases p with
  | zero =>
    refine ⟨SlotKoszul.emptyEquiv R₀ (V₀) C.V,fun x v => ?_⟩
    have h : (fun j : C.V => Finsupp.single j (1 : R₀)) ∘ v = Fin.elim0 :=
      funext fun k => k.elim0
    rw [h]
    exact SlotKoszul.empty_apply x
  | succ p => exact ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩

private def equiv (p : ℕ) : K p ≃ₗ[R₀] (((source f N).obj T).X p).obj C := (model f N T C p).choose

private def diff (p : ℕ) : K p →ₗ[R₀] K (p+1) :=
  (equiv f N T C (p+1)).symm.toLinearMap.comp
    (((((source f N).obj T).d p (p+1)).app C).hom.comp (equiv f N T C p).toLinearMap)

private def test (p : ℕ) : K p →+ quotientForms f N T C p :=
  (projection f N T C p).hom.toAddMonoidHom.comp (equiv f N T C p).toAddMonoidHom

private theorem differential_word (p : ℕ) (x : V₀) (v : Fin p → C.V) :
    diff f N T C p (x ⊗ₜ[R₀] wedge v) = ∑ i : C.V,
      connection f N T C i x ⊗ₜ[R₀] wedge (Fin.cons i v) := by
  apply (equiv f N T C (p+1)).injective
  simp only [diff,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,map_sum]
  have he (p) (x : V₀) (v : Fin p → C.V) :
      equiv f N T C p (x ⊗ₜ[R₀] wedge v) = word f N T C p x v :=
    (model f N T C p).choose_spec x v
  simp only [he]
  exact word_d f N T C p x v

private theorem test_word (p : ℕ) (x : V₀) (v : Fin p → C.V) :
    test f N T C p (x ⊗ₜ[R₀] wedge v) = quotientWord f N T C p x v :=
  (congrArg (projection f N T C p) ((model f N T C p).choose_spec x v)).trans
    (projection_word f N T C p x v)

private theorem tensor_kernel [Smooth f] (p : ℕ) (x : K p)
    (hx : test f N T C p x = 0) (hdx : diff f N T C p x = 0) :
    match p,x with
    | 0,x => x = 0
    | j+1,x => ∃ y, test f N T C j y = 0 ∧ diff f N T C j y = x := by
  let V : ModuleCat.{u} (Env) := T.obj.obj (op (op (C,⦋0⦌)))
  let mV : Module (Env) V := inferInstance
  let := (completedPDScalars f (C,⦋0⦌)).toAlgebra
  let : Module R₀ V := Module.compHom V (completedPDScalars f (C,⦋0⦌))
  let tower : IsScalarTower R₀ (Env) V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let := (chartScalars f C.U).toAlgebra
  let := (residue f C).toAlgebra
  let D : C.V → (Env) →ₗ[R₀] (Env) := fun i =>
    { deriv f C 0 i with
      map_smul' := fun r t => by
        change deriv f C 0 i (r • t) = r • deriv f C 0 i t
        rw [Algebra.smul_def,Algebra.smul_def]
        exact scalar f C 0 i r t }
  obtain ⟨g,hg,hr⟩ := Pair.section_exists f C
  let s : C.U.left.unop →ₐ[R₀] (Env) := { g with commutes' := hg }
  obtain ⟨h⟩ := integrals f N T C g hg hr
  have hy (k j : C.V) : D k (Pair.variableAt f C j) =
      @ite _ (k = j) (Classical.propDecidable _) (1 : Env) 0 :=
    (Pair.variable_d f C k j).trans (by split <;> rfl)
  have hv : algebraMap (Env) C.U.left.unop ∘ Pair.variableAt f C =
      fun j : C.V => j.val := funext (Pair.variable_residue f C)
  have hq (p) (x : V) (v : Fin p → C.V) :
      test f N T C p (x ⊗ₜ[R₀] wedge v) =
        (show quotientForms f N T C p from
          (((1 : C.U.left.unop) ⊗ₜ[Env] (show V from x)) ⊗ₜ[C.U.left.unop]
            ιMulti C.U.left.unop p (KaehlerDifferential.D R₀ C.U.left.unop ∘
              algebraMap (Env) C.U.left.unop ∘ Pair.variableAt f C ∘ v))) := by
    rw [← Function.comp_assoc (algebraMap (Env) C.U.left.unop),hv]
    exact test_word f N T C p x v
  have he := @Motion.kernel R₀ (Env) V C.V _ _ _ _ _ _ tower _ D (fun i => (connection f N T C i).toAddMonoidHom)
    (diff f N T C) C.U.left.unop _ _ _ s (mul f C 0) (comm f C 0) (leibniz f N T C) (differential_word f N T C)
    (test f N T C) (Pair.variableAt f C) hy hq h p x hx hdx
  cases p <;> exact he

/-- On one affine étale presentation the PD Koszul complex has exact
kernel over the quotient by the completed divided power ideal. -/
public theorem exact_kernel [Smooth f]
    (p : ℕ) (x : (((source f N).obj T).X p).obj C)
    (hx : projection f N T C p x = 0)
    (hd : ((((source f N).obj T).d p (p+1)).app C) x = 0) :
    ∃ y, projection f N T C (p-1) y = 0 ∧
      ((((source f N).obj T).d (p-1) p).app C) y = x := by
  obtain ⟨z,rfl⟩ := (equiv f N T C p).surjective x
  have hdz : diff f N T C p z = 0 :=
    (congrArg (equiv f N T C (p+1)).symm hd).trans (map_zero _)
  have hz := tensor_kernel f N T C p z hx hdz
  cases p with
  | zero =>
    change z = 0 at hz
    exact ⟨0,map_zero _, (map_zero _).trans ((congrArg (equiv f N T C 0) hz).trans
      (map_zero _)).symm⟩
  | succ p =>
    obtain ⟨y,hy,h⟩ := hz
    exact ⟨equiv f N T C p y,hy,(equiv f N T C (p+1)).symm_apply_eq.mp h⟩

end Masullo.ADIV.UncompletedCoefficientComparison.First
