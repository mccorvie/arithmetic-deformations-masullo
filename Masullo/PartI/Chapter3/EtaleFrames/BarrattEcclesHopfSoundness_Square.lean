module

public import Masullo.PartI.Chapter3.EtaleFrames.DerivedMonoidalBridge_Algebra

/-!
# The target of the path fibration

The square of an algebra is the product indexed by the two endpoints.
The projections jointly detect each of the six action laws, and the
pairing is the unique algebra map inducing the given components.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.BEAlgebra

open CategoryTheory HomologicalComplex BarrattEccles

variable {R : CommRingCat.{0}} (A : BEAlgebra R)

namespace Square

/-- Two copies of the underlying complex, with the pointwise differential. -/
@[expose] def complex : CochainComplex (ModuleCat.{0} R) ℤ where
  X n := ModuleCat.of R (Bool → A.X.X n)
  d i j := ModuleCat.ofHom (LinearMap.pi fun t : Bool =>
    (A.X.d i j).hom.comp (LinearMap.proj t))
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext t
    exact ConcreteCategory.congr_hom (A.X.shape i j h) (x t)
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext t
    exact ConcreteCategory.congr_hom (A.X.d_comp_d i j k) (x t)

private def action {r n : ℕ} (p : Fin r → ℤ) :
    ((BE R).obj r).X n →ₗ[R] ((Π i, (complex A).X (p i)) →ₘₗ[R]
      (complex A).X ((∑ i, p i) - n)) where
  toFun a := MultilinearMap.pi fun t : Bool =>
    (A.act p a).compLinearMap (fun _ => LinearMap.proj t)
  map_add' a b := by
    apply MultilinearMap.ext
    intro x
    funext t
    exact DFunLike.congr_fun (map_add (A.act p) a b) (fun i => x i t)
  map_smul' c a := by
    apply MultilinearMap.ext
    intro x
    funext t
    exact DFunLike.congr_fun (map_smul (A.act p) c a) (fun i => x i t)

private def multiply (p q : ℤ) :
    (complex A).X p →ₗ[R] (complex A).X q →ₗ[R] (complex A).X (p+q) :=
  LinearMap.mk₂ R (fun x y t => A.mul p q (x t) (y t))
    (fun x y z => funext fun t => DFunLike.congr_fun (map_add (A.mul p q) (x t) (y t)) (z t))
    (fun c x y => funext fun t => DFunLike.congr_fun (map_smul (A.mul p q) c (x t)) (y t))
    (fun x y z => funext fun t => map_add (A.mul p q (x t)) (y t) (z t))
    (fun c x y => funext fun t => map_smul (A.mul p q (x t)) c (y t))

private def ops : BEOperations R where
  X := complex A
  act := action A
  mul := multiply A
  one := fun _ => A.one

local notation "O" => ops A
local notation "H" r:max => Homogeneous (DGOperad.obj (BE R) r)
variable {r : ℕ}

private def atEnd (t : Bool) (z : (Σ i : ℤ, ↥((O).X.X i))) : (Σ i : ℤ, ↥(A.X.X i)) := ⟨z.1,z.2 t⟩

private theorem detect (u v : (Σ i : ℤ, ↥((O).X.X i))) (h : ∀ t, atEnd A t u = atEnd A t v) : u = v := by
  obtain ⟨p,x⟩ := u
  obtain ⟨q,y⟩ := v
  obtain rfl : p = q := congrArg Sigma.fst (h false)
  exact congrArg (Sigma.mk p) (funext fun t => eq_of_heq (Sigma.mk.inj (h t)).2)

private theorem run (t : Bool) (a : H r) (x : Fin r → (Σ i : ℤ, ↥((O).X.X i))) :
    atEnd A t ((O).run a x) = A.run a (atEnd A t ∘ x) := rfl

private theorem term (t : Bool) (n : ℤ) (x : (Σ i : ℤ, ↥((O).X.X i))) :
    (O).term n x t = A.term n (atEnd A t x) := by
  obtain ⟨p,x⟩ := x
  by_cases h : p = n
  · subst n
    simp only [BEOperations.term, atEnd, dite_true, XIsoOfEq_rfl, Iso.refl_hom]
    erw [dite_eq_left rfl]
    rfl
  · simp only [BEOperations.term, atEnd, h, dite_false]
    erw [dite_eq_right h]
    rfl

private theorem first (t : Bool) (n : ℤ) (a : H r) (x : Fin r → (Σ i : ℤ, ↥((O).X.X i))) :
    (O).firstTerm n a x t = A.firstTerm n a (atEnd A t ∘ x) := by
  rw [BEOperations.firstTerm, BEOperations.firstTerm]
  split
  · rfl
  · rw [term, run]

private theorem input (t : Bool) (n : ℤ) (a : H r) (x : Fin r → (Σ i : ℤ, ↥((O).X.X i))) (i : Fin r) :
    (O).inputTerm n a x i t = A.inputTerm n a (atEnd A t ∘ x) i := by
  dsimp only [BEOperations.inputTerm]
  erw [Pi.smul_apply, term, run, Function.comp_update]
  rfl

private theorem differential (a : H r) (x : Fin r → (Σ i : ℤ, ↥((O).X.X i))) :
    let y := (O).run a x
    (O).X.d y.1 (y.1+1) y.2 =
      (O).firstTerm (y.1+1) a x + ∑ i, (O).inputTerm (y.1+1) a x i := by
  dsimp only
  funext t
  erw [Pi.add_apply, Finset.sum_apply, first]
  simp only [input]
  exact A.laws.differential a (atEnd A t ∘ x)

private theorem laws : (O).Laws where
  unit x := detect A _ _ (fun t => A.laws.unit (atEnd A t x))
  equivariant g a x := detect A _ _ (fun t => A.laws.equivariant g a (atEnd A t ∘ x))
  substitute b a d x := detect A _ _ (fun t => A.laws.substitute b a d (atEnd A t ∘ x))
  differential := differential A
  nullary := by
    apply detect
    intro t
    rw [run, show atEnd A t ∘ Fin.elim0 = Fin.elim0 from funext (fun i => Fin.elim0 i)]
    exact A.laws.nullary
  binary p q x y := by
    apply detect
    intro t
    rw [run]
    have e : atEnd A t ∘ ![⟨p,x⟩,⟨q,y⟩] = ![⟨p,x t⟩,⟨q,y t⟩] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact A.laws.binary p q (x t) (y t)

end Square

/-- Product of two copies of an algebra, indexed by the endpoints. -/
def square : BEAlgebra R := ⟨Square.ops A, Square.laws A⟩

/-- The projection of the product at an endpoint. -/
def projection (t : Bool) : square A ⟶ A where
  map := { f := fun _ => ModuleCat.ofHom (LinearMap.proj t), comm' := fun _ _ _ => rfl }
  action _ _ _ := rfl

variable {A} {B : BEAlgebra R}

/-- The pair of strict algebra maps to the same algebra. -/
def pair (f : Bool → (B ⟶ A)) : B ⟶ square A where
  map := {
    f := fun n => ModuleCat.ofHom (LinearMap.pi fun t => ((f t).map.f n).hom)
    comm' := by
      intro i j _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      funext t
      exact ConcreteCategory.congr_hom ((f t).map.comm i j) x }
  action p a x := funext fun t => (f t).action p a x

theorem pair_projection (f : Bool → (B ⟶ A)) (t : Bool) :
    pair f ≫ projection A t = f t := by
  apply Hom.ext
  rfl

theorem square_ext (f g : B ⟶ square A)
    (h : ∀ t, f ≫ projection A t = g ≫ projection A t) : f = g := by
  apply Hom.ext
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext t
  exact ConcreteCategory.congr_hom (congrArg (fun u : B ⟶ A => u.map.f n) (h t)) x

theorem square_X (A : BEAlgebra R) : (square A).X = Square.complex A := by rfl

/-- The algebra diagonal into the square. -/
@[expose] def diagonal (A : BEAlgebra R) : A ⟶ square A := pair (fun _ => 𝟙 A)

theorem diagonal_projection (A : BEAlgebra R) (t : Bool) :
    diagonal A ≫ projection A t = 𝟙 A := pair_projection _ _

/-- Two retractions of the same inclusion factor the algebra diagonal. -/
theorem factor_diagonal (s : A ⟶ B) (f : Bool → (B ⟶ A)) (h : ∀ t, s ≫ f t = 𝟙 A) :
    s ≫ pair f = diagonal A := by
  apply square_ext
  intro t
  rw [Category.assoc, pair_projection, h, diagonal_projection]

/-- Surjectivity on pairs of endpoint values detects surjectivity of the pairing. -/
theorem pair_surjective (f : Bool → (B ⟶ A)) (n : ℤ)
    (h : Function.Surjective (fun x : B.X.X n => ((f false).map.f n x, (f true).map.f n x))) :
    Function.Surjective ((pair f).map.f n) := by
  intro y
  change Bool → A.X.X n at y
  obtain ⟨x,hx⟩ := h (y false,y true)
  refine ⟨x, ?_⟩
  funext t
  cases t
  · exact congrArg Prod.fst hx
  · exact congrArg Prod.snd hx

end Masullo.Complete.EInfinity.BEAlgebra
