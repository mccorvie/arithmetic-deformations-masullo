module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialModuleShuffleCoherence
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Symmetric shuffle for simplicial modules

For RS Definition 2.11 and Theorem 2.13, p. 8, this supplies the normalization
functor and its totalized version. The underlying two-block map is
`modShuffle`, the map on the split Moore summands is `normShuffle`, and
`totalShuffle` includes the sign from moving the two middle degrees past
each other. The instances are scoped to the shuffle namespaces.
-/

public section
noncomputable section
open CategoryTheory MonoidalCategory HomologicalComplex HomologicalComplex₂
  AlgebraicTopology Simplicial
open scoped DoldKan TensorProduct

namespace Masullo.Complete.SimplicialShuffle

universe u

variable {R : Type u} [CommRing R]

/-- Paper: RS Proposition 2.16, p. 9. On pure tensors the unnormalized
shuffle is the signed sum of pairs of degeneracies. -/
theorem modShuffle_tmul (A B : SimplicialObject (ModuleCat.{u} R))
    {p q n : ℕ} (e : p+q = n) (x : A _⦋p⦌) (y : B _⦋q⦌) :
    (modShuffle A B).f n (ιTensorObj K[A] K[B] p q n e (x ⊗ₜ[R] y)) =
      ∑ s : Path p q n, s.sign • (A.map s.fst.op x ⊗ₜ[R] B.map s.snd.op y) := by
  have h := congrArg (fun f => ModuleCat.Hom.hom f (x ⊗ₜ[R] y)) (ι_modShuffle A B p q n e)
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply] at h
  exact h

section ProjectedTensors

open AlgebraicTopology.DoldKan

/-- Paper: RS Proposition 2.16, p. 9. On normalized chains one may choose
arbitrary representatives, shuffle and then project. -/
theorem normShuffle_tmul (A B : SimplicialObject (ModuleCat.{u} R))
    {p q n : ℕ} (e : p+q = n) (x : A _⦋p⦌) (y : B _⦋q⦌) :
    (normShuffle A B).f n (ιTensorObj N[A] N[B] p q n e
      ((PInftyToNormalizedMooreComplex A).f p x ⊗ₜ[R]
        (PInftyToNormalizedMooreComplex B).f q y)) =
      (PInftyToNormalizedMooreComplex (A ⊗ B)).f n
        (∑ s : Path p q n, s.sign • (A.map s.fst.op x ⊗ₜ[R] B.map s.snd.op y)) := by
  rw [← modShuffle_tmul A B e x y]
  have h := congrArg (fun f => ιTensorObj K[A] K[B] p q n e ≫ f.f n) (normShuffle_desc A B)
  rw [comp_f, ι_tensorHom_f_assoc, comp_f] at h
  exact congrArg (fun f => ModuleCat.Hom.hom f (x ⊗ₜ[R] y)) h

end ProjectedTensors

local notation "c" => ComplexShape.down ℕ
variable {C : Type*} [Category* C] [Abelian C] [Limits.HasCoproducts.{0} C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  (A B : SimplicialObject (ChainComplex C ℕ))

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

/-- Paper: RS Proposition 2.16 and Proposition 2.17, p. 9. The composite
of Moore normalization and direct-sum totalization in the nonnegative grading. -/
@[expose] def totalShuffle :
    total N[A] c ⊗ total N[B] c ⟶ total N[A ⊗ B] c :=
  Total.comparison N[A] N[B] ≫ total.map (normShuffle A B) c

/-- Paper: RS Proposition 2.17, p. 9. On the summand of bidegrees
`(p,q)` and `(r,s)` the normalized shuffle acquires the sign `(-1)^(q*r)`. -/
@[reassoc]
theorem totalShuffle_summand (p q r s i j n : ℕ) (a : p+q = i) (b : r+s = j) (e : i+j = n) :
    Total.src N[A] N[B] p q r s i j n a b e ≫ (totalShuffle A B).f n =
      (-1 : ℤ)^(q*r) • (Total.dst N[A] N[B] p q r s (p+r) (q+s) n rfl rfl (by omega) ≫
        (total.map (normShuffle A B) c).f n) := by
  rw [totalShuffle, comp_f, Total.src_comparison_assoc, Preadditive.zsmul_comp]

/-- Paper: RS Theorem 2.13, p. 8. Normalize horizontally and totalize. -/
@[expose] def totalNormalization (C : Type*) [Category* C] [Abelian C]
    [Limits.HasCoproducts.{0} C] :
    SimplicialObject (ChainComplex C ℕ) ⥤ ChainComplex C ℕ :=
  normalizedMooreComplex (ChainComplex C ℕ) ⋙ totalFunctor C c c c

open scoped Masullo.Complete.SimplicialShuffle.Total

/-- Paper: RS Theorem 2.13, p. 8. The two symmetric lax monoidal structures
compose, in particular for simplicial complexes of modules. -/
scoped instance totalNormalizationLax (C : Type*) [Category* C] [Abelian C]
    [Limits.HasCoproducts.{0} C] [MonoidalCategory C] [MonoidalPreadditive C]
    [SymmetricCategory C] : (totalNormalization C).LaxBraided :=
  inferInstanceAs (normalizedMooreComplex (ChainComplex C ℕ) ⋙ totalFunctor C c c c).LaxBraided

variable [SymmetricCategory C]

/-- The tensorator of the composite is the totalized normalized shuffle. -/
theorem totalNormalization_μ :
    Functor.LaxMonoidal.μ (totalNormalization C) A B = totalShuffle A B := rfl

/-- The unit inserts the normalized constant unit in bidegree (0,0). -/
theorem totalNormalization_ε :
    Functor.LaxMonoidal.ε (totalNormalization C) =
      Total.unit C ≫ total.map (normUnit (ChainComplex C ℕ)) c := rfl

end Masullo.Complete.SimplicialShuffle
