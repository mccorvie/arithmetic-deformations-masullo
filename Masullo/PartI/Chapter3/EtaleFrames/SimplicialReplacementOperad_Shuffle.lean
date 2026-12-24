module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Coherence
public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Replacement

/-! # The signed shuffle of the normalized direct-sum realization -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂
  AlgebraicTopology SimplicialShuffle
open scoped Mixed DoldKan

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

local notation "c" => ComplexShape.up ℤ
local notation "dn" => ComplexShape.embeddingDownNat

section

@[expose, implicit_reducible] def composeLax {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    [BraidedCategory A] [BraidedCategory B] [BraidedCategory C]
    {F : A ⥤ B} {G : B ⥤ C} [F.LaxBraided] [G.LaxBraided] :
    (F ⋙ G).LaxBraided := inferInstance

end

/-- Paper: RS Theorem 2.13, p. 8. The normalized realization with
unbounded cochain coefficients is lax symmetric monoidal. -/
scoped instance simplicialTotalLax (R : Type) [CommRing R] :
    (simplicialTotal R).LaxBraided :=
  @composeLax _ _ _ _ _ _ _ _ _ _ _ _
    (normalizedMooreComplex (CochainComplex (ModuleCat.{0} R) ℤ))
    ((dn).extendFunctor (CochainComplex (ModuleCat.{0} R) ℤ) ⋙ totalFunctor (ModuleCat.{0} R) c c c)
    (SimplicialShuffle.normLax _) (Mixed.totalLax _)

variable {R : Type} [CommRing R] (X Y : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ))

/-- Tensor two normalized totals by the signed comparison followed by the
normalized Eilenberg–Zilber map. -/
@[expose] def realizationShuffle :
    (simplicialTotal R).obj X ⊗ (simplicialTotal R).obj Y ⟶
      (simplicialTotal R).obj (X ⊗ Y) :=
  Mixed.comparison N[X] N[Y] ≫ total.map (extendMap (normShuffle X Y) dn) c

theorem simplicialTotal_μ :
    Functor.LaxMonoidal.μ (simplicialTotal R) X Y = realizationShuffle X Y := rfl

/-- On bidegrees `(p,q)` and `(r,s)` the shuffle carries the sign
`(-1)^(q*r)`, including when the vertical degree is negative. -/
theorem realizationShuffle_summand (p : ℕ) (q : ℤ) (r : ℕ) (s i j n : ℤ)
    (a : q-p = i) (b : s-r = j) (e : i+j = n) :
    (summand X p q i a ⊗ₘ summand Y r s j b) ≫
      ιTensorObj ((simplicialTotal R).obj X) ((simplicialTotal R).obj Y) i j n e ≫
        (realizationShuffle X Y).f n =
      ((q*r).negOnePow : ℤ) • (ιTensorObj (N[X].X p) (N[Y].X r) q s (q+s) rfl ≫
        (ιTensorObj N[X] N[Y] p r (p+r) rfl).f (q+s) ≫
        ((normShuffle X Y).f (p+r)).f (q+s) ≫
        summand (X ⊗ Y) (p+r) (q+s) n (by omega)) := by
  have h := Mixed.src_comparison_assoc N[X] N[Y] p q r s i j n a b e
    (total.map (extendMap (normShuffle X Y) dn) c |>.f n)
  simp only [Mixed.src, Mixed.dst, Preadditive.zsmul_comp, Category.assoc, Mixed.incl_map] at h
  exact h

end Masullo.Complete.EInfinity
