module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinPrimePower

/-!
# Finite Artin comparison via the prime coefficient map

Paper: Complete Theorem I.3.5.3.2, p. 103. The hypothesis only refers to
the actual smooth proper fibres. Naturality and reduction compatibility
follow on the nose from the original finite maps.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison
open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology


attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

section Finite

open HomologicalComplex
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "M(" p "," k ")" => ZMod (Subtype.val (p : Nat.Primes) ^ k)
local notation "S(" X ")" => pullback.snd (CategoryTheory.Over.hom X) (complexSpec _)
local notation "T(" X ")" => complexPoints (CategoryTheory.Over.hom X)

variable {N : ℕ+} {X Y : Over Base(N)}

namespace PrimePowerArtin

/-- Bijectivity in every degree at exponent one on the complex fibres in the book. -/
@[expose] public def OnFibres (p : Nat.Primes) : Prop :=
  ∀ {N : ℕ+} (X : Over Base(N)) [Smooth X.hom] [IsProper X.hom], ModPrime S(X) p

variable {p : Nat.Primes}

/-- Bijectivity on every term in the original tower of finite comparisons. -/
public theorem finite_bijective (h : OnFibres p) (X : Over Base(N))
    [Smooth X.hom] [IsProper X.hom] (k n : ℕ) :
    Function.Bijective (finiteClassical X p k n) :=
  finiteClassical_bijective_of_imageClass X p k n (all_levels S(X) p (h X) k n)

private def finiteSingular (h : OnFibres p) (X : Over Base(N))
    [Smooth X.hom] [IsProper X.hom] (k n : ℕ) :
    FinEtC p X.hom k n ≃+
      (Coefficients.cochains (singularChains X.hom) M(p,k)).homology n :=
  (AddEquiv.ofBijective _ (finite_bijective h X k n)).trans
    (SingularSheafComparison.finite X p n k).symm

private theorem finiteSingular_apply (h : OnFibres p) (X : Over Base(N))
    [Smooth X.hom] [IsProper X.hom] (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k (finiteSingular h X k n x) =
      finiteClassical X p k n x := AddEquiv.apply_symm_apply _ _

private theorem finiteSingular_reduce (h : OnFibres p) (X : Over Base(N))
    [Smooth X.hom] [IsProper X.hom] (k n : ℕ)
    (x : FinEtC p X.hom (k + 1) n) :
    finiteSingular h X k n
        ((finiteEtaleFunctor (pullback X.hom (complexSpec N)) n).map (reduce p k) x) =
      homologyMap (Coefficients.transition (singularChains X.hom) p k) n
        (finiteSingular h X (k + 1) n x) := by
  apply (SingularSheafComparison.finite X p n k).injective
  refine (finiteSingular_apply h X k n _).trans ((finiteClassical_reduce X p k n x).trans ?_)
  rw [← finiteSingular_apply h X (k+1) n x]
  exact SingularSheafComparison.transition X p n k _

private theorem finiteSingular_pullback (h : OnFibres p)
    [Smooth X.hom] [Smooth Y.hom] [IsProper X.hom] [IsProper Y.hom] (f : X ⟶ Y)
    (k n : ℕ) (x : FinEtC p Y.hom k n) :
    finiteSingular h X k n
        ((finiteEtaleMap ((Over.pullback (complexSpec N)).map f).left n).app (coeff p k) x) =
      homologyMap (singularFinitePullback p f k) n (finiteSingular h Y k n x) := by
  apply (SingularSheafComparison.finite X p n k).injective
  refine (finiteSingular_apply h X k n _).trans ((finiteClassical_naturality p f k n x).trans ?_)
  rw [← finiteSingular_apply h Y k n x]
  exact SingularSheafComparison.finite_naturality f p n k _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The finite Artin comparison
from bijectivity with prime coefficients alone.
The isomorphism is induced by the exact inverse image on extensions. -/
public def ofPrime (p : Nat.Primes) (h : OnFibres p) :
    ArtinFiniteComparison p where
  artinFinite {N Z g} hg hp k n :=
    let : Smooth (Over.mk g).hom := hg
    let : IsProper (Over.mk g).hom := hp
    finiteSingular h (Over.mk g) k n
  artinFinite_reduce {N Z g} hg hp k n x := by
    let : Smooth (Over.mk g).hom := hg
    let : IsProper (Over.mk g).hom := hp
    exact finiteSingular_reduce h (Over.mk g) k n x
  artinFinite_pullback _ _ _ _ f k n x := finiteSingular_pullback h f k n x

/-- At every finite level the prime-input comparison induces the prescribed
classical map, including for exponent zero. -/
public theorem ofPrime_apply (h : OnFibres p) (X : Over Base(N))
    (hg : Smooth X.hom) (hp : IsProper X.hom) (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k ((ofPrime p h).artinFinite hg hp k n x) =
      finiteClassical X p k n x :=
  finiteSingular_apply h X k n x

private theorem ext_comparison {A B : ArtinFiniteComparison p}
    (h : ∀ {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)}
      (hg : Smooth g) (hp : IsProper g) (k n : ℕ),
      A.artinFinite hg hp k n = B.artinFinite hg hp k n) : A = B := by
  cases A with
  | mk a _ _ =>
    cases B with
    | mk b _ _ =>
      have e : @a = @b := by
        funext N Z g hg hp k n
        exact h hg hp k n
      cases e
      rfl

/-- Compatibility with the existing interface. No existence of a relative
comparison is assumed in the construction of `ofPrime`. -/
public theorem ofPrime_eq_ofProper (h : OnFibres p) (H : ProperStructureComparison) :
    ofPrime p h = artinFiniteComparisonOfProper p H := by
  apply ext_comparison
  intro N Z g hg hp k n
  apply AddEquiv.ext
  intro x
  letI : Smooth (Over.mk g).hom := hg
  letI : IsProper (Over.mk g).hom := hp
  apply (SingularSheafComparison.finite (Over.mk g) p n k).injective
  exact (ofPrime_apply h (Over.mk g) hg hp k n x).trans
    (artinFiniteComparisonOfProper_apply p H (Over.mk g) hg hp k n x).symm

end PrimePowerArtin
end Finite

end Masullo.Complete.BettiLattices.EtaleComparison
