module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Cohomology

/-!
# Functoriality of the comparison on singular cochains

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The classical pullback square
and the singular pullback square are equivalent, independently of whether
the comparison maps are isomorphisms.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace HomologicalComplex
open Masullo.ADI.Scholze BettiLattices BettiLattices.EtaleComparison

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "M(" p "," k ")" => ZMod (Subtype.val (p : Nat.Primes) ^ k)

variable {N : ℕ+} {X Y : Over Base(N)}

/-- The map of the complex realizations is the map used by Betti pullback. -/
public theorem realization_eq_complexPointsMap (f : X ⟶ Y) :
    pointMap ((Over.pullback (complexSpec N)).map f).left
      (Over.w ((Over.pullback (complexSpec N)).map f)) = complexPointsMap f := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  exact (pointMap_apply _ _ _).trans (complexPointsMap_apply f x).symm

/-- The pullback square for the comparison with classical sheaf cohomology.
Both horizontal maps and both vertical maps are fixed. -/
@[expose] public def ClassicalNaturality (p : Nat.Primes) : Prop :=
  ∀ {N : ℕ+} {X Y : Over Base(N)} [Smooth X.hom] [Smooth Y.hom]
    [IsProper X.hom] [IsProper Y.hom] (f : X ⟶ Y) (k n : ℕ) (x : FinEtC p Y.hom k n),
    etaleToClassical X p k n
      ((finiteEtaleMap ((Over.pullback (complexSpec N)).map f).left n).app (coeff p k) x) =
      SingularSheafComparison.pullback (complexPointsMap f) (ModuleCat.of ℤ M(p,k)) n
        (etaleToClassical Y p k n x)

variable [Smooth X.hom] [Smooth Y.hom] [IsProper X.hom] [IsProper Y.hom]

/-- Applying the singular comparison to the geometric square yields precisely
the square with pullback in classical sheaf cohomology. -/
public theorem etaleToSingular_naturality_iff (p : Nat.Primes) (f : X ⟶ Y)
    (k n : ℕ) (x : FinEtC p Y.hom k n) :
    (etaleToSingular X p k n
        ((finiteEtaleMap ((Over.pullback (complexSpec N)).map f).left n).app (coeff p k) x) =
      homologyMap (singularFinitePullback p f k) n (etaleToSingular Y p k n x)) ↔
    (etaleToClassical X p k n
        ((finiteEtaleMap ((Over.pullback (complexSpec N)).map f).left n).app (coeff p k) x) =
      SingularSheafComparison.pullback (complexPointsMap f) (ModuleCat.of ℤ M(p,k)) n
        (etaleToClassical Y p k n x)) := by
  let e := SingularSheafComparison.finite X p n k
  have h : e (homologyMap (singularFinitePullback p f k) n (etaleToSingular Y p k n x)) =
      SingularSheafComparison.pullback (complexPointsMap f) (ModuleCat.of ℤ M(p,k)) n
        (etaleToClassical Y p k n x) :=
    (SingularSheafComparison.finite_naturality f p n k (etaleToSingular Y p k n x)).symm.trans
      (congrArg (SingularSheafComparison.pullback (complexPointsMap f)
        (ModuleCat.of ℤ M(p,k)) n) (etaleToSingular_apply Y p k n x))
  exact e.injective.eq_iff.symm.trans
    (iff_of_eq (congr (congrArg Eq (etaleToSingular_apply X p k n _)) h))

/-- Pullback on the actual finite cochains under the classical pullback square. -/
public theorem etaleToSingular_naturality (p : Nat.Primes) (h : ClassicalNaturality p)
    (f : X ⟶ Y) (k n : ℕ) (x : FinEtC p Y.hom k n) :
    etaleToSingular X p k n
        ((finiteEtaleMap ((Over.pullback (complexSpec N)).map f).left n).app (coeff p k) x) =
      homologyMap (singularFinitePullback p f k) n (etaleToSingular Y p k n x) :=
  (etaleToSingular_naturality_iff p f k n x).mpr (h f k n x)

end Masullo.Complete.EtaleToClassicalSite
