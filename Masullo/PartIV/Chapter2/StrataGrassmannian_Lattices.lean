module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Complete IV.2.4.1, pp. 418–419. The common lattice and frame predicates used in
the finite window and frame calculations. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open scoped Matrix TensorProduct

universe u

local notation "Lat" R:max r:max => Submodule (PowerSeries R) (Fin r → LaurentSeries R)
local notation "Mat" R:max r:max => Matrix (Fin r) (Fin r) R

section Lattices
variable {R S : Type u} [CommRing R] [CommRing S] {r : ℕ}

/-- Paper: Complete IV.2.4.1, p. 418. Dimension of the b-th image, with signed
subtraction before truncating at zero. -/
@[expose] def smithRank (μ : Fin r → ℤ) (N b : ℕ) : ℕ :=
  ∑ i, ((N : ℤ) - μ i - b).toNat

/-- Paper: Complete IV.2.4.1, p. 418. The image of the standard lattice under C. -/
@[expose] def seriesLattice (C : Mat (LaurentSeries R) r) : Lat R r :=
  Submodule.span _ (Set.range fun j => fun i => C i j)

/-- Paper: Complete IV.2.4.1, p. 418. Translate a lattice by any integral power of z. -/
@[expose] def shiftLattice (a : ℤ) (L : Lat R r) : Lat R r :=
  Submodule.span _ ((fun x => (HahnSeries.single a 1 : LaurentSeries R) • x) '' (L : Set _))

/-- Paper: Complete IV.2.4.1, p. 418. Image of U modulo V as a coefficient module. -/
@[expose] def latticeImage (U V : Lat R r) :=
  let M := Submodule.span R (V : Set (Fin r → LaurentSeries R))
  (Submodule.span R (U : Set (Fin r → LaurentSeries R))).map M.mkQ

/-- Paper: Complete IV.2.4.1, p. 418. A bounded lattice, with projective finite
quotients on both sides (the direct summand condition in the finite Grassmannian). -/
@[expose] def latticeBound (N : ℕ) (L U : Lat R r) : Prop :=
  shiftLattice N L ≤ U ∧ U ≤ shiftLattice (-(N : ℤ)) L ∧
  Module.Finite R (latticeImage U (shiftLattice N L)) ∧
  Module.Projective R (latticeImage U (shiftLattice N L)) ∧
  Module.Finite R (latticeImage (shiftLattice (-(N : ℤ)) L) U) ∧
  Module.Projective R (latticeImage (shiftLattice (-(N : ℤ)) L) U)

/-- Paper: Complete IV.2.4.1, p. 418. Equation (IV.2.4.1.1) in families.
The image of each power splits in the finite window, also over nonreduced bases. -/
@[expose] def smithStratum (μ : Fin r → ℤ) (N : ℕ) (L U : Lat R r) : Prop :=
  latticeBound N L U ∧ ∀ b ≤ 2*N,
    let I := latticeImage (shiftLattice b U) (shiftLattice N L)
    let W := latticeImage (shiftLattice (-(N : ℤ)) L) (shiftLattice N L)
    (∃ J, I ⊓ J = ⊥ ∧ I ⊔ J = W) ∧
    ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) I p = smithRank μ N b

/-- Paper: Complete IV.2.4.1, p. 419. Extension in the coefficients only. -/
@[expose] def extendLattice (f : R →+* S) (U : Lat R r) : Lat S r :=
  Submodule.span _ ((fun x i => (x i).map f) '' (U : Set (Fin r → LaurentSeries R)))

/-- Paper: Complete IV.2.4.1, p. 418. The finite window in coefficient coordinates. -/
@[expose] def smithWindow (N : ℕ) (U : Lat R r) :
    Submodule R (Fin (2*N) × Fin r → R) :=
  Submodule.span R ((fun x p => (x p.2).coeff ((p.1.val : ℤ) - N)) ''
    (U : Set (Fin r → LaurentSeries R)))

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. All lifts of a frame of
Λ/z^mΛ, viewed as matrices with columns in Λ. -/
@[expose] def frameLifts (m : ℕ) (C : Mat (LaurentSeries R) r) :
    Set (Mat (LaurentSeries R) r) :=
  {D | ∃ A : GL (Fin r) (PowerSeries R),
    (∀ i j, PowerSeries.X ^ m ∣ A.val i j - (1 : Mat (PowerSeries R) r) i j) ∧
    D = C * A.val.map (algebraMap _ (LaurentSeries R))}

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. Framed stratum at positive
jet order. A frame lifts over an affine coefficient ring by completeness. -/
@[expose] def smithFrame (μ : Fin r → ℤ) (N m : ℕ)
    (s : Set (Mat (LaurentSeries R) r)) : Prop :=
  ∃ C : GL (Fin r) (LaurentSeries R), smithStratum μ N (seriesLattice 1)
    (seriesLattice C.val) ∧ s = frameLifts m C.val

end Lattices

end Masullo.PartIV.Shtukas
