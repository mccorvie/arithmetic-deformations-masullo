module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinPrimePower_Assembly
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofChange
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofAlgebraic

/-!
# Artin comparison on the complex fibres

Apply the tower criterion only on the fibres in the finite comparison.
The identification with singular cochains and all transition maps are
the ones from the prime-power assembly.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "C(" s ")" => complexPointSpace s
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal


local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "S(" X ")" => pullback.snd (CategoryTheory.Over.hom X) (complexSpec _)
local notation "Y(" X ")" => pullback (CategoryTheory.Over.hom X) (complexSpec _)

/-- The geometric refinement test on positive-length tower charts of
the specified fibres. -/
@[expose] def FibreRefinements : Prop :=
  ∀ {N : ℕ+} (X : Over Base(N)) [Smooth X.hom] [IsProper X.hom]
    (V : Scheme.Etale Y(X)) (d : ℕ), Tower (d+1) (V.hom ≫ S(X)) → RefinesFinite (V.hom ≫ S(X))

/-- The topological effacement test in degrees at least two for
the exact coefficient at exponent one. -/
@[expose] def FibreHigher (p : Nat.Primes) : Prop :=
  ∀ {N : ℕ+} (X : Over Base(N)) [Smooth X.hom] [IsProper X.hom]
    (V : Scheme.Etale Y(X)) (d : ℕ), Tower (d+1) (V.hom ≫ S(X)) →
      ∀ n, HigherCovers ((realize S(X)).obj V) (coeff p 1) n

private theorem finite_coeff (p : Nat.Primes) : Finite (coeff p 1) := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  exact inferInstanceAs (Finite (ULift.{1} (ZMod (p.val ^ 1))))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison at
exponent one follows from the two finite covering assertions. -/
theorem onFibres_of_covers (p : Nat.Primes) (r : FibreRefinements) (h : FibreHigher p) :
    PrimePowerArtin.OnFibres p := by
  intro N X _ _ n
  have := finite_coeff p
  exact imageClass_of_towers S(X) (coeff p 1) n (r X) (fun V d t => h X V d t n)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Apply the original
prime-power construction including exponent zero. -/
@[expose] def finite_of_covers (p : Nat.Primes) (r : FibreRefinements) (h : FibreHigher p) :
    ArtinFiniteComparison p :=
  PrimePowerArtin.ofPrime p (onFibres_of_covers p r h)

/-- The map obtained at each level agrees with the named classical map. -/
theorem finite_of_covers_apply (p : Nat.Primes) (r : FibreRefinements) (h : FibreHigher p)
    {N : ℕ+} (X : Over Base(N)) (hg : Smooth X.hom) (hp : IsProper X.hom)
    (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k ((finite_of_covers p r h).artinFinite hg hp k n x) =
      finiteClassical X p k n x :=
  PrimePowerArtin.ofPrime_apply (onFibres_of_covers p r h) X hg hp k n x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The relative argument
needs only a dimension bound and a degree-one refinement on curves. -/
theorem onFibres_of_curves (p : Nat.Primes)
    (b : ∀ n, CurveBound (coeff p 1) n) (r : CurveRefinements (coeff p 1)) :
    PrimePowerArtin.OnFibres p := by
  intro N X _ _ n
  exact imageClass_of_curves (coeff p 1) n S(X) (b n) r

/-- Feed the relative comparison into the prime-power assembly. -/
@[expose] def finite_of_curves (p : Nat.Primes)
    (b : ∀ n, CurveBound (coeff p 1) n) (r : CurveRefinements (coeff p 1)) :
    ArtinFiniteComparison p :=
  PrimePowerArtin.ofPrime p (onFibres_of_curves p b r)

/-- The resulting comparison uses the prescribed maps at all levels. -/
theorem finite_of_curves_apply (p : Nat.Primes)
    (b : ∀ n, CurveBound (coeff p 1) n) (r : CurveRefinements (coeff p 1))
    {N : ℕ+} (X : Over Base(N)) (hg : Smooth X.hom) (hp : IsProper X.hom)
    (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k ((finite_of_curves p b r).artinFinite hg hp k n x) =
      finiteClassical X p k n x :=
  PrimePowerArtin.ofPrime_apply (onFibres_of_curves p b r) X hg hp k n x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A criterion with
geometric inputs only, at exactly the required cyclic coefficient. -/
theorem onFibres_of_geometry (p : Nat.Primes) (h : CurveGeometry (p.val ^ 1)) :
    PrimePowerArtin.OnFibres p := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  intro N X _ _ n
  exact imageClass_of_selected (coeff p 1) n S(X) (h.selected n)

/-- The original tower from the geometric criterion. -/
@[expose] def finite_of_geometry (p : Nat.Primes) (h : CurveGeometry (p.val ^ 1)) :
    ArtinFiniteComparison p :=
  PrimePowerArtin.ofPrime p (onFibres_of_geometry p h)

/-- Agreement with the named maps, including exponent zero. -/
theorem finite_of_geometry_apply (p : Nat.Primes) (h : CurveGeometry (p.val ^ 1))
    {N : ℕ+} (X : Over Base(N)) (hg : Smooth X.hom) (hp : IsProper X.hom)
    (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k ((finite_of_geometry p h).artinFinite hg hp k n x) =
      finiteClassical X p k n x :=
  PrimePowerArtin.ofPrime_apply (onFibres_of_geometry p h) X hg hp k n x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Separate the compact
family, the topology of a single punctured curve and the algebraic
cover over an étale neighbourhood in the base. -/
theorem onFibres_of_projective (p : Nat.Primes) (h : CompactFamilies) (c : CurveShapes)
    (r : CurveCovers (p.val ^ 1)) : PrimePowerArtin.OnFibres p :=
  onFibres_of_geometry p (geometry_of_numerical h.trivial c r)

/-- Apply the prime-power assembly to the projective family criterion. -/
@[expose] def finite_of_projective (p : Nat.Primes) (h : CompactFamilies) (c : CurveShapes)
    (r : CurveCovers (p.val ^ 1)) : ArtinFiniteComparison p :=
  PrimePowerArtin.ofPrime p (onFibres_of_projective p h c r)

theorem finite_of_projective_apply (p : Nat.Primes) (h : CompactFamilies) (c : CurveShapes)
    (r : CurveCovers (p.val ^ 1)) {N : ℕ+} (X : Over Base(N))
    (hg : Smooth X.hom) (hp : IsProper X.hom)
    (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k
      ((finite_of_projective p h c r).artinFinite hg hp k n x) = finiteClassical X p k n x :=
  PrimePowerArtin.ofPrime_apply (onFibres_of_projective p h c r) X hg hp k n x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The remaining
requirements are the single-curve topology and the algebraic cover. -/
theorem onFibres_of_rank (p : Nat.Primes) (c : CurveShapes)
    (r : CurveCovers (p.val ^ 1)) : PrimePowerArtin.OnFibres p :=
  onFibres_of_projective p compact_families c r

/-- Use the original assembly for the criterion by curve rank. -/
@[expose] def finite_of_rank (p : Nat.Primes) (c : CurveShapes)
    (r : CurveCovers (p.val ^ 1)) : ArtinFiniteComparison p :=
  PrimePowerArtin.ofPrime p (onFibres_of_rank p c r)

theorem finite_of_rank_apply (p : Nat.Primes) (c : CurveShapes)
    (r : CurveCovers (p.val ^ 1)) {N : ℕ+} (X : Over Base(N))
    (hg : Smooth X.hom) (hp : IsProper X.hom)
    (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k
      ((finite_of_rank p c r).artinFinite hg hp k n x) = finiteClassical X p k n x :=
  PrimePowerArtin.ofPrime_apply (onFibres_of_rank p c r) X hg hp k n x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A single
fibre suffices to test the rank and integrality conditions. -/
theorem onFibres_of_pointed (p : Nat.Primes) (c : CurveShapes)
    (r : PointedCovers (p.val ^ 1)) : PrimePowerArtin.OnFibres p :=
  onFibres_of_geometry p (geometry_of_pointed c r)

/-- Use the original assembly for the pointed criterion. -/
@[expose] def finite_of_pointed (p : Nat.Primes) (c : CurveShapes)
    (r : PointedCovers (p.val ^ 1)) : ArtinFiniteComparison p :=
  PrimePowerArtin.ofPrime p (onFibres_of_pointed p c r)

theorem finite_of_pointed_apply (p : Nat.Primes) (c : CurveShapes)
    (r : PointedCovers (p.val ^ 1)) {N : ℕ+} (X : Over Base(N))
    (hg : Smooth X.hom) (hp : IsProper X.hom)
    (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k
      ((finite_of_pointed p c r).artinFinite hg hp k n x) = finiteClassical X p k n x :=
  PrimePowerArtin.ofPrime_apply (onFibres_of_pointed p c r) X hg hp k n x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. It suffices to lift
scalar first étale cohomology classes and give the topology of the
single punctured curves. -/
theorem onFibres_of_scalar (p : Nat.Primes) (c : CurveShapes)
    (r : LiftsFirst (AddCommGrpCat.of (ULift.{1} (ZMod p.val)))) :
    PrimePowerArtin.OnFibres p := by
  have : Fact p.val.Prime := ⟨p.property⟩
  apply onFibres_of_pointed p c
  rw [pow_one]
  exact pointed_of_lifts p.val r.power

/-- Prime-power assembly from the scalar lifting criterion. -/
@[expose] def finite_of_scalar (p : Nat.Primes) (c : CurveShapes)
    (r : LiftsFirst (AddCommGrpCat.of (ULift.{1} (ZMod p.val)))) : ArtinFiniteComparison p :=
  PrimePowerArtin.ofPrime p (onFibres_of_scalar p c r)

/-- The assembled comparison has the specified map at all exponents. -/
theorem finite_of_scalar_apply (p : Nat.Primes) (c : CurveShapes)
    (r : LiftsFirst (AddCommGrpCat.of (ULift.{1} (ZMod p.val))))
    {N : ℕ+} (X : Over Base(N)) (hg : Smooth X.hom) (hp : IsProper X.hom)
    (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k
      ((finite_of_scalar p c r).artinFinite hg hp k n x) = finiteClassical X p k n x :=
  PrimePowerArtin.ofPrime_apply (onFibres_of_scalar p c r) X hg hp k n x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A two-disc model
for each punctured curve suffices. -/
theorem onFibres_of_shape (p : Nat.Primes) (c : CurveShapes) :
    PrimePowerArtin.OnFibres p := by
  have : Fact p.val.Prime := ⟨p.property⟩
  apply onFibres_of_scalar p c
  exact lifts_cyclic p.val

/-- Assemble all powers using the given comparison in exponent one. -/
@[expose] def finite_of_shape (p : Nat.Primes) (c : CurveShapes) : ArtinFiniteComparison p :=
  PrimePowerArtin.ofPrime p (onFibres_of_shape p c)

/-- The resulting comparison is induced by the specified maps on classes. -/
theorem finite_of_shape_apply (p : Nat.Primes) (c : CurveShapes)
    {N : ℕ+} (X : Over Base(N)) (hg : Smooth X.hom) (hp : IsProper X.hom)
    (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k
      ((finite_of_shape p c).artinFinite hg hp k n x) = finiteClassical X p k n x :=
  PrimePowerArtin.ofPrime_apply (onFibres_of_shape p c) X hg hp k n x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. It suffices to
bound the number of overlap components of the two open partitions. -/
theorem onFibres_of_tiles (p : Nat.Primes) (c : CurveTiles) :
    PrimePowerArtin.OnFibres p := by
  have : Fact p.val.Prime := ⟨p.property⟩
  apply onFibres_of_geometry
  rw [pow_one]
  exact geometry_of_tiles c (pointed_prime p.val)

/-- Assemble all powers using the given comparison in exponent one. -/
@[expose] def finite_of_tiles (p : Nat.Primes) (c : CurveTiles) : ArtinFiniteComparison p :=
  PrimePowerArtin.ofPrime p (onFibres_of_tiles p c)

/-- The resulting comparison is induced by the specified maps on classes. -/
theorem finite_of_tiles_apply (p : Nat.Primes) (c : CurveTiles)
    {N : ℕ+} (X : Over Base(N)) (hg : Smooth X.hom) (hp : IsProper X.hom)
    (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k
      ((finite_of_tiles p c).artinFinite hg hp k n x) = finiteClassical X p k n x :=
  PrimePowerArtin.ofPrime_apply (onFibres_of_tiles p c) X hg hp k n x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The finite
projection criterion for individual punctured curves. -/
theorem onFibres_of_projection (p : Nat.Primes) (c : CurveProjections) :
    PrimePowerArtin.OnFibres p := by
  exact onFibres_of_tiles p (CurveProjections.tiles c)

/-- Assemble all powers using the given comparison in exponent one. -/
@[expose] def finite_of_projection (p : Nat.Primes) (c : CurveProjections) : ArtinFiniteComparison p :=
  PrimePowerArtin.ofPrime p (onFibres_of_projection p c)

/-- The resulting comparison is induced by the specified maps on classes. -/
theorem finite_of_projection_apply (p : Nat.Primes) (c : CurveProjections)
    {N : ℕ+} (X : Over Base(N)) (hg : Smooth X.hom) (hp : IsProper X.hom)
    (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k
      ((finite_of_projection p c).artinFinite hg hp k n x) = finiteClassical X p k n x :=
  PrimePowerArtin.ofPrime_apply (onFibres_of_projection p c) X hg hp k n x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The scheme-theoretic
projection criterion for individual punctured curves. -/
theorem onFibres_of_algebraic (p : Nat.Primes) (c : AlgebraicProjections) :
    PrimePowerArtin.OnFibres p := by
  apply onFibres_of_projection p
  exact AlgebraicProjections.classical c

/-- Assemble all powers using the given comparison in exponent one. -/
@[expose] def finite_of_algebraic (p : Nat.Primes) (c : AlgebraicProjections) : ArtinFiniteComparison p :=
  PrimePowerArtin.ofPrime p (onFibres_of_algebraic p c)

/-- The resulting comparison is induced by the specified maps on classes. -/
theorem finite_of_algebraic_apply (p : Nat.Primes) (c : AlgebraicProjections)
    {N : ℕ+} (X : Over Base(N)) (hg : Smooth X.hom) (hp : IsProper X.hom)
    (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k
      ((finite_of_algebraic p c).artinFinite hg hp k n x) = finiteClassical X p k n x :=
  PrimePowerArtin.ofPrime_apply (onFibres_of_algebraic p c) X hg hp k n x

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
