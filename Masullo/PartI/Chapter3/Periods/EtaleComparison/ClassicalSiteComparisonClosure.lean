module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ClassicalSiteComparisonClosure_Pullback

/-!
# Evaluation and functoriality of the finite comparison

Paper: Complete Theorem I.3.5.3.2, p. 103. The relative comparison is only
needed for proper structure morphisms with torsion coefficients.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison
open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "J(" T ")" => Opens.grothendieckTopology T
local notation "Z₁" => AddCommGrpCat.of (ULift ℤ : Type 1)

attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

section Finite

open HomologicalComplex
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "M(" p "," k ")" => ZMod (Subtype.val (p : Nat.Primes) ^ k)
local notation "S(" X ")" => pullback.snd (CategoryTheory.Over.hom X) (complexSpec _)
local notation "T(" X ")" => complexPoints (CategoryTheory.Over.hom X)
local notation "A(" p "," k ")" => AddCommGrpCat.of M(p,k)

variable {N : ℕ+} {X Y : Over Base(N)}

private def modulus (p : Nat.Primes) (k : ℕ) : Z₁ ⟶ coeff p k :=
  AddCommGrpCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
    ((Int.castRingHom M(p,k)).comp ULift.ringEquiv.toRingHom)).toAddMonoidHom

private theorem modulus_epi (p : Nat.Primes) (k : ℕ) : Epi (modulus p k) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro y
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective y.down
  exact ⟨ULift.up x, ULift.ext hx⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The finite map into classical
sheaf cohomology, using the explicit map on Ext for the coefficient lift. -/
public def finiteClassical (X : Over Base(N)) (p : Nat.Primes) (k n : ℕ) :
    FinEtC p X.hom k n →+ Sheaf.H.{0} ((constantSheaf J(T(X)) Ab₀).obj A(p,k)) n :=
  (classicalLift T(X) A(p,k) n).symm.toAddMonoidHom.comp (comparisonMap S(X) (coeff p k) n)

private theorem lift_finite (X : Over Base(N)) (p : Nat.Primes) (k n : ℕ)
    (x : FinEtC p X.hom k n) :
    classicalLift T(X) A(p,k) n (finiteClassical X p k n x) =
      comparisonMap S(X) (coeff p k) n x := (classicalLift T(X) A(p,k) n).apply_symm_apply _

/-- The geometric pullback square for the finite map on classical sections. -/
public theorem finiteClassical_naturality (p : Nat.Primes) (f : X ⟶ Y) (k n : ℕ)
    (x : FinEtC p Y.hom k n) :
    finiteClassical X p k n
        ((finiteEtaleMap ((Over.pullback (complexSpec N)).map f).left n).app (coeff p k) x) =
      SingularSheafComparison.pullback (complexPointsMap f) (ModuleCat.of ℤ M(p,k)) n
        (finiteClassical Y p k n x) := by
  apply (classicalLift T(X) A(p,k) n).injective
  refine (lift_finite X p k n _).trans ?_
  exact @classicalLift_pullback _ _ S(X) S(Y) ((Over.pullback (complexSpec N)).map f).left
    (Over.w ((Over.pullback (complexSpec N)).map f)) (complexPointsMap f)
    (realization_eq_complexPointsMap f) (ModuleCat.of ℤ M(p,k)) (modulus p k) (modulus_epi p k) n x
    (finiteClassical Y p k n x) (lift_finite Y p k n x)

/-- The only identification needed to use the existing presentation of the
coefficient lift is its formula on the finite constant sheaves. -/
public theorem classicalNaturality_of_lift (p : Nat.Primes)
    (h : ∀ (T : TopCat.{0}) (k n : ℕ),
      liftComparison T A(p,k) n = classicalLift T A(p,k) n) : ClassicalNaturality p := by
  have e {N : ℕ+} (X : Over Base(N)) (k n : ℕ) :
      etaleToClassical X p k n = finiteClassical X p k n := by
    rw [etaleToClassical, h]
    rfl
  intro N X Y _ _ _ _ f k n x
  rw [e, e]
  exact finiteClassical_naturality p f k n x

/-- The canonical finite comparison commutes with the quotient homomorphism
between consecutive powers of the prime. -/
public theorem finiteClassical_reduce (X : Over Base(N)) (p : Nat.Primes) (k n : ℕ)
    (x : FinEtC p X.hom (k + 1) n) :
    finiteClassical X p k n
      ((finiteEtaleFunctor (pullback X.hom (complexSpec N)) n).map (reduce p k) x) =
      Sheaf.H.map.{0} ((constantSheaf J(T(X)) Ab₀).map
        (AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow p.val k.le_succ) M(p,k)).toAddMonoidHom))
          n (finiteClassical X p (k+1) n x) := by
  rw [← reduceLE_succ]
  let u := AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow p.val k.le_succ) M(p,k)).toAddMonoidHom
  apply (classicalLift T(X) A(p,k) n).injective
  refine (lift_finite X p k n _).trans ((comparisonMap_map S(X) (reduceLE p k.le_succ) n x).trans ?_)
  exact (congrArg (Sheaf.H.map.{2} ((constantSheaf J(T(X)) Ab₁).map (reduceLE p k.le_succ)) n)
    (lift_finite X p (k+1) n x).symm).trans (classicalLift_map T(X) u n _).symm

/-- The relative assertion for proper structure morphisms suffices for
bijectivity at each level, including the trivial level. -/
public theorem finiteClassical_bijective (h : ProperStructureComparison)
    (X : Over Base(N)) [IsProper X.hom] (p : Nat.Primes) (k n : ℕ) :
    Function.Bijective (finiteClassical X p k n) := by
  let e := (Sheaf.functorH.{2,1} J(T(X)) n).mapIso ((constantIso S(X)).app (coeff p k))
  exact (classicalLift T(X) A(p,k) n).symm.bijective.comp
    ((ConcreteCategory.bijective_of_isIso e.hom).comp (imageClass_bijective_of_proper S(X) h
      (pow_pos p.property.pos k) _ (coeff_nsmul p k _) n))

/-- Bijectivity on the specific finite coefficient sheaf suffices at the stated
degree. This preserves the original comparison used for transition maps. -/
public theorem finiteClassical_bijective_of_imageClass
    (X : Over Base(N)) (p : Nat.Primes) (k n : ℕ)
    (h : Function.Bijective (imageClass S(X)
      ((constantSheaf (pullback X.hom (complexSpec N)).smallEtaleTopology Ab₁).obj
        (coeff p k)) n)) :
    Function.Bijective (finiteClassical X p k n) := by
  let e := (Sheaf.functorH.{2,1} J(T(X)) n).mapIso ((constantIso S(X)).app (coeff p k))
  exact (classicalLift T(X) A(p,k) n).symm.bijective.comp
    ((ConcreteCategory.bijective_of_isIso e.hom).comp h)

private def finiteSingular (h : ProperStructureComparison) (X : Over Base(N))
    [Smooth X.hom] [IsProper X.hom] (p : Nat.Primes) (k n : ℕ) :
    FinEtC p X.hom k n ≃+
      (Coefficients.cochains (singularChains X.hom) M(p,k)).homology n :=
  (AddEquiv.ofBijective _ (finiteClassical_bijective h X p k n)).trans
    (SingularSheafComparison.finite X p n k).symm

private theorem finiteSingular_apply (h : ProperStructureComparison) (X : Over Base(N))
    [Smooth X.hom] [IsProper X.hom] (p : Nat.Primes) (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k (finiteSingular h X p k n x) =
      finiteClassical X p k n x := AddEquiv.apply_symm_apply _ _

private theorem finiteSingular_reduce (h : ProperStructureComparison) (X : Over Base(N))
    [Smooth X.hom] [IsProper X.hom] (p : Nat.Primes) (k n : ℕ)
    (x : FinEtC p X.hom (k + 1) n) :
    finiteSingular h X p k n
        ((finiteEtaleFunctor (pullback X.hom (complexSpec N)) n).map (reduce p k) x) =
      homologyMap (Coefficients.transition (singularChains X.hom) p k) n
        (finiteSingular h X p (k + 1) n x) := by
  apply (SingularSheafComparison.finite X p n k).injective
  refine (finiteSingular_apply h X p k n _).trans ((finiteClassical_reduce X p k n x).trans ?_)
  rw [← finiteSingular_apply h X p (k+1) n x]
  exact SingularSheafComparison.transition X p n k _

private theorem finiteSingular_pullback (h : ProperStructureComparison) (p : Nat.Primes)
    [Smooth X.hom] [Smooth Y.hom] [IsProper X.hom] [IsProper Y.hom] (f : X ⟶ Y)
    (k n : ℕ) (x : FinEtC p Y.hom k n) :
    finiteSingular h X p k n
        ((finiteEtaleMap ((Over.pullback (complexSpec N)).map f).left n).app (coeff p k) x) =
      homologyMap (singularFinitePullback p f k) n (finiteSingular h Y p k n x) := by
  apply (SingularSheafComparison.finite X p n k).injective
  refine (finiteSingular_apply h X p k n _).trans ((finiteClassical_naturality p f k n x).trans ?_)
  rw [← finiteSingular_apply h Y p k n x]
  exact SingularSheafComparison.finite_naturality f p n k _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The finite Artin comparison
from just the proper structure morphism case of the relative SGA assertion.
The isomorphism is induced by the exact inverse image on extensions. -/
public def artinFiniteComparisonOfProper (p : Nat.Primes) (h : ProperStructureComparison) :
    ArtinFiniteComparison p where
  artinFinite {N Z g} hg hp k n :=
    let : Smooth (Over.mk g).hom := hg
    let : IsProper (Over.mk g).hom := hp
    finiteSingular h (Over.mk g) p k n
  artinFinite_reduce {N Z g} hg hp k n x := by
    let : Smooth (Over.mk g).hom := hg
    let : IsProper (Over.mk g).hom := hp
    exact finiteSingular_reduce h (Over.mk g) p k n x
  artinFinite_pullback _ _ _ _ f k n x := finiteSingular_pullback h p f k n x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Reduction to SGA 4, Exposé XVI,
Theorem 4.1 with no additional compatibility hypotheses. -/
public def artinFiniteComparisonOfRelativeIso (p : Nat.Primes) (h : ClassicalSiteComparisonIso) :
    ArtinFiniteComparison p :=
  artinFiniteComparisonOfProper p (properStructureComparison_of_relative h)

/-- The finite comparison induced from the proper structure morphism gives
the prescribed classical map after passing through singular cohomology. -/
public theorem artinFiniteComparisonOfProper_apply (p : Nat.Primes)
    (H : ProperStructureComparison) (X : Over Base(N))
    (hg : Smooth X.hom) (hp : IsProper X.hom) (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k
        ((artinFiniteComparisonOfProper p H).artinFinite hg hp k n x) =
      finiteClassical X p k n x :=
  finiteSingular_apply H X p k n x

end Finite

end Masullo.Complete.BettiLattices.EtaleComparison
