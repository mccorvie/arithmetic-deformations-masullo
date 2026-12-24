module

public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Betti
public import Masullo.PartI.Chapter3.Periods.LoopQuotientSheaf

/-!
# The Betti comparison functor and the quotient by integral changes of frame

Change the domain of comparisons by multiplication, over every coefficient
algebra. This identifies the two transported lattices in the common Betti
module. The fpqc quotient formula therefore gives the same class for both.
All statements apply to the comparison functors themselves or to given
sections. They do not require the existence of a section.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory AlgebraicGeometry Masullo.Complete.BettiLattices
open scoped TensorProduct

section BettiFunctors
universe u
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "L(" N ")" => LaurentSeries B(N)

variable {N : ℕ+} {Y : Scheme.{0}}

private theorem extend_equiv_base {K K' A : Type*} [CommRing K] [CommRing K'] [CommRing A]
    [Algebra A K] [Algebra A K'] {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    [Module A P] [Module A Q] (f : K →ₐ[A] K') (e : P ≃ₗ[A] Q) :
    extendEquiv f (e.baseChange A K _ _) = e.baseChange A K' _ _ := by
  apply equiv_ext_scalarMap f
  intro x
  rw [extendEquiv_scalarMap]
  induction x using TensorProduct.inductionOn with
  | tmul k q => rw [LinearEquiv.baseChange_tmul, scalarMap_tmul, scalarMap_tmul, LinearEquiv.baseChange_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem base_trans_change {K K' A D : Type*} [CommRing K] [CommRing K']
    [CommRing A] [CommRing D] [Algebra A K] [Algebra A K'] [Algebra D A]
    [Algebra D K] [Algebra D K'] [IsScalarTower D A K] [IsScalarTower D A K']
    {P Q V : Type*} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup V]
    [Module A P] [Module A Q] [Module D V] (f : K →ₐ[A] K') (e : P ≃ₗ[A] Q)
    (g : (K ⊗[A] Q) ≃ₗ[K] (K ⊗[D] V)) :
    (e.baseChange A K' _ _).trans (extendEquiv f g) =
      extendEquiv f ((e.baseChange A K _ _).trans g) := by
  rw [extendEquiv_trans, extend_equiv_base]

@[expose] def bettiSourceComponent
    (A : Type) [CommRing A] [Algebra A L(N)]
    [∀ R : CommAlgCat.{u} B(N), Algebra A (loopRing N R)]
    [∀ R : CommAlgCat.{u} B(N), IsScalarTower A L(N) (loopRing N R)]
    (V : Type) [AddCommGroup V] [Module A V]
    {P Q : Type} [AddCommGroup P] [AddCommGroup Q] [Module L(N) P] [Module L(N) Q]
    (j : P ≃ₗ[L(N)] Q) (R : CommAlgCat.{u} B(N)) :
    (isomFunctor N L(N) A P V).obj R ≅ (isomFunctor N L(N) A Q V).obj R :=
    let t := j.symm.baseChange L(N) (loopRing N R) _ _
    { hom := TypeCat.ofHom fun g => t.trans g
      inv := TypeCat.ofHom fun g => t.symm.trans g
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun g => LinearEquiv.ext fun x =>
        congrArg (fun y => (show (loopRing N R ⊗[L(N)] P) ≃ₗ[loopRing N R] (loopRing N R ⊗[A] V) from g) y) (t.apply_symm_apply x)
      inv_hom_id := ConcreteCategory.hom_ext _ _ fun g => LinearEquiv.ext fun x =>
        congrArg (fun y => (show (loopRing N R ⊗[L(N)] Q) ≃ₗ[loopRing N R] (loopRing N R ⊗[A] V) from g) y) (t.symm_apply_apply x) }

/-- Change of source in the comparison functor, natural over all
coefficient algebras including nonflat extensions. -/
@[expose] def bettiSourceChange
    (A : Type) [CommRing A] [Algebra A L(N)]
    [∀ R : CommAlgCat.{u} B(N), Algebra A (loopRing N R)]
    [∀ R : CommAlgCat.{u} B(N), IsScalarTower A L(N) (loopRing N R)]
    (V : Type) [AddCommGroup V] [Module A V]
    {P Q : Type} [AddCommGroup P] [AddCommGroup Q] [Module L(N) P] [Module L(N) Q]
    (j : P ≃ₗ[L(N)] Q) :
    isomFunctor.{u} N L(N) A P V ≅ isomFunctor.{u} N L(N) A Q V :=
  NatIso.ofComponents (bettiSourceComponent A V j) fun {R S} φ => by
      exact ConcreteCategory.hom_ext _ _ fun g =>
        base_trans_change (D := A) (V := V) (loopMap φ) j.symm g

/-- Paper: Complete Proposition I.3.5.3.3(1), p. 104. Change of
comparison functors for the full cohomology modules. -/
@[expose] def bettiFunctorChange (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) :
    isomFunctor.{u} N L(N) L(N) (QY g hg i) (VY g i) ≅
    isomFunctor.{u} N L(N) L(N) (QYF g hg i) (VY g i) :=
  bettiSourceChange L(N) (VY g i) (laurentChange g hg i)

/-- The same change on comparisons modulo torsion. -/
@[expose] def freeFunctorChange (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) :
    isomFunctor.{u} N L(N) B(N) (QYfree g hg i) (bettiFree g i) ≅
    isomFunctor.{u} N L(N) B(N) (QYF g hg i ⧸ Submodule.torsion L(N) (QYF g hg i)) (bettiFree g i) :=
  bettiSourceChange B(N) (bettiFree g i) (torsionQuotientChange g hg i)

end BettiFunctors

section LatticeChange
universe u
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "S(" N ")" => Submonoid.powers (PowerSeries.X : D(N))
variable {N : ℕ+} {Y : Scheme.{0}}

section
private theorem mapped_localization
    {P Q : Type} [AddCommGroup P] [Module D(N) P] [Module L(N) P] [IsScalarTower D(N) L(N) P]
    [AddCommGroup Q] [Module D(N) Q] [Module L(N) Q] [IsScalarTower D(N) L(N) Q]
    (j : P ≃ₗ[L(N)] Q) (Λ : Submodule D(N) P) [IsLocalizedModule S(N) Λ.subtype] :
    IsLocalizedModule S(N) (Λ.map (j.restrictScalars D(N)).toLinearMap).subtype := by
  let e := j.restrictScalars D(N)
  let b := e.submoduleMap Λ
  have h : (Λ.map (j.restrictScalars D(N)).toLinearMap).subtype = (e.toLinearMap ∘ₗ Λ.subtype) ∘ₗ b.symm.toLinearMap :=
    LinearMap.ext fun x => congrArg Subtype.val (b.apply_symm_apply x).symm
  rw [h]
  exact IsLocalizedModule.of_linearEquiv_right _ _ b.symm

private theorem lattice_range_change
    {P Q : Type} [AddCommGroup P] [Module D(N) P] [Module L(N) P] [IsScalarTower D(N) L(N) P]
    [AddCommGroup Q] [Module D(N) Q] [Module L(N) Q] [IsScalarTower D(N) L(N) Q]
    (j : P ≃ₗ[L(N)] Q) (Λ : Submodule D(N) P) [IsLocalizedModule S(N) Λ.subtype]
    (E : Type) [AddCommGroup E] [Module B(N) E]
    (R : CommAlgCat.{u} B(N)) (β : (isomFunctor N L(N) B(N) P E).obj R) :
    let _ := mapped_localization j Λ
    transportedLattice (Λ.map (j.restrictScalars D(N)).toLinearMap) E ((bettiSourceChange B(N) E j).hom.app R β) =
      transportedLattice Λ E β := by
  let := mapped_localization j Λ
  let e := (j.restrictScalars D(N)).submoduleMap Λ
  let b := e.baseChange D(N) (PowerSeries R) _ _
  let γ := (bettiSourceChange B(N) E j).hom.app R β
  have h (x : PowerSeries R ⊗[D(N)] Λ) :
      comparisonOnLattice (Λ.map (j.restrictScalars D(N)).toLinearMap) E γ (b x) = comparisonOnLattice Λ E β x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul k m =>
      erw [comparisonOnLattice_apply, comparisonOnLattice_apply]
      dsimp only [b]
      rw [LinearEquiv.baseChange_tmul, latticeInclusion_tmul, latticeInclusion_tmul]
      let β₀ : (loopRing N R ⊗[L(N)] P) ≃ₗ[loopRing N R] (loopRing N R ⊗[B(N)] E) := β
      change β₀ ((j.symm.baseChange L(N) (loopRing N R) _ _) (discInclusion R k ⊗ₜ[L(N)] j m)) = _
      rw [LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]
  ext y
  rw [mem_transportedLattice_iff, mem_transportedLattice_iff, b.surjective.exists]
  exact exists_congr fun x => by rw [h]

end

/-- The lattice on F characterized by the integral image in
`canonicalLattice_change`. -/
@[expose] def lambdaF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) (hp : IsProper g) :
    Submodule D(N) (QYF g hg i ⧸ Submodule.torsion L(N) (QYF g hg i)) :=
  (LambdaQ g hg i hp).map ((torsionQuotientChange g hg i).restrictScalars D(N)).toLinearMap

theorem lambdaF_localized
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) (hp : IsProper g) :
    IsLocalizedModule S(N) (lambdaF g hg i hp).subtype := by
  have := (lambda_intrinsic g hg i hp).2.2.2
  exact mapped_localization (torsionQuotientChange g hg i) (LambdaQ g hg i hp)

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. Evaluating
corresponding comparisons on their respective integral lattices gives
literally the same lattice inside the Betti loop module. -/
theorem bettiLattice_change
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) (hp : IsProper g)
    (R : CommAlgCat.{u} B(N))
    (β : (isomFunctor N L(N) B(N) (QYfree g hg i) (bettiFree g i)).obj R) :
    let _ := (lambda_intrinsic g hg i hp).2.2.2
    let _ := lambdaF_localized g hg i hp
    transportedLattice (lambdaF g hg i hp) (bettiFree g i) ((freeFunctorChange g hg i).hom.app R β) =
      transportedLattice (LambdaQ g hg i hp) (bettiFree g i) β := by
  have := (lambda_intrinsic g hg i hp).2.2.2
  exact lattice_range_change (torsionQuotientChange g hg i) (LambdaQ g hg i hp) (bettiFree g i) R β

open Opposite

instance instFreeLambdaF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) (hp : IsProper g) :
    Module.Free D(N) (lambdaF g hg i hp) :=
  (canonicalLattice_change g hg i hp).1.1

instance instFiniteLambdaF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) (hp : IsProper g) :
    Module.Finite D(N) (lambdaF g hg i hp) :=
  (canonicalLattice_change g hg i hp).1.2.1

instance instLocalizedLambdaF
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) (hp : IsProper g) :
    IsLocalizedModule S(N) (lambdaF g hg i hp).subtype :=
  lambdaF_localized g hg i hp

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The two images
of the comparison in the fpqc quotient agree for arbitrary independent
choices of integral frames. -/
theorem bettiQuotient_change
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ) (hp : IsProper g)
    (R : CommAlgCat.{0} B(N))
    (β : (isomFunctor N L(N) B(N) (QYfree g hg i) (bettiFree g i)).obj R)
    (e : (D(N) ⊗[B(N)] bettiFree g i) ≃ₗ[D(N)] (LambdaQ g hg i hp))
    (e' : (D(N) ⊗[B(N)] bettiFree g i) ≃ₗ[D(N)] (lambdaF g hg i hp)) :
    let E := bettiFree g i
    let Λ := LambdaQ g hg i hp
    let Λ' := lambdaF g hg i hp
    (quotientGrOfEquiv Λ' E e').hom.hom.app (op (op R))
      (fpqcClass (latticeOrbits Λ' E) ((toLatticeOrbits Λ' E).app R
        ((freeFunctorChange g hg i).hom.app R β))) =
    (quotientGrOfEquiv Λ E e).hom.hom.app (op (op R))
      (fpqcClass (latticeOrbits Λ E) ((toLatticeOrbits Λ E).app R β)) := by
  have := (bettiFree_finite_free g hg i hp).1
  have := (bettiFree_finite_free g hg i hp).2
  dsimp only
  rw [quotientGrOfEquiv_apply, quotientGrOfEquiv_apply, grGLClass_eq_iff,
    comparisonLoop_lattice, comparisonLoop_lattice]
  exact bettiLattice_change g hg i hp R β

end LatticeChange
end Masullo.Complete.Globalisation
