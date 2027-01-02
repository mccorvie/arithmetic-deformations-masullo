module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidDescent_WithoutArc
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcComparisonPresentation
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.CommonComparison
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.CommonReduction

/-! Complete II.3.8.4.1, p. 211. The two affine comparisons use the
same presentation, proved outright from v-descent and completion support
without assuming ordinary arc descent (`bhattMathew_arc`). -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open AlgebraicGeometry CategoryTheory TauCeti
open scoped TensorProduct Simplicial
open Interpolation.NearbyCycles.Descent
attribute [local instance] HasDerivedCategory.standard instPrimeSec5b

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    (T : PerfectTarget p N B')
    {R : Type u} [rRing : CommRing R] [rAlgebra : Algebra (A ⧸ G.I) R] {V : Chart G R}
    (D : MarkedDiagram N V p)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. On the indicated formal affine, the
étale cohomology of Spec(T[1/p]) is computed by the Laurent fixed-point
complex. Flat localization allows the cone for derived reduction to be
computed on the localized terms. Both the generator and Frobenius on
those terms are specified by the prism morphism. -/
theorem affine_etale (hD : D.IsCechAlexander) (L : LaurentChart T D) (r : ℕ+) :
    let C₁ := B' ⧸ (@Prism.ideal p.val _ B' _ T.delta T.prism)
    let C₀ := CompletedBase G p ⧸ Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
    let Y : CommAlgCat.{u} C₀ := @adamsPullback A _ G R rRing rAlgebra p
    letI : Algebra C₀ C₁ := T.residue.toAlgebra
    let base := TensorProduct C₀ C₁ Y
    let T₁ := AdicCompletion (Ideal.span {(p.val : base)}) base
    let η := Spec (CommRingCat.of (Localization.Away (p.val : T₁)))
    let F := (constantSheaf η.smallEtaleTopology AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod (p.val ^ r.val))))
    let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
    let total := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
    let K := (total.obj (L.laurent ⋙ U)).extend ComplexShape.embeddingUpNat
    let φ := HomologicalComplex.extendMap (total.map (Functor.whiskerRight L.frob U)) ComplexShape.embeddingUpNat
    let fixed := finiteFixedPoints K φ (p.val ^ r.val)
    ∃ (I : InjectiveResolution F) (O : η.Etale), Nonempty (CategoryTheory.Limits.IsTerminal O) ∧
      let sections := sheafToPresheaf η.smallEtaleTopology AddCommGrpCat.{u+1} ⋙
        (evaluation _ _).obj (Opposite.op O)
      Nonempty (DerivedCategory.Q.obj (((sections.mapHomologicalComplex _).obj I.cocomplex).extend
          ComplexShape.embeddingUpNat) ≅ DerivedCategory.Q.obj
          ((AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex _).obj fixed)) := by
  apply Interpolation.NearbyCycles.affine_etale_of_common L hD r
  let := T.delta
  intro S hs
  exact ArcComparison.presentation T.prism T.generated T.bounded T.perfect
    (RigidDescent.generic_withoutArc p.val p.val)

end Masullo.ADIV.PrimeComparison

namespace Masullo.ADIV.Interpolation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite PrimeComparison TauCeti
open scoped TensorProduct Simplicial
open NearbyCycles.Descent
attribute [local instance] HasDerivedCategory.standard

universe u

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The derived sections of nearby cycles
on the smooth formal-affine basis over the perfect target. A smooth
algebraic affine model can be replaced by any étale affine over it. On
the generic side one inverts p after completing the chosen affine. The
transition squares compare the towers used for continuous ℤₚ-coefficients. -/
theorem nearbyCycles_affineBasis {T : Type u} [CommRing T] (p : Nat.Primes) [Fact p.val.Prime]
    [δ : DeltaRing p.val T] (P : Prism p.val T) (_hb : P.IsBounded)
    (_perf : Function.Bijective (DeltaRing.frobenius p.val T)) (e : T)
    (_he : P.ideal = Ideal.span {e}) (R : CommAlgCat.{u} (T ⧸ P.ideal))
    (_smooth : Algebra.Smooth (T ⧸ P.ideal) R) :
    (∃ D : RelativeCech p R, Nonempty (RelativeLaurent D e)) ∧
    ∀ (D : RelativeCech p R) (E : RelativeLaurent D e),
      let Rhat := AdicCompletion (Ideal.span {(p.val : R)}) R
      let Y := Spec (CommRingCat.of (Localization.Away (p.val : Rhat)))
      let m := fun r : ℕ => p.val ^ (r+1)
      let Z := fun r => AddCommGrpCat.of (ULift.{u+1} (ZMod (m r)))
      let constant := constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u+1}
      let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
      let alt := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
      let K := (alt.obj (E.rings ⋙ U)).extend ComplexShape.embeddingUpNat
      let φ := HomologicalComplex.extendMap (alt.map (Functor.whiskerRight E.frob U)) ComplexShape.embeddingUpNat
      let fibre := (CochainComplex.mappingCone (𝟙 _ - φ))⟦(-1 : ℤ)⟧
      let mult := fun r => m r • 𝟙 fibre
      let lift := AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q
      ∃ (I : ∀ r, InjectiveResolution (constant.obj (Z r))) (O : Y.Etale), Nonempty (IsTerminal O) ∧
        let sections := sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u+1} ⋙ (evaluation _ _).obj (op O)
        let glob := sections.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q
        let ext := ComplexShape.embeddingUpNat
        ∃ cmp : ∀ r, glob.obj ((I r).cocomplex.extend ext) ≅ lift.obj (CochainComplex.mappingCone (mult r)),
          (∀ r, Nonempty (lift.obj (CochainComplex.mappingCone (mult r)) ≅
            lift.obj (finiteFixedPoints K φ (m r)))) ∧
          ∀ r, ∃ (π : Z (r+1) ⟶ Z r) (α : (I (r+1)).cocomplex ⟶ (I r).cocomplex)
            (sq : mult (r+1) ≫ 𝟙 fibre = (p.val • 𝟙 fibre) ≫ mult r),
            (∀ x : ZMod (m (r+1)), (π (ULift.up x)).down =
              ZMod.castHom (show m r ∣ m (r+1) from pow_dvd_pow _ (Nat.le_succ _)) _ x) ∧
            (I (r+1)).ι ≫ α = (CochainComplex.single₀ _).map (constant.map π) ≫ (I r).ι ∧
            glob.map (HomologicalComplex.extendMap α ext) ≫ (cmp r).hom =
              (cmp (r+1)).hom ≫ lift.map (CochainComplex.mappingCone.map _ _ _ _ sq) := by
  have hd := RigidDescent.generic_withoutArc.{u} p.val p.val
  exact nearbyCycles_affineBasis_of_common p P _hb e _he R _smooth _perf
    (ArcComparison.presentation P _he _hb _perf hd)

end Masullo.ADIV.Interpolation
