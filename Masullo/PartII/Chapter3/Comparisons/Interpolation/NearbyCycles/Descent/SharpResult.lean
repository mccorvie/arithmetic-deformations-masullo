module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpSheaf
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericRestriction

/-! Complete II.3.8.4.1. Degree zero of the generic complex on the
perfected Čech terms, functorially over the whole indexing category. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
open TauCeti CategoryTheory Coherent Reflection AlgebraicGeometry AlgebraicTopology PrimeComparison
universe u

local notation "H₀" => HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) 0

/-- Zeroth cohomology for the prescribed big-site model with any
constant additive coefficients and any one injective resolution. -/
public def zero (L : Type (u+1)) [AddCommGroup L]
    (I : InjectiveResolution ((constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of L))) :
    (opOp CommRingCat.{u} ⋙ Scheme.Spec.op ⋙ Big.evaluate I.cocomplex ⋙ H₀) ≅ functions L :=
  Functor.isoWhiskerLeft (opOp CommRingCat.{u} ⋙ Scheme.Spec.op)
    ((Big.valueZeroIso I).symm ≪≫ Big.constantIso L)

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

/-- This is an isomorphism of diagrams, including all refinements, from
zeroth cohomology on the completed generic fibres to constants on the tilt. -/
public def tiltedZero (he : H = Ideal.span {e}) (L : Type (u+1)) [CommRing L]
    (I : InjectiveResolution ((constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of L))) :
    (untilt p R ⋙ opOp _ ⋙ Scheme.Spec.op ⋙ Big.evaluate I.cocomplex ⋙ H₀) ≅
      tilt p R e ⋙ functions L :=
  Functor.isoWhiskerLeft (untilt p R) (zero L I) ≪≫ (onTests he L).symm

/-- Apply the calculation to the exact integral input used by Generic.edge. -/
public def integralZero (he : H = Ideal.span {e}) :
    (Generic.onTests p R ⋙ H₀) ≅ tilt p R e ⋙ functions (ULift.{u+1} (ZMod 0)) :=
  tiltedZero he _ Generic.integers

/-- Derived sections of the tilted constant presheaf compute the alternating
cochains on degree zero of the generic Čech terms. This is the row of
cohomology groups, without a degeneration assertion for the total complex. -/
public def sectionRow (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    sections he D (tilt p R e ⋙ functions (ULift.{u+1} (ZMod 0))) ≅
      (alternatingCofaceMapComplex _).obj (Generic.diagram he D ⋙ H₀) :=
  calculate he D _ ≪≫ (alternatingCofaceMapComplex _).mapIso
    (Functor.isoWhiskerLeft (Generic.terms he D) (integralZero he).symm)

/-- Tilting identifies the section of an integer on either spectrum, including
when the spectrum has more than one connected component. -/
public theorem integralZero_const (he : H = Ideal.span {e})
    (X : (tests p R).FullSubcategory) :
    AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom
      (X := PrimeSpectrum ((tilt p R e).obj X))) ≫ (integralZero he).inv.app X =
    (toSheafify Scheme.etaleTopology.{u} ((Functor.const _).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod 0))))).app
      (Opposite.op (Spec ((untilt p R).obj X))) ≫
        (Big.valueZeroIso Generic.integers).hom.app _ := by
  let Y := Opposite.op (Spec ((untilt p R).obj X))
  let L := ULift.{u+1} (ZMod 0)
  have h : AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom
        (X := PrimeSpectrum ((tilt p R e).obj X))) ≫ (onTests he L).hom.app X =
      AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom (X := Y.unop)) := by
    apply ConcreteCategory.hom_ext
    intro z
    let n : ℤ := z.down
    have hn : (n : L) = z := by
      apply ULift.ext
      exact (map_intCast (ULift.ringEquiv : L ≃+* ZMod 0) n).trans Int.cast_id
    change atTest he L X (LocallyConstant.const _ z) = LocallyConstant.const _ z
    rw [← hn]
    exact ((congrArg (atTest he L X) (map_intCast (LocallyConstant.constRingHom
      (X := PrimeSpectrum ((tilt p R e).obj X)) (Y := L)) n)).trans
      (map_intCast (atTest he L X) n)).trans
      (map_intCast (LocallyConstant.constRingHom (X := Y.unop) (Y := L)) n).symm
  change _ ≫ (onTests he L).hom.app X ≫ (Big.constantIso L).inv.app Y ≫
    (Big.valueZeroIso Generic.integers).hom.app Y = _
  erw [← Category.assoc, h, ← Big.constantIso_unit L Y, Category.assoc,
    Iso.hom_inv_id_app_assoc]

section

/-- The inverse comparison on a test first untilts the locally constant function. -/
public theorem integralZero_inv_app (he : H = Ideal.span {e})
    (X : (tests p R).FullSubcategory) :
    (integralZero he).inv.app X =
      (onTests he (ULift.{u+1} (ZMod 0))).hom.app X ≫
        (zero _ Generic.integers).inv.app ((untilt p R).obj X) := by rfl

end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
