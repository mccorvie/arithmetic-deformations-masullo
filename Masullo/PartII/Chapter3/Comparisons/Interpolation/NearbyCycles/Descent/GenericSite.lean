module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericCollect
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularSections

/-! Complete II.3.8.4.1. The canonical comparison with the generic cochain
complex after sheafification on the site of perfect marked tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
universe u

open CategoryTheory Limits Opposite HomologicalComplex TauCeti Reflection
open LiftConstants PrimeComparison.FiniteFixed
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}
local notation "Z" => ComplexShape.up ℤ

variable (p R) in
/-- Integral generic étale cochains regarded as a complex of presheaves. -/
@[expose] public def presheaves :=
  collect (unopUnop _ ⋙ Generic.onTests p R)

variable (p R) in
/-- The associated sheaf complex, bounded below by zero. -/
@[expose] public def model :
    CochainComplex.Plus (Sheaf (testTopology p R) AddCommGrpCat.{u+1}) := by
  refine ⟨((presheafToSheaf (testTopology p R) AddCommGrpCat.{u+1}).mapHomologicalComplex Z).obj (presheaves p R), 0, ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun i hi ↦ (presheafToSheaf (testTopology p R) AddCommGrpCat.{u+1}).map_isZero (negative (unopUnop _ ⋙ Generic.onTests p R) i hi)

variable (p R e) in
/-- The collected constants after sheafification identify with the source
used to compare with the Frobenius fibre. -/
public def sourceIso :
    ((presheafToSheaf (testTopology p R) AddCommGrpCat.{u+1}).mapHomologicalComplex Z).obj
      (collect (unopUnop _ ⋙ (Sharp.tilt p R e ⋙ Sharp.functions (ULift.{u+1} (ZMod 0))) ⋙
        CochainComplex.single₀ _)) ≅
      (ResidueFibre.source (ResidueFibre.sheafSequence p R e)).obj :=
  ((presheafToSheaf (testTopology p R) AddCommGrpCat.{u+1}).mapHomologicalComplex Z).mapIso
    (collectSingle (unopUnop _ ⋙ Sharp.tilt p R e ⋙ Sharp.functions (ULift.{u+1} (ZMod 0)))) ≪≫
    (singleMapHomologicalComplex (presheafToSheaf (testTopology p R) AddCommGrpCat.{u+1}) Z 0).app (integralSequence p R e).X₁

/-- Lift tilted constants to the generic cochains in the bounded below category. -/
@[expose] public def comparison (he : H = Ideal.span {e}) :
    ResidueFibre.source (ResidueFibre.sheafSequence p R e) ⟶ model p R :=
  ObjectProperty.homMk ((sourceIso p R e).inv ≫ ((presheafToSheaf (testTopology p R) AddCommGrpCat.{u+1}).mapHomologicalComplex Z).map
    (collectMap (Functor.whiskerLeft (unopUnop _) (genericLift (p := p) (R := R) he))))

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}

/-- The lifted constants compare with the sheafified cochains modulo p. -/
public theorem quasi (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    QuasiIso ((reduction p.val).map (comparison (p := p) (R := B) he).hom) := by
  let g := collectMap (Functor.whiskerLeft (unopUnop _) (genericLift (p := p) (R := B) he))
  change QuasiIso ((reduction p.val).map ((sourceIso p B e).inv ≫
    ((presheafToSheaf (testTopology p B) AddCommGrpCat.{u+1}).mapHomologicalComplex Z).map g))
  rw [Functor.map_comp, quasiIso_iff_comp_left]
  refine local_reduction.{u+1} (testTopology p B) p.val g ?_
  intro X
  obtain ⟨Y, f, hf, hy⟩ := on_cover P he hp X.unop
  exact ⟨op Y, f.op, test_cover f hf, hy⟩


variable (p R e) in
/-- The comparison of the collected source is obtained by sheafifying the
single-complex identification before commuting sheafification with placement. -/
public theorem sourceIso_hom :
    (sourceIso p R e).hom =
      ((presheafToSheaf (testTopology p R) AddCommGrpCat.{u+1}).mapHomologicalComplex Z).map
        (collectSingle (integralSequence p R e).X₁).hom ≫
        (singleMapHomologicalComplex (presheafToSheaf (testTopology p R) AddCommGrpCat.{u+1})
          Z 0).hom.app (integralSequence p R e).X₁ := by
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
