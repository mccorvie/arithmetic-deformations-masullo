module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericProjection

/-! Complete II.3.8.4.1, p. 211. Track the class of one on the big étale
model and on each marked test, before taking derived reduction. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericNatural

open CategoryTheory Limits Opposite HomologicalComplex Reflection LiftConstants
open TauCeti (Prism DeltaRing)
open PrimeComparison PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough
universe u

local notation "N" => ComplexShape.embeddingUpNat
local notation "Z" => ComplexShape.up ℤ

open AlgebraicGeometry DerivedCategory

/-- The lifted integral coefficients concentrated in degree zero. -/
@[expose] def integers : CochainComplex AddCommGrpCat.{u+1} ℕ :=
  (CochainComplex.single₀ _).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod 0)))

/-- The constant section of the big étale sheaf, included as a zero cycle.
The generator is the image of the integer one under the sheafification unit. -/
@[expose] def constantCycle :
    (Functor.const Scheme.{u}ᵒᵖ).obj integers ⟶ Big.evaluate Generic.integers.cocomplex :=
  (Functor.constComp _ (AddCommGrpCat.of (ULift.{u+1} (ZMod 0))) (CochainComplex.single₀ _)).inv ≫
  Functor.whiskerRight (toSheafify Scheme.etaleTopology.{u}
    ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod 0)))) ≫
    (Big.valueZeroIso Generic.integers).hom) (CochainComplex.single₀ _) ≫
    Functor.whiskerLeft (Big.evaluate Generic.integers.cocomplex) (fromZero _)

/-- All integral constants on the punctured completion, naturally in the ring. -/
@[expose] def one (q : ℕ) :
    (Functor.const CommRingCat.{u}).obj (integers.extend N) ⟶ Generic.complex q :=
  (Functor.constComp _ integers ((N).extendFunctor _)).inv ≫
  Functor.whiskerRight (Functor.whiskerLeft
    (Big.punctured q ⋙ opOp _ ⋙ Scheme.Spec.op) constantCycle) ((N).extendFunctor _)

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} (B : CommAlgCat.{u} (T ⧸ H))
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
variable (p)

/-- The constant class on each marked residue, independent of the marking. -/
@[expose] def testOne :
    ((Functor.const (𝒯)ᵒᵖᵒᵖ).mapHomologicalComplex Z).obj (integers.extend N) ⟶
      GenericZero.presheaves p B where
  f i := {
    app := fun U ↦ ((one p.val).app ((Generic.perfectResidue p B).obj U.unop.unop)).f i
    naturality := by
      intro U V g
      exact congrArg (fun k ↦ k.f i)
        ((one p.val).naturality ((Generic.perfectResidue p B).map g.unop.unop)) }
  comm' i j _ := NatTrans.ext (funext fun U ↦
    ((one p.val).app ((Generic.perfectResidue p B).obj U.unop.unop)).comm i j)

/-- Constant sections on all marked tests, followed by sheafification. -/
@[expose] def markedCycle :
    integers.extend N ⟶ ((ResidueFibre.sections p B).mapHomologicalComplex Z).obj
      (GenericZero.model p B).obj :=
  GenericUnit.assemble p B (testOne p B ≫
    (NatTrans.mapHomologicalComplex
      (sheafificationAdjunction (testTopology p B) AddCommGrpCat.{u+1}).unit Z).app
        (GenericZero.presheaves p B))

theorem restrict_one :
    (one p.val).app (CommRingCat.of B) ≫ GenericUnit.restrict p B = markedCycle p B := by
  apply Hom.ext
  funext i
  apply limit.hom_ext
  intro U
  let X := U.unop.unop
  let a := (NatTrans.mapHomologicalComplex
    (sheafificationAdjunction (testTopology p B) AddCommGrpCat.{u+1}).unit Z).app
      (GenericZero.presheaves p B)
  let F := ((GenericZero.model p B).obj.X i).obj
  change (((one p.val).app (CommRingCat.of B)).f i ≫ limit.lift F
      ⟨_, (GenericUnit.augmentation p B ≫ a).f i⟩) ≫ limit.π F U =
    limit.lift F ⟨_, (testOne p B ≫ a).f i⟩ ≫ limit.π F U
  erw [Category.assoc, limit.lift_π, limit.lift_π]
  have h := (one p.val).naturality ((Generic.perfectMarking p B).app X)
  change 𝟙 _ ≫ _ = _ at h
  rw [Category.id_comp] at h
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun k ↦ k.f i ≫ (a.f i).app U) h.symm)

/-- The image of one on the marked site, defined using the constant cycles on its tests. -/
@[expose] def markedOne : Q.obj (integers.extend N) ⟶ GenericZero.sections p B :=
  Q.map (markedCycle p B) ≫ GenericUnit.derive (ResidueFibre.sections p B) (GenericZero.model p B)

/-- The specified comparison preserves the integral constants. -/
theorem comparison_one :
    Q.map ((one p.val).app (CommRingCat.of B)) ≫ GenericUnit.comparison p B =
      markedOne p B := by
  erw [GenericUnit.comparison, ← Category.assoc, ← Functor.map_comp, restrict_one]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericNatural
