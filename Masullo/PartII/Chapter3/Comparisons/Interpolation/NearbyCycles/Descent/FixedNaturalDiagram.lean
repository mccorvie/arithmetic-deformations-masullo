module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalUniverse
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalPreserve

/-! Complete II.3.8.4.1, p. 211. Comparison with lifted cochains before specializing to a chart. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open FixedRecovery Generic AlgebraicTopology LiftConstants
attribute [local instance] AffineCris.cochainSigns ResidueFibre.enough

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} (e : T)
    (S U : SimplexCategory ⥤ (Reflection.tests p R).FullSubcategoryᵒᵖᵒᵖ)

/-- The completed endomorphism of a diagram of perfect tests. -/
@[expose] def diagramAction :=
  action p (Functor.whiskerLeft S (testAction p R e))

/-- Move the universe lift inside the diagram. -/
@[expose] def diagramIso : Choices.fixedObject (diagramAction e S) ≅ diagramFixed e S :=
  universeIso (diagramAction e S)

theorem diagramIso_one :
    fixedOne (diagramAction e S) ≫ (diagramIso e S).hom = diagramOne e S :=
  fixedOne_eq (diagramAction e S)

variable {S U} (t : S ⟶ U)
theorem diagram_comm :
    diagramAction e S ≫ Functor.whiskerRight t (laurentDiagram p R e ⋙ completion p.val) =
    Functor.whiskerRight t (laurentDiagram p R e ⋙ completion p.val) ≫ diagramAction e U :=
  NatTrans.ext (funext fun i ↦
    ((Functor.whiskerRight (testAction p R e) (completion p.val)).naturality (t.app i)).symm)

theorem diagramIso_natural :
    Choices.induced _ _ _ (diagram_comm e t) ≫ (diagramIso e U).hom =
      (diagramIso e S).hom ≫ restrict t e :=
  universe_natural _ _ _ (diagram_comm e t)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
