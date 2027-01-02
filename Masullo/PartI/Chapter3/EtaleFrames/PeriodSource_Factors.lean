module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_UnitSquare
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Reflection

/-!
# The strict algebra specialization presents derived completion

Paper: Complete I.3.5.3.1, pp. 102–103. On every intersection the
underlying arrow itself is the reflection into derived (p, ξ)-complete
objects. The statement includes the map to the zero algebra.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation RW
local notation "A₀" => affineCochains W
local notation "QW" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
  (ModuleCat W : Type 1) ⋙ DerivedCategory.Q)
local notation "U" => Factor.allFrames

section

variable {R : Type} [CommRing R] {n : ℕ} {b : Fin n → R}
  {X Y X₂ Y₂ : DerivedCategory (ModuleCat.{0} R)} {f : X ⟶ Y}

theorem Presents.change (h : Presents b f) (i : X₂ ≅ X) (j : Y₂ ≅ Y)
    {g : X₂ ⟶ Y₂} (a : g ≫ j.hom = i.hom ≫ f) : Presents b g := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨(derivedCompletionFunctor R b).mapIso i ≪≫ e ≪≫ j.symm, ?_⟩
  apply (cancel_mono j.hom).mp
  rw [a, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.mapIso_hom,
    ← Category.assoc, ← NatTrans.naturality, Functor.id_map, Category.assoc]

theorem Presents.post (h : Presents b f) (g : Y ⟶ Y₂) (hg : IsIso g) :
    Presents b (f ≫ g) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e ≪≫ asIso g, (Category.assoc _ _ _).symm⟩

end

variable {I : Type 1} [SmallCategory I] (P : Frames I)

theorem specializes (i : I) :
    Presents J ((QW).map ((A₀).map ((specialize c P).app i))) :=
  presents_up J (completedFactor c P i) (completedFactor_unit c P i)

/-- Alternating coordinates on the actual chain-algebra value. -/
@[expose] def coefficients :
    Rel ⋙ Ev ⋙ DerivedCategory.Q ≅ A₀ ⋙ QW :=
  (Functor.isoWhiskerLeft (Rel) (OperatorSingleton.forgetIso RW)).symm ≪≫
    OperatorOrdinal.alternatingIso (Ainf c)

theorem coefficient_completion (i : I) :
    Presents J (DerivedCategory.Q.map ((Ev).map ((coefficientMap c P).app i))) :=
  (specializes c P i).change ((coefficients c).app _) ((coefficients c).app _)
    ((coefficients c).hom.naturality ((specialize c P).app i))

theorem collapsed_completion (i : I) :
    Presents J (DerivedCategory.Q.map
      ((Ev).map ((coefficientMap c P ≫ collapseAlgebra c P).app i))) := by
  erw [NatTrans.comp_app, (Ev).map_comp, DerivedCategory.Q.map_comp]
  exact (coefficient_completion c P i).post _
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (collapse_quasi c P i))

/-- Paper: Complete I.3.5.3.1, p. 102. The specialization used by the
integral comparison, over precisely the original family of factors. -/
theorem factor_completion (x : Factor) :
    Presents J (DerivedCategory.Q.map
      ((Ev).map ((coefficientMap c U ≫ collapseAlgebra c U).app x))) :=
  collapsed_completion c U x

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
