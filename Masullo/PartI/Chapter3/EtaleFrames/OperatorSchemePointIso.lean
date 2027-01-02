module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeEvaluate

/-!
# Evaluation of strict arrows in the original module universe

Paper: Complete I.3.5.3.1, pp. 102–103. Read the roof on the small
model, then transport its vertex formula along the unit of the
equivalence of indexing categories.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory DerivedCategory Masullo.Complete.EInfinity Masullo.ADII.Higher
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "U" => (ModuleCat.uliftFunctor (Ainf c) : M ⥤ N)
local notation "T" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)

section

variable {C : Type*} [Category* C]

/-- Raising the universe of coefficients and localizing at each vertex. -/
@[expose] def liftedPointIso {F G : C ⥤ CochainComplex M ℤ} (a : F ⟶ G) (h : ∀ i, QuasiIso (a.app i)) :
    (F ⋙ T) ⋙ Q ≅ (G ⋙ T) ⋙ Q :=
  have e : ∀ i, IsIso ((Functor.whiskerRight (Functor.whiskerRight a T) Q).app i) := by
    intro i
    have := h i
    exact (isIso_Q_map_iff_quasiIso _ ((T).map (a.app i))).mpr (by infer_instance)
  @asIso _ _ _ _ _ (NatIso.isIso_of_isIso_app (Functor.whiskerRight (Functor.whiskerRight a T) Q))

end

section
variable {V : Type 2} [Category.{1} V] [Abelian V]
  {C : Type*} [Category* C] {I : Type} [SmallCategory I] (s : I ⥤ C)
  {F G : C ⥤ CochainComplex V ℤ}
  (a : F ⟶ G) (u : F ⋙ Q ≅ G ⋙ Q)

theorem pointIso_evaluates (h : ∀ i, u.hom.app i = Q.map (a.app i)) :
    Evaluates (Q.map (collectQ.map (Functor.whiskerLeft s a))) (Functor.whiskerLeft s u.hom) := by
  intro i
  exact (Evaluates.strict (Functor.whiskerLeft s a) i).trans (congrArg (_ ≫ ·) (h (s.obj i)).symm)

theorem pointIso_inv_evaluates (h : ∀ i, u.hom.app i = Q.map (a.app i))
    (e : Q.obj (collectQ.obj (s ⋙ F)) ≅ Q.obj (collectQ.obj (s ⋙ G)))
    (he : e.hom = Q.map (collectQ.map (Functor.whiskerLeft s a))) :
    Evaluates e.inv (Functor.whiskerLeft s u.inv) := by
  have g := pointIso_evaluates s a u h
  rw [← he] at g
  exact Evaluates.inverse (a := e) (u := Functor.isoWhiskerLeft s u) g

end

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
