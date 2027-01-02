module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeEvaluate
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeNormalizedEval

/-!
# The pointwise value of the q-site comparison

Paper: Complete I.3.5.3.1, pp. 102–103. From normalized cochains to
the small envelope and the arity-one algebra, with the canonical maps
for change of module universe.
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
local notation "B" => QBase.period c
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "U" => (ModuleCat.uliftFunctor (Ainf c) : M ⥤ N)
local notation "T" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)
local notation "QF" => qLowerComplex B

namespace Frames

variable {J : Type*} [Category* J] (P : Frames J)

/-- The specified small-envelope restriction. -/
@[expose] def pointRestriction : P.rings ⋙ qSections B ≅ P.nerves c ⋙ nerveTotalFunctor (Ainf c) :=
  NatIso.ofComponents
    (fun i =>
      @asIso _ _ _ _ _ (smallRes_isIso B (P.rings.obj i) (framePolynomial B (P.frame i))))
    (fun f => smallRes_slotMap c (P.rings.map f) _ _ (P.images f))

/-- The comparison with the actual shifted joint kernels. -/
@[expose] def pointNormalized :
    (P.rings ⋙ QF) ⋙ Q ≅ (P.normalized c ⋙ T) ⋙ Q :=
  Functor.isoWhiskerLeft P.rings (qLowerComplexIso B) ≪≫ P.pointRestriction c ≪≫
    Functor.isoWhiskerLeft (P.nerves c) (normalizationLimitIso (Ainf c)).symm ≪≫
      Functor.isoWhiskerLeft (P.normalized c) (Functor.mapDerivedCategoryFactors U)

/-- The comparison at each vertex before collapsing empty completions. -/
@[expose] def pointMap :
    (P.rings ⋙ QF) ⋙ Q ≅ (P.complexes c ⋙ T) ⋙ Q :=
  Functor.isoWhiskerLeft P.rings (qLowerComplexIso B) ≪≫ P.pointRestriction c ≪≫
    Functor.isoWhiskerLeft (P.nerves c) (normalizationLimitIso (Ainf c)).symm ≪≫
      P.mark c ≪≫ Functor.isoWhiskerLeft (P.complexes c) (Functor.mapDerivedCategoryFactors U)

end Frames

section

private theorem cancelThree {C : Type*} [Category* C] {a b d e f g : C}
    {x : a ⟶ b} {y : b ⟶ d} {w : a ⟶ e} (i : d ≅ f) (j : f ≅ g) (k : e ≅ g)
    (h : x ≫ y ≫ i.hom ≫ j.hom = w ≫ k.hom) :
    x ≫ y = w ≫ (i ≪≫ j ≪≫ k.symm).inv := by
  apply (Iso.eq_comp_inv _).mpr
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  exact (by simpa only [Category.assoc, k.hom_inv_id, Category.comp_id] using congrArg (· ≫ k.inv) h)

end

namespace Frames
variable {I : Type} [SmallCategory I] (P : Frames I)

/-- Normalized chains before restriction to one vertex. -/
@[expose] def coherentNormalized :
    Q.obj (collectQ.obj (P.rings ⋙ QF)) ≅ (realize c).obj (P.normalized c) :=
  (P.normalizedAlternating c ≪≫ P.fromAlternating c).symm

theorem normalized_evaluates :
    Evaluates (P.coherentNormalized c).hom (P.pointNormalized c).hom := by
  apply Evaluates.inverse (a := (P.coherentNormalized c).symm) (u := (P.pointNormalized c).symm)
  intro i
  let X := (P.nerves c).obj i
  let e := ((Functor.mapDerivedCategoryFactors U).app ((P.normalized c).obj i)).symm
  have h := P.vertexNormalized c i
  erw [qLiftChainsIso_hom_app] at h
  exact cancelThree ((qLowerComplexIso B).app (P.rings.obj i)) ((P.pointRestriction c).app i)
    (e ≪≫ normalizationLimit X) h

end Frames

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
