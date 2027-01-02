module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodScalarUnit

/-!
# The algebra map on arbitrary Taylor targets
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open RelativeTotal CochainComplex.DerivedExtensionScalars
open Masullo.Complete.EInfinity AbsoluteTaylor
open Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
open ToricNerve
open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open DerivedCategory (Q)
open scoped Simplicial TensorProduct NormedField Valued ChangeOfRings

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "φ" => RingHom.comp (B) taylor
local notation "K" => tensorNerve (B)
local notation "HN" => SimplexCategory ⥤ (CommAlgCat Habiro : Type 1)
local notation "SN" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "res" t:max => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras t)
local notation "AH" => affineCochains Habiro
local notation "QH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ Q
local notation "D" => DerivedCategory (ModuleCat Habiro : Type 1)
open SSet SSet.HomotopyCategory OperatorSingleton
local notation "Sm" => smoothZ.FullSubcategory
local notation "Down" => ULiftHom.down
local notation "RW" => CommRingCat.of (Ainf c)
local notation "RH" => CommRingCat.of Habiro
local notation "Rel" T:max => RelativeAlgebra.functor T
local notation "Alt" => ((AH) ⋙ (QH))
local notation "Forget" => AlgebraRoof.forget (RW)
local notation "extended" A:max => paramAlgebra (R := RH)
  (((Down) ⋙ A) ⋙ Rel Habiro) ≫ extend (R := RH) (S := RW) (φ)

/-- Reading the universal coefficient comparison on the period diagram.
The source is extension in commutative algebras. All target edges are
induced by the cosimplicial algebra maps with the prescribed transposes. -/
theorem scalar_maps {A : Sm ⥤ HN} {M : Sm ⥤ D} (d : A ⋙ Alt ≅ M)
    (h : MarkedRelative (R := RH) (S := RW) (φ) (Down ⋙ A)) :
    ∃ m : Down ⋙ M ⋙ (derived (φ)).functor ≅ read (extended A) ⋙ Forget,
      ScalarMaps c d m := by
  obtain ⟨m, hm⟩ := h
  let j := Functor.isoWhiskerRight (Functor.isoWhiskerLeft Down d.symm) (derived (φ)).functor
  refine ⟨j ≪≫ m, ?_⟩
  intro G u v hv
  let s := scalar_expand c u
  obtain ⟨e, he⟩ := hm (Down ⋙ G ⋙ (K)) (Functor.whiskerLeft Down s)
  refine ⟨e, NatTrans.ext (funext fun a => ?_)⟩
  let i := a.objDown
  exact recognize_point c (X := A.obj i) (Y := G.obj i) (M := M.obj i)
    (d.app i) (v.app i) (u.app i) (s.app i) (scalar_expand_apply c u i) (hv i)
    (m.hom.app a) ((CechLimit.Rows.readOver e).app a)
    ((realizationMark ((Down ⋙ G ⋙ (K)) ⋙ Rel (Ainf c))).app a) (he a)

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
