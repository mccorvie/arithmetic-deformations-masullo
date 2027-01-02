module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Products

/-!
# Connectivity of the rows in the algebra comparison

The singleton evaluation of the relative algebra has no negative
cohomology. This property passes to the finite products and through
the collapse used on empty intersections.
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

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation RW
local notation "A₀" => affineCochains W
local notation "U" => Factor.allFrames
local notation "Ind" => Atlas × SimplexCategory

section

open HomologicalComplex
variable {R : Type} [CommRing R]
variable {X Y : CochainComplex (ModuleCat.{0} R) ℤ}

theorem ge_quasi (f : X ⟶ Y) (h : QuasiIso f) :
    X.IsGE 0 ↔ Y.IsGE 0 := by
  rw [CochainComplex.isGE_iff, CochainComplex.isGE_iff]
  exact forall_congr' fun i => forall_congr' fun _ => exactAt_iff_of_quasiIsoAt f i

theorem ge_product {ι : Type} [Finite ι] {Z : ι → CochainComplex (ModuleCat.{0} R) ℤ}
    (f : ∀ i, X ⟶ Z i) (h : IsLimit (Fan.mk X f)) (k : ∀ i, (Z i).IsGE 0) :
    X.IsGE 0 := by
  let ft := Fintype.ofFinite ι
  rw [CochainComplex.isGE_iff]
  intro n hn
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  let H := homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) n
  refine (isLimitFanMkObjOfIsLimit H Z f h).hom_ext ?_
  rintro ⟨i⟩
  exact ((CochainComplex.isGE_iff _ _).mp (k i) n hn).isZero_homology.eq_of_tgt _ _

end

theorem relative_ge (X : SimplexCategory ⥤ CommAlgCat.{0} (Ainf c)) :
    ((Rel ⋙ Ev).obj X).IsGE 0 := by
  apply (ge_quasi _ (RelativeAlgebra.quasiIso_toAlternating_app (Ainf c) X)).mpr
  change CochainComplex.IsGE (((A₀).obj X).extend ComplexShape.embeddingUpNat) 0
  have : CochainComplex.IsStrictlyGE (((A₀).obj X).extend ComplexShape.embeddingUpNat) 0 := by
    infer_instance
  infer_instance

theorem terms_ge (A : Factor ⥤ ChainAlgebra RW) (D : Ind)
    (h : ∀ i, ((A ⋙ Ev).obj i).IsGE 0) :
    ((terms A ⋙ Ev).obj D).IsGE 0 :=
  ge_product (fun i => (Ev).map (Tuple.project A D i))
    (ChainAlgebra.productLevelIsLimit (factor A D) (FintypeCat.of (Fin 1)))
    (fun i => h ⟨D,i⟩)

theorem envelopes_ge (D : Ind) : ((envelopes c ⋙ Ev).obj D).IsGE 0 :=
  (ge_quasi _ (toRows_quasi c D)).mp (terms_ge c ((U).algebra c) D
    (fun i => relative_ge c (((U).nerves c).obj i)))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
