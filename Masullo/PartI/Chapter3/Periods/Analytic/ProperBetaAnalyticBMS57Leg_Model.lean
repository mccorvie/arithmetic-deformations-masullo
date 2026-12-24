module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge
public import Masullo.Foundations.PrismaticSite.QCrystallinePeriod

/-!
# The model and its two generic fibres

Paper: Complete I.3.5.3.2, pp. 103–104. Use the same base map for the
formal model and for algebraic étale comparison.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "Tₚ" => Localization.Away d.μ
local notation "Oₚ" => 𝒪[ℂ_[p.val]]
local notation "Rₚ" => (ULift ℤ_[p.val] : Type 1)
local notation "H₁(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i

open CategoryTheory.Limits IntegralEtale Masullo.ADI.Scholze

section Cover

open AlgebraicGeometry

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {Z : Scheme.{0}} (s : Z ⟶ Spec (CommRingCat.of 𝒪[K])) [LocallyOfFiniteType s]

private def chart (π : 𝒪[K]) (h : TauCeti.Huber.IsPseudoUniformizer (π : K))
    (R : CommRingCat.{0}) (j : Spec R ⟶ Z) [IsOpenImmersion j] : ModelOpen s :=
  letI : Algebra 𝒪[K] R := (Spec.preimage (j ≫ s)).hom.toAlgebra
  have he : j ≫ s = sp (algebraMap 𝒪[K] R) := (Spec.map_preimage (j ≫ s)).symm
  have hft : LocallyOfFiniteType (sp (algebraMap 𝒪[K] R)) := he ▸ inferInstanceAs
    (LocallyOfFiniteType (j ≫ s))
  haveI : Algebra.FiniteType 𝒪[K] R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{0})).mp hft)
  ModelOpen.ofFiniteType s π h R j he

private def cover (π : 𝒪[K]) (h : TauCeti.Huber.IsPseudoUniformizer (π : K)) :
    ModelCover s where
  I := Z.affineOpenCover.I₀
  U i := chart s π h _ (Z.affineOpenCover.f i)
  cover x := ⟨Z.affineOpenCover.idx x, Z.affineOpenCover.covers x⟩

end Cover

attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "η" => sp (Subring.subtype Oₚ)
local notation "κ" => sp (RingHom.comp (algebraMap ℚ ℂ_[p.val]) (bettiToRat N))

/-- The unique integral base map, obtained by evaluating the constant
coefficients of the period map at Fontaine's θ. -/
@[expose] def base : Spec (CommRingCat.of Oₚ) ⟶ Base(N) :=
  letI := d.nonunit
  letI := d.adic
  sp ((WittVector.fontaineTheta (Masullo.ADII.Scholze.valuationRing ℂ_[p.val]) p.val).comp (d.dw.comp PowerSeries.C))

theorem generic_base : η ≫ base d = κ := by
  erw [base, ← sp_comp]
  apply congrArg sp
  apply IsLocalization.ringHom_ext (Submonoid.powers ((N : ℕ) : ℤ))
  exact Subsingleton.elim _ _

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N))

/-- Integral structure map obtained by base change to the valuation ring. -/
@[expose] def structureMap := pullback.snd g (base d)

instance modelSmooth [Smooth g] : Smooth (structureMap d g) :=
  inferInstanceAs (Smooth (pullback.snd g (base d)))

instance modelProper [IsProper g] : IsProper (structureMap d g) :=
  inferInstanceAs (IsProper (pullback.snd g (base d)))

/-- The model cover for the actual p-adic completion, with parameter p. -/
def model (s : Smooth g) : ModelCover (K := ℂ_[p.val]) (structureMap d g) := by
  have h : TauCeti.Huber.IsPseudoUniformizer ((p.val : Oₚ) : ℂ_[p.val]) := by
    rw [Subring.coe_natCast]
    exact Period.pseudo (cyclo d)
  haveI : Smooth (structureMap d g) := modelSmooth d g
  exact cover (K := ℂ_[p.val]) (structureMap d g) p.val h

/-- Base change of a morphism of schemes over the specified base. -/
@[expose] def modelMap {X Y : Over Base(N)} (f : X ⟶ Y) :
    Limits.pullback X.hom (base d) ⟶ Limits.pullback Y.hom (base d) :=
  ((Over.pullback (base d)).map f).left

theorem modelMap_over {X Y : Over Base(N)} (f : X ⟶ Y) :
    modelMap d f ≫ structureMap d Y.hom = structureMap d X.hom :=
  Over.w ((Over.pullback (base d)).map f)

theorem pasted :
    IsPullback (pullback.fst (structureMap d g) η ≫ pullback.fst g (base d))
      (pullback.snd (structureMap d g) η) g κ := by
  rw [← generic_base d]
  exact (IsPullback.of_hasPullback (structureMap d g) η).paste_horiz
    (IsPullback.of_hasPullback g (base d))

/-- Identify the iterated base change with the fibre defining integral étale cohomology. -/
@[expose] def fibreIso : Limits.pullback (structureMap d g) η ≅ padicFiber p g :=
  (pasted d g).isoPullback

variable {X Y : Over Base(N)} (f : X ⟶ Y)

theorem fibreIso_natural [IsProper X.hom] :
    ModelCover.fibreMap (K := ℂ_[p.val]) (modelMap d f) (modelMap_over d f) ≫
      (fibreIso d Y.hom).hom = (fibreIso d X.hom).hom ≫ padicFiberMap p f := by
  have h₁ : padicFiberMap p f ≫ pullback.fst Y.hom κ =
      pullback.fst X.hom κ ≫ f.left := pullback.lift_fst _ _ _
  have h₂ : padicFiberMap p f ≫ pullback.snd Y.hom κ =
      pullback.snd X.hom κ := pullback.lift_snd _ _ _
  have h₃ : modelMap d f ≫ pullback.fst Y.hom (base d) =
      pullback.fst X.hom (base d) ≫ f.left := pullback.lift_fst _ _ _
  have : IsProper (structureMap d X.hom) := modelProper d X.hom
  change (_ ≫ _ : _ ⟶ Limits.pullback Y.hom κ) = _
  apply pullback.hom_ext
  · erw [Category.assoc, Category.assoc, h₁, fibreIso, fibreIso,
      IsPullback.isoPullback_hom_fst, ← Category.assoc, ModelCover.fibreMap_fst,
      ← Category.assoc, IsPullback.isoPullback_hom_fst, Category.assoc, h₃, Category.assoc]
  · erw [Category.assoc, Category.assoc, h₂, fibreIso, fibreIso,
      IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_snd, ModelCover.fibreMap_snd]

section Analytification

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
local notation "η₀" => sp (Subring.subtype 𝒪[K])

variable {U V : Scheme.{0}} {a : U ⟶ Spec (CommRingCat.of 𝒪[K])}
    {b : V ⟶ Spec (CommRingCat.of 𝒪[K])}
    (D : ModelCover (K := K) a) (E : ModelCover (K := K) b)
    [IsProper a] [IsProper b]

/-- Paper: Complete I.3.5.3.2, p. 103. Compare with the canonical cover of
the algebraic generic fibre, independently of the chosen model cover. -/
@[expose] def coverIso :
    D.rigid ≅ (ProperBeta.schemeCover (pullback.snd a η₀)).space :=
  D.properGenericIso ≪≫ D.genericCover.changeCover _

/-- A choice of cover change with explicit arrows, for the naturality square. -/
@[expose] def mappedCoverIso :
    D.rigid ≅ (ProperBeta.schemeCover (pullback.snd a η₀)).space :=
  let A := ProperBeta.schemeCover (pullback.snd a η₀)
  D.properGenericIso ≪≫
    { hom := D.genericCover.map A (𝟙 _) (Category.id_comp _)
      inv := A.map D.genericCover (𝟙 _) (Category.id_comp _)
      hom_inv_id := by
        simp only [SchemeCover.map_comp, Category.id_comp, SchemeCover.map_id]
      inv_hom_id := by
        simp only [SchemeCover.map_comp, Category.id_comp, SchemeCover.map_id]
        rfl }

theorem mappedCoverIso_natural (u : U ⟶ V) (hu : u ≫ b = a) :
    D.map E .formal u hu ≫ (mappedCoverIso E).hom =
      (mappedCoverIso D).hom ≫ (ProperBeta.schemeCover (pullback.snd a η₀)).map
        (ProperBeta.schemeCover (pullback.snd b η₀)) (ModelCover.fibreMap u hu)
        (ModelCover.fibreMap_snd u hu) := by
  let A := ProperBeta.schemeCover (pullback.snd a η₀)
  let B := ProperBeta.schemeCover (pullback.snd b η₀)
  let r := ModelCover.fibreMap u hu
  have hr := ModelCover.fibreMap_snd u hu
  erw [mappedCoverIso, mappedCoverIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    D.properGenericIso_natural E u hu, Category.assoc, Category.assoc]
  refine congrArg (fun w => D.properGenericIso.hom ≫ w) ?_
  change D.genericCover.map E.genericCover r hr ≫
      E.genericCover.map B (𝟙 _) (Category.id_comp _) =
    D.genericCover.map A (𝟙 _) (Category.id_comp _) ≫ A.map B r hr
  simp only [SchemeCover.map_comp, Category.comp_id, Category.id_comp]

end Analytification

end Masullo.Complete.BettiLattices.ProperBetaBMS57
