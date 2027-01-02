module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Flat

/-!
# The completion unit of the ordinary scalar model

Paper: Complete I.3.5.3.1, p. 102. The explicit coefficientwise
A_inf-algebra homomorphism realizes the derived completion unit,
with the site marking on the target and the flat marking on the source.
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

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "R₀" => restrictAlgebras B

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "A₀" => affineCochains W
local notation "QW" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
  (ModuleCat W : Type 1) ⋙ DerivedCategory.Q)
local notation "K" => tensorNerve B

local notation "Qh" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat Sh) ⋙ DerivedCategory.Q)
local notation "L" => Functor.mapDerivedCategory (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))
local notation "Ext" => extension c
local notation "C₀" => derivedCompletionFunctor W J
local notation "η" => derivedCompletionUnit W J
local notation "N(" X ")" => Affine.normalize X
local notation "T₀" => (Qh ⋙ Ext ⋙ C₀ ⋙ L)

local notation "R₁" => (Affine.normalization ⋙ Qh ⋙ Ext)
local notation "R₂" => (K ⋙ A₀ ⋙ QW)

open NormalizedLimit

/-- The ordinary extension on the left and the unit on the right give
the same map into alternating cochains. -/
theorem ReadsUnit.square {X : SimplexCategory ⥤ CommAlgCat.{0} Sh}
    {Y : SimplexCategory ⥤ CommAlgCat.{0} W} {u : X ⟶ Y ⋙ R₀}
    {d : (T₀).obj N(X) ⟶ liftNormalized Y} (h : ReadsUnit c u d) :
    (L).map ((η).app ((R₁).obj X)) ≫ d ≫
      (liftComplex W).map (NormalizedLimit.inclusion (levelModules Y)) =
    (L).map ((ordinaryIso c).hom.app X) ≫
      (liftComplex W).map ((A₀).map (liftNerve B u)) := by
  obtain ⟨v, hv, e⟩ := h
  have hsq := tensor_square B u v hv
  erw [← Category.assoc, e, Category.assoc, ← (liftComplex W).map_comp,
    ← hsq, (liftComplex W).map_comp, ordinaryIso_hom, (L).map_comp, Category.assoc]
  rfl

variable {I : Type 1} [SmallCategory I] (P : Frames I)

/-- Normalization to alternating cochains in the universe of the site. -/
@[expose] def includeIso (Y : SimplexCategory ⥤ CommAlgCat.{0} W) :
    liftNormalized Y ≅ (liftComplex W).obj ((A₀).obj Y) := by
  let v := NormalizedLimit.inclusion (levelModules Y)
  have h : IsIso ((QW).map v) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (NormalizedLimit.inclusion_quasiIso (levelModules Y)))
  exact (L).mapIso (@asIso _ _ _ _ ((QW).map v) h)

/-- The comparison on the actual period cochains of a factor. -/
@[expose] def completedFactor (i : I) :
    (L).obj ((C₀).obj ((R₂).obj ((stages P).obj i))) ≅
      (liftComplex W).obj ((A₀).obj ((P.nerves c).obj i)) :=
  (C₀ ⋙ L).mapIso ((ordinaryIso c).app ((stages P).obj i)).symm ≪≫
    (normalizedUnits c P).app i ≪≫ includeIso c _

section

private theorem input_square {C D : Type*} [Category* C] [Category* D] {H : C ⥤ C}
    (u : 𝟭 C ⟶ H) (F : C ⥤ D) {x y : C} (i : x ≅ y) {z : D}
    (d : F.obj (H.obj x) ⟶ z) (g : F.obj y ⟶ z)
    (h : F.map (u.app x) ≫ d = F.map i.hom ≫ g) :
    F.map (u.app y) ≫ F.map (H.map i.inv) ≫ d = g := by
  rw [← Category.assoc, ← F.map_comp, ← u.naturality, Functor.id_map, F.map_comp,
    Category.assoc, h, ← Category.assoc, ← F.map_comp, i.inv_hom_id]
  exact (congrArg (fun k => k ≫ g) (F.map_id y)).trans (Category.id_comp g)

end

theorem completedFactor_unit (i : I) :
    (L).map ((η).app ((R₂).obj ((stages P).obj i))) ≫ (completedFactor c P i).hom =
      (liftComplex W).map ((A₀).map ((specialize c P).app i)) :=
  input_square (η) (L) ((ordinaryIso c).app ((stages P).obj i))
    (((normalizedUnits c P).app i).hom ≫ (includeIso c ((P.nerves c).obj i)).hom)
    ((liftComplex W).map ((A₀).map ((specialize c P).app i)))
    (ReadsUnit.square c (normalizedUnits_spec c P i))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
