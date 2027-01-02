module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Projection

/-!
# Algebra units on diagrams of framed rings

Paper: Complete I.3.5.3.1, p. 102. The left leg is the finite-generator
inclusion into the absolute Taylor model. The right leg specializes
coefficients and evaluates the period envelopes on the frame.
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
local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "Π₀" => ToricNerve.period p c.C c.ε c.roots
local notation "R₀" => restrictAlgebras B

open DirectComparison.Starred.Frame
open scoped Classical
variable {A A₂ : smoothZ.FullSubcategory} (F : VerySmallFrame A.obj) (G : VerySmallFrame A₂.obj)
local notation "φ(" A ")" => JacksonLog.fibre A
local notation "q(" F ")" => Stabilized.q (padded F)
local notation "V(" F ")" => generators F

open Masullo.Foundations.ChartSite NormalizedLimit PeriodChart Opposite TauCeti
open BlockEvaluation Principal
attribute [local instance] blockEvalNonunit blockEvalComplete
  SplitEnvelope.frameEnvelopes periodEnvelopes

local notation "b₀" => QBase.period c
local notation "P(" F ")" => framePolynomial b₀ F
local notation "X(" F "," A ")" => smallNerve b₀ A P(F)

local notation "H(" F "," A ")" => Affine.finiteCech (stage A (generators F))
local notation "I₀(" F "," A ")" => periodBlockNerveIso c q(F) A φ(A)

/-- Restriction along the printed Taylor coefficient homomorphism. -/
@[expose] def forgetNerve := (Functor.whiskeringRight SimplexCategory _ _).obj R₀

@[expose] def toFrame : cech q(F) ⋙ Π₀ ⟶ X(F,A) :=
  (I₀(F,A)).hom ≫ project c F

/-- The semilinear unit into the uncollapsed envelope. -/
@[expose] def frameUnit : H(F,A) ⟶ X(F,A) ⋙ R₀ :=
  enlarge F ≫ finiteUnit c q(F) ≫ (forgetNerve c).map (toFrame c F)

variable (f : A ⟶ A₂)
local notation "a₀(" a ")" => ToricNerve.substitution q(F) q(G) (fibreMap f)
  (moveSlot F G f a) (move_eval F G f a)

theorem toFrame_change (a : IntegralImages f F G) :
    Functor.whiskerRight a₀(a) Π₀ ≫ toFrame c G = toFrame c F ≫ slotMap c f F G a := by
  erw [toFrame, toFrame, ← Category.assoc, periodBlockNerveIso_substitution c q(F) A φ(A)
    q(G) φ(A₂) f (moveSlot F G f a) (move_eval F G f a), Category.assoc, project_change,
    Category.assoc]
  rfl

section

private theorem three_squares {C D : Type*} [Category* C] [Category* D] (K : D ⥤ C)
    {a b x y : C} {r s t u : D} {f : a ⟶ b} {g : x ⟶ y} {i : r ⟶ s} {j : t ⟶ u}
    {a₁ : a ⟶ x} {b₁ : b ⟶ y} {a₂ : x ⟶ K.obj r} {b₂ : y ⟶ K.obj s}
    {a₃ : r ⟶ t} {b₃ : s ⟶ u}
    (p : f ≫ b₁ = a₁ ≫ g) (q : g ≫ b₂ = a₂ ≫ K.map i) (h : i ≫ b₃ = a₃ ≫ j) :
    f ≫ b₁ ≫ b₂ ≫ K.map b₃ = (a₁ ≫ a₂ ≫ K.map a₃) ≫ K.map j := by
  rw [← Category.assoc, p, Category.assoc, ← Category.assoc g, q]
  simp only [Category.assoc, ← K.map_comp, h]

end

theorem frameUnit_change (a : IntegralImages f F G) :
    stageMap f V(F) V(G) (image_mem F G f a) ≫ frameUnit c G =
      frameUnit c F ≫ (forgetNerve c).map (slotMap c f F G a) := by
  exact three_squares (forgetNerve c) (i := Functor.whiskerRight a₀(a) Π₀)
    (enlarge_natural F G f a)
    (finiteUnit_substitution c q(F) q(G) (fibreMap f) (moveSlot F G f a) (move_eval F G f a))
    (toFrame_change c F G f a)

universe v u
variable {I : Type u} [Category.{v} I] (P : Frames I)

section

theorem stage_congr {i j : I} {f g : P.rings.obj i ⟶ P.rings.obj j}
    (a : IntegralImages f (P.frame i) (P.frame j))
    (b : IntegralImages g (P.frame i) (P.frame j)) (e : f = g) :
    stageMap f _ _ (image_mem _ _ _ a) = stageMap g _ _ (image_mem _ _ _ b) := by
  subst g
  rfl

end

/-- The finite stages for the integral generating sets of the diagram. -/
@[expose] def stages : I ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Sh) where
  obj i := Affine.finiteCech (stage (P.rings.obj i) (generators (P.frame i)))
  map f := stageMap (P.rings.map f) _ _ (image_mem _ _ _ (P.images f))
  map_id i := (stage_congr P (P.images (𝟙 i)) (IntegralImages.ident _)
    (P.rings.map_id i)).trans (stageMap_id _)
  map_comp f g := (stage_congr P (P.images (f ≫ g))
    (IntegralImages.comp _ _ _ _ _ (P.images f) (P.images g)) (P.rings.map_comp f g)).trans
    (stageMap_comp _ _ _ _ _ (image_mem _ _ _ (P.images f)) (image_mem _ _ _ (P.images g))).symm

/-- The original colimit insertions form the backwards leg. -/
@[expose] def toCommon : stages P ⟶ P.rings ⋙ Affine.commonFunctor where
  app i := colimit.ι (Affine.stages (P.rings.obj i)) (generators (P.frame i))
  naturality _ _ f := (ι_commonMap _ _ _ (image_mem _ _ _ (P.images f))).symm

theorem toCommon_quasi (i : I) : QuasiIso (normalizeMap ((toCommon P).app i)) := by
  have h := Affine.quasiIso_lift (stage (P.rings.obj i) (generators (P.frame i)))
    (P.rings.obj i) (fiberEquiv (P.rings.obj i))
  erw [liftMap_stage (P.rings.obj i) (generators (P.frame i))] at h
  exact h

/-- An actual natural transformation of cosimplicial algebras. -/
@[expose] def units : stages P ⟶ P.nerves c ⋙ forgetNerve c where
  app i := frameUnit c (P.frame i)
  naturality _ _ f := frameUnit_change c _ _ _ (P.images f)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
