module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Decalage
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Formal
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Identity

/-!
# Functoriality of the pullbacks on formal sections

Paper: Complete, Theorem I.3.5.3.1, p. 102; BMS, Proposition 9.14. The geometric pullbacks on
formal sections of `AΩ` respect composition and identities, for all separated models and for
smooth integral algebras. No comparison with prismatic cohomology is used.

The law for completed period complexes, `periodPushComposition`, has no hypotheses. The law for
décalage, `etaPushComposition`, uses the definition of the reindexing of derived sections, whose
body is not visible from here. That definition enters as an explicit equation
`SectionsReindexEq`, one for each map of sites.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory
open Analytification PullbackClosure PullbackFinal ProperPullback
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued TensorProduct
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]

local notation "A" => (ULift (Ainf c) : Type 1)

section Models

variable {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} {r : W ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    (D : ModelCover p) (E : ModelCover q) (F : ModelCover r)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]
    [AlgebraicGeometry.IsSeparated r]

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. Pullbacks on formal sections of `AΩ` compose,
for all maps of separated models. The three hypotheses unfold the reindexing of derived
sections. -/
theorem formalSections_pullback_comp (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W)
    (hg : g ≫ r = q) (hfg : (f ≫ g) ≫ r = p)
    (hu : SectionsReindexEq (formalZariski r) (formalZariski q) A (formalOpenMap g hg))
    (hv : SectionsReindexEq (formalZariski q) (formalZariski p) A (formalOpenMap f hf))
    (hw : SectionsReindexEq (formalZariski r) (formalZariski p) A
      (formalOpenMap (f ≫ g) hfg)) :
    formalSections_pullback c D F (f ≫ g) hfg =
      formalSections_pullback c E F g hg ≫ formalSections_pullback c D E f hf :=
  formalSections_pullback_comp_of_laws c D E F f hf g hg hfg
    (periodPushComposition c D E F f hf g hg hfg)
    (etaPushComposition _ _ _ A (periodMu c) _ _ _ _ hu hv hw)

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. Pullback on formal sections of `AΩ` along the
identity of a separated model is the identity. The hypothesis unfolds the reindexing of derived
sections for the identity map. -/
theorem formalSections_pullback_id
    (h : SectionsReindexEq (formalZariski p) (formalZariski p) A
      (formalOpenMap (𝟙 Y) (Category.id_comp p))) :
    formalSections_pullback c D D (𝟙 Y) (Category.id_comp p) = 𝟙 _ := by
  have hc : (𝟙 Y ≫ 𝟙 Y) ≫ p = p := by rw [Category.id_comp, Category.id_comp]
  have h₂ : SectionsReindexEq (formalZariski p) (formalZariski p) A
      (formalOpenMap (𝟙 Y ≫ 𝟙 Y) hc) := by
    have (s : Y ⟶ Y) (hs : s ≫ p = p) (e : s = 𝟙 Y) :
        SectionsReindexEq (formalZariski p) (formalZariski p) A (formalOpenMap s hs) := by
      subst e
      exact h
    exact this _ hc (Category.id_comp _)
  exact formalSections_pullback_id_of_laws c D hc
    (periodPushComposition c D D D _ _ _ _ hc)
    (etaPushComposition _ _ _ A (periodMu c) _ _ _ _ h h h₂)
    (formalSections_pullback_id_isIso c D)

end Models

section Smooth

local notation "base" E:max => Analytification.sp (algebraMap 𝒪[Cyclo.C c]
  (𝒪[Cyclo.C c] ⊗[ℤ] CommRingCat.carrier
    (ObjectProperty.FullSubcategory.obj (E : smoothZ.FullSubcategory))))

/-- The composite of two maps of smooth models lies over the base. -/
theorem smoothModelMap_comp_over {E B R : smoothZ.FullSubcategory} (u : E ⟶ B) (v : B ⟶ R) :
    (smoothModelMap c v ≫ smoothModelMap c u) ≫ base E = base R := by
  rw [Category.assoc, smoothModelMap_over, smoothModelMap_over]

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. Pullbacks on formal sections of `AΩ` compose
for maps of smooth integral algebras. The three hypotheses unfold the reindexing of derived
sections. -/
theorem smooth_pullback_comp {E B R : smoothZ.FullSubcategory} (u : E ⟶ B) (v : B ⟶ R)
    (hu : SectionsReindexEq (formalZariski (base E)) (formalZariski (base B)) A
      (formalOpenMap (smoothModelMap c u) (smoothModelMap_over c u)))
    (hv : SectionsReindexEq (formalZariski (base B)) (formalZariski (base R)) A
      (formalOpenMap (smoothModelMap c v) (smoothModelMap_over c v)))
    (hw : SectionsReindexEq (formalZariski (base E)) (formalZariski (base R)) A
      (formalOpenMap (smoothModelMap c v ≫ smoothModelMap c u)
        (smoothModelMap_comp_over c u v))) :
    formalSections_pullback c (smoothModel c R) (smoothModel c E)
        (smoothModelMap c (u ≫ v)) (smoothModelMap_over c (u ≫ v)) =
      formalSections_pullback c (smoothModel c B) (smoothModel c E)
          (smoothModelMap c u) (smoothModelMap_over c u) ≫
        formalSections_pullback c (smoothModel c R) (smoothModel c B)
          (smoothModelMap c v) (smoothModelMap_over c v) :=
  smooth_pullback_comp_of_laws c u v (smoothModelMap_comp_over c u v)
    (periodPushComposition c _ _ _ _ _ _ _ (smoothModelMap_comp_over c u v))
    (etaPushComposition _ _ _ A (periodMu c) _ _ _ _ hu hv hw)

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. Pullback on formal sections of `AΩ` along the
identity of a smooth integral algebra is the identity. -/
theorem smooth_pullback_id (E : smoothZ.FullSubcategory)
    (h : SectionsReindexEq (formalZariski (base E)) (formalZariski (base E)) A
      (formalOpenMap (𝟙 _) (Category.id_comp (base E)))) :
    formalSections_pullback c (smoothModel c E) (smoothModel c E)
      (smoothModelMap c (𝟙 E)) (smoothModelMap_over c (𝟙 E)) = 𝟙 _ := by
  have e : smoothModelMap c (𝟙 E) = 𝟙 _ := by
    erw [smoothModelMap, CategoryTheory.Functor.map_id]
    exact AlgebraicGeometry.Spec.map_id _
  rw [← formalSections_pullback_id c (smoothModel c E) h]
  congr 1

end Smooth

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
