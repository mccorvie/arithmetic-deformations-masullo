module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition
import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullback

/-!
# Unconditional functoriality of pullbacks on formal sections

Paper: Complete, Theorem I.3.5.3.1, p. 102; BMS, Proposition 9.14. Discharges the
`SectionsReindexEq` hypothesis of `PrismaticAOmega_PushComposition` using
`FormalAOmegaPullback.sectionsReindex_eq`, yielding unconditional décalage pushforward
composition and unconditional composition and identity laws for formal-section pullbacks
on all separated models and smooth integral algebras.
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

/-- Unconditional unfolding of `sectionsReindex` matching `ProperPullback.SectionsReindexEq`. -/
theorem sectionsReindexEq {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (A : Type 1) [CommRing A]
    (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u] :
    SectionsReindexEq J K A u :=
  sectionsReindex_eq J K A u

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. Unconditional compatibility of décalage
with composition of derived direct images along site maps. -/
theorem etaPushComposition_unconditional {C B T : Type 1} [Category.{0} C] [Category.{0} B]
    [Category.{0} T] (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (N : GrothendieckTopology T) (A : Type 1) [CommRing A] (x : A)
    (u : C ⥤ B) (v : B ⥤ T) (w : C ⥤ T)
    [u.IsContinuous J K] [v.IsContinuous K N] [w.IsContinuous J N]
    [RepresentablyFlat u] [RepresentablyFlat v] [RepresentablyFlat w]
    (e : u ⋙ v ≅ w) :
    EtaPushComposition J K N A x u v w e :=
  etaPushComposition J K N A x u v w e
    (sectionsReindexEq J K A u) (sectionsReindexEq K N A v) (sectionsReindexEq J N A w)

section Models

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} {r : W ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    (D : ModelCover p) (E : ModelCover q) (F : ModelCover r)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]
    [AlgebraicGeometry.IsSeparated r]

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. Pullbacks on formal sections of `AΩ`
compose unconditionally for all maps of separated models. -/
theorem formalSections_pullback_comp_unconditional (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W)
    (hg : g ≫ r = q) (hfg : (f ≫ g) ≫ r = p) :
    formalSections_pullback c D F (f ≫ g) hfg =
      formalSections_pullback c E F g hg ≫ formalSections_pullback c D E f hf :=
  formalSections_pullback_comp c D E F f hf g hg hfg
    (sectionsReindexEq _ _ _ _) (sectionsReindexEq _ _ _ _) (sectionsReindexEq _ _ _ _)

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. Pullback on formal sections of `AΩ`
along the identity of a separated model is unconditionally the identity. -/
theorem formalSections_pullback_id_unconditional :
    formalSections_pullback c D D (𝟙 Y) (Category.id_comp p) = 𝟙 _ :=
  formalSections_pullback_id c D (sectionsReindexEq _ _ _ _)

end Models

section Smooth

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]

local notation "base" E:max => Analytification.sp (algebraMap 𝒪[Cyclo.C c]
  (𝒪[Cyclo.C c] ⊗[ℤ] CommRingCat.carrier
    (ObjectProperty.FullSubcategory.obj (E : smoothZ.FullSubcategory))))

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. Pullbacks on formal sections of `AΩ`
compose unconditionally for maps of smooth integral algebras. -/
theorem smooth_pullback_comp_unconditional {E B R : smoothZ.FullSubcategory}
    (u : E ⟶ B) (v : B ⟶ R) :
    formalSections_pullback c (smoothModel c R) (smoothModel c E)
        (smoothModelMap c (u ≫ v)) (smoothModelMap_over c (u ≫ v)) =
      formalSections_pullback c (smoothModel c B) (smoothModel c E)
          (smoothModelMap c u) (smoothModelMap_over c u) ≫
        formalSections_pullback c (smoothModel c R) (smoothModel c B)
          (smoothModelMap c v) (smoothModelMap_over c v) :=
  smooth_pullback_comp c u v
    (sectionsReindexEq _ _ _ _) (sectionsReindexEq _ _ _ _) (sectionsReindexEq _ _ _ _)

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. Pullback on formal sections of `AΩ`
along the identity of a smooth integral algebra is unconditionally the identity. -/
theorem smooth_pullback_id_unconditional (E : smoothZ.FullSubcategory) :
    formalSections_pullback c (smoothModel c E) (smoothModel c E)
      (smoothModelMap c (𝟙 E)) (smoothModelMap_over c (𝟙 E)) = 𝟙 _ :=
  smooth_pullback_id c E (sectionsReindexEq _ _ _ _)

end Smooth

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
