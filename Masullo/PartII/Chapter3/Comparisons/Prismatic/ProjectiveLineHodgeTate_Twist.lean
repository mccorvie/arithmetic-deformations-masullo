module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Twist
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_TwoOpens
import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Conormal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedSite
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic

/-!
# Cohomology with coefficients twisted by a line

Complete, Theorem II.3.8.3.1, pp. 209–210.

Let `L` be an invertible module over the residue ring `C` of a bounded prism. Tensoring with `L` is
an exact equivalence which commutes with sections, so the cohomology of `F ⊗ L` on a formal étale
chart is the cohomology of `F` tensored with `L`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms

universe u

section Site

variable {D : Type (u + 1)} [SmallCategory D] {J : GrothendieckTopology D}
  {S : Type u} [CommRing S]

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem compose_equiv (T : ModuleCat.{u + 1} S ⥤ ModuleCat.{u + 1} S) [T.IsEquivalence] :
    (sheafCompose J T).IsEquivalence :=
  (Stacks.EtaleCohomology.sheafComposeEquivalence J T.asEquivalence).isEquivalence_functor

/-- Cohomology commutes with an exact equivalence of coefficients. -/
private def composeCohomology (T : ModuleCat.{u + 1} S ⥤ ModuleCat.{u + 1} S) [T.IsEquivalence]
    [T.Additive] (V : D) (F : Sheaf J (ModuleCat.{u + 1} S)) (n : ℕ) :
    cohomologyAt V ((sheafCompose J T).obj F) n ≅ T.obj (cohomologyAt V F n) :=
  have := compose_equiv (J := J) T
  let L := sheafCompose J T
  have hL : PreservesFiniteLimits L := inferInstance
  have : PreservesFiniteColimits L := inferInstance
  have : L.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ hL
  let G := sectionsAt J S V
  have hi : ∀ I : Sheaf J (ModuleCat.{u + 1} S), Injective I → G.rightAcyclic (L.obj I) :=
    fun I hI => by
      have : Injective (L.obj I) := (L.asEquivalence.map_injective_iff I).mpr hI
      exact G.rightAcyclic_of_injective _
  have i : G ⋙ T ≅ L ⋙ G := Iso.refl _
  ((G.rightDerivedCompIso T n).app F).symm ≪≫ (Functor.rightDerivedIsoOfNatIso i n).app F ≪≫
    Stacks.Cohomology.AffineComparison.rightDerivedCollapseIso L G hi F
      (L.rightAcyclic_of_exact F) n |>.symm

end Site

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The cohomology of a sheaf twisted by a line
over the residue ring is the twist of its cohomology. -/
def tensorCohomology (F : Sheaf (JEt Y) (ModuleCat.{u + 1} (P.obj.carrier ⧸ P.obj.prism.ideal)))
    (L : ModuleCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
    [Module.Invertible (P.obj.carrier ⧸ P.obj.prism.ideal) L] (V : FormalEt Y) (n : ℕ) :
    cohomologyAt V (tensorLine F L) n ≅ (tensorFunctor L).obj (cohomologyAt V F n) :=
  have := tensorFunctor_isEquivalence L
  composeCohomology (tensorFunctor L) V F n

end Masullo.ADIV.PrimeComparison.LineCohomology

namespace Masullo.ADIV.PrimeComparison.LineCohomology

section
universe u
open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}

local notation "C₀" => P.obj.carrier ⧸ P.obj.prism.ideal

/-- The tensor comparison in terms of the two comparisons for composition. -/
theorem tensorCohomology_inv (F : Sheaf (JEt Y) (ModuleCat.{u + 1} C₀))
    (M : ModuleCat.{u} C₀) [Module.Invertible C₀ M] (V : FormalEt Y) (n : ℕ)
    [hT : (tensorFunctor M).IsEquivalence] [(tensorFunctor M).Additive]
    [_hL : (sheafCompose (JEt Y) (tensorFunctor M)).IsEquivalence] :
    let T := tensorFunctor M
    let L := sheafCompose (JEt Y) T
    let G := sectionsAt (JEt Y) C₀ V
    have : L.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ (inferInstance : PreservesFiniteLimits L)
    ∀ [IsIso (L.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.singleFunctor _ 0).obj F))],
    (tensorCohomology F M V n).inv =
      (G.rightDerivedCompIso T n).inv.app F ≫
      (Functor.rightDerivedIsoOfNatIso (show G ⋙ T ≅ L ⋙ G from Iso.refl _) n).hom.app F ≫
      (Stacks.DerivedIndexing.rightDerivedIso (L ⋙ G) n).hom.app F ≫
      (DerivedCategory.Plus.homologyFunctor _ (n : ℤ)).map
        ((L.rightDerivedFunctorPlusComp G).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≫
          G.rightDerivedFunctorPlus.map
            (L.rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh 0).hom.app F) ≫
              inv (L.rightDerivedFunctorPlusUnith.app
                ((HomotopyCategory.Plus.singleFunctor _ 0).obj F)) ≫
              L.mapSingleFunctorCompQhIso.hom.app F)) ≫
      (Stacks.DerivedIndexing.rightDerivedIso G n).inv.app (L.obj F) := by
  intro T L G _ _
  rfl

end
end Masullo.ADIV.PrimeComparison.LineCohomology
