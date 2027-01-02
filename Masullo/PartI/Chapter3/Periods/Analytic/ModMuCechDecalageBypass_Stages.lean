module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Tower
import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Acyclic
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorSingleObject
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow

/-!
# Derived sections of towers killed by powers of p

Evaluate after deriving the functor on towers using the two composition
comparisons. The exponent may vary freely with the stage.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus
open ConstantsArrow ConstantsAssembly
open scoped Pointwise

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers

variable {A : Type 1} [CommRing A]
local notation "M" => (ModuleCat A : Type 2)
local notation "H(" i ")" => DerivedCategory.homologyFunctor M i

private theorem torsionComplete (X : M) (p n : ℕ) (h : p ^ n • 𝟙 X = 0) :
    TauCeti.IsDerivedComplete (Ideal.span {(p : A)}) X := by
  apply TauCeti.IsDerivedComplete.of_pow_smul_eq_bot (k := n)
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  change (p : A) ^ n • y = 0
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have hh := congrArg ModuleCat.Hom.hom h
  rw [ModuleCat.hom_nsmul] at hh
  exact DFunLike.congr_fun hh y

variable {C : Type 2} [Category.{1} C] [Abelian C]

private def singleIso (X : C) :
    Q.obj ((inDegreeZero C).obj X) ≅ (singleFunctor C 0).obj X :=
  ι.preimageIso ((DerivedCategory.singleFunctorIsoCompQ C 0).app X).symm

variable [EnoughInjectives C] [IsGrothendieckAbelian.{1} C] [EnoughInjectives (ℕᵒᵖ ⥤ C)]
  (F : C ⥤ ModuleCat.{1} A) [F.Additive] (T : ℕᵒᵖ ⥤ C)

private def evalSections (k : ℕ) :
    ((evaluation ℕᵒᵖ M).obj (op k)).rightDerivedFunctorPlus.obj
      ((derivedSections (levelwise F)).obj T) ≅
    F.rightDerivedFunctorPlus.obj ((singleFunctor C 0).obj (T.obj (op k))) := by
  let U := (evaluation ℕᵒᵖ C).obj (op k)
  let V := (evaluation ℕᵒᵖ M).obj (op k)
  let X := Q.obj ((inDegreeZero _).obj T)
  have : U.PreservesInjectiveObjects := evaluation_preservesInjectiveObjects _
  let e := Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic (levelwise F) V
    (fun I _ => V.rightAcyclic_of_exact _)
  let d := Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic U F (acyclicImage_inj _ _)
  exact (e.app X).symm ≪≫ d.app X ≪≫ F.rightDerivedFunctorPlus.mapIso
    (U.rightDerivedFunctorPlus.mapIso (singleIso T) ≪≫ U.rightDerivedFunctorPlusObjSingleIso T)

/-- The derived limit of the tower of derived values is cohomologically
p-complete when each stage is killed by some power of p. -/
theorem complete_sections_limit (p : ℕ) (h : ∀ k : ℕ, ∃ n : ℕ, p ^ n • 𝟙 (T.obj (op k)) = 0) :
    completeCohomology (p : A) (ι.obj ((RlimModules A).obj ((derivedSections (levelwise F)).obj T))) := by
  refine complete_limit _ (fun k i => ?_)
  obtain ⟨n, hn⟩ := h k
  let G := singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ ι ⋙ H(i)
  have hc : TauCeti.IsDerivedComplete (Ideal.span {(p : A)}) (G.obj (T.obj (op k))) := by
    apply torsionComplete _ p n
    simpa only [Functor.map_nsmul, G.map_id, Functor.map_zero] using congrArg G.map hn
  exact hc.of_linearEquiv ((ι ⋙ H(i)).mapIso (evalSections F T k)).symm.toLinearEquiv

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
