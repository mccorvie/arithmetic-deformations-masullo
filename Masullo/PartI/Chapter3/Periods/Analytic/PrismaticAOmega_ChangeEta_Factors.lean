module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeEta_Evaluation

/-!
# Regrouping complexes and derived functors

Paper: Complete I.3.5.3.1, p. 102. Keep the original components when regrouping a string of functors.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor Opposite
open ProperPullback Masullo.ADI.Scholze GlobalComparison
attribute [local instance] HasDerivedCategory.standard

variable {S : Type 1} [SmallCategory S] {A : Type 1} [CommRing A] (x : A)
local notation "ev" t:max => Functor.obj (evaluation _ (ModuleCat A : Type 2)) t
local notation "ρ" X:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) X
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F

local notation "𝐂" M:max => CochainComplex M ℤ
local notation "𝐃" M:max => DerivedCategory M

variable {A₁ A₂ A₃ A₄ : Type 2} [Category.{1} A₁] [Category.{1} A₂] [Category.{1} A₃]
    [Category.{1} A₄] [Abelian A₁] [Abelian A₂] [Abelian A₃] [Abelian A₄]

theorem compFac_group {f : 𝐂 A₁ ⥤ 𝐂 A₂} {f' : 𝐃 A₁ ⥤ 𝐃 A₂}
    {k : 𝐂 A₂ ⥤ 𝐂 A₃} {k' : 𝐃 A₂ ⥤ 𝐃 A₃} {l : 𝐂 A₃ ⥤ 𝐂 A₄} {l' : 𝐃 A₃ ⥤ 𝐃 A₄}
    (θ : Q ⋙ f' ≅ f ⋙ Q) (ψ : Q ⋙ k' ≅ k ⋙ Q) (χ : Q ⋙ l' ≅ l ⋙ Q) :
    compFac (compFac θ ψ) χ = compFac θ (compFac ψ χ) := by
  apply Iso.ext
  apply NatTrans.ext
  funext K
  simp only [compFac_hom_app, Functor.comp_map, Functor.comp_obj, Functor.map_comp, Category.assoc]

theorem eta_inverts : Inverts A (leta x) := fun S _ => etaDiagram_inverts S x

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
