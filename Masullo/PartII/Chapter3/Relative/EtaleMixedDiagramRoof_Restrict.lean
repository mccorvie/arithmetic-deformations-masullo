module
public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Limit
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Pull

/-!
# Restricting semilinear arrows to a small subdiagram

The injective-resolution argument of EtaleMixedReduction_Composition,
with independent universes for the two index categories, applies to the
finite diagram of intersections inside the category of all charts.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 (limitRestriction injectiveModel toInjectiveModel
  injectiveModel_injective isIso_Q_toInjectiveModel isIso_unit_injectiveModel)

universe u v z

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule

section Paste

variable {D : Type*} [Category* D]

private theorem ext_paste {a z z' j e : D} {f g : a ⟶ z} (m : a ⟶ j) (f' g' : j ⟶ z') (n : z ⟶ z')
    (u : e ⟶ j) (hn : IsIso n) (hu : IsIso u) (hf : m ≫ f' = f ≫ n) (hg : m ≫ g' = g ≫ n)
    (h : u ≫ f' = u ≫ g') : f = g := by
  rw [← cancel_mono n, ← hf, ← hg, (cancel_epi u).mp h]

private theorem square_paste {a b c a' b' c' : D} (i : a ⟶ b) (j : b ⟶ c) (i' : a' ⟶ b')
    (j' : b' ⟶ c') (x : a ⟶ a') (y : b ⟶ b') (z : c ⟶ c') (h₁ : x ≫ i' = i ≫ y)
    (h₂ : y ≫ j' = j ≫ z) : x ≫ i' ≫ j' = (i ≫ j) ≫ z := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

private theorem map_square {E : Type*} [Category* E] (F : D ⥤ E) {a b c d : D} {x : a ⟶ b}
    {y : b ⟶ c} {x' : a ⟶ d} {y' : d ⟶ c} (h : x ≫ y = x' ≫ y') :
    F.map x ≫ F.map y = F.map x' ≫ F.map y' :=
  (F.map_comp x y).symm.trans ((congrArg F.map h).trans (F.map_comp x' y'))

end Paste

section Pull

variable {R : Type u} [CommRing R]
variable {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]
variable {K' : Type z} [Category.{u} K'] [EssentiallySmall.{u} K']

private theorem pull_unit (w : K' ⥤ K) (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) :
    (lim : (K ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app L ≫ pull w L =
      Plus.Q.map ((limitRestriction w).mapCochainComplexPlus.app L) ≫
        (lim : (K' ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app
          ((pre w R).mapCochainComplexPlus.obj L) :=
  transfer_unit lim lim (pre w R) (limitRestriction w) L

private theorem isIso_limit_map {L M : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)} (i : L ⟶ M)
    (h : IsIso (Plus.Q.map i)) : IsIso ((derivedLimit R K).map (Plus.Q.map i)) :=
  Functor.map_isIso _ _

private theorem isIso_exact {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
    (F : C ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {L M : CochainComplex.Plus C} (i : L ⟶ M) (h : IsIso (Plus.Q.map i)) :
    IsIso (Plus.Q.map (F.mapCochainComplexPlus.map i)) := by
  have hq : QuasiIso i.hom := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact (ObjectProperty.isIso_hom_iff _).mpr h
  exact Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _
    (inferInstanceAs (QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map i.hom)))

end Pull

section Restrict

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
variable {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]
variable {K' : Type z} [Category.{u} K'] [EssentiallySmall.{u} K']

private theorem restrictLim_π (F : K ⥤ ModuleCat.{u} S) (k : K) :
    (restrictLim σ K).hom.app F ≫ limit.π (F ⋙ ModuleCat.restrictScalars.{u} σ) k =
      (ModuleCat.restrictScalars.{u} σ).map (limit.π F k) := by
  have := restrict_preservesLimits σ K
  exact preservesLimitIso_hom_π (ModuleCat.restrictScalars.{u} σ) F k

/-- Restriction of scalars of limits commutes with the restriction along a functor. -/
private theorem restrictLim_pre (w : K' ⥤ K) (F : K ⥤ ModuleCat.{u} S) :
    (restrictLim σ K).hom.app F ≫ limit.pre (F ⋙ ModuleCat.restrictScalars.{u} σ) w =
      (ModuleCat.restrictScalars.{u} σ).map (limit.pre F w) ≫ (restrictLim σ K').hom.app (w ⋙ F) := by
  refine limit.hom_ext fun k => ?_
  have h₁ := congrArg ((restrictLim σ K).hom.app F ≫ ·)
    (limit.pre_π (F ⋙ ModuleCat.restrictScalars.{u} σ) w k)
  have h₂ := congrArg ((ModuleCat.restrictScalars.{u} σ).map (limit.pre F w) ≫ ·)
    (restrictLim_π σ (w ⋙ F) k)
  refine (Category.assoc _ _ _).trans (h₁.trans ((restrictLim_π σ F (w.obj k)).trans ?_))
  refine Eq.symm ((Category.assoc _ _ _).trans (h₂.trans ?_))
  exact ((ModuleCat.restrictScalars.{u} σ).map_comp _ _).symm.trans
    (congrArg (ModuleCat.restrictScalars.{u} σ).map (limit.pre_π F w k))

private theorem restrictLim_isIso (J : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)) :
    IsIso (Plus.Q.map ((restrictLim σ K).hom.mapCochainComplexPlus.app J)) := by
  have h : IsIso ((restrictLim σ K).hom.mapCochainComplexPlus.app J).hom :=
    @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n =>
      (NatIso.isIso_app_of_isIso (restrictLim σ K).hom (J.obj.X n))
  exact Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _
    (@quasiIso_of_isIso _ _ _ _ _ _ _ _ h _ _ :
      QuasiIso ((restrictLim σ K).hom.mapCochainComplexPlus.app J).hom)

private theorem restrict_unit_isIso (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)) :
    IsIso ((lim : (K ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app
      ((restrictDiagram σ K).mapCochainComplexPlus.obj (injectiveModel L))) :=
  acyclicUnit lim _ fun n =>
    limit_restrict_acyclic R S σ K _ (injectiveModel_injective L n)

private theorem pull_restrict_paste {D : Type*} [Category* D] {a b c d e f g h i j : D}
    (r : a ⟶ b) (u : b ⟶ c) (ρ : c ⟶ d) (t : d ⟶ e) (p : a ⟶ f) (u' : f ⟶ d) (l : f ⟶ g)
    (v : g ⟶ e) (l' : a ⟶ h) (p' : h ⟶ g) (r' : h ⟶ i) (v' : i ⟶ j) (ρ' : j ⟶ e)
    (l'' : b ⟶ i) (t' : c ⟶ j) (h₁ : r ≫ u ≫ ρ = p ≫ u') (h₂ : u' ≫ t = l ≫ v)
    (h₃ : p ≫ l = l' ≫ p') (h₄ : r' ≫ v' ≫ ρ' = p' ≫ v) (h₅ : r ≫ l'' = l' ≫ r')
    (h₆ : u ≫ t' = l'' ≫ v') : (r ≫ u) ≫ ρ ≫ t = (r ≫ u) ≫ t' ≫ ρ' := by
  have e₁ : (r ≫ u) ≫ ρ ≫ t = l' ≫ p' ≫ v := by
    rw [← Category.assoc _ ρ, Category.assoc r, h₁, Category.assoc, h₂, ← Category.assoc, h₃,
      Category.assoc]
  have e₂ : (r ≫ u) ≫ t' ≫ ρ' = l' ≫ p' ≫ v := by
    rw [Category.assoc, ← Category.assoc u, h₆, Category.assoc, ← Category.assoc r, h₅,
      Category.assoc, h₄]
  exact e₁.trans e₂.symm

/-- Restriction of scalars of derived limits commutes with the restriction along a functor of index
categories. -/
theorem restrict_pull (w : K' ⥤ K) (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)) :
    derivedRestrict σ L ≫ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map
        (pull w L) =
      pull w ((restrictDiagram σ K).mapCochainComplexPlus.obj L) ≫
        derivedRestrict σ ((pre w S).mapCochainComplexPlus.obj L) := by
  let U := (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus
  let j := toInjectiveModel L
  let J := injectiveModel L
  have hj := isIso_Q_toInjectiveModel L
  have hw := isIso_exact (pre w S) j hj
  refine ext_paste ((derivedLimit R K).map (Plus.Q.map
      ((restrictDiagram σ K).mapCochainComplexPlus.map j))) _ _
    (U.map ((derivedLimit S K').map (Plus.Q.map ((pre w S).mapCochainComplexPlus.map j))))
    (Plus.Q.map ((restrictLim σ K).hom.mapCochainComplexPlus.app J) ≫
      (lim : (K ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app
        ((restrictDiagram σ K).mapCochainComplexPlus.obj J))
    (@Functor.map_isIso _ _ _ _ _ _ U _ (isIso_limit_map _ hw))
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (restrictLim_isIso σ J) (restrict_unit_isIso σ L))
    (square_paste _ _ _ _ _ _ _ (derivedRestrict_naturality j)
      ((U.map_comp _ _).symm.trans
        ((congrArg U.map (pull_natural w j)).trans (U.map_comp _ _))))
    (square_paste _ _ _ _ _ _ _ (pull_natural w _)
      (derivedRestrict_naturality ((pre w S).mapCochainComplexPlus.map j))) ?_
  have c : (restrictLim σ K).hom.mapCochainComplexPlus.app J ≫
      (limitRestriction w).mapCochainComplexPlus.app
        ((restrictDiagram σ K).mapCochainComplexPlus.obj J) =
      (ModuleCat.restrictScalars.{u} σ).mapCochainComplexPlus.map
        ((limitRestriction w).mapCochainComplexPlus.app J) ≫
          (restrictLim σ K').hom.mapCochainComplexPlus.app
            ((pre w S).mapCochainComplexPlus.obj J) :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n =>
      restrictLim_pre σ w (J.obj.X n))
  have c' := map_square Plus.Q c
  exact pull_restrict_paste _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (derivedRestrict_unit σ J)
    ((U.map_comp _ _).symm.trans ((congrArg U.map (pull_unit w J)).trans (U.map_comp _ _)))
    ((plusFactors (ModuleCat.restrictScalars.{u} σ)).inv.naturality
      ((limitRestriction w).mapCochainComplexPlus.app J)).symm
    (derivedRestrict_unit σ ((pre w S).mapCochainComplexPlus.obj J)) c'
    (pull_unit w ((restrictDiagram σ K).mapCochainComplexPlus.obj J))

end Restrict

end Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof
