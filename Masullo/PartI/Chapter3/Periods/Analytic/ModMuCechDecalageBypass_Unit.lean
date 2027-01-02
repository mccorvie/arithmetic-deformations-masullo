module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Reduce
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Tail

/-!
# Reduction of the canonical completion unit

The cone is a shift of the derived limit of the p-power system. The
argument works after any additive triangulated functor, including
derived sections on a site with nonexact countable products.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open DerivedCategory ConstantsArrow
open Masullo.ADIV.PrimeComparison.FiniteFixed Masullo.ADIV.Interpolation.NearbyCycles

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

variable {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]
  (G : DerivedCategory.Plus A ⥤ DerivedCategory B) [G.Additive] [G.CommShift ℤ]
  [G.IsTriangulated] (p : ℕ)

private theorem isoScalar {X Y : DerivedCategory B} (e : X ≅ Y)
    (h : IsIso (p • 𝟙 Y)) : IsIso (p • 𝟙 X) := by
  refine (isIso_comp_right_iff _ e.hom).mp ?_
  rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id e.hom,
    ← Preadditive.comp_nsmul]
  infer_instance

private theorem redInclusion {K L P : CochainComplex.Plus A}
    (f : K ⟶ L) (u : L ⟶ P)
    (e : P.obj ≅ CochainComplex.mappingCone f.hom)
    (he : u.hom ≫ e.hom = CochainComplex.mappingCone.inr f.hom)
    (hp : IsIso (p • 𝟙 (G.obj (Plus.Q.obj K)))) :
    IsIso ((derivedReduction p).map (G.map (Plus.Q.map u))) := by
  obtain ⟨W,b,d,h⟩ := distinguished_cocone_triangle (Plus.Q.map u)
  have hT := rot_of_distTriang _ (mappingCone_triangle_distinguished f.hom)
  let i : Plus.ι.obj W ≅ Q.obj K.obj⟦(1 : ℤ)⟧ :=
    Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (Plus.ι.map_distinguished _ h) hT
      (Iso.refl _) (Q.mapIso e) (by
        change Q.map u.hom ≫ Q.map e.hom = 𝟙 _ ≫ Q.map (CochainComplex.mappingCone.inr f.hom)
        rw [← Q.map_comp, he, Category.id_comp]))
  let j : W ≅ (Plus.Q.obj K)⟦(1 : ℤ)⟧ :=
    Plus.ι.preimageIso (i ≪≫ ((Plus.ι.commShiftIso (1 : ℤ)).app (Plus.Q.obj K)).symm)
  refine Primary.reduction_of_triangle p _ (G.map_distinguished _ h) ?_
  refine isoScalar p (G.mapIso j ≪≫ (G.commShiftIso (1 : ℤ)).app _) ?_
  let S := shiftFunctor (DerivedCategory B) (1 : ℤ)
  change IsIso (p • 𝟙 (S.obj (G.obj (Plus.Q.obj K))))
  rw [← S.map_id, ← S.map_nsmul]
  infer_instance

end

section

variable {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]
  (G : DerivedCategory A ⥤ DerivedCategory B) [G.Additive] [G.CommShift ℤ]
  [G.IsTriangulated] (p : ℕ) (X : A)
  [HasLimitsOfShape ℕᵒᵖ A] [EnoughInjectives A] [EnoughInjectives (ℕᵒᵖ ⥤ A)]
  [Functor.Additive (lim : (ℕᵒᵖ ⥤ A) ⥤ A)]

local notation "L" => (lim : (ℕᵒᵖ ⥤ A) ⥤ A)
local notation "N" => Functor.obj (Functor.const ℕᵒᵖ) X
local notation "K" => Functor.obj (inDegreeZero _) (pPowerTower p X)
local notation "H" => Functor.rightDerivedFunctorPlus L ⋙ Plus.ι

private theorem pAuto :
    IsIso (p • 𝟙 (((H) ⋙ G).obj (Plus.Q.obj K))) := by
  let i : Plus.Q.obj K ≅ (Plus.singleFunctor _ 0).obj (pPowerTower p X) :=
    Plus.ι.preimageIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (pPowerTower p X)).symm
  refine isoScalar p (((H) ⋙ G).mapIso i) ?_
  have hp : IsIso (p • 𝟙 ((H).obj ((Plus.singleFunctor _ 0).obj (pPowerTower p X)))) :=
    pPower_invertible p X
  dsimp only [Functor.comp_obj] at hp ⊢
  rw [← G.map_id, ← G.map_nsmul]
  exact @Functor.map_isIso _ _ _ _ _ _ G _ hp

/-- The derived limit of the inclusion of the constant term in the
Koszul tower is an equivalence after reducing modulo p. -/
theorem reduce_koszul_inclusion
    (u : (inDegreeZero _).obj N ⟶ pKoszulTower p X)
    (hu : u.hom = CochainComplex.mappingCone.inr
      ((CochainComplex.singleFunctor _ 0).map (pPowerDifferential p X))) :
    IsIso ((derivedReduction p).map (G.map ((H).map (Plus.Q.map u)))) :=
  redInclusion ((H) ⋙ G) p ((inDegreeZero _).map (pPowerDifferential p X))
    u (Iso.refl _) ((Category.comp_id _).trans hu) (pAuto G p X)

/-- The canonical completion map reduces to an equivalence after applying G. -/
theorem reduce_unit
    (u : (inDegreeZero _).obj N ⟶ pKoszulTower p X)
    (hu : u.hom = CochainComplex.mappingCone.inr
      ((CochainComplex.singleFunctor _ 0).map (pPowerDifferential p X))) :
    IsIso ((derivedReduction p).map (G.map
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app X ≫
        Plus.ι.map
          (Plus.Q.map ((inDegreeZero _).map (constLimAdj.unit.app X)) ≫
          (toDerivedPush L).app N ≫
          (L).rightDerivedFunctorPlus.map (Plus.Q.map u))))) := by
  have h := toDerivedPush_isIso L N (constant_unit X)
  have ht := reduce_koszul_inclusion G p X u hu
  dsimp only [Functor.comp_map] at ht
  let F := G ⋙ derivedReduction p
  let U := Plus.ι ⋙ F
  let j : X ⟶ (L).obj N := constLimAdj.unit.app X
  let u₁ := Plus.Q.map ((inDegreeZero _).map j)
  let u₂ := (toDerivedPush L).app N
  let u₃ := (L).rightDerivedFunctorPlus.map (Plus.Q.map u)
  have a₃ : IsIso (U.map u₃) := ht
  have a₂ : IsIso u₂ := h
  have a₁ : IsIso u₁ := by unfold u₁ j; infer_instance
  have a : IsIso (U.map (u₁ ≫ u₂ ≫ u₃)) := by
    erw [U.map_comp u₁ (u₂ ≫ u₃), U.map_comp u₂ u₃]
    exact IsIso.comp_isIso' (U.map_isIso u₁) (IsIso.comp_isIso' (U.map_isIso u₂) a₃)
  change IsIso (F.map ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app X ≫
    Plus.ι.map (u₁ ≫ u₂ ≫ u₃)))
  erw [F.map_comp ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app X)
    (Plus.ι.map (u₁ ≫ u₂ ≫ u₃))]
  exact IsIso.comp_isIso' (Functor.map_isIso _ _) a

end

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
