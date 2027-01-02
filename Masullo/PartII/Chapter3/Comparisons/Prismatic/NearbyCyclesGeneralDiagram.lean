module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralAugment
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Sections
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_AffineUnit

/-!
# Restriction of complexes to an augmented cosimplicial diagram
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Total

open CategoryTheory Category Limits HomologicalComplex CochainComplex
open Simplicial AlgebraicTopology NearbyRoof NearbyLaurent
open ComplexShape (embeddingUpNat)

universe u

variable {C : Type*} [Category* C] {B : Type*} [Category* B] [Abelian B]
variable {v : C} {S : SimplexCategory ⥤ C} (s : (Functor.const _).obj v ⟶ S)
local notation "Z" => ComplexShape.up ℤ
local notation "N" => ComplexShape.up ℕ

/-- The alternating complex on the prescribed diagram, extended by zero. -/
@[expose] def diagram (S : SimplexCategory ⥤ C) (B : Type*) [Category* B] [Abelian B] :
    (C ⥤ B) ⥤ CochainComplex B ℤ :=
  (Functor.whiskeringLeft _ _ _).obj S ⋙ alternatingCofaceMapComplex B ⋙
    embeddingUpNat.extendFunctor B

instance diagram_additive : (diagram S B).Additive :=
  inferInstanceAs ((Functor.whiskeringLeft SimplexCategory C B).obj S ⋙ alternatingCofaceMapComplex B ⋙
      embeddingUpNat.extendFunctor B).Additive

theorem section_closed (U : C ⥤ B) :
    U.map (s.app ⦋0⦌) ≫ ((alternatingCofaceMapComplex B).obj (S ⋙ U)).d 0 1 = 0 := by
  have h (i : Fin 2) : s.app ⦋0⦌ ≫ S.map (SimplexCategory.δ i) = s.app ⦋1⦌ :=
    (s.naturality (SimplexCategory.δ i)).symm.trans (id_comp _)
  exact coface_cocycle (S ⋙ U) _
    ((U.map_comp _ _).symm.trans ((congrArg U.map ((h 0).trans (h 1).symm)).trans (U.map_comp _ _)))

/-- Augmentation by the actual map of the presheaf at the zero simplex. -/
@[expose] def sectionMap (B : Type*) [Category* B] [Abelian B] :
    (evaluation C B).obj v ⋙ single B Z 0 ⟶ diagram S B where
  app U := zeroSection _ _ (section_closed s U)
  naturality U V f := by
    let b := f.app v ≫ V.map (s.app ⦋0⦌)
    have hb : b ≫ ((alternatingCofaceMapComplex B).obj (S ⋙ V)).d 0 1 = 0 := by
      exact (assoc _ _ _).trans ((congrArg (f.app v ≫ ·) (section_closed s V)).trans Limits.comp_zero)
    have p := zeroSection_precomp (K := (alternatingCofaceMapComplex B).obj (S ⋙ V))
      (f.app v) _ (section_closed s V) b rfl hb
    have q := zeroSection_comp (K := (alternatingCofaceMapComplex B).obj (S ⋙ U))
      _ (section_closed s U)
      ((alternatingCofaceMapComplex B).map (Functor.whiskerLeft S f)) b (f.naturality _) hb
    exact p.trans q.symm

variable [HasCoproducts.{0} B]

/-- Descent on a single augmented diagram, including the cochain
differentials and the specified augmentation. -/
@[expose] def recovers (K : CochainComplex (C ⥤ B) ℤ) : Prop :=
  QuasiIso ((transform (sectionMap s B)).app K)

theorem recovers_of_rows (K : CochainComplex (C ⥤ B) ℕ)
    (h : ∀ i, QuasiIso ((sectionMap s B).app (K.X i))) :
    recovers s (K.extend embeddingUpNat) := by
  have hn (U : C ⥤ B) (i : ℤ) (hi : i < 0) : IsZero (((diagram S B).obj U).X i) :=
    ((alternatingCofaceMapComplex B).obj (S ⋙ U)).isZero_extend_X embeddingUpNat i
      (fun n => by change (n : ℤ) ≠ i; omega)
  let F := (evaluation C B).obj v ⋙ single B Z 0
  have hs (U : C ⥤ B) (i : ℤ) (hi : i < 0) : IsZero ((F.obj U).X i) :=
    isZero_single_obj_X _ _ _ _ (ne_of_lt hi)
  have hc : QuasiIso (totalChange (sectionMap s B) K) :=
    NearbyTotal.quasiIso_totalize_rows _ (fun n => hs (K.X n)) (fun n => hn (K.X n)) h
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (rowsExtend F K) (rowsExtend (diagram S B) K)
      (rowsExtend_transform (sectionMap s B) K).symm)).mpr hc

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
