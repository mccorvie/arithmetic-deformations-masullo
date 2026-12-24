module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Cover
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Rows_Imports

/-!
# Čech rows of an injective sheaf

Apply the exact contravariant Hom functor to the augmented free abelian
sheaf complex, and identify the resulting differential by lifted Yoneda.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech.Cover

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology HomologicalComplex
open scoped Simplicial
open Stacks.Cohomology.FreeYonedaUnivLE

section

private theorem hom_quasiIso {C : Type 2} [Category.{1} C] [Abelian C]
    {K L : ChainComplex C ℕ} (a : K ⟶ L) (ha : QuasiIso a) (F : C) [Injective F] :
    QuasiIso (((preadditiveYoneda.obj F).mapHomologicalComplex _).map
      ((opFunctor _ _).map a.op)) := by
  have : (preadditiveYoneda.obj F).PreservesEpimorphisms :=
    (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj F).1 inferInstance
  have : (preadditiveYoneda.obj F).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  have := (quasiIso_opFunctor_map_iff a).2 ha
  infer_instance

private def supportedIso {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℕ} (e : K.X 0 ≅ L.X 0)
    (hK : ∀ i, i ≠ 0 → IsZero (K.X i)) (hL : ∀ i, i ≠ 0 → IsZero (L.X i)) :
    K ≅ L :=
  Hom.isoOfComponents (fun i => match i with
    | 0 => e
    | i+1 => (hK _ (Nat.succ_ne_zero i)).iso (hL _ (Nat.succ_ne_zero i)))
    (fun i j hij => (hL j (by change i + 1 = j at hij; omega)).eq_of_tgt _ _)

private theorem sum_apply {X Y : AddCommGrpCat.{1}} {ι : Type} [Fintype ι]
    (f : ι → (X ⟶ Y)) (x : X) :
    (∑ i, f i).hom x = ∑ i, (f i).hom x := by
  let e : (X ⟶ Y) →+ Y :=
    { toFun := fun g => g.hom x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum e _ _

end

variable {D : Type 1} [Category.{0} D] {J : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{1}] {U : SimplexCategory ⥤ Dᵒᵖ}
  {V T : D} {f : V ⟶ T} (P : Cover J U f) (F : Sheaf J AddCommGrpCat.{1})

local notation "H" => (Functor.mapHomologicalComplex (preadditiveYoneda.obj F) (ComplexShape.up ℕ))
local notation "K" => (Functor.obj (alternatingFaceMapComplex _) P.free.left)
local notation "L" => (Functor.obj (ChainComplex.single₀ _) P.free.right)
local notation "R" => (Functor.obj (alternatingCofaceMapComplex _) (U ⋙ F.obj))

private def rowIso : (H).obj (K).op ≅ R :=
  Hom.isoOfComponents (fun n => (sectionsAddEquiv.{1} (U.obj ⦋n⦌).unop F).toAddCommGrpIso)
    (by
      rintro n m (rfl : n + 1 = m)
      ext x
      symm
      change sectionsAddEquiv.{1} _ F (((K).d _ _) ≫ x) =
        ((AlternatingCofaceMapComplex.obj (U ⋙ F.obj)).d n (n+1)).hom
          (sectionsAddEquiv.{1} _ F x)
      dsimp only [AlternatingCofaceMapComplex.obj]
      erw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD,
        Preadditive.sum_comp, map_sum, CochainComplex.of_d, AlternatingCofaceMapComplex.objD,
        sum_apply]
      refine Finset.sum_congr rfl ?_
      intro i _
      erw [Preadditive.zsmul_comp, map_zsmul]
      exact congrArg ((-1 : ℤ) ^ i.val • ·)
        (sectionsEquiv_naturality_left.{1} (U.map (SimplexCategory.δ i)).unop F x))

private theorem source_zero (n : ℕ) (hn : n ≠ 0) : IsZero (((H).obj (L).op).X n) :=
  (preadditiveYoneda.obj F).map_isZero
    (isZero_single_obj_X (.down ℕ) 0 P.free.right n hn).op

/-- Paper: BMS §9. Restriction from the terminal object into the Čech
row is a quasi-isomorphism for an injective abelian sheaf. -/
theorem row_quasiIso [Injective F] {S : CochainComplex AddCommGrpCat.{1} ℕ}
    (g : S ⟶ R) (hS : ∀ n, n ≠ 0 → IsZero (S.X n))
    (e : F.obj.obj (op T) ≅ S.X 0)
    (hg : e.hom ≫ g.f 0 = F.obj.map (P.top.from (U.obj ⦋0⦌).unop).op) :
    QuasiIso g := by
  let a := AlternatingFaceMapComplex.ε.app P.free
  let b := (H).map ((opFunctor _ _).map a.op)
  let i : (H).obj (L).op ≅ S := supportedIso
    ((sectionsAddEquiv.{1} T F).toAddCommGrpIso ≪≫ e) (P.source_zero F) hS
  refine (quasiIso_iff_of_arrow_mk_iso b g (Arrow.isoMk i (P.rowIso F) ?_)).mp
    (hom_quasiIso a P.augmentation_quasiIso F)
  ext n : 1
  by_cases hn : n = 0
  · subst n
    symm
    change b.f 0 ≫ (P.rowIso F).hom.f 0 =
      ((sectionsAddEquiv.{1} T F).toAddCommGrpIso.hom ≫ e.hom) ≫ g.f 0
    rw [Category.assoc, hg]
    ext x
    change sectionsEquiv.{1} _ F (a.f 0 ≫ x) = _
    dsimp only [a]
    rw [AlternatingFaceMapComplex.ε_app_f_zero]
    exact sectionsEquiv_naturality_left.{1} (P.top.from _) F x
  · exact (P.source_zero F n hn).eq_of_src _ _

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech.Cover
