module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraCompleted_Reduction

/-!
# Commuting finite powers and the strings diagram

Paper: Complete I.3.2.1.4, p. 85. This is an isomorphism of diagrams of
cosimplicial commutative algebras prior to localization.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily.Completed

open CategoryTheory Limits Opposite
open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite.SiteMultiplication
open Masullo.Complete.EInfinity.PrincipalTower

local notation "Alg" => (CommAlgCat Habiro : Type 1)
local notation "Nerve" => SimplexCategory ⥤ Alg
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

variable {J : Type} [SmallCategory J]

variable (F : J ⥤ Nerve)
local notation "G" n:max => Functor.obj (family F) n
local notation "π" n:max => NatTrans.app (Cone.π (familyCone F)) n
local notation "P" n:max => barMap (π n)
local notation "R" n:max => NatTrans.app (Cone.π (reductions H (bar F))) n

private def changeAt (n : ℕᵒᵖ) (a : SimplexCategory) :
    quotient H n.unop ((bar F).obj a) ⟶ (bar (G n)).obj a :=
  CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ ((P n).app a).hom (by
    intro x hx
    apply (projection_zero F n a x).mpr
    rw [ideal, Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, Algebra.smul_def _ _⟩))

private theorem changeAt_proj (n : ℕᵒᵖ) (a : SimplexCategory) :
    project H n.unop ((bar F).obj a) ≫ changeAt F n a = (P n).app a :=
  CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

private theorem changeAt_iso (n : ℕᵒᵖ) (a : SimplexCategory) :
    IsIso (changeAt F n a) := by
  have : (forget Alg).ReflectsIsomorphisms :=
    inferInstanceAs (((commAlgCatEquivUnder (CommRingCat.of Habiro)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat).ReflectsIsomorphisms)
  have h (x) : (changeAt F n a).hom ((project H n.unop ((bar F).obj a)).hom x) =
      ((P n).app a).hom x := ConcreteCategory.congr_hom (changeAt_proj F n a) x
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(injective_iff_map_eq_zero (changeAt F n a).hom).mpr ?_, fun z => ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := project_surj H n.unop ((bar F).obj a) y
    rw [h, projection_zero, project_zero]
    exact id
  · obtain ⟨x, rfl⟩ := projection_surjective F n a z
    exact ⟨_, h x⟩

private def changeLevel (n : ℕᵒᵖ) :
    (tower H (bar F)).obj n ⟶ bar (G n) where
  app := changeAt F n
  naturality a b u := by
    apply project_ext H
    erw [← Category.assoc, ← Category.assoc _ (changeAt F n a), changeAt_proj]
    erw [project_change H (le_refl n.unop) ((bar F).map u), Category.assoc,
      changeAt_proj, (P n).naturality]
    rfl

private theorem changeLevel_proj (n : ℕᵒᵖ) :
    R n ≫ changeLevel F n = P n :=
  NatTrans.ext (funext (changeAt_proj F n))

private theorem precomp_reduction {n : ℕᵒᵖ} {Y : Nerve}
    {f g : (tower H (bar F)).obj n ⟶ Y} (e : R n ≫ f = R n ≫ g) :
    f = g :=
  NatTrans.ext (funext fun a => project_ext H (congr_app e a))

private theorem transition {m n : ℕᵒᵖ} (u : m ⟶ n) :
    (tower H (bar F)).map u ≫ changeLevel F n =
      changeLevel F m ≫ (strings J).map ((family F).map u) := by
  apply precomp_reduction F (n := m)
  have h : R m ≫ (tower H (bar F)).map u = R n := (reductions H (bar F)).w u
  have eq : P n = P m ≫ (strings J).map ((family F).map u) :=
    (congrArg (strings J).map ((familyCone F).w u).symm).trans ((strings J).map_comp _ _)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ changeLevel F n) h).trans ?_
  refine (changeLevel_proj F n).trans (eq.trans ?_)
  exact (congrArg (· ≫ (strings J).map ((family F).map u))
    (changeLevel_proj F m).symm).trans (Category.assoc _ _ _)

private def systemMap : tower H (bar F) ⟶ family F ⋙ strings J where
  app := changeLevel F
  naturality _ _ u := transition F u

private theorem systemMap_iso : IsIso (systemMap F) :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun n =>
    (NatTrans.isIso_iff_isIso_app (changeLevel F n)).mpr (changeAt_iso F n)

/-- Reduce before or after forming the bar. The identification is
specified by the reductions on the original diagram. -/
def comparison : tower H (bar F) ≅ family F ⋙ strings J :=
  @asIso _ _ _ _ _ (systemMap_iso F)

theorem compare_proj (n : ℕᵒᵖ) : R n ≫ (comparison F).hom.app n = P n :=
  changeLevel_proj F n

end Masullo.Complete.EInfinity.HabiroFamily.Completed
