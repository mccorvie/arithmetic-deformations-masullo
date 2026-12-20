module

public import Masullo.PartII.Chapter2.Globalisation.ChartReduction
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence

/-! # Normalization and extension of scalars

Use the dual Dold–Kan projector of Foundations.ChartSite.NaturalComparison.
Its homotopy equivalence survives any additive change of coefficients.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Basis
open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
universe u v
variable {A : Type u} [CommRing A]
open Foundations.ChartSite

private def mapAlt {V W : Type*} [Category* V] [Category* W] [Preadditive V] [Preadditive W]
    (F : V ⥤ W) [F.Additive] (L : SimplexCategory ⥤ V) :
    (F.mapHomologicalComplex (.up ℕ)).obj ((alternatingCofaceMapComplex V).obj L) ≅
      (alternatingCofaceMapComplex W).obj (L ⋙ F) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j h
    obtain rfl : i+1 = j := h
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    change ((alternatingCofaceMapComplex W).obj (L ⋙ F)).d _ _ =
      F.map (((alternatingCofaceMapComplex V).obj L).d _ _)
    refine (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD (L ⋙ F)) i).trans ?_
    refine Eq.trans ?_ (congrArg F.map (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD L) i)).symm
    simp only [AlternatingCofaceMapComplex.objD, F.map_sum, F.map_zsmul]
    rfl)

section
open CategoryTheory Limits SimplexCategory AlgebraicTopology DoldKan Opposite
open scoped Simplicial
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
variable (X : CosimplicialObject (ModuleCat.{u} A))
private def project (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem project_d (n : ℕ) :
    project X n ≫ AlternatingCofaceMapComplex.objD X n =
      AlternatingCofaceMapComplex.objD X n ≫ project X (n+1) := by
  have hp := (PInfty (X := X.op)).comm (n+1) n
  rw [AlternatingFaceMapComplex.obj_d_eq] at hp
  rw [AlternatingCofaceMapComplex.d_eq_unop_d]
  exact congrArg Quiver.Hom.unop hp.symm

private theorem project_mem (n : ℕ) (x : X.obj ⦋n⦌) :
    project X n x ∈ Foundations.ChartSite.cosimplicialNormSubmodule X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (mem_cosimplicialNormSubmodule_succ X n _).mpr
    intro i
    have e : project X (n+1) ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom e x

private theorem project_fixed (n : ℕ) (x : Foundations.ChartSite.cosimplicialNormSubmodule X n) :
    project X n x.val = x.val := by
  let a : ModuleCat.of A (Foundations.ChartSite.cosimplicialNormSubmodule X n) ⟶ X.obj ⦋n⦌ :=
    ModuleCat.ofHom (Foundations.ChartSite.cosimplicialNormSubmodule X n).subtype
  have hv : DegeneraciesVanish (X := X.op) (n := n) a.op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).2
      intro i
      have hz : a ≫ X.σ i = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun y => (mem_cosimplicialNormSubmodule_succ X n y.val).mp y.property i)
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp hv
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  have ee : a ≫ project X n = a := congrArg Quiver.Hom.unop he
  exact ConcreteCategory.congr_hom ee x

private theorem alt_d (n : ℕ) :
    ((Alt).obj X).d n (n+1) = AlternatingCofaceMapComplex.objD X n :=
  CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n

private def unopIso : (Alt).obj X ≅ ((alternatingFaceMapComplex _).obj X.op).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i+1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change (((alternatingFaceMapComplex _).obj X.op).d (i+1) i).unop =
      (AlternatingCofaceMapComplex.obj X).d i (i+1)
    refine (congrArg Quiver.Hom.unop (AlternatingFaceMapComplex.obj_d_eq X.op i)).trans ?_
    exact (AlternatingCofaceMapComplex.d_eq_unop_d X i).symm.trans
      (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i).symm)

variable {C : Type v} [Category.{u} C] (M : C ⥤ CosimplicialObject (ModuleCat.{u} A)) (c : C)

local notation "N" => Functor.obj (HomologicalComplex.asFunctor (Foundations.ChartSite.normalizedCochains M)) c

private theorem norm_d (n : ℕ) (x : (N).X n) :
    (((N).d n (n+1)) x).val = AlternatingCofaceMapComplex.objD (M.obj c) n x.val := by
  dsimp only [HomologicalComplex.asFunctor, Foundations.ChartSite.normalizedCochains, CochainComplex.of]
  rw [CochainComplex.of_d]
  have e : Foundations.ChartSite.cosimplicialCofaceSum (M.obj c) n =
      (AlternatingCofaceMapComplex.objD (M.obj c) n).hom := by
    simp only [Foundations.ChartSite.cosimplicialCofaceSum, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
      ModuleCat.hom_zsmul, CosimplicialObject.δ]
  exact DFunLike.congr_fun e x.val

private def inc : N ⟶ (Alt).obj (M.obj c) :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (Foundations.ChartSite.cosimplicialNormSubmodule (M.obj c) n).subtype)
    fun n => by
      rw [alt_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => norm_d M c n x)

private def retractNorm : (Alt).obj (M.obj c) ⟶ N :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom
    ((project (M.obj c) n).hom.codRestrict _ (project_mem (M.obj c) n))) fun n => by
      rw [alt_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
      exact (ConcreteCategory.congr_hom (project_d (M.obj c) n).symm x).trans
        (norm_d M c n ⟨_, project_mem (M.obj c) n x⟩).symm

private def normEquiv : HomotopyEquiv (N) ((Alt).obj (M.obj c)) where
  hom := inc M c
  inv := retractNorm M c
  homotopyHomInvId := Homotopy.ofEq (by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (project_fixed (M.obj c) n x)))
  homotopyInvHomId := by
    let e := unopIso (M.obj c)
    let H := (((homotopyPInftyToId (M.obj c).op).unop).compLeft e.hom).compRight e.inv
    refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
    · ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    · ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private def inclusion :
    normalizedCochains M ⟶ (alternatingCofaceMapComplex _).obj M.flip :=
  CochainComplex.ofHom (fun n =>
    { app := fun x => (inc M x).f n
      naturality := fun {_ _} _ => rfl }) fun n => by
      apply NatTrans.ext
      funext x
      let V := (evaluation _ (ModuleCat.{u} A)).obj x
      have h := ((inc M x) ≫ (mapAlt V M.flip).inv).comm n (n+1)
      exact h.symm

private theorem normalizedQuasi {B : Type u} [CommRing B] (E : ModuleCat.{u} A ⥤ ModuleCat.{u} B)
    [E.Additive] :
    let H := (Functor.whiskeringRight C _ _).obj E
    QuasiIso ((H.mapHomologicalComplex (.up ℕ)).map (inclusion M)) := by
  intro H
  apply (quasiIso_iff_evaluation _).mpr
  intro x
  let V := (evaluation _ (ModuleCat.{u} A)).obj x
  let q := (mapAlt V M.flip).symm
  let g := (E.mapHomotopyEquiv (normEquiv M x)).hom
  have : QuasiIso g := (E.mapHomotopyEquiv (normEquiv M x)).quasiIso_hom
  let h := (E.mapHomologicalComplex (.up ℕ)).map q.hom
  have : IsIso h := inferInstanceAs (IsIso ((E.mapHomologicalComplex (.up ℕ)).map q.hom))
  have : QuasiIso (g ≫ h) := quasiIso_comp _ _
  have he : (((evaluation _ _).obj x).mapHomologicalComplex (.up ℕ)).map
      ((H.mapHomologicalComplex (.up ℕ)).map (inclusion M)) = g ≫ h := by
    ext n : 1
    exact (Category.comp_id _).symm.trans (congrArg (g.f n ≫ ·) (E.map_id _).symm)
  rwa [he]
end

open AlgebraicGeometry
variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
    (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Inclusion into alternating cochains is still a quasi-isomorphism after
ordinary reduction, followed by the comparison with the PD envelopes. -/
public theorem normalizedReduction (hc : G.IsICrystalline) :
    let H := (Functor.whiskeringRight (Chart f) _ _).obj
      (ModuleCat.extendScalars (Ideal.Quotient.mk G.I))
    let Y := (alternatingCofaceMapComplex _).obj (Functor.curry.obj (pdDiagram f N k hc)).flip
    ∃ t : (H.mapHomologicalComplex (.up ℕ)).obj (normalizedCochains (completedLevels f N k)) ⟶ Y,
      QuasiIso t := by
  intro H Y
  have : (ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk G.I)).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{u} _).left_adjoint_additive
  let M := completedLevels f N k
  obtain ⟨e⟩ := pdDiagram_reduction f N k hc
  let i := (alternatingCofaceMapComplex _).mapIso
    (Functor.flipping.functor.mapIso (Functor.curry.mapIso e))
  let b := mapAlt H M.flip
  let j := b ≪≫ i
  have := normalizedQuasi M (ModuleCat.extendScalars (Ideal.Quotient.mk G.I))
  exact ⟨_, quasiIso_comp ((H.mapHomologicalComplex (.up ℕ)).map (inclusion M)) j.hom⟩

end Masullo.PartII.Chapter2.Basis
