module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Levels
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-! # From normalized Adams cochains to the alternating PD nerve

The dual Dold–Kan projector identifies normalized cochains with a homotopy
retract. This remains a homotopy equivalence after extension of scalars.
The degreewise comparison on the alternating complexes is an isomorphism.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve

open CategoryTheory AlgebraicTopology
open scoped Simplicial TensorProduct
universe u v
variable {A : Type u} [CommRing A]

-- The dual Dold–Kan projector used in Foundations.ChartSite.NaturalComparison.
section Normalization
open Foundations.ChartSite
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
    project X n x ∈ cosimplicialNormSubmodule X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (mem_cosimplicialNormSubmodule_succ X n _).mpr
    intro i
    have e : project X (n+1) ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom e x

private theorem project_fixed (n : ℕ) (x : cosimplicialNormSubmodule X n) :
    project X n x.val = x.val := by
  let a : ModuleCat.of A (cosimplicialNormSubmodule X n) ⟶ X.obj ⦋n⦌ :=
    ModuleCat.ofHom (cosimplicialNormSubmodule X n).subtype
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
  dsimp only [HomologicalComplex.asFunctor, Foundations.ChartSite.normalizedCochains]
  rw [CochainComplex.of_d]
  have e : cosimplicialCofaceSum (M.obj c) n =
      (AlternatingCofaceMapComplex.objD (M.obj c) n).hom := by
    simp only [cosimplicialCofaceSum, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
      ModuleCat.hom_zsmul, CosimplicialObject.δ]
  exact DFunLike.congr_fun e x.val

private def inc : N ⟶ (Alt).obj (M.obj c) :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (cosimplicialNormSubmodule (M.obj c) n).subtype)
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

end Normalization

section Alternating

private theorem alt_iso {S : Type u} [CommRing S]
    {C : Type*} [Category* C] [Preadditive C]
    (U : ModuleCat.{u} A ⥤ C) (T : ModuleCat.{u} S ⥤ C) [U.Additive] [T.Additive]
    (X : CosimplicialObject (ModuleCat.{u} A)) (Y : CosimplicialObject (ModuleCat.{u} S))
    (e : ∀ a, U.obj (X.obj a) ≅ T.obj (Y.obj a))
    (he : ∀ {a b} (θ : a ⟶ b), U.map (X.map θ) ≫ (e b).hom = (e a).hom ≫ T.map (Y.map θ))
    (i j : ℕ) (h : (ComplexShape.up ℕ).Rel i j) :
    (e ⦋i⦌).hom ≫ T.map (((alternatingCofaceMapComplex _).obj Y).d i j) =
      U.map (((alternatingCofaceMapComplex _).obj X).d i j) ≫ (e ⦋j⦌).hom := by
  obtain rfl : i+1 = j := h
  simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlternatingCofaceMapComplex.objD, CosimplicialObject.δ, Functor.map_sum, Functor.map_zsmul,
    Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp, he]

end Alternating

variable {G : ADIV.AllOrders.Prism A}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
local notation "B" => A ⧸ G.I
local notation "q" => Ideal.Quotient.mk G.I
local notation "F" => Presentation.completedAlgebras N k
local notation "D" => diagram G
local notation "E" => extendCochains q
private def upComplex (R : Type u) [CommRing R] :=
  (ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex (ComplexShape.up ℕ)

attribute [local instance] extendScalars_additive

/-- The PD cochains with their full alternating coface differential. -/
@[expose] def cochains (G : ADIV.AllOrders.Prism A) :=
  diagram G ⋙ algebraCochains ⋙
    (ModuleCat.uliftFunctor.{u+1,u} (A ⧸ G.I)).mapHomologicalComplex (ComplexShape.up ℕ)

/-- The normalized cochains after ordinary reduction. -/
@[expose] def reduced :=
  (presentationCochains N k).asFunctor ⋙
    (ModuleCat.uliftFunctor.{u+1,u} A).mapHomologicalComplex (ComplexShape.up ℕ) ⋙ E

private def altIso (hc : G.IsICrystalline) (V : Presentation B) :
    (E).obj ((upComplex A).obj (algebraCochains.obj ((F).obj V))) ≅ (cochains G).obj V := by
  let L := ModuleCat.uliftFunctor.{u+1,u} A ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I)
  let T := ModuleCat.uliftFunctor.{u+1,u} B
  let X := cosimplicialModule.obj ((F).obj V)
  let Y := cosimplicialModule.obj ((diagram G).obj V)
  have h {a b} (θ : a ⟶ b) :
      L.map (X.map θ) ≫ (levelIso N k hc V b).hom =
        (levelIso N k hc V a).hom ≫ T.map (Y.map θ) := by
    apply ModuleCat.ExtendScalars.hom_ext (f := q)
    intro x
    exact (levelIso_one N k hc V b ((((F).obj V).map θ).hom x.down)).trans
      ((congrArg ULift.up (specialize_simplex N k V θ x.down)).trans
        (congrArg (T.map (Y.map θ)).hom (levelIso_one N k hc V a x.down).symm))
  exact HomologicalComplex.Hom.isoOfComponents (fun n => levelIso N k hc V ⦋n⦌)
    (alt_iso L T X Y (levelIso N k hc V) h)

/-- The comparison as a map of ordinary cochain complexes. -/
def comparison (hc : G.IsICrystalline) (V : Presentation B) :
    (reduced N k).obj V ⟶ (cochains G).obj V :=
  (E).map ((upComplex A).map (inc ((F) ⋙ cosimplicialModule) V)) ≫ (altIso N k hc V).hom

/-- The normalization inclusion remains a homotopy equivalence after base change. -/
theorem comparison_quasiIso (hc : G.IsICrystalline) (V : Presentation B) :
    QuasiIso (comparison N k hc V) := by
  let i := (ModuleCat.uliftFunctor.{u+1,u} A).mapHomotopyEquiv
    (normEquiv ((F) ⋙ cosimplicialModule) V)
  let t := (ModuleCat.extendScalars.{u,u,u+1} q).mapHomotopyEquiv i
  exact quasiIso_comp t.hom (altIso N k hc V).hom (hφ := t.quasiIso_hom)
    (hφ' := quasiIso_of_isIso (altIso N k hc V).hom)

/-- The comparison on cochains before taking cohomology. -/
theorem comparison_one (hc : G.IsICrystalline) (V : Presentation B) (n : ℕ)
    (x : ((presentationCochains N k).asFunctor.obj V).X n) :
    (comparison N k hc V).f n (extendOne q
      ((ModuleCat.uliftFunctor.{u+1,u} A).obj (((presentationCochains N k).asFunctor.obj V).X n))
      (ULift.up x)) = ULift.up (specialize N k V ⦋n⦌ x.val) :=
  levelIso_one N k hc V ⦋n⦌ x.val


/-- Compatibility of specialization with the full presentation category. -/
theorem comparison_natural (hc : G.IsICrystalline) {V W : Presentation B} (g : V ⟶ W) :
    (reduced N k).map g ≫ comparison N k hc W =
      comparison N k hc V ≫ (cochains G).map g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.ExtendScalars.hom_ext (f := q)
  intro x
  exact (comparison_one N k hc W n
    ((((presentationCochains N k).asFunctor.map g).f n).hom x.down)).trans
    ((congrArg ULift.up (specialize_labels N k g ⦋n⦌ x.down.val)).trans
      (congrArg (((cochains G).map g).f n).hom (comparison_one N k hc V n x.down).symm))

end Masullo.PartII.Chapter2.FactorialNerve
