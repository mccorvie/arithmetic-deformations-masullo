module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Strings
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Generators
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartsBase

/-!
# Enlarging the generators on the ordinary fibre

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (proof). Over a fixed affine étale object, adding
elements to the generating set induces a quasi-isomorphism of alternating cochains after the
ordinary quotient of the factorial rings modulo `(b, p)`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicGeometry
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
open PrimewiseComparisonUncompleted
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

universe u v

section Normalization
variable {A : Type u} [CommRing A]

open Masullo.Foundations.ChartSite (cosimplicialNormSubmodule mem_cosimplicialNormSubmodule_succ
  cosimplicialCofaceSum)
open SimplexCategory DoldKan Opposite
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
variable (X : CosimplicialObject (ModuleCat.{u} A))
-- The projector and the natural inclusion are private in `ModeledChainExact_Generators`.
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

local notation "N" => Functor.obj (HomologicalComplex.asFunctor (Masullo.Foundations.ChartSite.normalizedCochains M)) c

private theorem norm_d (n : ℕ) (x : (N).X n) :
    (((N).d n (n+1)) x).val = AlternatingCofaceMapComplex.objD (M.obj c) n x.val := by
  dsimp only [HomologicalComplex.asFunctor, Masullo.Foundations.ChartSite.normalizedCochains, CochainComplex.of]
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

private theorem inc_quasi : QuasiIso (inc M c) := (normEquiv M c).quasiIso_hom

private theorem paste {B : Type*} [Category* B] {S T U V W Z : B}
    {a : S ⟶ T} {b : U ⟶ V} {c : W ⟶ Z} {i : S ⟶ U} {j : T ⟶ V} {k : U ⟶ W} {l : V ⟶ Z}
    (h : a ≫ j = i ≫ b) (h' : b ≫ l = k ≫ c) : a ≫ j ≫ l = (i ≫ k) ≫ c := by
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

local notation "E" => ComplexShape.embeddingUpNat

/-- The canonical inclusion after extension by zero, natural in the chart. -/
private def normToAlt :
    ((normalizedCochains M).extend E).asFunctor ⟶
      M ⋙ (Alt) ⋙ ComplexShape.embeddingUpNat.extendFunctor _ := by
  let K := Masullo.Foundations.ChartSite.normalizedCochains M
  let e (d : C) := HomologicalComplex.mapHomologicalComplexExtendIso
    ((evaluation _ (ModuleCat.{u} A)).obj d) K E
  refine { app := fun c => (e c).inv ≫ HomologicalComplex.extendMap (inc M c) E
           naturality := ?_ }
  intro c c' g
  have he : (K.extend E).asFunctor.map g ≫ (e c').inv =
      (e c).inv ≫ HomologicalComplex.extendMap (K.asFunctor.map g) E :=
    HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality_functor
      _ K ((evaluation _ (ModuleCat.{u} A)).map g) E
  have hn : K.asFunctor.map g ≫ inc M c' = inc M c ≫ (Alt).map (M.map g) := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have hb : HomologicalComplex.extendMap (K.asFunctor.map g) E ≫
      HomologicalComplex.extendMap (inc M c') E =
      HomologicalComplex.extendMap (inc M c) E ≫
        HomologicalComplex.extendMap ((Alt).map (M.map g)) E :=
    (HomologicalComplex.extendMap_comp _ _ E).symm.trans
      ((congrArg (fun f => HomologicalComplex.extendMap f E) hn).trans
        (HomologicalComplex.extendMap_comp _ _ E))
  exact paste he hb

private theorem normToAlt_quasi : QuasiIso ((normToAlt M).app c) := by
  let K := Masullo.Foundations.ChartSite.normalizedCochains M
  let e := HomologicalComplex.mapHomologicalComplexExtendIso
    ((evaluation _ (ModuleCat.{u} A)).obj c) K E
  exact (quasiIso_iff_comp_left e.inv (HomologicalComplex.extendMap (inc M c) E)).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (inc_quasi M c))

end Normalization

section Cones
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (p : Nat.Primes)

open CochainComplex in
/-- A map which is an isomorphism on the derived residue is a quasi-isomorphism on ordinary
fibres, if its terms are regular. The index category only supplies a universe. -/
private theorem fibre_of_reduction (D : Type (u+1)) [Category.{u} D] (c : D)
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} (g : K ⟶ L)
    (hK : ∀ i, JointRegular (generator N) (p.val : A) (K.X i))
    (hL : ∀ i, JointRegular (generator N) (p.val : A) (L.X i))
    (h : IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map g))) :
    haveI := fibre_additive.{u,u} (generator N) (p.val : A)
    QuasiIso (((fibre (generator N) (p.val : A)).mapHomologicalComplex (.up ℤ)).map g) := by
  let s := generator N
  let const := (Functor.const D (C := ModuleCat.{u} A)).mapHomologicalComplex (.up ℤ)
  let E := (evaluation D (ModuleCat.{u} A)).obj c
  let T := E.mapHomologicalComplex (.up ℤ)
  have hq := (Residue.evaluation_test N p s (generator_spec N).1 (generator_spec N).2
    (const.map g)).mpr fun _ => h
  let W := mappingCone (const.map g)
  let B := mappingCone ((p.val : A) • 𝟙 W)
  have hT (a : A) (Z : CochainComplex (D ⥤ ModuleCat.{u} A) ℤ) :
      T.map (a • 𝟙 Z) = a • 𝟙 (T.obj Z) := by
    ext n x
    rfl
  have hB : QuasiIso (s • 𝟙 (T.obj B)) := by
    rw [← hT]
    exact (HomologicalComplex.quasiIso_iff_evaluation _).mp hq c
  let e : T.obj W ≅ mappingCone g := mappingCone.mapHomologicalComplexIso (const.map g) E
  let e' : T.obj B ≅ mappingCone ((p.val : A) • 𝟙 (T.obj W)) :=
    mappingCone.mapHomologicalComplexIso _ E ≪≫ eqToIso
      (congrArg (fun t : T.obj W ⟶ T.obj W => mappingCone t) (hT _ W))
  exact fibre_of_cones s (p.val : A) g hK hL e e' hB

end Cones

section Charts
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N) [Smooth f]

local notation "L" => Masullo.PartII.Chapter2.Chart f × SimplexCategory
local notation "b" => UncompletedSiteCompletion.generator N

include J in
/-- The factorial limits are regular for the pair `(b, p)`. -/
theorem orig_regular (i : L) : JointRegular b (p.val : A) ((origDiagram f N k).obj i) :=
  (jointMap_residue f N k p J (markedCharts f N k p J) i).source

include J in
/-- The same regularity before lifting the universe. -/
theorem levels_regular (c : Masullo.PartII.Chapter2.Chart f) (a : SimplexCategory) :
    JointRegular b (p.val : A) (((completedLevels f N k).obj c).obj a) := by
  have h := orig_regular f N k p J (c, a)
  refine ⟨h.first.imp_right fun hr x y e => ?_, fun y z e => ?_⟩
  · exact congrArg ULift.down (hr (congrArg ULift.up e))
  · obtain ⟨w, hw⟩ := h.second (ULift.up y) (ULift.up z) (congrArg ULift.up e)
    exact ⟨w.down, congrArg ULift.down hw⟩

private theorem extend_regular {K : CochainComplex (ModuleCat.{u} A) ℕ} {s t : A}
    (h : ∀ n, JointRegular s t (K.X n)) (j : ℤ) :
    JointRegular s t ((K.extend ComplexShape.embeddingUpNat).X j) := by
  by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
  · obtain ⟨n, hn⟩ := hj
    let e := (K.extendXIso _ hn).toLinearEquiv
    refine ⟨(h n).first.imp_right (e.isSMulRegular_congr s).mpr, fun y z hy => ?_⟩
    obtain ⟨w, hw⟩ := (h n).second (e y) (e z) (by rw [← map_smul, hy, map_smul])
    exact ⟨e.symm w, e.injective (by rw [map_smul, e.apply_symm_apply, hw])⟩
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ComplexShape.embeddingUpNat j (fun n hn => hj ⟨n, hn⟩))
    exact ⟨Or.inr fun _ _ _ => Subsingleton.elim .., fun _ _ _ => ⟨0, Subsingleton.elim ..⟩⟩

include J in
/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (proof). Enlarging the generating set over a
fixed affine étale object is a quasi-isomorphism on the ordinary fibres of the alternating
cochains of the factorial limits. -/
theorem enlargement_fibre (U : X.AffineEtale) {V V' : GeneratingSet f U} (g : V ⟶ V') :
    QuasiIso ((alternatingCofaceMapComplex _).map (Functor.whiskerRight
      ((completedLevels f N k).map ((GeneratingSet.toChart U).map g)) (fibre b (p.val : A)))) := by
  let M := completedLevels f N k
  let m := (GeneratingSet.toChart (f := f) U).map g
  let T := DerivedCategory.Q ⋙ Residue.reduction G p
  let j := normToAlt M
  have hi (c) : IsIso (T.map (j.app c)) := by
    have := normToAlt_quasi M c
    exact (Residue.reduction G p).map_isIso (DerivedCategory.Q.map (j.app c))
  have hg : IsIso (T.map (((normalizedCochains M).extend
      ComplexShape.embeddingUpNat).asFunctor.map m)) :=
    Fractions.DividedPower.generators f N k U p g
  let a := HomologicalComplex.extendMap ((alternatingCofaceMapComplex _).map (M.map m))
    ComplexShape.embeddingUpNat
  have ha : IsIso (T.map a) := by
    have hc := (T.map_comp _ _).symm.trans ((congrArg T.map (j.naturality m)).trans
      (T.map_comp _ _))
    have h₁ := hi ((GeneratingSet.toChart U).obj V)
    have h₂ := hi ((GeneratingSet.toChart U).obj V')
    refine (isIso_comp_left_iff (T.map (j.app _)) (T.map a)).mp ?_
    exact hc ▸ IsIso.comp_isIso' hg h₂
  have := fibre_additive.{u,u} b (p.val : A)
  have hq := fibre_of_reduction N p (Masullo.PartII.Chapter2.Chart f)
    ((GeneratingSet.toChart U).obj V) a
    (extend_regular fun n => levels_regular f N k p J _ ⦋n⦌)
    (extend_regular fun n => levels_regular f N k p J _ ⦋n⦌) ha
  exact (alternating_map_iff (fibre b (p.val : A)) _).mpr
    ((HomologicalComplex.quasiIso_mapHomologicalComplex_map_extendMap_iff _ _ _).mp hq)

end Charts

end Masullo.ADIV.CompletedSiteAlgebras
