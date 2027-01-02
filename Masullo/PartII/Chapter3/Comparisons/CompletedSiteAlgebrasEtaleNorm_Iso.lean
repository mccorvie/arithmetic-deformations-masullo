module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Derived
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Vertex
import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Strings
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso

/-!
# The comparison with cochains on strings is an isomorphism

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). For every diagram `F` of cosimplicial
modules on `C` the derived limit of the normalized cochains of `F` is computed by cochains on
strings in `C × Δ` (`stringComparison_isIso`). The normalized cochains at an object `c` are
quasi-isomorphic to all cochains, by the Dold–Kan projector. The comparison with cochains on strings
under `c` is a quasi-isomorphism by dimension shifting.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open StringCobar PrimewiseComparisonUncompleted
open DerivedCategory.Plus (Q)
open scoped Simplicial

universe u

section Normalization
variable {A : Type u} [CommRing A]

open Masullo.Foundations.ChartSite (cosimplicialNormSubmodule mem_cosimplicialNormSubmodule_succ
  cosimplicialCofaceSum)
open SimplexCategory DoldKan Opposite
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
variable (X : CosimplicialObject (ModuleCat.{u} A))
-- The projector and the inclusion are private in `CompletedSiteAlgebras_Enlargement`.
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
        ModuleCat.hom_ext (LinearMap.ext fun y =>
          (mem_cosimplicialNormSubmodule_succ X n y.val).mp y.property i)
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

variable {C : Type (u + 1)} [Category.{u} C] (M : C ⥤ CosimplicialObject (ModuleCat.{u} A)) (c : C)

local notation "N" =>
  Functor.obj (HomologicalComplex.asFunctor (Masullo.Foundations.ChartSite.normalizedCochains M)) c

private theorem norm_d (n : ℕ) (x : (N).X n) :
    (((N).d n (n+1)) x).val = AlternatingCofaceMapComplex.objD (M.obj c) n x.val := by
  dsimp only [HomologicalComplex.asFunctor, Masullo.Foundations.ChartSite.normalizedCochains,
    CochainComplex.of]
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

private def flatIso : (((evaluation C (ModuleCat.{u + 1} A)).obj c).mapHomologicalComplex
      (.up ℕ)).obj ((alternatingCofaceMapComplex _).obj (Functor.curry.obj (flatten M)).flip) ≅
    ((ModuleCat.uliftFunctor.{u + 1, u} A).mapHomologicalComplex (.up ℕ)).obj
      ((Alt).obj (M.obj c)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => Iso.refl ((ModuleCat.uliftFunctor.{u + 1, u} A).obj ((M.obj c).obj ⦋n⦌))) (by
      rintro n _ rfl
      refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
      exact ModuleCat.hom_ext (LinearMap.ext fun x => (flatten_d M n c x).symm))

/-- The normalized cochains are quasi-isomorphic to all cochains. -/
theorem normalizedInclusion_quasiIso : QuasiIso (normalizedInclusion M) := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun c => ?_
  have h : QuasiIso (((ModuleCat.uliftFunctor.{u + 1, u} A).mapHomologicalComplex (.up ℕ)).map
      (inc M c)) :=
    ((ModuleCat.uliftFunctor.{u + 1, u} A).mapHomotopyEquiv (normEquiv M c)).quasiIso_hom
  have e : (((evaluation C (ModuleCat.{u + 1} A)).obj c).mapHomologicalComplex (.up ℕ)).map
      (normalizedInclusion M) ≫ (flatIso M c).hom =
        ((ModuleCat.uliftFunctor.{u + 1, u} A).mapHomologicalComplex (.up ℕ)).map (inc M c) :=
    HomologicalComplex.hom_ext _ _ fun n => Category.comp_id _
  have h' : QuasiIso ((((evaluation C (ModuleCat.{u + 1} A)).obj c).mapHomologicalComplex
      (.up ℕ)).map (normalizedInclusion M) ≫ (flatIso M c).hom) := by
    rw [e]
    exact h
  exact (quasiIso_iff_comp_right _ (flatIso M c).hom).mp h'

end Normalization

section Under
variable {A : Type u} [CommRing A] {C : Type (u + 1)} [Category.{u} C]

section Exact
variable {G I K : C × SimplexCategory ⥤ ModuleCat.{u + 1} A} (i : G ⟶ I) (q : I ⟶ K)

/-- Pointwise short exact sequences of diagrams. -/
private structure PointExact : Prop where
  inj : ∀ x, Function.Injective (i.app x).hom
  surj : ∀ x, Function.Surjective (q.app x).hom
  zero : ∀ x y, (q.app x).hom ((i.app x).hom y) = 0
  exact : ∀ x y, (q.app x).hom y = 0 → ∃ z, (i.app x).hom z = y

private def flatAtMap (c : C) :
    (alternatingCofaceMapComplex _).obj ((Functor.curry.obj G).flip ⋙ (evaluation C _).obj c) ⟶
      (alternatingCofaceMapComplex _).obj ((Functor.curry.obj I).flip ⋙ (evaluation C _).obj c) :=
  (alternatingCofaceMapComplex _).map
    (Functor.whiskerRight (flipMap i) ((evaluation C (ModuleCat.{u + 1} A)).obj c))

private def underAtMap (c : C) :
    (alternatingCofaceMapComplex _).obj (underCosimp G ⋙ (evaluation C _).obj c) ⟶
      (alternatingCofaceMapComplex _).obj (underCosimp I ⋙ (evaluation C _).obj c) :=
  (alternatingCofaceMapComplex _).map
    (Functor.whiskerRight (underChange i) ((evaluation C (ModuleCat.{u + 1} A)).obj c))

private theorem comparison_square (c : C) :
    flatAtMap i c ≫ vertexComparison I c = vertexComparison G c ≫ underAtMap i c := by
  refine ((alternatingCofaceMapComplex _).map_comp _ _).symm.trans
    (Eq.trans ?_ ((alternatingCofaceMapComplex _).map_comp _ _))
  exact congrArg (fun t => (alternatingCofaceMapComplex _).map (Functor.whiskerRight t
    ((evaluation C (ModuleCat.{u + 1} A)).obj c))) (toUnder_natural i).symm

variable {i q}

private theorem flat_exact (h : PointExact i q) (c : C) :
    ExactPair (flatAtMap i c) (flatAtMap q c) where
  inj n := h.inj (c, ⦋n⦌)
  surj n := h.surj (c, ⦋n⦌)
  zero n := h.zero (c, ⦋n⦌)
  exact n := h.exact (c, ⦋n⦌)

private theorem under_exact (h : PointExact i q) (c : C) :
    ExactPair (underAtMap i c) (underAtMap q c) where
  inj n x y e := funext fun σ => funext fun g =>
    h.inj (σ.obj (Fin.last n)) (congrFun (congrFun e σ) g)
  surj n y := by
    choose x hx using fun (σ : Fin (n + 1) ⥤ C × SimplexCategory) (g : c ⟶ (σ.obj 0).1) =>
      h.surj (σ.obj (Fin.last n)) (y σ g)
    exact ⟨x, funext fun σ => funext fun g => hx σ g⟩
  zero n y := funext fun σ => funext fun g => h.zero (σ.obj (Fin.last n)) (y σ g)
  exact n y e := by
    choose x hx using fun (σ : Fin (n + 1) ⥤ C × SimplexCategory) (g : c ⟶ (σ.obj 0).1) =>
      h.exact (σ.obj (Fin.last n)) (y σ g) (congrFun (congrFun e σ) g)
    exact ⟨x, funext fun σ => funext fun g => hx σ g⟩

end Exact

variable (G : C × SimplexCategory ⥤ ModuleCat.{u + 1} A)

/-- The embedding of a diagram into a product of coinduced diagrams. -/
private def embed : G ⟶ coRep (S := C × SimplexCategory) (fun s => s) G.obj where
  app x := ModuleCat.ofHom (Y := (coRep (S := C × SimplexCategory) (fun s => s) G.obj).obj x)
    (LinearMap.pi fun _ => LinearMap.pi fun h => (G.map h).hom)
  naturality x y g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => coRep_ext fun s h => ?_)
    exact (ConcreteCategory.congr_hom (G.map_comp g h) a).symm

private theorem embed_injective (x : C × SimplexCategory) :
    Function.Injective ((embed G).app x).hom := by
  intro a b h
  have h' := congrFun (congrFun h x) (𝟙 x)
  exact (ConcreteCategory.congr_hom (G.map_id x) a).symm.trans
    (h'.trans (ConcreteCategory.congr_hom (G.map_id x) b))

private theorem embed_exact : PointExact (embed G) (cokernel.π (embed G)) where
  inj := embed_injective G
  surj x := (ModuleCat.epi_iff_surjective _).mp
    ((NatTrans.epi_iff_epi_app _).mp inferInstance x)
  zero x y := ConcreteCategory.congr_hom
    (NatTrans.congr_app (cokernel.condition (embed G)) x) y
  exact x := by
    let T := ShortComplex.mk (embed G) (cokernel.π (embed G)) (cokernel.condition _)
    have h : T.Exact := ShortComplex.exact_cokernel (embed G)
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (h.map ((evaluation (C × SimplexCategory) (ModuleCat.{u + 1} A)).obj x))

/-- The comparison with cochains on strings under `c` is a quasi-isomorphism. -/
theorem vertexComparison_quasiIso (c : C) : QuasiIso (vertexComparison G c) := by
  refine quasiIso_of_shift (fun G : C × SimplexCategory ⥤ ModuleCat.{u + 1} A =>
    vertexComparison G c) (fun G => ?_) G
  refine ⟨_, _, flatAtMap (embed G) c, flatAtMap (cokernel.π (embed G)) c,
    underAtMap (embed G) c, underAtMap (cokernel.π (embed G)) c, flat_exact (embed_exact G) c,
    under_exact (embed_exact G) c, comparison_square _ c, comparison_square _ c,
    fun n => (coinduced_at c G.obj n).1, fun n => (coinduced_at c G.obj n).2⟩

/-- The comparison with cochains on strings under all the objects is a quasi-isomorphism. -/
theorem toUnder_quasiIso : QuasiIso ((alternatingCofaceMapComplex _).map (toUnder G)) :=
  (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun c =>
    (alternating_map_iff ((evaluation C (ModuleCat.{u + 1} A)).obj c) (toUnder G)).mp
      (vertexComparison_quasiIso G c)

end Under

section Comparison
attribute [local instance] HasDerivedCategory.standard
variable {A : Type u} [CommRing A] {C : Type (u + 1)} [Category.{u} C]
  (F : C ⥤ CosimplicialObject (ModuleCat.{u} A))

theorem normalizedUnder_quasiIso : QuasiIso (normalizedUnder F) :=
  @quasiIso_comp _ _ _ _ _ _ _ _ (normalizedInclusion F) _ _ _ _
    (normalizedInclusion_quasiIso F) (toUnder_quasiIso (flatten F))

theorem normalizedUnderPlus_isIso : IsIso (Q.map (normalizedUnderPlus F)) := by
  have h := normalizedUnder_quasiIso F
  have h' : IsIso (Q.map (natPlus.map (normalizedUnder F))) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
      ((HomologicalComplex.quasiIso_extendMap_iff (normalizedUnder F)
        ComplexShape.embeddingUpNat).mpr h)
  unfold normalizedUnderPlus
  rw [Functor.map_comp]
  infer_instance

variable [EssentiallySmall.{u} C]

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). The derived limit of the normalized
cochains of a diagram of cosimplicial modules is the complex of cochains on strings. -/
theorem stringComparison_isIso : IsIso (stringComparison F) := by
  have h₁ := raiseLimit_isIso (natPlus.obj (Foundations.ChartSite.normalizedCochains F))
  have h₂ := normalizedUnderPlus_isIso F
  have h₃ := underArrow_isIso (flatten F)
  exact IsIso.comp_isIso' h₁ (IsIso.comp_isIso' (Functor.map_isIso _ _) h₃)

end Comparison

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
