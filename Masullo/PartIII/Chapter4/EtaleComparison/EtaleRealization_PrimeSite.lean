module

public import Masullo.PartIII.Chapter4.CompletedDeformation
public import StacksFrontier.Homology.DerivedComplete
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Basic
import Masullo.PartIII.Chapter3.BorgerDeSmit.FormalLambda
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafHom
import StacksFrontier.CategoryTheory.Sites.Topos.LocalizationShriekExact
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence
import StacksFrontier.Algebra.Homology.DerivedCategory.Products
import StacksFrontier.Homology.Injectives.DerivedCategory.KInjectiveProducts

/-! Complete Proposition III.4.4.3.1, p. 339. Derived h-completeness of the
finite prime-power reductions, proved using the local factorial annihilators
on the deformation site and an injective resolution of its structure sheaf. -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Pretriangulated CochainComplex

namespace Masullo.ADIII.PrimeCompletionSite
universe u v w
section Slice
variable {C : Type u} [Category.{v} C] (V : C)
namespace SliceExtension

-- The slice-restriction argument uses the Kan-extension calculation from
-- StacksFrontier.CategoryTheory.Sites.DerivedTensorModuleSheaf.SliceExtension.
-- We use only the exactness argument, since the tensor comparison imports are unnecessary here.

/-- The arrows `W ⟶ V`, as objects of the comma category computing the left Kan extension along
`(Over.forget V).op` at `W`: the arrow `a` is the object `(W →a V, 𝟙_W)`. -/
private def overArrowsFunctor (W : Cᵒᵖ) :
    Discrete (W.unop ⟶ V) ⥤ CostructuredArrow (Over.forget V).op W :=
  Discrete.functor fun a => CostructuredArrow.mk (Y := op (Over.mk a)) (𝟙 W)

/-- The arrow `W ⟶ V` attached to an object `(Y, f : W ⟶ Y.left)` of the comma category: the
composite of `f` with the structure arrow of `Y`. -/
private def CostructuredArrow.overArrow {W : Cᵒᵖ} (d : CostructuredArrow (Over.forget V).op W) :
    W.unop ⟶ V :=
  d.hom.unop ≫ d.left.unop.hom

/-- The unique morphism from an object of the comma category to the arrow object it lies over. -/
private def toOverArrowsFunctor {W : Cᵒᵖ} (d : CostructuredArrow (Over.forget V).op W) :
    d ⟶ (overArrowsFunctor V W).obj ⟨CostructuredArrow.overArrow V d⟩ :=
  CostructuredArrow.homMk
    (Over.homMk d.hom.unop rfl : Over.mk (CostructuredArrow.overArrow V d) ⟶ d.left.unop).op
    ((Category.comp_id _).trans rfl)

/-- An object of the comma category maps only to the arrow object of its own arrow. -/
private theorem overArrow_eq {W : Cᵒᵖ} {d : CostructuredArrow (Over.forget V).op W} {a : W.unop ⟶ V}
    (g : d ⟶ (overArrowsFunctor V W).obj ⟨a⟩) : a = CostructuredArrow.overArrow V d := by
  have h₁ : g.left.unop.left ≫ d.left.unop.hom = a := Over.w g.left.unop
  have h₂ : (Over.forget V).op.map g.left = d.hom :=
    (Category.comp_id _).symm.trans (CostructuredArrow.w g)
  rw [← h₁]
  change _ = d.hom.unop ≫ d.left.unop.hom
  rw [← h₂]
  rfl

/-- The morphism to the arrow object is unique. -/
private theorem hom_eq_toOverArrowsFunctor {W : Cᵒᵖ} {d : CostructuredArrow (Over.forget V).op W}
    (g : d ⟶ (overArrowsFunctor V W).obj ⟨CostructuredArrow.overArrow V d⟩) :
    g = toOverArrowsFunctor V d := by
  refine CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_))
  exact congrArg Quiver.Hom.unop ((Category.comp_id _).symm.trans (CostructuredArrow.w g))

/-- **The discrete category of arrows `W ⟶ V` is final in the comma category** computing the left
Kan extension along `(Over.forget V).op` at `W`. -/
private theorem final_overArrowsFunctor (W : Cᵒᵖ) : (overArrowsFunctor V W).Final := by
  refine ⟨fun d => isConnected_of_isTerminal _
    (IsTerminal.ofUniqueHom (X := StructuredArrow.mk (toOverArrowsFunctor V d)) (fun X => ?_) ?_)⟩
  · obtain ⟨⟨⟩, ⟨a⟩, g⟩ := X
    obtain rfl := overArrow_eq V g
    exact StructuredArrow.homMk (𝟙 _) (by
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      exact hom_eq_toOverArrowsFunctor V g)
  · exact fun _ _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

end SliceExtension

open SliceExtension

section Lan

variable (Λ : Type w) [CommRing Λ] [UnivLE.{max u v, w}]

/-- The arrows into `V` form a `w`-small type. -/
local instance small_hom_overForget (W : C) : Small.{w} (W ⟶ V) :=
  small_map (Equiv.ulift.{u} (α := W ⟶ V)).symm

/-- Coproducts indexed by the arrows into `V` exist in `ModuleCat.{w} Λ`. -/
local instance hasColimitsOfShape_discrete_hom_moduleCat (W : C) :
    HasColimitsOfShape (Discrete (W ⟶ V)) (ModuleCat.{w} Λ) :=
  hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{w} (W ⟶ V))).symm

/-- Coproducts indexed by the arrows into `V` are exact in `ModuleCat.{w} Λ` (Grothendieck's axiom
AB4). -/
local instance hasExactColimitsOfShape_discrete_hom_moduleCat (W : C) :
    HasExactColimitsOfShape (Discrete (W ⟶ V)) (ModuleCat.{w} Λ) :=
  HasExactColimitsOfShape.of_domain_equivalence _
    (Discrete.equivalence (equivShrink.{w} (W ⟶ V))).symm

/-- Colimits indexed by the comma category computing the left Kan extension along
`(Over.forget V).op` are exact. -/
private theorem hasExactColimitsOfShape_costructuredArrow_overForget (W : Cᵒᵖ) :
    HasExactColimitsOfShape (CostructuredArrow (Over.forget V).op W) (ModuleCat.{w} Λ) := by
  have := final_overArrowsFunctor V W
  exact hasExactColimitsOfShape_of_final (ModuleCat.{w} Λ) (overArrowsFunctor V W)

/-- **Left Kan extension of presheaves of modules along `(Over.forget V).op` is left exact.** -/
private theorem preservesFiniteLimits_lan_overForget :
    PreservesFiniteLimits ((Over.forget V).op.lan :
      ((Over V)ᵒᵖ ⥤ ModuleCat.{w} Λ) ⥤ (Cᵒᵖ ⥤ ModuleCat.{w} Λ)) := by
  apply preservesFiniteLimits_of_evaluation
  intro W
  have := hasExactColimitsOfShape_costructuredArrow_overForget V Λ W
  have : PreservesFiniteLimits
      (colim (J := CostructuredArrow (Over.forget V).op W) (C := ModuleCat.{w} Λ)) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  exact preservesFiniteLimits_of_natIso
    (Stacks.Sites.LocalizationShriek.lanCompEvaluationIsoColim (E := ModuleCat.{w} Λ)
      (Over.forget V).op W).symm

end Lan
end Slice

section Slice1
variable {C : Type 1} [Category.{0} C] (V : C)
variable (Λ : Type 1) [CommRing Λ]

/-- Exactness and injective preservation for restriction to a slice. -/
private theorem slice_preserves_injectives (J : GrothendieckTopology C)
    [HasSheafify J (ModuleCat.{1} Λ)] [HasSheafify (J.over V) (ModuleCat.{1} Λ)] :
    (J.overPullback (ModuleCat.{1} Λ) V).PreservesInjectiveObjects := by
  let A := ModuleCat.{1} Λ
  have := preservesFiniteLimits_lan_overForget V Λ
  have h : PreservesFiniteLimits ((Over.forget V).sheafPullback A (J.over V) J) := by
    have h' : PreservesFiniteLimits (sheafToPresheaf (J.over V) A ⋙
        (Over.forget V).op.lan ⋙ presheafToSheaf J A) := inferInstance
    exact preservesFiniteLimits_of_natIso
      (Functor.sheafPullbackConstruction.sheafPullbackIso (Over.forget V) A (J.over V) J).symm
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((Over.forget V).sheafAdjunctionContinuous A (J.over V) J)

private theorem slice_preserves_finite_colimits (J : GrothendieckTopology C)
    [HasSheafify J (ModuleCat.{1} Λ)] [HasSheafify (J.over V) (ModuleCat.{1} Λ)] :
    PreservesFiniteColimits (J.overPullback (ModuleCat.{1} Λ) V) := by
  have : PreservesColimitsOfSize.{0,0} (J.overPullback (ModuleCat.{1} Λ) V) :=
    ((Over.forget V).sheafAdjunctionCocontinuous (ModuleCat.{1} Λ)
      (J.over V) J).leftAdjoint_preservesColimits
  exact PreservesColimitsOfSize.preservesFiniteColimits _

private theorem slice_preserves_finite_limits (J : GrothendieckTopology C)
    [HasSheafify J (ModuleCat.{1} Λ)] [HasSheafify (J.over V) (ModuleCat.{1} Λ)] : PreservesFiniteLimits (J.overPullback (ModuleCat.{1} Λ) V) := by
  have : PreservesFiniteLimits
      (J.overPullback (ModuleCat.{1} Λ) V ⋙ sheafToPresheaf (J.over V) (ModuleCat.{1} Λ)) := by
    change PreservesFiniteLimits
      (sheafToPresheaf J (ModuleCat.{1} Λ) ⋙ (Functor.whiskeringLeft _ _ _).obj (Over.forget V).op)
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (sheafToPresheaf (J.over V) (ModuleCat.{1} Λ))

end Slice1

section Homotopy
variable {A : Type*} [Category* A] [Abelian A]

attribute [local instance 0] HasDerivedCategory.standard

private theorem nullToInjective {K I : CochainComplex A ℤ} [I.IsKInjective]
    (f : K ⟶ I) (hf : DerivedCategory.Q.map f = 0) :
    Nonempty (Homotopy f 0) := by
  rw [← HomotopyCategory.quotient_map_eq_zero_iff]
  apply (IsKInjective.Qh_map_bijective ((HomotopyCategory.quotient A (.up ℤ)).obj K) I).injective
  rw [Functor.map_zero, ← cancel_mono ((DerivedCategory.quotientCompQhIso A).hom.app I),
    DerivedCategory.quotientCompQhIso_hom_naturality, hf, zero_comp, comp_zero]

private theorem Q_map_of_null {K I : CochainComplex A ℤ} {f : K ⟶ I} (h : Homotopy f 0) :
    DerivedCategory.Q.map f = 0 := by
  apply (cancel_epi ((DerivedCategory.quotientCompQhIso A).hom.app K)).mp
  rw [← DerivedCategory.quotientCompQhIso_hom_naturality,
    HomotopyCategory.eq_of_homotopy _ _ h, Functor.map_zero, Functor.map_zero, zero_comp, comp_zero]

end Homotopy

section LocalAnnihilation
variable {C : Type 1} [Category.{0} C] {R : Type 1} [CommRing R]
variable (J : GrothendieckTopology C)

local notation "A" => (ModuleCat R : Type 2)
local notation "Sh" => Sheaf J A

attribute [local instance 0] HasDerivedCategory.standard

private theorem eval_scalar_zero [HasSheafify J A] [∀ o : C, HasSheafify (J.over o) A] (F : Sh) (I : InjectiveResolution F) (o : C) (s : R)
    (hs : ∀ (o' : C) (_ : o' ⟶ o), s • 𝟙 (F.obj.obj (op o')) = 0) :
    s • 𝟙 (DerivedCategory.Q.obj (((sheafToPresheaf J A ⋙ (evaluation Cᵒᵖ A).obj (op o)).mapHomologicalComplex (.up ℤ)).obj I.cochainComplex)) = 0 := by
  let j := J.overPullback A o
  have : j.PreservesInjectiveObjects := slice_preserves_injectives o R J
  have : PreservesFiniteLimits j := slice_preserves_finite_limits o R J
  have : PreservesFiniteColimits j := slice_preserves_finite_colimits o R J
  have : j.Additive := Functor.additive_of_preserves_binary_products j
  have : j.Linear R := ⟨fun _ _ => rfl⟩
  let jZ := j.mapHomologicalComplex (.up ℤ)
  let L : CochainComplex (Sheaf (J.over o) A) ℤ := jZ.obj I.cochainComplex
  have : L.IsStrictlyGE 0 := (L.isStrictlyGE_iff 0).mpr fun n hn =>
    j.map_isZero (I.cochainComplex.isZero_of_isStrictlyGE 0 n hn)
  have hi (n : ℤ) : Injective (L.X n) :=
    j.injective_obj_of_injective (inferInstance : Injective (I.cochainComplex.X n))
  have : L.IsKInjective := CochainComplex.isKInjective_of_injective L 0
  have hz : s • 𝟙 (j.obj F) = 0 := by
    apply (sheafToPresheaf (J.over o) A).map_injective
    refine NatTrans.ext (funext fun U => ?_)
    exact hs U.unop.left U.unop.hom
  let f := jZ.map I.ι'
  have hq : QuasiIso f := inferInstanceAs (QuasiIso (jZ.map I.ι'))
  let e := (HomologicalComplex.singleMapHomologicalComplex j (.up ℤ) 0).app F
  have hsource : s • 𝟙 (jZ.obj ((CochainComplex.singleFunctor Sh 0).obj F)) = 0 := by
    apply (cancel_mono e.hom).mp
    rw [Linear.smul_comp, Category.id_comp, zero_comp, ← Category.comp_id e.hom,
      ← Linear.comp_smul]
    have h0 : s • 𝟙 ((CochainComplex.singleFunctor (Sheaf (J.over o) A) 0).obj (j.obj F)) = 0 := by
      apply HomologicalComplex.hom_ext
      intro n
      rw [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, HomologicalComplex.zero_f_apply]
      by_cases hn : n = 0
      · subst n
        let e₀ := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (j.obj F)
        apply (cancel_mono e₀.hom).mp
        rw [Linear.smul_comp, Category.id_comp, zero_comp, ← Category.comp_id e₀.hom,
          ← Linear.comp_smul, hz, comp_zero]
      · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (j.obj F) n hn).eq_of_src _ _
    change e.hom ≫ (s • 𝟙 ((CochainComplex.singleFunctor (Sheaf (J.over o) A) 0).obj (j.obj F))) = 0
    rw [h0, comp_zero]
  have h0 : DerivedCategory.Q.map (s • 𝟙 L) = 0 := by
    have : IsIso (DerivedCategory.Q.map f) := inferInstance
    apply (cancel_epi (DerivedCategory.Q.map f)).mp
    rw [← Functor.map_comp, Linear.comp_smul, Category.comp_id, ← Category.id_comp f,
      ← Linear.smul_comp, hsource, zero_comp, Functor.map_zero, comp_zero]
  obtain ⟨h⟩ := nullToInjective (s • 𝟙 L) h0
  let E := sheafToPresheaf (J.over o) A ⋙ (evaluation (Over o)ᵒᵖ A).obj (op (Over.mk (𝟙 o)))
  have : E.Linear R := ⟨fun _ _ => rfl⟩
  have hh := E.mapHomotopy h
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] at hh
  have hQ := Q_map_of_null hh
  rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hQ
  exact hQ

end LocalAnnihilation

section Difference
variable {R : Type*} [CommRing R]
variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
  [Linear R A] [Linear R B] [HasProductsOfShape ℕ A] [HasProductsOfShape ℕ B]

-- The product-comparison argument is also used in
-- Masullo.AppendixA.Globalisation.AffineBasisSections_Limits.
private theorem difference_iff (G : A ⥤ B) [G.Additive] [G.Linear R]
    [PreservesLimitsOfShape (Discrete ℕ) G] (P : A) (s : R) :
    IsIso (G.map (oneSubSmulShift P s)) ↔ IsDerivedCompleteAt (G.obj P) s := by
  let p := piComparison G (fun _ : ℕ ↦ P)
  have e : G.map (oneSubSmulShift P s) ≫ p = p ≫ oneSubSmulShift (G.obj P) s := by
    refine Pi.hom_ext _ _ fun n ↦ ?_
    dsimp only [p]
    rw [Category.assoc, piComparison_comp_π, ← G.map_comp, oneSubSmulShift_π, Category.assoc,
      oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul, piComparison_comp_π,
      piComparison_comp_π, G.map_sub, G.map_smul]
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_right_iff _ p, e, isIso_comp_left_iff]

end Difference

section ModuleCompleteness
variable {R : Type 1} [CommRing R]
local notation "A" => (ModuleCat R : Type 2)

attribute [local instance 0] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  Stacks.DerivedProducts.preservesLimitsOfShape_Q

private theorem scalar_cone_complete (a : R) (K : CochainComplex A ℤ) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj (mappingCone (a • 𝟙 K))) a := by
  let T := (DerivedCategory.Q (C := A)).mapTriangle.obj (mappingCone.triangle (a • 𝟙 K))
  have hT := DerivedCategory.mappingCone_triangle_distinguished (a • 𝟙 K)
  have h₁ : T.mor₁ = a • 𝟙 T.obj₁ := by
    change (DerivedCategory.Q (C := A)).map (a • 𝟙 K) = a • 𝟙 _
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
    rfl
  have h₂ : a • T.mor₂ = 0 := by
    have h₀ := comp_distTriang_mor_zero₁₂ T hT
    rw [h₁, Linear.smul_comp, Category.id_comp] at h₀
    exact h₀
  have h₃ : a • T.mor₃ = 0 := by
    have h₀ := comp_distTriang_mor_zero₃₁ T hT
    rw [h₁, Functor.Linear.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id] at h₀
    exact h₀
  obtain ⟨s, hs⟩ := T.coyoneda_exact₃ hT (a • 𝟙 T.obj₃)
    (by rw [Linear.smul_comp, Category.id_comp, h₃])
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨2, End.ext ?_⟩
  rw [smul_id_pow, End.zero_asHom]
  change (a ^ 2) • 𝟙 T.obj₃ = 0
  rw [pow_two, mul_smul, hs, ← Linear.comp_smul, h₂, comp_zero]

private theorem scalar_cone_complete_of_ideal (a b s : R) (K : CochainComplex A ℤ)
    (hs : s • 𝟙 (DerivedCategory.Q.obj K) = 0)
    (hb : ∃ N, b ^ N ∈ Ideal.span {a, s}) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj (mappingCone (a • 𝟙 K))) b := by
  have hs' : IsDerivedCompleteAt (DerivedCategory.Q.obj K) s := by
    apply isDerivedCompleteAt_of_isNilpotent
    exact ⟨1, End.ext (by rw [pow_one]; exact hs)⟩
  have hcone : IsDerivedCompleteAt (DerivedCategory.Q.obj (mappingCone (a • 𝟙 K))) s := by
    have hT := DerivedCategory.mappingCone_triangle_distinguished (a • 𝟙 K)
    exact isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang _ hT))
      (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor (DerivedCategory A) (1 : ℤ)) _ s hs')
      (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor (DerivedCategory A) (1 : ℤ)) _ s hs')
  obtain ⟨I, hI, hmem⟩ := exists_isRadical_ideal_isDerivedCompleteAt R
    (DerivedCategory.Q.obj (mappingCone (a • 𝟙 K)))
  have hle : Ideal.span {a, s} ≤ I := by
    rw [Ideal.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact (hmem _).mpr (scalar_cone_complete _ K)
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact (hmem _).mpr hcone
  obtain ⟨N, hN⟩ := hb
  exact (hmem b).mp (hI (Ideal.mem_radical_iff.mpr ⟨N, hle hN⟩))

private def compareCone {B : Type*} [Category* B] [Abelian B] [Linear R B]
    (F : B ⥤ A) [F.Additive] [F.Linear R] (a : R) (K : CochainComplex B ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (mappingCone (a • 𝟙 K))) ≅
      mappingCone (a • 𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K)) :=
  mappingCone.mapHomologicalComplexIso (a • 𝟙 K) F ≪≫
    eqToIso (congrArg (fun f : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj K => mappingCone f)
      (by rw [Functor.map_smul, CategoryTheory.Functor.map_id]))

-- The limit of a K-injective presheaf complex carries objectwise
-- derived completeness to global sections (the same argument as in
-- Masullo.AppendixA.Globalisation.AffineBasisSections_Limits).
private theorem complete_limit {B : Type 1} [Category.{0} B]
    (K : CochainComplex (B ⥤ A) ℤ) (hi : K.IsKInjective) (b : R)
    (hc : ∀ o : B, IsDerivedCompleteAt (DerivedCategory.Q.obj
      ((((evaluation B A).obj o).mapHomologicalComplex (.up ℤ)).obj K)) b) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj
      (((lim : (B ⥤ A) ⥤ A).mapHomologicalComplex (.up ℤ)).obj K)) b := by
  have hq : QuasiIso (oneSubSmulShift K b) := by
    refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun o ↦ ?_
    let E := (evaluation B A).obj o
    have : E.Linear R := ⟨fun _ _ ↦ rfl⟩
    let F := E.mapHomologicalComplex (.up ℤ)
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact (difference_iff (F ⋙ DerivedCategory.Q) K b).mpr (hc o)
  let G : (B ⥤ A) ⥤ A := lim
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  have : G.Linear R := ⟨fun f r ↦ by
    apply limit.hom_ext
    intro o
    change limMap (r • f) ≫ _ = (r • limMap f) ≫ _
    rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]⟩
  let GZ := G.mapHomologicalComplex (.up ℤ)
  apply (difference_iff (GZ ⋙ DerivedCategory.Q) K b).mp
  have hp : (∏ᶜ fun _ : ℕ ↦ K).IsKInjective :=
    Stacks.Injectives.KInjectiveProduct.product_mathlib_isKInjective _ (fun _ ↦ hi)
  have hh := (CochainComplex.IsKInjective.quasiIso_iff _).mp hq
  have hh' := G.homotopyEquivalences_mapHomologicalComplex_map _ hh
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (homotopyEquivalences_le_quasiIso _ _ _ hh')

private theorem global_reduction_complete {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) [HasSheafify J A] [∀ o : C, HasSheafify (J.over o) A]
    (F : Sheaf J A) (I : InjectiveResolution F) (a b : R)
    (hs : ∀ o : C, ∃ s : R, (∀ (o' : C) (_ : o' ⟶ o), s • 𝟙 (F.obj.obj (op o')) = 0) ∧
      ∃ N, b ^ N ∈ Ideal.span {a, s}) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj (mappingCone (a • 𝟙
      ((((sheafToPresheaf J A) ⋙ lim).mapHomologicalComplex (.up ℤ)).obj I.cochainComplex)))) b := by
  let U := sheafToPresheaf J A
  let P : CochainComplex (Cᵒᵖ ⥤ A) ℤ := (U.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex
  let K := mappingCone (a • 𝟙 P)
  have : U.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (sheafificationAdjunction J A)
  have : P.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ U 0).mpr inferInstance
  have hP (m : ℤ) : Injective (P.X m) :=
    U.injective_obj_of_injective (inferInstance : Injective (I.cochainComplex.X m))
  have hP' : P.IsKInjective := CochainComplex.isKInjective_of_injective P 0
  have hK : K.IsKInjective := by
    rw [isKInjective_iff_rightOrthogonal] at hP' ⊢
    exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _
      (HomotopyCategory.mappingCone_triangleh_distinguished _) hP' hP'
  have hl := complete_limit K hK b (fun o ↦ by
    obtain ⟨s, hso, hsb⟩ := hs o.unop
    let E := (evaluation Cᵒᵖ A).obj o
    have : E.Linear R := ⟨fun _ _ ↦ rfl⟩
    let L := (E.mapHomologicalComplex (.up ℤ)).obj P
    have hscalar : s • 𝟙 (DerivedCategory.Q.obj L) = 0 :=
      eval_scalar_zero J F I o.unop s hso
    exact (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
      (DerivedCategory.Q.mapIso (compareCone E a P)) b).mpr
      (scalar_cone_complete_of_ideal a b s L hscalar hsb))
  let G : (Cᵒᵖ ⥤ A) ⥤ A := lim
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  have : G.Linear R := ⟨fun f r ↦ by
    apply limit.hom_ext
    intro o
    change limMap (r • f) ≫ _ = (r • limMap f) ≫ _
    rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]⟩
  exact (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
    (DerivedCategory.Q.mapIso (compareCone G a P)) b).mp hl

end ModuleCompleteness

end Masullo.ADIII.PrimeCompletionSite

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
namespace Masullo.ADIII
noncomputable section
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

-- The division-factor constant coefficient calculation follows AdamsEnvelopes.
private theorem division_constant_span (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    Ideal.span {(M.divisionFactor v (j + 1)).constantCoeff} =
      v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) := by
  rw [M.divisionFactor_constantCoeff]
  let f := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).toAlgHom
  have hf : f.toRingHom.comp (algebraMap (𝓞 F) (𝓞 H)) = algebraMap (𝓞 F) (𝓞 H) :=
    RingHom.ext f.commutes
  change Ideal.span {f.toRingHom (c.pi v)} = _
  simpa only [Ideal.map_span, Set.image_singleton, Ideal.map_map, hf] using
    congrArg (Ideal.map f.toRingHom) (c.generates v)

private theorem other_division_isUnit (v u : HeightOneSpectrum (𝓞 F)) (hu : u ≠ v) (j : ℕ) :
    IsUnit (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {c.pi v})) (M.divisionFactor u (j + 1))) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_map]
  let d := (M.divisionFactor u (j + 1)).constantCoeff
  have hcop : IsCoprime d (c.pi v) := by
    rw [← Ideal.sup_eq_top_iff_isCoprime, division_constant_span M u j, c.generates]
    rw [← Ideal.map_sup, Ideal.IsMaximal.coprime_of_ne u.isMaximal v.isMaximal
      (fun e => hu (HeightOneSpectrum.ext e)), Ideal.map_top]
  obtain ⟨x, y, h⟩ := hcop
  have h' := congrArg (Ideal.Quotient.mk (Ideal.span {c.pi v})) h
  rw [map_add, map_mul, map_mul, map_one,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), mul_zero, add_zero] at h'
  exact IsUnit.of_mul_eq_one_right _ h'

private theorem frobenius_mod_prime (v : HeightOneSpectrum (𝓞 F)) (f : S) :
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {c.pi v})) (M.globalFrobenius v f) =
      (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {c.pi v})) f) ^ v.asIdeal.absNorm := by
  have h : PowerSeries.C (c.pi v) ∣ M.globalFrobenius v f - f ^ v.asIdeal.absNorm := by
    have h := formalAdams_frobenius M v f
    rwa [IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 H), ← Ideal.map_map, ← c.generates,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h
  obtain ⟨q, hq⟩ := h
  have hh := congrArg (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {c.pi v}))) hq
  rw [map_sub, map_pow, map_mul, PowerSeries.map_C,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero, zero_mul,
    sub_eq_zero] at hh
  exact hh

private theorem iteratedIsogeny_mod_prime (v : HeightOneSpectrum (𝓞 F)) (r : ℕ) :
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {c.pi v})) (M.iteratedIsogeny v r) =
      (PowerSeries.X : PowerSeries ((𝓞 H) ⧸ Ideal.span {c.pi v})) ^ (v.asIdeal.absNorm ^ r) := by
  rw [← M.globalFrobenius_pow_X]
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, pow_one]
    exact PowerSeries.map_X _
  | succ r ih =>
    rw [pow_succ' (M.globalFrobenius v) r]
    change PowerSeries.map _ (M.globalFrobenius v ((M.globalFrobenius v ^ r) PowerSeries.X)) = _
    rw [frobenius_mod_prime M, ih, ← pow_mul, pow_succ]

private theorem division_dvd_hpower (v u : HeightOneSpectrum (𝓞 F)) (r j : ℕ)
    (hj : j ∈ Finset.Icc 1 r) :
    ∃ N, PowerSeries.map (Ideal.Quotient.mk (Ideal.span {c.pi v})) (M.divisionFactor u j) ∣
      (PowerSeries.X : PowerSeries ((𝓞 H) ⧸ Ideal.span {c.pi v})) ^ N := by
  by_cases hu : u = v
  · subst u
    refine ⟨v.asIdeal.absNorm ^ r, ?_⟩
    rw [← iteratedIsogeny_mod_prime M v r, M.iteratedIsogeny_eq_X_mul_prod_divisionFactor, map_mul, map_prod]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
    exact ⟨0, by rw [pow_zero]; exact (other_division_isUnit M v u hu k).dvd⟩

private theorem factorial_dvd_hpower (v : HeightOneSpectrum (𝓞 F)) (r : ℕ) :
    ∃ N, PowerSeries.map (Ideal.Quotient.mk (Ideal.span {c.pi v}))
      (PowerSeries.X ^ r * factorialSeries M r) ∣
      (PowerSeries.X : PowerSeries ((𝓞 H) ⧸ Ideal.span {c.pi v})) ^ N := by
  classical
  let p := PowerSeries.map (Ideal.Quotient.mk (Ideal.span {c.pi v}))
  let h : PowerSeries ((𝓞 H) ⧸ Ideal.span {c.pi v}) := PowerSeries.X
  let T : Submonoid (PowerSeries ((𝓞 H) ⧸ Ideal.span {c.pi v})) :=
    { carrier := {x | ∃ N, x ∣ h ^ N}
      one_mem' := ⟨0, one_dvd _⟩
      mul_mem' := by
        rintro x y ⟨m, hm⟩ ⟨n, hn⟩
        exact ⟨m + n, (pow_add h m n).symm ▸ mul_dvd_mul hm hn⟩ }
  change p (PowerSeries.X ^ r * factorialSeries M r) ∈ T
  rw [map_mul, map_pow, PowerSeries.map_X]
  apply T.mul_mem (pow_mem (show h ∈ T from ⟨1, by rw [pow_one]⟩) _)
  have hf : (Function.mulSupport fun u : HeightOneSpectrum (𝓞 F) ↦
      ∏ j ∈ Finset.Icc 1 r, M.divisionFactor u j ^ (r / u.asIdeal.absNorm ^ j)).Finite := by
    apply (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le r).subset
    intro u hu
    change u.asIdeal.absNorm ≤ r
    by_contra! hn
    apply hu
    apply Finset.prod_eq_one
    intro j hj
    rw [Nat.div_eq_of_lt (hn.trans_le (le_self_pow₀ (by omega)
      (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1))), pow_zero]
  rw [factorialSeries, finprod_eq_finsetProd_of_mulSupport_subset _ (s := hf.toFinset)
    (fun u hu => hf.mem_toFinset.mpr hu), map_prod]
  apply prod_mem
  intro u hu
  rw [map_prod]
  apply prod_mem
  intro j hj
  rw [map_pow]
  exact pow_mem (show p (M.divisionFactor u j) ∈ T from division_dvd_hpower M v u r j hj) _

private theorem factorial_primeReduction_contains_power (v : HeightOneSpectrum (𝓞 F)) (r n : ℕ) :
    ∃ N, (PowerSeries.X : S) ^ N ∈
      Ideal.span {PowerSeries.C (c.pi v) ^ (n + 1), PowerSeries.X ^ r * factorialSeries M r} := by
  let a : S := PowerSeries.C (c.pi v)
  let b : S := PowerSeries.X ^ r * factorialSeries M r
  let p := PowerSeries.map (Ideal.Quotient.mk (Ideal.span {c.pi v}))
  let J : Ideal S := Ideal.span {a ^ (n + 1), b}
  obtain ⟨N, q, hq⟩ := factorial_dvd_hpower M v r
  obtain ⟨q', hq'⟩ := PowerSeries.map_surjective _ Ideal.Quotient.mk_surjective q
  have hz : p ((PowerSeries.X : S) ^ N - b * q') = 0 := by
    rw [map_sub, map_pow, map_mul, PowerSeries.map_X, hq', sub_eq_zero]
    exact hq
  have ha : a ∣ (PowerSeries.X : S) ^ N - b * q' := by
    have hd (i : ℕ) : c.pi v ∣ PowerSeries.coeff i ((PowerSeries.X : S) ^ N - b * q') := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      simpa only [p, PowerSeries.coeff_map, map_zero] using congrArg (PowerSeries.coeff i) hz
    choose d hd using hd
    refine ⟨PowerSeries.mk d, PowerSeries.ext (fun i ↦ ?_)⟩
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← hd i]
  have ha' : a ∈ J.radical := Ideal.mem_radical_iff.mpr ⟨n + 1, Ideal.subset_span (by simp)⟩
  have hb' : b ∈ J.radical := Ideal.le_radical (Ideal.subset_span (by simp))
  have hpow : (PowerSeries.X : S) ^ N ∈ J.radical := by
    obtain ⟨d, hd⟩ := ha
    have h := J.radical.add_mem (Ideal.mul_mem_right d _ ha') (Ideal.mul_mem_right q' _ hb')
    rw [← hd, sub_add_cancel] at h
    exact h
  exact Ideal.mem_radical_iff.mp ((Ideal.radical_isRadical J) (Ideal.mem_radical_iff.mpr ⟨N, hpow⟩))

private theorem chart_scalar_annihilates {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) (r : ℕ) (hr : ch.r.val ≤ r) :
    algebraMap S (deformationChartRing M ch) (PowerSeries.X ^ r * factorialSeries M r) = 0 := by
  let : Algebra (𝓞 H) ch.Y.left.unop :=
    (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  let K := deformationChartKer ch
  have hh : MvPolynomial.C PowerSeries.X ∈ K :=
    presentationMap_ker_mem_h (H := H) (fun p : Fin (ch.a.len + 1) × ch.U ↦ p.2.val)
  let e := deformationChartRingEquiv M ch
  rw [← e.commutes, ← map_zero e]
  apply congrArg e
  rw [IsScalarTower.algebraMap_apply S (adamsEnvelope M K), Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem]
  have hle : hFactorialFiltration M K hh r ≤ hFactorialFiltration M K hh ch.r.val := by
    rw [← hFactorialSystem_level, ← hFactorialSystem_level]
    exact (hFactorialSystem M K hh).anti hr
  exact hle ((baseFactorialSystem_limit_equiv M K hh).1 r
    (Ideal.mem_span_singleton_self _))

private theorem sections_scalar_annihilates {X : (smoothBSchemes H).FullSubcategory}
    (o : DeformationSiteObj M X) (r : ℕ) (hr : o.chart.r.val ≤ r) :
    ULift.up (PowerSeries.X ^ r * factorialSeries M r) •
      𝟙 ((deformationStructureSheaf M X).obj.obj (op o)) = 0 := by
  let : Algebra S Γ(o.etale.left, ⊤) := (deformationObjAlgMap M o).toAlgebra
  let : Module S Γ(o.etale.left, ⊤) := Algebra.toModule
  let e := deformationStructureSheaf_obj_iso M o
  have he : deformationObjAlgMap M o (PowerSeries.X ^ r * factorialSeries M r) = 0 := by
    rw [deformationObjAlgMap]
    change o.etale.hom.appTop.hom ((Scheme.ΓSpecIso
      (CommRingCat.of (deformationChartRing M o.chart))).inv.hom
      (algebraMap S (deformationChartRing M o.chart) (PowerSeries.X ^ r * factorialSeries M r))) = 0
    rw [chart_scalar_annihilates M o.chart r hr, map_zero]
    exact (o.etale.hom.appTop.hom).map_zero
  rw [← cancel_mono e.hom, Linear.smul_comp, Category.id_comp, zero_comp]
  ext x
  change ULift.up (PowerSeries.X ^ r * factorialSeries M r) • e.hom x = 0
  apply ULift.down_injective
  change (PowerSeries.X ^ r * factorialSeries M r) • (e.hom x).down = 0
  rw [Algebra.smul_def]
  change deformationObjAlgMap M o (PowerSeries.X ^ r * factorialSeries M r) * _ = 0
  rw [he, zero_mul]

section SiteComparison

attribute [local instance 0] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

-- The extension-by-zero comparison is as in
-- Masullo.PartII.Chapter3.Completed.SiteSections.
private def mapHomologicalComplexExtendIso {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasZeroMorphisms C] [HasZeroObject D] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : CochainComplex C ℕ) :
    ((F.mapHomologicalComplex _).obj K).extend ComplexShape.embeddingUpNat ≅
      (F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat) := by
  let e := ComplexShape.embeddingUpNat
  refine HomologicalComplex.Hom.isoOfComponents (fun i => ?_) (fun i j hij => ?_)
  · by_cases hi : ∃ n : ℕ, e.f n = i
    · let n := hi.choose
      have hn : e.f n = i := hi.choose_spec
      exact ((F.mapHomologicalComplex _).obj K).extendXIso e hn ≪≫
        F.mapIso (K.extendXIso e hn).symm
    · exact Limits.IsZero.iso
        (HomologicalComplex.isZero_extend_X _ e i (fun n h => hi ⟨n, h⟩))
        (F.map_isZero (HomologicalComplex.isZero_extend_X K e i (fun n h => hi ⟨n, h⟩)))
  · by_cases hi : ∃ n : ℕ, e.f n = i
    · by_cases hj : ∃ m : ℕ, e.f m = j
      · simp only [dite_eq_left hi, dite_eq_left hj]
        have hni : e.f hi.choose = i := hi.choose_spec
        have hmj : e.f hj.choose = j := hj.choose_spec
        rw [((F.mapHomologicalComplex _).obj K).extend_d_eq e hni hmj]
        dsimp
        rw [K.extend_d_eq e hni hmj, F.map_comp, F.map_comp]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← F.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
      · exact (F.map_isZero (HomologicalComplex.isZero_extend_X K e j (fun m h => hj ⟨m, h⟩))).eq_of_tgt _ _
    · exact (HomologicalComplex.isZero_extend_X _ e i (fun n h => hi ⟨n, h⟩)).eq_of_src _ _

private def scalarCone_iso {R : Type 1} [CommRing R]
    {K L : CochainComplex (ModuleCat.{1} R) ℤ} (a : R)
    (e : K ≅ L) :
    mappingCone (a • 𝟙 K) ≅ mappingCone (a • 𝟙 L) where
  hom := mappingCone.map _ _ e.hom e.hom
    (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  inv := mappingCone.map _ _ e.inv e.inv
    (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  hom_inv_id := by rw [← mappingCone.map_comp]; simp only [e.hom_inv_id, mappingCone.map_id]
  inv_hom_id := by rw [← mappingCone.map_comp]; simp only [e.inv_hom_id, mappingCone.map_id]

/-- Paper: Complete Proposition III.4.4.3.1, p. 339. Each finite derived
prime-power reduction of the derived sections of the deformation site is
derived complete along h.  On a chart of level r, the factorial annihilator
and the prime power generate an ideal containing a power of h.  This
annihilator works throughout the slice over that chart, so exact restriction
of injective resolutions carries it to the derived sections there.
Objectwise completeness then passes through the global sections limit. -/
theorem deformationSite_primeReduction_complete
    (X : (smoothBSchemes H).FullSubcategory) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj
      (derivedElemStage (ULift.up (PowerSeries.C (c.pi v)))
        (deformationSiteSheafComplex M X (deformationStructureSheaf M X)) n))
      (ULift.up (PowerSeries.X : S)) := by
  let J := deformationSiteTopology M X
  let A := ModuleCat.{1} (ULift.{1} S)
  let O : Sheaf J A := deformationStructureSheaf M X
  have : HasSheafify J A :=
    Stacks.ConstantSheaf.hasSheafify_moduleCat.{1,0,1,0} J (ULift.{1} S)
  have : ∀ o : DeformationSiteObj M X, HasSheafify (J.over o) A := fun o =>
    Stacks.ConstantSheaf.hasSheafify_moduleCat.{1,0,1,0} (J.over o) (ULift.{1} S)
  let Γ := sheafToPresheaf J A ⋙ lim
  have : Γ.Additive := Functor.additive_of_preserves_binary_products Γ
  obtain ⟨I, ι, hι, hinj, ⟨e⟩⟩ := deformationSiteSheafComplex_spec M X O
  let res : InjectiveResolution O :=
    { cocomplex := I, injective := hinj, ι := ι, quasiIso := hι }
  let a : ULift.{1} S := (ULift.up (PowerSeries.C (c.pi v))) ^ (n + 1)
  let b : ULift.{1} S := ULift.up PowerSeries.X
  have hs (o : DeformationSiteObj M X) : ∃ s : ULift.{1} S,
      (∀ (o' : DeformationSiteObj M X) (_ : o' ⟶ o),
        s • 𝟙 (O.obj.obj (op o')) = 0) ∧ ∃ N, b ^ N ∈ Ideal.span {a, s} := by
    let r := o.chart.r.val
    refine ⟨ULift.up ((PowerSeries.X : S) ^ r * factorialSeries M r), ?_, ?_⟩
    · intro o' f
      exact sections_scalar_annihilates M o' r f.chartHom.levelLE
    · obtain ⟨N, hN⟩ := factorial_primeReduction_contains_power M v r n
      let u : S →+* ULift.{1} S := ULift.ringEquiv.symm.toRingHom
      have hm := Ideal.mem_map_of_mem u hN
      rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_pow, map_pow] at hm
      exact ⟨N, hm⟩
  have hc := PrimeCompletionSite.global_reduction_complete J O res a b hs
  let e' := e ≪≫ mapHomologicalComplexExtendIso Γ I
  have e'' := scalarCone_iso a e'
  exact (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
    (DerivedCategory.Q.mapIso e'') b).mpr hc

end SiteComparison

end
end Masullo.ADIII
