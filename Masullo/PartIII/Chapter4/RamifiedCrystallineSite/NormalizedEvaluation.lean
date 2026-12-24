module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Normalization
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import StacksFrontier.Algebra.Homology.DerivedCategory.QuasiIsoMapOfRightDerivedVanishing
import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso

/-! Complete III.4.2.3.4. Exactness after normalization on sections. -/

public section

noncomputable section

namespace Masullo.ADIII.Resolutions

/-! Complete III.4.2.3.4. Evaluation of a resolution on a single envelope. -/

open CategoryTheory Limits HomologicalComplex ComplexShape

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] [Abelian A] [Abelian B]
    [Abelian D] [EnoughInjectives B] (R : Resolutions A)

private theorem acyclic_extension (E : B ⥤ D) [E.Additive] (K : CochainComplex B ℕ)
    (h : ∀ i p : ℕ, IsZero ((E.rightDerived (p+1)).obj (K.X i))) :
    ∀ i p, 0 < p → IsZero ((E.rightDerived p).obj ((K.extend embeddingUpNat).X i)) := by
  rintro i (_ | p) hp
  · exact False.elim (Nat.lt_irrefl 0 hp)
  by_cases hi : ∃ a, embeddingUpNat.f a = i
  · obtain ⟨a, ha⟩ := hi
    exact (h a p).of_iso ((E.rightDerived (p+1)).mapIso (K.extendXIso embeddingUpNat ha))
  · have := (K.isZero_extend_X embeddingUpNat i (not_exists.mp hi)).injective
    exact E.isZero_rightDerived_obj_injective_succ _ _

/-- Exact restriction preserving injectives carries a resolution to a resolution.
Sections preserve the resulting augmentation for a section-acyclic coefficient. -/
theorem stage_comparison (X : A) (G : A ⥤ B) [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (hG : ∀ I, Injective I → Injective (G.obj I)) (E : B ⥤ D)
    [E.Additive] [PreservesFiniteLimits E]
    (hX : ∀ p, IsZero ((E.rightDerived (p+1)).obj (G.obj X))) :
    QuasiIso (((G ⋙ E).mapHomologicalComplex (.up ℕ)).map (R.ι.app X)) := by
  let f := (G.mapHomologicalComplex (.up ℕ)).map (R.ι.app X)
  have := R.qi X
  have := G.additive_of_preserves_binary_products
  have hf : QuasiIso f := quasiIso_map_of_preservesHomology _ _
  apply (quasiIso_mapHomologicalComplex_map_extendMap_iff E embeddingUpNat f).mp
  refine E.quasiIso_mapHomologicalComplex_of_isZero_rightDerived (extendMap f embeddingUpNat)
    ⟨0, inferInstance⟩ ⟨0, inferInstance⟩ (acyclic_extension _ _ ?_) (acyclic_extension _ _ ?_)
  · intro i p
    by_cases hi : i = 0
    · subst i
      exact (hX p).of_iso ((E.rightDerived (p+1)).mapIso (G.mapIso (singleObjXSelf (.up ℕ) 0 X)))
    have := (G.map_isZero (isZero_single_obj_X (.up ℕ) 0 X i hi)).injective
    exact E.isZero_rightDerived_obj_injective_succ p (G.obj (((single A (.up ℕ) 0).obj X).X i))
  · intro i p
    have := hG _ (R.inj X i)
    exact E.isZero_rightDerived_obj_injective_succ p (G.obj ((R.I.obj X).X i))

end Masullo.ADIII.Resolutions

namespace Masullo.ADIII

open CategoryTheory Limits Opposite HomologicalComplex AlgebraicTopology DoldKan
open scoped Simplicial

section Projection

variable {R : Type 1} [CommRing R]

private def proj (A : CosimplicialObject (ModuleCat.{1} R)) (n : ℕ) :
    A.obj ⦋n⦌ ⟶ A.obj ⦋n⦌ :=
  ((PInfty (X := A.op)).f n).unop

private theorem proj_naturality {A B : CosimplicialObject (ModuleCat.{1} R)} (f : A ⟶ B) (n : ℕ) :
    proj A n ≫ f.app ⦋n⦌ = f.app ⦋n⦌ ≫ proj B n :=
  congrArg Quiver.Hom.unop (PInfty_f_naturality (X := B.op) (Y := A.op) n (NatTrans.op f))

private theorem mem_proj (A : CosimplicialObject (ModuleCat.{1} R)) (n : ℕ) (x : A.obj ⦋n⦌) :
    proj A n x ∈ cosimplicialNormSubmodule A n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    simp only [cosimplicialNormSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
    intro i
    have h : proj A (n+1) ≫ A.map (SimplexCategory.σ i) = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty A.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom h x

private theorem proj_fixed (A : CosimplicialObject (ModuleCat.{1} R)) (n : ℕ) (x : A.obj ⦋n⦌)
    (hx : x ∈ cosimplicialNormSubmodule A n) : proj A n x = x := by
  let f : ModuleCat.of R R ⟶ A.obj ⦋n⦌ := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  have hd : DegeneraciesVanish (X := A.op) f.op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true _).mpr True.intro
    | succ n =>
      simp only [cosimplicialNormSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hx
      rw [degeneraciesVanish_succ_iff]
      intro i
      have h : f ≫ A.map (SimplexCategory.σ i) = 0 := by
        refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
        change A.map (SimplexCategory.σ i) (r • x) = 0
        rw [map_smul]
        exact (congrArg (r • ·) (hx i)).trans (smul_zero r)
      exact (congrArg Quiver.Hom.op h).trans (op_zero _ _)
  have h := (degeneraciesVanish_iff_QInfty_f_comp _).mp hd
  have hp : (PInfty (X := A.op)).f n ≫ f.op = f.op := by
    have he := congrArg (· ≫ f.op) (PInfty_f_add_QInfty_f (X := A.op) n)
    rwa [Preadditive.add_comp, h, add_zero, Category.id_comp] at he
  have h' : f ≫ proj A n = f := congrArg Quiver.Hom.unop hp
  have hx' : f (1 : R) = x := one_smul R x
  exact (congrArg (proj A n) hx'.symm).trans ((ConcreteCategory.congr_hom h' (1 : R)).trans hx')

end Projection

section Transport

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- Passing to a natural direct summand of an evaluation preserves the
quasi-isomorphism obtained by applying that evaluation to a resolution. -/
theorem quasiIso_on_retract (F G : A ⥤ B)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (r : Retract F G)
    {K L : CochainComplex A ℕ} (f : K ⟶ L)
    (h : QuasiIso ((G.mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map f) := by
  let i := r.i.mapHomologicalComplex (.up ℕ)
  let p := r.r.mapHomologicalComplex (.up ℕ)
  have hr (X : CochainComplex A ℕ) : i.app X ≫ p.app X = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    exact funext fun k ↦ r.retract_app (X.X k)
  refine quasiIso_of_retractArrow (f' := (G.mapHomologicalComplex (.up ℕ)).map f)
    ⟨Arrow.homMk (i.app K) (i.app L) (i.naturality f).symm,
      Arrow.homMk (p.app K) (p.app L) (p.naturality f).symm, ?_⟩
  exact Arrow.hom_ext _ _ (hr K) (hr L)

end Transport

section Sections

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {R : Type 1} [CommRing R]
    [HasZeroMorphisms (Sheaf J (ModuleCat.{1} R))] [HasZeroObject (Sheaf J (ModuleCat.{1} R))]

local notation "B" => Sheaf J (ModuleCat R : Type 2)
local notation "N" => normalizedCosimplicialSheafFunctor (J := J) (Λ := R)
local notation "E" U => sheafToPresheaf J (ModuleCat R : Type 2) ⋙ Functor.obj (evaluation _ _) U

private theorem retract_degree (U : Cᵒᵖ) (n : ℕ) :
    Nonempty (Retract (N ⋙ eval B (.up ℕ) n ⋙ E U)
      ((evaluation SimplexCategory B).obj ⦋n⦌ ⋙ E U)) := by
  let G := E U
  obtain ⟨e, he, _, _⟩ := normalized_section_equiv (J := J) (Λ := R)
  let r (A : CosimplicialObject B) := (e n U A).symm.toLinearMap.comp
    ((proj (A ⋙ G) n).hom.codRestrict _ (mem_proj (A ⋙ G) n))
  have hr (A : CosimplicialObject B) x : (e n U A (r A x)).val = proj (A ⋙ G) n x :=
    congrArg Subtype.val ((e n U A).apply_symm_apply _)
  refine ⟨⟨⟨fun A ↦ ModuleCat.ofHom
    ((cosimplicialNormSubmodule (A ⋙ G) n).subtype.comp (e n U A).toLinearMap), ?_⟩,
    ⟨fun A ↦ ModuleCat.ofHom (r A), ?_⟩, ?_⟩⟩
  · exact fun A D α ↦ ModuleCat.hom_ext (LinearMap.ext (he n U α))
  · intro A D α
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ (e n U D).injective (Subtype.ext ?_))
    change (e n U D (r D (G.map (α.app ⦋n⦌) x))).val =
      (e n U D (G.map (((N).map α).f n) (r A x))).val
    erw [hr, he, hr]
    exact ConcreteCategory.congr_hom (proj_naturality (Functor.whiskerRight α G) n).symm x
  · apply NatTrans.ext
    funext A
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ (e n U A).injective (Subtype.ext ?_))
    exact (hr A (e n U A x).val).trans (proj_fixed (A ⋙ G) n _ (e n U A x).property)

/-- Evaluated at any integral degree, the normalized extension by zero
is naturally a summand of evaluation in the corresponding simplex. -/
theorem retract_normalized_extension (U : Cᵒᵖ) (i : ℤ) :
    Nonempty (Retract (N ⋙ ComplexShape.embeddingUpNat.extendFunctor B ⋙ eval B (.up ℤ) i ⋙ E U)
      ((evaluation SimplexCategory B).obj ⦋i.toNat⦌ ⋙ E U)) := by
  let F := N ⋙ ComplexShape.embeddingUpNat.extendFunctor B ⋙ eval B (.up ℤ) i ⋙ E U
  by_cases hi : i < 0
  · have hz : IsZero F := by
      apply Functor.isZero
      exact fun A ↦ (E U).map_isZero (((N).obj A).isZero_extend_X ComplexShape.embeddingUpNat i
        (fun n ↦ by change (n : ℤ) ≠ i; omega))
    exact ⟨⟨0, 0, hz.eq_of_src _ _⟩⟩
  have h : ComplexShape.embeddingUpNat.f i.toNat = i := Int.toNat_of_nonneg (le_of_not_gt hi)
  let a : N ⋙ ComplexShape.embeddingUpNat.extendFunctor B ⋙ eval B (.up ℤ) i ≅
      N ⋙ eval B (.up ℕ) i.toNat :=
    NatIso.ofComponents (fun A ↦ ((N).obj A).extendXIso _ h) (by
      intro A D f
      change (extendMap ((N).map f) _).f i ≫ _ = _
      rw [extendMap_f _ _ h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl)
  exact ⟨(Retract.ofIso (Functor.isoWhiskerRight a (E U))).trans (retract_degree U i.toNat).some⟩

end Sections
end Masullo.ADIII
