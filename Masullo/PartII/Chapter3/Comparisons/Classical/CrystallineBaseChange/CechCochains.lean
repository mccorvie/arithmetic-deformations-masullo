module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.DerivedCriterion
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.FlatCokernels
public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Cochains
public import Masullo.Foundations.PrismaticSite.SectionDiagram_Models
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.Basic
import Mathlib.RingTheory.IsTensorProduct

/-! Complete II.3.8.2.5, p. 208. Čech–Alexander cochains in the module universe
of the prismatic site, their semilinear maps and their ordinary reductions. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CechCochains

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial
open Masullo.ADIV.Interpolation.CrystallinePullback EtaleModel FlatCokernels DerivedCriterion
open Masullo.Foundations.PrismaticSite.SectionModels
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard extend_additive

universe u

local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)

/-- Restriction of scalars on modules in the universe of the site. -/
abbrev res {A B : Type u} [CommRing A] [CommRing B] (τ : A →+* B) :
    ModuleCat.{u + 1} B ⥤ ModuleCat.{u + 1} A := ModuleCat.restrictScalars.{u + 1} τ

section Semilinear

variable {A B : Type u} [CommRing A] [CommRing B] (τ : A →+* B)

private theorem coface_apply (X : CosimplicialObject (ModuleCat.{u} A))
    (n : ℕ) (x : X.obj ⦋n⦌) :
    (((alternatingCofaceMapComplex _).obj X).d n (n + 1)).hom x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (X.map (SimplexCategory.δ i)).hom x := by
  refine (ConcreteCategory.congr_hom
    (Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d X n) x).trans ?_
  change (AlternatingCofaceMapComplex.objD X n).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

private theorem sum_natural {M N M' N' : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M']
    [AddCommGroup N'] {n : ℕ} (g : N →+ N') (d : Fin n → M →+ N) (d' : Fin n → M' →+ N') (f : M →+ M')
    (h : ∀ i x, d' i (f x) = g (d i x)) (x : M) :
    ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • d' i (f x) = g (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • d i x) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, h]

/-- Alternating cochains of a cosimplicial module, in the larger universe. -/
abbrev cochains (X : CosimplicialObject (ModuleCat.{u} A)) : CochainComplex (ModuleCat.{u + 1} A) ℕ :=
  (mc (ModuleCat.uliftFunctor.{u + 1, u} A)).obj ((alternatingCofaceMapComplex _).obj X)

/-- The map of cochains given by semilinear maps in each degree. -/
@[expose] def semi {X : CosimplicialObject (ModuleCat.{u} A)} {Z : CosimplicialObject (ModuleCat.{u} B)}
    (g : X ⟶ Z ⋙ ModuleCat.restrictScalars.{u} τ) : cochains X ⟶ (mc (res τ)).obj (cochains Z) where
  f n := ModuleCat.ofHom (X := (cochains X).X n) (Y := (res τ).obj ((cochains Z).X n))
    { toFun := fun x => ULift.up ((g.app ⦋n⦌).hom x.down)
      map_add' := fun x y => congrArg ULift.up (map_add (g.app ⦋n⦌).hom x.down y.down)
      map_smul' := fun a x => congrArg ULift.up (map_smul (g.app ⦋n⦌).hom a x.down) }
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ULift.ext ?_)
    refine (coface_apply Z n ((g.app ⦋n⦌).hom x.down)).trans ?_
    refine Eq.trans ?_ (congrArg (g.app ⦋n + 1⦌).hom (coface_apply X n x.down)).symm
    exact (sum_natural (g.app ⦋n + 1⦌).hom.toAddMonoidHom
      (fun i => (X.map (SimplexCategory.δ i)).hom.toAddMonoidHom)
      (fun i => (Z.map (SimplexCategory.δ i)).hom.toAddMonoidHom) (g.app ⦋n⦌).hom.toAddMonoidHom
      (fun i x => (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ i)) x).symm) x.down)

theorem semi_f {X : CosimplicialObject (ModuleCat.{u} A)} {Z : CosimplicialObject (ModuleCat.{u} B)}
    (g : X ⟶ Z ⋙ ModuleCat.restrictScalars.{u} τ) (n : ℕ) (x : ULift.{u + 1} (X.obj ⦋n⦌)) :
    ((semi τ g).f n).hom x = ULift.up ((g.app ⦋n⦌).hom x.down) := by rfl

end Semilinear

section Extend

variable {C C' : Type*} [Category* C] [Category* C'] [Abelian C] [Abelian C']
    (G : C ⥤ C') [G.Additive]

theorem extendAfter_post {K : CochainComplex C' ℕ} {L M : CochainComplex C ℕ}
    (f : K ⟶ (mc G).obj L) (g : L ⟶ M) :
    extendAfter G (f ≫ (mc G).map g) =
      extendAfter G f ≫ (G.mapHomologicalComplex _).map (HomologicalComplex.extendMap g emb) := by
  apply Masullo.Foundations.PrismaticSite.SectionModels.ext_nat
  intro n
  rw [← cancel_mono (G.map (M.extendXIso emb (i := n) rfl).hom), extendAfter_f]
  have h : (HomologicalComplex.extendMap g emb).f (n : ℤ) ≫ (M.extendXIso emb (i := n) rfl).hom =
      (L.extendXIso emb (i := n) rfl).hom ≫ g.f n := by
    refine (congrArg (· ≫ _) (HomologicalComplex.extendMap_f g emb (i := n) (i' := (n : ℤ)) rfl)).trans ?_
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((G.map_comp _ _).symm.trans ((congrArg G.map h).trans (G.map_comp _ _)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (extendAfter_f G f n)).trans ?_)
  exact Category.assoc _ _ _

theorem extendAfter_pre {K L : CochainComplex C' ℕ} {M : CochainComplex C ℕ}
    (f : K ⟶ L) (g : L ⟶ (mc G).obj M) :
    extendAfter G (f ≫ g) = HomologicalComplex.extendMap f emb ≫ extendAfter G g := by
  rw [extendAfter, extendAfter, HomologicalComplex.extendMap_comp, Category.assoc]

variable {G} {E : C' ⥤ C} [E.Additive] (adj : E ⊣ G)

/-- Transposes of an extended map are invertible if they are so in the
original degrees. -/
theorem transpose_extend {K : CochainComplex C' ℕ} {L : CochainComplex C ℕ}
    (f : K ⟶ (mc G).obj L) (h : ∀ n, IsIso ((adj.homEquiv _ _).symm (f.f n))) (i : ℤ) :
    IsIso ((adj.homEquiv _ _).symm ((extendAfter G f).f i)) := by
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    have := h n
    have he := congrArg (adj.homEquiv _ _).symm (extendAfter_f G f n)
    rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_left_symm] at he
    have : IsIso ((adj.homEquiv _ _).symm ((extendAfter G f).f (n : ℤ)) ≫
        (L.extendXIso emb (i := n) rfl).hom) := he ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (L.extendXIso emb (i := n) rfl).hom
  · have h₁ := K.isZero_extend_X emb i (fun n hn => hi ⟨n, hn⟩)
    have h₂ := L.isZero_extend_X emb i (fun n hn => hi ⟨n, hn⟩)
    exact ⟨0, (E.map_isZero h₁).eq_of_src _ _, h₂.eq_of_src _ _⟩

variable {C'' : Type*} [Category* C''] [Abelian C''] {G' : C' ⥤ C''} [G'.Additive]
    {E' : C'' ⥤ C'} [E'.Additive] (adj' : E' ⊣ G')

/-- The same statement for two successive transposes. -/
theorem transpose_extend_two {K : CochainComplex C'' ℕ} {L : CochainComplex C' ℕ}
    {M : CochainComplex C ℕ} (f : K ⟶ (mc G').obj L) (g : L ⟶ (mc G).obj M)
    (h : ∀ n, IsIso ((adj.homEquiv _ _).symm ((adj'.homEquiv _ _).symm (f.f n) ≫ g.f n))) (i : ℤ) :
    IsIso ((adj.homEquiv _ _).symm ((adj'.homEquiv _ _).symm ((extendAfter G' f).f i) ≫
      (extendAfter G g).f i)) := by
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    have := h n
    have hf := congrArg (adj'.homEquiv _ _).symm (extendAfter_f G' f n)
    rw [adj'.homEquiv_naturality_right_symm, adj'.homEquiv_naturality_left_symm] at hf
    have he : (adj.homEquiv _ _).symm ((adj'.homEquiv _ _).symm ((extendAfter G' f).f (n : ℤ)) ≫
        (extendAfter G g).f (n : ℤ)) ≫ (M.extendXIso emb (i := n) rfl).hom =
          E.map (E'.map (K.extendXIso emb (i := n) rfl).hom) ≫
            (adj.homEquiv _ _).symm ((adj'.homEquiv _ _).symm (f.f n) ≫ g.f n) := by
      rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_left_symm]
      apply congrArg
      rw [Category.assoc, extendAfter_f, ← Category.assoc, hf, Category.assoc]
    have : IsIso ((adj.homEquiv _ _).symm ((adj'.homEquiv _ _).symm ((extendAfter G' f).f (n : ℤ)) ≫
        (extendAfter G g).f (n : ℤ)) ≫ (M.extendXIso emb (i := n) rfl).hom) := he ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (M.extendXIso emb (i := n) rfl).hom
  · have h₁ := K.isZero_extend_X emb i (fun n hn => hi ⟨n, hn⟩)
    have h₂ := M.isZero_extend_X emb i (fun n hn => hi ⟨n, hn⟩)
    exact ⟨0, (E.map_isZero (E'.map_isZero h₁)).eq_of_src _ _, h₂.eq_of_src _ _⟩

end Extend

section Modules

variable {B : Type u} [CommRing B] (s : B)

local notation "πB" => Ideal.Quotient.mk (Ideal.span (singleton s : Set B))

/-- A surjection with kernel sN presents ordinary reduction. -/
theorem reduction_isIso {N : ModuleCat.{u + 1} B} {N' : ModuleCat.{u + 1} (B ⧸ Ideal.span {s})}
    (y : N ⟶ (res πB).obj N') (hy : Function.Surjective y.hom)
    (hk : ∀ x, y.hom x = 0 → ∃ z, s • z = x) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} πB).homEquiv _ _).symm y) := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} πB
  let g := (adj.homEquiv _ _).symm y
  have hg (x) : g.hom ((adj.unit.app N).hom x) = y.hom x :=
    ConcreteCategory.congr_hom ((adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ y)) x
  refine (ConcreteCategory.isIso_iff_bijective g).mpr ⟨?_, fun z => ?_⟩
  · refine (injective_iff_map_eq_zero g.hom).mpr fun z hz => ?_
    obtain ⟨x, rfl⟩ := unit_surjective s N z
    exact (unit_eq_zero s N x).mpr (hk x ((hg x).symm.trans hz))
  · obtain ⟨x, hx⟩ := hy z
    exact ⟨_, (hg x).trans hx⟩

variable {A : Type u} [CommRing A] (σ : A →+* B)

private theorem of_unit {A B k : Type u} [CommRing A] [CommRing B] [CommRing k] [Algebra A B]
    [Algebra A k] [Algebra B k] [IsScalarTower A B k] {M N : Type (u + 1)} [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] [Module B N] [Module k N] [IsScalarTower A k N]
    [IsScalarTower B k N] [IsScalarTower A B N] (φ : M →ₗ[A] N) (ψ : (B ⊗[A] M) →ₗ[B] N)
    (h : ∀ x, ψ (1 ⊗ₜ x) = φ x) (hφ : IsBaseChange k φ) (g : (k ⊗[B] (B ⊗[A] M)) → N)
    (ha : ∀ x y, g (x + y) = g x + g y) (hg : ∀ a x, g (a ⊗ₜ x) = a • ψ x) :
    Function.Bijective g := by
  have hψ : IsBaseChange k ψ := by
    refine IsBaseChange.of_comp (TensorProduct.isBaseChange A M B) ?_
    convert hφ using 1
    exact LinearMap.ext h
  have he : g = hψ.equiv := funext fun x => by
    induction x with
    | tmul a x => rw [hg, hψ.equiv_tmul]
    | add x y hx hy => rw [ha, map_add, hx, hy]
  rw [he]
  exact hψ.equiv.bijective

/-- A map of base change modules over A → B → B/s is recovered by extending the
scalars in two steps. -/
theorem baseChange_isIso {M : ModuleCat.{u + 1} A} {N : ModuleCat.{u + 1} B}
    {N' : ModuleCat.{u + 1} (B ⧸ Ideal.span {s})} (c : M ⟶ (res σ).obj N) (y : N ⟶ (res πB).obj N')
    (h : letI := ((πB).comp σ).toAlgebra; letI := Module.compHom N' ((πB).comp σ)
      haveI : IsScalarTower A (B ⧸ Ideal.span {s}) N' := .of_algebraMap_smul fun _ _ => rfl
      ∃ φ : M →ₗ[A] N', (∀ x, φ x = y.hom (c.hom x)) ∧ IsBaseChange (B ⧸ Ideal.span {s}) φ) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} πB).homEquiv _ _).symm
      (((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} σ).homEquiv _ _).symm c ≫ y)) := by
  let := σ.toAlgebra
  let := ((πB).comp σ).toAlgebra
  let := Module.compHom N' ((πB).comp σ)
  let := Module.compHom N' πB
  have h₁ : @IsScalarTower A (B ⧸ Ideal.span {s}) N' Algebra.toSMul _ _ :=
    .of_algebraMap_smul fun _ _ => rfl
  have h₂ : @IsScalarTower A B (B ⧸ Ideal.span {s}) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq' rfl
  have h₃ : @IsScalarTower B (B ⧸ Ideal.span {s}) N' Algebra.toSMul _ _ :=
    .of_algebraMap_smul fun _ _ => rfl
  have h₄ : IsScalarTower A B N' := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φ, hφ, hb⟩ := h
  let c' := ((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} σ).homEquiv _ _).symm c
  let ψ : (B ⊗[A] M) →ₗ[B] N' := y.hom ∘ₗ c'.hom
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  refine of_unit (k := B ⧸ Ideal.span {s}) φ ψ (fun x => ?_) hb _ (map_add _)
    fun a x => ?_
  · refine Eq.trans (congrArg y.hom ?_) (hφ x).symm
    exact one_smul B (c.hom x)
  · rfl

end Modules

end Masullo.ADIV.PrimeComparison.CechCochains
