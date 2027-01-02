module

public import Masullo.PartI.Chapter3.Absolute.QOmegaBridge

/-!
# Normalization of a cosimplicial algebra with twisted scalars

Paper: Complete I.3.5.2.2, p. 101. Restricting scalars on the
cosimplicial terms and on the normalized complex agree naturally.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear

open CategoryTheory Limits Opposite HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Scholze
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "Nerv" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1) ⋙ DerivedCategory.Q)
local notation "tw" D:max σ:max => (D ⋙ restrictAlg σ)

section
variable (ρ : Sh →+* Sh) (D : Nerv)

private theorem mem_succ (D : Nerv) (n : ℕ) (x : D.obj ⦋n+1⦌) :
    x ∈ normalizedTerm D (n+1) ↔ ∀ i : Fin (n+1), D.map (SimplexCategory.σ i) x = 0 := by
  simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

private theorem mem_twisted (n : ℕ) (x : D.obj ⦋n⦌) :
    (show (tw D ρ).obj ⦋n⦌ from x) ∈ normalizedTerm (tw D ρ) n ↔ x ∈ normalizedTerm D n := by
  cases n with
  | zero => rfl
  | succ n => exact (mem_succ (tw D ρ) n x).trans (mem_succ D n x).symm

private def term (n : ℕ) : (normalize (tw D ρ)).X n ≅ (ModuleCat.restrictScalars.{0} ρ).obj ((normalize D).X n) :=
  LinearEquiv.toModuleIso
    (show ↥(normalizedTerm (tw D ρ) n) ≃ₗ[Sh] ↥((ModuleCat.restrictScalars.{0} ρ).obj ((normalize D).X n)) from
    { toFun x := ⟨x.val, (mem_twisted ρ D n x.val).mp x.property⟩
      invFun x := ⟨x.val, (mem_twisted ρ D n x.val).mpr x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl })

private theorem d_val (n : ℕ) (x : (normalize D).X n) :
    ((normalize D).d n (n+1) x).val =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • D.map (SimplexCategory.δ i) x.val := by
  have hd : (normalize D).d n (n + 1) =
      ModuleCat.ofHom (X := (normalize D).X n) (Y := (normalize D).X (n+1))
        (differential D n) :=
    CochainComplex.of_d (fun j => ModuleCat.of Sh (normalizedTerm D j))
      (fun j => ModuleCat.ofHom (differential D j)) n
  rw [hd]
  have he (y : normalizedTerm D n) :
      (differential D n y).val =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val • D.map (SimplexCategory.δ i) y.val := by
    simp only [differential, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      Submodule.subtype_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  exact he x

/-- The chain map is the identity on the underlying elements. -/
def twistMap : normalize (tw D ρ) ⟶ ((ModuleCat.restrictScalars.{0} ρ).mapHomologicalComplex (.up ℕ)).obj (normalize D) :=
  CochainComplex.ofHom (fun n => (term ρ D n).hom) (fun n => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    symm
    exact (d_val D n ((term ρ D n).hom x)).trans (d_val (tw D ρ) n x).symm)

theorem twistMap_iso : IsIso (twistMap ρ D) := by
  have (n : ℕ) : IsIso ((twistMap ρ D).f n) := (term ρ D n).isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

theorem twistMap_val (n : ℕ) (x : (normalize (tw D ρ)).X n) :
    ((twistMap ρ D).f n x).val = x.val := by rfl

end

theorem twistMap_natural (ρ : Sh →+* Sh) {D E : Nerv} (f : D ⟶ E) :
    normalizeMap (Functor.whiskerRight f (restrictAlg ρ)) ≫ twistMap ρ E =
      twistMap ρ D ≫ ((ModuleCat.restrictScalars.{0} ρ).mapHomologicalComplex (.up ℕ)).map (normalizeMap f) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (normalizeMap_apply_val (Functor.whiskerRight f (restrictAlg ρ)) n x).trans
    (normalizeMap_apply_val f n ((twistMap ρ D).f n x)).symm

theorem frobenius_normalized {p : Nat.Primes} (F : Frobenius p) (A : Sm) :
    normalizeMap (F.toCosimplicialHom A) ≫ twistMap (qPow (p : ℕ)) (completedCommon p A) =
      F.normalizedMap A := by
  ext n : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext (fun x => Subtype.ext ?_)
  exact (normalizeMap_apply_val (F.toCosimplicialHom A) n x).trans
    (F.normalizedMap_apply_val A n x).symm

end Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear
