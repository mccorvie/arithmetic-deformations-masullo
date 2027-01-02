module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_BaseChange
import TauCeti.RingTheory.AdicCompletion.Sup
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Change of the ideal used before extension to the period ring

After extension and completion at the target, the maps from the original
coefficients determine the comparison uniquely. This compares the h-adic
extension and the joint (p,h)-adic extension without inverting either p or μ.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource

open CategoryTheory Masullo.ADII.Scholze.ToricNerve JacksonLog
open scoped TensorProduct

variable {S B : Type} [CommRing S] [CommRing B] {f : S →+* B} {I : Ideal B}

/-- Scalar map factored through an adic completion whose ideal maps into
the ideal of completion on the target. -/
structure Extension (f : S →+* B) (I : Ideal B) where
  J : Ideal S
  fg : J.FG
  β : AdicCompletion J S →+* B
  comp : β.comp (algebraMap S (AdicCompletion J S)) = f
  le : J.map f ≤ I

namespace Extension

variable (u v : Extension f I)

local notation "D" => AdicCompletion u.J S

/-- Complete coefficients before extending scalars. -/
@[expose] def first : ModuleCat.{0} S ⥤ ModuleCat.{0} D where
  obj M := ModuleCat.of D (AdicCompletion u.J M)
  map a := ModuleCat.ofHom (AdicCompletion.map u.J a.hom)
  map_id M := congrArg ModuleCat.ofHom (AdicCompletion.map_id u.J M)
  map_comp a b := congrArg ModuleCat.ofHom (AdicCompletion.map_comp u.J a.hom b.hom).symm

/-- The completed extension with this intermediate completion. -/
@[expose] def change : ModuleCat.{0} S ⥤ ModuleCat.{0} B :=
  u.first ⋙ ModuleCat.extendScalars u.β ⋙ complete I

/-- The inclusion of coefficients before the two completions. -/
@[expose] def image (M : ModuleCat.{0} S) (x : M) : u.change.obj M :=
  letI := u.β.toAlgebra
  AdicCompletion.of I (B ⊗[D] AdicCompletion u.J M) (1 ⊗ₜ[D] AdicCompletion.of u.J M x)

theorem map_image {M N : ModuleCat.{0} S} (a : M ⟶ N) (x : M) :
    u.change.map a (u.image M x) = u.image N (a x) := by
  let := u.β.toAlgebra
  change AdicCompletion.map I ((AdicCompletion.map u.J a.hom).baseChange B)
    (AdicCompletion.of I _ (1 ⊗ₜ[D] AdicCompletion.of u.J M x)) =
      AdicCompletion.of I _ (1 ⊗ₜ[D] AdicCompletion.of u.J N (a.hom x))
  rw [AdicCompletion.map_of, LinearMap.baseChange_tmul, AdicCompletion.map_of]

theorem complete_change (fg : I.FG) (M : ModuleCat.{0} S) :
    IsAdicComplete I (u.change.obj M) := by
  let := u.β.toAlgebra
  exact AdicCompletion.isAdicComplete (M := B ⊗[D] AdicCompletion u.J M) fg

/-- Maps to complete modules correspond to maps out of the original
coefficients, with scalars restricted along the same map f. -/
def hom (fg : I.FG) (M : ModuleCat.{0} S) (N : ModuleCat.{0} B) [IsAdicComplete I N] :
    (u.change.obj M ⟶ N) ≃ (M ⟶ (ModuleCat.restrictScalars f).obj N) := by
  letI := u.β.toAlgebra
  letI := f.toAlgebra
  letI := Module.compHom N (algebraMap D B)
  letI := Module.compHom N (algebraMap S B)
  have : IsScalarTower S B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower D B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower S D N := IsScalarTower.of_algebraMap_smul fun a n =>
    congrArg (· • n) (RingHom.congr_fun u.comp a)
  have : IsAdicComplete u.J N :=
    (IsAdicComplete.map_algebraMap_iff u.J N («S» := B)).mp
      (IsAdicComplete.of_fg_le (u.fg.map f) u.le)
  let j : N ≃ₗ[D] AdicCompletion u.J N :=
    { __ := AdicCompletion.ofLinearEquiv u.J N
      map_smul' := AdicCompletion.of_smul u.fg }
  let r : (AdicCompletion u.J M →ₗ[D] N) ≃ (M →ₗ[S] N) :=
    Equiv.ofBijective (fun g => (g.restrictScalars S).comp (AdicCompletion.of u.J M)) (by
      constructor
      · intro g h e
        have a := completion_ext u.J u.fg (f := g.restrictScalars S) (g := h.restrictScalars S)
          (LinearMap.congr_fun e)
        exact LinearMap.ext fun x => LinearMap.congr_fun a x
      · intro g
        refine ⟨j.symm.toLinearMap.comp (AdicCompletion.map u.J g), LinearMap.ext fun m => ?_⟩
        change j.symm (AdicCompletion.map u.J g (AdicCompletion.of u.J M m)) = g m
        rw [AdicCompletion.map_of]
        exact j.symm_apply_apply _)
  let e : (u.change.obj M →ₗ[B] N) ≃ (M →ₗ[S] N) :=
    (restrictCompletion I fg).trans ((LinearMap.liftBaseChangeEquiv B).symm.toEquiv.trans r)
  exact (ModuleCat.homEquiv (M := u.change.obj M) (N := N)).trans
    (e.trans (ModuleCat.homEquiv (M := M) (N := (ModuleCat.restrictScalars f).obj N)).symm)

theorem hom_apply (fg : I.FG) {M : ModuleCat.{0} S} {N : ModuleCat.{0} B}
    [IsAdicComplete I N] (g : u.change.obj M ⟶ N) (x : M) :
    u.hom fg M N g x = (show (ModuleCat.restrictScalars f).obj N from g (u.image M x)) := by
  rfl

/-- A map out of the completed extension is determined by the original coefficients. -/
theorem ext_change (fg : I.FG) {M : ModuleCat.{0} S} {N : ModuleCat.{0} B}
    [IsAdicComplete I N] {g h : u.change.obj M ⟶ N}
    (w : ∀ x : M, g (u.image M x) = h (u.image M x)) : g = h := by
  apply (u.hom fg M N).injective
  exact ModuleCat.hom_ext (LinearMap.ext fun x => w x)

/-- The map in the direction determined by the two structural maps. -/
def compare (fg : I.FG) (M : ModuleCat.{0} S) : u.change.obj M ⟶ v.change.obj M :=
  have := v.complete_change fg M
  (u.hom fg M _).symm (v.hom fg M _ (𝟙 _))

theorem compare_image (fg : I.FG) (M : ModuleCat.{0} S) (x : M) :
    u.compare v fg M (u.image M x) = v.image M x := by
  have := v.complete_change fg M
  have he := (u.hom fg M _).apply_symm_apply (v.hom fg M _ (𝟙 _))
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) x

private theorem back_forth (fg : I.FG) (M : ModuleCat.{0} S) :
    u.compare v fg M ≫ v.compare u fg M = 𝟙 _ := by
  have := u.complete_change fg M
  apply u.ext_change fg
  intro x
  change v.compare u fg M (u.compare v fg M (u.image M x)) = u.image M x
  rw [compare_image, compare_image]

/-- The natural comparison for any two allowed intermediate ideals. -/
def comparison (fg : I.FG) : u.change ≅ v.change :=
  NatIso.ofComponents (fun M =>
    ⟨u.compare v fg M, v.compare u fg M, u.back_forth v fg M, v.back_forth u fg M⟩)
    (by
      intro M N a
      have := v.complete_change fg N
      apply u.ext_change fg
      intro x
      change u.compare v fg N (u.change.map a (u.image M x)) =
        v.change.map a (u.compare v fg M (u.image M x))
      rw [map_image, compare_image, compare_image, map_image])

theorem comparison_hom_image (fg : I.FG) (M : ModuleCat.{0} S) (x : M) :
    (u.comparison v fg).hom.app M (u.image M x) = v.image M x :=
  u.compare_image v fg M x

end Extension

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource
