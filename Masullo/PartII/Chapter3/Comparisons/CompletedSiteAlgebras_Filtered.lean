module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Strings
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_SmallComplex
import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Filtered families of quasi-isomorphisms, on elements

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (proof). Let all the transition maps of a family of
complexes be quasi-isomorphisms, and let every element of a target come from the family, with two
elements identified only after a transition. Then each member is quasi-isomorphic to the target.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open PrimewiseComparisonUncompleted

universe u v w

section Elements
variable {R : Type u} [Ring R]

private theorem short_lifts {S S' : ShortComplex (ModuleCat.{v} R)} (φ : S ⟶ S')
    (h : ShortComplex.QuasiIso φ) :
    (∀ x : S.X₂, S.g.hom x = 0 → ∀ y : S'.X₁, S'.f.hom y = φ.τ₂.hom x →
      ∃ z : S.X₁, S.f.hom z = x) ∧
    ∀ y : S'.X₂, S'.g.hom y = 0 → ∃ (x : S.X₂) (z : S'.X₁), S.g.hom x = 0 ∧
      φ.τ₂.hom x + S'.f.hom z = y := by
  let γ : ShortComplex.LeftHomologyMapData φ S.moduleCatLeftHomologyData
    S'.moduleCatLeftHomologyData := default
  let κ : LinearMap.ker S.g.hom →ₗ[R] LinearMap.ker S'.g.hom := γ.φK.hom
  have hk (x : LinearMap.ker S.g.hom) : (κ x).val = φ.τ₂.hom x.val :=
    ConcreteCategory.congr_hom γ.commi (show S.moduleCatLeftHomologyData.K from x)
  have hp (x : LinearMap.ker S.g.hom) : γ.φH.hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (κ x) :=
    ConcreteCategory.congr_hom γ.commπ (show S.moduleCatLeftHomologyData.K from x)
  have hb := (ConcreteCategory.isIso_iff_bijective _).mp (γ.quasiIso_iff.mp h)
  constructor
  · intro x hx y hy
    have h0 : γ.φH.hom (Submodule.Quotient.mk ⟨x, hx⟩) = 0 := by
      rw [hp]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, Subtype.ext (hy.trans (hk ⟨x, hx⟩).symm)⟩
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp
      (hb.1 (h0.trans (map_zero γ.φH.hom).symm))
    exact ⟨z, congrArg Subtype.val hz⟩
  · intro y hy
    obtain ⟨c, hc⟩ := hb.2 (Submodule.Quotient.mk ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp ((hp x).symm.trans hc).symm
    refine ⟨x.val, z, x.property, ?_⟩
    have hz' : S'.f.hom z = y - (κ x).val := congrArg Subtype.val hz
    rw [hz', hk, add_sub_cancel]

/-- A filtered family of quasi-isomorphisms, tested on elements of the target. -/
theorem filtered_quasiIso {P : Type w} [Category* P]
    (K : P ⥤ CochainComplex (ModuleCat.{v} R) ℕ) (Y : CochainComplex (ModuleCat.{v} R) ℕ)
    (s : ∀ V, K.obj V ⟶ Y) (hs : ∀ {V V' : P} (g : V ⟶ V'), K.map g ≫ s V' = s V)
    (hq : ∀ {V V' : P} (g : V ⟶ V'), QuasiIso (K.map g))
    (lift : ∀ (n : ℕ) (V : P) (y : Y.X n), ∃ (V' : P) (_ : V ⟶ V') (x : (K.obj V').X n),
      ((s V').f n).hom x = y)
    (zero : ∀ (n : ℕ) (V : P) (x : (K.obj V).X n), ((s V).f n).hom x = 0 →
      ∃ (V' : P) (g : V ⟶ V'), ((K.map g).f n).hom x = 0) (V : P) : QuasiIso (s V) := by
  have hc {C D : CochainComplex (ModuleCat.{v} R) ℕ} (g : C ⟶ D) (i j : ℕ) (x : C.X i) :
      (D.d i j).hom ((g.f i).hom x) = (g.f j).hom ((C.d i j).hom x) :=
    ConcreteCategory.congr_hom (g.comm i j) x
  have hm {V₀ V₁ V₂ : P} (g : V₀ ⟶ V₁) (h : V₁ ⟶ V₂) (n : ℕ) (x : (K.obj V₀).X n) :
      ((K.map (g ≫ h)).f n).hom x = ((K.map h).f n).hom (((K.map g).f n).hom x) := by
    rw [K.map_comp]
    rfl
  have ht {V₀ V₁ : P} (g : V₀ ⟶ V₁) (n : ℕ) (x : (K.obj V₀).X n) :
      ((s V₁).f n).hom (((K.map g).f n).hom x) = ((s V₀).f n).hom x := by
    rw [← hs g]
    rfl
  have hl {V₀ V₁ : P} (g : V₀ ⟶ V₁) (n : ℕ) :=
    short_lifts _ ((quasiIsoAt_iff' (K.map g) _ n _ rfl rfl).mp
      ((hq g).quasiIsoAt n))
  refine SmallModel.quasiIso_of_lifts (s V) ?_ ?_
  · intro n x hx y hy
    obtain ⟨V₁, g, y₁, rfl⟩ := lift _ V y
    obtain ⟨V₂, h, hz⟩ := zero n V₁
      ((((K.obj V₁).d _ n).hom y₁) - ((K.map g).f n).hom x) (by
        rw [map_sub, ht, ← hy, hc, sub_self])
    rw [map_sub, sub_eq_zero] at hz
    refine (hl (g ≫ h) n).1 x hx (((K.map h).f _).hom y₁) ?_
    exact (hc (K.map h) _ n y₁).trans (hz.trans (hm g h n x).symm)
  · intro n y hy
    obtain ⟨V₁, g, y₁, rfl⟩ := lift n V y
    obtain ⟨V₂, h, hz⟩ := zero _ V₁ (((K.obj V₁).d n _).hom y₁) ((hc (s V₁) _ _ y₁).symm.trans hy)
    obtain ⟨x, z, hx, hxz⟩ := (hl (g ≫ h) n).2 (((K.map h).f n).hom y₁)
      ((hc (K.map h) _ _ y₁).trans hz)
    refine ⟨x, ((s V₂).f _).hom z, hx, ?_⟩
    have e := congrArg ((s V₂).f n).hom hxz
    rw [map_add] at e
    rw [hc, ← ht (g ≫ h) n x, ← ht h n y₁]
    exact e

end Elements

section Raise
variable {A : Type u} [CommRing A] (b p : A)

local notation "W" => projectionLift A

private theorem raise_kernel (M : ModuleCat.{u} A) : LinearMap.ker (toFibre b p M) ≤
    LinearMap.ker (toFibre b p ((W).obj M) ∘ₗ
      (ULift.moduleEquiv (R := A) (M := M)).symm.toLinearMap) := fun x hx => by
  obtain ⟨y, z, hyz⟩ := (toFibre_zero b p M x).mp hx
  exact (toFibre_zero b p ((W).obj M) _).mpr ⟨ULift.up y, ULift.up z, congrArg ULift.up hyz⟩

private def raiseAt (M : ModuleCat.{u} A) :
    (fibre b p).obj M →ₗ[A] (fibre b p).obj ((W).obj M) :=
  (Submodule.liftQ _ _ (raise_kernel b p M)) ∘ₗ
    (LinearMap.quotKerEquivOfSurjective _ (toFibre_surjective b p M)).symm.toLinearMap

private theorem raiseAt_mk (M : ModuleCat.{u} A) (x : M) :
    raiseAt b p M (toFibre b p M x) = toFibre b p ((W).obj M) (ULift.up x) := by
  have h : (LinearMap.quotKerEquivOfSurjective _ (toFibre_surjective b p M)).symm
      (toFibre b p M x) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).mpr rfl
  exact congrArg (Submodule.liftQ _ _ (raise_kernel b p M)) h

private def raiseFibre : fibre.{u,u} b p ⋙ W ⟶ W ⋙ fibre b p where
  app M := ModuleCat.ofHom ((raiseAt b p M) ∘ₗ (ULift.moduleEquiv (R := A)).toLinearMap)
  naturality M M' g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x⟩ := x
    obtain ⟨x, rfl⟩ := toFibre_surjective b p M x
    have h₁ : raiseAt b p M' (((fibre b p).map g).hom (toFibre b p M x)) =
        toFibre b p ((W).obj M') (ULift.up (g.hom x)) :=
      (congrArg (raiseAt b p M') (toFibre_natural b p g x)).trans (raiseAt_mk b p M' _)
    have h₂ : ((fibre b p).map ((W).map g)).hom (raiseAt b p M (toFibre b p M x)) =
        toFibre b p ((W).obj M') (ULift.up (g.hom x)) :=
      (congrArg ((fibre b p).map ((W).map g)).hom (raiseAt_mk b p M x)).trans
        (toFibre_natural b p ((W).map g) (ULift.up x))
    exact h₁.trans h₂.symm

private theorem raiseFibre_isIso : IsIso (raiseFibre b p) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun M => ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · refine (injective_iff_map_eq_zero ((raiseFibre b p).app M).hom).mpr fun x hx => ?_
    obtain ⟨x⟩ := x
    obtain ⟨x, rfl⟩ := toFibre_surjective b p M x
    obtain ⟨y, z, h⟩ := (toFibre_zero b p ((W).obj M) _).mp ((raiseAt_mk b p M x).symm.trans hx)
    exact congrArg ULift.up ((toFibre_zero b p M x).mpr ⟨y.down, z.down, congrArg ULift.down h⟩)
  · intro y
    obtain ⟨y, rfl⟩ := toFibre_surjective b p _ y
    exact ⟨ULift.up (toFibre b p M y.down), raiseAt_mk b p M y.down⟩

/-- A quasi-isomorphism on ordinary fibres is preserved on raising the universe. -/
theorem fibre_raise {X Y : CosimplicialObject (ModuleCat.{u} A)} (g : X ⟶ Y)
    (h : QuasiIso ((alternatingCofaceMapComplex _).map (Functor.whiskerRight g (fibre b p)))) :
    QuasiIso ((alternatingCofaceMapComplex _).map
      (Functor.whiskerRight (Functor.whiskerRight g W) (fibre b p))) := by
  have : (W).Additive := inferInstanceAs (ModuleCat.uliftFunctor.{u+1,u} A).Additive
  have : (W).PreservesHomology := by
    have : PreservesFiniteLimits (W) :=
      inferInstanceAs (PreservesFiniteLimits (ModuleCat.uliftFunctor.{u+1,u} A))
    have : PreservesFiniteColimits (W) :=
      inferInstanceAs (PreservesFiniteColimits (ModuleCat.uliftFunctor.{u+1,u} A))
    infer_instance
  have hw := (alternating_map_iff W (Functor.whiskerRight g (fibre b p))).mpr
    (HomologicalComplex.quasiIso_map_of_preservesHomology _ W)
  have := raiseFibre_isIso b p
  let e := asIso (raiseFibre b p)
  let T := alternatingCofaceMapComplex (ModuleCat.{u+1} A)
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (T.mapIso (Functor.isoWhiskerLeft X e)) (T.mapIso (Functor.isoWhiskerLeft Y e)) ?_)).mp hw
  refine (T.map_comp _ _).symm.trans (Eq.trans ?_ (T.map_comp _ _))
  exact congrArg T.map (NatTrans.ext (funext fun a => (e.hom.naturality (g.app a)).symm))

end Raise

end Masullo.ADIV.CompletedSiteAlgebras
