module

public import Masullo.PartII.Chapter2.Globalisation.AffineForms
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import Masullo.PartII.Chapter2.Globalisation.EtaleAcyclicity
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import StacksFrontier.RingTheory.DeRham.PolynomialHomotopy

/-! # Étale descent for relative forms on affine charts -/

noncomputable section
namespace Masullo.PartII.Chapter2.Basis

universe u
open AlgebraicGeometry CategoryTheory Limits Opposite KaehlerDifferential
open Masullo.Foundations.ChartSite (affineEtaleRings)
open Masullo.ADIV
open ADIV.PrimeComparison.CrystallineTower.Finite
open scoped TensorProduct
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] HasDerivedCategory.standard

local notation "Forms" S:arg R:arg n:arg => (⋀[R]^(n) (Ω[R⁄S]))

section
variable {S R T : Type u} [CommRing S] [CommRing R] [CommRing T] [Algebra S R] [Algebra S T]

private theorem formsBaseChange (g : R →ₐ[S] T) (hg : g.toRingHom.Etale) (n : ℕ) :
    letI := g.toAlgebra
    ∃ e : T ⊗[R] Forms S R n ≃ₗ[T] Forms S T n,
      ∀ b x, e (b ⊗ₜ[R] x) = b • (show Forms S T n from (formsMap g).f n x) := by
  let := g.toAlgebra
  have : IsScalarTower S R T := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  let := hg.toAlgebra
  have h : IsBaseChange T (mapExteriorPower S R T n) :=
    DeRhamBaseChange.isBaseChange_exteriorPower (isBaseChange_of_formallyEtale S R T)
      _ (mapExteriorPower_ιMulti S R T n)
  have hm : (formsMap g).f n = ModuleCat.ofHom ((mapExteriorPower S R T n).restrictScalars S) := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := S) (D S R)
      (span_range_derivation S R) n) ?_
    rintro _ ⟨x,rfl⟩
    refine (formsMap_wedge g x).trans ?_
    change _ = mapExteriorPower S R T n
      (x 0 • exteriorPower.ιMulti R n (fun i => D S R (x i.succ)))
    rw [map_smul, mapExteriorPower_ιMulti, ← algebraMap_smul T]
    simp only [map_D]
    rfl
  refine ⟨h.equiv, fun b x => ?_⟩
  rw [hm]
  exact h.equiv_tmul b x

private theorem forms_projective (S R : Type u) [CommRing S] [CommRing R]
    [Algebra S R] [Algebra.Smooth S R] (q : ℕ) :
    Module.Finite R (Forms S R q) ∧ Module.Projective R (Forms S R q) := by
  have : Module.Projective R Ω[R⁄S] := Algebra.FormallySmooth.projective_kaehlerDifferential
  obtain ⟨n, p, i, _, _, hi⟩ := Module.Finite.exists_comp_eq_id_of_projective R Ω[R⁄S]
  refine ⟨inferInstance, Module.Projective.of_split (exteriorPower.map q i)
    (exteriorPower.map q p) ?_⟩
  rw [← exteriorPower.map_comp, hi, exteriorPower.map_id]
end

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
local notation "B₀" => (A ⧸ G.I)
local notation "Λ" => affineEtaleRings X
local notation "RingOf" W:arg => etaleAlgebra f (unop W)
local notation "Row" q:arg => HomologicalComplex.X (chartFormsNat f) q

section
variable {U V : X.AffineEtaleᵒᵖ} (g : U ⟶ V) (q : ℕ)

private theorem etale_pullback :
    letI := (etaleAlgebraMap f g.unop).hom.toAlgebra
    ∃ e : (RingOf V) ⊗[RingOf U] Forms B₀ (RingOf U) q ≃ₗ[RingOf V] Forms B₀ (RingOf V) q,
      ∀ b x, e (b ⊗ₜ[RingOf U] x) = b • (show Forms B₀ (RingOf V) q from (Row q).map g x) := by
  have h : Etale ((Scheme.AffineEtale.Spec X).map g.unop).left := inferInstance
  have h' := (HasRingHomProperty.Spec_iff (P := @Etale) (φ := g.unop.left.unop)).mp h
  exact formsBaseChange (etaleAlgebraMap f g.unop).hom h' q

private theorem forms_smul (b : RingOf U) (x : Forms B₀ (RingOf U) q) :
    (Row q).map g (b • x) =
      (etaleAlgebraMap f g.unop).hom b • (show Forms B₀ (RingOf V) q from (Row q).map g x) := by
  let := (etaleAlgebraMap f g.unop).hom.toAlgebra
  obtain ⟨e, he⟩ := etale_pullback f g q
  have ht : (1 : RingOf V) ⊗ₜ[RingOf U] (b • x) =
      (etaleAlgebraMap f g.unop).hom b ⊗ₜ[RingOf U] x := by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  exact (one_smul (RingOf V) (show Forms B₀ (RingOf V) q from (Row q).map g (b • x))).symm.trans
    ((he 1 _).symm.trans ((congrArg e ht).trans (he _ _)))

end

private def formsModules (q : ℕ) : PresheafOfModulesOfCommRing.{u} (Λ) :=
  let P := (Row q) ⋙ forget₂ (ModuleCat B₀) AddCommGrpCat
  let R := (Λ) ⋙ forget₂ CommRingCat RingCat
  letI (U : X.AffineEtaleᵒᵖ) : Module (R.obj U) (P.obj U) :=
    inferInstanceAs (Module (RingOf U) (Forms B₀ (RingOf U) q))
  PresheafOfModules.ofPresheaf (R := R) P (fun _ _ g => forms_smul f g q)

private theorem formsModules_cartesian (q : ℕ) {U V : X.AffineEtaleᵒᵖ} (g : U ⟶ V) :
    IsIso (chartPullback (Λ) (formsModules f q) g) := by
  let := (etaleAlgebraMap f g.unop).hom.toAlgebra
  obtain ⟨l, hl⟩ := etale_pullback f g q
  let e : (ModuleCat.extendScalars ((Λ).map g).hom).obj ((formsModules f q).obj U) ≅
      (formsModules f q).obj V := l.toModuleIso
  have he : chartPullback (Λ) (formsModules f q) g = e.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    have h := chartPullback_one_tmul (Λ) (formsModules f q) g x
    rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at h
    exact h.trans ((hl 1 x).trans (one_smul _ _)).symm
  rw [he]
  infer_instance

private theorem formsModules_finiteCartesian (q : ℕ) : FiniteCartesian (Λ) (formsModules f q) := by
  refine ⟨fun U => ?_, fun g => formsModules_cartesian f q g⟩
  have : Algebra.Smooth B₀ (RingOf U) := etaleAlgebra_smooth f U.unop
  exact forms_projective B₀ (RingOf U) q

local notation "T₀" => Functor.obj (Functor.whiskeringRight (Scheme.AffineEtale X)ᵒᵖ _ _)
  (ModuleCat.restrictScalars (Ideal.Quotient.mk G.I))

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. Each degree of the affine
complex of relative forms is an acyclic sheaf for the inclusion into
presheaves on the affine étale site. -/
public theorem forms_acyclic (i : ℤ) :
    let J := Scheme.AffineEtale.topology X
    let M := ((T₀).mapCochainComplexPlus.obj (chartForms f)).obj.X i
    IsIso ((sheafificationAdjunction J _).unit.app M) ∧
      (sheafToPresheaf J (ModuleCat.{u} A)).rightAcyclic
        ((presheafToSheaf J (ModuleCat.{u} A)).obj M) := by
  let J := Scheme.AffineEtale.topology X
  let U := sheafToPresheaf J (ModuleCat.{u} A)
  let L := presheafToSheaf J (ModuleCat.{u} A)
  let e := ComplexShape.embeddingUpNat
  by_cases hi : ∃ n, e.f n = i
  · obtain ⟨n, hn⟩ := hi
    let a := (T₀).mapIso ((chartFormsNat f).extendXIso e hn)
    have h := finiteCartesian_acyclic ((T₀).obj (Row n)) (formsModules f n)
      (formsModules_finiteCartesian f n) (Iso.refl _)
    exact ⟨(NatTrans.isIso_app_iff_of_iso _ a).mpr h.1,
      U.rightAcyclic.prop_of_iso (L.mapIso a.symm) h.2⟩
  · have hz := (T₀).map_isZero ((chartFormsNat f).isZero_extend_X e i
      (fun n he => hi ⟨n, he⟩))
    have hi := L.map_isZero hz
    let W := (T₀).obj (((chartFormsNat f).extend e).X i)
    have : Injective (L.obj W) := hi.injective
    exact ⟨hz.isIso (U.map_isZero hi) _, U.rightAcyclic_of_injective (L.obj W)⟩

end Masullo.PartII.Chapter2.Basis
