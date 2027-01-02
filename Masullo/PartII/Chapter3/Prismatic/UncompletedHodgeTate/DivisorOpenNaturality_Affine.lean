module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Extension
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Divisor
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
import Masullo.Foundations.ChartSite.FibreAcyclicity
import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.Connection
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.DifferentialForms
import StacksFrontier.LinearAlgebra.ExteriorPower.Localization
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.ModuleSheafAcyclicity
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.InjectiveModuleSheafAcyclicityAtMorphismUniverse
import StacksFrontier.CategoryTheory.Sites.Modules.ModuleSheavesAsConstantRingModules
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.CategoryTheory.Sites.Localization

/-! # Differential forms of the divisor fibre on smooth affine schemes

Complete, Part II, §II.3.1.3, p. 176. Étale base change of differential forms shows that the rule
`T ↦ Ω^j_{T_D/D}` is a quasi-coherent sheaf on the étale site of every smooth affine scheme. So its
associated étale sheaf has the same sections on smooth affine schemes, and no higher cohomology
there.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADIV
open Masullo.ADII.Scholze (smoothAlgebras)
open scoped AlgebraicGeometry TensorProduct
open KaehlerDifferential
local notation "Forms" k:arg L:arg j:arg => (⋀[L]^j (KaehlerDifferential k L))

section Algebra

variable {k k' L T : Type} [CommRing k] [CommRing k'] [CommRing L] [CommRing T]
  [Algebra k L] [Algebra k' T]

private theorem forms_ext (k L : Type) [CommRing k] [CommRing L] [Algebra k L] (j : ℕ)
    {N : Type} [AddCommGroup N] (f g : Forms k L j →+ N)
    (h : ∀ (t : L) (v : Fin j → L),
      f (t • exteriorPower.ιMulti L j (fun i => D k L (v i))) =
      g (t • exteriorPower.ιMulti L j (fun i => D k L (v i)))) : f = g := by
  suffices f.toIntLinearMap = g.toIntLinearMap from AddMonoidHom.ext (LinearMap.congr_fun this)
  refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ)
    (D k L) (span_range_derivation k L) j) ?_
  rintro _ ⟨x, rfl⟩
  exact h (x 0) (fun i => x i.succ)

end Algebra

section Etale

variable {k L T B C : Type} [CommRing k] [CommRing L] [CommRing T] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] [Algebra L B] [Algebra T C]
    [Algebra L T] [Algebra B C] [Algebra L C] [IsScalarTower L B C] [IsScalarTower L T C]
    [IsScalarTower k B C] [Algebra.IsPushout L T B C]

private theorem cancel_tensor (L T : Type) [CommRing L] [CommRing T]
    [Algebra L T] [Algebra L B] [Algebra L C] [Algebra T C] [IsScalarTower L T C]
    [IsScalarTower L B C] [Algebra.IsPushout L T B C]
    {M N : Type} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module C N]
    (e : C ⊗[B] M ≃ₗ[C] N) :
    letI := Module.compHom M (algebraMap L B)
    letI := Module.compHom N (algebraMap T C)
    ∃ a : T ⊗[L] M ≃ₗ[T] N,
      ∀ t x, a (t ⊗ₜ[L] x) = t • e (1 ⊗ₜ[B] x) := by
  let := Module.compHom M (algebraMap L B)
  let := Module.compHom N (algebraMap T C)
  let : IsScalarTower L B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower T C N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let a := (Algebra.IsPushout.cancelBaseChange L T B C M).symm ≪≫ₗ e.restrictScalars T
  refine ⟨a, fun t x => ?_⟩
  have h : a ((1 : T) ⊗ₜ[L] x) = e (1 ⊗ₜ[B] x) := by
    exact congrArg e ((LinearEquiv.symm_apply_eq _).mpr
      (Algebra.IsPushout.cancelBaseChange_tmul L T B C M x).symm)
  rw [← h, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Base change for a map specified on differential symbols. In the pushout
of `L → T` along `L → B`, the extension `B → C` is again étale. -/
private theorem etale_forms (hf : (algebraMap L T).Etale)
    (j : ℕ) (u : Forms k B j →ₗ[k] Forms k C j)
    (hu : ∀ (t : B) (v : Fin j → B), u (t • exteriorPower.ιMulti B j (fun i => D k B (v i))) =
      algebraMap B C t • exteriorPower.ιMulti C j (fun i => D k C (algebraMap B C (v i)))) :
    letI := Module.compHom (Forms k B j) (algebraMap L B)
    letI := Module.compHom (Forms k C j) (algebraMap T C)
    ∃ e : T ⊗[L] (Forms k B j) ≃ₗ[T] Forms k C j,
      ∀ t x, e (t ⊗ₜ[L] x) = t • u x := by
  have hg := RingHom.Etale.isStableUnderBaseChange L T B C hf
  have : Algebra.Etale B C := RingHom.etale_algebraMap.mp hg
  let ψ := IsLocalization.exteriorPowerMap C (KaehlerDifferential.map k k B C) j
  have hψ : IsBaseChange C ψ :=
    DeRhamBaseChange.isBaseChange_exteriorPower (isBaseChange_of_formallyEtale k B C)
      _ (IsLocalization.exteriorPowerMap_ιMulti C (KaehlerDifferential.map k k B C) j)
  have e : u.toAddMonoidHom = ψ.toAddMonoidHom := by
    apply forms_ext k B j
    intro t v
    change u _ = ψ _
    rw [hu]
    dsimp only [ψ]
    rw [map_smul, IsLocalization.exteriorPowerMap_ιMulti]
    simp only [KaehlerDifferential.map_D, IsScalarTower.algebraMap_smul]
  obtain ⟨a, ha⟩ := cancel_tensor (B := B) (C := C) L T hψ.equiv
  let := Module.compHom (Forms k C j) (algebraMap T C)
  refine ⟨a, fun t x => (ha t x).trans ?_⟩
  rw [IsBaseChange.equiv_tmul, one_smul]
  exact congrArg (fun y : Forms k C j => t • y) (DFunLike.congr_fun e.symm x)

end Etale

section BaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {k D L T : Type} [CommRing k] [CommRing D] [CommRing L] [CommRing T]
    [Algebra k D] [Algebra k L] [Algebra k T]

private theorem divisor_cartesian (f : L →ₐ[k] T) (hf : f.toRingHom.Etale)
    (j : ℕ) (u : Forms D (D ⊗[k] L) j →ₗ[D] Forms D (D ⊗[k] T) j)
    (hu : let g := Algebra.TensorProduct.map (AlgHom.id D D) f
      ∀ (t : D ⊗[k] L) (v : Fin j → D ⊗[k] L),
        u (t • exteriorPower.ιMulti _ j (fun i => KaehlerDifferential.D D _ (v i))) =
          g t • exteriorPower.ιMulti _ j (fun i => KaehlerDifferential.D D _ (g (v i)))) :
    letI := f.toAlgebra
    letI := Module.compHom (Forms D (D ⊗[k] L) j) (algebraMap L (D ⊗[k] L))
    letI := Module.compHom (Forms D (D ⊗[k] T) j) (algebraMap T (D ⊗[k] T))
    ∃ e : T ⊗[L] (Forms D (D ⊗[k] L) j) ≃ₗ[T] Forms D (D ⊗[k] T) j,
      ∀ t x, e (t ⊗ₜ[L] x) = t • u x := by
  let B := D ⊗[k] L
  let C := D ⊗[k] T
  let g : B →ₐ[D] C := Algebra.TensorProduct.map (AlgHom.id D D) f
  let := f.toAlgebra
  let := g.toAlgebra
  let := ((algebraMap T C).comp f.toRingHom).toAlgebra
  have : IsScalarTower k L T := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have : IsScalarTower D B C := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : IsScalarTower k B C := IsScalarTower.to₁₃₄ k D B C
  have : IsScalarTower L T C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L B C := IsScalarTower.of_algebraMap_eq fun x => by
    change (1 : D) ⊗ₜ[k] f x = Algebra.TensorProduct.map (AlgHom.id D D) f (1 ⊗ₜ[k] x)
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  have : Algebra.IsPushout L T B C := (Algebra.IsPushout.comp_iff k L D B).mp inferInstance
  exact etale_forms (L := L) (B := B) (T := T) (C := C) hf j u hu

end BaseChange

section Vanishing

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private instance etaleForget_compose (R : Type) [CommRing R] (Z : Scheme.{0}) :
    Z.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{0} R) Ab) where
  isSheaf P hP := Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget Ab)
    (GrothendieckTopology.HasSheafCompose.isSheaf
      (F := CategoryTheory.forget (ModuleCat.{0} R)) P hP)

attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt

private theorem underlying_acyclic (R : Type) [CommRing R] (Z : Scheme.{0})
    (F : Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)) (U : Z.Etale)
    (hF : ((sheafSections Z.smallEtaleTopology Ab.{0}).obj (op U)).rightAcyclic
      ((sheafCompose Z.smallEtaleTopology (forget₂ (ModuleCat.{0} R) Ab.{0})).obj F)) :
    ((sheafSections Z.smallEtaleTopology (ModuleCat.{0} R)).obj (op U)).rightAcyclic F := by
  let K := Z.smallEtaleTopology
  let E := (sheafSections K (ModuleCat.{0} R)).obj (op U)
  let G := (sheafSections K Ab).obj (op U)
  let W := sheafCompose K (forget₂ (ModuleCat.{0} R) Ab)
  have : PreservesFiniteLimits W :=
    Stacks.Cohomology.ModuleSheaf.preservesFiniteLimits_sheafCompose_forget₂.{0,0,0,1} K R
  have : PreservesFiniteColimits W :=
    Stacks.Cohomology.ModuleSheaf.preservesFiniteColimits_sheafCompose_forget₂.{0,0,0,1} K R
  refine E.le_rightAcyclic (fun M => G.rightAcyclic (W.obj M)) (fun M => ?_)
    (fun S hS h₁ h₂ => ?_) F hF
  · refine ⟨Injective.under M, ?_, Injective.ι M, inferInstance⟩
    apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived G _).mpr
    intro i hi
    exact Stacks.Cohomology.ModuleSheaf.isZero_rightDerived_sheafSections_of_injective.{0,0,0,1}
      R (Injective.under M) U i hi
  · obtain ⟨h₃, hmap⟩ := (G.rightAcyclic_and_shortExact_map_of_shortExact (S.map W)
      (hS.map_of_exact W)).2.1 h₁ h₂
    exact ⟨h₃, CategoryTheory.ShortExact.reflects_shortExact_of_faithful
      (forget₂ (ModuleCat.{0} R) Ab) hmap⟩

private theorem acyclic_comp {B E H : Type*} [Category* B] [Category* E] [Category* H]
    [Abelian B] [Abelian E] [Abelian H] [EnoughInjectives B] [EnoughInjectives E]
    (F : B ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesInjectiveObjects] (G : E ⥤ H) [G.Additive] [PreservesFiniteLimits G]
    (T : B ⥤ H) [T.Additive] [PreservesFiniteLimits T] (e : T ≅ F ⋙ G)
    (M : B) (hM : G.rightAcyclic (F.obj M)) : T.rightAcyclic M := by
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T M).mpr
  intro n hn
  exact ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived G _).mp hM n hn).of_iso
    ((Functor.rightDerivedIsoOfNatIso e n).app M ≪≫
      Stacks.Cohomology.AffineComparison.rightDerivedCollapseIso F G
        (fun I hI => by
          have := F.injective_obj_of_injective hI
          exact G.rightAcyclic_of_injective _) M (F.rightAcyclic_of_exact M) n)

private theorem equivalence_injectives {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) : E.functor.PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms E.symm.toAdjunction

private theorem equivalence_additive {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (E : C ≌ D) : E.functor.Additive := by
  have : E.functor.IsRightAdjoint := E.symm.toAdjunction.isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

end Vanishing

section Row

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A : Type} [CommRing A] {G : AllOrders.Prism A}
  (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))

/-- Paper: Complete Equation (II.3.1.3.1), p. 175. The rule `T ↦ Ω^j_{T_D/D}` on smooth
`A₀`-algebras, without the twist. -/
@[expose] def formRow (j : ℕ) :
    (smoothAlgebras (A ⧸ G.I)).FullSubcategory ⥤ ModuleCat.{0} (Coeff n M) :=
  forms n M ⋙ HomologicalComplex.eval _ _ j

open Masullo.ADII.Scholze (exists_relDeRhamMap relDeRhamMap_choice)
attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "k" => A ⧸ G.I
local notation "C" => Coeff n M
local notation "B" => ObjectProperty.FullSubcategory (smoothAlgebras (A ⧸ G.I))

private theorem form_map {L T : SmoothAlg G} (i : L ⟶ T) (j : ℕ) :
    let g := Algebra.TensorProduct.map (AlgHom.id C C) i.hom.hom
    ∀ (t : C ⊗[k] L.obj) (v : Fin j → C ⊗[k] L.obj),
      ((forms n M).map i).f j (t • exteriorPower.ιMulti (C ⊗[k] L.obj) j (fun b => D C _ (v b))) =
        g t • exteriorPower.ιMulti (C ⊗[k] T.obj) j (fun b => D C _ (g (v b))) := by
  intro g t v
  have h := (exists_relDeRhamMap ((adamsPullback n M).map i)).exists.choose_spec j t v
  rw [← relDeRhamMap_choice] at h
  exact h


@[instance_reducible] private def rowAction (j : ℕ) (T : B) : Module T.obj ((formRow n M j).obj T) :=
  Module.compHom (Forms C (C ⊗[k] T.obj) j) (algebraMap T.obj (C ⊗[k] T.obj))

private theorem row_smul (j : ℕ) {L T : B} (f : L ⟶ T) (b : L.obj) (x : (formRow n M j).obj L) :
    letI := rowAction n M j L
    letI := rowAction n M j T
    (formRow n M j).map f (b • x) = f.hom.hom b • (formRow n M j).map f x := by
  let := rowAction n M j L
  let := rowAction n M j T
  let u : Forms C (C ⊗[k] L.obj) j →+ Forms C (C ⊗[k] T.obj) j :=
    (((forms n M).map f).f j).hom.toAddMonoidHom
  let p : Forms C (C ⊗[k] L.obj) j →+ Forms C (C ⊗[k] T.obj) j :=
    AddMonoidHom.mk' (fun y => u (((1 : C) ⊗ₜ[k] b : C ⊗[k] L.obj) • y)) fun y z => by
      rw [smul_add, map_add]
  let q : Forms C (C ⊗[k] L.obj) j →+ Forms C (C ⊗[k] T.obj) j :=
    AddMonoidHom.mk' (fun y => ((1 : C) ⊗ₜ[k] f.hom.hom b : C ⊗[k] T.obj) • u y) fun y z => by
      rw [map_add, smul_add]
  suffices h : p = q from DFunLike.congr_fun h x
  apply forms_ext
  intro t v
  let g := Algebra.TensorProduct.map (AlgHom.id C C) f.hom.hom
  have h (t : C ⊗[k] L.obj) : u (t • exteriorPower.ιMulti (C ⊗[k] L.obj) j
      (fun i => D C _ (v i))) = g t • exteriorPower.ιMulti (C ⊗[k] T.obj) j
        (fun i => D C _ (g (v i))) := form_map n M f j t v
  refine (congrArg u (smul_smul _ t _)).trans ((h _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun y => ((1 : C) ⊗ₜ[k] f.hom.hom b : C ⊗[k] T.obj) • y)
    (h t)).symm
  refine Eq.trans ?_ (smul_smul _ _ _).symm
  rw [map_mul, Algebra.TensorProduct.map_tmul]
  rfl

private theorem row_etale (j : ℕ) {L T : B} (f : L ⟶ T) (hf : f.hom.hom.toRingHom.Etale) :
    letI := f.hom.hom.toRingHom.toAlgebra
    letI := rowAction n M j L
    letI := rowAction n M j T
    ∃ e : T.obj ⊗[L.obj] ((formRow n M j).obj L) ≃ₗ[T.obj] (formRow n M j).obj T,
      ∀ t x, e (t ⊗ₜ[L.obj] x) = t • (formRow n M j).map f x :=
  divisor_cartesian (D := C) f.hom.hom hf j (((forms n M).map f).f j).hom (form_map n M f j)

variable (T : (smoothAlgebras (A ⧸ G.I)).FullSubcategory)
local notation "S" => Spec (CommRingCat.of T.obj)
local notation "V" => (ModuleCat (Coeff n M) : Type 1)

/-- The structure map of the spectrum of a smooth algebra. -/
private def basicMap : S ⟶ Spec (CommRingCat.of (A ⧸ G.I)) :=
  Spec.map (CommRingCat.ofHom (algebraMap k T.obj))

private instance basicMap_smooth : Smooth (basicMap T) :=
  ((smoothSpec (A ⧸ G.I)).obj (op T)).property

private theorem chartPoint_commutes (U : (S).AffineEtale) :
    CommRingCat.ofHom (algebraMap k T.obj) ≫ Spec.preimage U.hom = chartHom (basicMap T) U := by
  apply Spec.map_injective
  refine (Spec.map_comp _ _).trans (Eq.trans ?_ (chartHom_spec (basicMap T) U).symm)
  exact congrArg (fun t => t ≫ Spec.map (CommRingCat.ofHom (algebraMap k T.obj)))
    (Spec.map_preimage U.hom)

/-- The functions on the charts of the spectrum. -/
private def basicCharts : (S).AffineEtaleᵒᵖ ⥤ B := chartAlg (basicMap T)

/-- The algebra map from `T` to the functions on an étale chart of its spectrum. -/
private def chartPoint (U : (S).AffineEtale) : T ⟶ (basicCharts T).obj (op U) :=
  letI := chartAlgebra (basicMap T) U
  ObjectProperty.homMk (CommAlgCat.ofHom
    { toRingHom := (Spec.preimage U.hom).hom
      commutes' := fun r => congrArg (fun a => a.hom r) (chartPoint_commutes T U) })

private theorem chartPoint_spec (U : (S).AffineEtale) :
    Spec.map (CommRingCat.ofHom (chartPoint T U).hom.hom.toRingHom) = U.hom :=
  Spec.map_preimage U.hom

private theorem chartPoint_comp {U W : (S).AffineEtale} (u : U ⟶ W) :
    chartPoint T W ≫ (basicCharts T).map u.op = chartPoint T U := by
  have h : Spec.preimage W.hom ≫ u.left.unop = Spec.preimage U.hom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact u.w
  apply ObjectProperty.hom_ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact congrArg (fun a => a.hom x) h

private theorem chartPoint_etale (U : (S).AffineEtale) :
    (chartPoint T U).hom.hom.toRingHom.Etale := by
  have h : Etale (Spec.map (CommRingCat.ofHom (chartPoint T U).hom.hom.toRingHom)) :=
    (chartPoint_spec T U).symm ▸ (U.prop : Etale U.hom)
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp h

/-- The module of forms over the base algebra. -/
private def rowModule (j : ℕ) : ModuleCat.{0} (CommRingCat.of T.obj) :=
  letI := rowAction n M j T
  ModuleCat.of T.obj ((formRow n M j).obj T)

open Masullo.Foundations.ChartSite (fibreQC fibreQCSection fibreQCSection_map fibreQC_tensor
  fibreQC_rightAcyclic)

/-- The forms on the charts of an affine scheme. -/
private def basicRow (j : ℕ) : (S).AffineEtaleᵒᵖ ⥤ V := basicCharts T ⋙ formRow n M j

private theorem row_component (j : ℕ) (U : (S).AffineEtale) :
    letI := rowAction n M j ((basicCharts T).obj (op U))
    ∃ e : (forget₂ V Ab).obj ((basicRow n M T j).obj (op U)) ≅
        (fibreQC (rowModule n M T j)).obj.obj (op ((Scheme.AffineEtale.Spec S).obj U)),
      (∀ (b : U.left.unop) (m : (formRow n M j).obj T),
        e.hom ((show ((basicCharts T).obj (op U)).obj from b) •
            (formRow n M j).map (chartPoint T U) m) =
          fibreQCSection (rowModule n M T j) ((Scheme.AffineEtale.Spec S).obj U)
            ((Scheme.ΓSpecIso U.left.unop).inv b) m) ∧
      ∀ (E : Ab) (p q : (forget₂ V Ab).obj ((basicRow n M T j).obj (op U)) ⟶ E),
        (∀ (b : U.left.unop) (m : (formRow n M j).obj T),
          p ((show ((basicCharts T).obj (op U)).obj from b) •
            (formRow n M j).map (chartPoint T U) m) =
          q ((show ((basicCharts T).obj (op U)).obj from b) •
            (formRow n M j).map (chartPoint T U) m)) → p = q := by
  let := rowAction n M j ((basicCharts T).obj (op U))
  let := rowAction n M j T
  let f : CommRingCat.of T.obj ⟶ U.left.unop :=
    CommRingCat.ofHom (chartPoint T U).hom.hom.toRingHom
  have : Etale U.hom := U.prop
  obtain ⟨a, ha⟩ := fibreQC_tensor (rowModule n M T j) f U.hom (chartPoint_spec T U)
  obtain ⟨c, hc⟩ := row_etale n M j (chartPoint T U) (chartPoint_etale T U)
  let := f.hom.toAlgebra
  refine ⟨(AddEquiv.toAddCommGrpIso c.toAddEquiv).symm ≪≫ a, fun b m => ?_, fun E p q h => ?_⟩
  · refine Eq.trans ?_ (ha b m)
    exact congrArg a.hom ((LinearEquiv.symm_apply_eq c).mpr (hc b m).symm)
  · apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := c.surjective x
    induction y using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add]
      exact (map_add p.hom _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add q.hom _ _).symm)
    | tmul b m =>
      rw [hc]
      exact h b m

private theorem row_associated (j : ℕ) :
    Nonempty (basicRow n M T j ⋙ forget₂ V Ab ≅
      (Scheme.AffineEtale.Spec S).op ⋙ (fibreQC (rowModule n M T j)).obj) := by
  choose e he hx using fun U => row_component n M T j U
  refine ⟨NatIso.ofComponents (fun X => e X.unop) ?_⟩
  intro X Z g
  apply hx X.unop
  intro b m
  let := rowAction n M j ((basicCharts T).obj X)
  let := rowAction n M j ((basicCharts T).obj Z)
  let u := (Scheme.AffineEtale.Spec S).map g.unop
  let a := g.unop.left.unop
  have h := fibreQCSection_map (rowModule n M T j) u
    ((Scheme.ΓSpecIso X.unop.left.unop).inv b) m
  have h' : u.left.appTop ((Scheme.ΓSpecIso X.unop.left.unop).inv b) =
      (Scheme.ΓSpecIso Z.unop.left.unop).inv (a b) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality a) b).symm
  rw [h'] at h
  have h₁ : (basicRow n M T j).map g ((show ((basicCharts T).obj X).obj from b) •
      (formRow n M j).map (chartPoint T X.unop) m) =
      (show ((basicCharts T).obj Z).obj from a b) •
        (formRow n M j).map (chartPoint T Z.unop) m := by
    refine (row_smul n M j ((basicCharts T).map g) b _).trans ?_
    refine congrArg (fun y => (show ((basicCharts T).obj Z).obj from a b) • y) ?_
    have hc := congrArg (fun t => (formRow n M j).map t) (chartPoint_comp T g.unop)
    exact (ConcreteCategory.congr_hom ((formRow n M j).map_comp (chartPoint T X.unop)
      ((basicCharts T).map g)) m).symm.trans (ConcreteCategory.congr_hom hc m)
  exact (congrArg (e Z.unop).hom h₁).trans ((he Z.unop (a b) m).trans (h.symm.trans
    (congrArg ((fibreQC (rowModule n M T j)).obj.map u.op) (he X.unop b m)).symm))

private theorem basicRow_isSheaf (j : ℕ) :
    Presheaf.IsSheaf (Scheme.AffineEtale.topology S) (basicRow n M T j) := by
  obtain ⟨e⟩ := row_associated n M T j
  have h : Presheaf.IsSheaf (Scheme.AffineEtale.topology S)
      ((Scheme.AffineEtale.Spec S).op ⋙ (fibreQC (rowModule n M T j)).obj) :=
    ((Scheme.AffineEtale.sheafEquiv S Ab).inverse.obj (fibreQC (rowModule n M T j))).property
  have h' := (Presheaf.isSheaf_of_iso_iff e).mpr h
  exact Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ V Ab) h'

local notation "J" => smoothTopology (A ⧸ G.I)
local notation "W" j:arg => Functor.obj (sheafOf (A ⧸ G.I) (Coeff n M)) (formRow n M j)
local notation "Y" => Functor.obj (smoothSpec (A ⧸ G.I)) (op T)

private theorem basicUnit_iso (j : ℕ) :
    IsIso (chartUnit (Coeff n M) Y (formRow n M j)) := by
  have h := chartUnit_sheafify (Coeff n M) Y (formRow n M j)
  let P : Sheaf (Scheme.AffineEtale.topology (Y).obj.left) V := ⟨_, basicRow_isSheaf n M T j⟩
  let Q := (restrictSheaf Y (Coeff n M)).obj (W j)
  let φ : P ⟶ Q := ⟨chartUnit (Coeff n M) Y (formRow n M j)⟩
  have hφ : IsIso φ := (GrothendieckTopology.W_sheafToPresheaf_map_iff_isIso _ φ).mp
    ((GrothendieckTopology.W_iff _ _).mpr h)
  exact inferInstanceAs (IsIso ((sheafToPresheaf _ V).map φ))

private theorem formUnit_app (j : ℕ) :
    IsIso ((sheafOfUnit (Coeff n M) (formRow n M j)).app T) := by
  let U : (Spec (CommRingCat.of T.obj)).AffineEtale :=
    @Scheme.AffineEtale.mk _ _ (𝟙 _) (inferInstanceAs (Etale (𝟙 (Spec (CommRingCat.of T.obj)))))
  have h := basicUnit_iso n M T j
  have h₁ : IsIso ((chartUnit (Coeff n M) Y (formRow n M j)).app (op U)) := inferInstance
  let Z := (basicCharts T).obj (op U)
  have h₂ : IsIso ((sheafOfUnit (Coeff n M) (formRow n M j)).app Z) := by
    have h₃ := (chartUnit_app (Coeff n M) Y (formRow n M j) (op U)).symm
    have h₄ : IsIso ((W j).obj.map (chartSpec Y U).hom.op) :=
      ((W j).obj.mapIso (chartSpec Y U).op).isIso_hom
    exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ h₄ h₁ h₃
  have hp : IsIso (chartPoint T U) := by
    have := (smoothSpec_fullyFaithful k).full
    have := (smoothSpec_fullyFaithful k).faithful
    let H := (smoothOver (A ⧸ G.I)).ι ⋙ Over.forget _
    have h₄ : IsIso (Spec.map (CommRingCat.ofHom (chartPoint T U).hom.hom.toRingHom)) := by
      rw [chartPoint_spec]
      exact inferInstanceAs (IsIso (𝟙 S))
    have h₅ : IsIso (H.map ((smoothSpec k).map (chartPoint T U).op)) := h₄
    have h₆ : IsIso ((smoothSpec k).map (chartPoint T U).op) := isIso_of_reflects_iso _ H
    have h₇ : IsIso (chartPoint T U).op := isIso_of_reflects_iso _ (smoothSpec k)
    exact isIso_of_op _
  have h₈ := (sheafOfUnit (Coeff n M) (formRow n M j)).naturality (chartPoint T U)
  have h₉ : IsIso ((formRow n M j).map (chartPoint T U) ≫
    (sheafOfUnit (Coeff n M) (formRow n M j)).app Z) := inferInstance
  exact IsIso.of_isIso_fac_right h₈.symm

private theorem quasi_sections (j : ℕ) : Nonempty
    ((sheafCompose (S).smallEtaleTopology (forget₂ V Ab)).obj
      ((Scheme.AffineEtale.sheafEquiv S V).functor.obj
        ((restrictSheaf Y (Coeff n M)).obj (W j))) ≅ fibreQC (rowModule n M T j)) := by
  let E := Scheme.AffineEtale.sheafEquiv S V
  let H := (Scheme.AffineEtale.sheafEquiv S Ab).inverse ⋙ sheafToPresheaf _ _
  let X := (restrictSheaf Y (Coeff n M)).obj (W j)
  obtain ⟨e⟩ := row_associated n M T j
  let a : basicRow n M T j ≅ X.obj :=
    @asIso _ _ _ _ (chartUnit (Coeff n M) Y (formRow n M j)) (basicUnit_iso n M T j)
  let b : X.obj ≅ ((Scheme.AffineEtale.Spec S).op ⋙ (E.functor.obj X).obj) :=
    (sheafToPresheaf _ V).mapIso (E.unitIso.app X)
  exact ⟨H.preimageIso (Functor.isoWhiskerRight (b.symm ≪≫ a.symm) (forget₂ V Ab) ≪≫ e)⟩

/-- Paper: Complete §II.3.1.3, p. 176. The étale sheaf associated to `T ↦ Ω^j_{T_D/D}` has exactly
these sections on smooth affine schemes. -/
theorem formUnit_isIso (j : ℕ) : IsIso (sheafOfUnit (Coeff n M) (formRow n M j)) :=
  have (T : B) := formUnit_app n M T j
  NatIso.isIso_of_isIso_app _

/-- Paper: Complete §II.3.1.3, p. 176. The étale sheaf associated to `T ↦ Ω^j_{T_D/D}` has no higher
cohomology on a smooth affine scheme. -/
theorem formUnit_acyclic (j : ℕ) :
    (sectionsAt ((smoothSpec (A ⧸ G.I)).obj (op T)) (Coeff n M)).rightAcyclic
      ((sheafOf (A ⧸ G.I) (Coeff n M)).obj (formRow n M j)) := by
  let E := Scheme.AffineEtale.sheafEquiv S V
  let U : (S).AffineEtale :=
    @Scheme.AffineEtale.mk _ _ (𝟙 _) (inferInstanceAs (Etale (𝟙 (S))))
  let P := (Scheme.AffineEtale.Spec S).obj U
  let H := (sheafSections (S).smallEtaleTopology V).obj (op P)
  have : E.functor.PreservesInjectiveObjects := equivalence_injectives E
  have : E.functor.Additive := equivalence_additive E
  let F := restrictSheaf Y (Coeff n M) ⋙ E.functor
  have : F.Additive := ⟨fun {_ _ _ _} =>
    (congrArg E.functor.map (restrictSheaf Y (Coeff n M)).map_add).trans E.functor.map_add⟩
  have hlim : PreservesFiniteLimits E.functor :=
    have := E.symm.toAdjunction.isRightAdjoint
    inferInstance
  have hcolim : PreservesFiniteColimits E.functor :=
    have := E.toAdjunction.isLeftAdjoint
    inferInstance
  have : PreservesFiniteLimits F :=
    @comp_preservesFiniteLimits _ _ _ _ _ _ (restrictSheaf Y (Coeff n M)) E.functor
      inferInstance hlim
  have : PreservesFiniteColimits F :=
    @comp_preservesFiniteColimits _ _ _ _ _ _ (restrictSheaf Y (Coeff n M)) E.functor
      inferInstance hcolim
  have : F.PreservesInjectiveObjects := ⟨fun hI =>
    E.functor.injective_obj_of_injective ((restrictSheaf Y (Coeff n M)).injective_obj_of_injective hI)⟩
  have : PreservesFiniteLimits H :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ V ⋙ (evaluation _ V).obj (op P)))
  have hm : IsIso (chartMap Y U) := by
    let t : (affineForget Y).obj U ≅ Y :=
      (smoothOver (A ⧸ G.I)).isoMk (Over.isoMk (Iso.refl _) rfl)
    have ht : chartMap Y U = t.hom :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
    exact ht ▸ t.isIso_hom
  let a : sectionsAt Y (Coeff n M) ≅ restrictSheaf Y (Coeff n M) ⋙ sheafToPresheaf _ V ⋙
      (evaluation _ V).obj (op U) :=
    Functor.isoWhiskerLeft (sheafToPresheaf _ V) ((evaluation _ V).mapIso (asIso (chartMap Y U)).op)
  let b : restrictSheaf Y (Coeff n M) ⋙ sheafToPresheaf _ V ⋙ (evaluation _ V).obj (op U) ≅ F ⋙ H :=
    Functor.isoWhiskerLeft (restrictSheaf Y (Coeff n M)) (Functor.isoWhiskerRight E.unitIso
      (sheafToPresheaf _ V ⋙ (evaluation _ V).obj (op U)))
  refine acyclic_comp F H _ (a ≪≫ b) _ (underlying_acyclic _ _ _ _ ?_)
  obtain ⟨e⟩ := quasi_sections n M T j
  exact (Functor.rightAcyclic _).prop_of_iso e.symm
    (fibreQC_rightAcyclic (rowModule n M T j) P (inferInstanceAs (IsAffine (Spec U.left.unop))))

end Row

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
