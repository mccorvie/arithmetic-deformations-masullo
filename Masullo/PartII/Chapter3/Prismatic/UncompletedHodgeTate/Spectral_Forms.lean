module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Divisor
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Charts
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Pullback
public import StacksFrontier.AlgebraicGeometry.DeRham.Complex.DifferentialForms
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CechComparison.SmallEtaleAssociatedSheafRestriction
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Spectral_Descent
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.AffineOpenDeRhamRestriction
import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.Connection
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseRing
import StacksFrontier.LinearAlgebra.ExteriorPower.Localization
import Mathlib.RingTheory.Etale.Kaehler

/-! # Ordinary forms on affine étale charts of the divisor fibre

Étale base change for Kähler differentials and exterior powers gives the
cartesian property. On affine opens the pushout of coordinate rings
identifies the chart forms with the geometric sections. We check both
scalar actions and restriction on generators before applying descent.
-/

noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.AffineDescent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADIV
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

private theorem forms_map (σ : k →+* k') (ρ : L →+* T)
    (h : ∀ r, ρ (algebraMap k L r) = algebraMap k' T (σ r)) (j : ℕ) :
    ∃ F : Forms k L j →+ Forms k' T j,
      (∀ (t : L) x, F (t • x) = ρ t • F x) ∧
      ∀ (t : L) (v : Fin j → L), F (t • exteriorPower.ιMulti L j (fun i => D k L (v i))) =
        ρ t • exteriorPower.ιMulti T j (fun i => D k' T (ρ (v i))) := by
  let := σ.toAlgebra
  let := ρ.toAlgebra
  let := ((algebraMap k' T).comp σ).toAlgebra
  have : IsScalarTower k k' T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k L T := IsScalarTower.of_algebraMap_eq fun r => (h r).symm
  let F := IsLocalization.exteriorPowerMap T (KaehlerDifferential.map k k' L T) j
  have hF (t : L) x : F (t • x) = ρ t • F x :=
    (map_smul F t x).trans (IsScalarTower.algebraMap_smul T t (F x)).symm
  refine ⟨F.toAddMonoidHom, hF, fun t v => (hF _ _).trans ?_⟩
  dsimp only [F]
  rw [IsLocalization.exteriorPowerMap_ιMulti]
  simp only [KaehlerDifferential.map_D]
  rfl

private theorem forms_congr (σ : k ≃+* k') (ρ : L ≃+* T)
    (h : ∀ r, ρ (algebraMap k L r) = algebraMap k' T (σ r)) (j : ℕ) :
    ∃ F : Forms k L j ≃+ Forms k' T j,
      (∀ (t : L) x, F (t • x) = ρ t • F x) ∧
      ∀ (t : L) (v : Fin j → L), F (t • exteriorPower.ιMulti L j (fun i => D k L (v i))) =
        ρ t • exteriorPower.ιMulti T j (fun i => D k' T (ρ (v i))) := by
  obtain ⟨f, hf, af⟩ := forms_map σ.toRingHom ρ.toRingHom h j
  have h' (r : k') : ρ.symm (algebraMap k' T r) = algebraMap k L (σ.symm r) := by
    rw [RingEquiv.symm_apply_eq, h, σ.apply_symm_apply]
  obtain ⟨g, _, ag⟩ := forms_map σ.symm.toRingHom ρ.symm.toRingHom h' j
  have l : g.comp f = AddMonoidHom.id _ := by
    apply forms_ext k L j
    intro t v
    simp only [AddMonoidHom.comp_apply, af, ag, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, AddMonoidHom.id_apply]
  have r : f.comp g = AddMonoidHom.id _ := by
    apply forms_ext k' T j
    intro t v
    simp only [AddMonoidHom.comp_apply, ag, af, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, AddMonoidHom.id_apply]
  exact ⟨{ f with
            invFun := g
            left_inv := DFunLike.congr_fun l
            right_inv := DFunLike.congr_fun r }, hf, af⟩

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

section Charts

open Masullo.ADII.Scholze (exists_relDeRhamMap relDeRhamMap_choice)
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {A : Type} [CommRing A] {G : AllOrders.Prism A}
  (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
  {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
local notation "k" => A ⧸ G.I
local notation "C" => Coeff n M
local notation "Row" j:arg => chartAlg f ⋙ forms n M ⋙ HomologicalComplex.eval _ _ j

private theorem form_map {L T : SmoothAlg G} (i : L ⟶ T) (j : ℕ) :
    let g := Algebra.TensorProduct.map (AlgHom.id C C) i.hom.hom
    ∀ (t : C ⊗[k] L.obj) (v : Fin j → C ⊗[k] L.obj),
      ((forms n M).map i).f j (t • exteriorPower.ιMulti (C ⊗[k] L.obj) j (fun b => D C _ (v b))) =
        g t • exteriorPower.ιMulti (C ⊗[k] T.obj) j (fun b => D C _ (g (v b))) := by
  intro g t v
  have h := (exists_relDeRhamMap ((adamsPullback n M).map i)).exists.choose_spec j t v
  rw [← relDeRhamMap_choice] at h
  exact h

@[instance_reducible] private def chartAction (j : ℕ) (T : Y.AffineEtale) :
    Module T.left.unop ((Row j).obj (op T)) :=
  let L := ((chartAlg f).obj (op T)).obj
  Module.compHom (Forms C (C ⊗[k] L) j) (algebraMap L (C ⊗[k] L))

private theorem chart_cartesian (j : ℕ) :
    letI := chartAction n M f j
    Cartesian (Row j) := by
  let := chartAction n M f j
  intro T U i
  have h : Etale ((Scheme.AffineEtale.Spec Y).map i).left := inferInstance
  have he := (HasRingHomProperty.Spec_iff (P := @Etale) (φ := i.left.unop)).mp h
  let a := (chartAlg f).map i.op
  exact divisor_cartesian (D := C) a.hom.hom he j (((forms n M).map a).f j).hom
    (form_map n M a j)

private theorem chart_base (U : Y.affineOpens) :
    chartHom f ((openChart Y).obj U) = Stacks.Cech.baseRingHom f U.val := by
  apply Quiver.Hom.op_inj
  apply Scheme.Spec.map_injective
  change Spec.map (chartHom f ((openChart Y).obj U)) =
    Spec.map ((Scheme.ΓSpecIso _).inv ≫ f.appLE ⊤ U.val le_top)
  rw [chartHom_spec, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact (IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) U.property le_top).symm

end Charts

section Pushout

private theorem tensor_sections {k C L : Type} [CommRing k] [CommRing C] [CommRing L]
    [Algebra k C] [Algebra k L] {B : CommRingCat.{0}}
    (ι : CommRingCat.of L ⟶ B) (φ : CommRingCat.of C ⟶ B)
    (h : IsPushout (CommRingCat.ofHom (algebraMap k L)) (CommRingCat.ofHom (algebraMap k C))
      ι φ) :
    ∃ e : (C ⊗[k] L) ≃+* B, ∀ c x, e (c ⊗ₜ[k] x) = φ c * ι x := by
  let := ι.hom.toAlgebra
  let := φ.hom.toAlgebra
  let := (φ.hom.comp (algebraMap k C)).toAlgebra
  have : IsScalarTower k C B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k L B := IsScalarTower.of_algebraMap_eq fun x =>
    ConcreteCategory.congr_hom h.w.symm x
  have : Algebra.IsPushout k C L B := CommRingCat.isPushout_iff_isPushout.mp h.flip
  exact ⟨(Algebra.IsPushout.equiv k C L B).toRingEquiv,
    fun c x => Algebra.IsPushout.equiv_tmul k C L B c x⟩

end Pushout

section Sections

-- The section action and restriction calculations follow the affine-open
-- comparison in Interpolation.HodgeTateSpectral.Pullback.
open Stacks.AlgebraicGeometry.AffineOpenDeRham
open Masullo.ADIV.Interpolation.HodgeTateSpectral
variable {C : Type} [CommRing C] {Z : Scheme.{0}} (g : Z ⟶ Spec (CommRingCat.of C))

private theorem scalar_sections (U : Z.Opens) (j : ℕ) (r : C)
    (x : ((sectionsPresheaf g).obj ((relativeDeRhamComplex g).X j)).obj (op U)) :
    r • x = ((Scheme.ΓSpecIso _).inv ≫ g.appLE ⊤ U (fun _ _ => trivial)) r •
      (show Γ(Scheme.Hom.relativeDifferentialForms g (j : ℤ), U) from x) := by
  let S := Spec (CommRingCat.of C)
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{0} g.base
  let B := (TopCat.Sheaf.pullback CommRingCat.{0} g.base).obj S.sheaf
  let i := (homOfLE (le_top : U ≤ ⊤)).op
  let q := (Scheme.ΓSpecIso (CommRingCat.of C)).inv
  let t := (adj.unit.app S.sheaf).hom.app (op ⊤)
  let a := (inverseImageStructureMap g).hom
  have h : t ≫ a.app (op ⊤) = g.appTop :=
    congrArg (fun g => g.hom.app (op ⊤))
      ((adj.homEquiv_unit S.sheaf Z.sheaf (inverseImageStructureMap g)).symm.trans
        ((adj.homEquiv S.sheaf Z.sheaf).apply_symm_apply ⟨g.c⟩))
  have h' : q ≫ t ≫ B.presheaf.map (𝟙 (op ⊤)) ≫ B.presheaf.map i ≫ a.app (op U) =
      q ≫ g.appTop ≫ Z.presheaf.map i := by
    erw [B.presheaf.map_id, Category.id_comp, ← h, Category.assoc]
    exact congrArg (fun k => q ≫ t ≫ k) (a.naturality i)
  exact congrArg (fun b : Γ(Z,U) => b •
    (show Γ(Scheme.Hom.relativeDifferentialForms g (j : ℤ), U) from x))
    (ConcreteCategory.congr_hom h' r)

private def openSymbol {U : Z.Opens} (hU : IsAffineOpen U) (j : ℕ)
    (t : Γ(Z,U)) (v : Fin j → Γ(Z,U)) :
    Γ(g.relativeDifferentialForms (j : ℤ), U) :=
  (formsSectionsIso g hU (isAffineOpen_top _) (fun _ _ => trivial) j).inv
    (t • exteriorPower.ιMulti Γ(Z,U) j (fun i => CommRingCat.KaehlerDifferential.d (v i)))

private theorem section_restriction {U V : Z.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) (j : ℕ) (t : Γ(Z,U)) (v : Fin j → Γ(Z,U)) :
    let F := (sectionsPresheaf g).obj ((relativeDeRhamComplex g).X j)
    let m := Z.presheaf.map (homOfLE h).op
    F.map (homOfLE h).op (openSymbol g hU j t v) =
      openSymbol g hV j (m t) (fun i => m (v i)) := by
  intro F m
  unfold openSymbol
  refine (formsSectionsIso_inv_restrict (f := g) hU hV
    (isAffineOpen_top _) (fun _ _ => trivial) (fun _ _ => trivial) h j
    (t • exteriorPower.ιMulti Γ(Z,U) j
      (fun a => CommRingCat.KaehlerDifferential.d (v a)))).trans ?_
  unfold formsRestriction
  erw [formsMap_smul, formsMap_ιMulti_d]

private theorem forms_congr_cat {L : Type} [CommRing L] [Algebra C L]
    {S T : CommRingCat.{0}} (φ : S ⟶ T) (σ : CommRingCat.of C ≅ S)
    (ρ : L ≃+* T) (hρ : ∀ r, ρ (algebraMap C L r) = (σ.hom ≫ φ) r) (j : ℕ) :
    ∃ a : Forms C L j ≃+ (⋀[T]^j ↥(CommRingCat.KaehlerDifferential φ)),
      (∀ (t : L) x, a (t • x) = ρ t • a x) ∧
      ∀ (t : L) (v : Fin j → L), a (t • exteriorPower.ιMulti L j (fun i => D C L (v i))) =
        ρ t • exteriorPower.ιMulti T j (fun i => CommRingCat.KaehlerDifferential.d (ρ (v i))) := by
  let := φ.hom.toAlgebra
  exact forms_congr σ.commRingCatIsoToRingEquiv ρ hρ j

private theorem sections_equiv {U : Z.Opens} (hU : IsAffineOpen U) (j : ℕ) :
    let φ := g.appLE ⊤ U (fun _ _ => trivial)
    ∃ E : (⋀[Γ(Z,U)]^j ↥(CommRingCat.KaehlerDifferential φ)) ≃ₗ[Γ(Z,U)]
        Γ(g.relativeDifferentialForms (j : ℤ), U),
      ∀ (t : Γ(Z,U)) (v : Fin j → Γ(Z,U)), E (t • exteriorPower.ιMulti Γ(Z,U) j
        (fun i => CommRingCat.KaehlerDifferential.d (v i))) = openSymbol g hU j t v :=
  ⟨(formsSectionsIso g hU (isAffineOpen_top _) (fun _ _ => trivial) j).symm.toLinearEquiv,
    fun _ _ => rfl⟩

private theorem geometric_forms {L : Type} [CommRing L] [Algebra C L]
    {W : Z.Opens} (hW : IsAffineOpen W) (ρ : L ≃+* Γ(Z,W))
    (hρ : ∀ r, ρ (algebraMap C L r) = Stacks.Cech.baseRingHom g W r) (j : ℕ) :
    ∃ e : Forms C L j ≃+ Γ(g.relativeDifferentialForms (j : ℤ), W),
      (∀ (t : L) x, e (t • x) = ρ t • e x) ∧
      ∀ (t : L) (v : Fin j → L), e (t • exteriorPower.ιMulti L j (fun i => D C L (v i))) =
        openSymbol g hW j (ρ t) (fun i => ρ (v i)) := by
  let φ := g.appLE ⊤ W (fun _ _ => trivial)
  obtain ⟨a, ha, h⟩ := forms_congr_cat φ (Scheme.ΓSpecIso (CommRingCat.of C)).symm ρ hρ j
  obtain ⟨b, hb⟩ := sections_equiv g hW j
  refine ⟨a.trans b.toAddEquiv, fun t x => ?_, fun t v => ?_⟩
  · exact (congrArg b (ha t x)).trans (map_smul b _ _)
  · exact (congrArg b (h t v)).trans (hb _ _)

end Sections

section Fibre

open Masullo.ADIV.Interpolation.HodgeTateSpectral
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {A : Type} [CommRing A] {G : AllOrders.Prism A}
    (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    {Y Z : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
    (q : Z ⟶ Y) (g : Z ⟶ Spec (CommRingCat.of (Coeff n M)))
local notation "k" => A ⧸ G.I
local notation "C" => Coeff n M
local notation "O" => openChart Y

private def openRing (U : Y.affineOpens) : CommAlgCat (A ⧸ G.I) :=
  ((chartAlg f).obj (op ((openChart Y).obj U))).obj

local notation "L" U:arg => openRing f U
local notation "B" U:arg => (C ⊗[k] (L U))
local notation "Q" j:arg =>
  Functor.obj (Scheme.Modules.pushforward q) (Scheme.Hom.relativeDifferentialForms g (j : ℤ))
local notation "Row" j:arg => chartAlg f ⋙ forms n M ⋙ HomologicalComplex.eval _ _ j

private theorem fibre_ring (hsq : IsPullback q g f (Spec.map (CommRingCat.ofHom (adamsResidue n M))))
    (U : Y.affineOpens) :
    ∃ e : (B U) ≃+* Γ(Z,(q ⁻¹ᵁ U.val)),
      ∀ (c : C) (x : L U), e (c ⊗ₜ[k] x) =
        Stacks.Cech.baseRingHom g (q ⁻¹ᵁ U.val) c * q.app U.val x := by
  have h := Stacks.Cech.isPushout_baseRingHom (adamsResidue n M) f g q hsq U.property
  rw [← chart_base f U] at h
  exact @tensor_sections k C (L U) _ _ _ _ (inferInstanceAs (Algebra k (L U))) _ (q.app U.val)
    (Stacks.Cech.baseRingHom g (q ⁻¹ᵁ U.val)) h

variable (e : ∀ U : Y.affineOpens, (Coeff n M ⊗[A ⧸ G.I]
    (openRing f U)) ≃+* Γ(Z,q ⁻¹ᵁ U.val))

private def fibreMap {U V : Y.affineOpens} (i : V ⟶ U) : B U →ₐ[C] B V :=
  ((adamsPullback n M).map ((chartAlg f).map ((O).map i).op)).hom.hom

local notation "φ" i:arg => fibreMap n M f i

private theorem fibre_restrict
    (he : ∀ (U : Y.affineOpens) (c : C) (x : L U), e U (c ⊗ₜ[k] x) =
        Stacks.Cech.baseRingHom g (q ⁻¹ᵁ U.val) c * q.app U.val x)
    {U V : Y.affineOpens} (i : V ⟶ U) (x : B U) :
    let h : (q ⁻¹ᵁ V.val) ≤ (q ⁻¹ᵁ U.val) := (TopologicalSpace.Opens.map q.base).monotone (leOfHom i)
    e V ((φ i) x) = Z.presheaf.map (homOfLE h).op (e U x) := by
  intro h
  let m := Z.presheaf.map (homOfLE h).op
  let r := Y.presheaf.map (homOfLE (show V.val ≤ U.val from leOfHom i)).op
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul c x =>
    have hφ : (φ i) (c ⊗ₜ[k] x) = c ⊗ₜ[k] ((chartAlg f).map ((O).map i).op).hom.hom x :=
      Algebra.TensorProduct.map_tmul (AlgHom.id C C) ((chartAlg f).map ((O).map i).op).hom.hom c x
    have ha : Stacks.Cech.baseRingHom g (q ⁻¹ᵁ V.val) c =
        m (Stacks.Cech.baseRingHom g (q ⁻¹ᵁ U.val) c) :=
      (ConcreteCategory.congr_hom (Stacks.Cech.baseRingHom_map g (homOfLE h).op) c).symm
    have hb : q.app V.val (r x) = m (q.app U.val x) :=
      ConcreteCategory.congr_hom (q.naturality (homOfLE
        (show V.val ≤ U.val from leOfHom i)).op) x
    erw [hφ, he V, he U, map_mul]
    exact congrArg₂ (· * ·) ha hb

/-- The two tensor factors act through the structure map of the fibre
and the projection to the original open, respectively. -/
private theorem open_comparison [IsAffineHom q]
    (he : ∀ (U : Y.affineOpens) (c : C) (x : L U), e U (c ⊗ₜ[k] x) =
        Stacks.Cech.baseRingHom g (q ⁻¹ᵁ U.val) c * q.app U.val x)
    (j : ℕ) (U : Y.affineOpens) :
    letI : Module Γ(Y,U.val) ((Row j).obj (op ((O).obj U))) := chartAction n M f j ((O).obj U)
    ∃ a : (Row j).obj (op ((O).obj U)) ≃ₗ[Γ(Y,U.val)] Γ((Q j : Y.Modules), U.val),
      (∀ (c : C) x, a (c • x) =
        c • (show ((sectionsPresheaf g).obj ((relativeDeRhamComplex g).X j)).obj
          (op (q ⁻¹ᵁ U.val)) from a x)) ∧
      ∀ (t : B U) (v : Fin j → B U), a (t • exteriorPower.ιMulti (B U) j
        (fun i => D C (B U) (v i))) =
        openSymbol g (U.property.preimage q) j (e U t) (fun i => e U (v i)) := by
  let : Module Γ(Y,U.val) ((Row j).obj (op ((O).obj U))) := chartAction n M f j ((O).obj U)
  have hl (c : C) : e U (algebraMap C (B U) c) = Stacks.Cech.baseRingHom g (q ⁻¹ᵁ U.val) c :=
    (he U c 1).trans ((congrArg (fun z => Stacks.Cech.baseRingHom g (q ⁻¹ᵁ U.val) c * z)
      (map_one (q.app U.val).hom)).trans (mul_one _))
  have hr (x : L U) : e U (algebraMap (L U) (B U) x) = q.app U.val x :=
    (he U 1 x).trans (by rw [map_one, one_mul])
  obtain ⟨a, ha, h⟩ := geometric_forms g (U.property.preimage q) (e U) hl j
  have hlin (r : Γ(Y,U.val)) (x : (Row j).obj (op ((O).obj U))) :
      a (r • x) = r • (show Γ((Q j : Y.Modules),U.val) from a x) := by
    refine (ha (algebraMap (L U) (B U) r) x).trans ?_
    exact congrArg (fun s : Γ(Z,q ⁻¹ᵁ U.val) => s • a x) (hr r)
  refine ⟨{ a with map_smul' := hlin }, ?_, h⟩
  intro c x
  change a (c • (show Forms C (B U) j from x)) = _
  erw [← IsScalarTower.algebraMap_smul (B U), ha, hl]
  exact (scalar_sections g (q ⁻¹ᵁ U.val) j c (a x)).symm

private theorem comparison_restrict [IsAffineHom q]
    (he : ∀ (U : Y.affineOpens) (c : C) (x : L U), e U (c ⊗ₜ[k] x) =
        Stacks.Cech.baseRingHom g (q ⁻¹ᵁ U.val) c * q.app U.val x)
    (j : ℕ) (a : ∀ U : Y.affineOpens, (Row j).obj (op ((O).obj U)) ≃+ Γ((Q j : Y.Modules),U.val))
    (ha : ∀ (U : Y.affineOpens) (t : B U) (v : Fin j → B U),
      a U (t • exteriorPower.ιMulti (B U) j (fun b => D C (B U) (v b))) =
        openSymbol g (U.property.preimage q) j (e U t) (fun b => e U (v b)))
    {U V : Y.affineOpens} (i : V ⟶ U) (x : (Row j).obj (op ((O).obj U))) :
    a V ((Row j).map ((O).map i).op x) =
      (Q j).val.map (homOfLE (show V.val ≤ U.val from leOfHom i)).op (a U x) := by
  let u := (Row j).map ((O).map i).op
  let m := (Q j).val.map (homOfLE (show V.val ≤ U.val from leOfHom i)).op
  suffices (a V).toAddMonoidHom.comp u.hom.toAddMonoidHom =
      m.hom.toAddMonoidHom.comp (a U).toAddMonoidHom from DFunLike.congr_fun this x
  apply forms_ext C (B U) j
  intro t v
  let h : (q ⁻¹ᵁ V.val) ≤ (q ⁻¹ᵁ U.val) := (TopologicalSpace.Opens.map q.base).monotone (leOfHom i)
  have hu : u (t • exteriorPower.ιMulti (B U) j (fun b => D C (B U) (v b))) =
      (φ i) t • exteriorPower.ιMulti (B V) j (fun b => D C (B V) ((φ i) (v b))) :=
    form_map n M ((chartAlg f).map ((O).map i).op) j t v
  change a V (u _) = m (a U _)
  rw [hu, ha V, ha U]
  have hr := fibre_restrict n M f q g e he i
  refine Eq.trans ?_ (section_restriction g (U.property.preimage q) (V.property.preimage q)
    h j (e U t) (fun b => e U (v b))).symm
  exact congrArg₂ (openSymbol g (V.property.preimage q) j) (hr t) (funext fun b => hr (v b))

/-- Paper: Complete Proposition II.3.1.3.2, p. 176, equation (II.3.1.3.4).
For the pullback square of the divisor, chart forms give the associated étale
sheaf of the direct image. The inverse comparison on affine opens comes from
a linear map out of geometric sections. -/
public theorem formsAssociated [IsAffineHom q]
    (hsq : IsPullback q g f (Spec.map (CommRingCat.ofHom (adamsResidue n M)))) (j : ℕ)
    [(Q j).IsQuasicoherent]
    [Y.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{0} C) Ab)] :
    let F := (presheafToSheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{0} C)).obj (Row j)
    let H := (Scheme.AffineEtale.sheafEquiv Y (ModuleCat.{0} C)).functor.obj F
    ∃ b : (sheafCompose Y.smallEtaleTopology (forget₂ (ModuleCat.{0} C) Ab)).obj H ≅
        smallEtaleAssociatedSheaf Y (Q j),
      ∀ U : Y.affineOpens,
        ∃ l : ((sectionsPresheaf g).obj ((relativeDeRhamComplex g).X j)).obj (op (q ⁻¹ᵁ U.val)) ⟶
          H.obj.obj (op ((opensToEtale Y).obj U.val)),
          ∀ x, b.hom.hom.app (op ((opensToEtale Y).obj U.val)) (l x) =
            (smallEtaleSectionsUnitIso Y (Q j)).hom.hom.app (op U.val) x := by
  let := chartAction n M f j
  let act (U : Y.affineOpens) : Module Γ(Y,U.val) ((Row j).obj (op ((O).obj U))) :=
    chartAction n M f j ((O).obj U)
  choose ρ hρ using fibre_ring n M f q g hsq
  choose a ha hword using open_comparison n M f q g ρ hρ j
  obtain ⟨b, hb⟩ := associated (Row j) (Q j) a (chart_cartesian n M f j)
    (fun i x => comparison_restrict n M f q g ρ hρ j (fun U => (a U).toAddEquiv) hword i x)
  refine ⟨b, fun U => ?_⟩
  obtain ⟨l, hl⟩ := hb U
  let d : (Row j).obj (op ((O).obj U)) ≃ₗ[C]
      ((sectionsPresheaf g).obj ((relativeDeRhamComplex g).X j)).obj (op (q ⁻¹ᵁ U.val)) :=
    { (a U).toAddEquiv with map_smul' := ha U }
  refine ⟨d.symm.toModuleIso.hom ≫ l, fun x => (hl (d.symm x)).trans ?_⟩
  exact congrArg ((smallEtaleSectionsUnitIso Y (Q j)).hom.hom.app (op U.val))
    (d.apply_symm_apply x)

end Fibre

end Masullo.PartII.Chapter3.UncompletedHodgeTate.AffineDescent
