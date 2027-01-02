module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Modules
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Zariski
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Affine
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Spectral
import StacksFrontier.LinearAlgebra.ExteriorPower.Localization
import StacksFrontier.RingTheory.DeRham.Basic
import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.Connection

/-! # Forms on the divisor fibres of all smooth schemes

Complete, Part II, §II.3.1.3, p. 176. The rule `Y ↦ Γ(Y_D, Ω^j_{Y_D/D})`, with the geometric
pullback of forms along `f_D : Y_D → X_D`, is a contravariant functor on all smooth `A₀`-schemes. On
smooth affine schemes it is the algebraic rule `T ↦ Ω^j_{T_D/D}`, so it maps canonically to the
étale sheaf of this rule.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADIV Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.HodgeTateSpectral
open Masullo.ADII.Scholze (smoothAlgebras)
open scoped TensorProduct AlgebraicGeometry

section Pushout
variable {k C R : Type} [CommRing k] [CommRing C] [CommRing R]
    [Algebra k C] [Algebra k R] {S T : CommRingCat.{0}}

private theorem left_change (e : CommRingCat.of C ≅ S)
    (M : Type) [AddCommGroup M] [Module k M] :
    letI := e.hom.hom.toAlgebra
    letI := (CommRingCat.ofHom (algebraMap k C) ≫ e.hom).hom.toAlgebra
    ∃ E : (C ⊗[k] M) ≃ₗ[C] (S ⊗[k] M), ∀ x, E (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] x := by
  let := e.hom.hom.toAlgebra
  let := (CommRingCat.ofHom (algebraMap k C) ≫ e.hom).hom.toAlgebra
  have : IsScalarTower k C S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a : C ≃ₐ[k] S := AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv (fun _ => rfl)
  let b := TensorProduct.congr a.toLinearEquiv (LinearEquiv.refl k M)
  have hb (c : C) (x : C ⊗[k] M) : b (c • x) = c • b x := by
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul t x =>
      dsimp only [b]
      rw [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.congr_tmul,
        TensorProduct.congr_tmul, TensorProduct.smul_tmul', Algebra.smul_def]
      exact congrArg (fun z : S => z ⊗ₜ[k] x) (map_mul a c t)
  refine ⟨{ b.toAddEquiv with map_smul' := hb }, fun x => ?_⟩
  change b (1 ⊗ₜ[k] x) = _
  dsimp only [b]
  rw [TensorProduct.congr_tmul]
  exact congrArg (fun z : S => z ⊗ₜ[k] x) (map_one a)

private theorem pushout_forms (e : CommRingCat.of C ≅ S) (η : CommRingCat.of R ⟶ T)
    (g : S ⟶ T)
    (h : IsPushout (CommRingCat.ofHom (algebraMap k R))
      (CommRingCat.ofHom (algebraMap k C) ≫ e.hom) η g) (j : ℕ) :
    letI := Module.compHom (⋀[T]^j ↥(CommRingCat.KaehlerDifferential g)) (e.hom ≫ g).hom
    ∃ E : (C ⊗[k] (⋀[R]^j (KaehlerDifferential k R))) ≃ₗ[C]
      (⋀[T]^j ↥(CommRingCat.KaehlerDifferential g)),
    ∀ (t : R) (v : Fin j → R),
      E (1 ⊗ₜ[k] (t • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i)))) =
        η t • exteriorPower.ιMulti T j (fun i => CommRingCat.KaehlerDifferential.d (η (v i))) := by
  let := (e.hom ≫ g).hom.toAlgebra
  let := Module.compHom (⋀[T]^j ↥(CommRingCat.KaehlerDifferential g)) (e.hom ≫ g).hom
  let := e.hom.hom.toAlgebra
  let := (CommRingCat.ofHom (algebraMap k C) ≫ e.hom).hom.toAlgebra
  let := g.hom.toAlgebra
  let := η.hom.toAlgebra
  let := ((CommRingCat.ofHom (algebraMap k C) ≫ e.hom) ≫ g).hom.toAlgebra
  have : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k C S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun x =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.w.symm) x
  have : Algebra.IsPushout k S R T := CommRingCat.isPushout_iff_isPushout.mp h.flip
  let ψ := IsLocalization.exteriorPowerMap T (KaehlerDifferential.map k S R T)
  have hh := KaehlerDifferential.isBaseChange_exteriorPower_and_deRhamDifferential_comm
    (A := k) (A' := S) (B := R) (B' := T) ψ
    (IsLocalization.exteriorPowerMap_ιMulti T (KaehlerDifferential.map k S R T))
  obtain ⟨a, ha⟩ := left_change (k := k) e (⋀[R]^j (KaehlerDifferential k R))
  have : IsScalarTower C T (⋀[T]^j (KaehlerDifferential S T)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower C S (⋀[T]^j (KaehlerDifferential S T)) :=
    IsScalarTower.of_algebraMap_smul fun c x =>
      (IsScalarTower.algebraMap_smul T (algebraMap C S c) x).symm
  refine ⟨a ≪≫ₗ (hh.1 j).equiv.restrictScalars C, fun t v => ?_⟩
  change (hh.1 j).equiv
      (a (1 ⊗ₜ[k] (t • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i))))) =
    algebraMap R T t • exteriorPower.ιMulti T j
      (fun i => KaehlerDifferential.D S T (algebraMap R T (v i)))
  rw [ha, IsBaseChange.equiv_tmul, one_smul]
  dsimp only [LinearMap.restrictScalars_apply, ψ]
  rw [map_smul, IsLocalization.exteriorPowerMap_ιMulti]
  simp only [KaehlerDifferential.map_D, IsScalarTower.algebraMap_smul]

end Pushout

section Fibre

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (n : DivisorOrder)
  (M : Submonoid (A ⧸ G.J n.val))

local notation "Sm" => ObjectProperty.FullSubcategory (smoothOver (A ⧸ G.I))
local notation "C" => Coeff n M
local notation "V" => (ModuleCat (Coeff n M) : Type 1)

/-- Paper: Complete §II.3.1.3, p. 176. The base change `Y_D = Y ×_{A₀,σ} D` of a smooth scheme. -/
@[expose] def fibre (Y : Sm) : Scheme.{0} := Limits.pullback Y.obj.hom (divisorBase n M)

/-- Paper: Complete §II.3.1.3, p. 176. The projection `Y_D → Y`. -/
@[expose] def fibreProj (Y : Sm) : fibre n M Y ⟶ Y.obj.left := Limits.pullback.fst _ _

/-- Paper: Complete §II.3.1.3, p. 176. The structure morphism `Y_D → Spec D`. -/
@[expose] def fibreStr (Y : Sm) : fibre n M Y ⟶ Spec (CommRingCat.of C) := Limits.pullback.snd _ _

variable {X Y Z : (smoothOver (A ⧸ G.I)).FullSubcategory}

/-- Paper: Complete §II.3.1.3, p. 176. The map `f_D : Y_D → X_D` induced by `f : Y → X`. -/
@[expose] def fibreMap (f : Y ⟶ X) : fibre n M Y ⟶ fibre n M X :=
  Limits.pullback.lift (fibreProj n M Y ≫ f.hom.left) (fibreStr n M Y)
    ((Category.assoc _ _ _).trans ((congrArg (fun z => fibreProj n M Y ≫ z) (Over.w f.hom)).trans
      Limits.pullback.condition))

/-- Paper: Complete §II.3.1.3, p. 176. The map `f_D` is a map over `D`. -/
theorem fibreMap_str (f : Y ⟶ X) : fibreMap n M f ≫ fibreStr n M X = fibreStr n M Y :=
  Limits.pullback.lift_snd _ _ _

/-- Paper: Complete §II.3.1.3, p. 176. The map `f_D` lies over `f`. -/
theorem fibreMap_proj (f : Y ⟶ X) :
    fibreMap n M f ≫ fibreProj n M X = fibreProj n M Y ≫ f.hom.left :=
  Limits.pullback.lift_fst _ _ _

/-- Paper: Complete §II.3.1.3, p. 176. Base change preserves identities. -/
theorem fibreMap_id : fibreMap n M (𝟙 X) = 𝟙 _ := by
  apply Limits.pullback.hom_ext
  · exact (fibreMap_proj n M (𝟙 X)).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (fibreMap_str n M (𝟙 X)).trans (Category.id_comp _).symm

/-- Paper: Complete §II.3.1.3, p. 176. Base change preserves composition. -/
theorem fibreMap_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    fibreMap n M (g ≫ f) = fibreMap n M g ≫ fibreMap n M f := by
  apply Limits.pullback.hom_ext
  · refine (fibreMap_proj n M (g ≫ f)).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (fun z => _ ≫ z) (fibreMap_proj n M f)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (fun z => z ≫ _) (fibreMap_proj n M g)).symm
    exact (Category.assoc _ _ _).symm
  · refine (fibreMap_str n M (g ≫ f)).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (fun z => _ ≫ z) (fibreMap_str n M f)).symm
    exact (fibreMap_str n M g).symm

/-- Paper: Complete §II.3.1.3, p. 176. Inverse images of open subsets along `f_D`. -/
theorem fibreMap_le (f : Y ⟶ X) {U : X.obj.left.Opens} {W : Y.obj.left.Opens}
    (h : W ≤ f.hom.left ⁻¹ᵁ U) :
    fibreProj n M Y ⁻¹ᵁ W ≤ fibreMap n M f ⁻¹ᵁ (fibreProj n M X ⁻¹ᵁ U) := by
  change _ ≤ (fibreMap n M f ≫ fibreProj n M X) ⁻¹ᵁ U
  rw [fibreMap_proj]
  exact fun x hx => h hx

/-- Paper: Complete §II.3.1.3, p. 176. Geometric pullback of differential forms along `f_D`, on open
subsets. -/
@[expose] def fibrePull (f : Y ⟶ X) (j : ℕ) {U : (fibre n M X).Opens} {W : (fibre n M Y).Opens}
    (h : W ≤ fibreMap n M f ⁻¹ᵁ U) :
    (openSections (fibreStr n M X) U).obj (relForms (fibreStr n M X) j) ⟶
      (openSections (fibreStr n M Y) W).obj (relForms (fibreStr n M Y) j) :=
  overMap (fibreMap_str n M f) (relFormsMap _ _ _ (fibreMap_str n M f) j) h

/-- Paper: Complete §II.3.1.3, p. 176. Pullback of forms is compatible with composition. -/
theorem fibrePull_comp (g : Z ⟶ Y) (f : Y ⟶ X) (j : ℕ) {U : (fibre n M X).Opens}
    {W : (fibre n M Y).Opens} {T : (fibre n M Z).Opens} (h : W ≤ fibreMap n M f ⁻¹ᵁ U)
    (h' : T ≤ fibreMap n M g ⁻¹ᵁ W) (h'' : T ≤ fibreMap n M (g ≫ f) ⁻¹ᵁ U) :
    fibrePull n M f j h ≫ fibrePull n M g j h' = fibrePull n M (g ≫ f) j h'' := by
  have e := fibreMap_comp n M g f
  have h₁ : (fibreMap n M g ≫ fibreMap n M f) ≫ fibreStr n M X = fibreStr n M Z := by
    rw [← e, fibreMap_str]
  have h₂ : T ≤ (fibreMap n M g ≫ fibreMap n M f) ⁻¹ᵁ U := e ▸ h''
  exact (overMap_relForms_comp _ _ _ _ _ (fibreMap_str n M f) (fibreMap_str n M g) h₁ h h' h₂ j).trans
    (overMap_relForms_congr _ _ e.symm _ _ _ _ j)

/-- Paper: Complete §II.3.1.3, p. 176. Pullback of forms along the identity is restriction. -/
theorem fibrePull_id (j : ℕ) {U W : (fibre n M X).Opens} (h : W ≤ U)
    (h' : W ≤ fibreMap n M (𝟙 X) ⁻¹ᵁ U) : fibrePull n M (𝟙 X) j h' =
      ((sectionsPresheaf (fibreStr n M X)).obj (relForms (fibreStr n M X) j)).map (homOfLE h).op :=
  (overMap_relForms_congr _ _ (fibreMap_id n M) _ (Category.id_comp _) _ _ j).trans
    (overMap_relForms_id _ _ h j)

/-- Paper: Complete §II.3.1.3, p. 176. The rule `Y ↦ Γ(Y_D, Ω^j_{Y_D/D})` on all smooth schemes, with
the geometric pullback of forms. -/
@[expose] def fibreForms (j : ℕ) : (Sm)ᵒᵖ ⥤ V where
  obj Y := (openSections (fibreStr n M Y.unop) ⊤).obj (relForms (fibreStr n M Y.unop) j)
  map f := fibrePull n M f.unop j le_top
  map_id Y := (fibrePull_id n M j (le_refl ⊤) _).trans
    (((sectionsPresheaf (fibreStr n M Y.unop)).obj (relForms (fibreStr n M Y.unop) j)).map_id _)
  map_comp f g := (fibrePull_comp n M g.unop f.unop j _ _ _).symm

end Fibre

section AffineFibre

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (n : DivisorOrder)
  (M : Submonoid (A ⧸ G.J n.val))

local notation "k" => A ⧸ G.I
local notation "C" => Coeff n M
local notation "B" => ObjectProperty.FullSubcategory (smoothAlgebras (A ⧸ G.I))
local notation "V" => (ModuleCat (Coeff n M) : Type 1)
local notation "S" T:arg => Functor.obj (smoothSpec (A ⧸ G.I)) (op T)

private def fibreSpec (T : B) : fibre n M (S T) ≅ Spec (CommRingCat.of (T.obj ⊗[k] C)) :=
  pullbackSpecIso k T.obj C

private instance fibreSpec_affine (T : B) : IsAffine (fibre n M (S T)) :=
  IsAffine.of_isIso (fibreSpec n M T).hom

private def fibreRing (T : B) : (C ⊗[k] T.obj) →+* Γ(fibre n M (S T), ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (T.obj ⊗[k] C))).inv ≫ (fibreSpec n M T).hom.appTop).hom.comp
    (Algebra.TensorProduct.comm k C T.obj).toRingHom

private theorem fibreRing_bijective (T : B) : Function.Bijective (fibreRing n M T) := by
  have : IsIso ((fibreSpec n M T).hom.appTop) :=
    inferInstanceAs (IsIso ((fibreSpec n M T).hom.app ⊤))
  have : IsIso ((Scheme.ΓSpecIso (CommRingCat.of (T.obj ⊗[k] C))).inv ≫
    (fibreSpec n M T).hom.appTop) := IsIso.comp_isIso' inferInstance this
  exact (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (CommRingCat.of (T.obj ⊗[k] C))).inv ≫
    (fibreSpec n M T).hom.appTop)).comp (Algebra.TensorProduct.comm k C T.obj).bijective

private theorem spec_sections {Z : Scheme.{0}} {R₁ R₂ : CommRingCat.{0}} (φ : R₁ ⟶ R₂)
    (e : Z ⟶ Spec R₂) (q : Z ⟶ Spec R₁) (h : e ≫ Spec.map φ = q) (x : R₁) :
    ((Scheme.ΓSpecIso R₂).inv ≫ e.appTop) (φ x) = q.appTop ((Scheme.ΓSpecIso R₁).inv x) := by
  subst h
  have h₁ := Scheme.ΓSpecIso_inv_naturality φ
  have h₂ : φ ≫ (Scheme.ΓSpecIso R₂).inv ≫ e.appTop =
      (Scheme.ΓSpecIso R₁).inv ≫ (e ≫ Spec.map φ).appTop := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, h₁, Category.assoc]
  exact ConcreteCategory.congr_hom h₂ x

private theorem fibreRing_right (T : B) (t : T.obj) : fibreRing n M T (1 ⊗ₜ t) =
    (fibreProj n M (S T)).appTop ((Scheme.ΓSpecIso (CommRingCat.of T.obj)).inv t) :=
  spec_sections _ _ _ (pullbackSpecIso_hom_fst k T.obj C) t

private theorem fibreRing_left (T : B) (c : C) : fibreRing n M T (c ⊗ₜ 1) =
    (fibreStr n M (S T)).appTop ((Scheme.ΓSpecIso (CommRingCat.of C)).inv c) :=
  spec_sections _ _ _ (pullbackSpecIso_hom_snd k T.obj C) c

private theorem fibreRing_map {T T' : B} (g : T ⟶ T') (x : C ⊗[k] T.obj) :
    (fibreMap n M ((smoothSpec (A ⧸ G.I)).map g.op)).appTop (fibreRing n M T x) =
      fibreRing n M T' (Algebra.TensorProduct.map (AlgHom.id C C) g.hom.hom x) := by
  let F := fibreMap n M ((smoothSpec (A ⧸ G.I)).map g.op)
  suffices h : (F.appTop.hom).comp (fibreRing n M T) = (fibreRing n M T').comp
      (Algebra.TensorProduct.map (AlgHom.id C C) g.hom.hom).toRingHom from DFunLike.congr_fun h x
  have hr (t : T.obj) : F.appTop (fibreRing n M T (1 ⊗ₜ t)) = fibreRing n M T' (1 ⊗ₜ g.hom.hom t) := by
    rw [fibreRing_right, fibreRing_right]
    have h₁ : (fibreProj n M (S T)).appTop ≫ F.appTop =
        ((smoothSpec (A ⧸ G.I)).map g.op).hom.left.appTop ≫ (fibreProj n M (S T')).appTop :=
      congrArg (fun q => q.appTop) (fibreMap_proj n M ((smoothSpec (A ⧸ G.I)).map g.op))
    have h₂ := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g.hom.hom.toRingHom)
    refine (ConcreteCategory.congr_hom h₁ _).trans ?_
    exact congrArg ((fibreProj n M (S T')).appTop) (ConcreteCategory.congr_hom h₂ t).symm
  have hl (c : C) : F.appTop (fibreRing n M T (c ⊗ₜ 1)) = fibreRing n M T' (c ⊗ₜ 1) := by
    rw [fibreRing_left, fibreRing_left]
    have h₁ : (fibreStr n M (S T)).appTop ≫ F.appTop = (fibreStr n M (S T')).appTop :=
      congrArg (fun q => q.appTop) (fibreMap_str n M ((smoothSpec (A ⧸ G.I)).map g.op))
    exact ConcreteCategory.congr_hom h₁ _
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul c t =>
    have hx : (c ⊗ₜ[k] t : C ⊗[k] T.obj) = (c ⊗ₜ 1) * (1 ⊗ₜ t) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hx, map_mul, map_mul]
    refine congrArg₂ (· * ·) ((hl c).trans ?_) ((hr t).trans ?_)
    · refine congrArg (fibreRing n M T') ?_
      exact (congrArg₂ (fun a b => a ⊗ₜ[k] b) rfl (map_one g.hom.hom)).symm
    · rfl

open KaehlerDifferential

private theorem affine_pushout (T : B) :
    IsPushout (CommRingCat.ofHom (algebraMap C (C ⊗[k] T.obj)))
      (CommRingCat.ofHom (algebraMap C C) ≫ (Scheme.ΓSpecIso (CommRingCat.of C)).symm.hom)
      (CommRingCat.ofHom (fibreRing n M T))
      ((fibreStr n M (S T)).appLE ⊤ ⊤ (fun _ _ => trivial)) := by
  have h₁ : IsIso (CommRingCat.ofHom (fibreRing n M T)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (fibreRing_bijective n M T)
  have h₂ : IsIso (CommRingCat.ofHom (algebraMap C C) ≫
      (Scheme.ΓSpecIso (CommRingCat.of C)).symm.hom) := by
    have : CommRingCat.ofHom (algebraMap C C) = 𝟙 (CommRingCat.of C) := rfl
    rw [this, Category.id_comp]
    infer_instance
  refine IsPushout.of_vert_isIso ⟨?_⟩
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  refine (fibreRing_left n M T c).trans ?_
  have h : (fibreStr n M (S T)).appTop = (fibreStr n M (S T)).appLE ⊤ ⊤ (fun _ _ => trivial) :=
    Scheme.Hom.app_eq_appLE _
  exact ConcreteCategory.congr_hom h _

private theorem exists_affineForms (T : B) (j : ℕ) :
    ∃ E : (formRow n M j).obj T ≅ (fibreForms n M j).obj (op (S T)),
      ∀ (t : C ⊗[k] T.obj) (v : Fin j → C ⊗[k] T.obj),
        E.hom (show (⋀[C ⊗[k] T.obj]^j (KaehlerDifferential C (C ⊗[k] T.obj))) from t • exteriorPower.ιMulti (C ⊗[k] T.obj) j (fun i => D C _ (v i))) =
          openSymbol (fibreStr n M (S T)) (isAffineOpen_top _) j (fibreRing n M T t)
            (fun i => fibreRing n M T (v i)) := by
  obtain ⟨e, he⟩ := @pushout_forms C C (C ⊗[k] T.obj) _ _ _ _ _ _ _
    (Scheme.ΓSpecIso (CommRingCat.of C)).symm (CommRingCat.ofHom (fibreRing n M T))
    ((fibreStr n M (S T)).appLE ⊤ ⊤ (fun _ _ => trivial)) (affine_pushout n M T) j
  obtain ⟨d, hd⟩ := openSymbol_equiv (fibreStr n M (S T)) (isAffineOpen_top _) j
  let := Module.compHom (⋀[Γ(fibre n M (S T), ⊤)]^j ↥(CommRingCat.KaehlerDifferential
    ((fibreStr n M (S T)).appLE ⊤ ⊤ (fun _ _ => trivial))))
    ((Scheme.ΓSpecIso _).inv ≫ (fibreStr n M (S T)).appLE ⊤ ⊤ (fun _ _ => trivial)).hom
  refine ⟨(((TensorProduct.lid C (⋀[C ⊗[k] T.obj]^j (KaehlerDifferential C (C ⊗[k] T.obj)))).symm ≪≫ₗ e) ≪≫ₗ d).toModuleIso, fun t v => ?_⟩
  exact (congrArg d (he t v)).trans (hd _ _)

private def affineForms (T : B) (j : ℕ) :
    (formRow n M j).obj T ≅ (fibreForms n M j).obj (op (S T)) :=
  (exists_affineForms n M T j).choose

private theorem forms_ext (L : Type) [CommRing L] [Algebra C L] (j : ℕ)
    {N : Type} [AddCommGroup N] (f g : (⋀[L]^j (KaehlerDifferential C L)) →+ N)
    (h : ∀ (t : L) (v : Fin j → L),
      f (t • exteriorPower.ιMulti L j (fun i => D C L (v i))) =
      g (t • exteriorPower.ιMulti L j (fun i => D C L (v i)))) : f = g := by
  suffices f.toIntLinearMap = g.toIntLinearMap from AddMonoidHom.ext (LinearMap.congr_fun this)
  refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ)
    (D C L) (span_range_derivation C L) j) ?_
  rintro _ ⟨x, rfl⟩
  exact h (x 0) (fun i => x i.succ)

open Masullo.ADII.Scholze (exists_relDeRhamMap relDeRhamMap_choice)

private theorem form_map {L T : SmoothAlg G} (i : L ⟶ T) (j : ℕ) :
    let g := Algebra.TensorProduct.map (AlgHom.id C C) i.hom.hom
    ∀ (t : C ⊗[k] L.obj) (v : Fin j → C ⊗[k] L.obj),
      ((forms n M).map i).f j (t • exteriorPower.ιMulti (C ⊗[k] L.obj) j (fun b => D C _ (v b))) =
        g t • exteriorPower.ιMulti (C ⊗[k] T.obj) j (fun b => D C _ (g (v b))) := by
  intro g t v
  have h := (exists_relDeRhamMap ((adamsPullback n M).map i)).exists.choose_spec j t v
  rw [← relDeRhamMap_choice] at h
  exact h

private theorem affineForms_naturality {T T' : B} (g : T ⟶ T') (j : ℕ) :
    (formRow n M j).map g ≫ (affineForms n M T' j).hom =
      (affineForms n M T j).hom ≫ (fibreForms n M j).map ((smoothSpec (A ⧸ G.I)).map g.op).op := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  let a := (formRow n M j).map g ≫ (affineForms n M T' j).hom
  let b := (affineForms n M T j).hom ≫
    (fibreForms n M j).map ((smoothSpec (A ⧸ G.I)).map g.op).op
  suffices h : (a.hom.toAddMonoidHom : (⋀[C ⊗[k] T.obj]^j (KaehlerDifferential C (C ⊗[k] T.obj))) →+ _) = b.hom.toAddMonoidHom from
    fun x => DFunLike.congr_fun h x
  refine forms_ext n M (C ⊗[k] T.obj) j _ _ fun t v => ?_
  let F := fibreMap n M ((smoothSpec (A ⧸ G.I)).map g.op)
  have hF : F.appTop = F.appLE ⊤ ⊤ le_top := Scheme.Hom.app_eq_appLE _
  have hx (x : C ⊗[k] T.obj) := (ConcreteCategory.congr_hom hF (fibreRing n M T x)).symm.trans
    (fibreRing_map n M g x)
  refine (congrArg (affineForms n M T' j).hom (form_map n M g j t v)).trans ?_
  refine ((exists_affineForms n M T' j).choose_spec _ _).trans ?_
  refine Eq.trans ?_ (congrArg ((fibreForms n M j).map ((smoothSpec (A ⧸ G.I)).map g.op).op)
    ((exists_affineForms n M T j).choose_spec t v)).symm
  refine Eq.trans ?_ (overMap_symbol (fibreMap_str n M ((smoothSpec (A ⧸ G.I)).map g.op)) le_top
    (isAffineOpen_top _) (isAffineOpen_top _) j _ _).symm
  exact congrArg₂ (openSymbol _ (isAffineOpen_top _) j) (hx t).symm (funext fun i => (hx (v i)).symm)

/-- Paper: Complete §II.3.1.3, p. 176. On smooth affine schemes the geometric rule is the algebraic
rule `T ↦ Ω^j_{T_D/D}`. -/
def affineFormsIso (j : ℕ) : formRow n M j ≅ smoothSpecOp (A ⧸ G.I) ⋙ fibreForms n M j :=
  NatIso.ofComponents (fun T => affineForms n M T j) (fun g => affineForms_naturality n M g j)

/-- Paper: Complete §II.3.1.3, p. 176. On generators the affine comparison takes
algebraic differentials to the corresponding symbols on the divisor fibre. -/
theorem affineFormsIso_symbol (T : B) (j : ℕ) (t : C ⊗[k] T.obj) (v : Fin j → C ⊗[k] T.obj)
    (h : IsAffineOpen (⊤ : (fibre n M (S T)).Opens)) :
    let r := ((Scheme.ΓSpecIso (CommRingCat.of (T.obj ⊗[k] C))).inv ≫
      (pullbackSpecIso k T.obj C).hom.appTop).hom.comp (Algebra.TensorProduct.comm k C T.obj).toRingHom
    (affineFormsIso n M j).hom.app T
      (show (⋀[C ⊗[k] T.obj]^j (KaehlerDifferential C (C ⊗[k] T.obj))) from
        t • exteriorPower.ιMulti (C ⊗[k] T.obj) j (fun i => D C _ (v i))) =
      openSymbol (fibreStr n M (S T)) h j (r t) (fun i => r (v i)) :=
  (exists_affineForms n M T j).choose_spec t v

/-- Paper: Complete §II.3.1.3, p. 176. The canonical map from the forms on the divisor fibres to the
étale sheaf of the algebraic rule. -/
def formsToSheaf (j : ℕ) : fibreForms n M j ⟶ ((sheafOf (A ⧸ G.I) C).obj (formRow n M j)).obj :=
  (Equiv.ofBijective _ (restrict_bijective C (fibreForms n M j)
    ((sheafOf (A ⧸ G.I) C).obj (formRow n M j)))).symm
      ((affineFormsIso n M j).inv ≫ sheafOfUnit C (formRow n M j))

/-- Paper: Complete §II.3.1.3, p. 176. Restriction to affine schemes recovers the unit
of sheafification via the affine comparison. -/
theorem formsToSheaf_restrict (j : ℕ) :
    Functor.whiskerLeft (smoothSpecOp (A ⧸ G.I)) (formsToSheaf n M j) =
      (affineFormsIso n M j).inv ≫ sheafOfUnit C (formRow n M j) :=
    (Equiv.ofBijective _ (restrict_bijective C (fibreForms n M j)
      ((sheafOf (A ⧸ G.I) C).obj (formRow n M j)))).apply_symm_apply _

/-- Paper: Complete §II.3.1.3, p. 176. On smooth affine schemes the canonical map is an
isomorphism. -/
theorem formsToSheaf_isIso (j : ℕ) (T : (smoothAlgebras (A ⧸ G.I)).FullSubcategory) :
    IsIso ((formsToSheaf n M j).app (op ((smoothSpec (A ⧸ G.I)).obj (op T)))) := by
  have h₁ := formUnit_isIso n M j
  have h₂ : IsIso (Functor.whiskerLeft (smoothSpecOp (A ⧸ G.I)) (formsToSheaf n M j)) := by
    rw [formsToSheaf_restrict]
    exact IsIso.comp_isIso' inferInstance h₁
  exact inferInstanceAs (IsIso ((Functor.whiskerLeft (smoothSpecOp (A ⧸ G.I))
    (formsToSheaf n M j)).app T))

end AffineFibre

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
