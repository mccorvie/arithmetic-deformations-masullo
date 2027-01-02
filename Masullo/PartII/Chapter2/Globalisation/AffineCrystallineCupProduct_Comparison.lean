module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Classes
public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Cofree
public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Extension

/-! # Chains compute derived limits

Complete, Theorem II.2.3.2.1, pp. 166–167. The cochains on all chains of objects are the limit of
the local resolution. They therefore compute the limit of every resolution of the coefficients by
diagrams acyclic for the limit. As an application, restriction of chains along a functor is a
quasi-isomorphism if the functor is invertible up to natural transformations to the identity.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open FactorialNerve FactorialNerve.Chains
open scoped Simplicial

universe u

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfShape
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts enoughInjectives_diagrams

variable {B : Type u} [CommRing B] {D : Type (u + 1)} [Category.{u} D]

section Resolves

/-- A quasi-isomorphism from an object to a nonnegative complex resolves the object. -/
theorem resolves_of_quasiIso {A : Type*} [Category* A] [Abelian A] {N : A}
    {K : CochainComplex A ℕ} (ι : (CochainComplex.single₀ A).obj N ⟶ K) (hι : QuasiIso ι) :
    Resolves (ι.f 0) (fun n => K.d n (n + 1)) := by
  have hw : ι.f 0 ≫ K.d 0 1 = 0 := (CochainComplex.fromSingle₀Equiv _ _ ι).2
  have h := (ShortComplex.quasiIso_iff_of_zeros _ rfl rfl (K.shape _ _ (by decide))).1
    ((CochainComplex.quasiIsoAt₀_iff ι).1 inferInstance)
  refine resolves_of_exact (ι.f 0) _ h.2 hw h.1 (fun _ => K.d_comp_d _ _ _) fun n => ?_
  exact (exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp [CochainComplex.next])).1
    ((quasiIsoAt_iff_exactAt ι _ (ExactAt.of_isZero
      (isZero_single_obj_X (.up ℕ) 0 N (n + 1) (by simp)))).1 inferInstance)

end Resolves

section Limit

variable (F : D ⥤ CommAlgCat.{u} B)

/-- The limit of a complex of diagrams of modules. -/
@[expose] def limitComplex : CochainComplex (D ⥤ ModuleCat.{u + 1} B) ℕ ⥤
    CochainComplex (ModuleCat.{u + 1} B) ℕ :=
  (lim : (D ⥤ ModuleCat.{u + 1} B) ⥤ _).mapHomologicalComplex (.up ℕ)

/-- The cone of restrictions of cochains on all chains to the chains under an object. -/
@[expose] def spreadCone (n : ℕ) : Cone ((resolution F).X n) where
  pt := (algebraCochains.obj (chains F)).X n
  π :=
    { app := fun W => (algebraCochains.map (spread F W)).f n
      naturality := fun _ _ _ => rfl }

/-- The cochains on all chains map to the limit of the local resolution. -/
@[expose] def total : algebraCochains.obj (chains F) ⟶ (limitComplex (B := B)).obj (resolution F) where
  f n := limit.lift _ (spreadCone F n)
  comm' i j _ := by
    refine limit.hom_ext fun W => ?_
    have h₁ : limit.lift _ (spreadCone F i) ≫ limMap ((resolution F).d i j) ≫ limit.π _ W =
        (spreadCone F i).π.app W ≫ ((resolution F).d i j).app W := by
      rw [limMap_π, ← Category.assoc, limit.lift_π]
    have h₂ : ((algebraCochains.obj (chains F)).d i j ≫ limit.lift _ (spreadCone F j)) ≫
        limit.π _ W = (algebraCochains.obj (chains F)).d i j ≫ (spreadCone F j).π.app W :=
      (Category.assoc _ _ _).trans (congrArg ((algebraCochains.obj (chains F)).d i j ≫ ·)
        (limit.lift_π (spreadCone F j) W))
    exact (Category.assoc _ _ _).trans
      (h₁.trans (((algebraCochains.map (spread F W)).comm i j).trans h₂.symm))

theorem total_π (n : ℕ) (x : (algebraCochains.obj (chains F)).X n) (W : D) :
    (limit.π ((resolution F).X n) W).hom (((total F).f n).hom x) =
      ((algebraCochains.map (spread F W)).f n).hom x :=
  ConcreteCategory.congr_hom (limit.lift_π (spreadCone F n) W) x

theorem total_bijective (n : ℕ) : Function.Bijective ((total F).f n).hom := by
  constructor
  · intro x y h
    refine funext fun σ => ?_
    have e := congrArg (limit.π ((resolution F).X n) (σ.obj 0)).hom h
    rw [total_π, total_π] at e
    exact congrFun (congrFun e σ) fun _ => 𝟙 _
  · intro y
    let x : (algebraCochains.obj (chains F)).X n := fun σ : ComposableArrows D n =>
      (limit.π ((resolution F).X n) (σ.obj 0)).hom y σ fun _ => 𝟙 _
    refine ⟨x, lim_ext fun W => ?_⟩
    rw [total_π]
    refine funext fun σ => funext fun t => ?_
    have h := congrFun (congrFun
      (ConcreteCategory.congr_hom (limit.w ((resolution F).X n) (t 0)) y) σ) (fun _ => 𝟙 _)
    refine h.symm.trans (congrArg ((limit.π ((resolution F).X n) W).hom y σ) (funext fun i => ?_))
    rw [Subsingleton.elim i 0]
    exact Category.comp_id _

theorem total_isIso : IsIso (total F) := by
  have (n : ℕ) : IsIso ((total F).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (total_bijective F n)
  exact Hom.isIso_of_components _

/-- The terms of the local resolution are acyclic for the limit. -/
theorem resolution_acyclic (n : ℕ) :
    (lim : (D ⥤ ModuleCat.{u + 1} B) ⥤ _).rightAcyclic ((resolution F).X n) := by
  let p : ComposableArrows D n → D := fun σ => σ.obj 0
  let A : Discrete (ComposableArrows D n) ⥤ ModuleCat.{u + 1} B :=
    Discrete.functor fun σ => ModuleCat.of B (ULift.{u + 1} (F.obj (σ.obj (Fin.last n))))
  refine acyclic_of_retract p A
    { app := fun _ => ModuleCat.ofHom
        { toFun := fun x σ g => ULift.up (x σ fun _ => g)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ _ => rfl }
    { app := fun _ => ModuleCat.ofHom
        { toFun := fun x σ t => (x σ (t 0)).down
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ _ => rfl } ?_
  refine NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun x =>
    funext fun σ => funext fun t => congrArg (x σ) (funext fun i => ?_)))
  rw [Subsingleton.elim i 0]

/-- The augmentation as a map of complexes. -/
private def augmentationMap :
    (CochainComplex.single₀ _).obj (coefficients F) ⟶ resolution F :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨augmentation F, augmentation_d F⟩

private theorem augmentationMap_zero : (augmentationMap F).f 0 = augmentation F :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private theorem augmentationMap_quasiIso : QuasiIso (augmentationMap F) := by
  refine quasiIso_of_exact _ ?_ ?_ ?_ (resolution_exact_succ F)
  · rw [augmentationMap_zero]
    exact augmentation_d F
  · rw [augmentationMap_zero]
    exact augmentation_mono F
  · have h := resolution_exact_zero F
    simpa only [augmentationMap_zero] using h

variable {F} {L : CochainComplex (D ⥤ ModuleCat.{u + 1} B) ℕ}
  (ι : (CochainComplex.single₀ _).obj (coefficients F) ⟶ L) (φ : resolution F ⟶ L)

/-- The map from cochains on chains to the limit of another resolution. -/
@[expose] def evaluate : algebraCochains.obj (chains F) ⟶ (limitComplex (B := B)).obj L :=
  total F ≫ (limitComplex (B := B)).map φ

theorem evaluate_π (n : ℕ) (x : (algebraCochains.obj (chains F)).X n) (W : D) :
    (limit.π (L.X n) W).hom (((evaluate φ).f n).hom x) =
      ((φ.f n).app W).hom (((algebraCochains.map (spread F W)).f n).hom x) := by
  refine (ConcreteCategory.congr_hom (limMap_π (φ.f n) W) (((total F).f n).hom x)).trans ?_
  exact congrArg ((φ.f n).app W).hom (total_π F n x W)

/-- The cochains on all chains compute the limit of every resolution with acyclic terms. -/
theorem evaluate_quasiIso (hι : QuasiIso ι) (h : augmentation F ≫ φ.f 0 = ι.f 0)
    (hL : ∀ n, (lim : (D ⥤ ModuleCat.{u + 1} B) ⥤ _).rightAcyclic (L.X n)) :
    QuasiIso (evaluate φ) := by
  have h₁ := augmentationMap_quasiIso F
  have e : augmentationMap F ≫ φ = ι := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    refine Subtype.ext ?_
    change (augmentationMap F ≫ φ).f 0 = ι.f 0
    rw [HomologicalComplex.comp_f, augmentationMap_zero, h]
  have h₂ : QuasiIso (augmentationMap F ≫ φ) := e.symm ▸ hι
  have h₃ : QuasiIso φ := quasiIso_of_comp_left (augmentationMap F) φ
  have h₄ : QuasiIso ((limitComplex (B := B)).map φ) :=
    quasiIso_map lim φ h₃ (resolution_acyclic F) hL
  have := total_isIso F
  exact quasiIso_comp _ _

/-- Injective diagrams are acyclic for the limit. -/
theorem injective_acyclic (N : D ⥤ ModuleCat.{u + 1} B) (hN : Injective N) :
    (lim : (D ⥤ ModuleCat.{u + 1} B) ⥤ _).rightAcyclic N :=
  Functor.rightAcyclic_of_injective _ N

variable (F) in
/-- The local resolution in terms of maps to injective diagrams. -/
theorem resolution_resolves :
    Resolves (augmentation F) (fun n => (resolution F).d n (n + 1)) :=
  resolves_of_exact (augmentation F) _ (augmentation_mono F) (augmentation_d F)
    (resolution_exact_zero F) (fun _ => (resolution F).d_comp_d _ _ _) (resolution_exact_succ F)

/-- The local resolution maps to every complex of injective diagrams under the coefficients. -/
theorem exists_comparison (hL : ∀ n, Injective (L.X n)) :
    ∃ φ : resolution F ⟶ L, augmentation F ≫ φ.f 0 = ι.f 0 := by
  have hw : ι.f 0 ≫ L.d 0 1 = 0 := (CochainComplex.fromSingle₀Equiv _ _ ι).2
  obtain ⟨φ, h₀, h₁⟩ := (resolution_resolves F).exists_extension hL
    (fun n => L.d_comp_d _ _ _) (ι.f 0) hw
  exact ⟨CochainComplex.ofHom φ fun n => (h₁ n).symm, h₀⟩

end Limit

end Masullo.PartII.Chapter2.AffineCup
